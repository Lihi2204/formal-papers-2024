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

public import Papers.arxiv_2412_20973.Semantics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Leaf Counters and Parametric Connective-Override Semantics

Structural leaf-count invariants on `HOLLightDeriv` trees together with a parametric
connective-override semantics (`LogicOps`) on the canonical standard HOL carrier
(`StandardModel.canonical`). Keeping `=` as true set-theoretic equality and full function spaces
(so all 10 primitive HOL Light rules and `ETA_AX` remain sound), `LogicOps` allows selectively
overriding the eight non-equality connectives to prove which Table 1 definitional axioms are
strictly indispensable in *every* HOL Light derivation of a target sequent.

## Main definitions

- `HOLLightDeriv.leaves`, `assumeLeaves`, `defLeaves`: exact leaf counters on HOL Light
  derivation trees.
- `LogicOps`, `LogicOps.ValidDef`, `evalConstOps`, `evalTermOps`, `evalBoolOps`, `ValidOps`:
  parametric connective-override semantics on `StandardModel.canonical`.

## Main results

- `HOLLightDeriv.leaves_le_size`: `1 ≤ d.leaves ∧ 2 * d.leaves - 1 ≤ d.size`.
- `HOLLightDeriv.card_ctx_le_assumeLeaves`: `Γ.card ≤ d.assumeLeaves`.
- `HOLLightDeriv.disjoint_leaves_le`: disjoint leaf counts sum to at most `d.leaves`.
- `holLight_sound_override`: any `HOLLightDeriv withEta sig Γ p` is sound in any `LogicOps`
  satisfying `ops.ValidDef c` for every connective `c` whose definitional axiom occurs in `d`.
-/

public section

namespace Papers.arxiv_2412_20973

/-! ### Part 1: Leaf Counters and Tree-Size Invariants on `HOLLightDeriv` -/

/-- Total number of 0-ary rule leaves in a HOL Light derivation tree. -/
def HOLLightDeriv.leaves {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm} :
    HOLLightDeriv withEta sig Γ p → Nat
  | .trans d₁ d₂ => d₁.leaves + d₂.leaves
  | .mkComb d₁ d₂ => d₁.leaves + d₂.leaves
  | .abs _ d => d.leaves
  | .eqMp d₁ d₂ => d₁.leaves + d₂.leaves
  | .deductAntisym d₁ d₂ => d₁.leaves + d₂.leaves
  | .inst _ _ d => d.leaves
  | .instType _ d => d.leaves
  | _ => 1

/-- Number of `ASSUME` leaves in a HOL Light derivation tree. -/
def HOLLightDeriv.assumeLeaves {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} : HOLLightDeriv withEta sig Γ p → Nat
  | .assume _ => 1
  | .trans d₁ d₂ => d₁.assumeLeaves + d₂.assumeLeaves
  | .mkComb d₁ d₂ => d₁.assumeLeaves + d₂.assumeLeaves
  | .abs _ d => d.assumeLeaves
  | .eqMp d₁ d₂ => d₁.assumeLeaves + d₂.assumeLeaves
  | .deductAntisym d₁ d₂ => d₁.assumeLeaves + d₂.assumeLeaves
  | .inst _ _ d => d.assumeLeaves
  | .instType _ d => d.assumeLeaves
  | _ => 0

/-- Number of definitional-axiom leaves for connective `c` in a HOL Light derivation. -/
def HOLLightDeriv.defLeaves {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (c : Connective) : HOLLightDeriv withEta sig Γ p → Nat
  | .trans d₁ d₂ => d₁.defLeaves c + d₂.defLeaves c
  | .mkComb d₁ d₂ => d₁.defLeaves c + d₂.defLeaves c
  | .abs _ d => d.defLeaves c
  | .eqMp d₁ d₂ => d₁.defLeaves c + d₂.defLeaves c
  | .deductAntisym d₁ d₂ => d₁.defLeaves c + d₂.defLeaves c
  | .inst _ _ d => d.defLeaves c
  | .instType _ d => d.defLeaves c
  | .defTop => if c = .top then 1 else 0
  | .defAnd => if c = .and then 1 else 0
  | .defImp => if c = .imp then 1 else 0
  | .defForall _ => if c = .forall_ then 1 else 0
  | .defExists _ => if c = .exists_ then 1 else 0
  | .defOr => if c = .or then 1 else 0
  | .defBot => if c = .bot then 1 else 0
  | .defNot => if c = .not then 1 else 0
  | _ => 0

/-- Every HOL Light derivation has at least 1 leaf and satisfies `2 * d.leaves - 1 ≤ d.size`. -/
theorem HOLLightDeriv.leaves_le_size {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p) :
    1 ≤ d.leaves ∧ 2 * d.leaves - 1 ≤ d.size := by
  induction d with
  | trans _ _ ih₁ ih₂ => simp only [leaves, size_trans]; omega
  | mkComb _ _ ih₁ ih₂ => simp only [leaves, size_mkComb]; omega
  | abs _ _ ih => simp only [leaves, size_abs]; omega
  | eqMp _ _ ih₁ ih₂ => simp only [leaves, size_eqMp]; omega
  | deductAntisym _ _ ih₁ ih₂ => simp only [leaves, size_deductAntisym]; omega
  | inst _ _ _ ih => simp only [leaves, size_inst]; omega
  | instType _ _ ih => simp only [leaves, size_instType]; omega
  | _ => simp [leaves]

/-- The cardinality of the hypothesis context never exceeds the number of `ASSUME` leaves. -/
theorem HOLLightDeriv.card_ctx_le_assumeLeaves {withEta : Bool} {sig : ConstSig}
    {Γ : Finset HolTerm} {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p) :
    Γ.card ≤ d.assumeLeaves := by
  induction d with
  | assume => simp [assumeLeaves]
  | trans _ _ ih₁ ih₂ =>
    simp only [assumeLeaves]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add ih₁ ih₂)
  | mkComb _ _ ih₁ ih₂ =>
    simp only [assumeLeaves]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add ih₁ ih₂)
  | abs _ _ ih => exact ih
  | eqMp _ _ ih₁ ih₂ =>
    simp only [assumeLeaves]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add ih₁ ih₂)
  | deductAntisym _ _ ih₁ ih₂ =>
    simp only [assumeLeaves]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (le_trans Finset.card_erase_le ih₁) (le_trans Finset.card_erase_le ih₂))
  | inst _ _ _ ih =>
    simp only [assumeLeaves]
    exact le_trans Finset.card_image_le ih
  | instType _ _ ih =>
    simp only [assumeLeaves]
    exact le_trans Finset.card_image_le ih
  | _ => simp [assumeLeaves]

/-- Disjoint leaf categories sum to at most the total number of leaves. -/
theorem HOLLightDeriv.disjoint_leaves_le {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p) :
    d.assumeLeaves + d.defLeaves .top + d.defLeaves .and + d.defLeaves .imp +
      d.defLeaves .forall_ + d.defLeaves .or ≤ d.leaves := by
  induction d with
  | trans _ _ ih₁ ih₂ => simp only [assumeLeaves, defLeaves, leaves]; omega
  | mkComb _ _ ih₁ ih₂ => simp only [assumeLeaves, defLeaves, leaves]; omega
  | abs _ _ ih => exact ih
  | eqMp _ _ ih₁ ih₂ => simp only [assumeLeaves, defLeaves, leaves]; omega
  | deductAntisym _ _ ih₁ ih₂ => simp only [assumeLeaves, defLeaves, leaves]; omega
  | inst _ _ _ ih => exact ih
  | instType _ _ ih => exact ih
  | _ => simp [assumeLeaves, defLeaves, leaves]

/-! ### Part 2: Parametric Connective-Override Semantics (`LogicOps`) -/

/-- Parametric override of the eight non-equality logical connectives on the canonical standard
HOL carrier (`StandardModel.canonical`), keeping `=` as true set-theoretic equality and full
function spaces (so `ETA_AX` and all ten HOL Light primitive rules remain sound). -/
structure LogicOps : Type 1 where
  /-- Interpretation of `⊤`. -/
  opTop : Bool
  /-- Interpretation of `∧`. -/
  opAnd : Bool → Bool → Bool
  /-- Interpretation of `→`. -/
  opImp : Bool → Bool → Bool
  /-- Interpretation of `∀_α`. -/
  opForall : ∀ (α : Type), (α → Bool) → Bool
  /-- Interpretation of `⊥`. -/
  opBot : Bool
  /-- Interpretation of `∨`. -/
  opOr : Bool → Bool → Bool
  /-- Interpretation of `∃_α`. -/
  opExists : ∀ (α : Type), (α → Bool) → Bool
  /-- Interpretation of `¬`. -/
  opNot : Bool → Bool

/-- Semantic conditions under which `ops` validates each of HOL Light's Table 1 definitions. -/
@[expose] def LogicOps.ValidDef (ops : LogicOps) : Connective → Prop
  | .eq => True
  | .top => ops.opTop = true
  | .and => ∀ p q, ops.opAnd p q = decide (p = ops.opTop ∧ q = ops.opTop)
  | .imp => ∀ p q, ops.opImp p q = decide (ops.opAnd p q = p)
  | .forall_ => ∀ (α : Type) (P : α → Bool), ops.opForall α P = true ↔ P = fun _ ↦ ops.opTop
  | .exists_ => ∀ (α : Type) (P : α → Bool),
      ops.opExists α P =
        ops.opForall Bool (fun q ↦ ops.opImp (ops.opForall α (fun x ↦ ops.opImp (P x) q)) q)
  | .or => ∀ p q, ops.opOr p q =
      ops.opForall Bool (fun r ↦ ops.opImp (ops.opImp p r) (ops.opImp (ops.opImp q r) r))
  | .bot => ops.opBot = ops.opForall Bool (fun p ↦ p)
  | .not => ∀ p, ops.opNot p = ops.opImp p ops.opBot

private noncomputable def toArr₀ {τ : Nat → Type} {A B : HolType}
    (x : denoteType StandardModel.canonical τ (A.arr B)) :
    denoteType StandardModel.canonical τ A → denoteType StandardModel.canonical τ B :=
  cast (denoteType_arr StandardModel.canonical τ A B) x

private noncomputable def ofArr₀ {τ : Nat → Type} {A B : HolType}
    (f : denoteType StandardModel.canonical τ A → denoteType StandardModel.canonical τ B) :
    denoteType StandardModel.canonical τ (A.arr B) :=
  cast (denoteType_arr StandardModel.canonical τ A B).symm f

private noncomputable def toBool₀ {τ : Nat → Type}
    (x : denoteType StandardModel.canonical τ .bool) : Bool :=
  cast (denoteType_bool StandardModel.canonical τ) x

private noncomputable def ofBool₀ {τ : Nat → Type} (b : Bool) :
    denoteType StandardModel.canonical τ .bool :=
  cast (denoteType_bool StandardModel.canonical τ).symm b

@[simp] private theorem toArr₀_ofArr₀ {τ : Nat → Type} {A B : HolType}
    (f : denoteType StandardModel.canonical τ A → denoteType StandardModel.canonical τ B) :
    toArr₀ (ofArr₀ f) = f := by
  simp [toArr₀, ofArr₀]

@[simp] private theorem ofArr₀_toArr₀ {τ : Nat → Type} {A B : HolType}
    (x : denoteType StandardModel.canonical τ (A.arr B)) : ofArr₀ (toArr₀ x) = x := by
  simp [toArr₀, ofArr₀]

@[simp] private theorem toBool₀_ofBool₀ {τ : Nat → Type} (b : Bool) :
    toBool₀ (ofBool₀ (τ := τ) b) = b := by
  simp [toBool₀, ofBool₀]

@[simp] private theorem ofBool₀_toBool₀ {τ : Nat → Type}
    (x : denoteType StandardModel.canonical τ .bool) : ofBool₀ (toBool₀ x) = x := by
  simp [toBool₀, ofBool₀]

private theorem eq_of_toArr₀_eq {τ : Nat → Type} {A B : HolType}
    {x y : denoteType StandardModel.canonical τ (A.arr B)} (h : toArr₀ x = toArr₀ y) : x = y := by
  rw [← ofArr₀_toArr₀ x, ← ofArr₀_toArr₀ y, h]

private theorem eq_of_toBool₀_eq {τ : Nat → Type}
    {x y : denoteType StandardModel.canonical τ .bool} (h : toBool₀ x = toBool₀ y) : x = y := by
  rw [← ofBool₀_toBool₀ x, ← ofBool₀_toBool₀ y, h]

private theorem ofBool₀_heq {τ₁ τ₂ : Nat → Type} (b : Bool) :
    ofBool₀ (τ := τ₁) b ≍ ofBool₀ (τ := τ₂) b :=
  (cast_heq (denoteType_bool StandardModel.canonical τ₁).symm b).trans
    (cast_heq (denoteType_bool StandardModel.canonical τ₂).symm b).symm

private theorem toBool₀_eq_of_heq {τ₁ τ₂ : Nat → Type}
    {x : denoteType StandardModel.canonical τ₁ .bool}
    {y : denoteType StandardModel.canonical τ₂ .bool} (h : x ≍ y) :
    toBool₀ x = toBool₀ y :=
  eq_of_heq ((cast_heq (denoteType_bool StandardModel.canonical τ₁) x).trans
    (h.trans (cast_heq (denoteType_bool StandardModel.canonical τ₂) y).symm))

private theorem fun_heq_of_pt {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : ∀ (x₁ : α₁) (x₂ : α₂), x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) : f₁ ≍ f₂ := by
  subst hα; subst hβ
  exact heq_of_eq (funext fun x ↦ eq_of_heq (hf x x HEq.rfl))

private theorem app_heq_of_heq₀ {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {x₁ : α₁} {x₂ : α₂}
    (hf : f₁ ≍ f₂) (hx : x₁ ≍ x₂) : f₁ x₁ ≍ f₂ x₂ := by
  subst hα; subst hβ; subst hf; subst hx; rfl

private theorem ofArr₀_heq {τ₁ τ₂ : Nat → Type} {A₁ A₂ B₁ B₂ : HolType}
    (hA : denoteType StandardModel.canonical τ₁ A₁ = denoteType StandardModel.canonical τ₂ A₂)
    (hB : denoteType StandardModel.canonical τ₁ B₁ = denoteType StandardModel.canonical τ₂ B₂)
    {f₁ : denoteType StandardModel.canonical τ₁ A₁ → denoteType StandardModel.canonical τ₁ B₁}
    {f₂ : denoteType StandardModel.canonical τ₂ A₂ → denoteType StandardModel.canonical τ₂ B₂}
    (hf : ∀ (x₁ : denoteType StandardModel.canonical τ₁ A₁)
      (x₂ : denoteType StandardModel.canonical τ₂ A₂), x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) :
    ofArr₀ f₁ ≍ ofArr₀ f₂ :=
  (cast_heq _ f₁).trans ((fun_heq_of_pt hA hB hf).trans (cast_heq _ f₂).symm)

private theorem toArr₀_app_heq {τ₁ τ₂ : Nat → Type} {A₁ A₂ B₁ B₂ : HolType}
    (hA : denoteType StandardModel.canonical τ₁ A₁ = denoteType StandardModel.canonical τ₂ A₂)
    (hB : denoteType StandardModel.canonical τ₁ B₁ = denoteType StandardModel.canonical τ₂ B₂)
    {f₁ : denoteType StandardModel.canonical τ₁ (A₁.arr B₁)}
    {f₂ : denoteType StandardModel.canonical τ₂ (A₂.arr B₂)}
    {x₁ : denoteType StandardModel.canonical τ₁ A₁}
    {x₂ : denoteType StandardModel.canonical τ₂ A₂}
    (hf : f₁ ≍ f₂) (hx : x₁ ≍ x₂) :
    toArr₀ f₁ x₁ ≍ toArr₀ f₂ x₂ :=
  app_heq_of_heq₀ hA hB ((cast_heq _ f₁).trans (hf.trans (cast_heq _ f₂).symm)) hx

private theorem poly_op_eq (F : ∀ α : Type, (α → Bool) → Bool) {α₁ α₂ : Type} (hα : α₁ = α₂)
    {P₁ : α₁ → Bool} {P₂ : α₂ → Bool}
    (hP : ∀ (x₁ : α₁) (x₂ : α₂), x₁ ≍ x₂ → P₁ x₁ = P₂ x₂) :
    F α₁ P₁ = F α₂ P₂ := by
  subst hα
  have hEq : P₁ = P₂ := funext fun x ↦ hP x x HEq.rfl
  rw [hEq]

/-- Local bound-variable environment for override evaluation. -/
inductive BEnvOps (τ : Nat → Type) : List HolType → Type 1 where
  /-- Empty bound-variable environment. -/
  | nil : BEnvOps τ []
  /-- Push a value for the innermost binder. -/
  | cons {A : HolType} {B : List HolType} :
      denoteType StandardModel.canonical τ A → BEnvOps τ B → BEnvOps τ (A :: B)

private def BEnvOps.get {τ : Nat → Type} :
    ∀ {B : List HolType} {k : Nat} {A : HolType},
      BEnvOps τ B → B[k]? = some A → denoteType StandardModel.canonical τ A
  | [], _, _, .nil, h => by simp at h
  | _ :: _, 0, _, .cons v _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ v
  | _ :: _, k + 1, _, .cons _ β, h => β.get (by simpa using h)

private def BEnvOps.append {τ : Nat → Type} :
    ∀ {B₁ B₂ : List HolType}, BEnvOps τ B₁ → BEnvOps τ B₂ → BEnvOps τ (B₁ ++ B₂)
  | [], _, .nil, β₂ => β₂
  | _ :: _, _, .cons v β₁, β₂ => .cons v (β₁.append β₂)

private theorem BEnvOps.get_append_left {τ : Nat → Type} :
    ∀ {B₁ B₂ : List HolType} (β₁ : BEnvOps τ B₁) (β₂ : BEnvOps τ B₂) {k : Nat} {T : HolType}
      (hk : B₁[k]? = some T) (hk' : (B₁ ++ B₂)[k]? = some T),
      (β₁.append β₂).get hk' = β₁.get hk
  | [], _, .nil, _, _, _, hk, _ => by simp at hk
  | _ :: _, _, .cons _ _, _, 0, _, _, _ => rfl
  | _ :: _, _, .cons _ β₁, β₂, k + 1, _, hk, hk' =>
    BEnvOps.get_append_left β₁ β₂ (by simpa using hk) (by simpa using hk')

private theorem BEnvOps.get_append_last {τ : Nat → Type} {A : HolType}
    (v : denoteType StandardModel.canonical τ A) :
    ∀ {B : List HolType} (β : BEnvOps τ B) (hk : (B ++ [A])[B.length]? = some A),
      (β.append (.cons v .nil)).get hk = v
  | [], .nil, _ => rfl
  | _ :: _, .cons _ β, hk =>
    BEnvOps.get_append_last v β (by
      simp only [List.length_cons, List.cons_append, List.getElem?_cons_succ] at hk
      exact hk)

/-- Constant interpretation under parametric connective override `ops`. -/
noncomputable def evalConstOps (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (c : HolConst) (A : HolType) :
    denoteType StandardModel.canonical τ A := by
  classical
  exact match c, A with
  | .logic .eq, .tyOp "fun" [T, .tyOp "fun" [T', .tyOp "bool" []]] =>
    ofArr₀ fun x ↦ ofArr₀ fun y ↦
      ofBool₀ (if h : T = T' then decide (h ▸ x = y) else false)
  | .logic .top, .tyOp "bool" [] => ofBool₀ ops.opTop
  | .logic .and, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofArr₀ fun p ↦ ofArr₀ fun q ↦ ofBool₀ (ops.opAnd (toBool₀ p) (toBool₀ q))
  | .logic .imp, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofArr₀ fun p ↦ ofArr₀ fun q ↦ ofBool₀ (ops.opImp (toBool₀ p) (toBool₀ q))
  | .logic .forall_, .tyOp "fun" [.tyOp "fun" [T, .tyOp "bool" []], .tyOp "bool" []] =>
    ofArr₀ fun P ↦
      ofBool₀ (ops.opForall (denoteType StandardModel.canonical τ T) (fun x ↦ toBool₀ (toArr₀ P x)))
  | .logic .bot, .tyOp "bool" [] => ofBool₀ ops.opBot
  | .logic .or, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofArr₀ fun p ↦ ofArr₀ fun q ↦ ofBool₀ (ops.opOr (toBool₀ p) (toBool₀ q))
  | .logic .exists_, .tyOp "fun" [.tyOp "fun" [T, .tyOp "bool" []], .tyOp "bool" []] =>
    ofArr₀ fun P ↦
      ofBool₀ (ops.opExists (denoteType StandardModel.canonical τ T) (fun x ↦ toBool₀ (toArr₀ P x)))
  | .logic .not, .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []] =>
    ofArr₀ fun p ↦ ofBool₀ (ops.opNot (toBool₀ p))
  | .user s, A =>
    StandardModel.canonical.userConst s (denoteType StandardModel.canonical τ A)
      (denoteType_nonempty StandardModel.canonical τ hτ A)
  | _, A => Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)

/-- Evaluate any HOL term at target type `A` under parametric connective override `ops`. -/
noncomputable def evalTermOps (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) :
    ∀ {B : List HolType}, BEnvOps τ B → HolTerm → (A : HolType) →
      denoteType StandardModel.canonical τ A
  | B, β, .bvar k, A =>
    if hk : B[k]? = some A then β.get hk
    else Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  | _, _, .fvar x T, A =>
    if hT : T = A then hT ▸ ρ x T
    else Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  | _, _, .const c T, A =>
    if hT : T = A then hT ▸ evalConstOps ops τ hτ c T
    else Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  | _, β, .abs D body, A =>
    match A with
    | .tyOp "fun" [D', C] =>
      if hD : D' = D then
        ofArr₀ fun v ↦ evalTermOps ops τ hτ ρ (.cons (hD ▸ v) β) body C
      else Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ _)
    | A => Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  | B, β, .app fn arg, A =>
    match termType B arg with
    | some D => toArr₀ (evalTermOps ops τ hτ ρ β fn (D.arr A)) (evalTermOps ops τ hτ ρ β arg D)
    | none => Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)

/-- Boolean value of a closed formula `p : bool` under parametric connective override `ops`. -/
noncomputable def evalBoolOps (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) (p : HolTerm) : Bool :=
  toBool₀ (evalTermOps ops τ hτ ρ .nil p .bool)

/-- Semantic validity of a sequent `Γ ⊢ p` under parametric connective override `ops`. -/
@[expose] def ValidOps (ops : LogicOps) (Γ : Finset HolTerm) (p : HolTerm) : Prop :=
  ∀ (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ),
    (∀ H ∈ Γ, evalBoolOps ops τ hτ ρ H = true) → evalBoolOps ops τ hτ ρ p = true

private theorem evalTermOps_fvar_self (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {B : List HolType} (β : BEnvOps τ B) (x : Nat) (A : HolType) :
    evalTermOps ops τ hτ ρ β (.fvar x A) A = ρ x A := by simp [evalTermOps]

private theorem evalTermOps_bvar_self (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {B : List HolType} (β : BEnvOps τ B) {k : Nat} {A : HolType} (hk : B[k]? = some A) :
    evalTermOps ops τ hτ ρ β (.bvar k) A = β.get hk := by simp [evalTermOps, hk]

private theorem evalTermOps_const_self (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {B : List HolType} (β : BEnvOps τ B) (c : HolConst) (A : HolType) :
    evalTermOps ops τ hτ ρ β (.const c A) A = evalConstOps ops τ hτ c A := by simp [evalTermOps]

private theorem evalTermOps_abs_self (ops : LogicOps) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {B : List HolType} (β : BEnvOps τ B) (D C : HolType) (body : HolTerm) :
    toArr₀ (evalTermOps ops τ hτ ρ β (.abs D body) (D.arr C)) =
      fun v ↦ evalTermOps ops τ hτ ρ (.cons v β) body C := by simp [evalTermOps]

private theorem evalTermOps_app_self (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {B : List HolType} (β : BEnvOps τ B) {fn arg : HolTerm} {D C : HolType}
    (harg : HolTerm.HasType sig B arg D) :
    evalTermOps ops τ hτ ρ β (.app fn arg) C =
      toArr₀ (evalTermOps ops τ hτ ρ β fn (D.arr C)) (evalTermOps ops τ hτ ρ β arg D) := by
  simp [evalTermOps, termType_eq_some harg]

private theorem evalTermOps_eqApp (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {B : List HolType} (β : BEnvOps τ B) {A : HolType} {s t : HolTerm}
    (hs : HolTerm.HasType sig B s A) (ht : HolTerm.HasType sig B t A) :
    toBool₀ (evalTermOps ops τ hτ ρ β (HolTerm.eqApp A s t) .bool) = true ↔
      evalTermOps ops τ hτ ρ β s A = evalTermOps ops τ hτ ρ β t A := by
  classical
  rw [evalTermOps_app_self ops τ hτ ρ β ht, evalTermOps_app_self ops τ hτ ρ β hs,
    evalTermOps_const_self]
  simp [evalConstOps]

/-- Evaluation of `p → q` under parametric override `ops`. -/
theorem evalBoolOps_impApp (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    evalBoolOps ops τ hτ ρ (HolTerm.impApp p q) =
      ops.opImp (evalBoolOps ops τ hτ ρ p) (evalBoolOps ops τ hτ ρ q) := by
  unfold evalBoolOps
  rw [evalTermOps_app_self ops τ hτ ρ .nil hq, evalTermOps_app_self ops τ hτ ρ .nil hp,
    evalTermOps_const_self]
  simp [evalConstOps]

/-- Evaluation of `p ∨ q` under parametric override `ops`. -/
theorem evalBoolOps_orApp (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    evalBoolOps ops τ hτ ρ (HolTerm.orApp p q) =
      ops.opOr (evalBoolOps ops τ hτ ρ p) (evalBoolOps ops τ hτ ρ q) := by
  unfold evalBoolOps
  rw [evalTermOps_app_self ops τ hτ ρ .nil hq, evalTermOps_app_self ops τ hτ ρ .nil hp,
    evalTermOps_const_self]
  simp [evalConstOps]

private theorem evalBoolOps_forallAbs (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) {A : HolType} {body : HolTerm}
    (hbody : HolTerm.HasType sig [A] body .bool) :
    evalBoolOps ops τ hτ ρ (HolTerm.forallAbs A body) =
      ops.opForall (denoteType StandardModel.canonical τ A)
        (fun v ↦ toBool₀ (evalTermOps ops τ hτ ρ (.cons v .nil) body .bool)) := by
  unfold evalBoolOps
  rw [evalTermOps_app_self ops τ hτ ρ .nil (.abs hbody), evalTermOps_const_self]
  simp [evalConstOps, evalTermOps]

/-- Evaluation of a boolean free variable `fvar x .bool` under parametric override `ops`. -/
theorem evalBoolOps_fvar (ops : LogicOps) (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : FEnv StandardModel.canonical τ) (x : Nat) :
    evalBoolOps ops τ hτ ρ (.fvar x .bool) =
      cast (denoteType_bool StandardModel.canonical τ) (ρ x .bool) := by
  simp [evalBoolOps, evalTermOps, toBool₀]

/-- Evaluation of `∀ x : bool. x = x` under parametric override `ops`. -/
theorem evalBoolOps_forallBoolRefl (ops : LogicOps) (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : FEnv StandardModel.canonical τ) :
    evalBoolOps ops τ hτ ρ
      (HolTerm.forallAbs .bool (HolTerm.eqApp .bool (.bvar 0) (.bvar 0))) =
      ops.opForall Bool (fun _ ↦ true) := by
  let emptySig : ConstSig := ⟨fun _ ↦ .bool⟩
  have hwt : HolTerm.HasType emptySig [.bool]
      (HolTerm.eqApp .bool (.bvar 0) (.bvar 0)) .bool :=
    .app (.app (.const (emptySig.isInstance_eq .bool)) (.bvar rfl)) (.bvar rfl)
  rw [evalBoolOps_forallAbs ops τ hτ ρ hwt]
  refine poly_op_eq ops.opForall (denoteType_bool StandardModel.canonical τ) (fun x₁ x₂ _ ↦ ?_)
  have hEq := evalTermOps_eqApp ops τ hτ ρ (.cons x₁ .nil)
    (.bvar rfl : HolTerm.HasType emptySig [.bool] (.bvar 0) .bool)
    (.bvar rfl : HolTerm.HasType emptySig [.bool] (.bvar 0) .bool)
  exact hEq.mpr rfl

/-- Evaluation of `∀ x : bool. x` under parametric override `ops`. -/
theorem evalBoolOps_forallBoolId (ops : LogicOps) (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : FEnv StandardModel.canonical τ) :
    evalBoolOps ops τ hτ ρ (HolTerm.forallAbs .bool (.bvar 0)) =
      ops.opForall Bool (fun x ↦ x) := by
  let emptySig : ConstSig := ⟨fun _ ↦ .bool⟩
  have hwt : HolTerm.HasType emptySig [.bool] (.bvar 0) .bool := .bvar rfl
  rw [evalBoolOps_forallAbs ops τ hτ ρ hwt]
  refine poly_op_eq ops.opForall (denoteType_bool StandardModel.canonical τ) (fun x₁ x₂ hx ↦ ?_)
  rw [evalTermOps_bvar_self ops τ hτ ρ (.cons x₁ .nil) rfl]
  simpa [BEnvOps.get, toBool₀] using
    eq_of_heq ((cast_heq (denoteType_bool StandardModel.canonical τ) x₁).trans hx)

private theorem evalTermOps_weaken_append (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) :
    ∀ {B B' : List HolType} {M : HolTerm} {C : HolType},
      HolTerm.HasType sig B M C → (β : BEnvOps τ B) → (β' : BEnvOps τ B') →
      evalTermOps ops τ hτ ρ (β.append β') M C = evalTermOps ops τ hτ ρ β M C
  | B, B', .bvar k, C, .bvar hk, β, β' => by
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : (B ++ B')[k]? = some C := by rw [List.getElem?_append_left hlt, hk]
    rw [evalTermOps_bvar_self ops τ hτ ρ (β.append β') hk', evalTermOps_bvar_self ops τ hτ ρ β hk]
    exact BEnvOps.get_append_left β β' hk hk'
  | _, _, _, _, .fvar, _, _ => by simp [evalTermOps]
  | _, _, _, _, .const _, _, _ => by simp [evalTermOps]
  | _, _, _, _, .abs hM, β, β' => by
    apply eq_of_toArr₀_eq; funext v
    rw [evalTermOps_abs_self, evalTermOps_abs_self]
    exact evalTermOps_weaken_append ops τ hτ ρ hM (.cons v β) β'
  | _, _, _, _, .app hM hN, β, β' => by
    rw [evalTermOps_app_self ops τ hτ ρ (β.append β') (hN.weaken_append (B' := _)),
      evalTermOps_app_self ops τ hτ ρ β hN,
      evalTermOps_weaken_append ops τ hτ ρ hM β β',
      evalTermOps_weaken_append ops τ hτ ρ hN β β']

private theorem evalTermOps_fenv_congr (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) {ρ₁ ρ₂ : FEnv StandardModel.canonical τ} :
    ∀ {B : List HolType} {M : HolTerm} {C : HolType},
      HolTerm.HasType sig B M C → (β : BEnvOps τ B) →
      (∀ v ∈ HolTerm.fv M, ρ₁ v.1 v.2 = ρ₂ v.1 v.2) →
      evalTermOps ops τ hτ ρ₁ β M C = evalTermOps ops τ hτ ρ₂ β M C
  | _, _, _, .bvar _, _, _ => by simp [evalTermOps]
  | _, .fvar x A, _, .fvar, _, h => by
    rw [evalTermOps_fvar_self, evalTermOps_fvar_self]
    exact h (x, A) (by simp)
  | _, _, _, .const _, _, _ => by simp [evalTermOps]
  | _, _, _, .abs hM, β, h => by
    apply eq_of_toArr₀_eq; funext v
    rw [evalTermOps_abs_self, evalTermOps_abs_self]
    exact evalTermOps_fenv_congr ops τ hτ hM (.cons v β) (fun w hw ↦ h w (by simpa using hw))
  | _, _, _, .app hM hN, β, h => by
    rw [evalTermOps_app_self ops τ hτ ρ₁ β hN, evalTermOps_app_self ops τ hτ ρ₂ β hN,
      evalTermOps_fenv_congr ops τ hτ hM β (fun w hw ↦ h w (by simp [hw])),
      evalTermOps_fenv_congr ops τ hτ hN β (fun w hw ↦ h w (by simp [hw]))]

private theorem evalTermOps_closeTerm (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) {x : Nat} {A : HolType}
    (v : denoteType StandardModel.canonical τ A) :
    ∀ {B : List HolType} {M : HolTerm} {C : HolType},
      HolTerm.HasType sig B M C → (β : BEnvOps τ B) →
      evalTermOps ops τ hτ ρ (β.append (.cons v .nil)) (HolTerm.closeTerm B.length x A M) C =
        evalTermOps ops τ hτ (fenvUpdate ρ x A v) β M C
  | B, .bvar k, C, .bvar hk, β => by
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : (B ++ [A])[k]? = some C := by rw [List.getElem?_append_left hlt, hk]
    rw [HolTerm.closeTerm_bvar, evalTermOps_bvar_self ops τ hτ ρ (β.append (.cons v .nil)) hk',
      evalTermOps_bvar_self ops τ hτ _ β hk]
    exact BEnvOps.get_append_left β (.cons v .nil) hk hk'
  | B, .fvar y T, _, .fvar, β => by
    simp only [HolTerm.closeTerm_fvar]
    by_cases h : y = x ∧ T = A
    · rcases h with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hk : (B ++ [T])[B.length]? = some T := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rw [evalTermOps_bvar_self ops τ hτ ρ (β.append (.cons v .nil)) hk,
        evalTermOps_fvar_self, fenvUpdate_self]
      exact BEnvOps.get_append_last v β hk
    · have hf : (y == x && T == A) = false := by
        cases h₁ : (y == x) <;> cases h₂ : (T == A) <;> simp_all
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalTermOps_fvar_self, evalTermOps_fvar_self, fenvUpdate_of_ne ρ v h]
  | _, _, _, .const _, _ => by simp [evalTermOps]
  | B, .abs D body, _, .abs hM, β => by
    apply eq_of_toArr₀_eq; funext w
    rw [HolTerm.closeTerm_abs, evalTermOps_abs_self, evalTermOps_abs_self]
    exact evalTermOps_closeTerm ops τ hτ ρ v hM (.cons w β)
  | B, .app M N, _, .app hM hN, β => by
    rw [HolTerm.closeTerm_app, evalTermOps_app_self ops τ hτ ρ (β.append (.cons v .nil))
        (hN.closeTerm_aux (x := x) (A := A)),
      evalTermOps_app_self ops τ hτ _ β hN,
      evalTermOps_closeTerm ops τ hτ ρ v hM β,
      evalTermOps_closeTerm ops τ hτ ρ v hN β]

private theorem evalTermOps_close0 (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) {x : Nat} {A C : HolType}
    (v : denoteType StandardModel.canonical τ A) {M : HolTerm} (hM : HolTerm.WellTyped sig M C) :
    evalTermOps ops τ hτ ρ (.cons v .nil) (HolTerm.close0 x A M) C =
      evalTermOps ops τ hτ (fenvUpdate ρ x A v) .nil M C :=
  evalTermOps_closeTerm ops τ hτ ρ v hM .nil

private theorem evalTermOps_subst (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ)
    {σ : Nat → HolType → HolTerm} (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A) :
    ∀ {B : List HolType} {M : HolTerm} {C : HolType},
      HolTerm.HasType sig B M C → (β : BEnvOps τ B) →
      evalTermOps ops τ hτ ρ β (HolTerm.subst σ M) C =
        evalTermOps ops τ hτ (fun x A ↦ evalTermOps ops τ hτ ρ .nil (σ x A) A) β M C
  | _, _, _, .bvar _, _ => by simp [evalTermOps]
  | B, .fvar x A, _, .fvar, β => by
    rw [HolTerm.subst_fvar, evalTermOps_fvar_self]
    have := evalTermOps_weaken_append ops τ hτ ρ (hσ x A) .nil β
    simpa [BEnvOps.append] using this
  | _, _, _, .const _, _ => by simp [evalTermOps]
  | _, _, _, .abs hM, β => by
    apply eq_of_toArr₀_eq; funext v
    rw [HolTerm.subst_abs, evalTermOps_abs_self, evalTermOps_abs_self]
    exact evalTermOps_subst ops τ hτ ρ hσ hM (.cons v β)
  | _, _, _, .app hM hN, β => by
    rw [HolTerm.subst_app, evalTermOps_app_self ops τ hτ ρ β (hN.substTerm hσ),
      evalTermOps_app_self ops τ hτ _ β hN,
      evalTermOps_subst ops τ hτ ρ hσ hM β,
      evalTermOps_subst ops τ hτ ρ hσ hN β]

private theorem evalConstOps_instTy_heq (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (θ : Nat → HolType) {c : HolConst} {A : HolType}
    (hc : sig.IsInstance c A) :
    evalConstOps ops τ hτ c (HolType.inst θ A) ≍
      evalConstOps ops (fun α ↦ denoteType StandardModel.canonical τ (θ α))
        (fun α ↦ denoteType_nonempty StandardModel.canonical τ hτ (θ α)) c A := by
  let τ' := fun α ↦ denoteType StandardModel.canonical τ (θ α)
  let hτ' := fun α ↦ denoteType_nonempty StandardModel.canonical τ hτ (θ α)
  cases c with
  | user s =>
    have hEq : denoteType StandardModel.canonical τ (HolType.inst θ A) =
        denoteType StandardModel.canonical τ' A := denoteType_inst StandardModel.canonical τ θ A
    have hUser : ∀ (T₁ T₂ : Type) (h : T₁ = T₂) (ne₁ : Nonempty T₁) (ne₂ : Nonempty T₂),
        StandardModel.canonical.userConst s T₁ ne₁ ≍
          StandardModel.canonical.userConst s T₂ ne₂ := by
      intro T₁ T₂ h; subst h; intro ne₁ ne₂
      cases Subsingleton.elim ne₁ ne₂; exact HEq.rfl
    simpa [evalConstOps] using hUser _ _ hEq _ _
  | logic conn =>
    have hBool : denoteType StandardModel.canonical τ .bool =
        denoteType StandardModel.canonical τ' .bool := by simp
    have hBB : denoteType StandardModel.canonical τ (HolType.bool.arr .bool) =
        denoteType StandardModel.canonical τ' (HolType.bool.arr .bool) := by simp
    cases conn with
    | eq =>
      rcases ConstSig.isInstance_eq_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      have hT : denoteType StandardModel.canonical τ (HolType.inst θ T) =
          denoteType StandardModel.canonical τ' T := denoteType_inst StandardModel.canonical τ θ T
      have hTB : denoteType StandardModel.canonical τ ((HolType.inst θ T).arr .bool) =
          denoteType StandardModel.canonical τ' (T.arr .bool) := by
        rw [denoteType_arr, denoteType_arr, hT, hBool]
      simp only [evalConstOps, ↓reduceDIte]
      refine ofArr₀_heq hT hTB fun x₁ x₂ hx ↦ ofArr₀_heq hT hBool fun y₁ y₂ hy ↦ ?_
      have hEq : (x₁ = y₁) ↔ (x₂ = y₂) := by
        constructor
        · rintro rfl; exact eq_of_heq (hx.symm.trans hy)
        · rintro rfl; exact eq_of_heq (hx.trans hy.symm)
      classical
      have hDec : decide (x₁ = y₁) = decide (x₂ = y₂) := by
        by_cases h : x₁ = y₁
        · simp [h, hEq.mp h]
        · simp [h, mt hEq.mpr h]
      rw [hDec]; exact ofBool₀_heq _
    | top =>
      rw [ConstSig.isInstance_top_iff.mp hc, HolType.inst_bool]
      simp only [evalConstOps]
      exact ofBool₀_heq _
    | and =>
      rw [ConstSig.isInstance_and_iff.mp hc, HolType.inst_arr, HolType.inst_arr,
        HolType.inst_bool]
      simp only [evalConstOps]
      refine ofArr₀_heq hBool hBB fun p₁ p₂ hp ↦ ofArr₀_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toBool₀_eq_of_heq hp, toBool₀_eq_of_heq hq]
      exact ofBool₀_heq _
    | imp =>
      rw [ConstSig.isInstance_imp_iff.mp hc, HolType.inst_arr, HolType.inst_arr,
        HolType.inst_bool]
      simp only [evalConstOps]
      refine ofArr₀_heq hBool hBB fun p₁ p₂ hp ↦ ofArr₀_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toBool₀_eq_of_heq hp, toBool₀_eq_of_heq hq]
      exact ofBool₀_heq _
    | forall_ =>
      rcases ConstSig.isInstance_forall_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      have hT : denoteType StandardModel.canonical τ (HolType.inst θ T) =
          denoteType StandardModel.canonical τ' T := denoteType_inst StandardModel.canonical τ θ T
      have hTB : denoteType StandardModel.canonical τ ((HolType.inst θ T).arr .bool) =
          denoteType StandardModel.canonical τ' (T.arr .bool) := by
        rw [denoteType_arr, denoteType_arr, hT, hBool]
      simp only [evalConstOps]
      refine ofArr₀_heq hTB hBool fun P₁ P₂ hP ↦ ?_
      rw [poly_op_eq ops.opForall hT fun x₁ x₂ hx ↦
        toBool₀_eq_of_heq (toArr₀_app_heq hT hBool hP hx)]
      exact ofBool₀_heq _
    | bot =>
      rw [ConstSig.isInstance_bot_iff.mp hc, HolType.inst_bool]
      simp only [evalConstOps]
      exact ofBool₀_heq _
    | or =>
      rw [ConstSig.isInstance_or_iff.mp hc, HolType.inst_arr, HolType.inst_arr,
        HolType.inst_bool]
      simp only [evalConstOps]
      refine ofArr₀_heq hBool hBB fun p₁ p₂ hp ↦ ofArr₀_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toBool₀_eq_of_heq hp, toBool₀_eq_of_heq hq]
      exact ofBool₀_heq _
    | exists_ =>
      rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      have hT : denoteType StandardModel.canonical τ (HolType.inst θ T) =
          denoteType StandardModel.canonical τ' T := denoteType_inst StandardModel.canonical τ θ T
      have hTB : denoteType StandardModel.canonical τ ((HolType.inst θ T).arr .bool) =
          denoteType StandardModel.canonical τ' (T.arr .bool) := by
        rw [denoteType_arr, denoteType_arr, hT, hBool]
      simp only [evalConstOps]
      refine ofArr₀_heq hTB hBool fun P₁ P₂ hP ↦ ?_
      rw [poly_op_eq ops.opExists hT fun x₁ x₂ hx ↦
        toBool₀_eq_of_heq (toArr₀_app_heq hT hBool hP hx)]
      exact ofBool₀_heq _
    | not =>
      rw [ConstSig.isInstance_not_iff.mp hc, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConstOps]
      refine ofArr₀_heq hBool hBool fun p₁ p₂ hp ↦ ?_
      rw [toBool₀_eq_of_heq hp]
      exact ofBool₀_heq _

private def BEnvOps.mapInst {τ : Nat → Type} (θ : Nat → HolType) :
    ∀ {B : List HolType}, BEnvOps τ (B.map (HolType.inst θ)) →
      BEnvOps (fun α ↦ denoteType StandardModel.canonical τ (θ α)) B
  | [], .nil => .nil
  | A :: _, .cons v β =>
    .cons (cast (denoteType_inst StandardModel.canonical τ θ A) v) (β.mapInst θ)

private theorem BEnvOps.get_mapInst_heq {τ : Nat → Type} (θ : Nat → HolType) :
    ∀ {B : List HolType} (β : BEnvOps τ (B.map (HolType.inst θ))) {k : Nat} {T : HolType}
      (hk : B[k]? = some T) (hk' : (B.map (HolType.inst θ))[k]? = some (HolType.inst θ T)),
      β.get hk' ≍ (β.mapInst θ).get hk
  | [], .nil, _, _, hk, _ => by simp at hk
  | A :: _, .cons v _, 0, T, hk, hk' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact (cast_heq (denoteType_inst StandardModel.canonical τ θ A) v).symm
  | _ :: _, .cons _ β, k + 1, _, hk, hk' =>
    BEnvOps.get_mapInst_heq θ β (by simpa using hk) (by simpa using hk')

private theorem evalTermOps_instTy_heq (ops : LogicOps) {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv StandardModel.canonical τ) (θ : Nat → HolType) :
    ∀ {B : List HolType} {M : HolTerm} {C : HolType},
      HolTerm.HasType sig B M C → (β : BEnvOps τ (B.map (HolType.inst θ))) →
      evalTermOps ops τ hτ ρ β (HolTerm.instTy θ M) (HolType.inst θ C) ≍
        evalTermOps ops (fun α ↦ denoteType StandardModel.canonical τ (θ α))
          (fun α ↦ denoteType_nonempty StandardModel.canonical τ hτ (θ α))
          (fun x A ↦ cast (denoteType_inst StandardModel.canonical τ θ A)
            (ρ x (HolType.inst θ A)))
          (β.mapInst θ) M C
  | B, .bvar k, C, .bvar hk, β => by
    have hk' : (B.map (HolType.inst θ))[k]? = some (HolType.inst θ C) := by simp [hk]
    rw [HolTerm.instTy_bvar, evalTermOps_bvar_self ops τ hτ ρ β hk',
      evalTermOps_bvar_self ops _ _ _ (β.mapInst θ) hk]
    exact BEnvOps.get_mapInst_heq θ β hk hk'
  | _, .fvar x A, _, .fvar, _ => by
    rw [HolTerm.instTy_fvar, evalTermOps_fvar_self, evalTermOps_fvar_self]
    exact (cast_heq (denoteType_inst StandardModel.canonical τ θ A) (ρ x (HolType.inst θ A))).symm
  | _, .const _ _, _, .const hc, _ => by
    rw [HolTerm.instTy_const, evalTermOps_const_self, evalTermOps_const_self]
    exact evalConstOps_instTy_heq ops τ hτ θ hc
  | _, .abs A body, _, .abs (C := C) hM, β => by
    rw [HolTerm.instTy_abs, HolType.inst_arr]
    have hEqL : evalTermOps ops τ hτ ρ β (.abs (HolType.inst θ A) (HolTerm.instTy θ body))
        ((HolType.inst θ A).arr (HolType.inst θ C)) =
        ofArr₀ (fun v ↦ evalTermOps ops τ hτ ρ (.cons v β) (HolTerm.instTy θ body)
          (HolType.inst θ C)) := by
      apply eq_of_toArr₀_eq; rw [evalTermOps_abs_self, toArr₀_ofArr₀]
    have hEqR : evalTermOps ops (fun α ↦ denoteType StandardModel.canonical τ (θ α))
        (fun α ↦ denoteType_nonempty StandardModel.canonical τ hτ (θ α))
        (fun x T ↦ cast (denoteType_inst StandardModel.canonical τ θ T) (ρ x (HolType.inst θ T)))
        (β.mapInst θ) (.abs A body) (A.arr C) =
        ofArr₀ (fun v ↦ evalTermOps ops (fun α ↦ denoteType StandardModel.canonical τ (θ α))
          (fun α ↦ denoteType_nonempty StandardModel.canonical τ hτ (θ α))
          (fun x T ↦ cast (denoteType_inst StandardModel.canonical τ θ T) (ρ x (HolType.inst θ T)))
          (.cons v (β.mapInst θ)) body C) := by
      apply eq_of_toArr₀_eq; rw [evalTermOps_abs_self, toArr₀_ofArr₀]
    rw [hEqL, hEqR]
    refine ofArr₀_heq (denoteType_inst StandardModel.canonical τ θ A)
      (denoteType_inst StandardModel.canonical τ θ C) fun v₁ v₂ hv ↦ ?_
    have hv' : cast (denoteType_inst StandardModel.canonical τ θ A) v₁ = v₂ :=
      eq_of_heq ((cast_heq (denoteType_inst StandardModel.canonical τ θ A) v₁).trans hv)
    have ih := evalTermOps_instTy_heq ops τ hτ ρ θ hM (.cons v₁ β)
    simpa [BEnvOps.mapInst, hv'] using ih
  | _, .app M N, C, .app (A := A) hM hN, β => by
    rw [HolTerm.instTy_app, evalTermOps_app_self ops τ hτ ρ β (hN.instTy θ),
      evalTermOps_app_self ops _ _ _ (β.mapInst θ) hN]
    have ihM := evalTermOps_instTy_heq ops τ hτ ρ θ hM β
    rw [HolType.inst_arr] at ihM
    have ihN := evalTermOps_instTy_heq ops τ hτ ρ θ hN β
    exact toArr₀_app_heq (denoteType_inst StandardModel.canonical τ θ A)
      (denoteType_inst StandardModel.canonical τ θ C) ihM ihN

/-- **Parametric Soundness Theorem for HOL Light**: Every HOL Light derivation `d` (with or
without `ETA_AX`) is sound in any override model `ops` satisfying `ops.ValidDef c` for each
connective `c` whose definitional axiom occurs in `d`. -/
theorem holLight_sound_override {ops : LogicOps} {withEta : Bool} {sig : ConstSig}
    {Γ : Finset HolTerm} {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p)
    (hvalid : ∀ c : Connective, d.defLeaves c = 0 ∨ ops.ValidDef c) :
    ValidOps ops Γ p := by
  induction d with
  | assume =>
    intro τ hτ ρ htrue
    exact htrue _ (Finset.mem_singleton_self _)
  | refl ht =>
    intro τ hτ ρ _
    exact (evalTermOps_eqApp ops τ hτ ρ .nil ht ht).mpr rfl
  | trans d₁ d₂ ih₁ ih₂ =>
    have hv₁ : ∀ c, d₁.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    have hv₂ : ∀ c, d₂.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    intro τ hτ ρ htrue
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hs, ht⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨_, hu⟩
    have h1 := (evalTermOps_eqApp ops τ hτ ρ .nil hs ht).mp
      (ih₁ hv₁ τ hτ ρ (fun H hH ↦ htrue H (Finset.mem_union_left _ hH)))
    have h2 := (evalTermOps_eqApp ops τ hτ ρ .nil ht hu).mp
      (ih₂ hv₂ τ hτ ρ (fun H hH ↦ htrue H (Finset.mem_union_right _ hH)))
    exact (evalTermOps_eqApp ops τ hτ ρ .nil hs hu).mpr (h1.trans h2)
  | mkComb d₁ d₂ ih₁ ih₂ =>
    have hv₁ : ∀ c, d₁.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    have hv₂ : ∀ c, d₂.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    intro τ hτ ρ htrue
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨hx, hy⟩
    have h1 := (evalTermOps_eqApp ops τ hτ ρ .nil hf hg).mp
      (ih₁ hv₁ τ hτ ρ (fun H hH ↦ htrue H (Finset.mem_union_left _ hH)))
    have h2 := (evalTermOps_eqApp ops τ hτ ρ .nil hx hy).mp
      (ih₂ hv₂ τ hτ ρ (fun H hH ↦ htrue H (Finset.mem_union_right _ hH)))
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.app hf hx) (.app hg hy)).mpr ?_
    rw [evalTermOps_app_self ops τ hτ ρ .nil hx, evalTermOps_app_self ops τ hτ ρ .nil hy, h1, h2]
  | @abs Γ x A B s t hfresh d ih =>
    have hv : ∀ c, d.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦ by
      simpa [HOLLightDeriv.defLeaves] using hvalid c
    intro τ hτ ρ htrue
    rcases wellTyped_eqApp_iff.mp d.wellTyped.2 with ⟨hs, ht⟩
    refine (evalTermOps_eqApp ops τ hτ ρ .nil hs.abs_close0 ht.abs_close0).mpr ?_
    apply eq_of_toArr₀_eq; funext v
    rw [evalTermOps_abs_self, evalTermOps_abs_self]
    dsimp only
    rw [evalTermOps_close0 ops τ hτ ρ v hs, evalTermOps_close0 ops τ hτ ρ v ht]
    refine (evalTermOps_eqApp ops τ hτ (fenvUpdate ρ x A v) .nil hs ht).mp ?_
    refine ih hv τ hτ (fenvUpdate ρ x A v) fun H hH ↦ ?_
    have hnotfv : (x, A) ∉ HolTerm.fv H := fun hvH ↦
      hfresh (HolTerm.mem_fvCtx.mpr ⟨H, hH, hvH⟩)
    have hcongr := evalTermOps_fenv_congr ops τ hτ (d.wellTyped.1 H hH) .nil (fun w hw ↦
      fenvUpdate_of_ne ρ v (x := x) (A := A) (fun ⟨h1, h2⟩ ↦ by
        rcases w with ⟨wy, wB⟩
        dsimp only at h1 h2
        subst h1; subst h2
        exact hnotfv hw))
    simpa [evalBoolOps, hcongr] using htrue H hH
  | @beta x A B body hbody =>
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.app hbody.abs_close0 .fvar) hbody).mpr ?_
    rw [evalTermOps_app_self ops τ hτ ρ .nil (sig := sig) .fvar, evalTermOps_abs_self,
      evalTermOps_fvar_self]
    dsimp only
    rw [evalTermOps_close0 ops τ hτ ρ (ρ x A) hbody]
    exact evalTermOps_fenv_congr ops τ hτ hbody .nil (fun w _ ↦ by
      rcases w with ⟨wy, wB⟩
      by_cases h : wy = x ∧ wB = A
      · rcases h with ⟨rfl, rfl⟩; simp
      · exact fenvUpdate_of_ne ρ (ρ x A) h)
  | eqMp d₁ d₂ ih₁ ih₂ =>
    have hv₁ : ∀ c, d₁.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    have hv₂ : ∀ c, d₂.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    intro τ hτ ρ htrue
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hp₁, hq₁⟩
    have h1 := (evalTermOps_eqApp ops τ hτ ρ .nil hp₁ hq₁).mp
      (ih₁ hv₁ τ hτ ρ (fun H hH ↦ htrue H (Finset.mem_union_left _ hH)))
    have h2 := ih₂ hv₂ τ hτ ρ (fun H hH ↦ htrue H (Finset.mem_union_right _ hH))
    simpa [evalBoolOps, h1] using h2
  | @deductAntisym Γ Δ p₁ q₂ d₁ d₂ ih₁ ih₂ =>
    have hv₁ : ∀ c, d₁.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    have hv₂ : ∀ c, d₂.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦
      (hvalid c).imp (fun h ↦ by simp only [HOLLightDeriv.defLeaves] at h; omega) id
    intro τ hτ ρ htrue
    refine (evalTermOps_eqApp ops τ hτ ρ .nil d₁.wellTyped.2 d₂.wellTyped.2).mpr
      (eq_of_toBool₀_eq ?_)
    change evalBoolOps ops τ hτ ρ p₁ = evalBoolOps ops τ hτ ρ q₂
    cases hb₁ : evalBoolOps ops τ hτ ρ p₁ <;> cases hb₂ : evalBoolOps ops τ hτ ρ q₂
    · rfl
    · exfalso
      have hres := ih₁ hv₁ τ hτ ρ (fun H hH ↦ by
        by_cases hEq : H = q₂
        · subst hEq; exact hb₂
        · exact htrue H (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hEq, hH⟩)))
      simp [hb₁] at hres
    · exfalso
      have hres := ih₂ hv₂ τ hτ ρ (fun H hH ↦ by
        by_cases hEq : H = p₁
        · subst hEq; exact hb₁
        · exact htrue H (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hEq, hH⟩)))
      simp [hb₂] at hres
    · rfl
  | @inst Γ p σ hσ d ih =>
    have hv : ∀ c, d.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦ by
      simpa [HOLLightDeriv.defLeaves] using hvalid c
    intro τ hτ ρ htrue
    let ρ' : FEnv StandardModel.canonical τ := fun x A ↦ evalTermOps ops τ hτ ρ .nil (σ x A) A
    have hsub := ih hv τ hτ ρ' (fun H hH ↦ by
      have hmem : HolTerm.subst σ H ∈ Γ.image (HolTerm.subst σ) := Finset.mem_image_of_mem _ hH
      have hev := evalTermOps_subst ops τ hτ ρ hσ (d.wellTyped.1 H hH) .nil
      simpa [evalBoolOps, ρ', hev] using htrue _ hmem)
    have hev := evalTermOps_subst ops τ hτ ρ hσ d.wellTyped.2 .nil
    simpa [evalBoolOps, ρ', hev] using hsub
  | @instType Γ p θ d ih =>
    have hv : ∀ c, d.defLeaves c = 0 ∨ ops.ValidDef c := fun c ↦ by
      simpa [HOLLightDeriv.defLeaves] using hvalid c
    intro τ hτ ρ htrue
    let τ' := fun α ↦ denoteType StandardModel.canonical τ (θ α)
    let hτ' := fun α ↦ denoteType_nonempty StandardModel.canonical τ hτ (θ α)
    let ρ' : FEnv StandardModel.canonical τ' :=
      fun x A ↦ cast (denoteType_inst StandardModel.canonical τ θ A) (ρ x (HolType.inst θ A))
    have hsub := ih hv τ' hτ' ρ' (fun H hH ↦ by
      have hmem : HolTerm.instTy θ H ∈ Γ.image (HolTerm.instTy θ) := Finset.mem_image_of_mem _ hH
      have hheq := evalTermOps_instTy_heq ops τ hτ ρ θ (d.wellTyped.1 H hH) .nil
      rw [HolType.inst_bool] at hheq
      have htb : evalBoolOps ops τ hτ ρ (HolTerm.instTy θ H) = evalBoolOps ops τ' hτ' ρ' H :=
        toBool₀_eq_of_heq hheq
      rw [← htb]
      exact htrue _ hmem)
    have hheq := evalTermOps_instTy_heq ops τ hτ ρ θ d.wellTyped.2 .nil
    rw [HolType.inst_bool] at hheq
    have htb : evalBoolOps ops τ hτ ρ (HolTerm.instTy θ p) = evalBoolOps ops τ' hτ' ρ' p :=
      toBool₀_eq_of_heq hheq
    rw [htb]
    exact hsub
  | defTop =>
    have htop : ops.ValidDef .top := (hvalid .top).resolve_left (by simp [HOLLightDeriv.defLeaves])
    simp only [LogicOps.ValidDef] at htop
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const sig.isInstance_top)
      (holLightTopDef_wellTyped sig)).mpr (eq_of_toBool₀_eq ?_)
    rw [evalTermOps_const_self]
    have hId : HolTerm.WellTyped sig (.abs .bool (.bvar 0)) (HolType.bool.arr .bool) :=
      .abs (.bvar rfl)
    have hRhs : toBool₀ (evalTermOps ops τ hτ ρ .nil holLightTopDef .bool) = true :=
      (evalTermOps_eqApp ops τ hτ ρ .nil hId hId).mpr rfl
    rw [hRhs]
    simpa [evalConstOps] using htop
  | defAnd =>
    have hand : ops.ValidDef .and := (hvalid .and).resolve_left (by simp [HOLLightDeriv.defLeaves])
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const sig.isInstance_and)
      (holLightAndDef_wellTyped sig)).mpr ?_
    rw [evalTermOps_const_self]
    apply eq_of_toArr₀_eq; funext vp
    apply eq_of_toArr₀_eq; funext vq
    have hL : toArr₀ (toArr₀ (evalConstOps ops τ hτ (.logic .and)
        (HolType.bool.arr (HolType.bool.arr .bool))) vp) vq =
        ofBool₀ (ops.opAnd (toBool₀ vp) (toBool₀ vq)) := by
      simp [evalConstOps]
    rw [hL, evalTermOps_abs_self, evalTermOps_abs_self]
    dsimp only
    apply eq_of_toBool₀_eq
    rw [toBool₀_ofBool₀, hand (toBool₀ vp) (toBool₀ vq)]
    let fTy := HolType.bool.arr (HolType.bool.arr .bool)
    have hF1 : HolTerm.HasType sig [.bool, .bool]
        (.abs fTy (.app (.app (.bvar 0) (.bvar 2)) (.bvar 1))) (fTy.arr .bool) :=
      .abs (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))
    have hF2 : HolTerm.HasType sig [.bool, .bool]
        (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst)) (fTy.arr .bool) :=
      .abs (.app (.app (.bvar rfl) (.const sig.isInstance_top)) (.const sig.isInstance_top))
    have hRhsEq := evalTermOps_eqApp ops τ hτ ρ (.cons vq (.cons vp .nil)) hF1 hF2
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq, hRhsEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hvp : vp = ofBool₀ ops.opTop := eq_of_toBool₀_eq (by simpa using h1)
      have hvq : vq = ofBool₀ ops.opTop := eq_of_toBool₀_eq (by simpa using h2)
      apply eq_of_toArr₀_eq; funext vf
      rw [evalTermOps_abs_self, evalTermOps_abs_self]
      dsimp only
      rw [evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
            (.bvar rfl : HolTerm.HasType sig [fTy, .bool, .bool] (.bvar 1) .bool),
          evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
            (.bvar rfl : HolTerm.HasType sig [fTy, .bool, .bool] (.bvar 2) .bool),
          evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
            (.const sig.isInstance_top),
          evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
            (.const sig.isInstance_top),
          evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := fTy) rfl,
          evalTermOps_bvar_self ops τ hτ ρ _ (k := 2) (A := .bool) rfl,
          evalTermOps_bvar_self ops τ hτ ρ _ (k := 1) (A := .bool) rfl,
          evalTermOps_const_self]
      simp only [BEnvOps.get, evalConstOps]
      exact congrArg₂ (fun a b ↦ toArr₀ (toArr₀ vf a) b) hvp hvq
    · intro hfun
      have hpt := congrArg toArr₀ hfun
      rw [evalTermOps_abs_self, evalTermOps_abs_self] at hpt
      have evalAt : ∀ (vf : denoteType StandardModel.canonical τ fTy),
          toArr₀ (toArr₀ vf vp) vq = toArr₀ (toArr₀ vf (ofBool₀ ops.opTop)) (ofBool₀ ops.opTop) :=
        fun vf ↦ by
          have h := congrFun hpt vf
          rw [evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
                (.bvar rfl : HolTerm.HasType sig [fTy, .bool, .bool] (.bvar 1) .bool),
              evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
                (.bvar rfl : HolTerm.HasType sig [fTy, .bool, .bool] (.bvar 2) .bool),
              evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
                (.const sig.isInstance_top),
              evalTermOps_app_self ops τ hτ ρ (.cons vf (.cons vq (.cons vp .nil)))
                (.const sig.isInstance_top),
              evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := fTy) rfl,
              evalTermOps_bvar_self ops τ hτ ρ _ (k := 2) (A := .bool) rfl,
              evalTermOps_bvar_self ops τ hτ ρ _ (k := 1) (A := .bool) rfl,
              evalTermOps_const_self] at h
          simpa [BEnvOps.get, evalConstOps] using h
      have h1 := evalAt (ofArr₀ fun x ↦ ofArr₀ fun _ ↦ x)
      have h2 := evalAt (ofArr₀ fun _ ↦ ofArr₀ fun y ↦ y)
      simp only [toArr₀_ofArr₀] at h1 h2
      exact ⟨by simpa using congrArg toBool₀ h1, by simpa using congrArg toBool₀ h2⟩
  | defImp =>
    have himp : ops.ValidDef .imp := (hvalid .imp).resolve_left (by simp [HOLLightDeriv.defLeaves])
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const sig.isInstance_imp)
      (holLightImpDef_wellTyped sig)).mpr ?_
    rw [evalTermOps_const_self]
    apply eq_of_toArr₀_eq; funext vp
    apply eq_of_toArr₀_eq; funext vq
    have hL : toArr₀ (toArr₀ (evalConstOps ops τ hτ (.logic .imp)
        (HolType.bool.arr (HolType.bool.arr .bool))) vp) vq =
        ofBool₀ (ops.opImp (toBool₀ vp) (toBool₀ vq)) := by
      simp [evalConstOps]
    rw [hL, evalTermOps_abs_self, evalTermOps_abs_self]
    dsimp only
    apply eq_of_toBool₀_eq
    rw [toBool₀_ofBool₀, himp (toBool₀ vp) (toBool₀ vq)]
    have hAndWT : HolTerm.HasType sig [.bool, .bool] (HolTerm.andApp (.bvar 1) (.bvar 0)) .bool :=
      .app (.app (.const sig.isInstance_and) (.bvar rfl)) (.bvar rfl)
    have hRhsEq := evalTermOps_eqApp ops τ hτ ρ (.cons vq (.cons vp .nil)) hAndWT
      (.bvar rfl : HolTerm.HasType sig [.bool, .bool] (.bvar 1) .bool)
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq, hRhsEq]
    rw [evalTermOps_app_self ops τ hτ ρ (.cons vq (.cons vp .nil))
          (.bvar rfl : HolTerm.HasType sig [.bool, .bool] (.bvar 0) .bool),
        evalTermOps_app_self ops τ hτ ρ (.cons vq (.cons vp .nil))
          (.bvar rfl : HolTerm.HasType sig [.bool, .bool] (.bvar 1) .bool),
        evalTermOps_const_self,
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 1) (A := .bool) rfl,
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := .bool) rfl]
    simp only [evalConstOps, BEnvOps.get, toArr₀_ofArr₀]
    constructor
    · intro h; exact eq_of_toBool₀_eq (by simpa using h)
    · intro h; simpa using congrArg toBool₀ h
  | defForall A =>
    have hfa : ops.ValidDef .forall_ :=
      (hvalid .forall_).resolve_left (by simp [HOLLightDeriv.defLeaves])
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const (sig.isInstance_forall A))
      (holLightForallDef_wellTyped sig A)).mpr ?_
    rw [evalTermOps_const_self]
    apply eq_of_toArr₀_eq; funext vP
    have hL : toArr₀ (evalConstOps ops τ hτ (.logic .forall_) ((A.arr .bool).arr .bool)) vP =
        ofBool₀ (ops.opForall (denoteType StandardModel.canonical τ A)
          (fun x ↦ toBool₀ (toArr₀ vP x))) := by
      simp [evalConstOps]
    rw [hL, evalTermOps_abs_self]
    dsimp only
    apply eq_of_toBool₀_eq
    rw [toBool₀_ofBool₀]
    have hRhsEq := evalTermOps_eqApp ops τ hτ ρ (.cons vP .nil)
      (.bvar rfl : HolTerm.HasType sig [A.arr .bool] (.bvar 0) (A.arr .bool))
      (.abs (.const sig.isInstance_top) :
        HolTerm.HasType sig [A.arr .bool] (.abs A HolTerm.topConst) (A.arr .bool))
    refine Bool.eq_iff_iff.mpr ?_
    rw [hfa (denoteType StandardModel.canonical τ A) (fun x ↦ toBool₀ (toArr₀ vP x)), hRhsEq]
    rw [evalTermOps_bvar_self ops τ hτ ρ (.cons vP .nil) rfl]
    simp only [BEnvOps.get]
    constructor
    · intro h
      apply eq_of_toArr₀_eq; funext x
      rw [evalTermOps_abs_self]; dsimp only
      rw [evalTermOps_const_self]
      exact eq_of_toBool₀_eq (by
        simpa [evalConstOps] using congrFun h x)
    · intro h
      funext x
      have hx := congrFun (congrArg toArr₀ h) x
      rw [evalTermOps_abs_self] at hx; dsimp only at hx
      rw [evalTermOps_const_self] at hx
      simpa [evalConstOps] using congrArg toBool₀ hx
  | defExists A =>
    have hex : ops.ValidDef .exists_ :=
      (hvalid .exists_).resolve_left (by simp [HOLLightDeriv.defLeaves])
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const (sig.isInstance_exists A))
      (holExistsDef_wellTyped sig A)).mpr ?_
    rw [evalTermOps_const_self]
    apply eq_of_toArr₀_eq; funext vP
    have hL : toArr₀ (evalConstOps ops τ hτ (.logic .exists_) ((A.arr .bool).arr .bool)) vP =
        ofBool₀ (ops.opExists (denoteType StandardModel.canonical τ A)
          (fun x ↦ toBool₀ (toArr₀ vP x))) := by
      simp [evalConstOps]
    rw [hL, evalTermOps_abs_self]
    dsimp only
    apply eq_of_toBool₀_eq
    rw [toBool₀_ofBool₀,
      hex (denoteType StandardModel.canonical τ A) (fun x ↦ toBool₀ (toArr₀ vP x))]
    have hBodyQ : HolTerm.HasType sig [.bool, A.arr .bool]
        (HolTerm.impApp (HolTerm.forallAbs A (HolTerm.impApp (.app (.bvar 2) (.bvar 0)) (.bvar 1)))
          (.bvar 0)) .bool :=
      .app (.app (.const sig.isInstance_imp)
        (.app (.const (sig.isInstance_forall A))
          (.abs (.app (.app (.const sig.isInstance_imp) (.app (.bvar rfl) (.bvar rfl)))
            (.bvar rfl))))) (.bvar rfl)
    rw [evalTermOps_app_self ops τ hτ ρ (.cons vP .nil)
          (.abs hBodyQ), evalTermOps_const_self]
    simp only [evalConstOps, toArr₀_ofArr₀, toBool₀_ofBool₀]
    refine poly_op_eq ops.opForall (denoteType_bool StandardModel.canonical τ).symm
      (fun q₁ q₂ hq ↦ ?_)
    have hq' : q₁ = toBool₀ q₂ := by
      simpa [toBool₀] using
        eq_of_heq (hq.trans (cast_heq (denoteType_bool StandardModel.canonical τ) q₂).symm)
    subst hq'
    rw [evalTermOps_abs_self]
    dsimp only
    have hInner : HolTerm.HasType sig [A, .bool, A.arr .bool]
        (HolTerm.impApp (.app (.bvar 2) (.bvar 0)) (.bvar 1)) .bool :=
      .app (.app (.const sig.isInstance_imp) (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)
    rw [evalTermOps_app_self ops τ hτ ρ (.cons q₂ (.cons vP .nil))
          (.bvar rfl : HolTerm.HasType sig [.bool, A.arr .bool] (.bvar 0) .bool),
        evalTermOps_app_self ops τ hτ ρ (.cons q₂ (.cons vP .nil))
          (.app (.const (sig.isInstance_forall A)) (.abs hInner)),
        evalTermOps_const_self,
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := .bool) rfl]
    simp only [evalConstOps, BEnvOps.get, toArr₀_ofArr₀, toBool₀_ofBool₀]
    congr 1
    rw [evalTermOps_app_self ops τ hτ ρ (.cons q₂ (.cons vP .nil)) (.abs hInner),
      evalTermOps_const_self]
    simp only [evalConstOps, toArr₀_ofArr₀, toBool₀_ofBool₀]
    congr 1; funext x
    rw [evalTermOps_abs_self]
    dsimp only
    rw [evalTermOps_app_self ops τ hτ ρ (.cons x (.cons q₂ (.cons vP .nil)))
          (.bvar rfl : HolTerm.HasType sig [A, .bool, A.arr .bool] (.bvar 1) .bool),
        evalTermOps_app_self ops τ hτ ρ (.cons x (.cons q₂ (.cons vP .nil)))
          (.app (.bvar rfl) (.bvar rfl) :
            HolTerm.HasType sig [A, .bool, A.arr .bool] (.app (.bvar 2) (.bvar 0)) .bool),
        evalTermOps_const_self,
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 1) (A := .bool) rfl,
        evalTermOps_app_self ops τ hτ ρ (.cons x (.cons q₂ (.cons vP .nil)))
          (.bvar rfl : HolTerm.HasType sig [A, .bool, A.arr .bool] (.bvar 0) A),
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 2) (A := A.arr .bool) rfl,
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := A) rfl]
    simp [evalConstOps, BEnvOps.get]
  | defOr =>
    have hor : ops.ValidDef .or := (hvalid .or).resolve_left (by simp [HOLLightDeriv.defLeaves])
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const sig.isInstance_or)
      (holOrDef_wellTyped sig)).mpr ?_
    rw [evalTermOps_const_self]
    apply eq_of_toArr₀_eq; funext vp
    apply eq_of_toArr₀_eq; funext vq
    have hL : toArr₀ (toArr₀ (evalConstOps ops τ hτ (.logic .or)
        (HolType.bool.arr (HolType.bool.arr .bool))) vp) vq =
        ofBool₀ (ops.opOr (toBool₀ vp) (toBool₀ vq)) := by
      simp [evalConstOps]
    rw [hL, evalTermOps_abs_self, evalTermOps_abs_self]
    dsimp only
    apply eq_of_toBool₀_eq
    rw [toBool₀_ofBool₀, hor (toBool₀ vp) (toBool₀ vq)]
    have hBodyR : HolTerm.HasType sig [.bool, .bool, .bool]
        (HolTerm.impApp (HolTerm.impApp (.bvar 2) (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0))) .bool :=
      .app (.app (.const sig.isInstance_imp)
        (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
        (.app (.app (.const sig.isInstance_imp)
          (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl))) (.bvar rfl))
    rw [evalTermOps_app_self ops τ hτ ρ (.cons vq (.cons vp .nil)) (.abs hBodyR),
      evalTermOps_const_self]
    simp only [evalConstOps, toArr₀_ofArr₀, toBool₀_ofBool₀]
    refine poly_op_eq ops.opForall (denoteType_bool StandardModel.canonical τ).symm
      (fun r₁ r₂ hr ↦ ?_)
    have hr' : r₁ = toBool₀ r₂ := by
      simpa [toBool₀] using
        eq_of_heq (hr.trans (cast_heq (denoteType_bool StandardModel.canonical τ) r₂).symm)
    subst hr'
    rw [evalTermOps_abs_self]
    dsimp only
    have hPR : HolTerm.HasType sig [.bool, .bool, .bool]
        (HolTerm.impApp (.bvar 2) (.bvar 0)) .bool :=
      .app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)
    have hQR : HolTerm.HasType sig [.bool, .bool, .bool]
        (HolTerm.impApp (.bvar 1) (.bvar 0)) .bool :=
      .app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)
    have hQRR : HolTerm.HasType sig [.bool, .bool, .bool]
        (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)) .bool :=
      .app (.app (.const sig.isInstance_imp) hQR) (.bvar rfl)
    let β₃ := BEnvOps.cons r₂ (BEnvOps.cons vq (BEnvOps.cons vp .nil))
    rw [evalTermOps_app_self ops τ hτ ρ β₃ hQRR, evalTermOps_app_self ops τ hτ ρ β₃ hPR,
      evalTermOps_const_self]
    rw [evalTermOps_app_self ops τ hτ ρ β₃
        (.bvar rfl : HolTerm.HasType sig _ (.bvar 0) .bool),
      evalTermOps_app_self ops τ hτ ρ β₃
        (.bvar rfl : HolTerm.HasType sig _ (.bvar 2) .bool),
      evalTermOps_const_self]
    rw [evalTermOps_app_self ops τ hτ ρ β₃
        (.bvar rfl : HolTerm.HasType sig _ (.bvar 0) .bool),
      evalTermOps_app_self ops τ hτ ρ β₃ hQR, evalTermOps_const_self]
    rw [evalTermOps_app_self ops τ hτ ρ β₃
        (.bvar rfl : HolTerm.HasType sig _ (.bvar 0) .bool),
      evalTermOps_app_self ops τ hτ ρ β₃
        (.bvar rfl : HolTerm.HasType sig _ (.bvar 1) .bool),
      evalTermOps_const_self]
    simp [evalConstOps, evalTermOps_bvar_self, BEnvOps.get, β₃]
  | defBot =>
    have hbot : ops.ValidDef .bot := (hvalid .bot).resolve_left (by simp [HOLLightDeriv.defLeaves])
    simp only [LogicOps.ValidDef] at hbot
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const sig.isInstance_bot)
      (holBotDef_wellTyped sig)).mpr (eq_of_toBool₀_eq ?_)
    rw [evalTermOps_const_self]
    have hL : toBool₀ (evalConstOps ops τ hτ (.logic .bot) .bool) = ops.opBot := by
      simp [evalConstOps]
    rw [hL, hbot]
    have hR := evalBoolOps_forallBoolId ops τ hτ ρ
    simpa [evalBoolOps] using hR.symm
  | defNot =>
    have hnot : ops.ValidDef .not := (hvalid .not).resolve_left (by simp [HOLLightDeriv.defLeaves])
    intro τ hτ ρ _
    refine (evalTermOps_eqApp ops τ hτ ρ .nil (.const sig.isInstance_not)
      (holNotDef_wellTyped sig)).mpr ?_
    rw [evalTermOps_const_self]
    apply eq_of_toArr₀_eq; funext vp
    have hL : toArr₀ (evalConstOps ops τ hτ (.logic .not) (HolType.bool.arr .bool)) vp =
        ofBool₀ (ops.opNot (toBool₀ vp)) := by
      simp [evalConstOps]
    rw [hL, evalTermOps_abs_self]
    dsimp only
    apply eq_of_toBool₀_eq
    rw [toBool₀_ofBool₀, hnot (toBool₀ vp)]
    rw [evalTermOps_app_self ops τ hτ ρ (.cons vp .nil)
          (.const sig.isInstance_bot),
        evalTermOps_app_self ops τ hτ ρ (.cons vp .nil)
          (.bvar rfl : HolTerm.HasType sig [.bool] (.bvar 0) .bool),
        evalTermOps_const_self, evalTermOps_const_self,
        evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := .bool) rfl]
    simp [evalConstOps, BEnvOps.get]
  | @etaAx _ A B f hf =>
    intro τ hτ ρ _
    have hAbs : HolTerm.WellTyped sig (.abs A (.app f (.bvar 0))) (A.arr B) :=
      .abs (.app (by simpa using hf.weaken_append (B' := [A])) (.bvar rfl))
    refine (evalTermOps_eqApp ops τ hτ ρ .nil hAbs hf).mpr ?_
    apply eq_of_toArr₀_eq; funext v
    rw [evalTermOps_abs_self]
    dsimp only
    rw [evalTermOps_app_self ops τ hτ ρ (.cons v .nil)
      (.bvar rfl : HolTerm.HasType sig [A] (.bvar 0) A),
      evalTermOps_bvar_self ops τ hτ ρ _ (k := 0) (A := A) rfl]
    have hw := evalTermOps_weaken_append ops τ hτ ρ hf .nil (.cons v .nil)
    simpa [BEnvOps.append, BEnvOps.get] using congrFun (congrArg toArr₀ hw) v

end Papers.arxiv_2412_20973
