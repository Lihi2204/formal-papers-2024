module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Directed

/-!
# Judgements for Types and States

This module formalizes the simple type syntax, de Bruijn level typing contexts, Church-style
λ-terms, typing derivations, positive/negative/core types, the core fragment characterization, and
stage-indexed state judgements from Sections 1.2 and 3.1
of Matthias Eberl, *A Reflection Principle for Potential Infinite Models of Type Theory*
(`arXiv:2407.00220v1`).

## Main declarations

- `Ty` and `Ctx`: simple types `ρ ::= ι | ρ → σ` over a base-type carrier `Base`, and snoc-list
  typing contexts `Γ = (ρ₀, …, ρ_{n-1})` with `Ctx.length`, `Ctx.getAt`, and `Ctx.toList`.
- `Term` and `HasType`: Church-style λ-terms with de Bruijn level binders and `Type u`-valued
  typing derivations `r :^Γ ρ`, together with type and derivation uniqueness (`HasType.unique_ty`,
  `HasType.unique_heq`, `HasType.unique_deriv`).
- `IsPos`, `IsNeg`, `IsCore`, `IsPureProp`, and `NatBoolBase`: positive (`Typ⁺`), negative
  (`Typ⁻`), core (`Typᶜ`), and purely propositional (`Typ⁺ ∩ Typ⁻`) simple types, together with
  inclusion and intersection characterizations and concrete benchmark checks.
- `Ctx.IsCoreCtx`, `HasType.InCoreFragment`, `ctxArr`, `IsNeutral`, `IsBetaNormal`, and
  `HasType.AllSubIsCore`: the core-context condition, core-fragment derivations, iterated context
  arrows `Γ → σ`, unconditional forward core-arrow preservation, and exact characterizations for
  β-normal terms and arbitrary derivations.
- `TyIdx`, `CtxIdx`, `ctxIdxArr`, and `HasState`: product stage-index preorders `I_ρ` and `I_Γ`
  preserving nonemptiness and directedness, context stage lookup, and `Type (max u v)`-valued state
  judgement derivations `r :_C^i` via rules `(Var+)`, `(Var-)`, `(App)`, and `(Abs)`.

## Source correspondence

- Section 1.2: `Ty`, `Ctx`, `TyIdx`, `CtxIdx`.
- Section 3.1, typing rules `(Var)`, `(App)`, `(Abs)` and type uniqueness:
  `Term`, `HasType`, `HasType.unique_ty`, `HasType.unique_heq`, `HasType.unique_deriv`.
- Definition `\label{posnegdef}` and following remarks: `IsPos`, `IsNeg`, `IsCore`, `IsPureProp`,
  `IsPos.isCore`, `IsNeg.isCore`, `isPos_and_isNeg_iff_isPureProp`, `NatBoolBase`.
- Equation `(\ref{restconteq})` and unlabelled core-fragment lemma in Section 3.1:
  `Ctx.IsCoreCtx`, `HasType.InCoreFragment`, `ctxArr`, `isCore_ctxArr_iff`,
  `HasType.inCoreFragment_imp_isCore_ctxArr`,
  `HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal`,
  `HasType.inCoreFragment_iff_allSub_isCore`.
- Section 3.1 state judgement rules `(Var+)`, `(Var-)`, `(App)`, `(Abs)` and singleton-index
  remark: `HasState`, `CtxIdx.getAt_le_and_le_of_subsingleton`,
  `subsingleton_tyIdx_of_isPos_and_isNeg`.

## Formalization Notes

In the unlabelled Lemma of Section 3.1 (line 745 of `ReflPotInf.tex`, `arXiv:2407.00220v1`), the
forward implication from membership in the core fragment to `Γ → ρ ∈ Typᶜ` holds for all typing
derivations (`HasType.inCoreFragment_imp_isCore_ctxArr`), whereas the backward implication requires
β-normality (`HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal`) or requiring `Typᶜ` at
every subderivation (`HasType.inCoreFragment_iff_allSub_isCore`), since an `(App)` step in a
non-β-normal term can eliminate a non-core cut type (see `ErrataCounterexample.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u v

/-! ### Simple Types and Typing Contexts -/

/-- Simple types `ρ ::= ι | ρ → σ` generated from a type `Base` of base types. -/
inductive Ty (Base : Type u) : Type u where
  /-- Base type `ι`. -/
  | base : Base → Ty Base
  /-- Function type `ρ → σ`. -/
  | arr : Ty Base → Ty Base → Ty Base
  deriving DecidableEq

/-- Typing contexts `Γ = (ρ₀, …, ρ_{n-1})` represented as snoc-lists `()` and `Γ.ρ`. -/
inductive Ctx (Base : Type u) : Type u where
  /-- The empty typing context `()`. -/
  | nil : Ctx Base
  /-- Extension `Γ.ρ` of a typing context `Γ` by a type `ρ` at de Bruijn level `Γ.length`. -/
  | snoc : Ctx Base → Ty Base → Ctx Base
  deriving DecidableEq

namespace Ctx

/-- Number of variable bindings in a typing context `Γ`. -/
def length {Base : Type u} : Ctx Base → ℕ
  | .nil => 0
  | .snoc Γ _ => Γ.length + 1

@[simp]
theorem length_nil {Base : Type u} : (Ctx.nil (Base := Base)).length = 0 := rfl

@[simp]
theorem length_snoc {Base : Type u} (Γ : Ctx Base) (ρ : Ty Base) :
    (Γ.snoc ρ).length = Γ.length + 1 := rfl

/-- Lookup of the type `ρ_k` at de Bruijn level `k < Γ.length` in a typing context `Γ`. -/
def getAt {Base : Type u} : (Γ : Ctx Base) → (k : ℕ) → k < Γ.length → Ty Base
  | .nil, _, hk => absurd hk (Nat.not_lt_zero _)
  | .snoc Γ ρ, k, _ => if hlt : k < Γ.length then Γ.getAt k hlt else ρ

@[simp]
theorem getAt_snoc_eq {Base : Type u} (Γ : Ctx Base) (ρ : Ty Base)
    (hk : Γ.length < (Γ.snoc ρ).length) :
    (Γ.snoc ρ).getAt Γ.length hk = ρ := by
  simp [getAt]

@[simp]
theorem getAt_snoc_lt {Base : Type u} (Γ : Ctx Base) (ρ : Ty Base) {k : ℕ}
    (hlt : k < Γ.length) (hk : k < (Γ.snoc ρ).length) :
    (Γ.snoc ρ).getAt k hk = Γ.getAt k hlt := by
  simp [getAt, hlt]

/-- Conversion of a typing context `Γ = (ρ₀, …, ρ_{n-1})` to the list `[ρ₀, …, ρ_{n-1}]`. -/
def toList {Base : Type u} : Ctx Base → List (Ty Base)
  | .nil => []
  | .snoc Γ ρ => Γ.toList ++ [ρ]

@[simp]
theorem toList_nil {Base : Type u} : (Ctx.nil (Base := Base)).toList = [] := rfl

@[simp]
theorem toList_snoc {Base : Type u} (Γ : Ctx Base) (ρ : Ty Base) :
    (Γ.snoc ρ).toList = Γ.toList ++ [ρ] := rfl

@[simp]
theorem length_toList {Base : Type u} (Γ : Ctx Base) : Γ.toList.length = Γ.length := by
  induction Γ with
  | nil => rfl
  | snoc Γ _ ih => simp [ih]

/-- Indexing the list view of `Γ` at `k` agrees with context lookup `Γ.getAt k`. -/
@[simp]
theorem getElem_toList {Base : Type u} (Γ : Ctx Base) (k : ℕ) (hk : k < Γ.toList.length) :
    Γ.toList[k] = Γ.getAt k (Γ.length_toList ▸ hk) := by
  induction Γ with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | snoc Γ ρ ih =>
    simp only [toList_snoc]
    by_cases hlt : k < Γ.length
    · have hlt' : k < Γ.toList.length := by simpa using hlt
      rw [List.getElem_append_left hlt', ih hlt', getAt_snoc_lt Γ ρ hlt]
    · have hlen : k < Γ.length + 1 := by simpa using hk
      have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hlen) (Nat.not_lt.mp hlt)
      subst heq
      have hge : Γ.toList.length ≤ Γ.length := by simp
      simp [List.getElem_append_right hge]

end Ctx

/-! ### Church-Style Terms and Typing Judgements -/

/-- Church-style simply typed λ-terms `r ::= x_k | r s | λ x_n : ρ. r` using de Bruijn levels. -/
inductive Term (Base : Type u) : Type u where
  /-- Variable `x_k` at de Bruijn level `k`. -/
  | var : ℕ → Term Base
  /-- Application `r s`. -/
  | app : Term Base → Term Base → Term Base
  /-- Explicit Church-style λ-abstraction `λ x_n : ρ. r`. -/
  | lam : ℕ → Ty Base → Term Base → Term Base
  deriving DecidableEq

/-- Typing derivation `r :^Γ ρ` in the simply typed λ-calculus with de Bruijn level contexts.
Valued in `Type u` so downstream semantic evaluations compute by structural recursion on the
derivation tree. -/
inductive HasType {Base : Type u} : Ctx Base → Term Base → Ty Base → Type u where
  /-- Rule `(Var)`: `x_k :^Γ ρ_k` for `k < |Γ|`. -/
  | var {Γ : Ctx Base} {k : ℕ} (hk : k < Γ.length) : HasType Γ (.var k) (Γ.getAt k hk)
  /-- Rule `(App)`: from `r :^Γ ρ → σ` and `s :^Γ ρ` infer `r s :^Γ σ`. -/
  | app {Γ : Ctx Base} {r s : Term Base} {ρ σ : Ty Base} :
      HasType Γ r (.arr ρ σ) → HasType Γ s ρ → HasType Γ (.app r s) σ
  /-- Rule `(Abs)`: from `r :^{Γ.ρ} σ` infer `λ x_{|Γ|} : ρ. r :^Γ ρ → σ`. -/
  | lam {Γ : Ctx Base} {r : Term Base} {ρ σ : Ty Base} :
      HasType (Γ.snoc ρ) r σ → HasType Γ (.lam Γ.length ρ r) (.arr ρ σ)

/-- Uniqueness of types: a Church-style term `r` has at most one type in a given context `Γ`. -/
theorem HasType.unique_ty {Base : Type u} {Γ : Ctx Base} {r : Term Base} {ρ₁ ρ₂ : Ty Base}
    (d₁ : HasType Γ r ρ₁) (d₂ : HasType Γ r ρ₂) : ρ₁ = ρ₂ := by
  induction d₁ generalizing ρ₂ with
  | var hk₁ =>
    cases d₂ with
    | var hk₂ => rfl
  | app d₁f _ ihf _ =>
    cases d₂ with
    | app d₂f _ =>
      injection ihf d₂f with _ hσ
  | lam d₁b ihb =>
    cases d₂ with
    | lam d₂b =>
      exact congrArg (Ty.arr _) (ihb d₂b)

/-- Uniqueness of typing derivations up to heterogeneous equality across equal inferred types. -/
theorem HasType.unique_heq {Base : Type u} {Γ : Ctx Base} {r : Term Base} {ρ₁ ρ₂ : Ty Base}
    (d₁ : HasType Γ r ρ₁) (d₂ : HasType Γ r ρ₂) : d₁ ≍ d₂ := by
  induction d₁ generalizing ρ₂ with
  | var hk₁ =>
    cases d₂ with
    | var hk₂ => rfl
  | app d₁f d₁a ihf iha =>
    cases d₂ with
    | app d₂f d₂a =>
      have hty := d₁f.unique_ty d₂f
      injection hty with hρ hσ
      subst hρ hσ
      cases eq_of_heq (ihf d₂f)
      cases eq_of_heq (iha d₂a)
      rfl
  | lam d₁b ihb =>
    cases d₂ with
    | lam d₂b =>
      have hσ := d₁b.unique_ty d₂b
      subst hσ
      cases eq_of_heq (ihb d₂b)
      rfl

/-- Uniqueness of typing derivations for a fixed context `Γ`, term `r`, and type `ρ`. -/
theorem HasType.unique_deriv {Base : Type u} {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base}
    (d₁ d₂ : HasType Γ r ρ) : d₁ = d₂ :=
  eq_of_heq (d₁.unique_heq d₂)

/-- Every typing judgement `HasType Γ r ρ` has at most one derivation tree. -/
instance instSubsingletonHasType {Base : Type u} {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base} :
    Subsingleton (HasType Γ r ρ) :=
  ⟨HasType.unique_deriv⟩

/-! ### Positive, Negative, Core, and Purely Propositional Types -/

mutual

/-- Positive simple types `ρ⁺ ::= ι | ρ⁻ → ρ⁺` relative to a distinguished proposition base type
`boolTy`. -/
inductive IsPos {Base : Type u} (boolTy : Base) : Ty Base → Prop where
  /-- Every base type `ι` is positive. -/
  | base (ι : Base) : IsPos boolTy (.base ι)
  /-- An arrow `ρ → σ` is positive when `ρ` is negative and `σ` is positive. -/
  | arr {ρ σ : Ty Base} : IsNeg boolTy ρ → IsPos boolTy σ → IsPos boolTy (.arr ρ σ)

/-- Negative simple types `ρ⁻ ::= prop | ρ⁺ → ρ⁻` relative to a distinguished proposition base type
`boolTy`. -/
inductive IsNeg {Base : Type u} (boolTy : Base) : Ty Base → Prop where
  /-- The distinguished proposition base type `boolTy` is negative. -/
  | prop : IsNeg boolTy (.base boolTy)
  /-- An arrow `ρ → σ` is negative when `ρ` is positive and `σ` is negative. -/
  | arr {ρ σ : Ty Base} : IsPos boolTy ρ → IsNeg boolTy σ → IsNeg boolTy (.arr ρ σ)

end

@[simp]
theorem isPos_base {Base : Type u} (boolTy ι : Base) : IsPos boolTy (.base ι) :=
  .base ι

@[simp]
theorem isPos_arr_iff {Base : Type u} (boolTy : Base) (ρ σ : Ty Base) :
    IsPos boolTy (.arr ρ σ) ↔ IsNeg boolTy ρ ∧ IsPos boolTy σ :=
  ⟨fun h ↦ by cases h with | arr hρ hσ => exact ⟨hρ, hσ⟩, fun ⟨hρ, hσ⟩ ↦ .arr hρ hσ⟩

@[simp]
theorem isNeg_base_iff {Base : Type u} (boolTy ι : Base) :
    IsNeg boolTy (.base ι) ↔ ι = boolTy :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .prop⟩

@[simp]
theorem isNeg_arr_iff {Base : Type u} (boolTy : Base) (ρ σ : Ty Base) :
    IsNeg boolTy (.arr ρ σ) ↔ IsPos boolTy ρ ∧ IsNeg boolTy σ :=
  ⟨fun h ↦ by cases h with | arr hρ hσ => exact ⟨hρ, hσ⟩, fun ⟨hρ, hσ⟩ ↦ .arr hρ hσ⟩

/-- Core simple types `ρᶜ ::= ι | ρ⁺ → ρᶜ | ρ⁻ → ρᶜ` whose iterated domain arguments are each
positive or negative. -/
inductive IsCore {Base : Type u} (boolTy : Base) : Ty Base → Prop where
  /-- Every base type `ι` is a core type. -/
  | base (ι : Base) : IsCore boolTy (.base ι)
  /-- An arrow with positive domain and core codomain is a core type. -/
  | arr_pos {ρ σ : Ty Base} : IsPos boolTy ρ → IsCore boolTy σ → IsCore boolTy (.arr ρ σ)
  /-- An arrow with negative domain and core codomain is a core type. -/
  | arr_neg {ρ σ : Ty Base} : IsNeg boolTy ρ → IsCore boolTy σ → IsCore boolTy (.arr ρ σ)

@[simp]
theorem isCore_base {Base : Type u} (boolTy ι : Base) : IsCore boolTy (.base ι) :=
  .base ι

@[simp]
theorem isCore_arr_iff {Base : Type u} (boolTy : Base) (ρ σ : Ty Base) :
    IsCore boolTy (.arr ρ σ) ↔ (IsPos boolTy ρ ∨ IsNeg boolTy ρ) ∧ IsCore boolTy σ := by
  constructor
  · rintro (_ | ⟨hρ, hσ⟩ | ⟨hρ, hσ⟩)
    · exact ⟨.inl hρ, hσ⟩
    · exact ⟨.inr hρ, hσ⟩
  · rintro ⟨hρ | hρ, hσ⟩
    · exact .arr_pos hρ hσ
    · exact .arr_neg hρ hσ

private theorem isPos_and_isNeg_imp_isCore {Base : Type u} (boolTy : Base) :
    ∀ ρ : Ty Base, (IsPos boolTy ρ → IsCore boolTy ρ) ∧ (IsNeg boolTy ρ → IsCore boolTy ρ)
  | .base ι => ⟨fun _ ↦ .base ι, fun _ ↦ .base ι⟩
  | .arr ρ σ =>
    let ih := isPos_and_isNeg_imp_isCore boolTy σ
    ⟨fun h ↦ by
      obtain ⟨hρ, hσ⟩ := isPos_arr_iff boolTy ρ σ |>.mp h
      exact .arr_neg hρ (ih.1 hσ),
     fun h ↦ by
      obtain ⟨hρ, hσ⟩ := isNeg_arr_iff boolTy ρ σ |>.mp h
      exact .arr_pos hρ (ih.2 hσ)⟩

/-- Every positive type is a core type (`Typ⁺ ⊆ Typᶜ`). -/
theorem IsPos.isCore {Base : Type u} {boolTy : Base} {ρ : Ty Base} (h : IsPos boolTy ρ) :
    IsCore boolTy ρ :=
  (isPos_and_isNeg_imp_isCore boolTy ρ).1 h

/-- Every negative type is a core type (`Typ⁻ ⊆ Typᶜ`). -/
theorem IsNeg.isCore {Base : Type u} {boolTy : Base} {ρ : Ty Base} (h : IsNeg boolTy ρ) :
    IsCore boolTy ρ :=
  (isPos_and_isNeg_imp_isCore boolTy ρ).2 h

/-- Purely propositional simple types generated solely from `boolTy` and function arrows:
`ρ ::= prop | ρ → ρ`. -/
inductive IsPureProp {Base : Type u} (boolTy : Base) : Ty Base → Prop where
  /-- The proposition base type `boolTy` is purely propositional. -/
  | prop : IsPureProp boolTy (.base boolTy)
  /-- Arrows between purely propositional types are purely propositional. -/
  | arr {ρ σ : Ty Base} :
      IsPureProp boolTy ρ → IsPureProp boolTy σ → IsPureProp boolTy (.arr ρ σ)

@[simp]
theorem isPureProp_base_iff {Base : Type u} (boolTy ι : Base) :
    IsPureProp boolTy (.base ι) ↔ ι = boolTy :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .prop⟩

@[simp]
theorem isPureProp_arr_iff {Base : Type u} (boolTy : Base) (ρ σ : Ty Base) :
    IsPureProp boolTy (.arr ρ σ) ↔ IsPureProp boolTy ρ ∧ IsPureProp boolTy σ :=
  ⟨fun h ↦ by cases h with | arr hρ hσ => exact ⟨hρ, hσ⟩, fun ⟨hρ, hσ⟩ ↦ .arr hρ hσ⟩

/-- Characterization of `Typ⁺ ∩ Typ⁻`: a type is simultaneously positive and negative if and only
if it is built purely from `boolTy` and `→`. -/
theorem isPos_and_isNeg_iff_isPureProp {Base : Type u} (boolTy : Base) (ρ : Ty Base) :
    IsPos boolTy ρ ∧ IsNeg boolTy ρ ↔ IsPureProp boolTy ρ := by
  induction ρ with
  | base ι => simp
  | arr ρ σ ihρ ihσ =>
    simp only [isPos_arr_iff, isNeg_arr_iff, isPureProp_arr_iff, ← ihρ, ← ihσ]
    tauto

/-- Canonical two-base-type carrier consisting of `prop` and `nat` for concrete examples. -/
inductive NatBoolBase : Type where
  /-- Classical Boolean proposition base type `prop`. -/
  | prop : NatBoolBase
  /-- Natural-number base type `nat`. -/
  | nat : NatBoolBase
  deriving DecidableEq

/-- Concrete polarity check: `nat` is positive and not negative. -/
theorem natBool_nat_polarity :
    IsPos NatBoolBase.prop (.base .nat) ∧ ¬ IsNeg NatBoolBase.prop (.base .nat) := by
  simp

/-- Concrete polarity check: `nat → nat → prop` is negative and not positive. -/
theorem natBool_rel2_polarity :
    IsNeg NatBoolBase.prop (.arr (.base .nat) (.arr (.base .nat) (.base .prop))) ∧
      ¬ IsPos NatBoolBase.prop (.arr (.base .nat) (.arr (.base .nat) (.base .prop))) := by
  simp

/-- Concrete polarity check: `prop → prop` is both positive and negative. -/
theorem natBool_prop_endo_polarity :
    IsPos NatBoolBase.prop (.arr (.base .prop) (.base .prop)) ∧
      IsNeg NatBoolBase.prop (.arr (.base .prop) (.base .prop)) := by
  simp

/-- Concrete polarity check: `nat → nat` is neither positive nor negative, yet belongs to `Typᶜ`. -/
theorem natBool_nat_endo_polarity :
    ¬ IsPos NatBoolBase.prop (.arr (.base .nat) (.base .nat)) ∧
      ¬ IsNeg NatBoolBase.prop (.arr (.base .nat) (.base .nat)) ∧
      IsCore NatBoolBase.prop (.arr (.base .nat) (.base .nat)) := by
  simp

/-! ### Core Fragment and Iterated Context Arrows -/

/-- Core context restriction: every type `ρ_k` in `Γ` is positive or negative. -/
def Ctx.IsCoreCtx {Base : Type u} (boolTy : Base) : Ctx Base → Prop
  | .nil => True
  | .snoc Γ ρ => Γ.IsCoreCtx boolTy ∧ (IsPos boolTy ρ ∨ IsNeg boolTy ρ)

@[simp]
theorem Ctx.isCoreCtx_nil {Base : Type u} (boolTy : Base) :
    (Ctx.nil (Base := Base)).IsCoreCtx boolTy :=
  trivial

@[simp]
theorem Ctx.isCoreCtx_snoc {Base : Type u} (boolTy : Base) (Γ : Ctx Base) (ρ : Ty Base) :
    (Γ.snoc ρ).IsCoreCtx boolTy ↔ Γ.IsCoreCtx boolTy ∧ (IsPos boolTy ρ ∨ IsNeg boolTy ρ) :=
  Iff.rfl

/-- Pointwise variable-lookup characterization of core contexts: `Γ` is a core context if and only
if every `Γ.getAt k hk` is positive or negative. -/
theorem Ctx.isCoreCtx_iff_forall_getAt {Base : Type u} (boolTy : Base) (Γ : Ctx Base) :
    Γ.IsCoreCtx boolTy ↔
      ∀ k (hk : k < Γ.length), IsPos boolTy (Γ.getAt k hk) ∨ IsNeg boolTy (Γ.getAt k hk) := by
  induction Γ with
  | nil =>
    simp only [isCoreCtx_nil, length_nil, true_iff]
    intro _ hk
    exact absurd hk (Nat.not_lt_zero _)
  | snoc Γ ρ ih =>
    simp only [isCoreCtx_snoc, ih, length_snoc]
    constructor
    · rintro ⟨hΓ, hρ⟩ k hk
      by_cases hlt : k < Γ.length
      · rw [Ctx.getAt_snoc_lt Γ ρ hlt hk]
        exact hΓ k hlt
      · have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
        subst heq
        rw [Ctx.getAt_snoc_eq Γ ρ hk]
        exact hρ
    · intro h
      refine ⟨fun k hlt ↦ ?_, ?_⟩
      · have hk := Nat.lt_succ_of_lt hlt
        simpa [Ctx.getAt_snoc_lt Γ ρ hlt hk] using h k hk
      · have hk := Nat.lt_succ_self Γ.length
        simpa [Ctx.getAt_snoc_eq Γ ρ hk] using h Γ.length hk

/-- Membership of a typing derivation in the core fragment: every context occurring at a node of
the derivation tree satisfies `Ctx.IsCoreCtx`. -/
def HasType.InCoreFragment {Base : Type u} (boolTy : Base) :
    {Γ : Ctx Base} → {r : Term Base} → {ρ : Ty Base} → HasType Γ r ρ → Prop
  | Γ, _, _, .var _ => Γ.IsCoreCtx boolTy
  | Γ, _, _, .app d₁ d₂ =>
    Γ.IsCoreCtx boolTy ∧ d₁.InCoreFragment boolTy ∧ d₂.InCoreFragment boolTy
  | Γ, _, _, .lam d => Γ.IsCoreCtx boolTy ∧ d.InCoreFragment boolTy

/-- Any typing derivation in the core fragment has a core root context. -/
theorem HasType.InCoreFragment.isCoreCtx {Base : Type u} {boolTy : Base} {Γ : Ctx Base}
    {r : Term Base} {ρ : Ty Base} {d : HasType Γ r ρ} (h : d.InCoreFragment boolTy) :
    Γ.IsCoreCtx boolTy := by
  cases d with
  | var _ => exact h
  | app _ _ => exact h.1
  | lam _ => exact h.1

@[simp]
theorem HasType.inCoreFragment_var {Base : Type u} (boolTy : Base) {Γ : Ctx Base} {k : ℕ}
    (hk : k < Γ.length) :
    (HasType.var hk).InCoreFragment boolTy ↔ Γ.IsCoreCtx boolTy :=
  Iff.rfl

@[simp]
theorem HasType.inCoreFragment_app {Base : Type u} (boolTy : Base) {Γ : Ctx Base}
    {r s : Term Base} {ρ σ : Ty Base}
    (d₁ : HasType Γ r (.arr ρ σ)) (d₂ : HasType Γ s ρ) :
    (HasType.app d₁ d₂).InCoreFragment boolTy ↔
      d₁.InCoreFragment boolTy ∧ d₂.InCoreFragment boolTy :=
  ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.isCoreCtx, h₁, h₂⟩⟩

@[simp]
theorem HasType.inCoreFragment_lam {Base : Type u} (boolTy : Base) {Γ : Ctx Base}
    {r : Term Base} {ρ σ : Ty Base} (d : HasType (Γ.snoc ρ) r σ) :
    (HasType.lam d).InCoreFragment boolTy ↔ d.InCoreFragment boolTy :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.isCoreCtx.1, h⟩⟩

/-- Iterated arrow type `Γ → σ` folded from right to left across a snoc-context `Γ`:
`() → σ := σ` and `(Γ.ρ) → σ := Γ → (ρ → σ)`. -/
def ctxArr {Base : Type u} : Ctx Base → Ty Base → Ty Base
  | .nil, σ => σ
  | .snoc Γ ρ, σ => ctxArr Γ (.arr ρ σ)

@[simp]
theorem ctxArr_nil {Base : Type u} (σ : Ty Base) : ctxArr .nil σ = σ := rfl

@[simp]
theorem ctxArr_snoc {Base : Type u} (Γ : Ctx Base) (ρ σ : Ty Base) :
    ctxArr (Γ.snoc ρ) σ = ctxArr Γ (.arr ρ σ) := rfl

/-- An iterated context arrow `Γ → σ` belongs to `Typᶜ` if and only if `Γ` is a core context and
`σ` belongs to `Typᶜ`. -/
theorem isCore_ctxArr_iff {Base : Type u} (boolTy : Base) (Γ : Ctx Base) (σ : Ty Base) :
    IsCore boolTy (ctxArr Γ σ) ↔ Γ.IsCoreCtx boolTy ∧ IsCore boolTy σ := by
  induction Γ generalizing σ with
  | nil => simp
  | snoc Γ ρ ih =>
    simp only [ctxArr_snoc, ih, isCore_arr_iff, Ctx.isCoreCtx_snoc, and_assoc]

/-- Forward direction of the core-fragment characterization: every typing derivation `d` in the
core fragment satisfies `ctxArr Γ ρ ∈ Typᶜ`. -/
theorem HasType.inCoreFragment_imp_isCore_ctxArr {Base : Type u} {boolTy : Base}
    {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base} {d : HasType Γ r ρ}
    (h : d.InCoreFragment boolTy) : IsCore boolTy (ctxArr Γ ρ) := by
  induction d with
  | @var Γ k hk =>
    rw [isCore_ctxArr_iff]
    refine ⟨h, ?_⟩
    rcases (Ctx.isCoreCtx_iff_forall_getAt boolTy Γ).mp h k hk with hp | hn
    · exact hp.isCore
    · exact hn.isCore
  | @app Γ r s τ σ d₁ _ ih₁ _ =>
    have h₁ := (isCore_ctxArr_iff boolTy Γ (.arr τ σ)).mp (ih₁ h.2.1)
    exact (isCore_ctxArr_iff boolTy Γ σ).mpr ⟨h₁.1, ((isCore_arr_iff boolTy τ σ).mp h₁.2).2⟩
  | lam _ ih =>
    exact ih h.2

mutual

/-- Neutral λ-terms: variables applied to a spine of β-normal arguments. -/
inductive IsNeutral {Base : Type u} : Term Base → Prop where
  /-- Every variable is neutral. -/
  | var (k : ℕ) : IsNeutral (.var k)
  /-- Applying a neutral term to a β-normal term yields a neutral term. -/
  | app {r s : Term Base} : IsNeutral r → IsBetaNormal s → IsNeutral (.app r s)

/-- β-normal λ-terms: neutral terms and λ-abstractions with β-normal bodies. -/
inductive IsBetaNormal {Base : Type u} : Term Base → Prop where
  /-- Every neutral term is β-normal. -/
  | neutral {r : Term Base} : IsNeutral r → IsBetaNormal r
  /-- A λ-abstraction is β-normal when its body is β-normal. -/
  | lam (n : ℕ) (ρ : Ty Base) {r : Term Base} : IsBetaNormal r → IsBetaNormal (.lam n ρ r)

end

@[simp]
theorem isNeutral_var {Base : Type u} (k : ℕ) : IsNeutral (Base := Base) (.var k) :=
  .var k

@[simp]
theorem isNeutral_app_iff {Base : Type u} (r s : Term Base) :
    IsNeutral (.app r s) ↔ IsNeutral r ∧ IsBetaNormal s :=
  ⟨fun h ↦ by cases h with | app hr hs => exact ⟨hr, hs⟩, fun ⟨hr, hs⟩ ↦ .app hr hs⟩

@[simp]
theorem not_isNeutral_lam {Base : Type u} (n : ℕ) (ρ : Ty Base) (r : Term Base) :
    ¬ IsNeutral (.lam n ρ r) :=
  fun h ↦ nomatch h

@[simp]
theorem isBetaNormal_var {Base : Type u} (k : ℕ) : IsBetaNormal (Base := Base) (.var k) :=
  .neutral (.var k)

@[simp]
theorem isBetaNormal_app_iff {Base : Type u} (r s : Term Base) :
    IsBetaNormal (.app r s) ↔ IsNeutral r ∧ IsBetaNormal s := by
  constructor
  · intro h
    cases h with
    | neutral hn => exact (isNeutral_app_iff r s).mp hn
  · exact fun ⟨hr, hs⟩ ↦ .neutral (.app hr hs)

@[simp]
theorem isBetaNormal_lam_iff {Base : Type u} (n : ℕ) (ρ : Ty Base) (r : Term Base) :
    IsBetaNormal (.lam n ρ r) ↔ IsBetaNormal r := by
  constructor
  · intro h
    cases h with
    | neutral hn => exact nomatch hn
    | lam _ _ hr => exact hr
  · exact .lam n ρ

private theorem inCoreFragment_aux_of_normal {Base : Type u} (boolTy : Base) :
    ∀ {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base} (d : HasType Γ r ρ),
      (IsNeutral r → Γ.IsCoreCtx boolTy → d.InCoreFragment boolTy ∧ IsCore boolTy ρ) ∧
      (IsBetaNormal r → IsCore boolTy (ctxArr Γ ρ) → d.InCoreFragment boolTy)
  | Γ, _, _, .var hk =>
    ⟨fun _ hΓ ↦
      ⟨hΓ, by
        rcases (Ctx.isCoreCtx_iff_forall_getAt boolTy Γ).mp hΓ _ hk with hp | hn
        · exact hp.isCore
        · exact hn.isCore⟩,
     fun _ hc ↦ ((isCore_ctxArr_iff boolTy Γ _).mp hc).1⟩
  | Γ, _, _, .app (ρ := τ) (σ := σ) d₁ d₂ =>
    let ih₁ := inCoreFragment_aux_of_normal boolTy d₁
    let ih₂ := inCoreFragment_aux_of_normal boolTy d₂
    have hneut : IsNeutral _ → Γ.IsCoreCtx boolTy →
        (HasType.app d₁ d₂).InCoreFragment boolTy ∧ IsCore boolTy σ := by
      intro hn hΓ
      obtain ⟨hn₁, hb₂⟩ := (isNeutral_app_iff _ _).mp hn
      obtain ⟨hc₁, harr⟩ := ih₁.1 hn₁ hΓ
      obtain ⟨hτ_pn, hσ⟩ := (isCore_arr_iff boolTy τ σ).mp harr
      have hτ : IsCore boolTy τ := hτ_pn.elim IsPos.isCore IsNeg.isCore
      have hc₂ := ih₂.2 hb₂ ((isCore_ctxArr_iff boolTy Γ τ).mpr ⟨hΓ, hτ⟩)
      exact ⟨⟨hΓ, hc₁, hc₂⟩, hσ⟩
    ⟨hneut, fun hb hc ↦ by
      have hn : IsNeutral _ := (isBetaNormal_app_iff _ _).mp hb |>.elim .app
      exact (hneut hn ((isCore_ctxArr_iff boolTy Γ σ).mp hc).1).1⟩
  | Γ, _, _, .lam d₀ =>
    let ih₀ := inCoreFragment_aux_of_normal boolTy d₀
    ⟨fun hn _ ↦ (nomatch hn),
     fun hb hc ↦ by
      have hb₀ := (isBetaNormal_lam_iff _ _ _).mp hb
      have hΓ := ((isCore_ctxArr_iff boolTy Γ _).mp hc).1
      exact ⟨hΓ, ih₀.2 hb₀ hc⟩⟩

/-- Sharp β-normal characterization of the core fragment: a β-normal typed term `d : r :^Γ ρ`
belongs to the core fragment if and only if `ctxArr Γ ρ ∈ Typᶜ`. -/
theorem HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal {Base : Type u}
    (boolTy : Base) {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base}
    (hn : IsBetaNormal r) (d : HasType Γ r ρ) :
    d.InCoreFragment boolTy ↔ IsCore boolTy (ctxArr Γ ρ) :=
  ⟨HasType.inCoreFragment_imp_isCore_ctxArr, (inCoreFragment_aux_of_normal boolTy d).2 hn⟩

/-- Subderivation core predicate requiring `ctxArr Γ' ρ' ∈ Typᶜ` at every node `d' : r' :^{Γ'} ρ'`
of a typing derivation. -/
def HasType.AllSubIsCore {Base : Type u} (boolTy : Base) :
    {Γ : Ctx Base} → {r : Term Base} → {ρ : Ty Base} → HasType Γ r ρ → Prop
  | Γ, _, _, .var hk => IsCore boolTy (ctxArr Γ (Γ.getAt _ hk))
  | Γ, _, ρ, .app d₁ d₂ =>
    IsCore boolTy (ctxArr Γ ρ) ∧ d₁.AllSubIsCore boolTy ∧ d₂.AllSubIsCore boolTy
  | Γ, _, _, .lam (ρ := ρ) (σ := σ) d =>
    IsCore boolTy (ctxArr Γ (.arr ρ σ)) ∧ d.AllSubIsCore boolTy

/-- Exact subderivation characterization of the core fragment for arbitrary (possibly non-β-normal)
typing derivations: `d` lies in the core fragment if and only if `ctxArr Γ' ρ' ∈ Typᶜ` holds at
every subderivation of `d`. -/
theorem HasType.inCoreFragment_iff_allSub_isCore {Base : Type u} (boolTy : Base)
    {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base} (d : HasType Γ r ρ) :
    d.InCoreFragment boolTy ↔ d.AllSubIsCore boolTy := by
  induction d with
  | @var Γ k hk =>
    simp only [InCoreFragment, AllSubIsCore, isCore_ctxArr_iff, iff_self_and]
    intro hΓ
    rcases (Ctx.isCoreCtx_iff_forall_getAt boolTy Γ).mp hΓ k hk with hp | hn
    · exact hp.isCore
    · exact hn.isCore
  | app d₁ d₂ ih₁ ih₂ =>
    constructor
    · intro h
      exact ⟨HasType.inCoreFragment_imp_isCore_ctxArr h, ih₁.mp h.2.1, ih₂.mp h.2.2⟩
    · rintro ⟨hc, h₁, h₂⟩
      exact ⟨((isCore_ctxArr_iff boolTy _ _).mp hc).1, ih₁.mpr h₁, ih₂.mpr h₂⟩
  | lam d₀ ih =>
    constructor
    · intro h
      exact ⟨HasType.inCoreFragment_imp_isCore_ctxArr h, ih.mp h.2⟩
    · rintro ⟨hc, h₀⟩
      exact ⟨((isCore_ctxArr_iff boolTy _ _).mp hc).1, ih.mpr h₀⟩

/-! ### Stage Index Preorders and State Judgements -/

/-- Stage index carrier `I_ρ` of a simple type `ρ`, extending `baseIdx : Base → Type v` to arrow
types via Cartesian products `I_{ρ → σ} = I_ρ × I_σ`. -/
def TyIdx {Base : Type u} (baseIdx : Base → Type v) : Ty Base → Type v
  | .base ι => baseIdx ι
  | .arr ρ σ => TyIdx baseIdx ρ × TyIdx baseIdx σ

/-- Product stage preorder on `TyIdx baseIdx ρ` lifted from `[∀ ι, Preorder (baseIdx ι)]`. -/
instance instPreorderTyIdx {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Preorder (baseIdx ι)] : (ρ : Ty Base) → Preorder (TyIdx baseIdx ρ)
  | .base ι => inferInstanceAs (Preorder (baseIdx ι))
  | .arr ρ σ =>
    @Prod.instPreorder (TyIdx baseIdx ρ) (TyIdx baseIdx σ)
      (instPreorderTyIdx ρ) (instPreorderTyIdx σ)

/-- Nonemptiness of `TyIdx baseIdx ρ` when every base index set is nonempty. -/
instance instNonemptyTyIdx {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Nonempty (baseIdx ι)] : (ρ : Ty Base) → Nonempty (TyIdx baseIdx ρ)
  | .base ι => inferInstanceAs (Nonempty (baseIdx ι))
  | .arr ρ σ => @instNonemptyProd _ _ (instNonemptyTyIdx ρ) (instNonemptyTyIdx σ)

/-- Directedness of `TyIdx baseIdx ρ` when every base index preorder is directed. -/
instance instIsDirectedTyIdx {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Preorder (baseIdx ι)] [∀ ι, IsDirected (baseIdx ι) (· ≤ ·)] :
    (ρ : Ty Base) → IsDirected (TyIdx baseIdx ρ) (· ≤ ·)
  | .base ι => inferInstanceAs (IsDirected (baseIdx ι) (· ≤ ·))
  | .arr ρ σ =>
    ⟨fun a b ↦
      let ⟨c₁, ha₁, hb₁⟩ := (instIsDirectedTyIdx ρ).directed a.1 b.1
      let ⟨c₂, ha₂, hb₂⟩ := (instIsDirectedTyIdx σ).directed a.2 b.2
      ⟨(c₁, c₂), ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩⟩

/-- State context carrier `I_Γ = I_{ρ₀} × … × I_{ρ_{n-1}}` for a typing context `Γ`. -/
def CtxIdx {Base : Type u} (baseIdx : Base → Type v) : Ctx Base → Type v
  | .nil => PUnit.{v + 1}
  | .snoc Γ ρ => CtxIdx baseIdx Γ × TyIdx baseIdx ρ

/-- Product stage preorder on state contexts `CtxIdx baseIdx Γ`. -/
instance instPreorderCtxIdx {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Preorder (baseIdx ι)] : (Γ : Ctx Base) → Preorder (CtxIdx baseIdx Γ)
  | .nil => inferInstanceAs (Preorder PUnit.{v + 1})
  | .snoc Γ ρ =>
    @Prod.instPreorder (CtxIdx baseIdx Γ) (TyIdx baseIdx ρ)
      (instPreorderCtxIdx Γ) (instPreorderTyIdx ρ)

/-- Nonemptiness of state contexts `CtxIdx baseIdx Γ` when every base index set is nonempty. -/
instance instNonemptyCtxIdx {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Nonempty (baseIdx ι)] : (Γ : Ctx Base) → Nonempty (CtxIdx baseIdx Γ)
  | .nil => ⟨PUnit.unit⟩
  | .snoc Γ ρ => @instNonemptyProd _ _ (instNonemptyCtxIdx Γ) (instNonemptyTyIdx ρ)

/-- Directedness of state contexts `CtxIdx baseIdx Γ` when every base index preorder is directed. -/
instance instIsDirectedCtxIdx {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Preorder (baseIdx ι)] [∀ ι, IsDirected (baseIdx ι) (· ≤ ·)] :
    (Γ : Ctx Base) → IsDirected (CtxIdx baseIdx Γ) (· ≤ ·)
  | .nil => ⟨fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩
  | .snoc Γ ρ =>
    ⟨fun a b ↦
      let ⟨c₁, ha₁, hb₁⟩ := (instIsDirectedCtxIdx Γ).directed a.1 b.1
      let ⟨c₂, ha₂, hb₂⟩ := (instIsDirectedTyIdx ρ).directed a.2 b.2
      ⟨(c₁, c₂), ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩⟩

/-- Arrow stage index pair `(i, j)` viewed with syntactic type `TyIdx baseIdx (.arr ρ σ)`. -/
abbrev TyIdx.arr {Base : Type u} {baseIdx : Base → Type v} {ρ σ : Ty Base}
    (i : TyIdx baseIdx ρ) (j : TyIdx baseIdx σ) : TyIdx baseIdx (.arr ρ σ) :=
  (i, j)

namespace CtxIdx

/-- Extended state context `(C, i)` viewed with syntactic type `CtxIdx baseIdx (Γ.snoc ρ)`. -/
abbrev snoc {Base : Type u} {baseIdx : Base → Type v} {Γ : Ctx Base} {ρ : Ty Base}
    (C : CtxIdx baseIdx Γ) (i : TyIdx baseIdx ρ) : CtxIdx baseIdx (Γ.snoc ρ) :=
  (C, i)

/-- Stage lookup `i_k ∈ I_{ρ_k}` at de Bruijn level `k < Γ.length` in a state context `C`. -/
def getAt {Base : Type u} {baseIdx : Base → Type v} :
    {Γ : Ctx Base} → (C : CtxIdx baseIdx Γ) → (k : ℕ) → (hk : k < Γ.length) →
      TyIdx baseIdx (Γ.getAt k hk)
  | .nil, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .snoc Γ ρ, C, k, hk =>
    if hlt : k < Γ.length then
      (Ctx.getAt_snoc_lt Γ ρ hlt hk).symm ▸ getAt C.1 k hlt
    else
      have heq : (Γ.snoc ρ).getAt k hk = ρ := by simp [Ctx.getAt, hlt]
      heq.symm ▸ C.2

@[simp]
theorem getAt_snoc_eq {Base : Type u} {baseIdx : Base → Type v}
    (Γ : Ctx Base) (ρ : Ty Base) (C : CtxIdx baseIdx (Γ.snoc ρ))
    (hk : Γ.length < (Γ.snoc ρ).length) :
    C.getAt Γ.length hk = (Ctx.getAt_snoc_eq Γ ρ hk).symm ▸ C.2 := by
  simp [getAt]

@[simp]
theorem getAt_snoc_lt {Base : Type u} {baseIdx : Base → Type v}
    (Γ : Ctx Base) (ρ : Ty Base) (C : CtxIdx baseIdx (Γ.snoc ρ))
    {k : ℕ} (hlt : k < Γ.length) (hk : k < (Γ.snoc ρ).length) :
    C.getAt k hk = (Ctx.getAt_snoc_lt Γ ρ hlt hk).symm ▸ C.1.getAt k hlt := by
  simp [getAt, hlt]

/-- Heterogeneous equality form of `CtxIdx.getAt_snoc_eq` at the newly bound level `Γ.length`. -/
theorem getAt_snoc_eq_heq {Base : Type u} {baseIdx : Base → Type v}
    (Γ : Ctx Base) (ρ : Ty Base) (C : CtxIdx baseIdx (Γ.snoc ρ))
    (hk : Γ.length < (Γ.snoc ρ).length) :
    C.getAt Γ.length hk ≍ C.2 := by
  rw [getAt_snoc_eq]
  exact eqRec_heq _ _

/-- Heterogeneous equality form of `CtxIdx.getAt_snoc_lt` at strictly earlier levels
`k < Γ.length`. -/
theorem getAt_snoc_lt_heq {Base : Type u} {baseIdx : Base → Type v}
    (Γ : Ctx Base) (ρ : Ty Base) (C : CtxIdx baseIdx (Γ.snoc ρ))
    {k : ℕ} (hlt : k < Γ.length) (hk : k < (Γ.snoc ρ).length) :
    C.getAt k hk ≍ C.1.getAt k hlt := by
  rw [getAt_snoc_lt Γ ρ C hlt hk]
  exact eqRec_heq _ _

end CtxIdx

/-- Iterated stage index `C → i ∈ I_{Γ → σ}` defined analogously to `ctxArr`:
`() → j := j` and `(C.i) → j := C → (i, j)`. -/
def ctxIdxArr {Base : Type u} {baseIdx : Base → Type v} :
    {Γ : Ctx Base} → {σ : Ty Base} → CtxIdx baseIdx Γ → TyIdx baseIdx σ →
      TyIdx baseIdx (ctxArr Γ σ)
  | .nil, _, _, j => j
  | .snoc Γ _, _, C, j => ctxIdxArr (Γ := Γ) C.1 (.arr C.2 j)

@[simp]
theorem ctxIdxArr_nil {Base : Type u} {baseIdx : Base → Type v} {σ : Ty Base}
    (C : CtxIdx baseIdx .nil) (j : TyIdx baseIdx σ) :
    ctxIdxArr C j = j := rfl

@[simp]
theorem ctxIdxArr_snoc {Base : Type u} {baseIdx : Base → Type v} {Γ : Ctx Base} {ρ σ : Ty Base}
    (C : CtxIdx baseIdx (Γ.snoc ρ)) (j : TyIdx baseIdx σ) :
    ctxIdxArr C j = ctxIdxArr (Γ := Γ) C.1 (.arr C.2 j) := rfl

/-- Stage-indexed state judgement derivation `r :_C^j` associated to a typing derivation
`d : r :^Γ ρ` and state context `C : CtxIdx baseIdx Γ`. Valued in `Type (max u v)` so downstream
factor-system term evaluation can recurse structurally on the derivation. -/
inductive HasState {Base : Type u} (boolTy : Base) (baseIdx : Base → Type v)
    [∀ ι, Preorder (baseIdx ι)] :
    ∀ {Γ : Ctx Base}, CtxIdx baseIdx Γ → (r : Term Base) → (ρ : Ty Base) →
      HasType Γ r ρ → TyIdx baseIdx ρ → Type (max u v) where
  /-- Rule `(Var+)`: for a variable of positive type `ρ_k ∈ Typ⁺`, any stage `j ≥ i_k` is valid. -/
  | var_pos {Γ : Ctx Base} {C : CtxIdx baseIdx Γ} {k : ℕ} (hk : k < Γ.length)
      {j : TyIdx baseIdx (Γ.getAt k hk)}
      (hpos : IsPos boolTy (Γ.getAt k hk))
      (hle : C.getAt k hk ≤ j) :
      HasState boolTy baseIdx C (.var k) (Γ.getAt k hk) (.var hk) j
  /-- Rule `(Var-)`: for a variable of negative type `ρ_k ∈ Typ⁻`, any stage `j ≤ i_k` is valid. -/
  | var_neg {Γ : Ctx Base} {C : CtxIdx baseIdx Γ} {k : ℕ} (hk : k < Γ.length)
      {j : TyIdx baseIdx (Γ.getAt k hk)}
      (hneg : IsNeg boolTy (Γ.getAt k hk))
      (hle : j ≤ C.getAt k hk) :
      HasState boolTy baseIdx C (.var k) (Γ.getAt k hk) (.var hk) j
  /-- Rule `(App)`: from `r :_C^{i → j}` and `s :_C^i` infer `r s :_C^j`. -/
  | app {Γ : Ctx Base} {C : CtxIdx baseIdx Γ} {r s : Term Base} {ρ σ : Ty Base}
      {d₁ : HasType Γ r (.arr ρ σ)} {d₂ : HasType Γ s ρ}
      {i : TyIdx baseIdx ρ} {j : TyIdx baseIdx σ} :
      HasState boolTy baseIdx C r (.arr ρ σ) d₁ (.arr i j) →
      HasState boolTy baseIdx C s ρ d₂ i →
      HasState boolTy baseIdx C (.app r s) σ (.app d₁ d₂) j
  /-- Rule `(Abs)`: from `r :_{C.i}^j` infer `(λ x_{|Γ|} : ρ. r) :_C^{i → j}`. -/
  | lam {Γ : Ctx Base} {C : CtxIdx baseIdx Γ} {r : Term Base} {ρ σ : Ty Base}
      {d : HasType (Γ.snoc ρ) r σ}
      {i : TyIdx baseIdx ρ} {j : TyIdx baseIdx σ} :
      HasState boolTy baseIdx (.snoc C i) r σ d j →
      HasState boolTy baseIdx C (.lam Γ.length ρ r) (.arr ρ σ) (.lam d) (.arr i j)

/-- When a purely propositional base type `boolTy` has at most one stage index, every purely
propositional type `ρ` also has at most one stage index. -/
theorem subsingleton_tyIdx_of_isPureProp {Base : Type u} (boolTy : Base) (baseIdx : Base → Type v)
    [Subsingleton (baseIdx boolTy)] {ρ : Ty Base} (h : IsPureProp boolTy ρ) :
    Subsingleton (TyIdx baseIdx ρ) := by
  induction h with
  | prop => exact inferInstanceAs (Subsingleton (baseIdx boolTy))
  | arr _ _ ih₁ ih₂ => exact @instSubsingletonProd _ _ ih₁ ih₂

/-- Every type in `Typ⁺ ∩ Typ⁻` has a subsingleton stage index carrier whenever `baseIdx boolTy` is
a subsingleton. -/
theorem subsingleton_tyIdx_of_isPos_and_isNeg {Base : Type u} (boolTy : Base)
    (baseIdx : Base → Type v) [Subsingleton (baseIdx boolTy)] {ρ : Ty Base}
    (hpos : IsPos boolTy ρ) (hneg : IsNeg boolTy ρ) :
    Subsingleton (TyIdx baseIdx ρ) :=
  subsingleton_tyIdx_of_isPureProp boolTy baseIdx
    ((isPos_and_isNeg_iff_isPureProp boolTy ρ).mp ⟨hpos, hneg⟩)

/-- Singleton-index remark for `(Var+)` and `(Var-)`: when `TyIdx baseIdx (Γ.getAt k hk)` is a
subsingleton (such as for `Idx⁺ ∩ Idx⁻` when `baseIdx boolTy` is a singleton), both variable stage
inequalities `C.getAt k hk ≤ j` and `j ≤ C.getAt k hk` hold trivially for every `j`. -/
theorem CtxIdx.getAt_le_and_le_of_subsingleton {Base : Type u} {baseIdx : Base → Type v}
    [∀ ι, Preorder (baseIdx ι)] {Γ : Ctx Base} (C : CtxIdx baseIdx Γ) {k : ℕ}
    (hk : k < Γ.length) [Subsingleton (TyIdx baseIdx (Γ.getAt k hk))]
    (j : TyIdx baseIdx (Γ.getAt k hk)) :
    C.getAt k hk ≤ j ∧ j ≤ C.getAt k hk := by
  obtain rfl : C.getAt k hk = j := Subsingleton.elim _ _
  exact ⟨le_rfl, le_rfl⟩

end Papers.arxiv_2407_00220
