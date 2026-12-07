module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Lean4Lean: Towards a
   Verified Typechecker for Lean, in Lean", arXiv:2403.14064, https://arxiv.org/abs/2403.14064.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs
public import Papers.arxiv_2403_14064.Syntax

/-!
# Global Environments, Typing Judgment, and Environment Declarations

This module formalizes the global environment structures of Section 4 (`main.tex:535-563`) and
the single-inductive typing and definitional equality judgment of Section 2.2 (`fig:typing`,
`main.tex:186-221`) of Mario Carneiro,
*Lean4Lean: Towards a Verified Typechecker for Lean, in Lean* (`arXiv:2403.14064`):

- `VConstant`, `VDefEq`, `VEnv`: global environment representation (`constants` and `defeqs`),
  environment extension operations (`empty`, `addConst`, `blockConst`, `addDefEq`), and
  monotonicity order `VEnv.LE`.
- `VEnv.IsDefEq`: the 13-rule typing and definitional equality judgment `Γ ⊢_{E,n} e ≡ e' : α`
  (`fig:typing`, `main.tex:187-209`).
- `VEnv.HasType`, `VEnv.IsDefEqU`, `VEnv.IsType`, `VEnv.OnCtx`: derived typing, untyped
  definitional equality, type-hood, and context well-formedness judgments.
- `VEnv.Ordered`: inductively well-formed global environments supporting double induction over
  the environment and typing derivations (`main.tex:235,257`).
- `VDecl`: environment declarations (`block`, `axiom`, `opaque`, `def`, `example`,
  `main.tex:551-560`) and preservation of `VEnv.Ordered`.
-/

public section

namespace Papers.arxiv_2403_14064

/-! ### Global environments (`VConstant`, `VDefEq`, `VEnv`, `main.tex:535-549`) -/

/-- A constant declaration in the verified environment: universe parameter arity and type
(`main.tex:537-538`). -/
@[ext]
structure VConstant where
  /-- Number of universe parameters bound by the constant. -/
  uvars : ℕ
  /-- Closed type of the constant in the empty context with `uvars` universe parameters. -/
  type : VExpr
  deriving DecidableEq, Repr

/-- An extra definitional equality rule `ū.(lhs ≡ rhs : type)` in the verified environment
(`main.tex:539-540`). -/
@[ext]
structure VDefEq where
  /-- Number of universe parameters bound by the rule. -/
  uvars : ℕ
  /-- Left-hand side expression (closed in the empty context). -/
  lhs : VExpr
  /-- Right-hand side expression (closed in the empty context). -/
  rhs : VExpr
  /-- Common type of `lhs` and `rhs` (closed in the empty context). -/
  type : VExpr
  deriving DecidableEq, Repr

/-- Verified global environment storing constant declarations (or blocked names) and extra
definitional equalities (`main.tex:541-549`). -/
@[ext]
structure VEnv where
  /-- Map from constant names to `none` (undeclared), `some none` (blocked), or `some (some c)`. -/
  constants : Lean.Name → Option (Option VConstant)
  /-- Set of extra definitional equalities permitted by `t-extra`. -/
  defeqs : Set VDefEq

namespace VEnv

/-- The empty global environment with no constants and no extra definitional equalities. -/
def empty : VEnv where
  constants _ := none
  defeqs := ∅

@[simp] theorem empty_constants (c : Lean.Name) : empty.constants c = none := by rfl
@[simp] theorem empty_defeqs (df : VDefEq) : df ∈ empty.defeqs ↔ False := by rfl

/-- Add a constant `c` with signature `ci` to an environment. -/
def addConst (E : VEnv) (c : Lean.Name) (ci : VConstant) : VEnv where
  constants name := if name = c then some (some ci) else E.constants name
  defeqs := E.defeqs

@[simp] theorem addConst_constants_self (E : VEnv) (c : Lean.Name) (ci : VConstant) :
    (E.addConst c ci).constants c = some (some ci) := by
  change (if c = c then some (some ci) else E.constants c) = some (some ci)
  simp only [↓reduceIte]

/-- Lookup of a distinct name in `E.addConst c ci` agrees with `E`. -/
theorem addConst_constants_ne (E : VEnv) {c name : Lean.Name} (ci : VConstant) (h : name ≠ c) :
    (E.addConst c ci).constants name = E.constants name := by
  change (if name = c then some (some ci) else E.constants name) = E.constants name
  simp only [h, ↓reduceIte]

@[simp] theorem addConst_defeqs (E : VEnv) (c : Lean.Name) (ci : VConstant) (df : VDefEq) :
    df ∈ (E.addConst c ci).defeqs ↔ df ∈ E.defeqs := by rfl

/-- Block constant name `c` (setting `constants c = some none`, `main.tex:547,553`). -/
def blockConst (E : VEnv) (c : Lean.Name) : VEnv where
  constants name := if name = c then some none else E.constants name
  defeqs := E.defeqs

@[simp] theorem blockConst_constants_self (E : VEnv) (c : Lean.Name) :
    (E.blockConst c).constants c = some none := by
  change (if c = c then some none else E.constants c) = some none
  simp only [↓reduceIte]

/-- Lookup of a distinct name in `E.blockConst c` agrees with `E`. -/
theorem blockConst_constants_ne (E : VEnv) {c name : Lean.Name} (h : name ≠ c) :
    (E.blockConst c).constants name = E.constants name := by
  change (if name = c then some none else E.constants name) = E.constants name
  simp only [h, ↓reduceIte]

@[simp] theorem blockConst_defeqs (E : VEnv) (c : Lean.Name) (df : VDefEq) :
    df ∈ (E.blockConst c).defeqs ↔ df ∈ E.defeqs := by rfl

/-- Add an extra definitional equality rule `df` to an environment. -/
def addDefEq (E : VEnv) (df : VDefEq) : VEnv where
  constants := E.constants
  defeqs := { d | d ∈ E.defeqs ∨ d = df }

@[simp] theorem addDefEq_constants (E : VEnv) (df : VDefEq) (c : Lean.Name) :
    (E.addDefEq df).constants c = E.constants c := by rfl

/-- Characterization of `defeqs` in `E.addDefEq df`. -/
theorem addDefEq_defeqs_iff (E : VEnv) (df d : VDefEq) :
    d ∈ (E.addDefEq df).defeqs ↔ d ∈ E.defeqs ∨ d = df := by rfl

/-- Environment extension order: `E₁.LE E₂` means `E₂` preserves all constants (including
blocked names) and extra definitional equalities of `E₁`. -/
structure LE (E₁ E₂ : VEnv) : Prop where
  /-- Every declared or blocked constant in `E₁` has the same entry in `E₂`. -/
  constants : ∀ c ci, E₁.constants c = some ci → E₂.constants c = some ci
  /-- Every extra definitional equality in `E₁` remains valid in `E₂`. -/
  defeqs : ∀ df, df ∈ E₁.defeqs → df ∈ E₂.defeqs

/-- Reflexivity of environment extension. -/
theorem LE.refl (E : VEnv) : E.LE E :=
  ⟨fun _ _ h ↦ h, fun _ h ↦ h⟩

/-- Transitivity of environment extension. -/
theorem LE.trans {E₁ E₂ E₃ : VEnv} (h₁ : E₁.LE E₂) (h₂ : E₂.LE E₃) : E₁.LE E₃ :=
  ⟨fun c ci h ↦ h₂.constants c ci (h₁.constants c ci h),
   fun df h ↦ h₂.defeqs df (h₁.defeqs df h)⟩

/-- Adding a fresh constant extends the environment. -/
theorem le_addConst {E : VEnv} {c : Lean.Name} (ci : VConstant) (hc : E.constants c = none) :
    E.LE (E.addConst c ci) := by
  refine ⟨fun name val hval ↦ ?_, fun _ h ↦ h⟩
  by_cases hne : name = c
  · subst hne
    rw [hc] at hval
    cases hval
  · rw [addConst_constants_ne E ci hne]
    exact hval

/-- Blocking a fresh constant name extends the environment. -/
theorem le_blockConst {E : VEnv} {c : Lean.Name} (hc : E.constants c = none) :
    E.LE (E.blockConst c) := by
  refine ⟨fun name val hval ↦ ?_, fun _ h ↦ h⟩
  by_cases hne : name = c
  · subst hne
    rw [hc] at hval
    cases hval
  · rw [blockConst_constants_ne E hne]
    exact hval

/-- Adding an extra definitional equality extends the environment. -/
theorem le_addDefEq (E : VEnv) (df : VDefEq) : E.LE (E.addDefEq df) :=
  ⟨fun _ _ h ↦ h, fun _ h ↦ Or.inl h⟩

/-! ### Typing and definitional equality (`VEnv.IsDefEq`, `fig:typing`, `main.tex:187-209`) -/

/-- All-in-one typing and definitional equality judgment `Γ ⊢_{E,n} e₁ ≡ e₂ : α`
(`fig:typing`, `main.tex:187-209`). -/
inductive IsDefEq (E : VEnv) (n : ℕ) : List VExpr → VExpr → VExpr → VExpr → Prop where
  /-- Rule `t-bvar`: context lookup gives a typed bound variable. -/
  | bvar {Γ : List VExpr} {i : ℕ} {A : VExpr} :
      Lookup Γ i A → IsDefEq E n Γ (.bvar i) (.bvar i) A
  /-- Rule `t-symm`: symmetry of definitional equality. -/
  | symm {Γ : List VExpr} {e₁ e₂ A : VExpr} :
      IsDefEq E n Γ e₁ e₂ A → IsDefEq E n Γ e₂ e₁ A
  /-- Rule `t-trans`: transitivity of definitional equality at a common type. -/
  | trans {Γ : List VExpr} {e₁ e₂ e₃ A : VExpr} :
      IsDefEq E n Γ e₁ e₂ A → IsDefEq E n Γ e₂ e₃ A → IsDefEq E n Γ e₁ e₃ A
  /-- Rule `t-sort`: equivalent well-formed universes are equal in `U_{S l₁}`. -/
  | sortDF {Γ : List VExpr} {l₁ l₂ : VLevel} :
      l₁.WF n → l₂.WF n → l₁.Equiv l₂ →
      IsDefEq E n Γ (.sort l₁) (.sort l₂) (.sort (.succ l₁))
  /-- Rule `t-const`: declared constant instantiated with equivalent well-formed levels. -/
  | constDF {Γ : List VExpr} {c : Lean.Name} {ci : VConstant} {ls₁ ls₂ : List VLevel} :
      E.constants c = some (some ci) →
      (∀ l ∈ ls₁, l.WF n) →
      (∀ l ∈ ls₂, l.WF n) →
      ls₁.length = ci.uvars →
      List.Forall₂ VLevel.Equiv ls₁ ls₂ →
      IsDefEq E n Γ (.const c ls₁) (.const c ls₂) (ci.type.instL ls₁)
  /-- Rule `t-lam`: congruence for lambda abstractions. -/
  | lamDF {Γ : List VExpr} {A A' e₁ e₂ B : VExpr} {l : VLevel} :
      IsDefEq E n Γ A A' (.sort l) →
      IsDefEq E n (A :: Γ) e₁ e₂ B →
      IsDefEq E n Γ (.lam A e₁) (.lam A' e₂) (.forallE A B)
  /-- Rule `t-all`: congruence for dependent product (`∀`) types. -/
  | forallEDF {Γ : List VExpr} {A A' B B' : VExpr} {l₁ l₂ : VLevel} :
      IsDefEq E n Γ A A' (.sort l₁) →
      IsDefEq E n (A :: Γ) B B' (.sort l₂) →
      IsDefEq E n Γ (.forallE A B) (.forallE A' B') (.sort (.imax l₁ l₂))
  /-- Rule `t-app`: congruence for function application. -/
  | appDF {Γ : List VExpr} {f₁ f₂ a₁ a₂ A B : VExpr} :
      IsDefEq E n Γ f₁ f₂ (.forallE A B) →
      IsDefEq E n Γ a₁ a₂ A →
      IsDefEq E n Γ (.app f₁ a₁) (.app f₂ a₂) (B.inst a₁ 0)
  /-- Rule `t-conv`: type conversion along definitional equality of types. -/
  | defeqDF {Γ : List VExpr} {A B e₁ e₂ : VExpr} {l : VLevel} :
      IsDefEq E n Γ A B (.sort l) →
      IsDefEq E n Γ e₁ e₂ A →
      IsDefEq E n Γ e₁ e₂ B
  /-- Rule `t-beta`: beta reduction `(λ x : A. e) e' ≡ e[x ↦ e'] : B[x ↦ e']`. -/
  | beta {Γ : List VExpr} {A e e' B : VExpr} :
      IsDefEq E n (A :: Γ) e e B →
      IsDefEq E n Γ e' e' A →
      IsDefEq E n Γ (.app (.lam A e) e') (e.inst e' 0) (B.inst e' 0)
  /-- Rule `t-eta`: eta expansion `(λ x : A. e.lift x) ≡ e : ∀ y : A. B`. -/
  | eta {Γ : List VExpr} {e A B : VExpr} :
      IsDefEq E n Γ e e (.forallE A B) →
      IsDefEq E n Γ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)
  /-- Rule `t-proof-irrel`: proof irrelevance for propositions `p : U_0`. -/
  | proofIrrel {Γ : List VExpr} {p h h' : VExpr} :
      IsDefEq E n Γ p p (.sort .zero) →
      IsDefEq E n Γ h h p →
      IsDefEq E n Γ h' h' p →
      IsDefEq E n Γ h h' p
  /-- Rule `t-extra`: environment-supplied definitional equality instantiated at well-formed
  levels. -/
  | extra {Γ : List VExpr} {df : VDefEq} {ls : List VLevel} :
      df ∈ E.defeqs →
      (∀ l ∈ ls, l.WF n) →
      ls.length = df.uvars →
      IsDefEq E n Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)

/-- Typing judgment `Γ ⊢_{E,n} e : α`, defined as `Γ ⊢_{E,n} e ≡ e : α` (`main.tex:193,213`). -/
def HasType (E : VEnv) (n : ℕ) (Γ : List VExpr) (e A : VExpr) : Prop :=
  E.IsDefEq n Γ e e A

/-- Characterization of `HasType` as reflexive `IsDefEq`. -/
theorem hasType_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {e A : VExpr} :
    E.HasType n Γ e A ↔ E.IsDefEq n Γ e e A := by rfl

/-- Untyped definitional equality `Γ ⊢_{E,n} e₁ ≡ e₂`, defined as `∃ α, Γ ⊢ e₁ ≡ e₂ : α`
(`main.tex:213`). -/
def IsDefEqU (E : VEnv) (n : ℕ) (Γ : List VExpr) (e₁ e₂ : VExpr) : Prop :=
  ∃ A, E.IsDefEq n Γ e₁ e₂ A

/-- Characterization of `IsDefEqU`. -/
theorem isDefEqU_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ : VExpr} :
    E.IsDefEqU n Γ e₁ e₂ ↔ ∃ A, E.IsDefEq n Γ e₁ e₂ A := by rfl

/-- Type-hood judgment `Γ ⊢_{E,n} α type`, defined as `∃ l, Γ ⊢ α : U_l` (`main.tex:217`). -/
def IsType (E : VEnv) (n : ℕ) (Γ : List VExpr) (A : VExpr) : Prop :=
  ∃ l, E.HasType n Γ A (.sort l)

/-- Characterization of `IsType`. -/
theorem isType_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {A : VExpr} :
    E.IsType n Γ A ↔ ∃ l, E.HasType n Γ A (.sort l) := by rfl

/-- Context well-formedness `⊢_{E,n} Γ ok`: every entry in `Γ` is a valid type in its
preceding context (`main.tex:269,334`). -/
inductive OnCtx (E : VEnv) (n : ℕ) : List VExpr → Prop where
  /-- The empty context is well-formed. -/
  | nil : OnCtx E n []
  /-- Extending a well-formed context `Γ` with a valid type `A` gives a well-formed context. -/
  | cons {A : VExpr} {Γ : List VExpr} :
      OnCtx E n Γ → E.IsType n Γ A → OnCtx E n (A :: Γ)

/-- Left side of a definitional equality is well-typed at the same type. -/
theorem IsDefEq.hasType_left {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) : E.HasType n Γ e₁ A :=
  h.trans h.symm

/-- Right side of a definitional equality is well-typed at the same type. -/
theorem IsDefEq.hasType_right {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) : E.HasType n Γ e₂ A :=
  h.symm.trans h

/-- A typed definitional equality implies untyped definitional equality. -/
theorem IsDefEq.isDefEqU {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) : E.IsDefEqU n Γ e₁ e₂ :=
  ⟨A, h⟩

/-- Symmetry of untyped definitional equality. -/
theorem IsDefEqU.symm {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ : VExpr}
    (h : E.IsDefEqU n Γ e₁ e₂) : E.IsDefEqU n Γ e₂ e₁ :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.symm⟩

/-- Monotonicity of `IsDefEq` under global environment extension. -/
theorem IsDefEq.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (hLE : E₁.LE E₂) (h : E₁.IsDefEq n Γ e₁ e₂ A) : E₂.IsDefEq n Γ e₁ e₂ A := by
  induction h with
  | bvar hL => exact .bvar hL
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF h₁ h₂ heq => exact .sortDF h₁ h₂ heq
  | constDF hc h₁ h₂ hlen heq => exact .constDF (hLE.constants _ _ hc) h₁ h₂ hlen heq
  | lamDF _ _ ih₁ ih₂ => exact .lamDF ih₁ ih₂
  | forallEDF _ _ ih₁ ih₂ => exact .forallEDF ih₁ ih₂
  | appDF _ _ ih₁ ih₂ => exact .appDF ih₁ ih₂
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂
  | eta _ ih => exact .eta ih
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | extra hdf hls hlen => exact .extra (hLE.defeqs _ hdf) hls hlen

/-- Monotonicity of `HasType` under global environment extension. -/
theorem HasType.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr} {e A : VExpr}
    (hLE : E₁.LE E₂) (h : E₁.HasType n Γ e A) : E₂.HasType n Γ e A :=
  IsDefEq.mono hLE h

/-- Monotonicity of `IsType` under global environment extension. -/
theorem IsType.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr} {A : VExpr}
    (hLE : E₁.LE E₂) (h : E₁.IsType n Γ A) : E₂.IsType n Γ A :=
  let ⟨l, hl⟩ := h
  ⟨l, HasType.mono hLE hl⟩

/-- Monotonicity of `OnCtx` under global environment extension. -/
theorem OnCtx.mono {E₁ E₂ : VEnv} {n : ℕ} {Γ : List VExpr}
    (hLE : E₁.LE E₂) (h : E₁.OnCtx n Γ) : E₂.OnCtx n Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih (IsType.mono hLE hA)

/-! ### Inductively well-formed global environments (`VEnv.Ordered`, `main.tex:235,257`) -/

/-- Well-formed global environments constructed sequentially from `VEnv.empty` by adding
well-typed constants, blocked names, and well-typed definitional equalities
(`main.tex:235,257,551-560`). -/
inductive Ordered : VEnv → Prop where
  /-- The empty environment is well-formed. -/
  | empty : Ordered .empty
  /-- Adding a fresh constant whose type is valid in the preceding environment. -/
  | const {E : VEnv} {c : Lean.Name} {ci : VConstant} :
      Ordered E →
      E.constants c = none →
      E.IsType ci.uvars [] ci.type →
      Ordered (E.addConst c ci)
  /-- Blocking a fresh constant name. -/
  | block {E : VEnv} {c : Lean.Name} :
      Ordered E →
      E.constants c = none →
      Ordered (E.blockConst c)
  /-- Adding an extra definitional equality whose sides both have `df.type` in the preceding
  environment. -/
  | defeq {E : VEnv} {df : VDefEq} :
      Ordered E →
      E.HasType df.uvars [] df.lhs df.type →
      E.HasType df.uvars [] df.rhs df.type →
      Ordered (E.addDefEq df)

/-- Canonical list of universe parameters `[param 0, ..., param (n - 1)]`. -/
def paramList (n : ℕ) : List VLevel :=
  (List.range n).map VLevel.param

/-- Length of `paramList n`. -/
@[simp] theorem paramList_length (n : ℕ) : (paramList n).length = n := by
  change ((List.range n).map VLevel.param).length = n
  simp only [List.length_map, List.length_range]

/-- Explicit value of `paramList 0`. -/
@[simp] theorem paramList_zero : paramList 0 = [] := by rfl

/-- Explicit value of `paramList 1`. -/
@[simp] theorem paramList_one : paramList 1 = [.param 0] := by rfl

/-- Every element of `paramList n` is well-formed at level arity `n`. -/
theorem paramList_wf (n : ℕ) : ∀ l ∈ paramList n, l.WF n := by
  intro l hl
  change l ∈ (List.range n).map VLevel.param at hl
  rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
  exact (VLevel.wf_param n i).mpr (List.mem_range.mp hi)

/-- `paramList n` is pointwise equivalent to itself. -/
theorem paramList_forall₂_equiv (n : ℕ) :
    List.Forall₂ VLevel.Equiv (paramList n) (paramList n) :=
  List.forall₂_same.mpr (fun l _ ↦ VLevel.Equiv.refl l)

end VEnv

/-! ### Global environment declarations (`VDecl`, `main.tex:551-560`) -/

/-- Core environment declarations from Section 4 (`main.tex:551-560`), covering `block`,
`axiom`, `opaque`, `def`, and `example`. -/
inductive VDecl where
  /-- Block a constant name from future declarations (`main.tex:553`). -/
  | block (name : Lean.Name)
  /-- Declare an axiom `c : α` with `uvars` universe parameters (`main.tex:554`). -/
  | axiomDecl (name : Lean.Name) (uvars : ℕ) (type : VExpr)
  /-- Declare an opaque constant `c : α` checked against witness `value` (`main.tex:555`). -/
  | opaqueDecl (name : Lean.Name) (uvars : ℕ) (type value : VExpr)
  /-- Declare a transparent definition `c : α := value` with `c ≡ value : α`
  (`main.tex:556`). -/
  | defDecl (name : Lean.Name) (uvars : ℕ) (type value : VExpr)
  /-- Typecheck an anonymous example `value : type` without modifying the environment
  (`main.tex:557`). -/
  | exampleDecl (uvars : ℕ) (type value : VExpr)
  deriving DecidableEq, Repr

namespace VDecl

/-- Well-formedness side conditions for adding a declaration `d` to environment `E`
(`main.tex:553-557`). -/
def WF (E : VEnv) : VDecl → Prop
  | .block c => E.constants c = none
  | .axiomDecl c n α => E.constants c = none ∧ E.IsType n [] α
  | .opaqueDecl c n α e => E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α
  | .defDecl c n α e =>
      E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α
  | .exampleDecl n α e => E.HasType n [] e α

/-- Characterization of `VDecl.WF` for `block`. -/
@[simp] theorem wf_block (E : VEnv) (c : Lean.Name) :
    WF E (.block c) ↔ E.constants c = none := by rfl

/-- Characterization of `VDecl.WF` for `axiomDecl`. -/
theorem wf_axiomDecl_iff (E : VEnv) (c : Lean.Name) (n : ℕ) (α : VExpr) :
    WF E (.axiomDecl c n α) ↔ E.constants c = none ∧ E.IsType n [] α := by rfl

/-- Characterization of `VDecl.WF` for `opaqueDecl`. -/
theorem wf_opaqueDecl_iff (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    WF E (.opaqueDecl c n α e) ↔
      E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α := by rfl

/-- Characterization of `VDecl.WF` for `defDecl`. -/
theorem wf_defDecl_iff (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    WF E (.defDecl c n α e) ↔
      E.constants c = none ∧ E.IsType n [] α ∧ E.HasType n [] e α := by rfl

/-- Characterization of `VDecl.WF` for `exampleDecl`. -/
@[simp] theorem wf_exampleDecl (E : VEnv) (n : ℕ) (α e : VExpr) :
    WF E (.exampleDecl n α e) ↔ E.HasType n [] e α := by rfl

/-- Update a global environment `E` by applying declaration `d` (`main.tex:553-557`). -/
def add (E : VEnv) : VDecl → VEnv
  | .block c => E.blockConst c
  | .axiomDecl c n α => E.addConst c ⟨n, α⟩
  | .opaqueDecl c n α _ => E.addConst c ⟨n, α⟩
  | .defDecl c n α e =>
      (E.addConst c ⟨n, α⟩).addDefEq ⟨n, .const c (VEnv.paramList n), e, α⟩
  | .exampleDecl _ _ _ => E

@[simp] theorem add_block (E : VEnv) (c : Lean.Name) :
    add E (.block c) = E.blockConst c := by rfl
@[simp] theorem add_axiomDecl (E : VEnv) (c : Lean.Name) (n : ℕ) (α : VExpr) :
    add E (.axiomDecl c n α) = E.addConst c ⟨n, α⟩ := by rfl
@[simp] theorem add_opaqueDecl (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    add E (.opaqueDecl c n α e) = E.addConst c ⟨n, α⟩ := by rfl
@[simp] theorem add_defDecl (E : VEnv) (c : Lean.Name) (n : ℕ) (α e : VExpr) :
    add E (.defDecl c n α e) =
      (E.addConst c ⟨n, α⟩).addDefEq ⟨n, .const c (VEnv.paramList n), e, α⟩ := by rfl
@[simp] theorem add_exampleDecl (E : VEnv) (n : ℕ) (α e : VExpr) :
    add E (.exampleDecl n α e) = E := by rfl

private def ExprLevelWF (n : ℕ) : VExpr → Prop
  | .bvar _ => True
  | .sort u => u.WF n
  | .const _ ls => ∀ l ∈ ls, l.WF n
  | .app f a => ExprLevelWF n f ∧ ExprLevelWF n a
  | .lam A e => ExprLevelWF n A ∧ ExprLevelWF n e
  | .forallE A B => ExprLevelWF n A ∧ ExprLevelWF n B

private theorem exprLevelWF_liftN {n m k : ℕ} {e : VExpr} (h : ExprLevelWF n e) :
    ExprLevelWF n (e.liftN m k) := by
  induction e generalizing k with
  | bvar _ => simp only [VExpr.liftN_bvar]; split <;> trivial
  | sort _ => simpa only [VExpr.liftN_sort] using h
  | const _ _ => simpa only [VExpr.liftN_const] using h
  | app _ _ ihf iha =>
    simp only [VExpr.liftN_app]
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ ihA ihe =>
    simp only [VExpr.liftN_lam]
    exact ⟨ihA h.1, ihe h.2⟩
  | forallE _ _ ihA ihB =>
    simp only [VExpr.liftN_forallE]
    exact ⟨ihA h.1, ihB h.2⟩

private theorem exprLevelWF_inst {n k : ℕ} {e e₀ : VExpr}
    (he : ExprLevelWF n e) (he₀ : ExprLevelWF n e₀) :
    ExprLevelWF n (e.inst e₀ k) := by
  induction e generalizing k with
  | bvar _ =>
    simp only [VExpr.inst_bvar]
    split
    · trivial
    · split
      · exact exprLevelWF_liftN he₀
      · trivial
  | sort _ => simpa only [VExpr.inst_sort] using he
  | const _ _ => simpa only [VExpr.inst_const] using he
  | app _ _ ihf iha =>
    simp only [VExpr.inst_app]
    exact ⟨ihf he.1, iha he.2⟩
  | lam _ _ ihA ihe =>
    simp only [VExpr.inst_lam]
    exact ⟨ihA he.1, ihe he.2⟩
  | forallE _ _ ihA ihB =>
    simp only [VExpr.inst_forallE]
    exact ⟨ihA he.1, ihB he.2⟩

private theorem exprLevelWF_instL {n : ℕ} (e : VExpr) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF n) : ExprLevelWF n (e.instL ls) := by
  induction e with
  | bvar _ => simp only [VExpr.instL_bvar]; trivial
  | sort _ => simp only [VExpr.instL_sort]; exact VLevel.wf_inst hls
  | const _ _ =>
    simp only [VExpr.instL_const]
    intro l hl
    rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
    exact VLevel.wf_inst hls
  | app _ _ ihf iha =>
    simp only [VExpr.instL_app]
    exact ⟨ihf, iha⟩
  | lam _ _ ihA ihe =>
    simp only [VExpr.instL_lam]
    exact ⟨ihA, ihe⟩
  | forallE _ _ ihA ihB =>
    simp only [VExpr.instL_forallE]
    exact ⟨ihA, ihB⟩

private theorem lookup_exprLevelWF {n i : ℕ} {Γ : List VExpr} {A : VExpr}
    (hΓ : ∀ T ∈ Γ, ExprLevelWF n T) (hL : Lookup Γ i A) : ExprLevelWF n A := by
  induction hL with
  | @zero A' Γ' =>
    exact exprLevelWF_liftN (hΓ A' (by simp))
  | @succ B' _ _ _ _ ih =>
    exact exprLevelWF_liftN (ih (fun T hT ↦ hΓ T (by simp [hT])))

private theorem isDefEq_exprLevelWF {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (hΓ : ∀ T ∈ Γ, ExprLevelWF n T) (h : E.IsDefEq n Γ e₁ e₂ A) :
    ExprLevelWF n e₁ ∧ ExprLevelWF n e₂ ∧ ExprLevelWF n A := by
  induction h with
  | bvar hL => exact ⟨trivial, trivial, lookup_exprLevelWF hΓ hL⟩
  | symm _ ih =>
    rcases ih hΓ with ⟨h1, h2, hA⟩
    exact ⟨h2, h1, hA⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨h1, _, hA⟩
    rcases ih₂ hΓ with ⟨_, h3, _⟩
    exact ⟨h1, h3, hA⟩
  | sortDF h₁ h₂ _ => exact ⟨h₁, h₂, (VLevel.wf_succ n _).mpr h₁⟩
  | constDF _ h₁ h₂ _ _ => exact ⟨h₁, h₂, exprLevelWF_instL _ h₁⟩
  | @lamDF Γ' A' _ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨hA, hA', _⟩
    have hΓ' : ∀ T ∈ (A' :: Γ'), ExprLevelWF n T := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA
      · exact hΓ T hT'
    rcases ih₂ hΓ' with ⟨he₁, he₂, hB⟩
    exact ⟨⟨hA, he₁⟩, ⟨hA', he₂⟩, ⟨hA, hB⟩⟩
  | @forallEDF Γ' A' _ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨hA, hA', hl₁⟩
    have hΓ' : ∀ T ∈ (A' :: Γ'), ExprLevelWF n T := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA
      · exact hΓ T hT'
    rcases ih₂ hΓ' with ⟨hB, hB', hl₂⟩
    exact ⟨⟨hA, hB⟩, ⟨hA', hB'⟩, VLevel.WF.imax hl₁ hl₂⟩
  | appDF _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨hf₁, hf₂, hAB⟩
    rcases ih₂ hΓ with ⟨ha₁, ha₂, _⟩
    exact ⟨⟨hf₁, ha₁⟩, ⟨hf₂, ha₂⟩, exprLevelWF_inst hAB.2 ha₁⟩
  | defeqDF _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨_, hB, _⟩
    rcases ih₂ hΓ with ⟨he₁, he₂, _⟩
    exact ⟨he₁, he₂, hB⟩
  | @beta Γ' A' _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₂ hΓ with ⟨he', _, hA⟩
    have hΓ' : ∀ T ∈ (A' :: Γ'), ExprLevelWF n T := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA
      · exact hΓ T hT'
    rcases ih₁ hΓ' with ⟨he, _, hB⟩
    exact ⟨⟨⟨hA, he⟩, he'⟩, exprLevelWF_inst he he', exprLevelWF_inst hB he'⟩
  | eta _ ih =>
    rcases ih hΓ with ⟨he, _, hAB⟩
    exact ⟨⟨hAB.1, ⟨exprLevelWF_liftN he, trivial⟩⟩, he, hAB⟩
  | proofIrrel _ _ _ _ ih₂ ih₃ =>
    rcases ih₂ hΓ with ⟨hh, _, hp⟩
    rcases ih₃ hΓ with ⟨hh', _, _⟩
    exact ⟨hh, hh', hp⟩
  | extra _ hls _ =>
    exact ⟨exprLevelWF_instL _ hls, exprLevelWF_instL _ hls, exprLevelWF_instL _ hls⟩

private theorem level_inst_paramList {n : ℕ} {l : VLevel} (hl : l.WF n) :
    l.inst (VEnv.paramList n) = l := by
  induction l with
  | zero => simp only [VLevel.inst_zero]
  | succ _ ih =>
    simp only [VLevel.inst_succ]
    exact congrArg VLevel.succ (ih ((VLevel.wf_succ n _).mp hl))
  | max _ _ ih₁ ih₂ =>
    rcases (VLevel.wf_max_iff n _ _).mp hl with ⟨h1, h2⟩
    simp only [VLevel.inst_max]
    exact congrArg₂ VLevel.max (ih₁ h1) (ih₂ h2)
  | imax _ _ ih₁ ih₂ =>
    rcases (VLevel.wf_imax_iff n _ _).mp hl with ⟨h1, h2⟩
    simp only [VLevel.inst_imax]
    exact congrArg₂ VLevel.imax (ih₁ h1) (ih₂ h2)
  | param i =>
    have hi : i < n := (VLevel.wf_param n i).mp hl
    simp only [VLevel.inst_param, VEnv.paramList, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

private theorem expr_instL_paramList {n : ℕ} {e : VExpr} (he : ExprLevelWF n e) :
    e.instL (VEnv.paramList n) = e := by
  induction e with
  | bvar _ => simp only [VExpr.instL_bvar]
  | sort _ =>
    simp only [VExpr.instL_sort]
    exact congrArg VExpr.sort (level_inst_paramList he)
  | const c ls =>
    simp only [VExpr.instL_const]
    congr 1
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      exact congrArg₂ List.cons (level_inst_paramList (he l (by simp)))
        (ih (fun l' hl' ↦ he l' (by simp [hl'])))
  | app _ _ ihf iha =>
    simp only [VExpr.instL_app]
    exact congrArg₂ VExpr.app (ihf he.1) (iha he.2)
  | lam _ _ ihA ihe =>
    simp only [VExpr.instL_lam]
    exact congrArg₂ VExpr.lam (ihA he.1) (ihe he.2)
  | forallE _ _ ihA ihB =>
    simp only [VExpr.instL_forallE]
    exact congrArg₂ VExpr.forallE (ihA he.1) (ihB he.2)

private theorem isType_empty_instL_paramList {E : VEnv} {n : ℕ} {α : VExpr}
    (h : E.IsType n [] α) : α.instL (VEnv.paramList n) = α := by
  rcases (VEnv.isType_iff).mp h with ⟨_, hl⟩
  have hwf := (isDefEq_exprLevelWF (fun _ h ↦ by cases h) ((VEnv.hasType_iff).mp hl)).1
  exact expr_instL_paramList hwf

/-- Adding a well-formed declaration extends the global environment monotonically. -/
theorem le_add {E : VEnv} {d : VDecl} (hd : d.WF E) : E.LE (d.add E) := by
  cases d with
  | block c => exact VEnv.le_blockConst hd
  | axiomDecl c n α => exact VEnv.le_addConst ⟨n, α⟩ hd.1
  | opaqueDecl c n α e => exact VEnv.le_addConst ⟨n, α⟩ hd.1
  | defDecl c n α e =>
    exact (VEnv.le_addConst ⟨n, α⟩ hd.1).trans (VEnv.le_addDefEq _ _)
  | exampleDecl n α e => exact VEnv.LE.refl E

/-- Adding any well-formed declaration preserves `VEnv.Ordered`. -/
theorem add_ordered {E : VEnv} {d : VDecl} (hE : E.Ordered) (hd : d.WF E) :
    (d.add E).Ordered := by
  cases d with
  | block c => exact .block hE hd
  | axiomDecl c n α => exact .const hE hd.1 hd.2
  | opaqueDecl c n α e => exact .const hE hd.1 hd.2.1
  | defDecl c n α e =>
    rcases hd with ⟨hnone, hty, hval⟩
    have hinst : α.instL (VEnv.paramList n) = α := isType_empty_instL_paramList hty
    have hE1 : (E.addConst c ⟨n, α⟩).Ordered := .const hE hnone hty
    have hLE : E.LE (E.addConst c ⟨n, α⟩) := VEnv.le_addConst ⟨n, α⟩ hnone
    have hc : (E.addConst c ⟨n, α⟩).HasType n [] (.const c (VEnv.paramList n)) α := by
      have hraw := VEnv.IsDefEq.constDF (E := E.addConst c ⟨n, α⟩) (n := n) (Γ := [])
        (VEnv.addConst_constants_self E c ⟨n, α⟩)
        (VEnv.paramList_wf n) (VEnv.paramList_wf n)
        (VEnv.paramList_length n) (VEnv.paramList_forall₂_equiv n)
      rwa [hinst] at hraw
    exact .defeq hE1 hc (VEnv.HasType.mono hLE hval)
  | exampleDecl n α e => exact hE

end VDecl

end Papers.arxiv_2403_14064
