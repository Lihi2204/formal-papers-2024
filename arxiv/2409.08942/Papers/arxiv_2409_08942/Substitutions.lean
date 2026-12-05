module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.ParseTrees
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum

/-!
# Lericone Substitutions, Atomic Injectivity, Gödel Coding, Transforms, and Shifts

Non-uniform lericone substitutions (`LericoneSubst`, `LericoneSubst.apply`,
`LericoneSubst.ofPlain`), atomic and atomic injective substitutions (`LericoneSubst.IsAtomic`,
`LericoneSubst.IsAtomicInjective`), subformula-occurrence pushforward (`lericoneSubstOcc`) and
variable-sharing extraction (`LericoneSubst.exists_shared_lrn_of_isAtomicInjective`), the universal
polymorphic atomic injective substitution (`univAtomicSubst`) and explicit prime-power Gödel-coding
substitution (`LericoneSeq.godelCode`, `godelSubst`), and substitution $c$-transforms and sequence
shifts (`LericoneSubst.cTransform`, `LericoneSubst.shift`) under standard Lean axioms.

## Main declarations

- `LericoneSubst`, `LericoneSubst.apply`, `LericoneSubst.ofPlain`, `LericoneSubst.apply_ofPlain`,
  `LericoneSubst.IsAtomic`, `LericoneSubst.IsAtomicInjective`.
- `LericoneSubst.apply_snocC_eq_apply_cTransform`, `LericoneSubst.cTransform`,
  `LericoneSubst.apply_cTransform_snocC`, `LericoneSubst.apply_snocC_eq_apply_append_snocC`,
  `LericoneSubst.shift`, `LericoneSubst.apply_shift_snocC`.
- `lericoneSubstOcc`, `LericoneSubst.exists_subformulaOcc_of_isAtomic`,
  `LericoneSubst.mem_varSet_apply_iff_of_isAtomic`,
  `LericoneSubst.exists_shared_lrn_of_isAtomicInjective`.
- `univAtomicSubst`, `univAtomicSubst_isAtomicInjective`, `LericoneSeq.godelCode`, `godelSubst`,
  `godelSubst_isAtomicInjective`, `godelSubst_example`.

## Source correspondence

Formalizes Section 3 substitution definitions, Gödel coding, and
transform/shift lemmas of Shawn Standefer, Shay Allen Logan, and Thomas Macaulay Ferguson,
*Topics, Non-Uniform Substitutions, and Variable Sharing* (`arXiv:2409.08942v1`,
`main.tex`):

- Definitions 5–7, Gödel coding $g$, & Example 4 (`main.tex` lines 280–319): `LericoneSubst`,
  `LericoneSubst.ofPlain`, `LericoneSubst.apply_ofPlain`, `LericoneSubst.apply`,
  `LericoneSubst.IsAtomic`, `LericoneSubst.IsAtomicInjective`, `lericoneSubstOcc`,
  `LericoneSubst.exists_shared_lrn_of_isAtomicInjective`, `univAtomicSubst`,
  `LericoneSeq.godelCode`, `godelSubst`, `godelSubst_isAtomicInjective`, `godelSubst_example`.
- Lemma 2, Definition 8, & Corollary 1 (`main.tex` lines 321–349):
  `LericoneSubst.apply_snocC_eq_apply_cTransform`, `LericoneSubst.cTransform`,
  `LericoneSubst.apply_cTransform_snocC`.
- Lemma 3, Definition 9, & Corollary 2 (`main.tex` lines 352–369):
  `LericoneSubst.apply_snocC_eq_apply_append_snocC`, `LericoneSubst.shift`,
  `LericoneSubst.apply_shift_snocC`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Lericone Substitutions, Plain Lifting, Atomic Injectivity, Transforms, and Shifts -/

/-- A lericone substitution $\sigma : \mathsf{LRCN} \times \mathsf{At}_\alpha \to
\mathcal{L}_\beta$. -/
def LericoneSubst (α : Type u) (β : Type v) : Type (max u v) :=
  LericoneSeq → α → RelevantFormula β

namespace LericoneSubst

section SubstBasic

variable {α : Type u} {β : Type v}

/-- `LericoneSubst α β` is inhabited when `β` is inhabited. -/
instance instInhabited [Inhabited β] : Inhabited (LericoneSubst α β) := ⟨fun _ _ ↦ default⟩

/-- Extensionality of lericone substitutions. -/
@[ext] theorem ext {σ τ : LericoneSubst α β} (h : ∀ x a, σ x a = τ x a) : σ = τ :=
  funext fun x ↦ funext (h x)

/-- Recursive extension of $\sigma$ to $\mathsf{LRCN} \times \mathcal{L}_\alpha \to
\mathcal{L}_\beta$. -/
def apply (σ : LericoneSubst α β) : LericoneSeq → RelevantFormula α → RelevantFormula β
  | x, .var a => σ x a
  | x, .and φ ψ => .and (σ.apply x φ) (σ.apply x ψ)
  | x, .or φ ψ => .or (σ.apply x φ) (σ.apply x ψ)
  | x, .neg φ => .neg (σ.apply (.n x) φ)
  | x, .imp φ ψ =>
    if x = .eps then .imp (σ.apply .c φ) (σ.apply .c ψ)
    else .imp (σ.apply (.l x) φ) (σ.apply (.r x) ψ)

lemma apply_def (σ : LericoneSubst α β) (x : LericoneSeq) (φ : RelevantFormula α) :
    σ.apply x φ = match φ with
      | .var a => σ x a
      | .and ψ₁ ψ₂ => .and (σ.apply x ψ₁) (σ.apply x ψ₂)
      | .or ψ₁ ψ₂ => .or (σ.apply x ψ₁) (σ.apply x ψ₂)
      | .neg ψ => .neg (σ.apply (.n x) ψ)
      | .imp ψ₁ ψ₂ =>
        if x = .eps then .imp (σ.apply .c ψ₁) (σ.apply .c ψ₂)
        else .imp (σ.apply (.l x) ψ₁) (σ.apply (.r x) ψ₂) := by cases φ <;> rfl

@[simp, grind =] theorem apply_var (σ : LericoneSubst α β) (x : LericoneSeq) (a : α) :
    σ.apply x (.var a) = σ x a := rfl
@[simp, grind =] theorem apply_and (σ : LericoneSubst α β) (x : LericoneSeq)
    (φ ψ : RelevantFormula α) :
    σ.apply x (.and φ ψ) = .and (σ.apply x φ) (σ.apply x ψ) := rfl
@[simp, grind =] theorem apply_or (σ : LericoneSubst α β) (x : LericoneSeq)
    (φ ψ : RelevantFormula α) :
    σ.apply x (.or φ ψ) = .or (σ.apply x φ) (σ.apply x ψ) := rfl
@[simp, grind =] theorem apply_neg (σ : LericoneSubst α β) (x : LericoneSeq)
    (φ : RelevantFormula α) : σ.apply x (.neg φ) = .neg (σ.apply (.n x) φ) := rfl
@[simp, grind =] theorem apply_imp_eps (σ : LericoneSubst α β) (φ ψ : RelevantFormula α) :
    σ.apply .eps (.imp φ ψ) = .imp (σ.apply .c φ) (σ.apply .c ψ) := rfl

/-- Applying `σ` to `φ.imp ψ` at `x ≠ .eps` recurses on `.l x` and `.r x`. -/
theorem apply_imp_of_ne_eps (σ : LericoneSubst α β) {x : LericoneSeq} (hx : x ≠ .eps)
    (φ ψ : RelevantFormula α) :
    σ.apply x (.imp φ ψ) = .imp (σ.apply (.l x) φ) (σ.apply (.r x) ψ) := by
  rw [apply_def]; simp [hx]

@[grind =] theorem apply_imp_snocC (σ : LericoneSubst α β) (x : Lrn)
    (φ ψ : RelevantFormula α) :
    σ.apply x.snocC (.imp φ ψ) = .imp (σ.apply (Lrn.l x).snocC φ) (σ.apply (Lrn.r x).snocC ψ) :=
  apply_imp_of_ne_eps σ (Lrn.snocC_ne_eps x) φ ψ

/-- Two lericone substitutions agreeing at `(lrcnFrom x occ, a)` for all atomic occurrences in `φ`
evaluate identically on `(x, φ)`. -/
theorem apply_congr {σ τ : LericoneSubst α β} {x : LericoneSeq} {φ : RelevantFormula α}
    (h : ∀ {a : α} (occ : SubformulaOcc φ (.var a)),
      σ (lrcnFrom x occ) a = τ (lrcnFrom x occ) a) : σ.apply x φ = τ.apply x φ := by
  induction φ generalizing x with
  | var _ => exact h .here
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ RelevantFormula.and (ih₁ fun o ↦ h (.andLeft o)) (ih₂ fun o ↦ h (.andRight o))
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ RelevantFormula.or (ih₁ fun o ↦ h (.orLeft o)) (ih₂ fun o ↦ h (.orRight o))
  | neg _ ih => exact congrArg RelevantFormula.neg (ih fun o ↦ h (.negSub o))
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx
      exact congrArg₂ RelevantFormula.imp
        (ih₁ fun o ↦ h (.impLeft o)) (ih₂ fun o ↦ h (.impRight o))
    · rw [apply_imp_of_ne_eps σ hx, apply_imp_of_ne_eps τ hx]
      exact congrArg₂ RelevantFormula.imp
        (ih₁ fun o ↦ by
          have ho := h (.impLeft o); rwa [lrcnFrom_impLeft_of_ne_eps hx] at ho)
        (ih₂ fun o ↦ by
          have ho := h (.impRight o); rwa [lrcnFrom_impRight_of_ne_eps hx] at ho)

/-- Views a plain substitution `σ₀ : α → RelevantFormula β` as a sequence-independent lericone
substitution. -/
def ofPlain (σ₀ : α → RelevantFormula β) : LericoneSubst α β := fun _ a ↦ σ₀ a
lemma ofPlain_def (σ₀ : α → RelevantFormula β) : ofPlain σ₀ = fun _ a ↦ σ₀ a := rfl
@[simp, grind =] theorem ofPlain_apply (σ₀ : α → RelevantFormula β) (x : LericoneSeq) (a : α) :
    ofPlain σ₀ x a = σ₀ a := rfl

/-- Applying `ofPlain σ₀` at any sequence `x` coincides with `φ.subst σ₀`. -/
@[simp, grind =] theorem apply_ofPlain (σ₀ : α → RelevantFormula β) (x : LericoneSeq)
    (φ : RelevantFormula α) : (ofPlain σ₀).apply x φ = φ.subst σ₀ := by
  induction φ generalizing x with
  | var _ | and _ _ _ _ | or _ _ _ _ | neg _ _ => simp [*]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [apply_imp_of_ne_eps _ hx, subst_imp, ih₁, ih₂]

/-- Plain substitutions are precisely those whose `apply` ignores the lericone sequence. -/
theorem exists_ofPlain_iff {σ : LericoneSubst α β} :
    (∃ σ₀ : α → RelevantFormula β, σ = ofPlain σ₀) ↔
      ∀ (x y : LericoneSeq) (φ : RelevantFormula α), σ.apply x φ = σ.apply y φ := by
  refine ⟨fun ⟨σ₀, hσ⟩ _ _ _ ↦ by simp [hσ], fun h ↦ ⟨fun a ↦ σ .eps a, ?_⟩⟩
  ext x a; exact h x .eps (.var a)

/-- Identity lericone substitution. -/
def id : LericoneSubst α α := ofPlain RelevantFormula.var
lemma id_def : (id : LericoneSubst α α) = ofPlain RelevantFormula.var := rfl
@[simp, grind =] theorem apply_id (x : LericoneSeq) (φ : RelevantFormula α) :
    (id : LericoneSubst α α).apply x φ = φ := by simp [id]

/-- Builds an atomic lericone substitution from `f : LericoneSeq → α → β`. -/
def ofAtomic (f : LericoneSeq → α → β) : LericoneSubst α β := fun x a ↦ .var (f x a)
lemma ofAtomic_def (f : LericoneSeq → α → β) : ofAtomic f = fun x a ↦ .var (f x a) := rfl
@[simp, grind =] theorem ofAtomic_apply (f : LericoneSeq → α → β) (x : LericoneSeq) (a : α) :
    ofAtomic f x a = .var (f x a) := rfl

/-- A lericone substitution is *atomic* when its range on atoms consists of atomic formulas. -/
def IsAtomic (σ : LericoneSubst α β) : Prop :=
  ∀ (x : LericoneSeq) (a : α), ∃ b : β, σ x a = .var b
lemma isAtomic_def (σ : LericoneSubst α β) :
    σ.IsAtomic = ∀ (x : LericoneSeq) (a : α), ∃ b : β, σ x a = .var b := rfl
@[simp, grind =] theorem isAtomic_iff {σ : LericoneSubst α β} :
    σ.IsAtomic ↔ ∀ (x : LericoneSeq) (a : α), ∃ b : β, σ x a = .var b := Iff.rfl
theorem isAtomic_ofAtomic (f : LericoneSeq → α → β) : (ofAtomic f).IsAtomic :=
  fun x a ↦ ⟨f x a, rfl⟩
theorem IsAtomic.eq_var_firstVar {σ : LericoneSubst α β} (hσ : σ.IsAtomic)
    (x : LericoneSeq) (a : α) : σ x a = .var (σ x a).firstVar := by
  obtain ⟨_, hb⟩ := hσ x a; rw [hb, firstVar_var]

/-- A lericone substitution is *atomic injective* when it is atomic and injective as a two-place
function on $\mathsf{LRCN} \times \mathsf{At}_\alpha$. -/
def IsAtomicInjective (σ : LericoneSubst α β) : Prop :=
  σ.IsAtomic ∧ Function.Injective (Function.uncurry σ)
lemma isAtomicInjective_def (σ : LericoneSubst α β) :
    σ.IsAtomicInjective = (σ.IsAtomic ∧ Function.Injective (Function.uncurry σ)) := rfl
@[simp, grind =] theorem isAtomicInjective_iff {σ : LericoneSubst α β} :
    σ.IsAtomicInjective ↔ σ.IsAtomic ∧ Function.Injective (Function.uncurry σ) := Iff.rfl
theorem IsAtomicInjective.isAtomic {σ : LericoneSubst α β} (h : σ.IsAtomicInjective) :
    σ.IsAtomic := h.1
theorem IsAtomicInjective.eq_iff {σ : LericoneSubst α β} (h : σ.IsAtomicInjective)
    {x₁ x₂ : LericoneSeq} {a₁ a₂ : α} : σ x₁ a₁ = σ x₂ a₂ ↔ x₁ = x₂ ∧ a₁ = a₂ :=
  ⟨fun heq ↦ Prod.mk.inj (h.2 (a₁ := (x₁, a₁)) (a₂ := (x₂, a₂)) heq),
    fun ⟨hx, ha⟩ ↦ hx ▸ ha ▸ rfl⟩
/-- Distinct lericone sequences map the same atom to distinct formulas under
`IsAtomicInjective`. -/
theorem IsAtomicInjective.ne_of_ne {σ : LericoneSubst α β} (h : σ.IsAtomicInjective)
    {x y : LericoneSeq} (hxy : x ≠ y) (a : α) : σ x a ≠ σ y a :=
  fun heq ↦ hxy (h.eq_iff.mp heq).1

/-- Characterization of `IsAtomicInjective` via `ofAtomic f` with `Function.uncurry f`
injective. -/
theorem isAtomicInjective_iff_exists_ofAtomic {σ : LericoneSubst α β} :
    σ.IsAtomicInjective ↔
      ∃ f : LericoneSeq → α → β, Function.Injective (Function.uncurry f) ∧ σ = ofAtomic f := by
  refine ⟨fun h ↦ ⟨fun x a ↦ (σ x a).firstVar, ?_, ?_⟩, ?_⟩
  · rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ hfa; dsimp only [Function.uncurry] at hfa
    have heq : σ x₁ a₁ = σ x₂ a₂ := by
      rw [h.isAtomic.eq_var_firstVar x₁ a₁, h.isAtomic.eq_var_firstVar x₂ a₂, hfa]
    exact Prod.ext (h.eq_iff.mp heq).1 (h.eq_iff.mp heq).2
  · ext x a; exact h.isAtomic.eq_var_firstVar x a
  · rintro ⟨f, hfinj, rfl⟩
    exact ⟨isAtomic_ofAtomic f, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ hfinj (by simpa [Function.uncurry] using h)⟩

/-- Transfer of $\overline{x}c$-evaluation to $t(\overline{x})$-evaluation across all formulas. -/
theorem apply_snocC_eq_apply_cTransform {σ τ : LericoneSubst α β}
    (h : ∀ (x : Lrn) (a : α), τ x.snocC a = σ x.cTransform a)
    (x : Lrn) (φ : RelevantFormula α) : τ.apply x.snocC φ = σ.apply x.cTransform φ := by
  induction φ generalizing x with
  | var a => exact h x a
  | and _ _ ihB ihC | or _ _ ihB ihC => simp [ihB x, ihC x]
  | neg _ ihB =>
    have hneg := ihB (.n x)
    simpa only [apply_neg, Lrn.snocC_n, Lrn.cTransform_n] using congrArg RelevantFormula.neg hneg
  | imp _ _ ihB ihC =>
    rw [apply_imp_snocC, ihB (.l x), ihC (.r x)]
    by_cases hx : x = .eps
    · subst hx; simp [Lrn.cTransform_l, Lrn.cTransform_r]
    · have hne : x.cTransform ≠ .eps := mt Lrn.cTransform_eq_eps_iff.mp hx
      rw [Lrn.cTransform_l, Lrn.cTransform_r]; simp only [hx, ↓reduceIte]
      rw [apply_imp_of_ne_eps σ hne]

/-- The $c$-transformed lericone substitution $t(\sigma)$. -/
def cTransform (σ : LericoneSubst α α) : LericoneSubst α α :=
  fun y a ↦ match y.dropTrailingC? with | some x => σ x.cTransform a | none => .var a
@[simp, grind =] theorem cTransform_snocC (σ : LericoneSubst α α) (x : Lrn) (a : α) :
    σ.cTransform x.snocC a = σ x.cTransform a := by simp [cTransform]
@[simp, grind =] theorem cTransform_toLericoneSeq (σ : LericoneSubst α α) (x : Lrn) (a : α) :
    σ.cTransform x.toLericoneSeq a = .var a := by simp [cTransform]
/-- Evaluating $t(\sigma)$ at $\overline{x}c$ equals evaluating $\sigma$ at $t(\overline{x})$. -/
@[simp, grind =] theorem apply_cTransform_snocC (σ : LericoneSubst α α) (x : Lrn)
    (φ : RelevantFormula α) : σ.cTransform.apply x.snocC φ = σ.apply x.cTransform φ :=
  apply_snocC_eq_apply_cTransform (cTransform_snocC σ) x φ

/-- Suffix-insertion transfer: $\tau(\overline{x}c, p) = \sigma(\overline{x}\overline{y}c, p)$ on
atoms extends to all formulas. -/
theorem apply_snocC_eq_apply_append_snocC {σ τ : LericoneSubst α β} (y : Lrn)
    (h : ∀ (x : Lrn) (a : α), τ x.snocC a = σ (x ++ y).snocC a)
    (x : Lrn) (φ : RelevantFormula α) : τ.apply x.snocC φ = σ.apply (x ++ y).snocC φ := by
  induction φ generalizing x with
  | var a => exact h x a
  | and _ _ ihB ihC | or _ _ ihB ihC => simp [ihB x, ihC x]
  | neg _ ihB =>
    have hneg := ihB (.n x)
    simpa only [apply_neg, Lrn.snocC_n, Lrn.n_append] using congrArg RelevantFormula.neg hneg
  | imp _ _ ihB ihC =>
    rw [apply_imp_snocC, apply_imp_snocC, ihB (.l x), ihC (.r x), Lrn.l_append, Lrn.r_append]

/-- The shifted lericone substitution $\sigma^{\overline{y}}$ for $\overline{y} \in
\mathsf{LRN}$. -/
def shift (σ : LericoneSubst α α) (y : Lrn) : LericoneSubst α α :=
  fun z a ↦ match z.dropTrailingC? with | some x => σ (x ++ y).snocC a | none => .var a
@[simp, grind =] theorem shift_snocC (σ : LericoneSubst α α) (y x : Lrn) (a : α) :
    σ.shift y x.snocC a = σ (x ++ y).snocC a := by simp [shift]
@[simp, grind =] theorem shift_toLericoneSeq (σ : LericoneSubst α α) (y x : Lrn) (a : α) :
    σ.shift y x.toLericoneSeq a = .var a := by simp [shift]
/-- Evaluating $\sigma^{\overline{y}}$ at $\overline{x}c$ equals evaluating $\sigma$ at
$\overline{x}\overline{y}c$. -/
@[simp, grind =] theorem apply_shift_snocC (σ : LericoneSubst α α) (y x : Lrn)
    (φ : RelevantFormula α) : (σ.shift y).apply x.snocC φ = σ.apply (x ++ y).snocC φ :=
  apply_snocC_eq_apply_append_snocC y (shift_snocC σ y) x φ

end SubstBasic

end LericoneSubst

/-! ### Subformula-Occurrence Pushforward, Pullback, and Explicit Gödel Substitution -/

/-- Pushforward of `occ : SubformulaOcc φ ψ` under a lericone substitution `σ` at root `x`. -/
def lericoneSubstOcc {α : Type u} {β : Type v} (σ : LericoneSubst α β) :
    ∀ (x : LericoneSeq) {φ ψ : RelevantFormula α} (occ : SubformulaOcc φ ψ),
      SubformulaOcc (σ.apply x φ) (σ.apply (lrcnFrom x occ) ψ)
  | _, _, _, .here => .here
  | x, _, _, .andLeft o => .andLeft (lericoneSubstOcc σ x o)
  | x, _, _, .andRight o => .andRight (lericoneSubstOcc σ x o)
  | x, _, _, .orLeft o => .orLeft (lericoneSubstOcc σ x o)
  | x, _, _, .orRight o => .orRight (lericoneSubstOcc σ x o)
  | x, _, _, .negSub o => .negSub (lericoneSubstOcc σ (.n x) o)
  | x, .imp φ₁ φ₂, _, .impLeft o =>
    if hx : x = .eps then hx ▸ .impLeft (lericoneSubstOcc σ .c o)
    else LericoneSubst.apply_imp_of_ne_eps σ hx φ₁ φ₂ ▸
      lrcnFrom_impLeft_of_ne_eps hx o ▸ .impLeft (lericoneSubstOcc σ (.l x) o)
  | x, .imp φ₁ φ₂, _, .impRight o =>
    if hx : x = .eps then hx ▸ .impRight (lericoneSubstOcc σ .c o)
    else LericoneSubst.apply_imp_of_ne_eps σ hx φ₁ φ₂ ▸
      lrcnFrom_impRight_of_ne_eps hx o ▸ .impRight (lericoneSubstOcc σ (.r x) o)

namespace LericoneSubst

section AtomicConsequences

variable {α : Type u} {β : Type v}

private lemma exists_subformulaOcc_of_isAtomic_aux {σ : LericoneSubst α β} (hσ : σ.IsAtomic)
    {x : LericoneSeq} {φ : RelevantFormula α} {ψ : RelevantFormula β} {b : β}
    (hψ : ψ = σ.apply x φ) (occ' : SubformulaOcc ψ (.var b)) :
    ∃ (a : α) (occ : SubformulaOcc φ (.var a)),
      σ (lrcnFrom x occ) a = .var b ∧ ∀ y, lrcnFrom y occ = lrcnFrom y occ' := by
  induction φ generalizing x ψ with
  | var a =>
    obtain ⟨_, hc⟩ := hσ x a
    simp only [apply_var, hc] at hψ
    subst hψ; cases occ'
    exact ⟨a, .here, hc, fun _ ↦ rfl⟩
  | and _ _ ih₁ ih₂ =>
    subst hψ; cases occ' with
    | andLeft o => obtain ⟨a, occ, hb, hl⟩ := ih₁ rfl o; exact ⟨a, .andLeft occ, hb, hl⟩
    | andRight o => obtain ⟨a, occ, hb, hl⟩ := ih₂ rfl o; exact ⟨a, .andRight occ, hb, hl⟩
  | or _ _ ih₁ ih₂ =>
    subst hψ; cases occ' with
    | orLeft o => obtain ⟨a, occ, hb, hl⟩ := ih₁ rfl o; exact ⟨a, .orLeft occ, hb, hl⟩
    | orRight o => obtain ⟨a, occ, hb, hl⟩ := ih₂ rfl o; exact ⟨a, .orRight occ, hb, hl⟩
  | neg _ ih =>
    subst hψ; cases occ' with
    | negSub o => obtain ⟨a, occ, hb, hl⟩ := ih rfl o; exact ⟨a, .negSub occ, hb, fun y ↦ hl (.n y)⟩
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; rw [apply_imp_eps] at hψ; subst hψ; cases occ' with
      | impLeft o =>
        obtain ⟨a, occ, hb, hl⟩ := ih₁ rfl o
        exact ⟨a, .impLeft occ, hb, fun _ ↦ by simp [hl]⟩
      | impRight o =>
        obtain ⟨a, occ, hb, hl⟩ := ih₂ rfl o
        exact ⟨a, .impRight occ, hb, fun _ ↦ by simp [hl]⟩
    · rw [apply_imp_of_ne_eps σ hx] at hψ; subst hψ; cases occ' with
      | impLeft o =>
        obtain ⟨a, occ, hb, hl⟩ := ih₁ rfl o
        exact ⟨a, .impLeft occ, by rwa [lrcnFrom_impLeft_of_ne_eps hx], fun _ ↦ by simp [hl]⟩
      | impRight o =>
        obtain ⟨a, occ, hb, hl⟩ := ih₂ rfl o
        exact ⟨a, .impRight occ, by rwa [lrcnFrom_impRight_of_ne_eps hx], fun _ ↦ by simp [hl]⟩

/-- Pullback of an atomic occurrence in `σ.apply x φ` when `σ` is atomic. -/
theorem exists_subformulaOcc_of_isAtomic {σ : LericoneSubst α β} (hσ : σ.IsAtomic)
    {x : LericoneSeq} {φ : RelevantFormula α} {b : β}
    (occ' : SubformulaOcc (σ.apply x φ) (.var b)) :
    ∃ (a : α) (occ : SubformulaOcc φ (.var a)),
      σ (lrcnFrom x occ) a = .var b ∧ ∀ y, lrcnFrom y occ = lrcnFrom y occ' :=
  exists_subformulaOcc_of_isAtomic_aux hσ rfl occ'

/-- Variable support of `σ.apply x φ` when `σ` is atomic. -/
theorem mem_varSet_apply_iff_of_isAtomic {σ : LericoneSubst α β} (hσ : σ.IsAtomic)
    {x : LericoneSeq} {φ : RelevantFormula α} {b : β} :
    b ∈ (σ.apply x φ).varSet ↔
      ∃ (a : α) (occ : SubformulaOcc φ (.var a)), σ (lrcnFrom x occ) a = .var b := by
  rw [mem_varSet_iff_nonempty_subformulaOcc]
  refine ⟨fun ⟨occ'⟩ ↦ ?_, fun ⟨a, occ, h⟩ ↦ ?_⟩
  · obtain ⟨a, occ, hab, -⟩ := exists_subformulaOcc_of_isAtomic hσ occ'; exact ⟨a, occ, hab⟩
  · have hocc := lericoneSubstOcc σ x occ; simp only [apply_var, h] at hocc; exact ⟨hocc⟩

/-- Under an atomic injective `ι`, any atom `b` occurring in `ι.apply .eps φ₁` and
`ι.apply .eps φ₂` occurs at the identical lericone sequence in both. -/
theorem lrcn_eq_of_isAtomicInjective {ι : LericoneSubst α β} (hι : ι.IsAtomicInjective)
    {φ₁ φ₂ : RelevantFormula α} {b : β}
    (occ₁ : SubformulaOcc (ι.apply .eps φ₁) (.var b))
    (occ₂ : SubformulaOcc (ι.apply .eps φ₂) (.var b)) : lrcn occ₁ = lrcn occ₂ := by
  obtain ⟨_, o₁, hb₁, hl₁⟩ := exists_subformulaOcc_of_isAtomic hι.isAtomic occ₁
  obtain ⟨_, o₂, hb₂, hl₂⟩ := exists_subformulaOcc_of_isAtomic hι.isAtomic occ₂
  have hseq := (hι.eq_iff.mp (hb₁.trans hb₂.symm)).1
  rw [lrcn_def, lrcn_def, ← hl₁ .eps, hseq, hl₂ .eps]

/-- Variable-sharing bridge for atomic injective substitutions evaluated at `.c`. -/
theorem exists_shared_lrn_of_isAtomicInjective {ι : LericoneSubst α β}
    (hι : ι.IsAtomicInjective) {A B : RelevantFormula α}
    (hshare : ((ι.apply .c A).varSet ∩ (ι.apply .c B).varSet).Nonempty) :
    ∃ (a : α) (x : Lrn) (occA : SubformulaOcc A (.var a)) (occB : SubformulaOcc B (.var a)),
      lrcn (SubformulaOcc.impLeft (φ₂ := B) occA) = x.snocC ∧
      lrcn (SubformulaOcc.impRight (φ₁ := A) occB) = x.snocC ∧
      lrn occA = x ∧ lrn occB = x := by
  obtain ⟨_, hbA, hbB⟩ := hshare
  obtain ⟨a₁, occA, hA⟩ := (mem_varSet_apply_iff_of_isAtomic hι.isAtomic).mp hbA
  obtain ⟨_, occB, hB⟩ := (mem_varSet_apply_iff_of_isAtomic hι.isAtomic).mp hbB
  obtain ⟨hseq, rfl⟩ := hι.eq_iff.mp (hA.trans hB.symm)
  simp only [lrcnFrom_c, Lrn.snocC_inj] at hseq
  exact ⟨a₁, lrn occA, occA, occB, by simp, by simp [← hseq], rfl, hseq.symm⟩

end AtomicConsequences

end LericoneSubst

/-- Universal polymorphic atomic injective substitution `(x, a) ↦ .var (x, a)`. -/
def univAtomicSubst {α : Type u} : LericoneSubst α (LericoneSeq × α) :=
  LericoneSubst.ofAtomic Prod.mk

@[simp, grind =] theorem univAtomicSubst_apply {α : Type u} (x : LericoneSeq) (a : α) :
    univAtomicSubst x a = .var (x, a) := rfl

/-- `univAtomicSubst` is atomic injective for every variable carrier `α`. -/
theorem univAtomicSubst_isAtomicInjective {α : Type u} :
    (univAtomicSubst (α := α)).IsAtomicInjective :=
  LericoneSubst.isAtomicInjective_iff_exists_ofAtomic.mpr ⟨Prod.mk, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ h, rfl⟩

namespace LericoneSeq

/-- List of positive symbol codes ($g(l) = 1, g(r) = 2, g(c) = 3, g(n) = 4$) from left to right. -/
def toCodeList : LericoneSeq → List ℕ
  | .eps => []
  | .c => [3]
  | .l s => 1 :: s.toCodeList
  | .r s => 2 :: s.toCodeList
  | .n s => 4 :: s.toCodeList

private lemma one_le_of_mem_toCodeList {s : LericoneSeq} {e : ℕ} (he : e ∈ s.toCodeList) :
    1 ≤ e := by
  induction s with
  | eps => simp [toCodeList] at he
  | c => simp [toCodeList] at he; omega
  | l _ ih | r _ ih | n _ ih =>
    simp only [toCodeList, List.mem_cons] at he
    rcases he with rfl | hm <;> [omega; exact ih hm]

private lemma toCodeList_injective : Function.Injective toCodeList
  | .eps, .eps, _ | .c, .c, _ => rfl
  | .l _, .l _, h => congrArg l (toCodeList_injective (List.cons.inj h).2)
  | .r _, .r _, h => congrArg r (toCodeList_injective (List.cons.inj h).2)
  | .n _, .n _, h => congrArg n (toCodeList_injective (List.cons.inj h).2)

/-- Auxiliary prime-power product starting at 0-based prime index `k` (`Nat.nth Nat.Prime k`). -/
noncomputable def godelCodeAux : ℕ → List ℕ → ℕ
  | _, [] => 1
  | k, e :: es => (Nat.nth Nat.Prime k) ^ e * godelCodeAux (k + 1) es

/-- Gödel code $g(\overline{x}) = \prod_{i=2}^{n+1} \pi_i^{g(x_{i-1})}$ of $\overline{x} \in
\mathsf{LRCN}$. -/
noncomputable def godelCode (x : LericoneSeq) : ℕ := godelCodeAux 1 x.toCodeList

@[simp, grind =] theorem godelCode_eps : eps.godelCode = 1 := rfl

private lemma prime_nth_prime (k : ℕ) : Nat.Prime (Nat.nth Nat.Prime k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma godelCodeAux_ne_zero (k : ℕ) (es : List ℕ) : godelCodeAux k es ≠ 0 := by
  induction es generalizing k with
  | nil => simp [godelCodeAux]
  | cons e _ ih => exact mul_ne_zero (pow_ne_zero e (prime_nth_prime k).ne_zero) (ih (k + 1))

private lemma factorization_godelCodeAux_of_lt {m k : ℕ} (hmk : m < k) (es : List ℕ) :
    (godelCodeAux k es).factorization (Nat.nth Nat.Prime m) = 0 := by
  induction es generalizing k with
  | nil => simp [godelCodeAux]
  | cons e es ih =>
    have hp_k := prime_nth_prime k
    have hne := nth_prime_strictMono.injective.ne hmk.ne
    rw [godelCodeAux, Nat.factorization_mul (pow_ne_zero e hp_k.ne_zero)
        (godelCodeAux_ne_zero (k + 1) es), Finsupp.coe_add, Pi.add_apply,
      ih (Nat.lt_succ_of_lt hmk), add_zero, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hp_k.factorization, Finsupp.single_eq_of_ne hne, mul_zero]

private lemma factorization_godelCodeAux_self (k e : ℕ) (es : List ℕ) :
    (godelCodeAux k (e :: es)).factorization (Nat.nth Nat.Prime k) = e := by
  have hp_k := prime_nth_prime k
  rw [godelCodeAux, Nat.factorization_mul (pow_ne_zero e hp_k.ne_zero)
      (godelCodeAux_ne_zero (k + 1) es), Finsupp.coe_add, Pi.add_apply,
    factorization_godelCodeAux_of_lt (Nat.lt_succ_self k) es, add_zero,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp_k.factorization_self, mul_one]

private lemma godelCodeAux_injective_of_pos (k : ℕ) {l₁ l₂ : List ℕ}
    (hl₁ : ∀ e ∈ l₁, 1 ≤ e) (hl₂ : ∀ e ∈ l₂, 1 ≤ e)
    (h : godelCodeAux k l₁ = godelCodeAux k l₂) : l₁ = l₂ := by
  induction l₁ generalizing k l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons e₂ _ =>
      have hf := congrArg (fun n ↦ n.factorization (Nat.nth Nat.Prime k)) h.symm
      rw [factorization_godelCodeAux_self] at hf
      simp only [godelCodeAux, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at hf
      have := hl₂ e₂ List.mem_cons_self; omega
  | cons e₁ _ ih =>
    cases l₂ with
    | nil =>
      have hf := congrArg (fun n ↦ n.factorization (Nat.nth Nat.Prime k)) h
      rw [factorization_godelCodeAux_self] at hf
      simp only [godelCodeAux, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at hf
      have := hl₁ e₁ List.mem_cons_self; omega
    | cons e₂ _ =>
      have hf := congrArg (fun n ↦ n.factorization (Nat.nth Nat.Prime k)) h
      rw [factorization_godelCodeAux_self, factorization_godelCodeAux_self] at hf
      subst hf; simp only [godelCodeAux] at h
      exact congrArg (e₁ :: ·)
        (ih (k + 1) (fun e he ↦ hl₁ e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hl₂ e (List.mem_cons_of_mem _ he))
          (Nat.mul_left_cancel (pow_pos (prime_nth_prime k).pos e₁) h))

/-- Every Gödel sequence code $g(\overline{x})$ is nonzero. -/
theorem godelCode_ne_zero (x : LericoneSeq) : x.godelCode ≠ 0 := godelCodeAux_ne_zero 1 x.toCodeList

/-- Prime factorization of $g(\overline{x})$ at $2$ vanishes. -/
theorem factorization_godelCode_two (x : LericoneSeq) : x.godelCode.factorization 2 = 0 := by
  have h := factorization_godelCodeAux_of_lt (m := 0) (k := 1) Nat.zero_lt_one x.toCodeList
  rwa [Nat.nth_prime_zero_eq_two] at h

/-- Gödel coding $g : \mathsf{LRCN} \to \mathbb{N}$ is injective. -/
theorem godelCode_injective : Function.Injective godelCode := fun _ _ h ↦
  toCodeList_injective (godelCodeAux_injective_of_pos 1
    (fun _ ↦ one_le_of_mem_toCodeList) (fun _ ↦ one_le_of_mem_toCodeList) h)
@[simp, grind =] theorem godelCode_inj {x y : LericoneSeq} :
    x.godelCode = y.godelCode ↔ x = y := godelCode_injective.eq_iff
end LericoneSeq

/-- Explicit Gödel-coding lericone substitution $g(\overline{x}, p_i) = p_{2^i g(\overline{x})}$. -/
noncomputable def godelSubst : LericoneSubst ℕ ℕ :=
  LericoneSubst.ofAtomic fun x i ↦ 2 ^ i * x.godelCode
@[simp, grind =] theorem godelSubst_apply (x : LericoneSeq) (i : ℕ) :
    godelSubst x i = .var (2 ^ i * x.godelCode) := rfl

/-- `godelSubst` is atomic injective on `LericoneSeq × ℕ`. -/
theorem godelSubst_isAtomicInjective : godelSubst.IsAtomicInjective := by
  rw [LericoneSubst.isAtomicInjective_iff_exists_ofAtomic]
  refine ⟨fun x i ↦ 2 ^ i * x.godelCode, ?_, rfl⟩
  rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h; dsimp only [Function.uncurry] at h
  have hf := congrArg (fun n : ℕ ↦ n.factorization 2) h
  rw [Nat.factorization_mul (pow_ne_zero i₁ (by decide)) x₁.godelCode_ne_zero,
    Nat.factorization_mul (pow_ne_zero i₂ (by decide)) x₂.godelCode_ne_zero] at hf
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self, mul_one,
    x₁.factorization_godelCode_two, x₂.factorization_godelCode_two, add_zero] at hf
  subst hf
  exact Prod.ext (LericoneSeq.godelCode_injective
    (Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) i₁) h)) rfl

/-- Concrete computation $g(\varepsilon, \neg p_1 \to (p_1 \to p_1)) =
\neg p_{20250} \to (p_{750} \to p_{2250})$. -/
theorem godelSubst_example :
    godelSubst.apply .eps (.imp (.neg (.var 1)) (.imp (.var 1) (.var 1))) =
      .imp (.neg (.var 20250)) (.imp (.var 750) (.var 2250)) := by
  simp only [LericoneSubst.apply_imp_eps, LericoneSubst.apply_neg,
    LericoneSubst.apply_imp_of_ne_eps godelSubst (x := .c) nofun,
    LericoneSubst.apply_var, godelSubst_apply, LericoneSeq.godelCode, LericoneSeq.toCodeList,
    LericoneSeq.godelCodeAux, Nat.nth_prime_one_eq_three]
  norm_num

end Papers.arxiv_2409_08942
