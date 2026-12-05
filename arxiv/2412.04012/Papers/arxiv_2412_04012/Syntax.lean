module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "On Explicit Solutions to
   Fixed-Point Equations in Propositional Dynamic Logic", arXiv:2412.04012 (v1),
   https://arxiv.org/abs/2412.04012. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
# Syntax of Propositional Dynamic Logic with Variables

This module defines the mutually recursive grammar of formulae (`Formula`) and programs
(`Program`) for Propositional Dynamic Logic (`PDL`) extended with positive propositional
variables from Section 2 (`body-logical-prelims.tex`, lines 3--14) of Tim S. Lyon,
*On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`).

## Main declarations

- `Formula`, `Program`: Mutually inductive syntax of NNF `PDL` formulae with variables and
  regular programs with tests.
- `Formula.vars`, `Program.vars`, `Formula.IsPDL`, `Formula.IsXFree`, `Program.IsXFree`:
  Variable occurrences, the variable-free fragment `L_PDL`, and the `x`-free fragment `L_x`.
- `Formula.subst`, `Program.subst`: Simultaneous substitution of a formula for a variable `x`.
- `Formula.negNNF`: Syntactic NNF negation fixing variables (`x̄ := x`).
- `Formula.top`, `Formula.bot`, `Formula.trueNeg`: Truth constants and PDL-definable exact
  semantic negation `[φ?]⊥`.
- `Formula.imp`, `Formula.iffLit`, `Formula.iffSyn`, `Formula.iffTrue`: Syntactic implication,
  the literal biconditional definition from `body-logical-prelims.tex:13`, the repaired
  syntactic biconditional, and the true-negation biconditional.
- `Program.compChain`, `Formula.bigAnd`, `Formula.bigOr`: Non-empty iterated composition,
  conjunction, and disjunction.
-/

public section

namespace Papers.arxiv_2412_04012

universe u v w

mutual
/-- Formulae of Propositional Dynamic Logic in negation normal form extended with positive
variables (`body-logical-prelims.tex`, line 5). -/
inductive Formula (PropAtom : Type u) (Var : Type v) (AtomProg : Type w) :
    Type (max u v w) where
  | var (x : Var)
  | posAtom (p : PropAtom)
  | negAtom (p : PropAtom)
  | or (φ ψ : Formula PropAtom Var AtomProg)
  | and (φ ψ : Formula PropAtom Var AtomProg)
  | dia (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg)
  | box (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg)

/-- Regular programs with tests for Propositional Dynamic Logic
(`body-logical-prelims.tex`, line 7). -/
inductive Program (PropAtom : Type u) (Var : Type v) (AtomProg : Type w) :
    Type (max u v w) where
  | atom (a : AtomProg)
  | test (φ : Formula PropAtom Var AtomProg)
  | comp (α β : Program PropAtom Var AtomProg)
  | choice (α β : Program PropAtom Var AtomProg)
  | star (α : Program PropAtom Var AtomProg)
end

variable {PropAtom : Type u} {Var : Type v} {AtomProg : Type w}

mutual
/-- The set of variables occurring in a formula (`Var(φ)` in `body-logical-prelims.tex:11`). -/
def Formula.vars : Formula PropAtom Var AtomProg → Set Var
  | .var x => {x}
  | .posAtom _ => ∅
  | .negAtom _ => ∅
  | .or φ ψ => φ.vars ∪ ψ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .dia α φ => α.vars ∪ φ.vars
  | .box α φ => α.vars ∪ φ.vars

/-- The set of variables occurring in a program (`Var(α)` in `body-logical-prelims.tex:11`). -/
def Program.vars : Program PropAtom Var AtomProg → Set Var
  | .atom _ => ∅
  | .test φ => φ.vars
  | .comp α β => α.vars ∪ β.vars
  | .choice α β => α.vars ∪ β.vars
  | .star α => α.vars
end

@[simp] theorem Formula.vars_var (x : Var) :
    (Formula.var x : Formula PropAtom Var AtomProg).vars = {x} := by rfl

@[simp] theorem Formula.vars_posAtom (p : PropAtom) :
    (Formula.posAtom p : Formula PropAtom Var AtomProg).vars = ∅ := by rfl

@[simp] theorem Formula.vars_negAtom (p : PropAtom) :
    (Formula.negAtom p : Formula PropAtom Var AtomProg).vars = ∅ := by rfl

@[simp] theorem Formula.vars_or (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp] theorem Formula.vars_and (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp] theorem Formula.vars_dia (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.dia α φ).vars = α.vars ∪ φ.vars := by rfl

@[simp] theorem Formula.vars_box (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.box α φ).vars = α.vars ∪ φ.vars := by rfl

@[simp] theorem Program.vars_atom (a : AtomProg) :
    (Program.atom a : Program PropAtom Var AtomProg).vars = ∅ := by rfl

@[simp] theorem Program.vars_test (φ : Formula PropAtom Var AtomProg) :
    (Program.test φ).vars = φ.vars := by rfl

@[simp] theorem Program.vars_comp (α β : Program PropAtom Var AtomProg) :
    (α.comp β).vars = α.vars ∪ β.vars := by rfl

@[simp] theorem Program.vars_choice (α β : Program PropAtom Var AtomProg) :
    (α.choice β).vars = α.vars ∪ β.vars := by rfl

@[simp] theorem Program.vars_star (α : Program PropAtom Var AtomProg) :
    α.star.vars = α.vars := by rfl

/-- Membership in the traditional variable-free language `L_PDL`
(`body-logical-prelims.tex`, line 11). -/
def Formula.IsPDL (φ : Formula PropAtom Var AtomProg) : Prop :=
  φ.vars = ∅

/-- Variable-freeness for programs (`Var(α) = ∅`). -/
def Program.IsPDL (α : Program PropAtom Var AtomProg) : Prop :=
  α.vars = ∅

/-- Membership in the `x`-free language `L_x` (`body-logical-prelims.tex`, line 11). -/
def Formula.IsXFree (x : Var) (φ : Formula PropAtom Var AtomProg) : Prop :=
  x ∉ φ.vars

/-- `x`-freeness for programs (`x ∉ Var(α)`, `body-eq-solutions.tex`, line 16). -/
def Program.IsXFree (x : Var) (α : Program PropAtom Var AtomProg) : Prop :=
  x ∉ α.vars

theorem Formula.isPDL_def (φ : Formula PropAtom Var AtomProg) :
    φ.IsPDL ↔ φ.vars = ∅ := by rfl

theorem Program.isPDL_def (α : Program PropAtom Var AtomProg) :
    α.IsPDL ↔ α.vars = ∅ := by rfl

theorem Formula.isXFree_def (x : Var) (φ : Formula PropAtom Var AtomProg) :
    φ.IsXFree x ↔ x ∉ φ.vars := by rfl

theorem Program.isXFree_def (x : Var) (α : Program PropAtom Var AtomProg) :
    α.IsXFree x ↔ x ∉ α.vars := by rfl

@[simp] theorem Formula.isXFree_posAtom (x : Var) (p : PropAtom) :
    (Formula.posAtom p : Formula PropAtom Var AtomProg).IsXFree x := by
  simp [Formula.isXFree_def]

@[simp] theorem Formula.isXFree_negAtom (x : Var) (p : PropAtom) :
    (Formula.negAtom p : Formula PropAtom Var AtomProg).IsXFree x := by
  simp [Formula.isXFree_def]

@[simp] theorem Formula.isXFree_or (x : Var) (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.or ψ).IsXFree x ↔ φ.IsXFree x ∧ ψ.IsXFree x := by
  simp [Formula.isXFree_def, Set.mem_union, not_or]

@[simp] theorem Formula.isXFree_and (x : Var) (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.and ψ).IsXFree x ↔ φ.IsXFree x ∧ ψ.IsXFree x := by
  simp [Formula.isXFree_def, Set.mem_union, not_or]

@[simp] theorem Formula.isXFree_dia (x : Var) (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.dia α φ).IsXFree x ↔ α.IsXFree x ∧ φ.IsXFree x := by
  simp [Formula.isXFree_def, Program.isXFree_def, Set.mem_union, not_or]

@[simp] theorem Formula.isXFree_box (x : Var) (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.box α φ).IsXFree x ↔ α.IsXFree x ∧ φ.IsXFree x := by
  simp [Formula.isXFree_def, Program.isXFree_def, Set.mem_union, not_or]

@[simp] theorem Program.isXFree_atom (x : Var) (a : AtomProg) :
    (Program.atom a : Program PropAtom Var AtomProg).IsXFree x := by
  simp [Program.isXFree_def]

@[simp] theorem Program.isXFree_test (x : Var) (φ : Formula PropAtom Var AtomProg) :
    (Program.test φ).IsXFree x ↔ φ.IsXFree x := by
  simp [Program.isXFree_def, Formula.isXFree_def]

@[simp] theorem Program.isXFree_comp (x : Var) (α β : Program PropAtom Var AtomProg) :
    (α.comp β).IsXFree x ↔ α.IsXFree x ∧ β.IsXFree x := by
  simp [Program.isXFree_def, Set.mem_union, not_or]

@[simp] theorem Program.isXFree_choice (x : Var) (α β : Program PropAtom Var AtomProg) :
    (α.choice β).IsXFree x ↔ α.IsXFree x ∧ β.IsXFree x := by
  simp [Program.isXFree_def, Set.mem_union, not_or]

@[simp] theorem Program.isXFree_star (x : Var) (α : Program PropAtom Var AtomProg) :
    α.star.IsXFree x ↔ α.IsXFree x := by
  simp [Program.isXFree_def]

theorem Formula.IsPDL.isXFree {φ : Formula PropAtom Var AtomProg} (h : φ.IsPDL) (x : Var) :
    φ.IsXFree x := by
  rw [Formula.isXFree_def, (Formula.isPDL_def φ).mp h]
  simp

theorem Program.IsPDL.isXFree {α : Program PropAtom Var AtomProg} (h : α.IsPDL) (x : Var) :
    α.IsXFree x := by
  rw [Program.isXFree_def, (Program.isPDL_def α).mp h]
  simp

@[simp] theorem Formula.isPDL_posAtom (p : PropAtom) :
    (Formula.posAtom p : Formula PropAtom Var AtomProg).IsPDL := by
  simp [Formula.isPDL_def]

@[simp] theorem Formula.isPDL_negAtom (p : PropAtom) :
    (Formula.negAtom p : Formula PropAtom Var AtomProg).IsPDL := by
  simp [Formula.isPDL_def]

@[simp] theorem Formula.isPDL_or (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.or ψ).IsPDL ↔ φ.IsPDL ∧ ψ.IsPDL := by
  simp [Formula.isPDL_def, Set.eq_empty_iff_forall_notMem, not_or, forall_and]

@[simp] theorem Formula.isPDL_and (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.and ψ).IsPDL ↔ φ.IsPDL ∧ ψ.IsPDL := by
  simp [Formula.isPDL_def, Set.eq_empty_iff_forall_notMem, not_or, forall_and]

@[simp] theorem Formula.isPDL_dia (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.dia α φ).IsPDL ↔ α.IsPDL ∧ φ.IsPDL := by
  simp [Formula.isPDL_def, Program.isPDL_def, Set.eq_empty_iff_forall_notMem, not_or, forall_and]

@[simp] theorem Formula.isPDL_box (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.box α φ).IsPDL ↔ α.IsPDL ∧ φ.IsPDL := by
  simp [Formula.isPDL_def, Program.isPDL_def, Set.eq_empty_iff_forall_notMem, not_or, forall_and]

@[simp] theorem Program.isPDL_atom (a : AtomProg) :
    (Program.atom a : Program PropAtom Var AtomProg).IsPDL := by
  simp [Program.isPDL_def]

@[simp] theorem Program.isPDL_test (φ : Formula PropAtom Var AtomProg) :
    (Program.test φ).IsPDL ↔ φ.IsPDL := by rfl

@[simp] theorem Program.isPDL_comp (α β : Program PropAtom Var AtomProg) :
    (α.comp β).IsPDL ↔ α.IsPDL ∧ β.IsPDL := by
  simp [Program.isPDL_def, Set.eq_empty_iff_forall_notMem, not_or, forall_and]

@[simp] theorem Program.isPDL_choice (α β : Program PropAtom Var AtomProg) :
    (α.choice β).IsPDL ↔ α.IsPDL ∧ β.IsPDL := by
  simp [Program.isPDL_def, Set.eq_empty_iff_forall_notMem, not_or, forall_and]

@[simp] theorem Program.isPDL_star (α : Program PropAtom Var AtomProg) :
    α.star.IsPDL ↔ α.IsPDL := by rfl

mutual
/-- Substitution of `ψ` for all occurrences of variable `x` in a formula (`φ(ψ)` in
`body-eq-solutions.tex`, line 3). -/
noncomputable def Formula.subst (φ : Formula PropAtom Var AtomProg) (x : Var)
    (ψ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  match φ with
  | .var y => @ite _ (y = x) (Classical.propDecidable _) ψ (.var y)
  | .posAtom p => .posAtom p
  | .negAtom p => .negAtom p
  | .or φ₁ φ₂ => .or (φ₁.subst x ψ) (φ₂.subst x ψ)
  | .and φ₁ φ₂ => .and (φ₁.subst x ψ) (φ₂.subst x ψ)
  | .dia α φ₁ => .dia (α.subst x ψ) (φ₁.subst x ψ)
  | .box α φ₁ => .box (α.subst x ψ) (φ₁.subst x ψ)

/-- Substitution of `ψ` for all occurrences of variable `x` inside test programs of `α`. -/
noncomputable def Program.subst (α : Program PropAtom Var AtomProg) (x : Var)
    (ψ : Formula PropAtom Var AtomProg) : Program PropAtom Var AtomProg :=
  match α with
  | .atom a => .atom a
  | .test φ => .test (φ.subst x ψ)
  | .comp α₁ α₂ => .comp (α₁.subst x ψ) (α₂.subst x ψ)
  | .choice α₁ α₂ => .choice (α₁.subst x ψ) (α₂.subst x ψ)
  | .star α₁ => .star (α₁.subst x ψ)
end

@[simp] theorem Formula.subst_var_self (x : Var) (ψ : Formula PropAtom Var AtomProg) :
    (Formula.var x).subst x ψ = ψ := by
  change @ite _ (x = x) (Classical.propDecidable _) ψ (.var x) = ψ
  simp

@[simp] theorem Formula.subst_var_of_ne {x y : Var} (h : y ≠ x)
    (ψ : Formula PropAtom Var AtomProg) :
    (Formula.var y).subst x ψ = .var y := by
  change @ite _ (y = x) (Classical.propDecidable _) ψ (.var y) = .var y
  simp [h]

@[simp] theorem Formula.subst_posAtom (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (p : PropAtom) :
    (Formula.posAtom p).subst x ψ = .posAtom p := by rfl

@[simp] theorem Formula.subst_negAtom (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (p : PropAtom) :
    (Formula.negAtom p).subst x ψ = .negAtom p := by rfl

@[simp] theorem Formula.subst_or (x : Var) (ψ φ₁ φ₂ : Formula PropAtom Var AtomProg) :
    (φ₁.or φ₂).subst x ψ = (φ₁.subst x ψ).or (φ₂.subst x ψ) := by rfl

@[simp] theorem Formula.subst_and (x : Var) (ψ φ₁ φ₂ : Formula PropAtom Var AtomProg) :
    (φ₁.and φ₂).subst x ψ = (φ₁.subst x ψ).and (φ₂.subst x ψ) := by rfl

@[simp] theorem Formula.subst_dia (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    (Formula.dia α φ).subst x ψ = .dia (α.subst x ψ) (φ.subst x ψ) := by rfl

@[simp] theorem Formula.subst_box (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg) :
    (Formula.box α φ).subst x ψ = .box (α.subst x ψ) (φ.subst x ψ) := by rfl

@[simp] theorem Program.subst_atom (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (a : AtomProg) :
    (Program.atom a).subst x ψ = .atom a := by rfl

@[simp] theorem Program.subst_test (x : Var) (ψ φ : Formula PropAtom Var AtomProg) :
    (Program.test φ).subst x ψ = .test (φ.subst x ψ) := by rfl

@[simp] theorem Program.subst_comp (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (α β : Program PropAtom Var AtomProg) :
    (α.comp β).subst x ψ = (α.subst x ψ).comp (β.subst x ψ) := by rfl

@[simp] theorem Program.subst_choice (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (α β : Program PropAtom Var AtomProg) :
    (α.choice β).subst x ψ = (α.subst x ψ).choice (β.subst x ψ) := by rfl

@[simp] theorem Program.subst_star (x : Var) (ψ : Formula PropAtom Var AtomProg)
    (α : Program PropAtom Var AtomProg) :
    α.star.subst x ψ = (α.subst x ψ).star := by rfl

mutual
/-- Substituting for `x` in an `x`-free formula leaves it unchanged. -/
theorem Formula.subst_eq_self_of_isXFree {x : Var} (φ : Formula PropAtom Var AtomProg)
    (h : φ.IsXFree x) (ψ : Formula PropAtom Var AtomProg) :
    φ.subst x ψ = φ := by
  match φ with
  | .var y =>
    have hne : y ≠ x := fun hy => h (by simp [hy])
    exact Formula.subst_var_of_ne hne ψ
  | .posAtom _ => rfl
  | .negAtom _ => rfl
  | .or φ₁ φ₂ =>
    rw [Formula.isXFree_or] at h
    simp [Formula.subst_eq_self_of_isXFree φ₁ h.1 ψ, Formula.subst_eq_self_of_isXFree φ₂ h.2 ψ]
  | .and φ₁ φ₂ =>
    rw [Formula.isXFree_and] at h
    simp [Formula.subst_eq_self_of_isXFree φ₁ h.1 ψ, Formula.subst_eq_self_of_isXFree φ₂ h.2 ψ]
  | .dia α φ₁ =>
    rw [Formula.isXFree_dia] at h
    simp [Program.subst_eq_self_of_isXFree α h.1 ψ, Formula.subst_eq_self_of_isXFree φ₁ h.2 ψ]
  | .box α φ₁ =>
    rw [Formula.isXFree_box] at h
    simp [Program.subst_eq_self_of_isXFree α h.1 ψ, Formula.subst_eq_self_of_isXFree φ₁ h.2 ψ]

/-- Substituting for `x` in an `x`-free program leaves it unchanged. -/
theorem Program.subst_eq_self_of_isXFree {x : Var} (α : Program PropAtom Var AtomProg)
    (h : α.IsXFree x) (ψ : Formula PropAtom Var AtomProg) :
    α.subst x ψ = α := by
  match α with
  | .atom _ => rfl
  | .test φ =>
    rw [Program.isXFree_test] at h
    simp [Formula.subst_eq_self_of_isXFree φ h ψ]
  | .comp α₁ α₂ =>
    rw [Program.isXFree_comp] at h
    simp [Program.subst_eq_self_of_isXFree α₁ h.1 ψ, Program.subst_eq_self_of_isXFree α₂ h.2 ψ]
  | .choice α₁ α₂ =>
    rw [Program.isXFree_choice] at h
    simp [Program.subst_eq_self_of_isXFree α₁ h.1 ψ, Program.subst_eq_self_of_isXFree α₂ h.2 ψ]
  | .star α₁ =>
    rw [Program.isXFree_star] at h
    simp [Program.subst_eq_self_of_isXFree α₁ h ψ]
end

mutual
/-- Variables of `φ(ψ)` are contained in `(Var(φ) \ {x}) ∪ Var(ψ)`. -/
theorem Formula.vars_subst_subset (φ : Formula PropAtom Var AtomProg) (x : Var)
    (ψ : Formula PropAtom Var AtomProg) :
    (φ.subst x ψ).vars ⊆ (φ.vars \ {x}) ∪ ψ.vars := by
  match φ with
  | .var y =>
    by_cases hy : y = x
    · subst hy; simp
    · intro z hz
      rw [Formula.subst_var_of_ne hy] at hz
      have hzy : z = y := Set.mem_singleton_iff.mp hz
      exact Or.inl ⟨by simp [hzy], by simpa [hzy] using hy⟩
  | .posAtom _ => simp
  | .negAtom _ => simp
  | .or φ₁ φ₂ =>
    intro z hz
    simp only [Formula.subst_or, Formula.vars_or, Set.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases Formula.vars_subst_subset φ₁ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hψ
    · rcases Formula.vars_subst_subset φ₂ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hψ
  | .and φ₁ φ₂ =>
    intro z hz
    simp only [Formula.subst_and, Formula.vars_and, Set.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases Formula.vars_subst_subset φ₁ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hψ
    · rcases Formula.vars_subst_subset φ₂ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hψ
  | .dia α φ₁ =>
    intro z hz
    simp only [Formula.subst_dia, Formula.vars_dia, Set.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases Program.vars_subst_subset α x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hψ
    · rcases Formula.vars_subst_subset φ₁ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hψ
  | .box α φ₁ =>
    intro z hz
    simp only [Formula.subst_box, Formula.vars_box, Set.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases Program.vars_subst_subset α x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hψ
    · rcases Formula.vars_subst_subset φ₁ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hψ

/-- Variables of `α(ψ)` are contained in `(Var(α) \ {x}) ∪ Var(ψ)`. -/
theorem Program.vars_subst_subset (α : Program PropAtom Var AtomProg) (x : Var)
    (ψ : Formula PropAtom Var AtomProg) :
    (α.subst x ψ).vars ⊆ (α.vars \ {x}) ∪ ψ.vars := by
  match α with
  | .atom _ => simp
  | .test φ => exact Formula.vars_subst_subset φ x ψ
  | .comp α₁ α₂ =>
    intro z hz
    simp only [Program.subst_comp, Program.vars_comp, Set.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases Program.vars_subst_subset α₁ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hψ
    · rcases Program.vars_subst_subset α₂ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hψ
  | .choice α₁ α₂ =>
    intro z hz
    simp only [Program.subst_choice, Program.vars_choice, Set.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases Program.vars_subst_subset α₁ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr hψ
    · rcases Program.vars_subst_subset α₂ x ψ h with ⟨h1, h2⟩ | hψ
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr hψ
  | .star α₁ => exact Program.vars_subst_subset α₁ x ψ
end

/-- If `φ.vars ⊆ {x}` and `ψ ∈ L_PDL`, then `φ(ψ) ∈ L_PDL`. -/
theorem Formula.isPDL_subst {x : Var} {φ ψ : Formula PropAtom Var AtomProg}
    (hφ : φ.vars ⊆ {x}) (hψ : ψ.IsPDL) :
    (φ.subst x ψ).IsPDL := by
  rw [Formula.isPDL_def, Set.eq_empty_iff_forall_notMem]
  intro y hy
  rcases Formula.vars_subst_subset φ x ψ hy with ⟨hyφ, hyx⟩ | hyψ
  · exact hyx (hφ hyφ)
  · rw [(Formula.isPDL_def ψ).mp hψ] at hyψ
    exact hyψ

/-- Syntactic NNF negation `φ̄` from `body-logical-prelims.tex`, line 13. Note that variables are
fixed (`x̄ := x`) and programs inside modalities are kept unchanged. -/
def Formula.negNNF : Formula PropAtom Var AtomProg → Formula PropAtom Var AtomProg
  | .var x => .var x
  | .posAtom p => .negAtom p
  | .negAtom p => .posAtom p
  | .or φ ψ => .and φ.negNNF ψ.negNNF
  | .and φ ψ => .or φ.negNNF ψ.negNNF
  | .dia α φ => .box α φ.negNNF
  | .box α φ => .dia α φ.negNNF

@[simp] theorem Formula.negNNF_var (x : Var) :
    (Formula.var x : Formula PropAtom Var AtomProg).negNNF = .var x := by rfl

@[simp] theorem Formula.negNNF_posAtom (p : PropAtom) :
    (Formula.posAtom p : Formula PropAtom Var AtomProg).negNNF = .negAtom p := by rfl

@[simp] theorem Formula.negNNF_negAtom (p : PropAtom) :
    (Formula.negAtom p : Formula PropAtom Var AtomProg).negNNF = .posAtom p := by rfl

@[simp] theorem Formula.negNNF_or (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.or ψ).negNNF = φ.negNNF.and ψ.negNNF := by rfl

@[simp] theorem Formula.negNNF_and (φ ψ : Formula PropAtom Var AtomProg) :
    (φ.and ψ).negNNF = φ.negNNF.or ψ.negNNF := by rfl

@[simp] theorem Formula.negNNF_dia (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.dia α φ).negNNF = .box α φ.negNNF := by rfl

@[simp] theorem Formula.negNNF_box (α : Program PropAtom Var AtomProg)
    (φ : Formula PropAtom Var AtomProg) :
    (Formula.box α φ).negNNF = .dia α φ.negNNF := by rfl

/-- Syntactic NNF negation is an involution. -/
@[simp] theorem Formula.negNNF_negNNF (φ : Formula PropAtom Var AtomProg) :
    φ.negNNF.negNNF = φ := by
  match φ with
  | .var _ => rfl
  | .posAtom _ => rfl
  | .negAtom _ => rfl
  | .or φ₁ φ₂ => simp [Formula.negNNF_negNNF φ₁, Formula.negNNF_negNNF φ₂]
  | .and φ₁ φ₂ => simp [Formula.negNNF_negNNF φ₁, Formula.negNNF_negNNF φ₂]
  | .dia α φ₁ => simp [Formula.negNNF_negNNF φ₁]
  | .box α φ₁ => simp [Formula.negNNF_negNNF φ₁]

/-- Syntactic NNF negation preserves the set of occurring variables. -/
@[simp] theorem Formula.vars_negNNF (φ : Formula PropAtom Var AtomProg) :
    φ.negNNF.vars = φ.vars := by
  match φ with
  | .var _ => rfl
  | .posAtom _ => rfl
  | .negAtom _ => rfl
  | .or φ₁ φ₂ => simp [Formula.vars_negNNF φ₁, Formula.vars_negNNF φ₂]
  | .and φ₁ φ₂ => simp [Formula.vars_negNNF φ₁, Formula.vars_negNNF φ₂]
  | .dia α φ₁ => simp [Formula.vars_negNNF φ₁]
  | .box α φ₁ => simp [Formula.vars_negNNF φ₁]

@[simp] theorem Formula.isPDL_negNNF (φ : Formula PropAtom Var AtomProg) :
    φ.negNNF.IsPDL ↔ φ.IsPDL := by
  simp [Formula.isPDL_def]

@[simp] theorem Formula.isXFree_negNNF (x : Var) (φ : Formula PropAtom Var AtomProg) :
    φ.negNNF.IsXFree x ↔ φ.IsXFree x := by
  simp [Formula.isXFree_def]

/-- Truth constant `⊤ := p₀ ∨ ¬p₀` for a fixed propositional atom `p₀`
(`body-logical-prelims.tex`, line 13). -/
def Formula.top (p₀ : PropAtom) : Formula PropAtom Var AtomProg :=
  .or (.posAtom p₀) (.negAtom p₀)

/-- Falsity constant `⊥ := p₀ ∧ ¬p₀` for a fixed propositional atom `p₀`
(`body-logical-prelims.tex`, line 13). -/
def Formula.bot (p₀ : PropAtom) : Formula PropAtom Var AtomProg :=
  .and (.posAtom p₀) (.negAtom p₀)

theorem Formula.top_def (p₀ : PropAtom) :
    (Formula.top p₀ : Formula PropAtom Var AtomProg) = .or (.posAtom p₀) (.negAtom p₀) := by rfl

theorem Formula.bot_def (p₀ : PropAtom) :
    (Formula.bot p₀ : Formula PropAtom Var AtomProg) = .and (.posAtom p₀) (.negAtom p₀) := by rfl

@[simp] theorem Formula.vars_top (p₀ : PropAtom) :
    (Formula.top p₀ : Formula PropAtom Var AtomProg).vars = ∅ := by
  simp [Formula.top_def]

@[simp] theorem Formula.vars_bot (p₀ : PropAtom) :
    (Formula.bot p₀ : Formula PropAtom Var AtomProg).vars = ∅ := by
  simp [Formula.bot_def]

@[simp] theorem Formula.isPDL_top (p₀ : PropAtom) :
    (Formula.top p₀ : Formula PropAtom Var AtomProg).IsPDL := by
  simp [Formula.isPDL_def]

@[simp] theorem Formula.isPDL_bot (p₀ : PropAtom) :
    (Formula.bot p₀ : Formula PropAtom Var AtomProg).IsPDL := by
  simp [Formula.isPDL_def]

@[simp] theorem Formula.isXFree_top (p₀ : PropAtom) (x : Var) :
    (Formula.top p₀ : Formula PropAtom Var AtomProg).IsXFree x := by
  simp [Formula.isXFree_def]

@[simp] theorem Formula.isXFree_bot (p₀ : PropAtom) (x : Var) :
    (Formula.bot p₀ : Formula PropAtom Var AtomProg).IsXFree x := by
  simp [Formula.isXFree_def]

/-- PDL-definable exact semantic negation `[φ?]⊥`, which works for all formulae in `L` including
those containing variables in `Var`. -/
def Formula.trueNeg (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    Formula PropAtom Var AtomProg :=
  .box (.test φ) (.bot p₀)

theorem Formula.trueNeg_def (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    φ.trueNeg p₀ = .box (.test φ) (.bot p₀) := by rfl

@[simp] theorem Formula.vars_trueNeg (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    (φ.trueNeg p₀).vars = φ.vars := by
  simp [Formula.trueNeg_def]

@[simp] theorem Formula.isXFree_trueNeg (p₀ : PropAtom) (x : Var)
    (φ : Formula PropAtom Var AtomProg) :
    (φ.trueNeg p₀).IsXFree x ↔ φ.IsXFree x := by
  simp [Formula.isXFree_def]

@[simp] theorem Formula.isPDL_trueNeg (p₀ : PropAtom) (φ : Formula PropAtom Var AtomProg) :
    (φ.trueNeg p₀).IsPDL ↔ φ.IsPDL := by
  simp [Formula.isPDL_def]

/-- Syntactic implication `φ → ψ := φ̄ ∨ ψ` (`body-logical-prelims.tex`, line 13). -/
def Formula.imp (φ ψ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  .or φ.negNNF ψ

/-- Literal biconditional `φ ≡ ψ := (ψ → φ) ∧ (ψ → φ)` as printed in
`body-logical-prelims.tex`, line 13 (subject to Erratum 1). -/
def Formula.iffLit (φ ψ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  .and (ψ.imp φ) (ψ.imp φ)

/-- Repaired syntactic biconditional `φ ≡ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def Formula.iffSyn (φ ψ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Syntactic biconditional built from PDL-definable exact negation `trueNeg`, valid for all
formulae including those containing variables. -/
def Formula.iffTrue (p₀ : PropAtom) (φ ψ : Formula PropAtom Var AtomProg) :
    Formula PropAtom Var AtomProg :=
  .and (.or (φ.trueNeg p₀) ψ) (.or (ψ.trueNeg p₀) φ)

theorem Formula.imp_def (φ ψ : Formula PropAtom Var AtomProg) :
    φ.imp ψ = .or φ.negNNF ψ := by rfl

theorem Formula.iffLit_def (φ ψ : Formula PropAtom Var AtomProg) :
    φ.iffLit ψ = .and (ψ.imp φ) (ψ.imp φ) := by rfl

theorem Formula.iffSyn_def (φ ψ : Formula PropAtom Var AtomProg) :
    φ.iffSyn ψ = .and (φ.imp ψ) (ψ.imp φ) := by rfl

theorem Formula.iffTrue_def (p₀ : PropAtom) (φ ψ : Formula PropAtom Var AtomProg) :
    Formula.iffTrue p₀ φ ψ = .and (.or (φ.trueNeg p₀) ψ) (.or (ψ.trueNeg p₀) φ) := by rfl

/-- Right-associated non-empty program composition `α₀ ; α₁ ; ... ; αₙ` (`⨀` in
`body-eq-solutions.tex`, line 37). -/
def Program.compChain (α : Program PropAtom Var AtomProg) :
    List (Program PropAtom Var AtomProg) → Program PropAtom Var AtomProg
  | [] => α
  | β :: bs => .comp α (Program.compChain β bs)

@[simp] theorem Program.compChain_nil (α : Program PropAtom Var AtomProg) :
    Program.compChain α [] = α := by rfl

@[simp] theorem Program.compChain_cons (α β : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    Program.compChain α (β :: bs) = .comp α (Program.compChain β bs) := by rfl

theorem Program.isXFree_compChain (x : Var) (α : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    (Program.compChain α bs).IsXFree x ↔ α.IsXFree x ∧ ∀ β ∈ bs, β.IsXFree x := by
  induction bs generalizing α with
  | nil => simp
  | cons β bs ih =>
    simp only [Program.compChain_cons, Program.isXFree_comp, ih, List.mem_cons, forall_eq_or_imp]

theorem Program.isPDL_compChain (α : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    (Program.compChain α bs).IsPDL ↔ α.IsPDL ∧ ∀ β ∈ bs, β.IsPDL := by
  induction bs generalizing α with
  | nil => simp
  | cons β bs ih =>
    simp only [Program.compChain_cons, Program.isPDL_comp, ih, List.mem_cons, forall_eq_or_imp]

/-- Right-associated non-empty conjunction `φ₀ ∧ φ₁ ∧ ... ∧ φₙ`. -/
def Formula.bigAnd (φ : Formula PropAtom Var AtomProg) :
    List (Formula PropAtom Var AtomProg) → Formula PropAtom Var AtomProg
  | [] => φ
  | ψ :: ps => .and φ (Formula.bigAnd ψ ps)

@[simp] theorem Formula.bigAnd_nil (φ : Formula PropAtom Var AtomProg) :
    Formula.bigAnd φ [] = φ := by rfl

@[simp] theorem Formula.bigAnd_cons (φ ψ : Formula PropAtom Var AtomProg)
    (ps : List (Formula PropAtom Var AtomProg)) :
    Formula.bigAnd φ (ψ :: ps) = .and φ (Formula.bigAnd ψ ps) := by rfl

theorem Formula.isXFree_bigAnd (x : Var) (φ : Formula PropAtom Var AtomProg)
    (ps : List (Formula PropAtom Var AtomProg)) :
    (Formula.bigAnd φ ps).IsXFree x ↔ φ.IsXFree x ∧ ∀ ψ ∈ ps, ψ.IsXFree x := by
  induction ps generalizing φ with
  | nil => simp
  | cons ψ ps ih =>
    simp only [Formula.bigAnd_cons, Formula.isXFree_and, ih, List.mem_cons, forall_eq_or_imp]

theorem Formula.isPDL_bigAnd (φ : Formula PropAtom Var AtomProg)
    (ps : List (Formula PropAtom Var AtomProg)) :
    (Formula.bigAnd φ ps).IsPDL ↔ φ.IsPDL ∧ ∀ ψ ∈ ps, ψ.IsPDL := by
  induction ps generalizing φ with
  | nil => simp
  | cons ψ ps ih =>
    simp only [Formula.bigAnd_cons, Formula.isPDL_and, ih, List.mem_cons, forall_eq_or_imp]

/-- Right-associated non-empty disjunction `φ₀ ∨ φ₁ ∨ ... ∨ φₙ`. -/
def Formula.bigOr (φ : Formula PropAtom Var AtomProg) :
    List (Formula PropAtom Var AtomProg) → Formula PropAtom Var AtomProg
  | [] => φ
  | ψ :: ps => .or φ (Formula.bigOr ψ ps)

@[simp] theorem Formula.bigOr_nil (φ : Formula PropAtom Var AtomProg) :
    Formula.bigOr φ [] = φ := by rfl

@[simp] theorem Formula.bigOr_cons (φ ψ : Formula PropAtom Var AtomProg)
    (ps : List (Formula PropAtom Var AtomProg)) :
    Formula.bigOr φ (ψ :: ps) = .or φ (Formula.bigOr ψ ps) := by rfl

theorem Formula.isXFree_bigOr (x : Var) (φ : Formula PropAtom Var AtomProg)
    (ps : List (Formula PropAtom Var AtomProg)) :
    (Formula.bigOr φ ps).IsXFree x ↔ φ.IsXFree x ∧ ∀ ψ ∈ ps, ψ.IsXFree x := by
  induction ps generalizing φ with
  | nil => simp
  | cons ψ ps ih =>
    simp only [Formula.bigOr_cons, Formula.isXFree_or, ih, List.mem_cons, forall_eq_or_imp]

theorem Formula.isPDL_bigOr (φ : Formula PropAtom Var AtomProg)
    (ps : List (Formula PropAtom Var AtomProg)) :
    (Formula.bigOr φ ps).IsPDL ↔ φ.IsPDL ∧ ∀ ψ ∈ ps, ψ.IsPDL := by
  induction ps generalizing φ with
  | nil => simp
  | cons ψ ps ih =>
    simp only [Formula.bigOr_cons, Formula.isPDL_or, ih, List.mem_cons, forall_eq_or_imp]

end Papers.arxiv_2412_04012

end
