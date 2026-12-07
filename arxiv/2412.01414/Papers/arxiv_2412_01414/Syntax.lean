module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Basic

/-!
# First-Order Syntax with Variable-Binding Term-Forming Operators

Mutually recursive terms (`TFOTerm`) and formulas (`TFOFormula`) of a first-order language
with primitive identity `=`, Gentzen's separation between bound variables (`bvar : ℕ`) and
free variables / parameters (`param : ℕ`), and a unary variable-binding term-forming
operator `τ x φ` (`TFOTerm.tfo`), together with sequents (`Sequent`), capture-avoiding
bound-variable instantiation, parameter substitution, term-for-parameter substitution,
logical degree, term-nesting rank, parameter support, fresh parameter generation, and
alphabetic variance (`IsAlphaVariant`).

## Main declarations

- `TFOTerm`, `TFOFormula`, `Sequent`: mutually recursive terms and formulas with `τ x φ` and
  multiset sequents `Γ ⇒ Δ`.
- `freeBVarsTerm`, `freeBVarsFormula`, `LocallyClosedTerm`, `LocallyClosedFormula`:
  free bound-variable sets and local closure predicates.
- `paramsTerm`, `paramsFormula`, `paramsMultiset`, `paramsSequent`, `freshParam`,
  `freshParam_not_mem`: parameter support and fresh eigenvariable selection.
- `instBVarTerm`, `instBVarFormula`, `substParamTerm`, `substParamFormula`,
  `substParamMultiset`, `substParamSequent`, `substTermInTerm`, `substTermInFormula`:
  bound-variable instantiation `φ[x/t]`, parameter substitution `φ[b₁/b₂]`, and
  term-for-parameter substitution `φ[a/t]`.
- `degreeFormula`, `rankTerm`, `rankFormula`, `existsTerm`, `existsUnique`,
  `IsAlphaVariant`: logical complexity, tfo nesting rank, existence predicate `Et`, unique
  existence `∃₁ x φ`, and alphabetic variance `τ x φ(x) / τ y φ(y)`.

## Source correspondence

- `main.tex` (`\section{Preliminaries}`, lines 104–108, 236,
  284): `TFOTerm`, `TFOFormula`, `Sequent`, `instBVarFormula`, `substParamFormula`,
  `existsTerm`.
- `main.tex` (`\section{The General Theory}`, lines 299, 319,
  786): `existsUnique`, `IsAlphaVariant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

/-! ### Helper Operations on `Fin n` Families -/

/-- Union of a `Fin n`-indexed family of `Finset ℕ`. -/
@[expose] def finUnion : {n : ℕ} → (Fin n → Finset ℕ) → Finset ℕ
  | 0, _ => ∅
  | _ + 1, f => f 0 ∪ finUnion fun i ↦ f i.succ

theorem mem_finUnion_iff {n : ℕ} {f : Fin n → Finset ℕ} {a : ℕ} :
    a ∈ finUnion f ↔ ∃ i : Fin n, a ∈ f i := by
  induction n with
  | zero => simp [finUnion]
  | succ n ih =>
    simp only [finUnion, Finset.mem_union, ih, Fin.exists_fin_succ]

/-- Maximum of a `Fin n`-indexed family of natural numbers (`0` when `n = 0`). -/
@[expose] def finMax : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMax fun i ↦ f i.succ)

/-! ### Mutually Recursive Terms and Formulas -/

mutual
  /-- First-order terms over a relational signature `(P, ar)` with Gentzen bound variables
  `bvar x` ($x \in VAR$), parameters `param a` ($a \in PAR$), and unary variable-binding
  term-forming operator `tfo x φ` ($\tau x \varphi$). -/
  inductive TFOTerm (P : Type u) (ar : P → ℕ) : Type u
    /-- Bound variable $x \in VAR$. -/
    | bvar (x : ℕ) : TFOTerm P ar
    /-- Free variable (parameter) $a \in PAR$. -/
    | param (a : ℕ) : TFOTerm P ar
    /-- Complex term $\tau x \varphi$ binding $x$ in $\varphi$. -/
    | tfo (x : ℕ) (φ : TFOFormula P ar) : TFOTerm P ar

  /-- First-order formulas over a relational signature `(P, ar)` with primitive identity `=`,
  propositional connectives, quantifiers, and complex terms from `TFOTerm`. -/
  inductive TFOFormula (P : Type u) (ar : P → ℕ) : Type u
    /-- Atomic predicate formula $P(t_1, \dots, t_n)$. -/
    | pred (p : P) (args : Fin (ar p) → TFOTerm P ar) : TFOFormula P ar
    /-- Primitive identity atom $t_1 = t_2$. -/
    | eq (t₁ t₂ : TFOTerm P ar) : TFOFormula P ar
    /-- Negation $\neg \varphi$. -/
    | neg (φ : TFOFormula P ar) : TFOFormula P ar
    /-- Conjunction $\varphi \wedge \psi$. -/
    | and (φ ψ : TFOFormula P ar) : TFOFormula P ar
    /-- Disjunction $\varphi \vee \psi$. -/
    | or (φ ψ : TFOFormula P ar) : TFOFormula P ar
    /-- Material implication $\varphi \rightarrow \psi$. -/
    | imp (φ ψ : TFOFormula P ar) : TFOFormula P ar
    /-- Biconditional $\varphi \leftrightarrow \psi$. -/
    | iff (φ ψ : TFOFormula P ar) : TFOFormula P ar
    /-- Universal quantification $\forall x \varphi$. -/
    | all (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar
    /-- Existential quantification $\exists x \varphi$. -/
    | ex (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar
end

/-- A two-sided Gentzen multiset sequent $\Gamma \Rightarrow \Delta$. -/
@[ext]
structure Sequent (P : Type u) (ar : P → ℕ) : Type u where
  /-- Antecedent multiset $\Gamma$. -/
  ant : Multiset (TFOFormula P ar)
  /-- Succedent multiset $\Delta$. -/
  suc : Multiset (TFOFormula P ar)

section Operations

variable {P : Type u} {ar : P → ℕ}

/-- `TFOTerm P ar` is inhabited by `bvar 0`. -/
instance instInhabitedTFOTerm : Inhabited (TFOTerm P ar) := ⟨.bvar 0⟩

/-- `TFOFormula P ar` is inhabited by `eq (bvar 0) (bvar 0)`. -/
instance instInhabitedTFOFormula : Inhabited (TFOFormula P ar) := ⟨.eq (.bvar 0) (.bvar 0)⟩

/-! ### Free Bound Variables and Local Closure -/

mutual
  /-- Finset of unquantified bound variables (`bvar`) occurring in a term. -/
  @[expose] def freeBVarsTerm : TFOTerm P ar → Finset ℕ
    | .bvar x => {x}
    | .param _ => ∅
    | .tfo x φ => (freeBVarsFormula φ).erase x

  /-- Finset of unquantified bound variables (`bvar`) occurring in a formula. -/
  @[expose] def freeBVarsFormula : TFOFormula P ar → Finset ℕ
    | .pred _ args => finUnion fun i ↦ freeBVarsTerm (args i)
    | .eq t₁ t₂ => freeBVarsTerm t₁ ∪ freeBVarsTerm t₂
    | .neg φ => freeBVarsFormula φ
    | .and φ ψ => freeBVarsFormula φ ∪ freeBVarsFormula ψ
    | .or φ ψ => freeBVarsFormula φ ∪ freeBVarsFormula ψ
    | .imp φ ψ => freeBVarsFormula φ ∪ freeBVarsFormula ψ
    | .iff φ ψ => freeBVarsFormula φ ∪ freeBVarsFormula ψ
    | .all x φ => (freeBVarsFormula φ).erase x
    | .ex x φ => (freeBVarsFormula φ).erase x
end

/-- A term is locally closed if it contains no free occurrences of bound variables (`bvar`). -/
@[expose] def LocallyClosedTerm (t : TFOTerm P ar) : Prop :=
  freeBVarsTerm t = ∅

/-- Definitional expansion of `LocallyClosedTerm`. -/
theorem locallyClosedTerm_def (t : TFOTerm P ar) :
    LocallyClosedTerm t = (freeBVarsTerm t = ∅) := rfl

/-- A formula is locally closed if it contains no free occurrences of bound variables (`bvar`). -/
@[expose] def LocallyClosedFormula (φ : TFOFormula P ar) : Prop :=
  freeBVarsFormula φ = ∅

/-- Definitional expansion of `LocallyClosedFormula`. -/
theorem locallyClosedFormula_def (φ : TFOFormula P ar) :
    LocallyClosedFormula φ = (freeBVarsFormula φ = ∅) := rfl

/-- Every parameter `.param a` is locally closed. -/
theorem locallyClosedTerm_param (a : ℕ) :
    LocallyClosedTerm (P := P) (ar := ar) (.param a) := rfl

@[simp]
theorem not_locallyClosedTerm_bvar (x : ℕ) :
    ¬ LocallyClosedTerm (P := P) (ar := ar) (.bvar x) := by
  simp [LocallyClosedTerm, freeBVarsTerm]

/-! ### Parameter Support and Fresh Eigenvariable Generator -/

mutual
  /-- Finset of parameters (`param`) occurring in a term. -/
  @[expose] def paramsTerm : TFOTerm P ar → Finset ℕ
    | .bvar _ => ∅
    | .param a => {a}
    | .tfo _ φ => paramsFormula φ

  /-- Finset of parameters (`param`) occurring in a formula. -/
  @[expose] def paramsFormula : TFOFormula P ar → Finset ℕ
    | .pred _ args => finUnion fun i ↦ paramsTerm (args i)
    | .eq t₁ t₂ => paramsTerm t₁ ∪ paramsTerm t₂
    | .neg φ => paramsFormula φ
    | .and φ ψ => paramsFormula φ ∪ paramsFormula ψ
    | .or φ ψ => paramsFormula φ ∪ paramsFormula ψ
    | .imp φ ψ => paramsFormula φ ∪ paramsFormula ψ
    | .iff φ ψ => paramsFormula φ ∪ paramsFormula ψ
    | .all _ φ => paramsFormula φ
    | .ex _ φ => paramsFormula φ
end

/-- Finset of parameters occurring in any formula of a multiset `Γ`. -/
@[expose] def paramsMultiset (Γ : Multiset (TFOFormula P ar)) : Finset ℕ :=
  Quotient.liftOn Γ (fun l ↦ l.foldr (fun φ acc ↦ paramsFormula φ ∪ acc) ∅) fun l₁ l₂ h ↦ by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y _ => simp [← Finset.union_assoc, Finset.union_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Finset of parameters occurring in a sequent `Γ ⇒ Δ`. -/
@[expose] def paramsSequent (s : Sequent P ar) : Finset ℕ :=
  paramsMultiset s.ant ∪ paramsMultiset s.suc

@[simp]
theorem paramsMultiset_zero :
    paramsMultiset (0 : Multiset (TFOFormula P ar)) = ∅ := rfl

@[simp]
theorem paramsMultiset_cons (φ : TFOFormula P ar) (Γ : Multiset (TFOFormula P ar)) :
    paramsMultiset (φ ::ₘ Γ) = paramsFormula φ ∪ paramsMultiset Γ :=
  Quotient.inductionOn Γ fun _ ↦ rfl

@[simp]
theorem paramsMultiset_add (Γ Δ : Multiset (TFOFormula P ar)) :
    paramsMultiset (Γ + Δ) = paramsMultiset Γ ∪ paramsMultiset Δ := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons φ Γ ih =>
    rw [Multiset.cons_add, paramsMultiset_cons, paramsMultiset_cons, ih, Finset.union_assoc]

theorem mem_paramsMultiset_iff {a : ℕ} {Γ : Multiset (TFOFormula P ar)} :
    a ∈ paramsMultiset Γ ↔ ∃ φ ∈ Γ, a ∈ paramsFormula φ := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons φ Γ ih =>
    simp only [paramsMultiset_cons, Finset.mem_union, ih, Multiset.mem_cons, exists_eq_or_imp]

/-- Deterministic fresh parameter outside a finite parameter set `S`. -/
@[expose] def freshParam (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h + 1 else 0

/-- `freshParam S` is never an element of `S`. -/
theorem freshParam_not_mem (S : Finset ℕ) : freshParam S ∉ S := by
  unfold freshParam
  split_ifs with h
  · intro hmem
    have hle := Finset.le_max' S _ hmem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

/-! ### Substitutions: Bound Variable Instantiation, Parameter Substitution, Term Substitution -/

mutual
  /-- Instantiate free occurrences of bound variable `x` with term `t` in a term (`s[x/t]`). -/
  @[expose] def instBVarTerm (x : ℕ) (t : TFOTerm P ar) : TFOTerm P ar → TFOTerm P ar
    | .bvar y => if y = x then t else .bvar y
    | .param a => .param a
    | .tfo y φ => if y = x then .tfo y φ else .tfo y (instBVarFormula x t φ)

  /-- Instantiate free occurrences of bound variable `x` with term `t` in a formula (`φ[x/t]`). -/
  @[expose] def instBVarFormula (x : ℕ) (t : TFOTerm P ar) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ instBVarTerm x t (args i)
    | .eq s₁ s₂ => .eq (instBVarTerm x t s₁) (instBVarTerm x t s₂)
    | .neg φ => .neg (instBVarFormula x t φ)
    | .and φ ψ => .and (instBVarFormula x t φ) (instBVarFormula x t ψ)
    | .or φ ψ => .or (instBVarFormula x t φ) (instBVarFormula x t ψ)
    | .imp φ ψ => .imp (instBVarFormula x t φ) (instBVarFormula x t ψ)
    | .iff φ ψ => .iff (instBVarFormula x t φ) (instBVarFormula x t ψ)
    | .all y φ => if y = x then .all y φ else .all y (instBVarFormula x t φ)
    | .ex y φ => if y = x then .ex y φ else .ex y (instBVarFormula x t φ)
end

mutual
  /-- Substitute parameter `b₂` for parameter `b₁` in a term (`s[b₁/b₂]`). -/
  @[expose] def substParamTerm (b₁ b₂ : ℕ) : TFOTerm P ar → TFOTerm P ar
    | .bvar x => .bvar x
    | .param a => if a = b₁ then .param b₂ else .param a
    | .tfo x φ => .tfo x (substParamFormula b₁ b₂ φ)

  /-- Substitute parameter `b₂` for parameter `b₁` in a formula (`φ[b₁/b₂]`). -/
  @[expose] def substParamFormula (b₁ b₂ : ℕ) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ substParamTerm b₁ b₂ (args i)
    | .eq s₁ s₂ => .eq (substParamTerm b₁ b₂ s₁) (substParamTerm b₁ b₂ s₂)
    | .neg φ => .neg (substParamFormula b₁ b₂ φ)
    | .and φ ψ => .and (substParamFormula b₁ b₂ φ) (substParamFormula b₁ b₂ ψ)
    | .or φ ψ => .or (substParamFormula b₁ b₂ φ) (substParamFormula b₁ b₂ ψ)
    | .imp φ ψ => .imp (substParamFormula b₁ b₂ φ) (substParamFormula b₁ b₂ ψ)
    | .iff φ ψ => .iff (substParamFormula b₁ b₂ φ) (substParamFormula b₁ b₂ ψ)
    | .all x φ => .all x (substParamFormula b₁ b₂ φ)
    | .ex x φ => .ex x (substParamFormula b₁ b₂ φ)
end

/-- Uniform parameter substitution across a multiset of formulas (`Γ[b₁/b₂]`). -/
@[expose] def substParamMultiset (b₁ b₂ : ℕ) (Γ : Multiset (TFOFormula P ar)) :
    Multiset (TFOFormula P ar) :=
  Γ.map (substParamFormula b₁ b₂)

/-- Uniform parameter substitution across a sequent (`(Γ ⇒ Δ)[b₁/b₂]`). -/
@[expose] def substParamSequent (b₁ b₂ : ℕ) (s : Sequent P ar) : Sequent P ar where
  ant := substParamMultiset b₁ b₂ s.ant
  suc := substParamMultiset b₁ b₂ s.suc

mutual
  /-- Substitute term `t` for parameter `a` in a term (`s[a/t]`). -/
  @[expose] def substTermInTerm (a : ℕ) (t : TFOTerm P ar) : TFOTerm P ar → TFOTerm P ar
    | .bvar x => .bvar x
    | .param c => if c = a then t else .param c
    | .tfo x φ => .tfo x (substTermInFormula a t φ)

  /-- Substitute term `t` for parameter `a` in a formula (`φ[a/t]`). -/
  @[expose] def substTermInFormula (a : ℕ) (t : TFOTerm P ar) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ substTermInTerm a t (args i)
    | .eq s₁ s₂ => .eq (substTermInTerm a t s₁) (substTermInTerm a t s₂)
    | .neg φ => .neg (substTermInFormula a t φ)
    | .and φ ψ => .and (substTermInFormula a t φ) (substTermInFormula a t ψ)
    | .or φ ψ => .or (substTermInFormula a t φ) (substTermInFormula a t ψ)
    | .imp φ ψ => .imp (substTermInFormula a t φ) (substTermInFormula a t ψ)
    | .iff φ ψ => .iff (substTermInFormula a t φ) (substTermInFormula a t ψ)
    | .all x φ => .all x (substTermInFormula a t φ)
    | .ex x φ => .ex x (substTermInFormula a t φ)
end

/-! ### Key Substitution Identities -/

mutual
  theorem instBVarTerm_bvar_self (x : ℕ) (s : TFOTerm P ar) :
      instBVarTerm x (.bvar x) s = s := by
    cases s with
    | bvar y => simp only [instBVarTerm]; split_ifs with h <;> simp [h]
    | param a => rfl
    | tfo y φ =>
      simp only [instBVarTerm]
      split_ifs with h
      · rfl
      · rw [instBVarFormula_bvar_self]

  theorem instBVarFormula_bvar_self (x : ℕ) (φ : TFOFormula P ar) :
      instBVarFormula x (.bvar x) φ = φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact instBVarTerm_bvar_self x (args i)
    | eq s₁ s₂ => simp [instBVarFormula, instBVarTerm_bvar_self]
    | neg φ => simp [instBVarFormula, instBVarFormula_bvar_self]
    | and φ ψ => simp [instBVarFormula, instBVarFormula_bvar_self]
    | or φ ψ => simp [instBVarFormula, instBVarFormula_bvar_self]
    | imp φ ψ => simp [instBVarFormula, instBVarFormula_bvar_self]
    | iff φ ψ => simp [instBVarFormula, instBVarFormula_bvar_self]
    | all y φ =>
      simp only [instBVarFormula]
      split_ifs with h
      · rfl
      · rw [instBVarFormula_bvar_self]
    | ex y φ =>
      simp only [instBVarFormula]
      split_ifs with h
      · rfl
      · rw [instBVarFormula_bvar_self]
end

mutual
  theorem substParamTerm_not_mem {b₁ b₂ : ℕ} {s : TFOTerm P ar} (h : b₁ ∉ paramsTerm s) :
      substParamTerm b₁ b₂ s = s := by
    cases s with
    | bvar x => rfl
    | param a =>
      simp only [paramsTerm, Finset.mem_singleton] at h
      simp [substParamTerm, Ne.symm h]
    | tfo x φ =>
      simp only [paramsTerm] at h
      simp [substParamTerm, substParamFormula_not_mem h]

  theorem substParamFormula_not_mem {b₁ b₂ : ℕ} {φ : TFOFormula P ar} (h : b₁ ∉ paramsFormula φ) :
      substParamFormula b₁ b₂ φ = φ := by
    cases φ with
    | pred p args =>
      simp only [paramsFormula, mem_finUnion_iff, not_exists] at h
      simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact substParamTerm_not_mem (h i)
    | eq s₁ s₂ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at h
      simp [substParamFormula, substParamTerm_not_mem h.1, substParamTerm_not_mem h.2]
    | neg φ =>
      simp only [paramsFormula] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h)]
    | and φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h.1),
        substParamFormula_not_mem (h := h.2)]
    | or φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h.1),
        substParamFormula_not_mem (h := h.2)]
    | imp φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h.1),
        substParamFormula_not_mem (h := h.2)]
    | iff φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h.1),
        substParamFormula_not_mem (h := h.2)]
    | all x φ =>
      simp only [paramsFormula] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h)]
    | ex x φ =>
      simp only [paramsFormula] at h
      simp [substParamFormula, substParamFormula_not_mem (h := h)]
end

theorem substParamMultiset_not_mem {b₁ b₂ : ℕ} {Γ : Multiset (TFOFormula P ar)}
    (h : b₁ ∉ paramsMultiset Γ) :
    substParamMultiset b₁ b₂ Γ = Γ := by
  unfold substParamMultiset
  conv_rhs => rw [← Multiset.map_id Γ]
  refine Multiset.map_congr rfl fun φ hφ ↦ substParamFormula_not_mem ?_
  intro hb
  exact h (mem_paramsMultiset_iff.mpr ⟨φ, hφ, hb⟩)

mutual
  theorem substParamTerm_instBVarTerm (b₁ b₂ x : ℕ) (t s : TFOTerm P ar) :
      substParamTerm b₁ b₂ (instBVarTerm x t s) =
        instBVarTerm x (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ s) := by
    cases s with
    | bvar y =>
      simp only [instBVarTerm, substParamTerm]
      split_ifs <;> rfl
    | param a =>
      simp only [instBVarTerm, substParamTerm]
      split_ifs <;> rfl
    | tfo y φ =>
      simp only [instBVarTerm, substParamTerm]
      split_ifs with h
      · rfl
      · simp only [substParamTerm, substParamFormula_instBVarFormula]

  theorem substParamFormula_instBVarFormula (b₁ b₂ x : ℕ) (t : TFOTerm P ar)
      (φ : TFOFormula P ar) :
      substParamFormula b₁ b₂ (instBVarFormula x t φ) =
        instBVarFormula x (substParamTerm b₁ b₂ t) (substParamFormula b₁ b₂ φ) := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact substParamTerm_instBVarTerm b₁ b₂ x t (args i)
    | eq s₁ s₂ => simp [instBVarFormula, substParamFormula, substParamTerm_instBVarTerm]
    | neg φ => simp [instBVarFormula, substParamFormula, substParamFormula_instBVarFormula]
    | and φ ψ => simp [instBVarFormula, substParamFormula, substParamFormula_instBVarFormula]
    | or φ ψ => simp [instBVarFormula, substParamFormula, substParamFormula_instBVarFormula]
    | imp φ ψ => simp [instBVarFormula, substParamFormula, substParamFormula_instBVarFormula]
    | iff φ ψ => simp [instBVarFormula, substParamFormula, substParamFormula_instBVarFormula]
    | all y φ =>
      simp only [instBVarFormula, substParamFormula]
      split_ifs with h
      · rfl
      · simp only [substParamFormula, substParamFormula_instBVarFormula]
    | ex y φ =>
      simp only [instBVarFormula, substParamFormula]
      split_ifs with h
      · rfl
      · simp only [substParamFormula, substParamFormula_instBVarFormula]
end

mutual
  theorem substTermInTerm_not_mem {a : ℕ} {t s : TFOTerm P ar} (ha : a ∉ paramsTerm s) :
      substTermInTerm a t s = s := by
    cases s with
    | bvar y => rfl
    | param c =>
      simp only [paramsTerm, Finset.mem_singleton] at ha
      simp [substTermInTerm, Ne.symm ha]
    | tfo y φ =>
      simp only [paramsTerm] at ha
      simp [substTermInTerm, substTermInFormula_not_mem (ha := ha)]

  theorem substTermInFormula_not_mem {a : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
      (ha : a ∉ paramsFormula φ) :
      substTermInFormula a t φ = φ := by
    cases φ with
    | pred p args =>
      simp only [paramsFormula, mem_finUnion_iff, not_exists] at ha
      simp only [substTermInFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact substTermInTerm_not_mem (ha := ha i)
    | eq s₁ s₂ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [substTermInFormula, substTermInTerm_not_mem (ha := ha.1),
        substTermInTerm_not_mem (ha := ha.2)]
    | neg φ =>
      simp only [paramsFormula] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha)]
    | and φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha.1),
        substTermInFormula_not_mem (ha := ha.2)]
    | or φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha.1),
        substTermInFormula_not_mem (ha := ha.2)]
    | imp φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha.1),
        substTermInFormula_not_mem (ha := ha.2)]
    | iff φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha.1),
        substTermInFormula_not_mem (ha := ha.2)]
    | all y φ =>
      simp only [paramsFormula] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha)]
    | ex y φ =>
      simp only [paramsFormula] at ha
      simp [substTermInFormula, substTermInFormula_not_mem (ha := ha)]
end

mutual
  theorem substTermInTerm_param_eq_instBVarTerm {a x : ℕ} {t : TFOTerm P ar} {s : TFOTerm P ar}
      (ha : a ∉ paramsTerm s) :
      substTermInTerm a t (instBVarTerm x (.param a) s) = instBVarTerm x t s := by
    cases s with
    | bvar y =>
      simp only [instBVarTerm]
      split_ifs <;> simp [substTermInTerm]
    | param c =>
      simp only [paramsTerm, Finset.mem_singleton] at ha
      simp [instBVarTerm, substTermInTerm, Ne.symm ha]
    | tfo y φ =>
      simp only [paramsTerm] at ha
      simp only [instBVarTerm]
      split_ifs with h
      · simp [substTermInTerm, substTermInFormula_not_mem (ha := ha)]
      · simp [substTermInTerm, substTermInFormula_param_eq_instBVarFormula (ha := ha)]

  theorem substTermInFormula_param_eq_instBVarFormula {a x : ℕ} {t : TFOTerm P ar}
      {φ : TFOFormula P ar} (ha : a ∉ paramsFormula φ) :
      substTermInFormula a t (instBVarFormula x (.param a) φ) = instBVarFormula x t φ := by
    cases φ with
    | pred p args =>
      simp only [paramsFormula, mem_finUnion_iff, not_exists] at ha
      simp only [instBVarFormula, substTermInFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact substTermInTerm_param_eq_instBVarTerm (ha := ha i)
    | eq s₁ s₂ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [instBVarFormula, substTermInFormula,
        substTermInTerm_param_eq_instBVarTerm (ha := ha.1),
        substTermInTerm_param_eq_instBVarTerm (ha := ha.2)]
    | neg φ =>
      simp only [paramsFormula] at ha
      simp [instBVarFormula, substTermInFormula,
        substTermInFormula_param_eq_instBVarFormula (ha := ha)]
    | and φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [instBVarFormula, substTermInFormula,
        substTermInFormula_param_eq_instBVarFormula (ha := ha.1),
        substTermInFormula_param_eq_instBVarFormula (ha := ha.2)]
    | or φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [instBVarFormula, substTermInFormula,
        substTermInFormula_param_eq_instBVarFormula (ha := ha.1),
        substTermInFormula_param_eq_instBVarFormula (ha := ha.2)]
    | imp φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [instBVarFormula, substTermInFormula,
        substTermInFormula_param_eq_instBVarFormula (ha := ha.1),
        substTermInFormula_param_eq_instBVarFormula (ha := ha.2)]
    | iff φ ψ =>
      simp only [paramsFormula, Finset.mem_union, not_or] at ha
      simp [instBVarFormula, substTermInFormula,
        substTermInFormula_param_eq_instBVarFormula (ha := ha.1),
        substTermInFormula_param_eq_instBVarFormula (ha := ha.2)]
    | all y φ =>
      simp only [paramsFormula] at ha
      simp only [instBVarFormula]
      split_ifs with h
      · simp [substTermInFormula, substTermInFormula_not_mem (ha := ha)]
      · simp [substTermInFormula, substTermInFormula_param_eq_instBVarFormula (ha := ha)]
    | ex y φ =>
      simp only [paramsFormula] at ha
      simp only [instBVarFormula]
      split_ifs with h
      · simp [substTermInFormula, substTermInFormula_not_mem (ha := ha)]
      · simp [substTermInFormula, substTermInFormula_param_eq_instBVarFormula (ha := ha)]
end

/-! ### Logical Complexity, TFO Nesting Rank, Existence, and Alphabetic Variance -/

/-- Logical connective/quantifier complexity of a formula (atoms have degree `0`). -/
@[expose] def degreeFormula : TFOFormula P ar → ℕ
  | .pred _ _ => 0
  | .eq _ _ => 0
  | .neg φ => degreeFormula φ + 1
  | .and φ ψ => max (degreeFormula φ) (degreeFormula ψ) + 1
  | .or φ ψ => max (degreeFormula φ) (degreeFormula ψ) + 1
  | .imp φ ψ => max (degreeFormula φ) (degreeFormula ψ) + 1
  | .iff φ ψ => max (degreeFormula φ) (degreeFormula ψ) + 1
  | .all _ φ => degreeFormula φ + 1
  | .ex _ φ => degreeFormula φ + 1

@[simp]
theorem degreeFormula_pred (p : P) (args : Fin (ar p) → TFOTerm P ar) :
    degreeFormula (.pred p args) = 0 := rfl

@[simp]
theorem degreeFormula_eq (t₁ t₂ : TFOTerm P ar) :
    degreeFormula (.eq t₁ t₂) = 0 := rfl

@[simp]
theorem degreeFormula_neg (φ : TFOFormula P ar) :
    degreeFormula (.neg φ) = degreeFormula φ + 1 := rfl

@[simp]
theorem degreeFormula_and (φ ψ : TFOFormula P ar) :
    degreeFormula (.and φ ψ) = max (degreeFormula φ) (degreeFormula ψ) + 1 := rfl

@[simp]
theorem degreeFormula_or (φ ψ : TFOFormula P ar) :
    degreeFormula (.or φ ψ) = max (degreeFormula φ) (degreeFormula ψ) + 1 := rfl

@[simp]
theorem degreeFormula_imp (φ ψ : TFOFormula P ar) :
    degreeFormula (.imp φ ψ) = max (degreeFormula φ) (degreeFormula ψ) + 1 := rfl

@[simp]
theorem degreeFormula_iff (φ ψ : TFOFormula P ar) :
    degreeFormula (.iff φ ψ) = max (degreeFormula φ) (degreeFormula ψ) + 1 := rfl

@[simp]
theorem degreeFormula_all (x : ℕ) (φ : TFOFormula P ar) :
    degreeFormula (.all x φ) = degreeFormula φ + 1 := rfl

@[simp]
theorem degreeFormula_ex (x : ℕ) (φ : TFOFormula P ar) :
    degreeFormula (.ex x φ) = degreeFormula φ + 1 := rfl

@[simp]
theorem degreeFormula_instBVar_param (x b : ℕ) (φ : TFOFormula P ar) :
    degreeFormula (instBVarFormula x (.param b) φ) = degreeFormula φ := by
  cases φ with
  | pred _ _ => rfl
  | eq _ _ => rfl
  | neg φ => simp [instBVarFormula, degreeFormula, degreeFormula_instBVar_param]
  | and φ ψ => simp [instBVarFormula, degreeFormula, degreeFormula_instBVar_param]
  | or φ ψ => simp [instBVarFormula, degreeFormula, degreeFormula_instBVar_param]
  | imp φ ψ => simp [instBVarFormula, degreeFormula, degreeFormula_instBVar_param]
  | iff φ ψ => simp [instBVarFormula, degreeFormula, degreeFormula_instBVar_param]
  | all y φ =>
    simp only [instBVarFormula]
    split_ifs <;> simp [degreeFormula, degreeFormula_instBVar_param]
  | ex y φ =>
    simp only [instBVarFormula]
    split_ifs <;> simp [degreeFormula, degreeFormula_instBVar_param]

@[simp]
theorem degreeFormula_substParam (b₁ b₂ : ℕ) (φ : TFOFormula P ar) :
    degreeFormula (substParamFormula b₁ b₂ φ) = degreeFormula φ := by
  cases φ with
  | pred _ _ => rfl
  | eq _ _ => rfl
  | neg φ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]
  | and φ ψ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]
  | or φ ψ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]
  | imp φ ψ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]
  | iff φ ψ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]
  | all y φ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]
  | ex y φ => simp [substParamFormula, degreeFormula, degreeFormula_substParam]

mutual
  /-- Nesting depth of `tfo` operators in a term (`0` for variables and parameters). -/
  @[expose] def rankTerm : TFOTerm P ar → ℕ
    | .bvar _ => 0
    | .param _ => 0
    | .tfo _ φ => rankFormula φ + 1

  /-- Maximum `tfo` nesting depth occurring in a formula. -/
  @[expose] def rankFormula : TFOFormula P ar → ℕ
    | .pred _ args => finMax fun i ↦ rankTerm (args i)
    | .eq t₁ t₂ => max (rankTerm t₁) (rankTerm t₂)
    | .neg φ => rankFormula φ
    | .and φ ψ => max (rankFormula φ) (rankFormula ψ)
    | .or φ ψ => max (rankFormula φ) (rankFormula ψ)
    | .imp φ ψ => max (rankFormula φ) (rankFormula ψ)
    | .iff φ ψ => max (rankFormula φ) (rankFormula ψ)
    | .all _ φ => rankFormula φ
    | .ex _ φ => rankFormula φ
end

/-- Existence predicate $Et \coloneqq \exists x (x = t)$ of free logic, choosing a bound
variable `x` not free in `t`. -/
@[expose] def existsTerm (t : TFOTerm P ar) : TFOFormula P ar :=
  let x := freshParam (freeBVarsTerm t)
  .ex x (.eq (.bvar x) t)

/-- Definitional expansion of `existsTerm`. -/
theorem existsTerm_def (t : TFOTerm P ar) :
    existsTerm t =
      let x := freshParam (freeBVarsTerm t)
      .ex x (.eq (.bvar x) t) := rfl

mutual
  /-- Finset of all bound variable indices (both free `bvar`s and binder variables) in a term. -/
  @[expose] def allBVarsTerm : TFOTerm P ar → Finset ℕ
    | .bvar x => {x}
    | .param _ => ∅
    | .tfo x φ => insert x (allBVarsFormula φ)

  /-- Finset of all bound variable indices (both free `bvar`s and binder variables) in a formula. -/
  @[expose] def allBVarsFormula : TFOFormula P ar → Finset ℕ
    | .pred _ args => finUnion fun i ↦ allBVarsTerm (args i)
    | .eq t₁ t₂ => allBVarsTerm t₁ ∪ allBVarsTerm t₂
    | .neg φ => allBVarsFormula φ
    | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => allBVarsFormula φ ∪ allBVarsFormula ψ
    | .all x φ | .ex x φ => insert x (allBVarsFormula φ)
end

/-- Unique existence quantifier $\exists_1 x \varphi(x) \coloneqq \exists x (\varphi(x) \wedge
\forall y (\varphi(y) \rightarrow y = x))$ for a bound variable `y` fresh for `φ` and `x`. -/
@[expose] def existsUnique (x : ℕ) (φ : TFOFormula P ar) : TFOFormula P ar :=
  let y := freshParam (allBVarsFormula φ ∪ {x})
  .ex x (.and φ (.all y (.imp (instBVarFormula x (.bvar y) φ) (.eq (.bvar y) (.bvar x)))))

/-- Alphabetic variance relation for bound-variable abstraction `τ x φ₁` and `τ y φ₂`:
instantiating `x` in `φ₁` and `y` in `φ₂` with any fresh parameter `a` yields identical
formulas (`φ₁[x/a] = φ₂[y/a]`). -/
@[expose] def IsAlphaVariant (x : ℕ) (φ₁ : TFOFormula P ar) (y : ℕ) (φ₂ : TFOFormula P ar) : Prop :=
  ∀ a : ℕ, a ∉ paramsFormula φ₁ → a ∉ paramsFormula φ₂ →
    instBVarFormula x (.param a) φ₁ = instBVarFormula y (.param a) φ₂

/-- Definitional expansion of `IsAlphaVariant`. -/
theorem isAlphaVariant_def (x : ℕ) (φ₁ : TFOFormula P ar) (y : ℕ) (φ₂ : TFOFormula P ar) :
    IsAlphaVariant x φ₁ y φ₂ =
      (∀ a : ℕ, a ∉ paramsFormula φ₁ → a ∉ paramsFormula φ₂ →
        instBVarFormula x (.param a) φ₁ = instBVarFormula y (.param a) φ₂) := rfl

theorem isAlphaVariant_refl (x : ℕ) (φ : TFOFormula P ar) :
    IsAlphaVariant x φ x φ :=
  fun _ _ _ ↦ rfl

theorem isAlphaVariant_symm {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (h : IsAlphaVariant x φ₁ y φ₂) : IsAlphaVariant y φ₂ x φ₁ :=
  fun a ha₂ ha₁ ↦ (h a ha₁ ha₂).symm

/-! ### Multiset Substitution & Parameter/Local-Closure Preservation Lemmas -/

@[simp]
theorem substParamMultiset_zero (b₁ b₂ : ℕ) :
    substParamMultiset (P := P) (ar := ar) b₁ b₂ 0 = 0 := rfl

@[simp]
theorem substParamMultiset_cons (b₁ b₂ : ℕ) (φ : TFOFormula P ar)
    (Γ : Multiset (TFOFormula P ar)) :
    substParamMultiset b₁ b₂ (φ ::ₘ Γ) =
      substParamFormula b₁ b₂ φ ::ₘ substParamMultiset b₁ b₂ Γ :=
  Multiset.map_cons _ _ _

@[simp]
theorem substParamMultiset_add (b₁ b₂ : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    substParamMultiset b₁ b₂ (Γ + Δ) =
      substParamMultiset b₁ b₂ Γ + substParamMultiset b₁ b₂ Δ :=
  Multiset.map_add _ _ _

theorem substParamFormula_instBVar_fresh {a b x : ℕ} {φ : TFOFormula P ar}
    (ha : a ∉ paramsFormula φ) :
    substParamFormula a b (instBVarFormula x (.param a) φ) =
      instBVarFormula x (.param b) φ := by
  rw [substParamFormula_instBVarFormula, substParamFormula_not_mem (h := ha)]
  simp [substParamTerm]

mutual
  theorem paramsTerm_substParamTerm_subset (b₁ b₂ : ℕ) (s : TFOTerm P ar) :
      paramsTerm (substParamTerm b₁ b₂ s) ⊆ paramsTerm s ∪ {b₂} := by
    cases s with
    | bvar x => simp [substParamTerm, paramsTerm]
    | param a =>
      simp only [substParamTerm, paramsTerm]
      split_ifs
      · intro z hz
        exact Finset.mem_union_right _ hz
      · intro z hz
        exact Finset.mem_union_left _ hz
    | tfo x φ =>
      simp only [substParamTerm, paramsTerm]
      exact paramsFormula_substParamFormula_subset b₁ b₂ φ

  theorem paramsFormula_substParamFormula_subset (b₁ b₂ : ℕ) (φ : TFOFormula P ar) :
      paramsFormula (substParamFormula b₁ b₂ φ) ⊆ paramsFormula φ ∪ {b₂} := by
    cases φ with
    | pred p args =>
      intro z hz
      simp only [substParamFormula, paramsFormula, mem_finUnion_iff] at hz
      rcases hz with ⟨i, hi⟩
      have hi' := paramsTerm_substParamTerm_subset b₁ b₂ (args i) hi
      simp only [paramsFormula, Finset.mem_union, mem_finUnion_iff] at hi' ⊢
      rcases hi' with harg | hb
      · exact Or.inl ⟨i, harg⟩
      · exact Or.inr hb
    | eq s₁ s₂ =>
      intro z hz
      simp only [substParamFormula, paramsFormula, Finset.mem_union] at hz ⊢
      rcases hz with h₁ | h₂
      · have h₁' := paramsTerm_substParamTerm_subset b₁ b₂ s₁ h₁
        simp only [Finset.mem_union] at h₁'
        tauto
      · have h₂' := paramsTerm_substParamTerm_subset b₁ b₂ s₂ h₂
        simp only [Finset.mem_union] at h₂'
        tauto
    | neg φ =>
      simp only [substParamFormula, paramsFormula]
      exact paramsFormula_substParamFormula_subset b₁ b₂ φ
    | and φ ψ =>
      intro z hz
      simp only [substParamFormula, paramsFormula, Finset.mem_union] at hz ⊢
      have h₁ := paramsFormula_substParamFormula_subset b₁ b₂ φ
      have h₂ := paramsFormula_substParamFormula_subset b₁ b₂ ψ
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | or φ ψ =>
      intro z hz
      simp only [substParamFormula, paramsFormula, Finset.mem_union] at hz ⊢
      have h₁ := paramsFormula_substParamFormula_subset b₁ b₂ φ
      have h₂ := paramsFormula_substParamFormula_subset b₁ b₂ ψ
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | imp φ ψ =>
      intro z hz
      simp only [substParamFormula, paramsFormula, Finset.mem_union] at hz ⊢
      have h₁ := paramsFormula_substParamFormula_subset b₁ b₂ φ
      have h₂ := paramsFormula_substParamFormula_subset b₁ b₂ ψ
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | iff φ ψ =>
      intro z hz
      simp only [substParamFormula, paramsFormula, Finset.mem_union] at hz ⊢
      have h₁ := paramsFormula_substParamFormula_subset b₁ b₂ φ
      have h₂ := paramsFormula_substParamFormula_subset b₁ b₂ ψ
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | all x φ =>
      simp only [substParamFormula, paramsFormula]
      exact paramsFormula_substParamFormula_subset b₁ b₂ φ
    | ex x φ =>
      simp only [substParamFormula, paramsFormula]
      exact paramsFormula_substParamFormula_subset b₁ b₂ φ
end

theorem not_mem_paramsFormula_substParamFormula {b₁ b₂ c : ℕ} {φ : TFOFormula P ar}
    (hc₁ : c ∉ paramsFormula φ) (hc₂ : c ≠ b₂) :
    c ∉ paramsFormula (substParamFormula b₁ b₂ φ) := by
  intro hc
  have := paramsFormula_substParamFormula_subset b₁ b₂ φ hc
  simp only [Finset.mem_union, Finset.mem_singleton] at this
  rcases this with h | h
  · exact hc₁ h
  · exact hc₂ h

theorem not_mem_paramsMultiset_substParamMultiset {b₁ b₂ c : ℕ} {Γ : Multiset (TFOFormula P ar)}
    (hc₁ : c ∉ paramsMultiset Γ) (hc₂ : c ≠ b₂) :
    c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ) := by
  rw [mem_paramsMultiset_iff] at hc₁ ⊢
  rintro ⟨ψ, hψ, hc⟩
  unfold substParamMultiset at hψ
  rw [Multiset.mem_map] at hψ
  rcases hψ with ⟨φ, hφ, rfl⟩
  exact not_mem_paramsFormula_substParamFormula (fun h ↦ hc₁ ⟨φ, hφ, h⟩) hc₂ hc

mutual
  theorem freeBVarsTerm_instBVarTerm_subset (x : ℕ) (t s : TFOTerm P ar) :
      freeBVarsTerm (instBVarTerm x t s) ⊆ (freeBVarsTerm s).erase x ∪ freeBVarsTerm t := by
    cases s with
    | bvar y =>
      simp only [instBVarTerm, freeBVarsTerm]
      split_ifs with h
      · simp
      · intro z hz
        simp only [freeBVarsTerm, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hz ⊢
        exact Or.inl ⟨hz ▸ h, hz⟩
    | param a => simp [instBVarTerm, freeBVarsTerm]
    | tfo y φ =>
      simp only [instBVarTerm]
      split_ifs with h
      · subst h
        intro z hz
        refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hz⟩)
        exact (Finset.mem_erase.mp hz).1
      · intro z hz
        simp only [freeBVarsTerm, Finset.mem_erase] at hz
        have hz' := freeBVarsFormula_instBVarFormula_subset x t φ hz.2
        simp only [freeBVarsTerm, Finset.mem_union, Finset.mem_erase] at hz' ⊢
        rcases hz' with ⟨hx, hφ⟩ | ht
        · exact Or.inl ⟨hx, hz.1, hφ⟩
        · exact Or.inr ht

  theorem freeBVarsFormula_instBVarFormula_subset (x : ℕ) (t : TFOTerm P ar)
      (φ : TFOFormula P ar) :
      freeBVarsFormula (instBVarFormula x t φ) ⊆
        (freeBVarsFormula φ).erase x ∪ freeBVarsTerm t := by
    cases φ with
    | pred p args =>
      intro z hz
      simp only [instBVarFormula, freeBVarsFormula, mem_finUnion_iff] at hz
      rcases hz with ⟨i, hi⟩
      have hi' := freeBVarsTerm_instBVarTerm_subset x t (args i) hi
      simp only [freeBVarsFormula, Finset.mem_union, Finset.mem_erase, mem_finUnion_iff] at hi' ⊢
      rcases hi' with ⟨hx, harg⟩ | ht
      · exact Or.inl ⟨hx, i, harg⟩
      · exact Or.inr ht
    | eq s₁ s₂ =>
      intro z hz
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union] at hz
      rcases hz with h₁ | h₂
      · have h₁' := freeBVarsTerm_instBVarTerm_subset x t s₁ h₁
        simp only [freeBVarsFormula, Finset.mem_union, Finset.mem_erase] at h₁' ⊢
        tauto
      · have h₂' := freeBVarsTerm_instBVarTerm_subset x t s₂ h₂
        simp only [freeBVarsFormula, Finset.mem_union, Finset.mem_erase] at h₂' ⊢
        tauto
    | neg φ =>
      simp only [instBVarFormula, freeBVarsFormula]
      exact freeBVarsFormula_instBVarFormula_subset x t φ
    | and φ ψ =>
      intro z hz
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union] at hz
      have h₁ := freeBVarsFormula_instBVarFormula_subset x t φ
      have h₂ := freeBVarsFormula_instBVarFormula_subset x t ψ
      simp only [freeBVarsFormula, Finset.erase_union_distrib, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | or φ ψ =>
      intro z hz
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union] at hz
      have h₁ := freeBVarsFormula_instBVarFormula_subset x t φ
      have h₂ := freeBVarsFormula_instBVarFormula_subset x t ψ
      simp only [freeBVarsFormula, Finset.erase_union_distrib, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | imp φ ψ =>
      intro z hz
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union] at hz
      have h₁ := freeBVarsFormula_instBVarFormula_subset x t φ
      have h₂ := freeBVarsFormula_instBVarFormula_subset x t ψ
      simp only [freeBVarsFormula, Finset.erase_union_distrib, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | iff φ ψ =>
      intro z hz
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union] at hz
      have h₁ := freeBVarsFormula_instBVarFormula_subset x t φ
      have h₂ := freeBVarsFormula_instBVarFormula_subset x t ψ
      simp only [freeBVarsFormula, Finset.erase_union_distrib, Finset.mem_union] at h₁ h₂ ⊢
      rcases hz with h | h
      · have := h₁ h; simp only [Finset.mem_union] at this; tauto
      · have := h₂ h; simp only [Finset.mem_union] at this; tauto
    | all y φ =>
      simp only [instBVarFormula]
      split_ifs with h
      · subst h
        intro z hz
        refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hz⟩)
        simp only [freeBVarsFormula, Finset.mem_erase] at hz
        exact hz.1
      · intro z hz
        simp only [freeBVarsFormula, Finset.mem_erase] at hz
        have hz' := freeBVarsFormula_instBVarFormula_subset x t φ hz.2
        simp only [freeBVarsFormula, Finset.mem_union, Finset.mem_erase] at hz' ⊢
        rcases hz' with ⟨hx, hφ⟩ | ht
        · exact Or.inl ⟨hx, hz.1, hφ⟩
        · exact Or.inr ht
    | ex y φ =>
      simp only [instBVarFormula]
      split_ifs with h
      · subst h
        intro z hz
        refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hz⟩)
        simp only [freeBVarsFormula, Finset.mem_erase] at hz
        exact hz.1
      · intro z hz
        simp only [freeBVarsFormula, Finset.mem_erase] at hz
        have hz' := freeBVarsFormula_instBVarFormula_subset x t φ hz.2
        simp only [freeBVarsFormula, Finset.mem_union, Finset.mem_erase] at hz' ⊢
        rcases hz' with ⟨hx, hφ⟩ | ht
        · exact Or.inl ⟨hx, hz.1, hφ⟩
        · exact Or.inr ht
end

theorem locallyClosedFormula_instBVarFormula {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
    (hφ : freeBVarsFormula φ ⊆ {x}) (ht : LocallyClosedTerm t) :
    LocallyClosedFormula (instBVarFormula x t φ) := by
  rw [locallyClosedFormula_def, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have hz' := freeBVarsFormula_instBVarFormula_subset x t φ hz
  rw [ht, Finset.union_empty, Finset.mem_erase] at hz'
  exact hz'.1 (Finset.mem_singleton.mp (hφ hz'.2))

mutual
  theorem instBVarTerm_not_mem {x : ℕ} {t s : TFOTerm P ar} (hx : x ∉ freeBVarsTerm s) :
      instBVarTerm x t s = s := by
    cases s with
    | bvar y =>
      simp only [freeBVarsTerm, Finset.mem_singleton] at hx
      simp [instBVarTerm, Ne.symm hx]
    | param a => rfl
    | tfo y φ =>
      simp only [instBVarTerm]
      split_ifs with h
      · rfl
      · simp only [freeBVarsTerm, Finset.mem_erase, not_and] at hx
        rw [instBVarFormula_not_mem (hx (Ne.symm h))]

  theorem instBVarFormula_not_mem {x : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
      (hx : x ∉ freeBVarsFormula φ) :
      instBVarFormula x t φ = φ := by
    cases φ with
    | pred p args =>
      simp only [freeBVarsFormula, mem_finUnion_iff, not_exists] at hx
      simp only [instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact instBVarTerm_not_mem (hx i)
    | eq s₁ s₂ =>
      simp only [freeBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarTerm_not_mem hx.1, instBVarTerm_not_mem hx.2]
    | neg φ =>
      simp only [freeBVarsFormula] at hx
      simp [instBVarFormula, instBVarFormula_not_mem (hx := hx)]
    | and φ ψ =>
      simp only [freeBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarFormula_not_mem (hx := hx.1),
        instBVarFormula_not_mem (hx := hx.2)]
    | or φ ψ =>
      simp only [freeBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarFormula_not_mem (hx := hx.1),
        instBVarFormula_not_mem (hx := hx.2)]
    | imp φ ψ =>
      simp only [freeBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarFormula_not_mem (hx := hx.1),
        instBVarFormula_not_mem (hx := hx.2)]
    | iff φ ψ =>
      simp only [freeBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarFormula_not_mem (hx := hx.1),
        instBVarFormula_not_mem (hx := hx.2)]
    | all y φ =>
      simp only [instBVarFormula]
      split_ifs with h
      · rfl
      · simp only [freeBVarsFormula, Finset.mem_erase, not_and] at hx
        rw [instBVarFormula_not_mem (hx := hx (Ne.symm h))]
    | ex y φ =>
      simp only [instBVarFormula]
      split_ifs with h
      · rfl
      · simp only [freeBVarsFormula, Finset.mem_erase, not_and] at hx
        rw [instBVarFormula_not_mem (hx := hx (Ne.symm h))]
end

mutual
  theorem instBVarTerm_comm {x y : ℕ} (hxy : x ≠ y) {t₁ t₂ : TFOTerm P ar}
      (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) (s : TFOTerm P ar) :
      instBVarTerm x t₁ (instBVarTerm y t₂ s) = instBVarTerm y t₂ (instBVarTerm x t₁ s) := by
    cases s with
    | bvar z =>
      simp only [instBVarTerm]
      split_ifs with hzy hzx hzx' <;> simp_all only [instBVarTerm, ite_true, ite_false]
      · exact instBVarTerm_not_mem (by rw [ht₂]; simp)
      · exact (instBVarTerm_not_mem (by rw [ht₁]; simp)).symm
    | param a => rfl
    | tfo w φ =>
      simp only [instBVarTerm]
      split_ifs with hwy hwx hwx' <;> simp_all [instBVarTerm, instBVarFormula_comm hxy ht₁ ht₂]

  theorem instBVarFormula_comm {x y : ℕ} (hxy : x ≠ y) {t₁ t₂ : TFOTerm P ar}
      (ht₁ : LocallyClosedTerm t₁) (ht₂ : LocallyClosedTerm t₂) (φ : TFOFormula P ar) :
      instBVarFormula x t₁ (instBVarFormula y t₂ φ) =
        instBVarFormula y t₂ (instBVarFormula x t₁ φ) := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact instBVarTerm_comm hxy ht₁ ht₂ (args i)
    | eq s₁ s₂ =>
      simp [instBVarFormula, instBVarTerm_comm hxy ht₁ ht₂]
    | neg φ =>
      simp [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
    | and φ ψ =>
      simp [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
    | or φ ψ =>
      simp [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
    | imp φ ψ =>
      simp [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
    | iff φ ψ =>
      simp [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
    | all w φ =>
      simp only [instBVarFormula]
      split_ifs with hwy hwx hwx' <;>
        simp_all [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
    | ex w φ =>
      simp only [instBVarFormula]
      split_ifs with hwy hwx hwx' <;>
        simp_all [instBVarFormula, instBVarFormula_comm hxy ht₁ ht₂]
end

mutual
  theorem freeBVarsTerm_subset_allBVarsTerm (s : TFOTerm P ar) :
      freeBVarsTerm s ⊆ allBVarsTerm s := by
    cases s with
    | bvar _ => exact Finset.Subset.rfl
    | param _ => exact Finset.empty_subset _
    | tfo x φ =>
      intro z hz; exact Finset.mem_insert_of_mem
        (freeBVarsFormula_subset_allBVarsFormula φ (Finset.mem_of_mem_erase hz))

  theorem freeBVarsFormula_subset_allBVarsFormula (φ : TFOFormula P ar) :
      freeBVarsFormula φ ⊆ allBVarsFormula φ := by
    cases φ with
    | pred _ args =>
      intro z hz; simp only [freeBVarsFormula, allBVarsFormula, mem_finUnion_iff] at hz ⊢
      rcases hz with ⟨i, hi⟩; exact ⟨i, freeBVarsTerm_subset_allBVarsTerm (args i) hi⟩
    | eq t₁ t₂ =>
      exact Finset.union_subset_union
        (freeBVarsTerm_subset_allBVarsTerm t₁) (freeBVarsTerm_subset_allBVarsTerm t₂)
    | neg ψ => exact freeBVarsFormula_subset_allBVarsFormula ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact Finset.union_subset_union
        (freeBVarsFormula_subset_allBVarsFormula ψ₁) (freeBVarsFormula_subset_allBVarsFormula ψ₂)
    | all x ψ | ex x ψ =>
      intro z hz; exact Finset.mem_insert_of_mem
        (freeBVarsFormula_subset_allBVarsFormula ψ (Finset.mem_of_mem_erase hz))
end

mutual
  @[simp]
  theorem allBVarsTerm_substParam (b₁ b₂ : ℕ) (s : TFOTerm P ar) :
      allBVarsTerm (substParamTerm b₁ b₂ s) = allBVarsTerm s := by
    cases s with
    | bvar _ => rfl
    | param _ => simp only [substParamTerm, allBVarsTerm]; split_ifs <;> rfl
    | tfo z χ => simp only [substParamTerm, allBVarsTerm, allBVarsFormula_substParam]

  @[simp]
  theorem allBVarsFormula_substParam (b₁ b₂ : ℕ) (χ : TFOFormula P ar) :
      allBVarsFormula (substParamFormula b₁ b₂ χ) = allBVarsFormula χ := by
    cases χ with
    | pred _ args =>
      simp only [substParamFormula, allBVarsFormula]
      congr 1; funext i; exact allBVarsTerm_substParam b₁ b₂ (args i)
    | eq s₁ s₂ => simp only [substParamFormula, allBVarsFormula, allBVarsTerm_substParam]
    | neg χ => simp only [substParamFormula, allBVarsFormula, allBVarsFormula_substParam]
    | and χ₁ χ₂ | or χ₁ χ₂ | imp χ₁ χ₂ | iff χ₁ χ₂ =>
      simp only [substParamFormula, allBVarsFormula, allBVarsFormula_substParam]
    | all z χ | ex z χ => simp only [substParamFormula, allBVarsFormula, allBVarsFormula_substParam]
end

mutual
  /-- Iterated bound-variable instantiation `s[x/y][y/t] = s[x/t]` when `y ∉ allBVarsTerm s`. -/
  theorem instBVarTerm_bvar_subst {x y : ℕ} {t s : TFOTerm P ar} (hy : y ∉ allBVarsTerm s) :
      instBVarTerm y t (instBVarTerm x (.bvar y) s) = instBVarTerm x t s := by
    cases s with
    | bvar z =>
      simp only [allBVarsTerm, Finset.mem_singleton] at hy
      by_cases hzx : z = x
      · simp [instBVarTerm, hzx]
      · simp [instBVarTerm, hzx, Ne.symm hy]
    | param _ => rfl
    | tfo z φ =>
      simp only [allBVarsTerm, Finset.mem_insert, not_or] at hy
      by_cases hzx : z = x
      · simp [instBVarTerm, hzx, Ne.symm (hzx ▸ hy.1), instBVarFormula_not_mem
          (fun h ↦ hy.2 (freeBVarsFormula_subset_allBVarsFormula φ h))]
      · simp [instBVarTerm, hzx, Ne.symm hy.1, instBVarFormula_bvar_subst hy.2]

  /-- Iterated bound-variable instantiation `φ[x/y][y/t] = φ[x/t]` when `y ∉ allBVarsFormula φ`. -/
  theorem instBVarFormula_bvar_subst {x y : ℕ} {t : TFOTerm P ar} {φ : TFOFormula P ar}
      (hy : y ∉ allBVarsFormula φ) :
      instBVarFormula y t (instBVarFormula x (.bvar y) φ) = instBVarFormula x t φ := by
    cases φ with
    | pred _ args =>
      simp only [allBVarsFormula, mem_finUnion_iff, not_exists] at hy
      simp only [instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; exact instBVarTerm_bvar_subst (hy i)
    | eq s₁ s₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp only [instBVarFormula, instBVarTerm_bvar_subst hy.1, instBVarTerm_bvar_subst hy.2]
    | neg ψ =>
      simp only [allBVarsFormula] at hy
      simp only [instBVarFormula, instBVarFormula_bvar_subst (hy := hy)]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp only [instBVarFormula, instBVarFormula_bvar_subst (hy := hy.1),
        instBVarFormula_bvar_subst (hy := hy.2)]
    | all z ψ | ex z ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hy
      by_cases hzx : z = x
      · simp [instBVarFormula, hzx, Ne.symm (hzx ▸ hy.1), instBVarFormula_not_mem
          (fun h ↦ hy.2 (freeBVarsFormula_subset_allBVarsFormula ψ h))]
      · simp [instBVarFormula, hzx, Ne.symm hy.1, instBVarFormula_bvar_subst (hy := hy.2)]
end

/-- Renaming a bound variable `x` to a fresh bound variable `y` not occurring in `φ` produces
an alphabetic variant. -/
theorem isAlphaVariant_instBVar_fresh {x y : ℕ} {φ : TFOFormula P ar}
    (hy : y ∉ allBVarsFormula φ) :
    IsAlphaVariant x φ y (instBVarFormula x (.bvar y) φ) := by
  intro a _ _; exact (instBVarFormula_bvar_subst (t := .param a) hy).symm

/-- Alphabetic variants yield syntactically identical instantiations for every term `t`. -/
theorem instBVarFormula_eq_of_isAlphaVariant {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (h : IsAlphaVariant x φ₁ y φ₂) (t : TFOTerm P ar) :
    instBVarFormula x t φ₁ = instBVarFormula y t φ₂ := by
  let a := freshParam (paramsFormula φ₁ ∪ paramsFormula φ₂)
  have ha := freshParam_not_mem (paramsFormula φ₁ ∪ paramsFormula φ₂)
  simp only [Finset.mem_union, not_or] at ha
  rw [← substTermInFormula_param_eq_instBVarFormula ha.1,
    ← substTermInFormula_param_eq_instBVarFormula ha.2, h a ha.1 ha.2]

mutual
  theorem freeBVarsTerm_instBVar_param (x a : ℕ) (s : TFOTerm P ar) :
      freeBVarsTerm (instBVarTerm x (.param a) s) = (freeBVarsTerm s).erase x := by
    cases s with
    | bvar z =>
      simp only [instBVarTerm]
      split_ifs with h
      · subst h; simp [freeBVarsTerm]
      · ext w; simp only [freeBVarsTerm, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨fun hw ↦ ⟨hw ▸ h, hw⟩, fun hw ↦ hw.2⟩
    | param _ => simp [instBVarTerm, freeBVarsTerm]
    | tfo z φ =>
      simp only [instBVarTerm]
      split_ifs with h
      · subst h; ext w; simp [freeBVarsTerm]
      · simp only [freeBVarsTerm]
        rw [freeBVarsFormula_instBVar_param, Finset.erase_right_comm]

  theorem freeBVarsFormula_instBVar_param (x a : ℕ) (φ : TFOFormula P ar) :
      freeBVarsFormula (instBVarFormula x (.param a) φ) = (freeBVarsFormula φ).erase x := by
    cases φ with
    | pred _ args =>
      ext w
      simp only [instBVarFormula, freeBVarsFormula, mem_finUnion_iff,
        freeBVarsTerm_instBVar_param, Finset.mem_erase]
      exact ⟨fun ⟨i, hwx, hi⟩ ↦ ⟨hwx, i, hi⟩, fun ⟨hwx, i, hi⟩ ↦ ⟨i, hwx, hi⟩⟩
    | eq s₁ s₂ =>
      simp [instBVarFormula, freeBVarsFormula, freeBVarsTerm_instBVar_param,
        Finset.erase_union_distrib]
    | neg ψ => simp [instBVarFormula, freeBVarsFormula, freeBVarsFormula_instBVar_param]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [instBVarFormula, freeBVarsFormula, freeBVarsFormula_instBVar_param,
        Finset.erase_union_distrib]
    | all z ψ | ex z ψ =>
      simp only [instBVarFormula]
      split_ifs with h
      · subst h; ext w; simp [freeBVarsFormula]
      · simp only [freeBVarsFormula]
        rw [freeBVarsFormula_instBVar_param, Finset.erase_right_comm]
end

/-- Alphabetic variance preserves local closure of `τ`-terms. -/
theorem locallyClosedTerm_tfo_of_isAlphaVariant {x y : ℕ} {φ₁ φ₂ : TFOFormula P ar}
    (ht : LocallyClosedTerm (.tfo x φ₁)) (h : IsAlphaVariant x φ₁ y φ₂) :
    LocallyClosedTerm (.tfo y φ₂) := by
  rw [locallyClosedTerm_def] at ht ⊢
  change (freeBVarsFormula φ₁).erase x = ∅ at ht
  change (freeBVarsFormula φ₂).erase y = ∅
  rw [← freeBVarsFormula_instBVar_param y 0 φ₂, ← instBVarFormula_eq_of_isAlphaVariant h (.param 0),
    freeBVarsFormula_instBVar_param x 0 φ₁, ht]

end Operations

end Papers.arxiv_2412_01414
