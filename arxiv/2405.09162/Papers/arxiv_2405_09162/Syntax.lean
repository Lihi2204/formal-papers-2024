module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import Mathlib.Data.Fintype.Card

/-!
# Hybrid Logic Syntax, Abbreviations, Subformulas, and Quasi-Subformulas

Syntax of hybrid logic $\mathcal{L}(@, \diamondsuit)$ over propositional variables `P` and nominals
`N`, derived connectives ($\lor, \to, \square$), formula size, subformulas, nominal occurrences,
quasi-subformulas, fresh-nominal existence, and embedding of basic modal logic `ModalFormula`.

## Main declarations

- `Papers.arxiv_2405_09162.HybridFormula`: inductive syntax of hybrid logic formulas with
  propositional variables, nominals, negation, conjunction, possibility $\diamondsuit$, and the
  satisfaction operator $@_i$.
- `Papers.arxiv_2405_09162.HybridFormula.or`, `HybridFormula.imp`, `HybridFormula.box`:
  derived disjunction, material implication, and necessity $\square$.
- `Papers.arxiv_2405_09162.HybridFormula.size`, `HybridFormula.IsSubformula`,
  `HybridFormula.subformulas`, `HybridFormula.OccursIn`, `HybridFormula.nominals`: structural size,
  subformula relation and finite set, and nominal occurrence relation and finite set.
- `Papers.arxiv_2405_09162.HybridFormula.IsQuasiSubformula`,
  `HybridFormula.IsQuasiSubformulaAt`, `HybridFormula.quasiSubformulas`,
  `HybridFormula.card_quasiSubformulas_le`: quasi-subformula relation and finite closure bound.
- `Papers.arxiv_2405_09162.HybridFormula.ofModalFormula`: translation from unimodal formulas
  `ModalFormula P` into hybrid formulas.

## Source correspondence

- `main.tex` (`\label{secsemantics}`, Definition `language`):
  `HybridFormula`, `HybridFormula.or`, `HybridFormula.imp`, `HybridFormula.box`.
- `main.tex` (`\label{subsecterm}`, Definition `quasi-subformula`):
  `HybridFormula.IsSubformula`, `HybridFormula.IsQuasiSubformula`,
  `HybridFormula.IsQuasiSubformulaAt`, `HybridFormula.quasiSubformulas`.

## Formalization notes

None in this module. (See `Papers/arxiv_2405_09162/README.md` under `## Formalization Notes` for
the $[\square_{\mathit{sym}}]$ rule formulation note in Section 3.)
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v

/-- Formulas of hybrid logic $\mathcal{L}(@, \diamondsuit)$ over propositional variables `P` and
nominals `N`. -/
inductive HybridFormula (P : Type u) (N : Type v) : Type (max u v)
  /-- Propositional variable $p \in \mathbf{Prop}$. -/
  | var (p : P) : HybridFormula P N
  /-- Nominal $i \in \mathbf{Nom}$. -/
  | nom (i : N) : HybridFormula P N
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HybridFormula P N) : HybridFormula P N
  /-- Classical conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HybridFormula P N) : HybridFormula P N
  /-- Modal possibility $\diamondsuit \varphi$. -/
  | dia (φ : HybridFormula P N) : HybridFormula P N
  /-- Hybrid satisfaction operator $@_i \varphi$. -/
  | at (i : N) (φ : HybridFormula P N) : HybridFormula P N
  deriving DecidableEq

namespace HybridFormula

section ConnectivesAndSize

variable {P : Type u} {N : Type v}

/-- Default `HybridFormula P N` given by the default nominal when `N` is inhabited. -/
instance [Inhabited N] : Inhabited (HybridFormula P N) := ⟨.nom default⟩

/-- Derived disjunction $\varphi \lor \psi \coloneqq \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : HybridFormula P N) : HybridFormula P N := (φ.neg.and ψ.neg).neg

/-- Definitional expansion of `HybridFormula.or`. -/
lemma or_def (φ ψ : HybridFormula P N) : φ.or ψ = (φ.neg.and ψ.neg).neg := rfl

/-- Derived material implication $\varphi \to \psi \coloneqq \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : HybridFormula P N) : HybridFormula P N := (φ.and ψ.neg).neg

/-- Definitional expansion of `HybridFormula.imp`. -/
lemma imp_def (φ ψ : HybridFormula P N) : φ.imp ψ = (φ.and ψ.neg).neg := rfl

/-- Derived modal necessity $\square \varphi \coloneqq \neg \diamondsuit \neg \varphi$. -/
def box (φ : HybridFormula P N) : HybridFormula P N := φ.neg.dia.neg

/-- Definitional expansion of `HybridFormula.box`. -/
lemma box_def (φ : HybridFormula P N) : φ.box = φ.neg.dia.neg := rfl

/-- Injectivity of `HybridFormula.neg`. -/
@[grind =]
theorem neg_inj {φ ψ : HybridFormula P N} : φ.neg = ψ.neg ↔ φ = ψ := by
  cases φ <;> cases ψ <;> simp

/-- Injectivity of `HybridFormula.and`. -/
@[grind =]
theorem and_inj {φ₁ ψ₁ φ₂ ψ₂ : HybridFormula P N} :
    φ₁.and ψ₁ = φ₂.and ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  cases φ₁ <;> cases φ₂ <;> simp

/-- Injectivity of `HybridFormula.dia`. -/
@[grind =]
theorem dia_inj {φ ψ : HybridFormula P N} : φ.dia = ψ.dia ↔ φ = ψ := by
  cases φ <;> cases ψ <;> simp

/-- Injectivity of `HybridFormula.at`. -/
@[grind =]
theorem at_inj {i j : N} {φ ψ : HybridFormula P N} :
    HybridFormula.at i φ = HybridFormula.at j ψ ↔ i = j ∧ φ = ψ := by
  cases φ <;> cases ψ <;> simp

/-- Structural syntactic size of a hybrid formula. -/
def size : HybridFormula P N → ℕ
  | .var _ => 1
  | .nom _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .dia φ => φ.size + 1
  | .at _ φ => φ.size + 1

@[simp, grind =] theorem size_var (p : P) : (var (N := N) p).size = 1 := rfl
@[simp, grind =] theorem size_nom (i : N) : (nom (P := P) i).size = 1 := rfl
@[simp, grind =] theorem size_neg (φ : HybridFormula P N) : φ.neg.size = φ.size + 1 := rfl
@[simp, grind =] theorem size_and (φ ψ : HybridFormula P N) :
    (φ.and ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] theorem size_dia (φ : HybridFormula P N) : φ.dia.size = φ.size + 1 := rfl
@[simp, grind =] theorem size_at (i : N) (φ : HybridFormula P N) :
    (HybridFormula.at i φ).size = φ.size + 1 := rfl

/-- Every hybrid formula has strictly positive syntactic size. -/
theorem size_pos (φ : HybridFormula P N) : 0 < φ.size := by
  cases φ <;> simp [size]

end ConnectivesAndSize

section SubformulasAndNominals

variable {P : Type u} {N : Type v}

/-- `IsSubformula ψ φ` holds when `ψ` is a syntactic subformula of `φ`. -/
def IsSubformula (ψ : HybridFormula P N) : HybridFormula P N → Prop
  | .var p => ψ = .var p
  | .nom i => ψ = .nom i
  | .neg φ => ψ = .neg φ ∨ IsSubformula ψ φ
  | .and φ₁ φ₂ => ψ = .and φ₁ φ₂ ∨ IsSubformula ψ φ₁ ∨ IsSubformula ψ φ₂
  | .dia φ => ψ = .dia φ ∨ IsSubformula ψ φ
  | .at i φ => ψ = .at i φ ∨ IsSubformula ψ φ

/-- Definitional expansion of `IsSubformula`. -/
lemma isSubformula_def (ψ φ : HybridFormula P N) :
    IsSubformula ψ φ = match φ with
      | .var p => ψ = .var p
      | .nom i => ψ = .nom i
      | .neg χ => ψ = .neg χ ∨ IsSubformula ψ χ
      | .and χ₁ χ₂ => ψ = .and χ₁ χ₂ ∨ IsSubformula ψ χ₁ ∨ IsSubformula ψ χ₂
      | .dia χ => ψ = .dia χ ∨ IsSubformula ψ χ
      | .at i χ => ψ = .at i χ ∨ IsSubformula ψ χ := by
  cases φ <;> rfl

/-- Every formula is a subformula of itself. -/
@[simp]
theorem isSubformula_self (φ : HybridFormula P N) : IsSubformula φ φ := by
  cases φ <;> simp [IsSubformula]

@[simp, grind =]
theorem isSubformula_var_iff {ψ : HybridFormula P N} {p : P} :
    IsSubformula ψ (.var p) ↔ ψ = .var p := Iff.rfl

@[simp, grind =]
theorem isSubformula_nom_iff {ψ : HybridFormula P N} {i : N} :
    IsSubformula ψ (.nom i) ↔ ψ = .nom i := Iff.rfl

@[simp, grind =]
theorem isSubformula_neg_iff {ψ φ : HybridFormula P N} :
    IsSubformula ψ φ.neg ↔ ψ = φ.neg ∨ IsSubformula ψ φ := Iff.rfl

@[simp, grind =]
theorem isSubformula_and_iff {ψ φ₁ φ₂ : HybridFormula P N} :
    IsSubformula ψ (φ₁.and φ₂) ↔ ψ = φ₁.and φ₂ ∨ IsSubformula ψ φ₁ ∨ IsSubformula ψ φ₂ := Iff.rfl

@[simp, grind =]
theorem isSubformula_dia_iff {ψ φ : HybridFormula P N} :
    IsSubformula ψ φ.dia ↔ ψ = φ.dia ∨ IsSubformula ψ φ := Iff.rfl

@[simp, grind =]
theorem isSubformula_at_iff {ψ : HybridFormula P N} {i : N} {φ : HybridFormula P N} :
    IsSubformula ψ (.at i φ) ↔ ψ = .at i φ ∨ IsSubformula ψ φ := Iff.rfl

/-- Subformula relation implies syntactic size inequality. -/
theorem IsSubformula.size_le {ψ φ : HybridFormula P N} (h : IsSubformula ψ φ) :
    ψ.size ≤ φ.size := by
  induction φ with
  | var p => rw [isSubformula_var_iff] at h; rw [h]
  | nom i => rw [isSubformula_nom_iff] at h; rw [h]
  | neg χ ih =>
    rcases isSubformula_neg_iff.mp h with rfl | h'
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih h')
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases isSubformula_and_iff.mp h with rfl | h₁ | h₂
    · exact le_rfl
    · have := ih₁ h₁; simp only [size_and]; omega
    · have := ih₂ h₂; simp only [size_and]; omega
  | dia χ ih =>
    rcases isSubformula_dia_iff.mp h with rfl | h'
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih h')
  | «at» i χ ih =>
    rcases isSubformula_at_iff.mp h with rfl | h'
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih h')

/-- Transitivity of `IsSubformula`. -/
theorem IsSubformula.trans {θ ψ φ : HybridFormula P N}
    (h₁ : IsSubformula θ ψ) (h₂ : IsSubformula ψ φ) : IsSubformula θ φ := by
  induction φ with
  | var p => rw [isSubformula_var_iff] at h₂; rwa [h₂] at h₁
  | nom i => rw [isSubformula_nom_iff] at h₂; rwa [h₂] at h₁
  | neg χ ih =>
    rcases isSubformula_neg_iff.mp h₂ with rfl | h'
    · exact h₁
    · exact Or.inr (ih h')
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases isSubformula_and_iff.mp h₂ with rfl | h' | h'
    · exact h₁
    · exact Or.inr (Or.inl (ih₁ h'))
    · exact Or.inr (Or.inr (ih₂ h'))
  | dia χ ih =>
    rcases isSubformula_dia_iff.mp h₂ with rfl | h'
    · exact h₁
    · exact Or.inr (ih h')
  | «at» i χ ih =>
    rcases isSubformula_at_iff.mp h₂ with rfl | h'
    · exact h₁
    · exact Or.inr (ih h')

/-- `OccursIn i φ` holds when nominal `i` occurs anywhere in formula `φ`. -/
def OccursIn (i : N) : HybridFormula P N → Prop
  | .var _ => False
  | .nom j => i = j
  | .neg φ => OccursIn i φ
  | .and φ ψ => OccursIn i φ ∨ OccursIn i ψ
  | .dia φ => OccursIn i φ
  | .at j φ => i = j ∨ OccursIn i φ

/-- Definitional expansion of `OccursIn`. -/
lemma occursIn_def (i : N) (φ : HybridFormula P N) :
    OccursIn i φ = match φ with
      | .var _ => False
      | .nom j => i = j
      | .neg χ => OccursIn i χ
      | .and χ₁ χ₂ => OccursIn i χ₁ ∨ OccursIn i χ₂
      | .dia χ => OccursIn i χ
      | .at j χ => i = j ∨ OccursIn i χ := by
  cases φ <;> rfl

@[simp] theorem occursIn_var (i : N) (p : P) : ¬ OccursIn i (.var p) := id
@[simp, grind =] theorem occursIn_nom (i j : N) : OccursIn i (.nom (P := P) j) ↔ i = j := Iff.rfl
@[simp, grind =] theorem occursIn_neg (i : N) (φ : HybridFormula P N) :
    OccursIn i φ.neg ↔ OccursIn i φ := Iff.rfl
@[simp, grind =] theorem occursIn_and (i : N) (φ ψ : HybridFormula P N) :
    OccursIn i (φ.and ψ) ↔ OccursIn i φ ∨ OccursIn i ψ := Iff.rfl
@[simp, grind =] theorem occursIn_dia (i : N) (φ : HybridFormula P N) :
    OccursIn i φ.dia ↔ OccursIn i φ := Iff.rfl
@[simp, grind =] theorem occursIn_at (i j : N) (φ : HybridFormula P N) :
    OccursIn i (.at j φ) ↔ i = j ∨ OccursIn i φ := Iff.rfl

/-- Nominal occurrences are preserved downward to subformulas. -/
theorem OccursIn.of_isSubformula {i : N} {ψ φ : HybridFormula P N}
    (hsub : IsSubformula ψ φ) (hocc : OccursIn i ψ) : OccursIn i φ := by
  induction φ with
  | var p => rw [isSubformula_var_iff] at hsub; rwa [hsub] at hocc
  | nom j => rw [isSubformula_nom_iff] at hsub; rwa [hsub] at hocc
  | neg χ ih =>
    rcases isSubformula_neg_iff.mp hsub with rfl | h'
    · exact hocc
    · exact ih h'
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases isSubformula_and_iff.mp hsub with rfl | h₁ | h₂
    · exact hocc
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | dia χ ih =>
    rcases isSubformula_dia_iff.mp hsub with rfl | h'
    · exact hocc
    · exact ih h'
  | «at» j χ ih =>
    rcases isSubformula_at_iff.mp hsub with rfl | h'
    · exact hocc
    · exact Or.inr (ih h')

/-- Finite set of all subformulas of `φ`. -/
def subformulas [DecidableEq P] [DecidableEq N] :
    HybridFormula P N → Finset (HybridFormula P N)
  | .var p => {.var p}
  | .nom i => {.nom i}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .dia φ => insert (.dia φ) φ.subformulas
  | .at i φ => insert (.at i φ) φ.subformulas

/-- Membership in `φ.subformulas` characterizes `IsSubformula ψ φ`. -/
@[simp, grind =]
theorem mem_subformulas_iff [DecidableEq P] [DecidableEq N]
    {ψ φ : HybridFormula P N} : ψ ∈ φ.subformulas ↔ IsSubformula ψ φ := by
  induction φ with
  | var p => simp [subformulas]
  | nom i => simp [subformulas]
  | neg χ ih => simp [subformulas, ih]
  | and χ₁ χ₂ ih₁ ih₂ => simp [subformulas, ih₁, ih₂]
  | dia χ ih => simp [subformulas, ih]
  | «at» i χ ih => simp [subformulas, ih]

/-- Finite set of all nominals occurring in `φ`. -/
def nominals [DecidableEq N] : HybridFormula P N → Finset N
  | .var _ => ∅
  | .nom i => {i}
  | .neg φ => φ.nominals
  | .and φ ψ => φ.nominals ∪ ψ.nominals
  | .dia φ => φ.nominals
  | .at i φ => insert i φ.nominals

/-- Membership in `φ.nominals` characterizes `OccursIn i φ`. -/
@[simp, grind =]
theorem mem_nominals_iff [DecidableEq N] {i : N} {φ : HybridFormula P N} :
    i ∈ φ.nominals ↔ OccursIn i φ := by
  induction φ with
  | var p => simp [nominals]
  | nom j => simp [nominals]
  | neg χ ih => simp [nominals, ih]
  | and χ₁ χ₂ ih₁ ih₂ => simp [nominals, ih₁, ih₂]
  | dia χ ih => simp [nominals, ih]
  | «at» j χ ih => simp [nominals, ih]

/-- `IsQuasiSubformula φ ψ` holds when `φ` is either a subformula of `ψ` or the negation of a
subformula of `ψ`. -/
def IsQuasiSubformula (φ ψ : HybridFormula P N) : Prop :=
  IsSubformula φ ψ ∨ ∃ χ : HybridFormula P N, φ = .neg χ ∧ IsSubformula χ ψ

/-- Definitional expansion of `IsQuasiSubformula`. -/
lemma isQuasiSubformula_def (φ ψ : HybridFormula P N) :
    IsQuasiSubformula φ ψ = (IsSubformula φ ψ ∨ ∃ χ, φ = .neg χ ∧ IsSubformula χ ψ) := rfl

/-- Two-argument prefixed form: $@_i \varphi$ is a quasi-subformula of $@_j \psi$. -/
def IsQuasiSubformulaAt (_i : N) (φ : HybridFormula P N) (_j : N) (ψ : HybridFormula P N) : Prop :=
  IsQuasiSubformula φ ψ

/-- Unfolding characterization of `IsQuasiSubformulaAt`. -/
@[simp, grind =]
theorem isQuasiSubformulaAt_iff {i j : N} {φ ψ : HybridFormula P N} :
    IsQuasiSubformulaAt i φ j ψ ↔ IsQuasiSubformula φ ψ := Iff.rfl

/-- Every subformula of `ψ` is a quasi-subformula of `ψ`. -/
theorem IsSubformula.isQuasiSubformula {φ ψ : HybridFormula P N} (h : IsSubformula φ ψ) :
    IsQuasiSubformula φ ψ := Or.inl h

/-- Immediate subformula extraction under negation. -/
theorem IsSubformula.of_neg {φ ψ : HybridFormula P N} (h : IsSubformula φ.neg ψ) :
    IsSubformula φ ψ :=
  (isSubformula_neg_iff.mpr (Or.inr (isSubformula_self φ))).trans h

/-- Left conjunct extraction for `IsSubformula`. -/
theorem IsSubformula.and_left {φ₁ φ₂ ψ : HybridFormula P N} (h : IsSubformula (φ₁.and φ₂) ψ) :
    IsSubformula φ₁ ψ :=
  (isSubformula_and_iff.mpr (Or.inr (Or.inl (isSubformula_self φ₁)))).trans h

/-- Right conjunct extraction for `IsSubformula`. -/
theorem IsSubformula.and_right {φ₁ φ₂ ψ : HybridFormula P N} (h : IsSubformula (φ₁.and φ₂) ψ) :
    IsSubformula φ₂ ψ :=
  (isSubformula_and_iff.mpr (Or.inr (Or.inr (isSubformula_self φ₂)))).trans h

/-- Immediate subformula extraction under possibility `◇`. -/
theorem IsSubformula.of_dia {φ ψ : HybridFormula P N} (h : IsSubformula φ.dia ψ) :
    IsSubformula φ ψ :=
  (isSubformula_dia_iff.mpr (Or.inr (isSubformula_self φ))).trans h

/-- Immediate subformula extraction under satisfaction `@_i`. -/
theorem IsSubformula.of_at {i : N} {φ ψ : HybridFormula P N} (h : IsSubformula (.at i φ) ψ) :
    IsSubformula φ ψ :=
  (isSubformula_at_iff.mpr (Or.inr (isSubformula_self φ))).trans h

/-- Quasi-subformulas are closed downward under subformulas. -/
theorem IsQuasiSubformula.of_isSubformula {θ φ ψ : HybridFormula P N}
    (hsub : IsSubformula θ φ) (hq : IsQuasiSubformula φ ψ) : IsQuasiSubformula θ ψ := by
  rcases hq with hφ | ⟨χ, rfl, hχ⟩
  · exact Or.inl (hsub.trans hφ)
  · rcases isSubformula_neg_iff.mp hsub with rfl | hθχ
    · exact Or.inr ⟨χ, rfl, hχ⟩
    · exact Or.inl (hθχ.trans hχ)

/-- If `¬ φ` is a quasi-subformula of `ψ`, then `φ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.of_neg {φ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula φ.neg ψ) : IsQuasiSubformula φ ψ := by
  rcases hq with hneg | ⟨χ, heq, hχ⟩
  · exact Or.inl hneg.of_neg
  · cases neg_inj.mp heq; exact Or.inl hχ

/-- If `φ₁ ∧ φ₂` is a quasi-subformula of `ψ`, then `φ₁` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.and_left {φ₁ φ₂ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula (φ₁.and φ₂) ψ) : IsQuasiSubformula φ₁ ψ :=
  hq.of_isSubformula (isSubformula_and_iff.mpr (Or.inr (Or.inl (isSubformula_self φ₁))))

/-- Right conjunct extraction for `IsQuasiSubformula`. -/
theorem IsQuasiSubformula.and_right {φ₁ φ₂ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula (φ₁.and φ₂) ψ) : IsQuasiSubformula φ₂ ψ :=
  hq.of_isSubformula (isSubformula_and_iff.mpr (Or.inr (Or.inr (isSubformula_self φ₂))))

/-- If `¬(φ₁ ∧ φ₂)` is a quasi-subformula of `ψ`, then `¬ φ₁` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.neg_and_left {φ₁ φ₂ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula (φ₁.and φ₂).neg ψ) : IsQuasiSubformula φ₁.neg ψ := by
  have hand : IsSubformula (φ₁.and φ₂) ψ := by
    rcases hq.of_neg with h | ⟨χ, h, _⟩
    · exact h
    · cases h
  exact Or.inr ⟨φ₁, rfl, hand.and_left⟩

/-- If `¬(φ₁ ∧ φ₂)` is a quasi-subformula of `ψ`, then `¬ φ₂` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.neg_and_right {φ₁ φ₂ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula (φ₁.and φ₂).neg ψ) : IsQuasiSubformula φ₂.neg ψ := by
  have hand : IsSubformula (φ₁.and φ₂) ψ := by
    rcases hq.of_neg with h | ⟨χ, h, _⟩
    · exact h
    · cases h
  exact Or.inr ⟨φ₂, rfl, hand.and_right⟩

/-- If `◇ φ` is a quasi-subformula of `ψ`, then `φ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.of_dia {φ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula φ.dia ψ) : IsQuasiSubformula φ ψ :=
  hq.of_isSubformula (isSubformula_dia_iff.mpr (Or.inr (isSubformula_self φ)))

/-- If `¬ ◇ φ` is a quasi-subformula of `ψ`, then `¬ φ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.of_neg_dia {φ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula φ.dia.neg ψ) : IsQuasiSubformula φ.neg ψ := by
  have hdia : IsSubformula φ.dia ψ := by
    rcases hq.of_neg with h | ⟨χ, h, _⟩
    · exact h
    · cases h
  exact Or.inr ⟨φ, rfl, hdia.of_dia⟩

/-- If `@_i φ` is a quasi-subformula of `ψ`, then `φ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.of_at {i : N} {φ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula (.at i φ) ψ) : IsQuasiSubformula φ ψ :=
  hq.of_isSubformula (isSubformula_at_iff.mpr (Or.inr (isSubformula_self φ)))

/-- If `¬ @_i φ` is a quasi-subformula of `ψ`, then `¬ φ` is a quasi-subformula of `ψ`. -/
theorem IsQuasiSubformula.of_neg_at {i : N} {φ ψ : HybridFormula P N}
    (hq : IsQuasiSubformula (.neg (.at i φ)) ψ) : IsQuasiSubformula φ.neg ψ := by
  have hat : IsSubformula (.at i φ) ψ := by
    rcases hq.of_neg with h | ⟨χ, h, _⟩
    · exact h
    · cases h
  exact Or.inr ⟨φ, rfl, hat.of_at⟩

/-- Finite set of all quasi-subformulas of `ψ`. -/
def quasiSubformulas [DecidableEq P] [DecidableEq N] (ψ : HybridFormula P N) :
    Finset (HybridFormula P N) :=
  ψ.subformulas ∪ ψ.subformulas.image HybridFormula.neg

/-- Membership in `ψ.quasiSubformulas` characterizes `IsQuasiSubformula φ ψ`. -/
@[simp, grind =]
theorem mem_quasiSubformulas_iff [DecidableEq P] [DecidableEq N]
    {φ ψ : HybridFormula P N} : φ ∈ ψ.quasiSubformulas ↔ IsQuasiSubformula φ ψ := by
  simp only [quasiSubformulas, Finset.mem_union, Finset.mem_image, mem_subformulas_iff,
    IsQuasiSubformula]
  exact or_congr_right ⟨fun ⟨χ, hχ, heq⟩ ↦ ⟨χ, heq.symm, hχ⟩, fun ⟨χ, heq, hχ⟩ ↦ ⟨χ, hχ, heq.symm⟩⟩

/-- Cardinality of `ψ.quasiSubformulas` is at most twice `ψ.subformulas.card`. -/
theorem card_quasiSubformulas_le [DecidableEq P] [DecidableEq N] (ψ : HybridFormula P N) :
    ψ.quasiSubformulas.card ≤ 2 * ψ.subformulas.card := by
  calc
    ψ.quasiSubformulas.card ≤ ψ.subformulas.card + (ψ.subformulas.image HybridFormula.neg).card :=
      Finset.card_union_le _ _
    _ ≤ ψ.subformulas.card + ψ.subformulas.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * ψ.subformulas.card := by omega

/-- Existence of a nominal not occurring in a formula `φ` when `N` is infinite. -/
theorem exists_fresh_nominal_formula [Infinite N] (φ : HybridFormula P N) :
    ∃ i : N, ¬ OccursIn i φ := by
  classical
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset φ.nominals
  exact ⟨i, fun h ↦ hi (mem_nominals_iff.mpr h)⟩

/-- Embedding of unimodal formulas `ModalFormula P` (`PaperLib.Logic.Modal.Defs`) into hybrid
formulas `HybridFormula P N`, using `@_{i₀} i₀` for $\top$. -/
def ofModalFormula (i₀ : N) : ModalFormula P → HybridFormula P N
  | .var p => .var p
  | .top => .at i₀ (.nom i₀)
  | .bot => (HybridFormula.at i₀ (.nom i₀)).neg
  | .and φ ψ => (ofModalFormula i₀ φ).and (ofModalFormula i₀ ψ)
  | .or φ ψ => (ofModalFormula i₀ φ).or (ofModalFormula i₀ ψ)
  | .neg φ => (ofModalFormula i₀ φ).neg
  | .box φ => (ofModalFormula i₀ φ).box
  | .dia φ => (ofModalFormula i₀ φ).dia

@[simp, grind =]
theorem ofModalFormula_var (i₀ : N) (p : P) :
    ofModalFormula i₀ (ModalFormula.var p) = .var p := rfl

@[simp, grind =]
theorem ofModalFormula_neg (i₀ : N) (φ : ModalFormula P) :
    ofModalFormula i₀ φ.neg = (ofModalFormula i₀ φ).neg := rfl

@[simp, grind =]
theorem ofModalFormula_and (i₀ : N) (φ ψ : ModalFormula P) :
    ofModalFormula i₀ (φ.and ψ) = (ofModalFormula i₀ φ).and (ofModalFormula i₀ ψ) := rfl

@[simp, grind =]
theorem ofModalFormula_dia (i₀ : N) (φ : ModalFormula P) :
    ofModalFormula i₀ φ.dia = (ofModalFormula i₀ φ).dia := rfl

@[simp, grind =]
theorem ofModalFormula_box (i₀ : N) (φ : ModalFormula P) :
    ofModalFormula i₀ φ.box = (ofModalFormula i₀ φ).box := rfl

/-- Nesting depth of modal possibility operators $\diamondsuit$ in a hybrid formula. -/
def diaDepth : HybridFormula P N → ℕ
  | .var _ => 0
  | .nom _ => 0
  | .neg φ => φ.diaDepth
  | .and φ ψ => max φ.diaDepth ψ.diaDepth
  | .dia φ => φ.diaDepth + 1
  | .at _ φ => φ.diaDepth

@[simp, grind =] theorem diaDepth_var (p : P) : (var (N := N) p).diaDepth = 0 := rfl
@[simp, grind =] theorem diaDepth_nom (i : N) : (nom (P := P) i).diaDepth = 0 := rfl
@[simp, grind =] theorem diaDepth_neg (φ : HybridFormula P N) : φ.neg.diaDepth = φ.diaDepth := rfl
@[simp, grind =] theorem diaDepth_and (φ ψ : HybridFormula P N) :
    (φ.and ψ).diaDepth = max φ.diaDepth ψ.diaDepth := rfl
@[simp, grind =] theorem diaDepth_dia (φ : HybridFormula P N) :
    φ.dia.diaDepth = φ.diaDepth + 1 := rfl
@[simp, grind =] theorem diaDepth_at (i : N) (φ : HybridFormula P N) :
    (HybridFormula.at i φ).diaDepth = φ.diaDepth := rfl

/-- Subformulas have at most the modal `◇`-depth of the ambient formula. -/
theorem IsSubformula.diaDepth_le {ψ φ : HybridFormula P N} (h : IsSubformula ψ φ) :
    ψ.diaDepth ≤ φ.diaDepth := by
  induction φ with
  | var p => rw [isSubformula_var_iff] at h; rw [h]
  | nom i => rw [isSubformula_nom_iff] at h; rw [h]
  | neg χ ih =>
    rcases isSubformula_neg_iff.mp h with rfl | h'
    · exact le_rfl
    · exact ih h'
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases isSubformula_and_iff.mp h with rfl | h₁ | h₂
    · exact le_rfl
    · exact (ih₁ h₁).trans (Nat.le_max_left _ _)
    · exact (ih₂ h₂).trans (Nat.le_max_right _ _)
  | dia χ ih =>
    rcases isSubformula_dia_iff.mp h with rfl | h'
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih h')
  | «at» i χ ih =>
    rcases isSubformula_at_iff.mp h with rfl | h'
    · exact le_rfl
    · exact ih h'

/-- Quasi-subformulas have at most the modal `◇`-depth of the ambient formula. -/
theorem IsQuasiSubformula.diaDepth_le {ψ φ : HybridFormula P N} (h : IsQuasiSubformula ψ φ) :
    ψ.diaDepth ≤ φ.diaDepth := by
  rcases h with hsub | ⟨χ, rfl, hχ⟩
  · exact hsub.diaDepth_le
  · exact hχ.diaDepth_le

@[simp, grind =]
theorem ofModalFormula_top (i₀ : N) :
    ofModalFormula (P := P) i₀ ModalFormula.top = .at i₀ (.nom i₀) := rfl

@[simp, grind =]
theorem ofModalFormula_bot (i₀ : N) :
    ofModalFormula (P := P) i₀ ModalFormula.bot = (HybridFormula.at i₀ (.nom i₀)).neg := rfl

@[simp, grind =]
theorem ofModalFormula_or (i₀ : N) (φ ψ : ModalFormula P) :
    ofModalFormula i₀ (φ.or ψ) = (ofModalFormula i₀ φ).or (ofModalFormula i₀ ψ) := rfl

end SubformulasAndNominals

end HybridFormula

end Papers.arxiv_2405_09162
