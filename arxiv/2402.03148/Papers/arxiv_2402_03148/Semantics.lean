module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

/-!
# Deontic STIT Syntax and Semantics (`DS_n^k`)

Formalizes Section 2 (Logical Preliminaries) of Lyon and van Berkel,
"Proof Theory and Decision Procedures for Deontic STIT Logics" (`arXiv:2402.03148v2`).

## Main declarations
- `Papers.arxiv_2402_03148.Formula`: Negation-normal-form multi-agent deontic STIT language.
- `Papers.arxiv_2402_03148.DSFrame`, `DSModel`: Relational `DS_n^k`-frames and models.
- `Papers.arxiv_2402_03148.Satisfies`, `DSValid`: Kripke-style satisfaction and validity.
- `Papers.arxiv_2402_03148.cyclingExampleModel`: Cycling model of `fig:model-example`.

## Source correspondence
- `logical-preliminaries.tex` (`def:language`, `def:frames-models`, `def:semantics`,
  `fig:model-example`).

## Formalization Notes
- `def:language` writes `Ag := {0, 1, ..., n}` (`n + 1` labels), while `(C2)`,
  `thm:gtdsnk-properties`, and Section 5 use `|Ag| = n`. We use `Fin n` matching `|Ag| = n`.
- `fig:model-example` caption writes `R_{[y]}` and `I_{\otimes_y}` in one tuple instead of `k`.
-/

namespace Papers.arxiv_2402_03148

public section

/-- The negation-normal-form language `L_n` for `n` agents indexed by `Fin n`
and propositional variables indexed by `ℕ`. -/
inductive Formula (n : ℕ) : Type
  | var (p : ℕ) : Formula n
  | nvar (p : ℕ) : Formula n
  | or (φ ψ : Formula n) : Formula n
  | and (φ ψ : Formula n) : Formula n
  | box (φ : Formula n) : Formula n
  | dia (φ : Formula n) : Formula n
  | agBox (i : Fin n) (φ : Formula n) : Formula n
  | agDia (i : Fin n) (φ : Formula n) : Formula n
  | ought (i : Fin n) (φ : Formula n) : Formula n
  | perm (i : Fin n) (φ : Formula n) : Formula n
  deriving DecidableEq, Repr

namespace Formula

/-- NNF negation involution `~φ` swapping dual connectives and literals. -/
def neg {n : ℕ} : Formula n → Formula n
  | .var p => .nvar p
  | .nvar p => .var p
  | .or φ ψ => .and φ.neg ψ.neg
  | .and φ ψ => .or φ.neg ψ.neg
  | .box φ => .dia φ.neg
  | .dia φ => .box φ.neg
  | .agBox i φ => .agDia i φ.neg
  | .agDia i φ => .agBox i φ.neg
  | .ought i φ => .perm i φ.neg
  | .perm i φ => .ought i φ.neg

/-- Defined material implication `φ → ψ := ~φ ∨ ψ`. -/
def imp {n : ℕ} (φ ψ : Formula n) : Formula n := .or φ.neg ψ

/-- Defined biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff {n : ℕ} (φ ψ : Formula n) : Formula n := .and (φ.imp ψ) (ψ.imp φ)

/-- Defined truth constant `⊤ := p₀ ∨ ¬p₀`. -/
def top (n : ℕ) : Formula n := .or (.var 0) (.nvar 0)

/-- Defined falsum constant `⊥ := p₀ ∧ ¬p₀`. -/
def bot (n : ℕ) : Formula n := .and (.var 0) (.nvar 0)

/-- Number of connective/literal symbols (formula complexity). -/
def complexity {n : ℕ} : Formula n → ℕ
  | .var _ => 1
  | .nvar _ => 1
  | .or φ ψ => φ.complexity + ψ.complexity + 1
  | .and φ ψ => φ.complexity + ψ.complexity + 1
  | .box φ => φ.complexity + 1
  | .dia φ => φ.complexity + 1
  | .agBox _ φ => φ.complexity + 1
  | .agDia _ φ => φ.complexity + 1
  | .ought _ φ => φ.complexity + 1
  | .perm _ φ => φ.complexity + 1

/-- Finite set of subformulae `sufo(φ)` of a formula `φ`. -/
def subformulas {n : ℕ} : Formula n → Finset (Formula n)
  | φ@(.var _) => {φ}
  | φ@(.nvar _) => {φ}
  | φ@(.or ψ χ) => insert φ (ψ.subformulas ∪ χ.subformulas)
  | φ@(.and ψ χ) => insert φ (ψ.subformulas ∪ χ.subformulas)
  | φ@(.box ψ) => insert φ ψ.subformulas
  | φ@(.dia ψ) => insert φ ψ.subformulas
  | φ@(.agBox _ ψ) => insert φ ψ.subformulas
  | φ@(.agDia _ ψ) => insert φ ψ.subformulas
  | φ@(.ought _ ψ) => insert φ ψ.subformulas
  | φ@(.perm _ ψ) => insert φ ψ.subformulas

@[simp] theorem neg_var {n : ℕ} (p : ℕ) : (var p : Formula n).neg = .nvar p := by rfl
@[simp] theorem neg_nvar {n : ℕ} (p : ℕ) : (nvar p : Formula n).neg = .var p := by rfl
@[simp] theorem neg_or {n : ℕ} (φ ψ : Formula n) : (or φ ψ).neg = .and φ.neg ψ.neg := by rfl
@[simp] theorem neg_and {n : ℕ} (φ ψ : Formula n) : (and φ ψ).neg = .or φ.neg ψ.neg := by rfl
@[simp] theorem neg_box {n : ℕ} (φ : Formula n) : (box φ).neg = .dia φ.neg := by rfl
@[simp] theorem neg_dia {n : ℕ} (φ : Formula n) : (dia φ).neg = .box φ.neg := by rfl
@[simp] theorem neg_agBox {n : ℕ} (i : Fin n) (φ : Formula n) :
    (agBox i φ).neg = .agDia i φ.neg := by rfl
@[simp] theorem neg_agDia {n : ℕ} (i : Fin n) (φ : Formula n) :
    (agDia i φ).neg = .agBox i φ.neg := by rfl
@[simp] theorem neg_ought {n : ℕ} (i : Fin n) (φ : Formula n) :
    (ought i φ).neg = .perm i φ.neg := by rfl
@[simp] theorem neg_perm {n : ℕ} (i : Fin n) (φ : Formula n) :
    (perm i φ).neg = .ought i φ.neg := by rfl

theorem imp_def {n : ℕ} (φ ψ : Formula n) : φ.imp ψ = .or φ.neg ψ := by rfl
theorem iff_def {n : ℕ} (φ ψ : Formula n) : φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) := by rfl
theorem top_def (n : ℕ) : top n = .or (.var 0) (.nvar 0) := by rfl
theorem bot_def (n : ℕ) : bot n = .and (.var 0) (.nvar 0) := by rfl

@[simp] theorem complexity_var {n : ℕ} (p : ℕ) : (var p : Formula n).complexity = 1 := by rfl
@[simp] theorem complexity_nvar {n : ℕ} (p : ℕ) : (nvar p : Formula n).complexity = 1 := by rfl
@[simp] theorem complexity_or {n : ℕ} (φ ψ : Formula n) :
    (or φ ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
@[simp] theorem complexity_and {n : ℕ} (φ ψ : Formula n) :
    (and φ ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
@[simp] theorem complexity_box {n : ℕ} (φ : Formula n) :
    (box φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem complexity_dia {n : ℕ} (φ : Formula n) :
    (dia φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem complexity_agBox {n : ℕ} (i : Fin n) (φ : Formula n) :
    (agBox i φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem complexity_agDia {n : ℕ} (i : Fin n) (φ : Formula n) :
    (agDia i φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem complexity_ought {n : ℕ} (i : Fin n) (φ : Formula n) :
    (ought i φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem complexity_perm {n : ℕ} (i : Fin n) (φ : Formula n) :
    (perm i φ).complexity = φ.complexity + 1 := by rfl

@[simp]
theorem neg_neg {n : ℕ} (φ : Formula n) : φ.neg.neg = φ := by
  induction φ <;> simp [*]

@[simp]
theorem complexity_neg {n : ℕ} (φ : Formula n) : φ.neg.complexity = φ.complexity := by
  induction φ <;> simp [*]

@[simp]
theorem complexity_pos {n : ℕ} (φ : Formula n) : 0 < φ.complexity := by
  cases φ <;> simp

@[simp] theorem subformulas_var {n : ℕ} (p : ℕ) :
    (var p : Formula n).subformulas = {.var p} := by rfl
@[simp] theorem subformulas_nvar {n : ℕ} (p : ℕ) :
    (nvar p : Formula n).subformulas = {.nvar p} := by rfl
@[simp] theorem subformulas_or {n : ℕ} (φ ψ : Formula n) :
    (or φ ψ).subformulas = insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp] theorem subformulas_and {n : ℕ} (φ ψ : Formula n) :
    (and φ ψ).subformulas = insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
@[simp] theorem subformulas_box {n : ℕ} (φ : Formula n) :
    (box φ).subformulas = insert (.box φ) φ.subformulas := by rfl
@[simp] theorem subformulas_dia {n : ℕ} (φ : Formula n) :
    (dia φ).subformulas = insert (.dia φ) φ.subformulas := by rfl
@[simp] theorem subformulas_agBox {n : ℕ} (i : Fin n) (φ : Formula n) :
    (agBox i φ).subformulas = insert (.agBox i φ) φ.subformulas := by rfl
@[simp] theorem subformulas_agDia {n : ℕ} (i : Fin n) (φ : Formula n) :
    (agDia i φ).subformulas = insert (.agDia i φ) φ.subformulas := by rfl
@[simp] theorem subformulas_ought {n : ℕ} (i : Fin n) (φ : Formula n) :
    (ought i φ).subformulas = insert (.ought i φ) φ.subformulas := by rfl
@[simp] theorem subformulas_perm {n : ℕ} (i : Fin n) (φ : Formula n) :
    (perm i φ).subformulas = insert (.perm i φ) φ.subformulas := by rfl

@[simp]
theorem mem_subformulas_self {n : ℕ} (φ : Formula n) : φ ∈ φ.subformulas := by
  cases φ <;> simp

theorem subformulas_sub {n : ℕ} {φ ψ : Formula n} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | var _ | nvar _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.refl _
    · exact (ih₁ h₁).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h₂).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box φ₁ ih | dia φ₁ ih | agBox _ φ₁ ih | agDia _ φ₁ ih | ought _ φ₁ ih | perm _ φ₁ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h₁
    · exact Finset.Subset.refl _
    · exact (ih h₁).trans (Finset.subset_insert _ _)

end Formula

/-- A `DS_n^k`-frame over a nonempty set of worlds `W`, with choice equivalence relations `rel i`
(`C1`), independence of agents (`C2`), `k`-bounded choice when `k > 0` (`C3`), and non-empty
deontic ideality sets `ideal i` (`D1`–`D2`) closed under choice cells (`D3`). -/
structure DSFrame (W : Type*) (n k : ℕ) where
  nonempty : Nonempty W
  /-- Agent choice equivalence relations `R_{[i]}` on `W`. -/
  rel : Fin n → SetRel W W
  /-- Deontic ideality sets `I_{⊗_i}` of optimal worlds for each agent `i`. -/
  ideal : Fin n → Set W
  c1 : ∀ i : Fin n, Equivalence (fun x y ↦ (x, y) ∈ rel i)
  c2 : ∀ u : Fin n → W, ∃ v : W, ∀ i : Fin n, (u i, v) ∈ rel i
  c3 : 0 < k → ∀ (i : Fin n) (w : Fin (k + 1) → W),
    ∃ m j : Fin (k + 1), m < j ∧ (w m, w j) ∈ rel i
  d2 : ∀ i : Fin n, (ideal i).Nonempty
  d3 : ∀ (i : Fin n) {w v : W}, w ∈ ideal i → (w, v) ∈ rel i → v ∈ ideal i

/-- A `DS_n^k`-model pairs a `DS_n^k`-frame with a propositional valuation `val : ℕ → Set W`. -/
structure DSModel (W : Type*) (n k : ℕ) where
  /-- Underlying `DS_n^k`-frame. -/
  frame : DSFrame W n k
  /-- Propositional valuation mapping variables `ℕ` to sets of worlds. -/
  val : ℕ → Set W

/-- Satisfaction `M, w ⊩ φ` of a formula `φ : Formula n` at world `w` of a `DS_n^k`-model `M`. -/
def Satisfies {W : Type*} {n k : ℕ} (M : DSModel W n k) : W → Formula n → Prop
  | w, .var p => w ∈ M.val p
  | w, .nvar p => w ∉ M.val p
  | w, .or φ ψ => Satisfies M w φ ∨ Satisfies M w ψ
  | w, .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | _, .box φ => ∀ u : W, Satisfies M u φ
  | _, .dia φ => ∃ u : W, Satisfies M u φ
  | w, .agBox i φ => ∀ u : W, (w, u) ∈ M.frame.rel i → Satisfies M u φ
  | w, .agDia i φ => ∃ u : W, (w, u) ∈ M.frame.rel i ∧ Satisfies M u φ
  | _, .ought i φ => ∀ u : W, u ∈ M.frame.ideal i → Satisfies M u φ
  | _, .perm i φ => ∃ u : W, u ∈ M.frame.ideal i ∧ Satisfies M u φ

@[simp] theorem satisfies_var {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (p : ℕ) :
    Satisfies M w (.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp] theorem satisfies_nvar {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (p : ℕ) :
    Satisfies M w (.nvar p) ↔ w ∉ M.val p := Iff.rfl

@[simp] theorem satisfies_or {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W)
    (φ ψ : Formula n) :
    Satisfies M w (.or φ ψ) ↔ Satisfies M w φ ∨ Satisfies M w ψ := Iff.rfl

@[simp] theorem satisfies_and {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W)
    (φ ψ : Formula n) :
    Satisfies M w (.and φ ψ) ↔ Satisfies M w φ ∧ Satisfies M w ψ := Iff.rfl

@[simp] theorem satisfies_box {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (φ : Formula n) :
    Satisfies M w (.box φ) ↔ ∀ u : W, Satisfies M u φ := Iff.rfl

@[simp] theorem satisfies_dia {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (φ : Formula n) :
    Satisfies M w (.dia φ) ↔ ∃ u : W, Satisfies M u φ := Iff.rfl

@[simp] theorem satisfies_agBox {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (i : Fin n)
    (φ : Formula n) :
    Satisfies M w (.agBox i φ) ↔ ∀ u : W, (w, u) ∈ M.frame.rel i → Satisfies M u φ :=
  Iff.rfl

@[simp] theorem satisfies_agDia {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (i : Fin n)
    (φ : Formula n) :
    Satisfies M w (.agDia i φ) ↔ ∃ u : W, (w, u) ∈ M.frame.rel i ∧ Satisfies M u φ :=
  Iff.rfl

@[simp] theorem satisfies_ought {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (i : Fin n)
    (φ : Formula n) :
    Satisfies M w (.ought i φ) ↔ ∀ u : W, u ∈ M.frame.ideal i → Satisfies M u φ :=
  Iff.rfl

@[simp] theorem satisfies_perm {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (i : Fin n)
    (φ : Formula n) :
    Satisfies M w (.perm i φ) ↔ ∃ u : W, u ∈ M.frame.ideal i ∧ Satisfies M u φ :=
  Iff.rfl

/-- Negation lemma: `M, w ⊩ ~φ ↔ ¬ (M, w ⊩ φ)`. -/
theorem satisfies_neg {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) (φ : Formula n) :
    Satisfies M w φ.neg ↔ ¬ Satisfies M w φ := by
  induction φ generalizing w with
  | var p => simp [Formula.neg]
  | nvar p => simp [Formula.neg]
  | or φ ψ ih₁ ih₂ => simp [Formula.neg, ih₁, ih₂, not_or]
  | and φ ψ ih₁ ih₂ =>
    simp only [Formula.neg, satisfies_or, satisfies_and, ih₁, ih₂]
    exact not_and_or.symm
  | box φ ih => simp [Formula.neg, ih]
  | dia φ ih => simp [Formula.neg, ih]
  | agBox i φ ih => simp [Formula.neg, ih]
  | agDia i φ ih => simp [Formula.neg, ih]
  | ought i φ ih => simp [Formula.neg, ih]
  | perm i φ ih => simp [Formula.neg, ih]

@[simp] theorem satisfies_imp {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W)
    (φ ψ : Formula n) :
    Satisfies M w (φ.imp ψ) ↔ (Satisfies M w φ → Satisfies M w ψ) := by
  simp [Formula.imp, satisfies_neg, imp_iff_not_or]

@[simp] theorem satisfies_top {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) :
    Satisfies M w (.top n) := by
  simp [Formula.top, em]

@[simp] theorem not_satisfies_bot {W : Type*} {n k : ℕ} (M : DSModel W n k) (w : W) :
    ¬ Satisfies M w (.bot n) := by
  simp [Formula.bot]

/-- A formula `φ : Formula n` is `DS_n^k`-valid at universe `u` if it holds at every world
of every `DS_n^k`-model whose world carrier lives in `Type u`. -/
def DSValid.{u} (n k : ℕ) (φ : Formula n) : Prop :=
  ∀ (W : Type u) (M : DSModel W n k) (w : W), Satisfies M w φ

theorem dsValid_iff.{u} {n k : ℕ} {φ : Formula n} :
    DSValid.{u} n k φ ↔ ∀ (W : Type u) (M : DSModel W n k) (w : W), Satisfies M w φ := by
  rfl

/-- Lifting a `DSModel` along `ULift` preserves satisfaction. -/
private def DSModel.ulift.{u, v} {W : Type u} {n k : ℕ} (M : DSModel W n k) :
    DSModel (ULift.{v} W) n k where
  frame :=
    { nonempty := ⟨⟨M.frame.nonempty.some⟩⟩
      rel := fun i ↦ {p | (p.1.down, p.2.down) ∈ M.frame.rel i}
      ideal := fun i ↦ {x | x.down ∈ M.frame.ideal i}
      c1 := fun i ↦
        ⟨fun x ↦ (M.frame.c1 i).refl x.down,
         fun h ↦ (M.frame.c1 i).symm h,
         fun h₁ h₂ ↦ (M.frame.c1 i).trans h₁ h₂⟩
      c2 := fun u ↦
        let ⟨v, hv⟩ := M.frame.c2 (fun i ↦ (u i).down)
        ⟨⟨v⟩, hv⟩
      c3 := fun hk i w ↦
        let ⟨m, j, hlt, hij⟩ := M.frame.c3 hk i (fun r ↦ (w r).down)
        ⟨m, j, hlt, hij⟩
      d2 := fun i ↦
        let ⟨x, hx⟩ := M.frame.d2 i
        ⟨⟨x⟩, hx⟩
      d3 := fun i {_ _} h₁ h₂ ↦ M.frame.d3 i h₁ h₂ }
  val p := {x | x.down ∈ M.val p}

private theorem satisfies_ulift.{u, v} {W : Type u} {n k : ℕ} (M : DSModel W n k) (w : W)
    (φ : Formula n) : Satisfies (DSModel.ulift.{u, v} M) ⟨w⟩ φ ↔ Satisfies M w φ := by
  induction φ generalizing w with
  | var p => rfl
  | nvar p => rfl
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | box φ ih =>
    simp only [satisfies_box]
    constructor
    · intro h u; exact (ih u).mp (h ⟨u⟩)
    · intro h ⟨u⟩; exact (ih u).mpr (h u)
  | dia φ ih =>
    simp only [satisfies_dia]
    constructor
    · rintro ⟨⟨u⟩, hu⟩; exact ⟨u, (ih u).mp hu⟩
    · rintro ⟨u, hu⟩; exact ⟨⟨u⟩, (ih u).mpr hu⟩
  | agBox i φ ih =>
    simp only [satisfies_agBox]
    constructor
    · intro h u hwu; exact (ih u).mp (h ⟨u⟩ hwu)
    · intro h ⟨u⟩ hwu; exact (ih u).mpr (h u hwu)
  | agDia i φ ih =>
    simp only [satisfies_agDia]
    constructor
    · rintro ⟨⟨u⟩, hwu, hu⟩; exact ⟨u, hwu, (ih u).mp hu⟩
    · rintro ⟨u, hwu, hu⟩; exact ⟨⟨u⟩, hwu, (ih u).mpr hu⟩
  | ought i φ ih =>
    simp only [satisfies_ought]
    constructor
    · intro h u hu; exact (ih u).mp (h ⟨u⟩ hu)
    · intro h ⟨u⟩ hu; exact (ih u).mpr (h u hu)
  | perm i φ ih =>
    simp only [satisfies_perm]
    constructor
    · rintro ⟨⟨u⟩, hu, hsat⟩; exact ⟨u, hu, (ih u).mp hsat⟩
    · rintro ⟨u, hu, hsat⟩; exact ⟨⟨u⟩, hu, (ih u).mpr hsat⟩

/-- Lowering a `DSModel` back via `DSValid.{0}`: validity in universe `u` implies validity
in universe `0`, and `DSValid.{0}` suffices for finite-countermodel refutation. -/
theorem dsValid_zero_of_dsValid.{u} {n k : ℕ} {φ : Formula n}
    (h : DSValid.{u} n k φ) : DSValid.{0} n k φ := by
  intro W M w
  exact (satisfies_ulift.{0, u} M w φ).mp (h (ULift.{u} W) (DSModel.ulift.{0, u} M) ⟨w⟩)

section CyclingExample

/-- The four-world `DS_2^0`-frame from `fig:model-example` (`logical-preliminaries.tex:152-231`):
worlds `w₁ = 0, w₂ = 1, w₃ = 2, w₄ = 3`; Jade (`0`) has choice cells `{0, 2}` and `{1, 3}`,
Kai (`1`) has choice cells `{0, 1}` and `{2, 3}`, and obligatory worlds `{0, 2}` / `{0, 1}`. -/
def cyclingExampleFrame : DSFrame (Fin 4) 2 0 where
  nonempty := ⟨0⟩
  rel i := {p : Fin 4 × Fin 4 |
    if i = 0 then p.1.val % 2 = p.2.val % 2 else p.1.val / 2 = p.2.val / 2}
  ideal i := {w : Fin 4 | if i = 0 then w.val % 2 = 0 else w.val / 2 = 0}
  c1 i := by
    by_cases hi : i = 0
    · refine ⟨fun x ↦ by simp [hi], fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
      · simp_all
      · simp_all
    · refine ⟨fun x ↦ by simp [hi], fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
      · simp_all
      · simp_all
  c2 u := by
    have h0 : (u 0).val < 4 := (u 0).isLt
    have h1 : (u 1).val < 4 := (u 1).isLt
    refine ⟨⟨(u 0).val % 2 + 2 * ((u 1).val / 2), by omega⟩, ?_⟩
    intro i
    rcases i with ⟨_ | _ | _, hi⟩
    · simp
    · simp [Fin.ext_iff]; omega
    · omega
  c3 hk := by cases hk
  d2 i := by
    by_cases hi : i = 0
    · exact ⟨0, by simp [hi]⟩
    · exact ⟨0, by simp [hi]⟩
  d3 i := by
    intro w v hw hrel
    by_cases hi : i = 0
    · simp_all
    · simp_all; omega

/-- Valuation for `fig:model-example`: `0 ↦ left_jade`, `1 ↦ right_jade`, `2 ↦ left_kai`,
`3 ↦ right_kai`, `4 ↦ coll`. -/
def cyclingExampleModel : DSModel (Fin 4) 2 0 where
  frame := cyclingExampleFrame
  val
    | 0 => {w : Fin 4 | w.val = 0 ∨ w.val = 2}
    | 1 => {w : Fin 4 | w.val = 1 ∨ w.val = 3}
    | 2 => {w : Fin 4 | w.val = 0 ∨ w.val = 1}
    | 3 => {w : Fin 4 | w.val = 2 ∨ w.val = 3}
    | 4 => {w : Fin 4 | w.val = 1 ∨ w.val = 2}
    | _ => ∅

/-- In `cyclingExampleModel`, avoiding collision holds at `w₁ = 0` and `w₄ = 3`, and
`□(¬coll → ((right_jade ∧ right_kai) ∨ (left_jade ∧ left_kai)))` holds globally. -/
theorem cyclingExample_collision_spec (w : Fin 4) :
    Satisfies cyclingExampleModel w
      (.box ((Formula.nvar 4).imp (.or (.and (.var 1) (.var 3)) (.and (.var 0) (.var 2))))) := by
  intro ⟨u, hu⟩
  simp [cyclingExampleModel]
  omega

/-- In `cyclingExampleModel`, Jade (`0`) ought to cycle left (`⊗₀ left_jade`) and Kai (`1`)
ought to cycle left (`⊗₁ left_kai`), and their obligations jointly prevent collision. -/
theorem cyclingExample_joint_obligations (w : Fin 4) :
    Satisfies cyclingExampleModel w (.ought 0 (.var 0)) ∧
    Satisfies cyclingExampleModel w (.ought 1 (.var 2)) := by
  constructor
  · intro ⟨u, hu⟩ hmem
    simp [cyclingExampleModel, cyclingExampleFrame] at hmem ⊢
    omega
  · intro ⟨u, hu⟩ hmem
    simp [cyclingExampleModel, cyclingExampleFrame] at hmem ⊢
    omega

end CyclingExample

end

end Papers.arxiv_2402_03148
