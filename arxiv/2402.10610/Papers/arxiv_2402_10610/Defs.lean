module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Eisenhofer, Michael Rawson, Laura
   Kovács, "Spanning Matrices via Satisfiability Solving", arXiv:2402.10610,
   https://arxiv.org/abs/2402.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# Core Definitions: First-Order Clausal Syntax, Matrices, Connections, and Semantics

This module establishes the foundational definitions of Section 2 ("Preliminaries",
`main.tex:104-263`) of Eisenhofer, Rawson, and Kovács, *Spanning Matrices via Satisfiability
Solving* (`arXiv:2402.10610`), built directly on Mathlib's `FirstOrder.Language`,
`FirstOrder.Language.Term`, and `FirstOrder.Language.Structure`.

## Main definitions

* `Papers.arxiv_2402_10610.Atom`, `Literal`, `Clause`: relational atomic formulas, signed
  literals, duals, substitutions, and clauses over `FirstOrder.Language.Term`.
* `Papers.arxiv_2402_10610.FOProblem`: a finite clausal CNF input problem with designated
  start clauses.
* `Papers.arxiv_2402_10610.ClauseInst`, `CopyVar`, `LitOcc`, `ClauseMatrix`: explicitly
  amplified renamed-apart clause copies, literal occurrences, and matrices.
* `Papers.arxiv_2402_10610.MatrixPath`, `IsClosedPath`, `IsOpenPath`, `IsSpanning`,
  `HasSpanningConnections`, `IsMinimalSpanning`, `IsFullyConnected`: paths through a matrix,
  spanning sets of connections, minimality, and full connectivity.
* `Papers.arxiv_2402_10610.StartAppropriate`: standing start-clause completeness condition
  (Section 2.2, `main.tex:163`).
* `Papers.arxiv_2402_10610.FOProblem.Satisfiable`: first-order clausal satisfiability over
  `FirstOrder.Language.Structure`.

## Main results

* `Papers.arxiv_2402_10610.exists_minimalSpanning_subset`: every matrix with a spanning set of
  connections contains a minimal spanning submatrix.
* `Papers.arxiv_2402_10610.hasSpanningConnections_unsat_firstOrder`: existence of a spanning
  matrix refutes first-order satisfiability of the input clause set.
* `Papers.arxiv_2402_10610.startAppropriate_of_nonStart_satisfiable`: any start-clause
  selection whose complement is first-order satisfiable is start-appropriate.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

universe u v w w'

/-! ### Relational atoms, literals, and clauses -/

/-- A relational atomic formula `R(t₁, …, tₙ)` in a first-order language `L` over variables `α`. -/
structure Atom (L : Language.{u, v}) (α : Type w) : Type (max u v w) where
  /-- Arity of the relation symbol. -/
  arity : ℕ
  /-- Relation symbol of arity `arity`. -/
  rel : L.Relations arity
  /-- Argument tuple of first-order terms. -/
  args : Fin arity → L.Term α

namespace Atom

variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type*}

/-- Equality of atoms is decidable whenever variables, function symbols, and relation symbols have
decidable equality. -/
instance instDecidableEq [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] : DecidableEq (Atom L α) := fun a b ↦ by
  cases a with
  | mk n₁ r₁ ts₁ =>
    cases b with
    | mk n₂ r₂ ts₂ =>
      by_cases hn : n₁ = n₂
      · subst hn
        exact decidable_of_iff (r₁ = r₂ ∧ ∀ i : Fin n₁, ts₁ i = ts₂ i) <| by
          simp [funext_iff]
      · exact .isFalse (by intro h; cases h; exact hn rfl)

/-- Relabel variables in an atomic formula. -/
def relabel (f : α → β) (a : Atom L α) : Atom L β where
  arity := a.arity
  rel := a.rel
  args i := (a.args i).relabel f

/-- Apply a term substitution to an atomic formula. -/
def subst (a : Atom L α) (σ : α → L.Term β) : Atom L β where
  arity := a.arity
  rel := a.rel
  args i := (a.args i).subst σ

@[simp]
theorem relabel_arity (f : α → β) (a : Atom L α) : (a.relabel f).arity = a.arity := by
  simp [relabel]

@[simp]
theorem relabel_mk (f : α → β) {n : ℕ} (r : L.Relations n) (ts : Fin n → L.Term α) :
    (Atom.mk n r ts).relabel f = Atom.mk n r (fun i ↦ (ts i).relabel f) := by
  simp [relabel]

@[simp]
theorem subst_arity (a : Atom L α) (σ : α → L.Term β) : (a.subst σ).arity = a.arity := by
  simp [subst]

@[simp]
theorem subst_mk {n : ℕ} (r : L.Relations n) (ts : Fin n → L.Term α) (σ : α → L.Term β) :
    (Atom.mk n r ts).subst σ = Atom.mk n r (fun i ↦ (ts i).subst σ) := by
  simp [subst]

@[simp]
theorem relabel_id (a : Atom L α) : a.relabel id = a := by
  cases a
  simp [relabel]

@[simp]
theorem relabel_relabel (f : α → β) (g : β → γ) (a : Atom L α) :
    (a.relabel f).relabel g = a.relabel (g ∘ f) := by
  cases a
  simp [relabel]

@[simp]
theorem subst_relabel (a : Atom L α) (f : α → β) (σ : β → L.Term γ) :
    (a.relabel f).subst σ = a.subst (σ ∘ f) := by
  cases a with
  | mk n r ts =>
    simp only [relabel, subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    induction ts i with
    | var x => rfl
    | func g us ih => simp [Term.relabel, Term.subst, ih]

@[simp]
theorem subst_subst (a : Atom L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (a.subst σ).subst τ = a.subst (fun x ↦ (σ x).subst τ) := by
  cases a with
  | mk n r ts =>
    simp only [subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    induction ts i with
    | var x => rfl
    | func g us ih => simp [Term.subst, ih]

/-- First-order satisfaction of an atomic formula in an `L`-structure `M` under valuation `v`. -/
def Realize {M : Type*} [L.Structure M] (v : α → M) (a : Atom L α) : Prop :=
  Structure.RelMap a.rel (fun i ↦ (a.args i).realize v)

/-- Characterization of atomic formula realization. -/
theorem realize_iff {M : Type*} [L.Structure M] (v : α → M) (a : Atom L α) :
    a.Realize v ↔ Structure.RelMap a.rel (fun i ↦ (a.args i).realize v) :=
  Iff.rfl

/-- Realizing a substituted atom agrees with realizing the original atom under the composed
valuation. -/
theorem realize_subst {M : Type*} [L.Structure M] (v : β → M) (a : Atom L α)
    (σ : α → L.Term β) :
    (a.subst σ).Realize v ↔ a.Realize (fun x ↦ (σ x).realize v) := by
  cases a with
  | mk n r ts =>
    simp only [Realize, subst]
    have hargs :
        (fun i ↦ ((ts i).subst σ).realize v) =
          (fun i ↦ (ts i).realize (fun x ↦ (σ x).realize v)) := by
      funext i
      induction ts i with
      | var x => rfl
      | func g us ih => simp [Term.subst, Term.realize, ih]
    rw [hargs]

/-- Realizing a relabeled atom agrees with precomposing the valuation. -/
theorem realize_relabel {M : Type*} [L.Structure M] (v : β → M) (f : α → β) (a : Atom L α) :
    (a.relabel f).Realize v ↔ a.Realize (v ∘ f) := by
  cases a with
  | mk n r ts =>
    simp only [Realize, relabel]
    have hargs : (fun i ↦ ((ts i).relabel f).realize v) = (fun i ↦ (ts i).realize (v ∘ f)) := by
      funext i
      induction ts i with
      | var x => rfl
      | func g us ih => simp [Term.relabel, Term.realize, ih]
    rw [hargs]

/-- The finite set of variables occurring in an atomic formula. -/
def varFinset [DecidableEq α] (a : Atom L α) : Finset α :=
  Finset.univ.biUnion fun i ↦ (a.args i).varFinset

/-- Membership in an atom's variable finset. -/
theorem mem_varFinset_iff [DecidableEq α] {a : Atom L α} {x : α} :
    x ∈ a.varFinset ↔ ∃ i : Fin a.arity, x ∈ (a.args i).varFinset := by
  simp [varFinset]

/-- Substitutions agreeing on all variables of a term produce identical substituted terms. -/
theorem term_subst_congr [DecidableEq α] {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ t.varFinset, σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func g us ih =>
    simp only [Term.subst]
    congr 1
    funext j
    exact ih j fun x hx ↦ h x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, hx⟩)

/-- Substitutions agreeing on all variables of an atom produce identical substituted atoms. -/
theorem subst_congr [DecidableEq α] {a : Atom L α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ a.varFinset, σ x = τ x) : a.subst σ = a.subst τ := by
  cases a with
  | mk n r ts =>
    simp only [subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact term_subst_congr fun x hx ↦
      h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

end Atom

/-- A first-order literal: a Boolean polarity (`true` for positive, `false` for negative) paired
with a relational atomic formula. -/
@[ext]
structure Literal (L : Language.{u, v}) (α : Type w) : Type (max u v w) where
  /-- Polarity (`true` = positive, `false` = negated). -/
  pos : Bool
  /-- Underlying atomic formula. -/
  atom : Atom L α

namespace Literal

variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type*}

instance instDecidableEq [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] : DecidableEq (Literal L α) := fun l₁ l₂ ↦ by
  cases l₁ with
  | mk p₁ a₁ =>
    cases l₂ with
    | mk p₂ a₂ =>
      exact decidable_of_iff (p₁ = p₂ ∧ a₁ = a₂) <| by simp [Literal.mk.injEq]

/-- Negate (flip the polarity of) a literal. -/
def dual (l : Literal L α) : Literal L α :=
  ⟨!l.pos, l.atom⟩

@[simp]
theorem dual_pos (l : Literal L α) : l.dual.pos = !l.pos := by
  simp [dual]

@[simp]
theorem dual_atom (l : Literal L α) : l.dual.atom = l.atom := by
  simp [dual]

@[simp]
theorem dual_dual (l : Literal L α) : l.dual.dual = l := by
  cases l
  simp [dual]

/-- Two literals are dual (connected) when they share the same atom with opposite polarity. -/
def IsDual (l₁ l₂ : Literal L α) : Prop :=
  l₁.atom = l₂.atom ∧ l₁.pos = !l₂.pos

/-- Characterization of `Literal.IsDual`. -/
theorem isDual_iff (l₁ l₂ : Literal L α) :
    l₁.IsDual l₂ ↔ l₁.atom = l₂.atom ∧ l₁.pos = !l₂.pos :=
  Iff.rfl

theorem isDual_iff_dual_eq (l₁ l₂ : Literal L α) : l₁.IsDual l₂ ↔ l₁.dual = l₂ := by
  cases l₁ with
  | mk p₁ a₁ =>
    cases l₂ with
    | mk p₂ a₂ =>
      simp only [IsDual, dual, mk.injEq]
      cases p₁ <;> cases p₂ <;> simp [and_comm]

theorem IsDual.symm {l₁ l₂ : Literal L α} (h : l₁.IsDual l₂) : l₂.IsDual l₁ := by
  rcases h with ⟨ha, hp⟩
  refine ⟨ha.symm, ?_⟩
  cases h1 : l₁.pos <;> cases h2 : l₂.pos <;> simp_all

theorem IsDual.ne {l₁ l₂ : Literal L α} (h : l₁.IsDual l₂) : l₁ ≠ l₂ := by
  intro heq
  subst heq
  rcases h with ⟨_, hp⟩
  cases h1 : l₁.pos <;> simp_all

/-- Relabel variables in a literal. -/
def relabel (f : α → β) (l : Literal L α) : Literal L β :=
  ⟨l.pos, l.atom.relabel f⟩

/-- Apply a substitution to a literal. -/
def subst (l : Literal L α) (σ : α → L.Term β) : Literal L β :=
  ⟨l.pos, l.atom.subst σ⟩

@[simp]
theorem subst_pos (l : Literal L α) (σ : α → L.Term β) : (l.subst σ).pos = l.pos := by
  simp [subst]

@[simp]
theorem subst_atom (l : Literal L α) (σ : α → L.Term β) : (l.subst σ).atom = l.atom.subst σ := by
  simp [subst]

@[simp]
theorem relabel_pos (f : α → β) (l : Literal L α) : (l.relabel f).pos = l.pos := by
  simp [relabel]

@[simp]
theorem relabel_atom (f : α → β) (l : Literal L α) : (l.relabel f).atom = l.atom.relabel f := by
  simp [relabel]

@[simp]
theorem subst_relabel (l : Literal L α) (f : α → β) (σ : β → L.Term γ) :
    (l.relabel f).subst σ = l.subst (σ ∘ f) := by
  cases l
  simp [relabel, subst]

@[simp]
theorem subst_subst (l : Literal L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (l.subst σ).subst τ = l.subst (fun x ↦ (σ x).subst τ) := by
  cases l
  simp [subst]

theorem IsDual.subst {l₁ l₂ : Literal L α} (h : l₁.IsDual l₂) (σ : α → L.Term β) :
    (l₁.subst σ).IsDual (l₂.subst σ) :=
  ⟨congrArg (fun a ↦ a.subst σ) h.1, h.2⟩

/-- Two literals `l₁` and `l₂` can be connected (`l₁ ⋈ l₂`, Section 2.2) if some substitution makes
them dual. -/
def CanConnect (l₁ l₂ : Literal L α) : Prop :=
  ∃ ρ : α → L.Term α, (l₁.subst ρ).IsDual (l₂.subst ρ)

/-- Characterization of `Literal.CanConnect`. -/
theorem canConnect_iff (l₁ l₂ : Literal L α) :
    l₁.CanConnect l₂ ↔ ∃ ρ : α → L.Term α, (l₁.subst ρ).IsDual (l₂.subst ρ) :=
  Iff.rfl

theorem CanConnect.symm {l₁ l₂ : Literal L α} (h : l₁.CanConnect l₂) : l₂.CanConnect l₁ :=
  let ⟨ρ, hρ⟩ := h
  ⟨ρ, hρ.symm⟩

/-- The finite set of variables occurring in a literal. -/
def varFinset [DecidableEq α] (l : Literal L α) : Finset α :=
  l.atom.varFinset

/-- Membership in a literal's variable finset. -/
theorem mem_varFinset_iff [DecidableEq α] {l : Literal L α} {x : α} :
    x ∈ l.varFinset ↔ x ∈ l.atom.varFinset :=
  Iff.rfl

/-- Substitutions agreeing on all variables of a literal produce identical substituted literals. -/
theorem subst_congr [DecidableEq α] {l : Literal L α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ l.varFinset, σ x = τ x) : l.subst σ = l.subst τ := by
  cases l
  simp [subst, Atom.subst_congr h]

/-- First-order satisfaction of a literal in an `L`-structure `M` under valuation `v`. -/
def Realize {M : Type*} [L.Structure M] (v : α → M) (l : Literal L α) : Prop :=
  if l.pos then l.atom.Realize v else ¬ l.atom.Realize v

/-- Characterization of literal realization. -/
theorem realize_iff {M : Type*} [L.Structure M] (v : α → M) (l : Literal L α) :
    l.Realize v ↔ if l.pos then l.atom.Realize v else ¬ l.atom.Realize v :=
  Iff.rfl

theorem realize_subst {M : Type*} [L.Structure M] (v : β → M) (l : Literal L α)
    (σ : α → L.Term β) :
    (l.subst σ).Realize v ↔ l.Realize (fun x ↦ (σ x).realize v) := by
  cases l with
  | mk p a =>
    cases p <;> simp [Realize, subst, Atom.realize_subst]

theorem realize_relabel {M : Type*} [L.Structure M] (v : β → M) (f : α → β) (l : Literal L α) :
    (l.relabel f).Realize v ↔ l.Realize (v ∘ f) := by
  cases l with
  | mk p a =>
    cases p <;> simp [Realize, relabel, Atom.realize_relabel]

/-- Dual literals cannot both be satisfied under the same valuation. -/
theorem not_realize_both_of_isDual {M : Type*} [L.Structure M] {v : α → M}
    {l₁ l₂ : Literal L α} (h : l₁.IsDual l₂) (h₁ : l₁.Realize v) (h₂ : l₂.Realize v) : False := by
  rcases h with ⟨ha, hp⟩
  cases hp₁ : l₁.pos <;> cases hp₂ : l₂.pos <;> simp_all [Realize]

end Literal

/-- A first-order clause represented as a list of literals. -/
abbrev Clause (L : Language.{u, v}) (α : Type w) : Type (max u v w) :=
  List (Literal L α)

/-- Satisfaction of a clause (disjunction of its literals) in an `L`-structure under valuation
`v`. -/
def Clause.Realize {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M]
    (v : α → M) (c : Clause L α) : Prop :=
  ∃ l ∈ c, l.Realize v

/-- Characterization of clause realization. -/
theorem Clause.realize_iff {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M]
    (v : α → M) (c : Clause L α) :
    Clause.Realize v c ↔ ∃ l ∈ c, l.Realize v :=
  Iff.rfl

/-! ### Clausal input problems, clause copies, matrices, paths, and connections -/

/-- A finite first-order clausal CNF input problem together with designated start clauses. -/
structure FOProblem (L : Language.{u, v}) (α : Type w) : Type (max u v w) where
  /-- The finite list of input clauses. -/
  clauses : List (Clause L α)
  /-- Indicator for the designated start clauses (Section 2.2). -/
  isStart : Fin clauses.length → Bool

namespace FOProblem

variable {L : Language.{u, v}} {α : Type w}

/-- First-order satisfiability of a clausal problem: there exists a nonempty `L`-structure in
which the universal closure of every input clause holds. -/
def Satisfiable (prob : FOProblem L α) : Prop :=
  ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M),
    ∀ (i : Fin prob.clauses.length) (v : α → M), Clause.Realize v prob.clauses[i]

/-- Characterization of `FOProblem.Satisfiable`. -/
theorem satisfiable_iff (prob : FOProblem L α) :
    prob.Satisfiable ↔
      ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M),
        ∀ (i : Fin prob.clauses.length) (v : α → M), Clause.Realize v prob.clauses[i] :=
  Iff.rfl

/-- First-order satisfiability of the non-start clauses of a clausal problem. -/
def NonStartSatisfiable (prob : FOProblem L α) : Prop :=
  ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M),
    ∀ (i : Fin prob.clauses.length), prob.isStart i = false →
      ∀ (v : α → M), Clause.Realize v prob.clauses[i]

/-- Characterization of `FOProblem.NonStartSatisfiable`. -/
theorem nonStartSatisfiable_iff (prob : FOProblem L α) :
    prob.NonStartSatisfiable ↔
      ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M),
        ∀ (i : Fin prob.clauses.length), prob.isStart i = false →
          ∀ (v : α → M), Clause.Realize v prob.clauses[i] :=
  Iff.rfl

/-- Index of an explicitly amplified clause copy `(c, k)`, representing copy `k` of input clause
`c`. -/
abbrev ClauseInst (prob : FOProblem L α) : Type :=
  Fin prob.clauses.length × ℕ

/-- Renamed-apart variable space for explicit clause amplification: variables of distinct clause
copies `(c, k)` are tagged with `(c, k)`. -/
abbrev CopyVar (prob : FOProblem L α) : Type w :=
  ClauseInst prob × α

/-- A literal occurrence in an amplified matrix: a clause copy `(c, k)` together with a literal
position in input clause `c`. -/
@[ext]
structure LitOcc (prob : FOProblem L α) : Type where
  /-- Clause instance `(clauseIdx, copyIdx)`. -/
  inst : ClauseInst prob
  /-- Position of the literal within clause `inst.1`. -/
  pos : Fin (prob.clauses[inst.1]).length

instance instDecidableEqLitOcc (prob : FOProblem L α) : DecidableEq (LitOcc prob) := fun u v ↦ by
  cases u with
  | mk i₁ p₁ =>
    cases v with
    | mk i₂ p₂ =>
      by_cases hi : i₁ = i₂
      · subst hi
        exact decidable_of_iff (p₁ = p₂) <| by simp
      · exact .isFalse (by intro h; cases h; exact hi rfl)

/-- The renamed-apart literal at occurrence `(inst, pos)` in `prob`. -/
def instLiteral (prob : FOProblem L α) (inst : ClauseInst prob)
    (pos : Fin (prob.clauses[inst.1]).length) : Literal L (CopyVar prob) :=
  (prob.clauses[inst.1][pos]).relabel (fun x ↦ (inst, x))

/-- Unfolding equation for `instLiteral` under substitution. -/
theorem instLiteral_subst {β : Type w'} (prob : FOProblem L α) (inst : ClauseInst prob)
    (pos : Fin (prob.clauses[inst.1]).length) (σ : CopyVar prob → L.Term β) :
    (prob.instLiteral inst pos).subst σ =
      (prob.clauses[inst.1][pos]).subst (fun x ↦ σ (inst, x)) := by
  simp [instLiteral, Function.comp_def]

/-- The renamed-apart literal of a literal occurrence `u`. -/
def occLiteral (prob : FOProblem L α) (u : LitOcc prob) : Literal L (CopyVar prob) :=
  prob.instLiteral u.inst u.pos

@[simp]
theorem occLiteral_mk (prob : FOProblem L α) (inst : ClauseInst prob)
    (pos : Fin (prob.clauses[inst.1]).length) :
    prob.occLiteral ⟨inst, pos⟩ = prob.instLiteral inst pos := by
  simp [occLiteral]

/-- Substituting into `occLiteral` delegates to `instLiteral`. -/
theorem occLiteral_subst {β : Type w'} (prob : FOProblem L α) (u : LitOcc prob)
    (σ : CopyVar prob → L.Term β) :
    (prob.occLiteral u).subst σ =
      (prob.clauses[u.inst.1][u.pos]).subst (fun x ↦ σ (u.inst, x)) := by
  simp [occLiteral, instLiteral_subst]

/-- The renamed-apart list of literals for clause copy `inst`. -/
def instClause (prob : FOProblem L α) (inst : ClauseInst prob) : Clause L (CopyVar prob) :=
  (prob.clauses[inst.1]).map (Literal.relabel (fun x ↦ (inst, x)))

/-- The finite set of substituted literals of clause copy `inst` under substitution `σ`. -/
def substClauseSet [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] {β : Type w'} [DecidableEq β]
    (prob : FOProblem L α) (σ : CopyVar prob → L.Term β) (inst : ClauseInst prob) :
    Finset (Literal L β) :=
  ((prob.instClause inst).map (fun l ↦ l.subst σ)).toFinset

/-- Membership characterization for `substClauseSet`. -/
theorem mem_substClauseSet_iff [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] {β : Type w'} [DecidableEq β]
    (prob : FOProblem L α) (σ : CopyVar prob → L.Term β) (inst : ClauseInst prob)
    (l : Literal L β) :
    l ∈ prob.substClauseSet σ inst ↔
      ∃ pos : Fin (prob.clauses[inst.1]).length, (prob.instLiteral inst pos).subst σ = l := by
  simp only [substClauseSet, instClause, List.mem_toFinset, List.mem_map, instLiteral]
  constructor
  · rintro ⟨_, ⟨l₀, hl₀, rfl⟩, rfl⟩
    obtain ⟨pos, rfl⟩ := List.mem_iff_get.mp hl₀
    exact ⟨pos, rfl⟩
  · rintro ⟨pos, rfl⟩
    exact ⟨_, ⟨prob.clauses[inst.1][pos], List.get_mem _ pos, rfl⟩, rfl⟩

/-- Two literal occurrences can be connected (`u ⋈ v`) if they lie in distinct clause instances
and their renamed-apart literals can be unified into a dual pair. -/
def CanConnectOcc (prob : FOProblem L α) (u v : LitOcc prob) : Prop :=
  u.inst ≠ v.inst ∧ (prob.occLiteral u).CanConnect (prob.occLiteral v)

/-- Characterization of `CanConnectOcc`. -/
theorem canConnectOcc_iff (prob : FOProblem L α) (u v : LitOcc prob) :
    prob.CanConnectOcc u v ↔ u.inst ≠ v.inst ∧ (prob.occLiteral u).CanConnect (prob.occLiteral v) :=
  Iff.rfl

/-- A connection is a pair of literal occurrences. -/
abbrev Connection (prob : FOProblem L α) : Type :=
  LitOcc prob × LitOcc prob

/-- A matrix in normal form (Section 2.3): a finite set of explicitly amplified clause copies. -/
abbrev ClauseMatrix (prob : FOProblem L α) : Type :=
  Finset (ClauseInst prob)

/-- Symmetric membership of an undirected pair `{u, v}` in a connection set `Con`. -/
def Connected (prob : FOProblem L α) (Con : Finset (Connection prob))
    (u v : LitOcc prob) : Prop :=
  (u, v) ∈ Con ∨ (v, u) ∈ Con

/-- Characterization of symmetric connection membership. -/
theorem connected_iff (prob : FOProblem L α) (Con : Finset (Connection prob))
    (u v : LitOcc prob) :
    prob.Connected Con u v ↔ (u, v) ∈ Con ∨ (v, u) ∈ Con :=
  Iff.rfl

instance instDecidableConnected (prob : FOProblem L α) (Con : Finset (Connection prob))
    (u v : LitOcc prob) : Decidable (prob.Connected Con u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ Con ∨ (v, u) ∈ Con))

theorem Connected.symm {prob : FOProblem L α} {Con : Finset (Connection prob)}
    {u v : LitOcc prob} (h : prob.Connected Con u v) : prob.Connected Con v u :=
  h.elim Or.inr Or.inl

/-- A connection set `Con` is valid for matrix `M` under substitution `σ` if every connection in
`Con` joins literal occurrences in distinct clauses of `M` that become dual under `σ`. -/
def IsValidConnSet {β : Type w'} (prob : FOProblem L α) (σ : CopyVar prob → L.Term β)
    (M : ClauseMatrix prob) (Con : Finset (Connection prob)) : Prop :=
  ∀ e ∈ Con,
    e.1.inst ∈ M ∧ e.2.inst ∈ M ∧ e.1.inst ≠ e.2.inst ∧
      ((prob.occLiteral e.1).subst σ).IsDual ((prob.occLiteral e.2).subst σ)

/-- Characterization of `IsValidConnSet`. -/
theorem isValidConnSet_iff {β : Type w'} (prob : FOProblem L α) (σ : CopyVar prob → L.Term β)
    (M : ClauseMatrix prob) (Con : Finset (Connection prob)) :
    prob.IsValidConnSet σ M Con ↔
      ∀ e ∈ Con, e.1.inst ∈ M ∧ e.2.inst ∈ M ∧ e.1.inst ≠ e.2.inst ∧
        ((prob.occLiteral e.1).subst σ).IsDual ((prob.occLiteral e.2).subst σ) :=
  Iff.rfl

theorem IsValidConnSet.connected_dual {β : Type w'} {prob : FOProblem L α}
    {σ : CopyVar prob → L.Term β} {M : ClauseMatrix prob} {Con : Finset (Connection prob)}
    (hvalid : prob.IsValidConnSet σ M Con) {u v : LitOcc prob}
    (hc : prob.Connected Con u v) :
    u.inst ∈ M ∧ v.inst ∈ M ∧ u.inst ≠ v.inst ∧
      ((prob.occLiteral u).subst σ).IsDual ((prob.occLiteral v).subst σ) := by
  rcases hc with h | h
  · exact hvalid (u, v) h
  · obtain ⟨h2, h1, hne, hd⟩ := hvalid (v, u) h
    exact ⟨h1, h2, hne.symm, hd.symm⟩

/-- A path through a matrix `M` selects exactly one literal occurrence from each clause in `M`. -/
abbrev MatrixPath (prob : FOProblem L α) (M : ClauseMatrix prob) : Type :=
  ∀ inst : ClauseInst prob, inst ∈ M → Fin (prob.clauses[inst.1]).length

/-- A path `p` through `M` is closed by `Con` if it contains a connected pair of literal
occurrences from distinct clauses in `M`. -/
def IsClosedPath (prob : FOProblem L α) (M : ClauseMatrix prob)
    (Con : Finset (Connection prob)) (p : MatrixPath prob M) : Prop :=
  ∃ (c₁ : ClauseInst prob) (h₁ : c₁ ∈ M) (c₂ : ClauseInst prob) (h₂ : c₂ ∈ M),
    c₁ ≠ c₂ ∧ prob.Connected Con ⟨c₁, p c₁ h₁⟩ ⟨c₂, p c₂ h₂⟩

/-- Characterization of `IsClosedPath`. -/
theorem isClosedPath_iff (prob : FOProblem L α) (M : ClauseMatrix prob)
    (Con : Finset (Connection prob)) (p : MatrixPath prob M) :
    prob.IsClosedPath M Con p ↔
      ∃ (c₁ : ClauseInst prob) (h₁ : c₁ ∈ M) (c₂ : ClauseInst prob) (h₂ : c₂ ∈ M),
        c₁ ≠ c₂ ∧ prob.Connected Con ⟨c₁, p c₁ h₁⟩ ⟨c₂, p c₂ h₂⟩ :=
  Iff.rfl

/-- A path `p` through `M` is open with respect to `Con` if it is not closed. -/
def IsOpenPath (prob : FOProblem L α) (M : ClauseMatrix prob)
    (Con : Finset (Connection prob)) (p : MatrixPath prob M) : Prop :=
  ¬ prob.IsClosedPath M Con p

/-- Characterization of `IsOpenPath`. -/
theorem isOpenPath_iff (prob : FOProblem L α) (M : ClauseMatrix prob)
    (Con : Finset (Connection prob)) (p : MatrixPath prob M) :
    prob.IsOpenPath M Con p ↔ ¬ prob.IsClosedPath M Con p :=
  Iff.rfl

/-- A connection set `Con` spans a matrix `M` under `σ` if it is valid and closes every path
through `M` (Section 2.3). -/
def IsSpanning {β : Type w'} (prob : FOProblem L α) (σ : CopyVar prob → L.Term β)
    (M : ClauseMatrix prob) (Con : Finset (Connection prob)) : Prop :=
  prob.IsValidConnSet σ M Con ∧ ∀ p : MatrixPath prob M, prob.IsClosedPath M Con p

/-- Characterization of `IsSpanning`. -/
theorem isSpanning_iff {β : Type w'} (prob : FOProblem L α) (σ : CopyVar prob → L.Term β)
    (M : ClauseMatrix prob) (Con : Finset (Connection prob)) :
    prob.IsSpanning σ M Con ↔
      prob.IsValidConnSet σ M Con ∧ ∀ p : MatrixPath prob M, prob.IsClosedPath M Con p :=
  Iff.rfl

/-- A matrix `M` has a spanning set of connections if there exist a global substitution `σ` and a
spanning connection set `Con` for `M`. -/
def HasSpanningConnections (prob : FOProblem L α) (M : ClauseMatrix prob) : Prop :=
  ∃ (σ : CopyVar prob → L.Term (CopyVar prob)) (Con : Finset (Connection prob)),
    prob.IsSpanning σ M Con

/-- Characterization of `HasSpanningConnections`. -/
theorem hasSpanningConnections_iff (prob : FOProblem L α) (M : ClauseMatrix prob) :
    prob.HasSpanningConnections M ↔
      ∃ (σ : CopyVar prob → L.Term (CopyVar prob)) (Con : Finset (Connection prob)),
        prob.IsSpanning σ M Con :=
  Iff.rfl

/-- A matrix `M` is minimal if it has a spanning set of connections and no strict subset of `M`
has a spanning set of connections (Section 2.3, `main.tex:184`). -/
def IsMinimalSpanning (prob : FOProblem L α) (M : ClauseMatrix prob) : Prop :=
  prob.HasSpanningConnections M ∧
    ∀ M' : ClauseMatrix prob, M' ⊂ M → ¬ prob.HasSpanningConnections M'

/-- Characterization of `IsMinimalSpanning`. -/
theorem isMinimalSpanning_iff (prob : FOProblem L α) (M : ClauseMatrix prob) :
    prob.IsMinimalSpanning M ↔
      prob.HasSpanningConnections M ∧
        ∀ M' : ClauseMatrix prob, M' ⊂ M → ¬ prob.HasSpanningConnections M' :=
  Iff.rfl

/-- A matrix `M` is fully connected with respect to `Con` if every literal occurrence in `M` is
connected to at least one literal occurrence in a different clause of `M`
(Section 2.3, `main.tex:183`). -/
def IsFullyConnected (prob : FOProblem L α) (M : ClauseMatrix prob)
    (Con : Finset (Connection prob)) : Prop :=
  ∀ (inst : ClauseInst prob) (_ : inst ∈ M) (pos : Fin (prob.clauses[inst.1]).length),
    ∃ (inst' : ClauseInst prob) (_ : inst' ∈ M), inst' ≠ inst ∧
      ∃ pos' : Fin (prob.clauses[inst'.1]).length, prob.Connected Con ⟨inst, pos⟩ ⟨inst', pos'⟩

/-- Characterization of `IsFullyConnected`. -/
theorem isFullyConnected_iff (prob : FOProblem L α) (M : ClauseMatrix prob)
    (Con : Finset (Connection prob)) :
    prob.IsFullyConnected M Con ↔
      ∀ (inst : ClauseInst prob) (_ : inst ∈ M) (pos : Fin (prob.clauses[inst.1]).length),
        ∃ (inst' : ClauseInst prob) (_ : inst' ∈ M), inst' ≠ inst ∧
          ∃ pos' : Fin (prob.clauses[inst'.1]).length,
            prob.Connected Con ⟨inst, pos⟩ ⟨inst', pos'⟩ :=
  Iff.rfl

/-- A matrix contains at least one designated start clause. -/
def ContainsStart (prob : FOProblem L α) (M : ClauseMatrix prob) : Prop :=
  ∃ inst ∈ M, prob.isStart inst.1 = true

/-- Characterization of `ContainsStart`. -/
theorem containsStart_iff (prob : FOProblem L α) (M : ClauseMatrix prob) :
    prob.ContainsStart M ↔ ∃ inst ∈ M, prob.isStart inst.1 = true :=
  Iff.rfl

/-- Standing assumption (Section 2.2, `main.tex:163`): start clauses are chosen appropriately so
that every minimal spanning matrix contains at least one start clause. -/
def StartAppropriate (prob : FOProblem L α) : Prop :=
  ∀ M : ClauseMatrix prob, prob.IsMinimalSpanning M → prob.ContainsStart M

/-- Characterization of `StartAppropriate`. -/
theorem startAppropriate_iff (prob : FOProblem L α) :
    prob.StartAppropriate ↔
      ∀ M : ClauseMatrix prob, prob.IsMinimalSpanning M → prob.ContainsStart M :=
  Iff.rfl

/-! ### Basic structural lemmas -/

/-- The empty matrix has an open path and therefore no spanning set of connections. -/
theorem not_hasSpanningConnections_empty (prob : FOProblem L α) :
    ¬ prob.HasSpanningConnections ∅ := by
  rintro ⟨σ, Con, _, hspan⟩
  let p : MatrixPath prob ∅ := fun _ h ↦ (Finset.notMem_empty _ h).elim
  obtain ⟨c₁, h₁, _⟩ := hspan p
  exact Finset.notMem_empty _ h₁

/-- Every matrix with a spanning set of connections is nonempty. -/
theorem nonempty_of_hasSpanningConnections {prob : FOProblem L α} {M : ClauseMatrix prob}
    (h : prob.HasSpanningConnections M) : M.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact prob.not_hasSpanningConnections_empty h

/-- Every matrix with a spanning set of connections contains a minimal spanning submatrix. -/
theorem exists_minimalSpanning_subset {prob : FOProblem L α} {M : ClauseMatrix prob}
    (h : prob.HasSpanningConnections M) :
    ∃ M₀ : ClauseMatrix prob, M₀ ⊆ M ∧ prob.IsMinimalSpanning M₀ := by
  classical
  have haux : ∀ n : ℕ, ∀ A : ClauseMatrix prob, A.card ≤ n →
      prob.HasSpanningConnections A →
      ∃ M₀ : ClauseMatrix prob, M₀ ⊆ A ∧ prob.IsMinimalSpanning M₀ := by
    intro n
    induction n with
    | zero =>
      intro A hcard hA
      have hempty : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hempty
      exact (prob.not_hasSpanningConnections_empty hA).elim
    | succ n ih =>
      intro A hcard hA
      by_cases hmin : ∀ B : ClauseMatrix prob, B ⊂ A → ¬ prob.HasSpanningConnections B
      · exact ⟨A, Finset.Subset.refl A, hA, hmin⟩
      · push Not at hmin
        obtain ⟨B, hBsub, hB⟩ := hmin
        have hBcard : B.card ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hBsub) hcard)
        obtain ⟨M₀, hM₀B, hM₀⟩ := ih B hBcard hB
        exact ⟨M₀, Finset.Subset.trans hM₀B hBsub.subset, hM₀⟩
  exact haux M.card M (le_refl _) h

/-- If a matrix `M` has a spanning set of connections under some substitution `σ : CopyVar prob →
L.Term β`, then no nonempty `L`-structure can simultaneously satisfy all input clauses used in
`M`. -/
theorem not_structure_satisfies_of_isSpanning {β : Type w'} {prob : FOProblem L α}
    {σ : CopyVar prob → L.Term β} {M : ClauseMatrix prob} {Con : Finset (Connection prob)}
    (hspan : prob.IsSpanning σ M Con) {S : Type*} [Nonempty S] [L.Structure S]
    (hmodel : ∀ inst ∈ M, ∀ v : α → S, Clause.Realize v prob.clauses[inst.1]) : False := by
  classical
  let s₀ : S := Classical.arbitrary S
  let valβ : β → S := fun _ ↦ s₀
  let valCopy : CopyVar prob → S := fun x ↦ (σ x).realize valβ
  have hchoose : ∀ (inst : ClauseInst prob) (_ : inst ∈ M),
      ∃ pos : Fin (prob.clauses[inst.1]).length,
        ((prob.instLiteral inst pos).subst σ).Realize valβ := by
    intro inst hinst
    obtain ⟨l, hl, hreal⟩ := hmodel inst hinst (fun x ↦ valCopy (inst, x))
    obtain ⟨pos, rfl⟩ := List.mem_iff_get.mp hl
    refine ⟨pos, ?_⟩
    rw [Literal.realize_subst, instLiteral, Literal.realize_relabel]
    exact hreal
  let p : MatrixPath prob M := fun inst hinst ↦ Classical.choose (hchoose inst hinst)
  have hp : ∀ inst hinst, ((prob.instLiteral inst (p inst hinst)).subst σ).Realize valβ :=
    fun inst hinst ↦ Classical.choose_spec (hchoose inst hinst)
  obtain ⟨c₁, h₁, c₂, h₂, _, hconn⟩ := hspan.2 p
  have hdual := (hspan.1.connected_dual hconn).2.2.2
  exact Literal.not_realize_both_of_isDual hdual (hp c₁ h₁) (hp c₂ h₂)

/-- First-order soundness of the matrix connection method: if a matrix has a spanning set of
connections, the input clausal problem is first-order unsatisfiable. -/
theorem hasSpanningConnections_unsat_firstOrder {prob : FOProblem L α} {M : ClauseMatrix prob}
    (h : prob.HasSpanningConnections M) : ¬ prob.Satisfiable := by
  rintro ⟨S, hne, hstr, hsat⟩
  obtain ⟨σ, Con, hspan⟩ := h
  exact prob.not_structure_satisfies_of_isSpanning hspan (fun inst _ v ↦ hsat inst.1 v)

/-- If all clauses are designated as start clauses, then `StartAppropriate` holds trivially. -/
theorem startAppropriate_of_all_start {prob : FOProblem L α}
    (hall : ∀ i, prob.isStart i = true) : prob.StartAppropriate := by
  intro M hmin
  obtain ⟨inst, hinst⟩ := prob.nonempty_of_hasSpanningConnections hmin.1
  exact ⟨inst, hinst, hall inst.1⟩

/-- If the complement of the start clauses is first-order satisfiable (set-of-support condition),
then every minimal spanning matrix must contain a start clause (`StartAppropriate`). -/
theorem startAppropriate_of_nonStart_satisfiable {prob : FOProblem L α}
    (hsat : prob.NonStartSatisfiable) : prob.StartAppropriate := by
  intro M hmin
  by_contra hno
  simp only [ContainsStart, not_exists, not_and, Bool.not_eq_true] at hno
  obtain ⟨S, hne, hstr, hmodel⟩ := hsat
  obtain ⟨σ, Con, hspan⟩ := hmin.1
  exact prob.not_structure_satisfies_of_isSpanning hspan
    (fun inst hinst v ↦ hmodel inst.1 (hno inst hinst) v)

/-- A spanning set of connections on `M` remains spanning on any superset `M' ⊇ M`. -/
theorem isSpanning_subset {β : Type w'} {prob : FOProblem L α}
    {σ : CopyVar prob → L.Term β} {M M' : ClauseMatrix prob} {Con : Finset (Connection prob)}
    (hsub : M ⊆ M') (hspan : prob.IsSpanning σ M Con) : prob.IsSpanning σ M' Con := by
  refine ⟨fun e he ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨h1, h2, hne, hd⟩ := hspan.1 e he
    exact ⟨hsub h1, hsub h2, hne, hd⟩
  · let pM : MatrixPath prob M := fun inst hinst ↦ p inst (hsub hinst)
    obtain ⟨c₁, h₁, c₂, h₂, hne, hconn⟩ := hspan.2 pM
    exact ⟨c₁, hsub h₁, c₂, hsub h₂, hne, hconn⟩

/-- Every matrix containing a spanning submatrix has a spanning set of connections. -/
theorem hasSpanningConnections_subset {prob : FOProblem L α} {M M' : ClauseMatrix prob}
    (hsub : M ⊆ M') (h : prob.HasSpanningConnections M) : prob.HasSpanningConnections M' := by
  obtain ⟨σ, Con, hspan⟩ := h
  exact ⟨σ, Con, prob.isSpanning_subset hsub hspan⟩

/-- Restrict a connection set `Con` to pairs of literal occurrences lying inside `M'`. -/
def restrictConns (prob : FOProblem L α) (M' : ClauseMatrix prob)
    (Con : Finset (Connection prob)) : Finset (Connection prob) :=
  Con.filter fun e ↦ e.1.inst ∈ M' ∧ e.2.inst ∈ M'

theorem mem_restrictConns_iff {prob : FOProblem L α} {M' : ClauseMatrix prob}
    {Con : Finset (Connection prob)} {e : Connection prob} :
    e ∈ prob.restrictConns M' Con ↔ e ∈ Con ∧ e.1.inst ∈ M' ∧ e.2.inst ∈ M' := by
  simp [restrictConns]

theorem connected_restrictConns_iff {prob : FOProblem L α} {M' : ClauseMatrix prob}
    {Con : Finset (Connection prob)} {u v : LitOcc prob} :
    prob.Connected (prob.restrictConns M' Con) u v ↔
      prob.Connected Con u v ∧ u.inst ∈ M' ∧ v.inst ∈ M' := by
  simp only [Connected, mem_restrictConns_iff]
  tauto

/-- Restriction of a valid connection set to a submatrix `M'` is valid for `M'`. -/
theorem isValidConnSet_restrict {β : Type w'} {prob : FOProblem L α}
    {σ : CopyVar prob → L.Term β} {M M' : ClauseMatrix prob} {Con : Finset (Connection prob)}
    (hvalid : prob.IsValidConnSet σ M Con) :
    prob.IsValidConnSet σ M' (prob.restrictConns M' Con) := by
  intro e he
  rw [mem_restrictConns_iff] at he
  obtain ⟨_, _, hne, hd⟩ := hvalid e he.1
  exact ⟨he.2.1, he.2.2, hne, hd⟩

end FOProblem

end Papers.arxiv_2402_10610
