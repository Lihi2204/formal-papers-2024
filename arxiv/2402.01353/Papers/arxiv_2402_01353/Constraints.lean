module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew L. Daggitt, Wen Kokke, Robert
   Atkey, "Compiling High-Level Neural Network Specifications into VNN-LIB Queries",
   arXiv:2402.01353, https://arxiv.org/abs/2402.01353. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01353.Query
import Mathlib.Tactic.Tauto

/-!
# Short-Circuiting Constraint Extraction (`findConstraints`)

This module formalizes the non-DNF constraint-extraction pass of Section 3.10
(`main.tex:1176-1229`) of `arXiv:2402.01353`:
- `ConstrainedQuery` (`main.tex:1176-1180`): equality, inequality-list, and unconstrained branches;
- `shortCircuit` and `merge` (`main.tex:1207-1229`): avoiding exponential DNF blowup whenever
  one side of a conjunction yields an equality constraint on the target variable;
- `findConstraintsReal` and `findConstraintsVec` (`main.tex:1184-1203`), together with their
  exact semantic equivalences and structural validity invariants.

## Main definitions

* `ConstrainedQuery`, `ConstrainedQuery.eval`, `ConstrainedQuery.ValidReal`,
  `ConstrainedQuery.ValidVec`.
* `partitionSum`, `shortCircuit`, `merge`.
* `findConstraintsReal`, `findConstraintsVec`.

## Main results

* `findConstraintsReal_eval_iff`, `findConstraintsVec_eval_iff`: exact logical equivalence of
  short-circuiting constraint extraction.
* `findConstraintsReal_valid`, `findConstraintsVec_valid`: structural invariants guaranteeing that
  equality branches have nonzero target coefficient and inequality remainders do not reference
  the target variable.
-/

public section

namespace Papers.arxiv_2402_01353

/-- Implicit conjunction of the strongest extracted constraints on a target variable together with
the remaining query tree (`data ConstrainedQuery`, Section 3.10, `main.tex:1176-1180`). -/
inductive ConstrainedQuery where
  /-- An equality constraint (real or vector) paired with the remainder of the query. -/
  | equality (eq : RealEquality ⊕ VectorEquality) (rem : MaybeTrivial Query) : ConstrainedQuery
  /-- A conjunction of real inequalities on the variable paired with the variable-free remainder. -/
  | inequalities (ineqs : List RealInequality) (rem : MaybeTrivial Query) : ConstrainedQuery
  /-- A query that does not reference the target variable. -/
  | noConstraints (query : Query) : ConstrainedQuery

/-- Semantics of a `ConstrainedQuery` under `(ρR, ρV)`. -/
def ConstrainedQuery.eval (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) :
    ConstrainedQuery → Prop
  | .equality (.inl eq) rem => eq.eval ρR ∧ rem.eval (Query.eval ρR ρV)
  | .equality (.inr veq) rem => veq.eval ρV ∧ rem.eval (Query.eval ρR ρV)
  | .inequalities ineqs rem =>
      (∀ i ∈ ineqs, i.eval ρR) ∧ rem.eval (Query.eval ρR ρV)
  | .noConstraints q => Query.eval ρR ρV q

/-- Evaluation of a real-equality `ConstrainedQuery` branch. -/
theorem ConstrainedQuery.eval_equality_inl (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (eq : RealEquality) (rem : MaybeTrivial Query) :
    (ConstrainedQuery.equality (.inl eq) rem).eval ρR ρV ↔
      eq.eval ρR ∧ rem.eval (Query.eval ρR ρV) := by rfl

/-- Evaluation of a vector-equality `ConstrainedQuery` branch. -/
theorem ConstrainedQuery.eval_equality_inr (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (veq : VectorEquality) (rem : MaybeTrivial Query) :
    (ConstrainedQuery.equality (.inr veq) rem).eval ρR ρV ↔
      veq.eval ρV ∧ rem.eval (Query.eval ρR ρV) := by rfl

/-- Evaluation of an inequality-list `ConstrainedQuery` branch. -/
theorem ConstrainedQuery.eval_inequalities (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (ineqs : List RealInequality)
    (rem : MaybeTrivial Query) :
    (ConstrainedQuery.inequalities ineqs rem).eval ρR ρV ↔
      (∀ i ∈ ineqs, i.eval ρR) ∧ rem.eval (Query.eval ρR ρV) := by rfl

/-- Evaluation of an unconstrained `ConstrainedQuery` branch. -/
@[simp] theorem ConstrainedQuery.eval_noConstraints (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) :
    (ConstrainedQuery.noConstraints q).eval ρR ρV = Query.eval ρR ρV q := by rfl

/-- Partition a list of `Sum α β` into left and right lists (`partition` in `main.tex:1196`). -/
def partitionSum {α β : Type*} : List (α ⊕ β) → List α × List β
  | [] => ([], [])
  | .inl a :: xs => let (ls, rs) := partitionSum xs; (a :: ls, rs)
  | .inr b :: xs => let (ls, rs) := partitionSum xs; (ls, b :: rs)

/-- Short-circuit an equality branch by conjoining the entire sibling query without splitting it
(`shortCircuit`, Section 3.10, `main.tex:1207-1216`). -/
def shortCircuit (sibling : Query) : ConstrainedQuery → ConstrainedQuery ⊕ ConstrainedQuery
  | .equality eq rem => .inl (.equality eq (andTrivial .conj rem (.nonTrivial sibling)))
  | c => .inr c

/-- Merge two non-equality `ConstrainedQuery` branches from the two sides of a conjunction
(`merge`, Section 3.10, `main.tex:1219-1229`). -/
def merge : ConstrainedQuery → ConstrainedQuery → ConstrainedQuery
  | .noConstraints t₁, .noConstraints t₂ => .noConstraints (.conj t₁ t₂)
  | .noConstraints t₁, .inequalities ineqs₂ t₂ =>
      .inequalities ineqs₂ (andTrivial .conj (.nonTrivial t₁) t₂)
  | .inequalities ineqs₁ t₁, .noConstraints t₂ =>
      .inequalities ineqs₁ (andTrivial .conj t₁ (.nonTrivial t₂))
  | .inequalities ineqs₁ t₁, .inequalities ineqs₂ t₂ =>
      .inequalities (ineqs₁ ++ ineqs₂) (andTrivial .conj t₁ t₂)
  | .equality eq t₁, .noConstraints t₂ =>
      .equality eq (andTrivial .conj t₁ (.nonTrivial t₂))
  | .noConstraints t₁, .equality eq t₂ =>
      .equality eq (andTrivial .conj (.nonTrivial t₁) t₂)
  | .equality eq t₁, .inequalities ineqs₂ t₂ =>
      let q₂ := ineqs₂.foldr (fun i acc => andTrivial .conj (.nonTrivial (.atom (.ri i))) acc) t₂
      .equality eq (andTrivial .conj t₁ q₂)
  | .inequalities ineqs₁ t₁, .equality eq t₂ =>
      let q₁ := ineqs₁.foldr (fun i acc => andTrivial .conj (.nonTrivial (.atom (.ri i))) acc) t₁
      .equality eq (andTrivial .conj q₁ t₂)
  | .equality eq₁ t₁, .equality (.inl eq₂) t₂ =>
      .equality eq₁ (andTrivial .conj t₁ (andTrivial .conj (.nonTrivial (.atom (.re eq₂))) t₂))
  | .equality eq₁ t₁, .equality (.inr veq₂) t₂ =>
      .equality eq₁ (andTrivial .conj t₁ (andTrivial .conj (.nonTrivial (.atom (.ve veq₂))) t₂))

/-- Extract constraints on a scalar variable `v : RealVar` across a `Query` tree while
short-circuiting equality branches to avoid unnecessary DNF explosion
(`findConstraints`, Section 3.10, `main.tex:1184-1203`). -/
noncomputable def findConstraintsReal (v : RealVar) : Query → List ConstrainedQuery
  | .atom a => by
      classical
      exact if ¬ a.referencesReal v then
        [.noConstraints (.atom a)]
      else
        match a with
        | .re eq => [.equality (.inl eq) (.trivial true)]
        | .ri ineq => [.inequalities [ineq] (.trivial true)]
        | .ve veq => [.noConstraints (.atom (.ve veq))]
  | .disj x y => findConstraintsReal v x ++ findConstraintsReal v y
  | .conj x y =>
      let r₁ := findConstraintsReal v x
      let r₂ := findConstraintsReal v y
      let (eqsLHS, remLHS) := partitionSum (r₁.map (shortCircuit y))
      let (eqsRHS, remRHS) := partitionSum (r₂.map (shortCircuit x))
      let ineqs := cartesianProduct merge remLHS remRHS
      if remLHS.isEmpty then eqsLHS
      else if remRHS.isEmpty then eqsRHS
      else eqsLHS ++ eqsRHS ++ ineqs

/-- Extract constraints on a vector variable `v : VectorVar` across a `Query` tree while
short-circuiting vector-equality branches (`findConstraints`, Section 3.10,
`main.tex:1184-1203`). -/
noncomputable def findConstraintsVec (v : VectorVar) : Query → List ConstrainedQuery
  | .atom a => by
      classical
      exact if ¬ a.referencesVec v then
        [.noConstraints (.atom a)]
      else
        match a with
        | .ve veq => [.equality (.inr veq) (.trivial true)]
        | .re eq => [.noConstraints (.atom (.re eq))]
        | .ri ineq => [.noConstraints (.atom (.ri ineq))]
  | .disj x y => findConstraintsVec v x ++ findConstraintsVec v y
  | .conj x y =>
      let r₁ := findConstraintsVec v x
      let r₂ := findConstraintsVec v y
      let (eqsLHS, remLHS) := partitionSum (r₁.map (shortCircuit y))
      let (eqsRHS, remRHS) := partitionSum (r₂.map (shortCircuit x))
      let ineqs := cartesianProduct merge remLHS remRHS
      if remLHS.isEmpty then eqsLHS
      else if remRHS.isEmpty then eqsRHS
      else eqsLHS ++ eqsRHS ++ ineqs

private theorem mem_partitionSum_fst {α β : Type*} {xs : List (α ⊕ β)} {a : α} :
    a ∈ (partitionSum xs).1 ↔ .inl a ∈ xs := by
  induction xs with
  | nil => simp [partitionSum]
  | cons x xs ih =>
    cases x <;> simp [partitionSum, ih]

private theorem mem_partitionSum_snd {α β : Type*} {xs : List (α ⊕ β)} {b : β} :
    b ∈ (partitionSum xs).2 ↔ .inr b ∈ xs := by
  induction xs with
  | nil => simp [partitionSum]
  | cons x xs ih =>
    cases x <;> simp [partitionSum, ih]

private theorem shortCircuit_eval_inl {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {sib : Query} {c c' : ConstrainedQuery}
    (h : shortCircuit sib c = .inl c') :
    c'.eval ρR ρV ↔ c.eval ρR ρV ∧ Query.eval ρR ρV sib := by
  cases c with
  | equality eq rem =>
    simp only [shortCircuit, Sum.inl.injEq] at h
    subst h
    cases eq with
    | inl re =>
      simp only [ConstrainedQuery.eval, andTrivial_eval_iff (fun _ _ => Query.eval_conj ρR ρV _ _),
        MaybeTrivial.eval_nonTrivial, and_assoc]
    | inr ve =>
      simp only [ConstrainedQuery.eval, andTrivial_eval_iff (fun _ _ => Query.eval_conj ρR ρV _ _),
        MaybeTrivial.eval_nonTrivial, and_assoc]
  | inequalities _ _ => simp [shortCircuit] at h
  | noConstraints _ => simp [shortCircuit] at h

private theorem shortCircuit_inr_eq {sib : Query} {c c' : ConstrainedQuery}
    (h : shortCircuit sib c = .inr c') : c' = c ∧ ∀ eq rem, c ≠ .equality eq rem := by
  cases c with
  | equality _ _ => simp [shortCircuit] at h
  | inequalities _ _ =>
    simp only [shortCircuit, Sum.inr.injEq] at h
    exact ⟨h.symm, fun _ _ hc => by cases hc⟩
  | noConstraints _ =>
    simp only [shortCircuit, Sum.inr.injEq] at h
    exact ⟨h.symm, fun _ _ hc => by cases hc⟩

private theorem merge_eval_of_nonEq {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {c₁ c₂ : ConstrainedQuery}
    (h₁ : ∀ eq rem, c₁ ≠ .equality eq rem) (h₂ : ∀ eq rem, c₂ ≠ .equality eq rem) :
    (merge c₁ c₂).eval ρR ρV ↔ c₁.eval ρR ρV ∧ c₂.eval ρR ρV := by
  cases c₁ with
  | equality eq rem => exact False.elim (h₁ eq rem rfl)
  | noConstraints t₁ =>
    cases c₂ with
    | equality eq rem => exact False.elim (h₂ eq rem rfl)
    | noConstraints t₂ => simp [merge, ConstrainedQuery.eval]
    | inequalities ineqs₂ t₂ =>
      simp only [merge, ConstrainedQuery.eval,
        andTrivial_eval_iff (fun _ _ => Query.eval_conj ρR ρV _ _), MaybeTrivial.eval_nonTrivial]
      tauto
  | inequalities ineqs₁ t₁ =>
    cases c₂ with
    | equality eq rem => exact False.elim (h₂ eq rem rfl)
    | noConstraints t₂ =>
      simp only [merge, ConstrainedQuery.eval,
        andTrivial_eval_iff (fun _ _ => Query.eval_conj ρR ρV _ _), MaybeTrivial.eval_nonTrivial]
      tauto
    | inequalities ineqs₂ t₂ =>
      simp only [merge, ConstrainedQuery.eval, List.mem_append,
        andTrivial_eval_iff (fun _ _ => Query.eval_conj ρR ρV _ _)]
      constructor
      · rintro ⟨hall, ht₁, ht₂⟩
        exact ⟨⟨fun i hi => hall i (Or.inl hi), ht₁⟩, ⟨fun i hi => hall i (Or.inr hi), ht₂⟩⟩
      · rintro ⟨⟨h₁', ht₁⟩, ⟨h₂', ht₂⟩⟩
        exact ⟨fun i hi => hi.elim (h₁' i) (h₂' i), ht₁, ht₂⟩

/-- Shared boolean short-circuiting conjunction proof for both `findConstraintsReal` and
`findConstraintsVec`:
`(E₁ ∨ R₁) ∧ (E₂ ∨ R₂) ↔ (E₁ ∧ y) ∨ (x ∧ E₂) ∨ (R₁ ∧ R₂)` with empty-remainder shortcuts. -/
private theorem findConstraints_conj_eval_iff {ρR : RealVar → ℝ}
    {ρV : VectorVar → (n : ℕ) → Fin n → ℝ} {x y : Query}
    {r₁ r₂ : List ConstrainedQuery}
    (ihx : Query.eval ρR ρV x ↔ ∃ c ∈ r₁, c.eval ρR ρV)
    (ihy : Query.eval ρR ρV y ↔ ∃ c ∈ r₂, c.eval ρR ρV) :
    let p₁ := partitionSum (r₁.map (shortCircuit y))
    let p₂ := partitionSum (r₂.map (shortCircuit x))
    let ineqs := cartesianProduct merge p₁.2 p₂.2
    let res := if p₁.2.isEmpty then p₁.1 else if p₂.2.isEmpty then p₂.1 else p₁.1 ++ p₂.1 ++ ineqs
    (Query.eval ρR ρV x ∧ Query.eval ρR ρV y) ↔ ∃ c ∈ res, c.eval ρR ρV := by
  intro p₁ p₂ ineqs res
  have hmemE₁ : ∀ c, c ∈ p₁.1 ↔ ∃ c₀ ∈ r₁, shortCircuit y c₀ = .inl c := by
    intro c; simp [p₁, mem_partitionSum_fst, List.mem_map]
  have hmemR₁ : ∀ c, c ∈ p₁.2 ↔ ∃ c₀ ∈ r₁, shortCircuit y c₀ = .inr c := by
    intro c; simp [p₁, mem_partitionSum_snd, List.mem_map]
  have hmemE₂ : ∀ c, c ∈ p₂.1 ↔ ∃ c₀ ∈ r₂, shortCircuit x c₀ = .inl c := by
    intro c; simp [p₂, mem_partitionSum_fst, List.mem_map]
  have hmemR₂ : ∀ c, c ∈ p₂.2 ↔ ∃ c₀ ∈ r₂, shortCircuit x c₀ = .inr c := by
    intro c; simp [p₂, mem_partitionSum_snd, List.mem_map]
  have hE₁ : ∀ c ∈ p₁.1, c.eval ρR ρV → Query.eval ρR ρV x ∧ Query.eval ρR ρV y := by
    intro c hc hce
    obtain ⟨c₀, hc₀, hsc⟩ := (hmemE₁ c).1 hc
    obtain ⟨hc₀e, hye⟩ := (shortCircuit_eval_inl hsc).1 hce
    exact ⟨ihx.2 ⟨c₀, hc₀, hc₀e⟩, hye⟩
  have hE₂ : ∀ c ∈ p₂.1, c.eval ρR ρV → Query.eval ρR ρV x ∧ Query.eval ρR ρV y := by
    intro c hc hce
    obtain ⟨c₀, hc₀, hsc⟩ := (hmemE₂ c).1 hc
    obtain ⟨hc₀e, hxe⟩ := (shortCircuit_eval_inl hsc).1 hce
    exact ⟨hxe, ihy.2 ⟨c₀, hc₀, hc₀e⟩⟩
  have hIneq : ∀ c ∈ ineqs, c.eval ρR ρV → Query.eval ρR ρV x ∧ Query.eval ρR ρV y := by
    intro c hc hce
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cartesianProduct_iff.1 hc
    obtain ⟨c₁₀, hc₁₀, hsc₁⟩ := (hmemR₁ c₁).1 hc₁
    obtain ⟨c₂₀, hc₂₀, hsc₂⟩ := (hmemR₂ c₂).1 hc₂
    obtain ⟨hc₁eq, hne₁⟩ := shortCircuit_inr_eq hsc₁
    obtain ⟨hc₂eq, hne₂⟩ := shortCircuit_inr_eq hsc₂
    rw [hc₁eq, hc₂eq] at hce
    obtain ⟨he₁, he₂⟩ := (merge_eval_of_nonEq hne₁ hne₂).1 hce
    exact ⟨ihx.2 ⟨c₁₀, hc₁₀, he₁⟩, ihy.2 ⟨c₂₀, hc₂₀, he₂⟩⟩
  by_cases hR₁ : p₁.2.isEmpty
  · simp only [res, hR₁, ↓reduceIte]
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨c₁, hc₁, hc₁e⟩ := ihx.1 hx
      cases hsc : shortCircuit y c₁ with
      | inl c' =>
        exact ⟨c', (hmemE₁ c').2 ⟨c₁, hc₁, hsc⟩, (shortCircuit_eval_inl hsc).2 ⟨hc₁e, hy⟩⟩
      | inr c' =>
        have hmem : c' ∈ p₁.2 := (hmemR₁ c').2 ⟨c₁, hc₁, hsc⟩
        rw [List.isEmpty_iff.1 hR₁] at hmem
        cases hmem
    · rintro ⟨c, hc, hce⟩
      exact hE₁ c hc hce
  · by_cases hR₂ : p₂.2.isEmpty
    · simp only [res, hR₁, hR₂, ↓reduceIte]
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨c₂, hc₂, hc₂e⟩ := ihy.1 hy
        cases hsc : shortCircuit x c₂ with
        | inl c' =>
          exact ⟨c', (hmemE₂ c').2 ⟨c₂, hc₂, hsc⟩, (shortCircuit_eval_inl hsc).2 ⟨hc₂e, hx⟩⟩
        | inr c' =>
          have hmem : c' ∈ p₂.2 := (hmemR₂ c').2 ⟨c₂, hc₂, hsc⟩
          rw [List.isEmpty_iff.1 hR₂] at hmem
          cases hmem
      · rintro ⟨c, hc, hce⟩
        exact hE₂ c hc hce
    · simp only [res, hR₁, hR₂, ↓reduceIte, Bool.false_eq_true, List.mem_append]
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨c₁, hc₁, hc₁e⟩ := ihx.1 hx
        cases hsc₁ : shortCircuit y c₁ with
        | inl c' =>
          exact ⟨c', Or.inl (Or.inl ((hmemE₁ c').2 ⟨c₁, hc₁, hsc₁⟩)),
            (shortCircuit_eval_inl hsc₁).2 ⟨hc₁e, hy⟩⟩
        | inr c₁' =>
          obtain ⟨c₂, hc₂, hc₂e⟩ := ihy.1 hy
          cases hsc₂ : shortCircuit x c₂ with
          | inl c' =>
            exact ⟨c', Or.inl (Or.inr ((hmemE₂ c').2 ⟨c₂, hc₂, hsc₂⟩)),
              (shortCircuit_eval_inl hsc₂).2 ⟨hc₂e, hx⟩⟩
          | inr c₂' =>
            obtain ⟨hc₁eq, hne₁⟩ := shortCircuit_inr_eq hsc₁
            obtain ⟨hc₂eq, hne₂⟩ := shortCircuit_inr_eq hsc₂
            refine ⟨merge c₁ c₂, Or.inr (mem_cartesianProduct_iff.2
              ⟨c₁, (hmemR₁ c₁).2 ⟨c₁, hc₁, hc₁eq ▸ hsc₁⟩,
               c₂, (hmemR₂ c₂).2 ⟨c₂, hc₂, hc₂eq ▸ hsc₂⟩, rfl⟩), ?_⟩
            exact (merge_eval_of_nonEq hne₁ hne₂).2 ⟨hc₁e, hc₂e⟩
      · rintro ⟨c, (hc | hc) | hc, hce⟩
        · exact hE₁ c hc hce
        · exact hE₂ c hc hce
        · exact hIneq c hc hce

/-- **Soundness of `findConstraints` (real variable)** (Section 3.10, `main.tex:1184-1229`):
the disjunction of the extracted `ConstrainedQuery` branches is logically equivalent to the
original `Query`, including the non-DNF equality short-circuit optimization. -/
theorem findConstraintsReal_eval_iff (v : RealVar) (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) :
    Query.eval ρR ρV q ↔ ∃ cq ∈ findConstraintsReal v q, cq.eval ρR ρV := by
  induction q with
  | atom a =>
    classical
    simp only [findConstraintsReal, Query.eval_atom]
    split_ifs with href
    · cases a <;> simp [ConstrainedQuery.eval]
    · simp [ConstrainedQuery.eval]
  | disj l r ihl ihr =>
    simp only [Query.eval_disj, findConstraintsReal, List.mem_append, ihl, ihr]
    constructor
    · rintro (⟨c, hc, hce⟩ | ⟨c, hc, hce⟩)
      · exact ⟨c, Or.inl hc, hce⟩
      · exact ⟨c, Or.inr hc, hce⟩
    · rintro ⟨c, hc | hc, hce⟩
      · exact Or.inl ⟨c, hc, hce⟩
      · exact Or.inr ⟨c, hc, hce⟩
  | conj l r ihl ihr =>
    rw [Query.eval_conj]
    exact findConstraints_conj_eval_iff ihl ihr

/-- **Soundness of `findConstraints` (vector variable)** (Section 3.10, `main.tex:1184-1229`). -/
theorem findConstraintsVec_eval_iff (v : VectorVar) (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) :
    Query.eval ρR ρV q ↔ ∃ cq ∈ findConstraintsVec v q, cq.eval ρR ρV := by
  induction q with
  | atom a =>
    classical
    simp only [findConstraintsVec, Query.eval_atom]
    split_ifs with href
    · cases a <;> simp [ConstrainedQuery.eval]
    · simp [ConstrainedQuery.eval]
  | disj l r ihl ihr =>
    simp only [Query.eval_disj, findConstraintsVec, List.mem_append, ihl, ihr]
    constructor
    · rintro (⟨c, hc, hce⟩ | ⟨c, hc, hce⟩)
      · exact ⟨c, Or.inl hc, hce⟩
      · exact ⟨c, Or.inr hc, hce⟩
    · rintro ⟨c, hc | hc, hce⟩
      · exact Or.inl ⟨c, hc, hce⟩
      · exact Or.inr ⟨c, hc, hce⟩
  | conj l r ihl ihr =>
    rw [Query.eval_conj]
    exact findConstraints_conj_eval_iff ihl ihr

/-- Whether a `MaybeTrivial Query` references a scalar variable `v`. -/
def MaybeTrivial.referencesReal (v : RealVar) : MaybeTrivial Query → Prop
  | .trivial _ => False
  | .nonTrivial q => Query.referencesReal v q

/-- A trivial query never references a scalar variable `v`. -/
@[simp] theorem MaybeTrivial.referencesReal_trivial (v : RealVar) (b : Bool) :
    (MaybeTrivial.trivial b).referencesReal v = False := by rfl

/-- A non-trivial query references `v` iff its underlying `Query` does. -/
@[simp] theorem MaybeTrivial.referencesReal_nonTrivial (v : RealVar) (q : Query) :
    (MaybeTrivial.nonTrivial q).referencesReal v = Query.referencesReal v q := by rfl

/-- Structural invariant guaranteed by `findConstraintsReal v q` (Section 3.10, `main.tex:1249`):
every `Equality` branch has nonzero coefficient of `v`, every `Inequalities` branch has a
`v`-free remainder `rem` and all inequalities referencing `v`, and every `NoConstraints` branch
is `v`-free. -/
def ConstrainedQuery.ValidReal (v : RealVar) : ConstrainedQuery → Prop
  | .equality (.inl eq) _ => eq.expr.references v
  | .equality (.inr _) _ => False
  | .inequalities ineqs rem =>
      (∀ i ∈ ineqs, i.expr.references v) ∧ ¬ rem.referencesReal v
  | .noConstraints q => ¬ Query.referencesReal v q

/-- Characterization of `ValidReal` on a real-equality branch. -/
theorem ConstrainedQuery.validReal_equality_inl_iff (v : RealVar) (eq : RealEquality)
    (rem : MaybeTrivial Query) :
    (ConstrainedQuery.equality (.inl eq) rem).ValidReal v ↔ eq.expr.references v := by rfl

/-- A vector-equality branch is never `ValidReal`. -/
theorem ConstrainedQuery.not_validReal_equality_inr (v : RealVar) (veq : VectorEquality)
    (rem : MaybeTrivial Query) :
    ¬ (ConstrainedQuery.equality (.inr veq) rem).ValidReal v := by
  intro h; exact h

/-- Characterization of `ValidReal` on an inequality-list branch. -/
theorem ConstrainedQuery.validReal_inequalities_iff (v : RealVar) (ineqs : List RealInequality)
    (rem : MaybeTrivial Query) :
    (ConstrainedQuery.inequalities ineqs rem).ValidReal v ↔
      (∀ i ∈ ineqs, i.expr.references v) ∧ ¬ rem.referencesReal v := by rfl

/-- Characterization of `ValidReal` on an unconstrained branch. -/
theorem ConstrainedQuery.validReal_noConstraints_iff (v : RealVar) (q : Query) :
    (ConstrainedQuery.noConstraints q).ValidReal v ↔ ¬ Query.referencesReal v q := by rfl

/-- Structural invariant guaranteed by `findConstraintsVec v q`. -/
def ConstrainedQuery.ValidVec (v : VectorVar) : ConstrainedQuery → Prop
  | .equality (.inl _) _ => False
  | .equality (.inr veq) _ => veq.expr.references v
  | .inequalities _ _ => False
  | .noConstraints q => ¬ Query.referencesVec v q

/-- A real-equality branch is never `ValidVec`. -/
theorem ConstrainedQuery.not_validVec_equality_inl (v : VectorVar) (eq : RealEquality)
    (rem : MaybeTrivial Query) :
    ¬ (ConstrainedQuery.equality (.inl eq) rem).ValidVec v := by
  intro h; exact h

/-- Characterization of `ValidVec` on a vector-equality branch. -/
theorem ConstrainedQuery.validVec_equality_inr_iff (v : VectorVar) (veq : VectorEquality)
    (rem : MaybeTrivial Query) :
    (ConstrainedQuery.equality (.inr veq) rem).ValidVec v ↔ veq.expr.references v := by rfl

/-- An inequality-list branch is never `ValidVec`. -/
theorem ConstrainedQuery.not_validVec_inequalities (v : VectorVar) (ineqs : List RealInequality)
    (rem : MaybeTrivial Query) :
    ¬ (ConstrainedQuery.inequalities ineqs rem).ValidVec v := by
  intro h; exact h

/-- Characterization of `ValidVec` on an unconstrained branch. -/
theorem ConstrainedQuery.validVec_noConstraints_iff (v : VectorVar) (q : Query) :
    (ConstrainedQuery.noConstraints q).ValidVec v ↔ ¬ Query.referencesVec v q := by rfl

/-- Conjoining two `v`-free `MaybeTrivial Query` values stays `v`-free. -/
theorem andTrivial_not_referencesReal {v : RealVar} {m₁ m₂ : MaybeTrivial Query}
    (h₁ : ¬ m₁.referencesReal v) (h₂ : ¬ m₂.referencesReal v) :
    ¬ (andTrivial .conj m₁ m₂).referencesReal v := by
  cases m₁ with
  | trivial b₁ =>
    cases b₁ with
    | false => simp [MaybeTrivial.referencesReal]
    | true => simpa using h₂
  | nonTrivial q₁ =>
    cases m₂ with
    | trivial b₂ =>
      cases b₂ with
      | false => simp [MaybeTrivial.referencesReal]
      | true => simpa using h₁
    | nonTrivial q₂ =>
      simp only [andTrivial_nonTrivial, MaybeTrivial.referencesReal,
        Query.referencesReal_conj_iff, not_or]
      exact ⟨h₁, h₂⟩

/-- Every branch returned by `findConstraintsReal v q` satisfies `ConstrainedQuery.ValidReal v`
(in particular, the remainder tree of any `Inequalities` branch never references `v`, justifying
`main.tex:1249`). -/
theorem findConstraintsReal_valid (v : RealVar) (q : Query) :
    ∀ cq ∈ findConstraintsReal v q, cq.ValidReal v := by
  induction q with
  | atom a =>
    classical
    intro cq hcq
    simp only [findConstraintsReal] at hcq
    split_ifs at hcq with href
    · cases a with
      | re eq =>
        simp only [List.mem_singleton] at hcq
        subst hcq
        simpa [ConstrainedQuery.ValidReal] using href
      | ri ineq =>
        simp only [List.mem_singleton] at hcq
        subst hcq
        refine ⟨fun i hi => ?_, by simp [MaybeTrivial.referencesReal]⟩
        simp only [List.mem_singleton] at hi
        subst hi
        simpa using href
      | ve veq =>
        simp at href
    · simp only [List.mem_singleton] at hcq
      subst hcq
      simpa [ConstrainedQuery.ValidReal] using href
  | disj l r ihl ihr =>
    intro cq hcq
    simp only [findConstraintsReal, List.mem_append] at hcq
    exact hcq.elim (ihl cq) (ihr cq)
  | conj l r ihl ihr =>
    intro cq hcq
    dsimp only [findConstraintsReal] at hcq
    set p₁ := partitionSum ((findConstraintsReal v l).map (shortCircuit r))
    set p₂ := partitionSum ((findConstraintsReal v r).map (shortCircuit l))
    have hE₁ : ∀ c ∈ p₁.1, c.ValidReal v := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hv := ihl c₀ hc₀
      cases c₀ with
      | equality eq rem =>
        simp only [shortCircuit, Sum.inl.injEq] at hsc
        subst hsc
        cases eq with
        | inl _ => exact hv
        | inr _ => exact hv
      | inequalities _ _ => simp [shortCircuit] at hsc
      | noConstraints _ => simp [shortCircuit] at hsc
    have hE₂ : ∀ c ∈ p₂.1, c.ValidReal v := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hv := ihr c₀ hc₀
      cases c₀ with
      | equality eq rem =>
        simp only [shortCircuit, Sum.inl.injEq] at hsc
        subst hsc
        cases eq with
        | inl _ => exact hv
        | inr _ => exact hv
      | inequalities _ _ => simp [shortCircuit] at hsc
      | noConstraints _ => simp [shortCircuit] at hsc
    have hR₁ : ∀ c ∈ p₁.2, c.ValidReal v ∧ ∀ eq rem, c ≠ .equality eq rem := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      obtain ⟨hceq, hne⟩ := shortCircuit_inr_eq hsc
      rw [hceq]
      exact ⟨ihl c₀ hc₀, hne⟩
    have hR₂ : ∀ c ∈ p₂.2, c.ValidReal v ∧ ∀ eq rem, c ≠ .equality eq rem := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      obtain ⟨hceq, hne⟩ := shortCircuit_inr_eq hsc
      rw [hceq]
      exact ⟨ihr c₀ hc₀, hne⟩
    have hM : ∀ c ∈ cartesianProduct merge p₁.2 p₂.2, c.ValidReal v := by
      intro c hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cartesianProduct_iff.1 hc
      obtain ⟨hv₁, hne₁⟩ := hR₁ c₁ hc₁
      obtain ⟨hv₂, hne₂⟩ := hR₂ c₂ hc₂
      cases c₁ with
      | equality eq rem => exact False.elim (hne₁ eq rem rfl)
      | noConstraints t₁ =>
        cases c₂ with
        | equality eq rem => exact False.elim (hne₂ eq rem rfl)
        | noConstraints t₂ =>
          simp only [merge, ConstrainedQuery.ValidReal, Query.referencesReal_conj_iff, not_or]
          exact ⟨hv₁, hv₂⟩
        | inequalities ineqs₂ t₂ =>
          exact ⟨hv₂.1, andTrivial_not_referencesReal hv₁ hv₂.2⟩
      | inequalities ineqs₁ t₁ =>
        cases c₂ with
        | equality eq rem => exact False.elim (hne₂ eq rem rfl)
        | noConstraints t₂ =>
          exact ⟨hv₁.1, andTrivial_not_referencesReal hv₁.2 hv₂⟩
        | inequalities ineqs₂ t₂ =>
          exact ⟨fun i hi => (List.mem_append.1 hi).elim (hv₁.1 i) (hv₂.1 i),
            andTrivial_not_referencesReal hv₁.2 hv₂.2⟩
    split_ifs at hcq with h₁ h₂
    · exact hE₁ cq hcq
    · exact hE₂ cq hcq
    · simp only [List.mem_append] at hcq
      rcases hcq with (h | h) | h
      · exact hE₁ cq h
      · exact hE₂ cq h
      · exact hM cq h

/-- Every branch returned by `findConstraintsVec v q` satisfies `ConstrainedQuery.ValidVec v`. -/
theorem findConstraintsVec_valid (v : VectorVar) (q : Query) :
    ∀ cq ∈ findConstraintsVec v q, cq.ValidVec v := by
  induction q with
  | atom a =>
    classical
    intro cq hcq
    simp only [findConstraintsVec] at hcq
    split_ifs at hcq with href
    · cases a with
      | ve veq =>
        simp only [List.mem_singleton] at hcq
        subst hcq
        simpa [ConstrainedQuery.ValidVec] using href
      | re _ => simp at href
      | ri _ => simp at href
    · simp only [List.mem_singleton] at hcq
      subst hcq
      simpa [ConstrainedQuery.ValidVec] using href
  | disj l r ihl ihr =>
    intro cq hcq
    simp only [findConstraintsVec, List.mem_append] at hcq
    exact hcq.elim (ihl cq) (ihr cq)
  | conj l r ihl ihr =>
    intro cq hcq
    dsimp only [findConstraintsVec] at hcq
    set p₁ := partitionSum ((findConstraintsVec v l).map (shortCircuit r))
    set p₂ := partitionSum ((findConstraintsVec v r).map (shortCircuit l))
    have hE₁ : ∀ c ∈ p₁.1, c.ValidVec v := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hv := ihl c₀ hc₀
      cases c₀ with
      | equality eq _ =>
        simp only [shortCircuit, Sum.inl.injEq] at hsc
        subst hsc
        cases eq <;> exact hv
      | inequalities _ _ => simp [shortCircuit] at hsc
      | noConstraints _ => simp [shortCircuit] at hsc
    have hE₂ : ∀ c ∈ p₂.1, c.ValidVec v := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hv := ihr c₀ hc₀
      cases c₀ with
      | equality eq _ =>
        simp only [shortCircuit, Sum.inl.injEq] at hsc
        subst hsc
        cases eq <;> exact hv
      | inequalities _ _ => simp [shortCircuit] at hsc
      | noConstraints _ => simp [shortCircuit] at hsc
    have hR₁ : ∀ c ∈ p₁.2, ∃ t, c = .noConstraints t ∧ ¬ Query.referencesVec v t := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      obtain ⟨hceq, hne⟩ := shortCircuit_inr_eq hsc
      have hv := ihl c₀ hc₀
      rw [hceq]
      cases c₀ with
      | equality eq rem => exact False.elim (hne eq rem rfl)
      | inequalities _ _ => exact False.elim hv
      | noConstraints t => exact ⟨t, rfl, hv⟩
    have hR₂ : ∀ c ∈ p₂.2, ∃ t, c = .noConstraints t ∧ ¬ Query.referencesVec v t := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      obtain ⟨hceq, hne⟩ := shortCircuit_inr_eq hsc
      have hv := ihr c₀ hc₀
      rw [hceq]
      cases c₀ with
      | equality eq rem => exact False.elim (hne eq rem rfl)
      | inequalities _ _ => exact False.elim hv
      | noConstraints t => exact ⟨t, rfl, hv⟩
    have hM : ∀ c ∈ cartesianProduct merge p₁.2 p₂.2, c.ValidVec v := by
      intro c hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cartesianProduct_iff.1 hc
      obtain ⟨t₁, rfl, ht₁⟩ := hR₁ c₁ hc₁
      obtain ⟨t₂, rfl, ht₂⟩ := hR₂ c₂ hc₂
      simp only [merge, ConstrainedQuery.ValidVec, Query.referencesVec_conj_iff, not_or]
      exact ⟨ht₁, ht₂⟩
    split_ifs at hcq with h₁ h₂
    · exact hE₁ cq hcq
    · exact hE₂ cq hcq
    · simp only [List.mem_append] at hcq
      rcases hcq with (h | h) | h
      · exact hE₁ cq h
      · exact hE₂ cq h
      · exact hM cq h

/-! ### Variable Scoping Preservation for `findConstraintsReal` / `findConstraintsVec` -/

/-- Variable scoping predicate on an `Assertion`: every referenced scalar variable satisfies
`realOk` and every referenced vector variable of dimension `dim` satisfies `vecOk v dim`. -/
@[expose] def Assertion.Scoped (realOk : RealVar → Prop) (vecOk : VectorVar → ℕ → Prop) :
    Assertion → Prop
  | .re eq => ∀ v, eq.expr.references v → realOk v
  | .ri ineq => ∀ v, ineq.expr.references v → realOk v
  | .ve veq => ∀ v, veq.expr.references v → vecOk v veq.dim

/-- Variable scoping predicate lifted to a `Query`. -/
@[expose] def Query.Scoped (realOk : RealVar → Prop) (vecOk : VectorVar → ℕ → Prop) :
    Query → Prop
  | .atom a => a.Scoped realOk vecOk
  | .conj l r => Query.Scoped realOk vecOk l ∧ Query.Scoped realOk vecOk r
  | .disj l r => Query.Scoped realOk vecOk l ∧ Query.Scoped realOk vecOk r

/-- Variable scoping predicate lifted to `MaybeTrivial Query`. -/
@[expose] def MaybeTrivial.QueryScoped (realOk : RealVar → Prop) (vecOk : VectorVar → ℕ → Prop) :
    MaybeTrivial Query → Prop
  | .trivial _ => True
  | .nonTrivial q => Query.Scoped realOk vecOk q

/-- Every trivial query is trivially scoped under any predicate. -/
@[simp] theorem MaybeTrivial.queryScoped_trivial (realOk : RealVar → Prop)
    (vecOk : VectorVar → ℕ → Prop) (b : Bool) :
    MaybeTrivial.QueryScoped realOk vecOk (.trivial b) ↔ True := Iff.rfl

/-- Scoping of a non-trivial query delegates to `Query.Scoped`. -/
@[simp] theorem MaybeTrivial.queryScoped_nonTrivial (realOk : RealVar → Prop)
    (vecOk : VectorVar → ℕ → Prop) (q : Query) :
    MaybeTrivial.QueryScoped realOk vecOk (.nonTrivial q) ↔ Query.Scoped realOk vecOk q := Iff.rfl

/-- Variable scoping predicate lifted to `ConstrainedQuery`. -/
@[expose] def ConstrainedQuery.Scoped (realOk : RealVar → Prop) (vecOk : VectorVar → ℕ → Prop) :
    ConstrainedQuery → Prop
  | .equality (.inl eq) rem =>
      (∀ v, eq.expr.references v → realOk v) ∧ rem.QueryScoped realOk vecOk
  | .equality (.inr veq) rem =>
      (∀ v, veq.expr.references v → vecOk v veq.dim) ∧ rem.QueryScoped realOk vecOk
  | .inequalities ineqs rem =>
      (∀ i ∈ ineqs, ∀ v, i.expr.references v → realOk v) ∧ rem.QueryScoped realOk vecOk
  | .noConstraints q => Query.Scoped realOk vecOk q

/-- Monotonicity of `Assertion.Scoped` under weaker scope predicates. -/
theorem Assertion.Scoped.mono {r₁ r₂ : RealVar → Prop} {v₁ v₂ : VectorVar → ℕ → Prop}
    (hr : ∀ x, r₁ x → r₂ x) (hv : ∀ x n, v₁ x n → v₂ x n) {a : Assertion}
    (h : a.Scoped r₁ v₁) : a.Scoped r₂ v₂ := by
  cases a with
  | re eq => exact fun x hx => hr x (h x hx)
  | ri ineq => exact fun x hx => hr x (h x hx)
  | ve veq => exact fun x hx => hv x veq.dim (h x hx)

/-- Monotonicity of `Query.Scoped` under weaker scope predicates. -/
theorem Query.Scoped.mono {r₁ r₂ : RealVar → Prop} {v₁ v₂ : VectorVar → ℕ → Prop}
    (hr : ∀ x, r₁ x → r₂ x) (hv : ∀ x n, v₁ x n → v₂ x n) {q : Query}
    (h : Query.Scoped r₁ v₁ q) : Query.Scoped r₂ v₂ q := by
  induction q with
  | atom a => exact Assertion.Scoped.mono hr hv h
  | conj l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | disj l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩

/-- `andTrivial .conj` preserves `MaybeTrivial.QueryScoped`. -/
theorem andTrivial_queryScoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {m₁ m₂ : MaybeTrivial Query}
    (h₁ : m₁.QueryScoped realOk vecOk) (h₂ : m₂.QueryScoped realOk vecOk) :
    (andTrivial .conj m₁ m₂).QueryScoped realOk vecOk := by
  cases m₁ with
  | trivial b =>
    cases b with
    | false => simp [MaybeTrivial.QueryScoped]
    | true => simpa using h₂
  | nonTrivial q₁ =>
    cases m₂ with
    | trivial b =>
      cases b with
      | false => simp [MaybeTrivial.QueryScoped]
      | true => simpa using h₁
    | nonTrivial q₂ =>
      simp only [andTrivial_nonTrivial, MaybeTrivial.QueryScoped]
      exact ⟨h₁, h₂⟩

private theorem shortCircuit_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {q : Query} {cq : ConstrainedQuery} (hq : Query.Scoped realOk vecOk q)
    (hcq : cq.Scoped realOk vecOk) :
    match shortCircuit q cq with
    | .inl c => c.Scoped realOk vecOk
    | .inr c => c.Scoped realOk vecOk := by
  cases cq with
  | equality eq rem =>
    cases eq with
    | inl re => exact ⟨hcq.1, andTrivial_queryScoped hcq.2 hq⟩
    | inr veq => exact ⟨hcq.1, andTrivial_queryScoped hcq.2 hq⟩
  | inequalities _ _ => exact hcq
  | noConstraints _ => exact hcq

private theorem foldr_ineqs_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {ineqs : List RealInequality} {rem : MaybeTrivial Query}
    (hi : ∀ i ∈ ineqs, ∀ v, i.expr.references v → realOk v)
    (hr : rem.QueryScoped realOk vecOk) :
    (ineqs.foldr (fun i acc => andTrivial .conj (.nonTrivial (.atom (.ri i))) acc)
      rem).QueryScoped realOk vecOk := by
  induction ineqs with
  | nil => exact hr
  | cons i is ih =>
    exact andTrivial_queryScoped (hi i List.mem_cons_self)
      (ih fun j hj => hi j (List.mem_cons_of_mem _ hj))

private theorem merge_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    {c₁ c₂ : ConstrainedQuery} (h₁ : c₁.Scoped realOk vecOk) (h₂ : c₂.Scoped realOk vecOk) :
    (merge c₁ c₂).Scoped realOk vecOk := by
  cases c₁ with
  | equality eq₁ rem₁ =>
    cases c₂ with
    | equality eq₂ rem₂ =>
      cases eq₁ <;> cases eq₂ <;>
        exact ⟨h₁.1, andTrivial_queryScoped h₁.2 (andTrivial_queryScoped h₂.1 h₂.2)⟩
    | inequalities ineqs₂ rem₂ =>
      cases eq₁ <;>
        exact ⟨h₁.1, andTrivial_queryScoped h₁.2 (foldr_ineqs_scoped h₂.1 h₂.2)⟩
    | noConstraints q₂ =>
      cases eq₁ <;> exact ⟨h₁.1, andTrivial_queryScoped h₁.2 h₂⟩
  | inequalities ineqs₁ rem₁ =>
    cases c₂ with
    | equality eq₂ rem₂ =>
      cases eq₂ <;>
        exact ⟨h₂.1, andTrivial_queryScoped (foldr_ineqs_scoped h₁.1 h₁.2) h₂.2⟩
    | inequalities ineqs₂ rem₂ =>
      refine ⟨fun i hi => ?_, andTrivial_queryScoped h₁.2 h₂.2⟩
      rcases List.mem_append.1 hi with h | h
      · exact h₁.1 i h
      · exact h₂.1 i h
    | noConstraints q₂ => exact ⟨h₁.1, andTrivial_queryScoped h₁.2 h₂⟩
  | noConstraints q₁ =>
    cases c₂ with
    | equality eq₂ rem₂ =>
      cases eq₂ <;> exact ⟨h₂.1, andTrivial_queryScoped h₁ h₂.2⟩
    | inequalities ineqs₂ rem₂ => exact ⟨h₂.1, andTrivial_queryScoped h₁ h₂.2⟩
    | noConstraints q₂ => exact ⟨h₁, h₂⟩

/-- `findConstraintsReal` preserves variable scoping. -/
theorem findConstraintsReal_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    (v : RealVar) {q : Query} (hq : Query.Scoped realOk vecOk q) :
    ∀ cq ∈ findConstraintsReal v q, cq.Scoped realOk vecOk := by
  induction q with
  | atom a =>
    intro cq hcq
    cases a with
    | re eq =>
      simp only [findConstraintsReal] at hcq
      split_ifs at hcq
      · simp only [List.mem_singleton] at hcq; subst hcq; exact ⟨hq, trivial⟩
      · simp only [List.mem_singleton] at hcq; subst hcq; exact hq
    | ri ineq =>
      simp only [findConstraintsReal] at hcq
      split_ifs at hcq
      · simp only [List.mem_singleton] at hcq; subst hcq
        exact ⟨fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact hq, trivial⟩
      · simp only [List.mem_singleton] at hcq; subst hcq; exact hq
    | ve veq =>
      simp only [findConstraintsReal, ite_self, List.mem_singleton] at hcq
      subst hcq; exact hq
  | disj l r ihl ihr =>
    intro cq hcq
    simp only [findConstraintsReal, List.mem_append] at hcq
    exact hcq.elim (ihl hq.1 cq) (ihr hq.2 cq)
  | conj l r ihl ihr =>
    intro cq hcq
    dsimp only [findConstraintsReal] at hcq
    have h1 : ∀ c ∈ (partitionSum ((findConstraintsReal v l).map (shortCircuit r))).1,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hs := shortCircuit_scoped hq.2 (ihl hq.1 c₀ hc₀)
      rw [hsc] at hs; exact hs
    have h2 : ∀ c ∈ (partitionSum ((findConstraintsReal v r).map (shortCircuit l))).1,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hs := shortCircuit_scoped hq.1 (ihr hq.2 c₀ hc₀)
      rw [hsc] at hs; exact hs
    have hr1 : ∀ c ∈ (partitionSum ((findConstraintsReal v l).map (shortCircuit r))).2,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      have hs := shortCircuit_scoped hq.2 (ihl hq.1 c₀ hc₀)
      rw [hsc] at hs; exact hs
    have hr2 : ∀ c ∈ (partitionSum ((findConstraintsReal v r).map (shortCircuit l))).2,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      have hs := shortCircuit_scoped hq.1 (ihr hq.2 c₀ hc₀)
      rw [hsc] at hs; exact hs
    split_ifs at hcq
    · exact h1 cq hcq
    · exact h2 cq hcq
    · simp only [List.mem_append] at hcq
      rcases hcq with (h | h) | h
      · exact h1 cq h
      · exact h2 cq h
      · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cartesianProduct_iff.1 h
        exact merge_scoped (hr1 c₁ hc₁) (hr2 c₂ hc₂)

/-- `findConstraintsVec` preserves variable scoping. -/
theorem findConstraintsVec_scoped {realOk : RealVar → Prop} {vecOk : VectorVar → ℕ → Prop}
    (v : VectorVar) {q : Query} (hq : Query.Scoped realOk vecOk q) :
    ∀ cq ∈ findConstraintsVec v q, cq.Scoped realOk vecOk := by
  induction q with
  | atom a =>
    intro cq hcq
    cases a with
    | re eq =>
      simp only [findConstraintsVec, ite_self, List.mem_singleton] at hcq
      subst hcq; exact hq
    | ri ineq =>
      simp only [findConstraintsVec, ite_self, List.mem_singleton] at hcq
      subst hcq; exact hq
    | ve veq =>
      simp only [findConstraintsVec] at hcq
      split_ifs at hcq
      · simp only [List.mem_singleton] at hcq; subst hcq; exact ⟨hq, trivial⟩
      · simp only [List.mem_singleton] at hcq; subst hcq; exact hq
  | disj l r ihl ihr =>
    intro cq hcq
    simp only [findConstraintsVec, List.mem_append] at hcq
    exact hcq.elim (ihl hq.1 cq) (ihr hq.2 cq)
  | conj l r ihl ihr =>
    intro cq hcq
    dsimp only [findConstraintsVec] at hcq
    have h1 : ∀ c ∈ (partitionSum ((findConstraintsVec v l).map (shortCircuit r))).1,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hs := shortCircuit_scoped hq.2 (ihl hq.1 c₀ hc₀)
      rw [hsc] at hs; exact hs
    have h2 : ∀ c ∈ (partitionSum ((findConstraintsVec v r).map (shortCircuit l))).1,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_fst.1 hc)
      have hs := shortCircuit_scoped hq.1 (ihr hq.2 c₀ hc₀)
      rw [hsc] at hs; exact hs
    have hr1 : ∀ c ∈ (partitionSum ((findConstraintsVec v l).map (shortCircuit r))).2,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      have hs := shortCircuit_scoped hq.2 (ihl hq.1 c₀ hc₀)
      rw [hsc] at hs; exact hs
    have hr2 : ∀ c ∈ (partitionSum ((findConstraintsVec v r).map (shortCircuit l))).2,
        c.Scoped realOk vecOk := by
      intro c hc
      obtain ⟨c₀, hc₀, hsc⟩ := List.mem_map.1 (mem_partitionSum_snd.1 hc)
      have hs := shortCircuit_scoped hq.1 (ihr hq.2 c₀ hc₀)
      rw [hsc] at hs; exact hs
    split_ifs at hcq
    · exact h1 cq hcq
    · exact h2 cq hcq
    · simp only [List.mem_append] at hcq
      rcases hcq with (h | h) | h
      · exact h1 cq h
      · exact h2 cq h
      · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_cartesianProduct_iff.1 h
        exact merge_scoped (hr1 c₁ hc₁) (hr2 c₂ hc₂)

end Papers.arxiv_2402_01353
