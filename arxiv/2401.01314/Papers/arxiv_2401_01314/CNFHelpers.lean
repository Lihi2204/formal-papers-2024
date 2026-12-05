module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Jastrząb, Frédéric Lardeux, Eric
   Monfroy, "Classifying Words with 3-sort Automata", arXiv:2401.01314,
   https://arxiv.org/abs/2401.01314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2401_01314.Defs

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Propositional Model, Path Equations, and Tseitin CNF Building Blocks (Sections 2.2–2.3)

This module provides the shared propositional-logic and `Cslib.Logic.PL.CNF` infrastructure for
the SAT-based 3-sort NFA inference models in Sections 2.2–2.5 of Jastrząb, Lardeux, and Monfroy,
*Classifying Words with 3-sort Automata* (`arXiv:2401.01314`, `main.tex:340-416`).

## Main definitions

- `automatonOfBoolVars`, `CoreConstraints`: Boolean variable representation of a `k`-state `3NFA`
  and Constraints (1)–(5) (`main.tex:319-373`).
- `clauseNotAnd`, `cnfIff`, `cnfAndIff`, `cnfOrIff`, `cnfDisjPairsIff`, `cnfSomeAnd`: reusable
  Tseitin CNF combinators over `Cslib.Logic.PL.CNF`.
- `coreModelCNF`, `prefixStepCNF`, `suffixStepCNF`: CNF encodings of Constraints (1)–(5),
  prefix Equations (8)–(9), and suffix Equations (10)–(11).

## Main results

- `coreConstraints_iff_isConsistent`: equivalence between Constraints (1)–(5) and `3NFA` sample
  consistency.
- `pathReach_nil_iff`, `pathReach_singleton_iff`, `pathReach_append_singleton_iff`,
  `pathReach_cons_iff`, `pathReach_append_iff`: exact reachability characterizations for
  Equations (6) and (8)–(11) with the repaired identity empty-word condition for Equation (7).
- `literal_pathLambda_unsatisfiable`: counterexample showing that the literal Equation (7)
  `ρ_{λ, q_i, q_j} = True ∀ (i, j) ∈ K²` (`main.tex:387`) renders the prefix-split core+path model
  unsatisfiable on a realizable 2-state sample.
- `eval_coreModelCNF_sound`, `eval_coreModelCNF_complete`, `eval_prefixStepCNF_sound`,
  `eval_prefixStepCNF_complete`, `eval_suffixStepCNF_sound`, `eval_suffixStepCNF_complete`:
  soundness, completeness, and clause bounds for the shared CNF building blocks.
-/

public section

namespace Papers.arxiv_2401_01314

open Cslib.Logic.PL

universe u v

/-! ### Core Propositional Model (Section 2.2, Constraints (1)–(5), `main.tex:340-375`) -/

section CoreModel

variable {α : Type u}

/-- The `k`-state `3NFA` on `Fin k` (with unique initial state `0`) induced by Boolean variables
`a_i` (`F₊`), `r_i` (`F₋`), and `δ_{s, q_i, q_j}` (`main.tex:319-323`). -/
@[expose, simps]
def automatonOfBoolVars {k : ℕ} [NeZero k] (a r : Fin k → Bool)
    (δ : α → Fin k → Fin k → Bool) : ThreeSortNFA α (Fin k) where
  step q s := {q' | δ s q q' = true}
  start := {0}
  accept := {q | a q = true}
  reject := {q | r q = true}

theorem automatonOfBoolVars_hasSingleStart {k : ℕ} [NeZero k] (a r : Fin k → Bool)
    (δ : α → Fin k → Fin k → Bool) :
    (automatonOfBoolVars a r δ).HasSingleStart 0 := by
  rw [ThreeSortNFA.hasSingleStart_iff]
  rfl

/-- Reconstructs a single-start `3NFA` on `Fin k` from its Boolean indicator functions. -/
theorem automatonOfBoolVars_eq_of_hasSingleStart {k : ℕ} [NeZero k]
    (A : ThreeSortNFA α (Fin k)) (hstart : A.HasSingleStart 0)
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    [∀ q s, DecidablePred (· ∈ A.step q s)] :
    automatonOfBoolVars (fun i ↦ decide (i ∈ A.accept)) (fun i ↦ decide (i ∈ A.reject))
      (fun s i j ↦ decide (j ∈ A.step i s)) = A := by
  rw [ThreeSortNFA.hasSingleStart_iff] at hstart
  ext q s
  · simp [automatonOfBoolVars]
  · simp [automatonOfBoolVars, hstart]
  · simp [automatonOfBoolVars]
  · simp [automatonOfBoolVars]

/-- Constraints (1)–(5) of the core `k_3NFA` propositional model (`main.tex:352-373`) given
Boolean path indicators `ρ w i` representing reachability of state `q_i` from `q_1` on word `w`. -/
def CoreConstraints {k : ℕ} (S : Sample α) (a r : Fin k → Bool)
    (ρ : List α → Fin k → Bool) : Prop :=
  (∀ i : Fin k, ¬ (a i = true ∧ r i = true)) ∧
  (∀ w ∈ S.pos, ∃ i : Fin k, ρ w i = true ∧ a i = true) ∧
  (∀ w ∈ S.pos, ∀ i : Fin k, ρ w i = false ∨ r i = false) ∧
  (∀ w ∈ S.neg, ∃ i : Fin k, ρ w i = true ∧ r i = true) ∧
  (∀ w ∈ S.neg, ∀ i : Fin k, ρ w i = false ∨ a i = false)

/-- Equivalence between the core propositional Constraints (1)–(5) (`main.tex:352-373`) and
sample consistency of the induced `k`-state `3NFA`. -/
theorem coreConstraints_iff_isConsistent [DecidableEq α] {k : ℕ} [NeZero k] (S : Sample α)
    (a r : Fin k → Bool) (δ : α → Fin k → Fin k → Bool) (ρ : List α → Fin k → Bool)
    (hρ : ∀ w ∈ S.words, ∀ i : Fin k,
      ρ w i = true ↔ i ∈ (automatonOfBoolVars a r δ).toNFA.evalFrom {0} w) :
    CoreConstraints S a r ρ ↔ S.IsConsistent (automatonOfBoolVars a r δ) := by
  let A := automatonOfBoolVars a r δ
  have hdisj : (∀ i : Fin k, ¬ (a i = true ∧ r i = true)) ↔ Disjoint A.accept A.reject := by
    rw [Set.disjoint_left]
    constructor
    · intro h i ha hr
      exact h i ⟨ha, hr⟩
    · intro h i ⟨ha, hr⟩
      exact h ha hr
  have hposAcc : ∀ w ∈ S.pos,
      (∃ i : Fin k, ρ w i = true ∧ a i = true) ↔ w ∈ A.acceptLanguage := by
    intro w hw
    rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
    have hwS : w ∈ S.words := Sample.mem_words_of_mem_pos hw
    constructor
    · rintro ⟨i, hpi, hai⟩
      exact ⟨i, hai, (hρ w hwS i).mp hpi⟩
    · rintro ⟨i, hai, heval⟩
      exact ⟨i, (hρ w hwS i).mpr heval, hai⟩
  have hposRej : ∀ w ∈ S.pos,
      (∀ i : Fin k, ρ w i = false ∨ r i = false) ↔ w ∉ A.rejectLanguage := by
    intro w hw
    rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
    have hwS : w ∈ S.words := Sample.mem_words_of_mem_pos hw
    constructor
    · intro h ⟨i, hri, heval⟩
      have hpi : ρ w i = true := (hρ w hwS i).mpr heval
      rcases h i with hf | hrf
      · simp [hpi] at hf
      · simp [show r i = true from hri] at hrf
    · intro h i
      by_cases hpi : ρ w i = true
      · right
        cases hri : r i
        · rfl
        · exact absurd ⟨i, hri, (hρ w hwS i).mp hpi⟩ h
      · left
        cases h' : ρ w i <;> simp_all
  have hnegRej : ∀ w ∈ S.neg,
      (∃ i : Fin k, ρ w i = true ∧ r i = true) ↔ w ∈ A.rejectLanguage := by
    intro w hw
    rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
    have hwS : w ∈ S.words := Sample.mem_words_of_mem_neg hw
    constructor
    · rintro ⟨i, hpi, hri⟩
      exact ⟨i, hri, (hρ w hwS i).mp hpi⟩
    · rintro ⟨i, hri, heval⟩
      exact ⟨i, (hρ w hwS i).mpr heval, hri⟩
  have hnegAcc : ∀ w ∈ S.neg,
      (∀ i : Fin k, ρ w i = false ∨ a i = false) ↔ w ∉ A.acceptLanguage := by
    intro w hw
    rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
    have hwS : w ∈ S.words := Sample.mem_words_of_mem_neg hw
    constructor
    · intro h ⟨i, hai, heval⟩
      have hpi : ρ w i = true := (hρ w hwS i).mpr heval
      rcases h i with hf | haf
      · simp [hpi] at hf
      · simp [show a i = true from hai] at haf
    · intro h i
      by_cases hpi : ρ w i = true
      · right
        cases hai : a i
        · rfl
        · exact absurd ⟨i, hai, (hρ w hwS i).mp hpi⟩ h
      · left
        cases h' : ρ w i <;> simp_all
  rw [Sample.isConsistent_iff]
  simp only [CoreConstraints, hdisj]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1,
      fun w hw ↦ ⟨(hposAcc w hw).mp (h2 w hw), (hposRej w hw).mp (h3 w hw)⟩,
      fun w hw ↦ ⟨(hnegRej w hw).mp (h4 w hw), (hnegAcc w hw).mp (h5 w hw)⟩⟩
  · rintro ⟨h1, hpos, hneg⟩
    exact ⟨h1,
      fun w hw ↦ (hposAcc w hw).mpr (hpos w hw).1,
      fun w hw ↦ (hposRej w hw).mpr (hpos w hw).2,
      fun w hw ↦ (hnegRej w hw).mpr (hneg w hw).1,
      fun w hw ↦ (hnegAcc w hw).mpr (hneg w hw).2⟩

end CoreModel

/-! ### Path Building Equations (6)–(11) & Counterexample to Literal Eq. (7) (`main.tex:378-416`) -/

section PathEquations

variable {α : Type u} {Q : Type v}

/-- Repaired Equation (7) (`main.tex:387`): empty-word reachability is the identity relation
`q₁ = q₂` (not universally `True` across all `(q₁, q₂) ∈ K²`). -/
theorem pathReach_nil_iff (A : ThreeSortNFA α Q) (q₁ q₂ : Q) :
    q₂ ∈ A.toNFA.evalFrom {q₁} [] ↔ q₁ = q₂ := by
  simp [NFA.evalFrom_nil, eq_comm]

/-- Equations (8) and (10) (`main.tex:397, 408`): single-symbol reachability equals one transition
step. -/
theorem pathReach_singleton_iff (A : ThreeSortNFA α Q) (q₁ q₂ : Q) (s : α) :
    q₂ ∈ A.toNFA.evalFrom {q₁} [s] ↔ q₂ ∈ A.step q₁ s := by
  simp [NFA.stepSet_singleton]

/-- Equation (9) (`main.tex:401`): recursive prefix reachability for `u = x ++ [s]`. -/
theorem pathReach_append_singleton_iff (A : ThreeSortNFA α Q) (q₁ q₂ : Q)
    (x : List α) (s : α) :
    q₂ ∈ A.toNFA.evalFrom {q₁} (x ++ [s]) ↔
      ∃ j : Q, j ∈ A.toNFA.evalFrom {q₁} x ∧ q₂ ∈ A.step j s := by
  rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]

/-- Equation (11) (`main.tex:413`): recursive suffix reachability for `v = s :: x`. -/
theorem pathReach_cons_iff (A : ThreeSortNFA α Q) (q₁ q₂ : Q) (s : α) (x : List α) :
    q₂ ∈ A.toNFA.evalFrom {q₁} (s :: x) ↔
      ∃ l : Q, l ∈ A.step q₁ s ∧ q₂ ∈ A.toNFA.evalFrom {l} x := by
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]

/-- Equation (6) (`main.tex:382`) with repaired Equation (7): exact hybrid path concatenation
for every split `w = u ++ v` (including `u = []` or `v = []`). -/
theorem pathReach_append_iff (A : ThreeSortNFA α Q) (q₁ q₂ : Q) (u v : List α) :
    q₂ ∈ A.toNFA.evalFrom {q₁} (u ++ v) ↔
      ∃ j : Q, j ∈ A.toNFA.evalFrom {q₁} u ∧ q₂ ∈ A.toNFA.evalFrom {j} v := by
  rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]

/-- Concrete 2-symbol sample `S⁺ = {[0]}, S⁻ = {[1]}` used to test Equation (7). -/
def pathLambdaCounterexampleSample : Sample (Fin 2) where
  pos := {[(0 : Fin 2)]}
  neg := {[(1 : Fin 2)]}

theorem pathLambdaCounterexampleSample_noEmptyWord :
    pathLambdaCounterexampleSample.NoEmptyWord := by
  rw [Sample.noEmptyWord_iff]
  constructor <;> simp [pathLambdaCounterexampleSample]

/-- The sample `S⁺ = {[0]}, S⁻ = {[1]}` admits a genuine 2-state sample-consistent `3NFA` with
unique initial state `0`. -/
theorem exists_consistent_pathLambdaCounterexampleSample :
    ∃ A : ThreeSortNFA (Fin 2) (Fin 2),
      A.HasSingleStart 0 ∧ pathLambdaCounterexampleSample.IsConsistent A := by
  refine ⟨{
    step := fun q s ↦
      if q = 0 ∧ s = 0 then {0}
      else if q = 0 ∧ s = 1 then {1}
      else ∅
    start := {0}
    accept := {0}
    reject := {1}
  }, ?_, ?_⟩
  · rw [ThreeSortNFA.hasSingleStart_iff]
  · rw [Sample.isConsistent_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro q h1 h2
      simp only [Set.mem_singleton_iff] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    · intro w hw
      simp only [pathLambdaCounterexampleSample, Finset.mem_singleton] at hw
      subst hw
      constructor
      · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
        refine ⟨0, Set.mem_singleton 0, ?_⟩
        simp [NFA.stepSet_singleton]
      · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
        rintro ⟨t, ht, heval⟩
        simp only [Set.mem_singleton_iff] at ht
        subst ht
        simp [NFA.stepSet_singleton] at heval
    · intro w hw
      simp only [pathLambdaCounterexampleSample, Finset.mem_singleton] at hw
      subst hw
      constructor
      · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
        refine ⟨1, Set.mem_singleton 1, ?_⟩
        simp [NFA.stepSet_singleton]
      · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
        rintro ⟨t, ht, heval⟩
        simp only [Set.mem_singleton_iff] at ht
        subst ht
        simp [NFA.stepSet_singleton] at heval

/-- **Formalization Note 1 (Disproof of literal Equation (7), `main.tex:387`)**:
If `ρ_{λ, q_j, q_i} = True` is imposed for all `(j, i) ∈ K²` (rather than `j = i`), then under
the prefix-model splitting `w = w · λ` (`main.tex:424`), the concatenated path indicator
`ρ_word w i ↔ ∃ j, ρ_pref w j ∧ ρ_suf λ j i` loses dependence on `i`, making `CoreConstraints`
unsatisfiable for every `k` on the realizable sample `S⁺ = {[0]}, S⁻ = {[1]}`. -/
theorem literal_pathLambda_unsatisfiable (k : ℕ) (a r : Fin k → Bool)
    (ρPref : List (Fin 2) → Fin k → Bool) (ρSufLambda : Fin k → Fin k → Bool)
    (ρWord : List (Fin 2) → Fin k → Bool)
    (hLiteralEq7 : ∀ j i : Fin k, ρSufLambda j i = true)
    (hConcat : ∀ w ∈ pathLambdaCounterexampleSample.words, ∀ i : Fin k,
      ρWord w i = true ↔ ∃ j : Fin k, ρPref w j = true ∧ ρSufLambda j i = true) :
    ¬ CoreConstraints pathLambdaCounterexampleSample a r ρWord := by
  rintro ⟨_, hpos1, hpos2, hneg1, _⟩
  have h0pos : [(0 : Fin 2)] ∈ pathLambdaCounterexampleSample.pos := by
    simp [pathLambdaCounterexampleSample]
  have h1neg : [(1 : Fin 2)] ∈ pathLambdaCounterexampleSample.neg := by
    simp [pathLambdaCounterexampleSample]
  have h0words : [(0 : Fin 2)] ∈ pathLambdaCounterexampleSample.words :=
    Sample.mem_words_of_mem_pos h0pos
  rcases hpos1 [0] h0pos with ⟨i₀, hpi₀, _⟩
  rcases (hConcat [0] h0words i₀).mp hpi₀ with ⟨j₀, hj₀, _⟩
  rcases hneg1 [1] h1neg with ⟨i₁, _, hri₁⟩
  have hall : ρWord [0] i₁ = true :=
    (hConcat [0] h0words i₁).mpr ⟨j₀, hj₀, hLiteralEq7 j₀ i₁⟩
  rcases hpos2 [0] h0pos i₁ with hpf | hrf
  · simp [hall] at hpf
  · simp [hri₁] at hrf

end PathEquations

/-! ### Reusable Tseitin CNF Combinators over `Cslib.Logic.PL.CNF` -/

section TseitinCNF

variable {V : Type*}

/-- Clause `¬(x ∧ y)` = `¬x ∨ ¬y`. -/
def clauseNotAnd (x y : V) : Clause V :=
  [(x, false), (y, false)]

/-- Two clauses encoding `x ↔ y`. -/
def cnfIff (x y : V) : CNF V :=
  [[(x, false), (y, true)], [(y, false), (x, true)]]

/-- Three Tseitin clauses encoding `z ↔ (x ∧ y)`. -/
def cnfAndIff (z x y : V) : CNF V :=
  [[(z, false), (x, true)], [(z, false), (y, true)], [(x, false), (y, false), (z, true)]]

/-- Four Tseitin clauses encoding `z ↔ (x ∧ y ∧ w)`. -/
def cnfAnd3Iff (z x y w : V) : CNF V :=
  [[(z, false), (x, true)], [(z, false), (y, true)], [(z, false), (w, true)],
   [(x, false), (y, false), (w, false), (z, true)]]

/-- `zs.length + 1` clauses encoding `p ↔ ⋁_{z ∈ zs} z`. -/
def cnfOrIff (p : V) (zs : List V) : CNF V :=
  ((p, false) :: zs.map (fun z ↦ (z, true))) :: zs.map (fun z ↦ [(z, false), (p, true)])

/-- `4 * pairs.length + 1` Tseitin clauses encoding `p ↔ ⋁_{(z, x, y) ∈ pairs} (x ∧ y)`. -/
def cnfDisjPairsIff (p : V) (pairs : List (V × V × V)) : CNF V :=
  pairs.flatMap (fun t ↦ cnfAndIff t.1 t.2.1 t.2.2) ++ cnfOrIff p (pairs.map Prod.fst)

/-- `3 * pairs.length + 1` Tseitin clauses encoding `⋁_{(z, x, y) ∈ pairs} (x ∧ y)`. -/
def cnfSomeAnd (pairs : List (V × V × V)) : CNF V :=
  pairs.flatMap (fun t ↦ cnfAndIff t.1 t.2.1 t.2.2) ++ [pairs.map (fun t ↦ (t.1, true))]

/-- `4 * triples.length + 1` Tseitin clauses encoding
`p → ⋁_{(z, x, y, w) ∈ triples} (x ∧ y ∧ w)`. -/
def cnfImpSomeAnd3 (p : V) (triples : List (V × V × V × V)) : CNF V :=
  triples.flatMap (fun t ↦ cnfAnd3Iff t.1 t.2.1 t.2.2.1 t.2.2.2) ++
    [(p, false) :: triples.map (fun t ↦ (t.1, true))]

theorem eval_clauseNotAnd (σ : V → Bool) (x y : V) :
    (clauseNotAnd x y).eval σ = true ↔ ¬ (σ x = true ∧ σ y = true) := by
  simp only [clauseNotAnd, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
  cases hx : σ x <;> cases hy : σ y <;> simp [hx, hy]

theorem eval_cnfIff (σ : V → Bool) (x y : V) :
    (cnfIff x y).eval σ = true ↔ σ x = σ y := by
  simp only [cnfIff, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
  cases hx : σ x <;> cases hy : σ y <;> simp [hx, hy]

theorem eval_cnfAndIff (σ : V → Bool) (z x y : V) :
    (cnfAndIff z x y).eval σ = true ↔ σ z = (σ x && σ y) := by
  simp only [cnfAndIff, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
  cases hz : σ z <;> cases hx : σ x <;> cases hy : σ y <;> simp [hz, hx, hy]

theorem eval_cnfAnd3Iff (σ : V → Bool) (z x y w : V) :
    (cnfAnd3Iff z x y w).eval σ = true ↔ σ z = (σ x && σ y && σ w) := by
  simp only [cnfAnd3Iff, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
  cases hz : σ z <;> cases hx : σ x <;> cases hy : σ y <;> cases hw : σ w <;>
    simp [hz, hx, hy, hw]

theorem eval_cnfOrIff (σ : V → Bool) (p : V) (zs : List V) :
    (cnfOrIff p zs).eval σ = true ↔ (σ p = true ↔ ∃ z ∈ zs, σ z = true) := by
  simp only [cnfOrIff, CNF.eval_cons, CNF.eval_map_eq_true_iff, Bool.and_eq_true,
    Clause.eval_eq_true_iff, List.mem_cons, List.mem_map, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro hp
      rcases h1 with ⟨l, rfl | ⟨z, hz, rfl⟩, hl⟩
      · simp [hp] at hl
      · exact ⟨z, hz, hl⟩
    · rintro ⟨z, hz, hsz⟩
      rcases h2 z hz with ⟨l, rfl | rfl, hl⟩
      · simp [hsz] at hl
      · exact hl
  · intro hiff
    constructor
    · cases hp : σ p
      · exact ⟨(p, false), Or.inl rfl, hp⟩
      · rcases hiff.mp hp with ⟨z, hz, hsz⟩
        exact ⟨(z, true), Or.inr ⟨z, hz, rfl⟩, hsz⟩
    · intro z hz
      cases hsz : σ z
      · exact ⟨(z, false), Or.inl rfl, hsz⟩
      · exact ⟨(p, true), Or.inr rfl, hiff.mpr ⟨z, hz, hsz⟩⟩

theorem eval_cnfDisjPairsIff (σ : V → Bool) (p : V) (pairs : List (V × V × V)) :
    (cnfDisjPairsIff p pairs).eval σ = true ↔
      (∀ t ∈ pairs, σ t.1 = (σ t.2.1 && σ t.2.2)) ∧
      (σ p = true ↔ ∃ t ∈ pairs, σ t.2.1 = true ∧ σ t.2.2 = true) := by
  rw [cnfDisjPairsIff, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_cnfOrIff]
  simp only [eval_cnfAndIff, List.mem_map]
  constructor
  · rintro ⟨hand, hor⟩
    refine ⟨hand, ?_⟩
    rw [hor]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, htz⟩
      rw [hand t ht, Bool.and_eq_true] at htz
      exact ⟨t, ht, htz⟩
    · rintro ⟨t, ht, hx, hy⟩
      refine ⟨t.1, ⟨t, ht, rfl⟩, ?_⟩
      rw [hand t ht, hx, hy]
      rfl
  · rintro ⟨hand, hor⟩
    refine ⟨hand, ?_⟩
    rw [hor]
    constructor
    · rintro ⟨t, ht, hx, hy⟩
      refine ⟨t.1, ⟨t, ht, rfl⟩, ?_⟩
      rw [hand t ht, hx, hy]
      rfl
    · rintro ⟨_, ⟨t, ht, rfl⟩, htz⟩
      rw [hand t ht, Bool.and_eq_true] at htz
      exact ⟨t, ht, htz⟩

theorem eval_cnfSomeAnd (σ : V → Bool) (pairs : List (V × V × V)) :
    (cnfSomeAnd pairs).eval σ = true ↔
      (∀ t ∈ pairs, σ t.1 = (σ t.2.1 && σ t.2.2)) ∧
      (∃ t ∈ pairs, σ t.2.1 = true ∧ σ t.2.2 = true) := by
  rw [cnfSomeAnd, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff]
  simp only [eval_cnfAndIff, List.mem_map]
  constructor
  · rintro ⟨hand, _, ⟨t, ht, rfl⟩, htz⟩
    rw [hand t ht, Bool.and_eq_true] at htz
    exact ⟨hand, t, ht, htz⟩
  · rintro ⟨hand, t, ht, hx, hy⟩
    refine ⟨hand, (t.1, true), ⟨t, ht, rfl⟩, ?_⟩
    rw [hand t ht, hx, hy]
    rfl

theorem eval_cnfImpSomeAnd3 (σ : V → Bool) (p : V) (triples : List (V × V × V × V)) :
    (cnfImpSomeAnd3 p triples).eval σ = true ↔
      (∀ t ∈ triples, σ t.1 = (σ t.2.1 && σ t.2.2.1 && σ t.2.2.2)) ∧
      (σ p = true → ∃ t ∈ triples, σ t.2.1 = true ∧ σ t.2.2.1 = true ∧ σ t.2.2.2 = true) := by
  rw [cnfImpSomeAnd3, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff]
  simp only [eval_cnfAnd3Iff, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨hand, l, rfl | ⟨t, ht, rfl⟩, hl⟩
    · refine ⟨hand, fun hp ↦ ?_⟩
      simp [hp] at hl
    · refine ⟨hand, fun _ ↦ ?_⟩
      rw [hand t ht, Bool.and_eq_true, Bool.and_eq_true] at hl
      exact ⟨t, ht, hl.1.1, hl.1.2, hl.2⟩
  · rintro ⟨hand, himp⟩
    refine ⟨hand, ?_⟩
    cases hp : σ p
    · exact ⟨(p, false), Or.inl rfl, hp⟩
    · rcases himp hp with ⟨t, ht, hx, hy, hw⟩
      refine ⟨(t.1, true), Or.inr ⟨t, ht, rfl⟩, ?_⟩
      rw [hand t ht, hx, hy, hw]
      rfl

theorem length_cnfIff (x y : V) : (cnfIff x y).length = 2 := by rfl

theorem length_cnfAndIff (z x y : V) : (cnfAndIff z x y).length = 3 := by rfl

theorem length_cnfAnd3Iff (z x y w : V) : (cnfAnd3Iff z x y w).length = 4 := by rfl

theorem length_cnfOrIff (p : V) (zs : List V) :
    (cnfOrIff p zs).length = zs.length + 1 := by
  simp [cnfOrIff]

theorem length_cnfDisjPairsIff (p : V) (pairs : List (V × V × V)) :
    (cnfDisjPairsIff p pairs).length = 4 * pairs.length + 1 := by
  simp only [cnfDisjPairsIff, List.length_append, List.length_flatMap, length_cnfAndIff,
    length_cnfOrIff, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem length_cnfSomeAnd (pairs : List (V × V × V)) :
    (cnfSomeAnd pairs).length = 3 * pairs.length + 1 := by
  simp only [cnfSomeAnd, List.length_append, List.length_flatMap, length_cnfAndIff,
    List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem length_cnfImpSomeAnd3 (p : V) (triples : List (V × V × V × V)) :
    (cnfImpSomeAnd3 p triples).length = 4 * triples.length + 1 := by
  simp only [cnfImpSomeAnd3, List.length_append, List.length_flatMap, length_cnfAnd3Iff,
    List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

end TseitinCNF

/-! ### Shared CNF Building Blocks: Core, Prefix Steps, Suffix Steps -/

section SharedCNFBlocks

variable {α : Type u}

/-- Core CNF clauses (Constraints (1)–(5)) parameterized by variable constructors. -/
noncomputable def coreModelCNF {V : Type*} (k : ℕ) (S : Sample α)
    (accVar rejVar : Fin k → V) (wordVar : List α → Fin k → V)
    (auxVar : List α → Fin k → V) : CNF V :=
  ((List.finRange k).map fun i ↦ clauseNotAnd (accVar i) (rejVar i)) ++
  (S.pos.toList.flatMap fun w ↦
    cnfSomeAnd ((List.finRange k).map fun i ↦ (auxVar w i, wordVar w i, accVar i)) ++
    ((List.finRange k).map fun i ↦ clauseNotAnd (wordVar w i) (rejVar i))) ++
  (S.neg.toList.flatMap fun w ↦
    cnfSomeAnd ((List.finRange k).map fun i ↦ (auxVar w i, wordVar w i, rejVar i)) ++
    ((List.finRange k).map fun i ↦ clauseNotAnd (wordVar w i) (accVar i)))

/-- Exact clause count of `coreModelCNF`. -/
theorem length_coreModelCNF {V : Type*} (k : ℕ) (S : Sample α)
    (accVar rejVar : Fin k → V) (wordVar auxVar : List α → Fin k → V) :
    (coreModelCNF k S accVar rejVar wordVar auxVar).length =
      k + (4 * k + 1) * (S.pos.card + S.neg.card) := by
  simp only [coreModelCNF, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, length_cnfSomeAnd, List.map_const', List.sum_replicate,
    smul_eq_mul, Finset.length_toList]
  ring

/-- Soundness of `coreModelCNF`: any satisfying assignment satisfies `CoreConstraints`. -/
theorem eval_coreModelCNF_sound {V : Type*} {k : ℕ} {S : Sample α}
    {accVar rejVar : Fin k → V} {wordVar auxVar : List α → Fin k → V} {σ : V → Bool}
    (hcore : (coreModelCNF k S accVar rejVar wordVar auxVar).eval σ = true) :
    CoreConstraints S (fun i ↦ σ (accVar i)) (fun i ↦ σ (rejVar i))
      (fun w i ↦ σ (wordVar w i)) := by
  rw [coreModelCNF, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true] at hcore
  rcases hcore with ⟨⟨h1, h2⟩, h3⟩
  rw [CNF.eval_map_eq_true_iff] at h1
  rw [CNF.eval_flatMap_eq_true_iff] at h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (eval_clauseNotAnd σ (accVar i) (rejVar i)).mp (h1 i (List.mem_finRange i))
  · intro w hw
    have hw' := h2 w (Finset.mem_toList.mpr hw)
    rw [CNF.eval_append, Bool.and_eq_true, eval_cnfSomeAnd] at hw'
    rcases hw'.1.2 with ⟨t, ht, hp, ha⟩
    rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
    exact ⟨i, hp, ha⟩
  · intro w hw i
    have hw' := h2 w (Finset.mem_toList.mpr hw)
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff] at hw'
    have hna := (eval_clauseNotAnd σ (wordVar w i) (rejVar i)).mp (hw'.2 i (List.mem_finRange i))
    cases hp : σ (wordVar w i) <;> cases hr : σ (rejVar i) <;> simp_all
  · intro w hw
    have hw' := h3 w (Finset.mem_toList.mpr hw)
    rw [CNF.eval_append, Bool.and_eq_true, eval_cnfSomeAnd] at hw'
    rcases hw'.1.2 with ⟨t, ht, hp, hr⟩
    rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
    exact ⟨i, hp, hr⟩
  · intro w hw i
    have hw' := h3 w (Finset.mem_toList.mpr hw)
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff] at hw'
    have hna := (eval_clauseNotAnd σ (wordVar w i) (accVar i)).mp (hw'.2 i (List.mem_finRange i))
    cases hp : σ (wordVar w i) <;> cases ha : σ (accVar i) <;> simp_all

/-- Completeness of `coreModelCNF`: `CoreConstraints` plus exact Tseitin witness values satisfy
`coreModelCNF`. -/
theorem eval_coreModelCNF_complete {V : Type*} {k : ℕ} {S : Sample α}
    {accVar rejVar : Fin k → V} {wordVar auxVar : List α → Fin k → V} {σ : V → Bool}
    (hcore : CoreConstraints S (fun i ↦ σ (accVar i)) (fun i ↦ σ (rejVar i))
      (fun w i ↦ σ (wordVar w i)))
    (hauxPos : ∀ w ∈ S.pos, ∀ i : Fin k,
      σ (auxVar w i) = (σ (wordVar w i) && σ (accVar i)))
    (hauxNeg : ∀ w ∈ S.neg, ∀ i : Fin k,
      σ (auxVar w i) = (σ (wordVar w i) && σ (rejVar i))) :
    (coreModelCNF k S accVar rejVar wordVar auxVar).eval σ = true := by
  rw [coreModelCNF, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
    CNF.eval_map_eq_true_iff, CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i _
    exact (eval_clauseNotAnd σ (accVar i) (rejVar i)).mpr (hcore.1 i)
  · intro w hw
    have hw' : w ∈ S.pos := Finset.mem_toList.mp hw
    rw [CNF.eval_append, Bool.and_eq_true, eval_cnfSomeAnd, CNF.eval_map_eq_true_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      exact hauxPos w hw' i
    · rcases hcore.2.1 w hw' with ⟨i, hp, ha⟩
      exact ⟨(auxVar w i, wordVar w i, accVar i),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hp, ha⟩
    · intro i _
      rw [eval_clauseNotAnd]
      rcases hcore.2.2.1 w hw' i with hpf | hrf
      · simp [hpf]
      · simp [hrf]
  · intro w hw
    have hw' : w ∈ S.neg := Finset.mem_toList.mp hw
    rw [CNF.eval_append, Bool.and_eq_true, eval_cnfSomeAnd, CNF.eval_map_eq_true_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      exact hauxNeg w hw' i
    · rcases hcore.2.2.2.1 w hw' with ⟨i, hp, hr⟩
      exact ⟨(auxVar w i, wordVar w i, rejVar i),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hp, hr⟩
    · intro i _
      rw [eval_clauseNotAnd]
      rcases hcore.2.2.2.2 w hw' i with hpf | haf
      · simp [hpf]
      · simp [haf]

/-- Prefix-building clauses (Equations (8)–(9), `main.tex:397, 401`) for one non-empty prefix
`u ∈ Pref(S) \ {λ}`. -/
def prefixStepCNF {V : Type*} (k : ℕ) [NeZero k]
    (transVar : α → Fin k → Fin k → V) (prefVar : List α → Fin k → V)
    (stepVar : List α → Fin k → Fin k → V) (u : List α) : CNF V :=
  match u.reverse with
  | [] => []
  | [s] =>
      (List.finRange k).flatMap fun i ↦ cnfIff (transVar s 0 i) (prefVar u i)
  | s :: xRev =>
      (List.finRange k).flatMap fun i ↦
        cnfDisjPairsIff (prefVar u i)
          ((List.finRange k).map fun j ↦ (stepVar u j i, prefVar xRev.reverse j, transVar s j i))

theorem length_prefixStepCNF_le {V : Type*} (k : ℕ) [NeZero k]
    (transVar : α → Fin k → Fin k → V) (prefVar : List α → Fin k → V)
    (stepVar : List α → Fin k → Fin k → V) (u : List α) :
    (prefixStepCNF k transVar prefVar stepVar u).length ≤ (4 * k + 1) * k := by
  unfold prefixStepCNF
  cases hrev : u.reverse with
  | nil => simp
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [List.length_flatMap, length_cnfIff, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      nlinarith
    | cons _ _ =>
      simp only [List.length_flatMap, length_cnfDisjPairsIff, List.length_map,
        List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
      ring_nf
      exact le_rfl

/-- Soundness of recursive prefix clauses (Equations (8)–(9)). -/
theorem eval_prefixStepCNF_sound [DecidableEq α] {V : Type*} {k : ℕ} [NeZero k]
    {W : Finset (List α)} {transVar : α → Fin k → Fin k → V} {prefVar : List α → Fin k → V}
    {stepVar : List α → Fin k → Fin k → V} {σ : V → Bool}
    (hsteps : ∀ u ∈ Sample.nonemptyPrefixes W,
      (prefixStepCNF k transVar prefVar stepVar u).eval σ = true)
    (a r : Fin k → Bool) :
    ∀ u ∈ Sample.nonemptyPrefixes W, ∀ i : Fin k,
      σ (prefVar u i) = true ↔
        i ∈ (automatonOfBoolVars a r (fun s p q ↦ σ (transVar s p q))).toNFA.evalFrom {0} u := by
  intro u
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro hu i
    have hne : u ≠ [] := (Sample.mem_nonemptyPrefixes_iff.mp hu).1
    have hstep := hsteps u hu
    unfold prefixStepCNF at hstep
    cases hrev : u.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
    | cons s rest =>
      rw [hrev] at hstep
      have hu_eq : u = rest.reverse ++ [s] := by
        have := congrArg List.reverse hrev
        simpa using this
      cases rest with
      | nil =>
        have hu_s : u = [s] := by simpa using hu_eq
        rw [hu_s, pathReach_singleton_iff]
        simp only [CNF.eval_flatMap_eq_true_iff, eval_cnfIff] at hstep
        have hi := hstep i (List.mem_finRange i)
        rw [hu_s] at hi
        change σ (prefVar [s] i) = true ↔ σ (transVar s 0 i) = true
        rw [hi]
      | cons s' rest' =>
        let x := (s' :: rest').reverse
        have hu_xs : u = x ++ [s] := hu_eq
        have hx_ne : x ≠ [] := by simp [x]
        have hx_mem : x ∈ Sample.nonemptyPrefixes W := by
          rw [Sample.mem_nonemptyPrefixes_iff] at hu ⊢
          rcases hu with ⟨_, w, hw, hpref⟩
          refine ⟨hx_ne, w, hw, ?_⟩
          exact (List.prefix_append x [s]).trans (hu_xs ▸ hpref)
        have hx_len : x.length < n := by
          have : u.length = x.length + 1 := by simp [hu_xs]
          omega
        simp only [CNF.eval_flatMap_eq_true_iff, eval_cnfDisjPairsIff] at hstep
        have hi := (hstep i (List.mem_finRange i)).2
        rw [hu_xs, pathReach_append_singleton_iff]
        rw [hu_xs] at hi
        rw [hi]
        constructor
        · rintro ⟨_, ht, hpx, htr⟩
          rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
          exact ⟨j, (ih x.length hx_len x rfl hx_mem j).mp hpx, htr⟩
        · rintro ⟨j, hpx, htr⟩
          refine ⟨(stepVar (x ++ [s]) j i, prefVar x j, transVar s j i),
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_, htr⟩
          exact (ih x.length hx_len x rfl hx_mem j).mpr hpx

/-- Completeness of recursive prefix clauses (Equations (8)–(9)). -/
theorem eval_prefixStepCNF_complete {V : Type*} {k : ℕ} [NeZero k]
    {transVar : α → Fin k → Fin k → V} {prefVar : List α → Fin k → V}
    {stepVar : List α → Fin k → Fin k → V} {σ : V → Bool} (A : ThreeSortNFA α (Fin k))
    (hδ : ∀ s i j, σ (transVar s i j) = true ↔ j ∈ A.step i s)
    (hρ : ∀ u i, σ (prefVar u i) = true ↔ i ∈ A.toNFA.evalFrom {0} u)
    (haux : ∀ u s xRev j i, u.reverse = s :: xRev → xRev ≠ [] →
      σ (stepVar u j i) = (σ (prefVar xRev.reverse j) && σ (transVar s j i)))
    (u : List α) :
    (prefixStepCNF k transVar prefVar stepVar u).eval σ = true := by
  unfold prefixStepCNF
  cases hrev : u.reverse with
  | nil => exact CNF.eval_nil σ
  | cons s rest =>
    have hu_eq : u = rest.reverse ++ [s] := by
      have := congrArg List.reverse hrev
      simpa using this
    cases rest with
    | nil =>
      have hu_s : u = [s] := by simpa using hu_eq
      rw [CNF.eval_flatMap_eq_true_iff]
      intro i _
      rw [eval_cnfIff, Bool.eq_iff_iff, hδ, hρ, hu_s, pathReach_singleton_iff]
    | cons s' rest' =>
      rw [CNF.eval_flatMap_eq_true_iff]
      intro i _
      rw [eval_cnfDisjPairsIff]
      constructor
      · intro t ht
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        exact haux u s (s' :: rest') j i hrev (List.cons_ne_nil s' rest')
      · rw [hρ]
        have hstep_iff : i ∈ A.toNFA.evalFrom {0} u ↔
            ∃ j : Fin k, j ∈ A.toNFA.evalFrom {0} (s' :: rest').reverse ∧ i ∈ A.step j s := by
          rw [hu_eq, pathReach_append_singleton_iff]
        rw [hstep_iff]
        constructor
        · rintro ⟨j, hj, hstep⟩
          exact ⟨(stepVar u j i, prefVar (s' :: rest').reverse j, transVar s j i),
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
            (hρ _ j).mpr hj, (hδ s j i).mpr hstep⟩
        · rintro ⟨t, ht, hj, hstep⟩
          rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
          exact ⟨j, (hρ _ j).mp hj, (hδ s j i).mp hstep⟩

/-- Suffix-building clauses (Equations (10)–(11), `main.tex:408, 413`) for one non-empty suffix
`v ∈ Suf(S) \ {λ}`. -/
def suffixStepCNF {V : Type*} (k : ℕ)
    (transVar : α → Fin k → Fin k → V) (sufVar : List α → Fin k → Fin k → V)
    (stepVar : List α → Fin k → Fin k → Fin k → V) (v : List α) : CNF V :=
  match v with
  | [] => []
  | [s] =>
      (List.finRange k).flatMap fun i ↦
        (List.finRange k).flatMap fun j ↦ cnfIff (transVar s i j) (sufVar [s] i j)
  | s :: x@(_ :: _) =>
      (List.finRange k).flatMap fun i ↦
        (List.finRange k).flatMap fun j ↦
          cnfDisjPairsIff (sufVar (s :: x) i j)
            ((List.finRange k).map fun l ↦ (stepVar (s :: x) i l j, transVar s i l, sufVar x l j))

theorem length_suffixStepCNF_le {V : Type*} (k : ℕ) [NeZero k]
    (transVar : α → Fin k → Fin k → V) (sufVar : List α → Fin k → Fin k → V)
    (stepVar : List α → Fin k → Fin k → Fin k → V) (v : List α) :
    (suffixStepCNF k transVar sufVar stepVar v).length ≤ (4 * k + 1) * k ^ 2 := by
  unfold suffixStepCNF
  cases v with
  | nil => simp
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [List.length_flatMap, length_cnfIff, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      nlinarith
    | cons _ _ =>
      simp only [List.length_flatMap, length_cnfDisjPairsIff, List.length_map,
        List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
      ring_nf
      exact le_rfl

/-- Soundness of recursive suffix clauses (Equations (10)–(11)). -/
theorem eval_suffixStepCNF_sound [DecidableEq α] {V : Type*} {k : ℕ} [NeZero k]
    {W : Finset (List α)} {transVar : α → Fin k → Fin k → V}
    {sufVar : List α → Fin k → Fin k → V}
    {stepVar : List α → Fin k → Fin k → Fin k → V} {σ : V → Bool}
    (hsteps : ∀ v ∈ Sample.nonemptySuffixes W,
      (suffixStepCNF k transVar sufVar stepVar v).eval σ = true)
    (a r : Fin k → Bool) :
    ∀ v ∈ Sample.nonemptySuffixes W, ∀ i j : Fin k,
      σ (sufVar v i j) = true ↔
        j ∈ (automatonOfBoolVars a r (fun s p q ↦ σ (transVar s p q))).toNFA.evalFrom {i} v := by
  intro v
  induction v with
  | nil =>
    intro hv
    exact absurd rfl (Sample.mem_nonemptySuffixes_iff.mp hv).1
  | cons s rest ih =>
    intro hv i j
    have hstep := hsteps (s :: rest) hv
    cases rest with
    | nil =>
      rw [pathReach_singleton_iff]
      simp only [suffixStepCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfIff] at hstep
      have hij := hstep i (List.mem_finRange i) j (List.mem_finRange j)
      change σ (sufVar [s] i j) = true ↔ σ (transVar s i j) = true
      rw [hij]
    | cons s' rest' =>
      have hx_mem : (s' :: rest') ∈ Sample.nonemptySuffixes W := by
        rw [Sample.mem_nonemptySuffixes_iff] at hv ⊢
        rcases hv with ⟨_, w, hw, hsuf⟩
        exact ⟨List.cons_ne_nil s' rest', w, hw, (List.suffix_cons s (s' :: rest')).trans hsuf⟩
      simp only [suffixStepCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfDisjPairsIff] at hstep
      have hij := (hstep i (List.mem_finRange i) j (List.mem_finRange j)).2
      rw [pathReach_cons_iff, hij]
      constructor
      · rintro ⟨_, ht, htr, hsuf⟩
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        exact ⟨l, htr, (ih hx_mem l j).mp hsuf⟩
      · rintro ⟨l, htr, hsuf⟩
        refine ⟨(stepVar (s :: s' :: rest') i l j, transVar s i l, sufVar (s' :: rest') l j),
          List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩, htr, ?_⟩
        exact (ih hx_mem l j).mpr hsuf

/-- Completeness of recursive suffix clauses (Equations (10)–(11)). -/
theorem eval_suffixStepCNF_complete {V : Type*} {k : ℕ}
    {transVar : α → Fin k → Fin k → V} {sufVar : List α → Fin k → Fin k → V}
    {stepVar : List α → Fin k → Fin k → Fin k → V} {σ : V → Bool} (A : ThreeSortNFA α (Fin k))
    (hδ : ∀ s i j, σ (transVar s i j) = true ↔ j ∈ A.step i s)
    (hρ : ∀ v i j, σ (sufVar v i j) = true ↔ j ∈ A.toNFA.evalFrom {i} v)
    (haux : ∀ s x i l j, x ≠ [] →
      σ (stepVar (s :: x) i l j) = (σ (transVar s i l) && σ (sufVar x l j)))
    (v : List α) :
    (suffixStepCNF k transVar sufVar stepVar v).eval σ = true := by
  cases v with
  | nil => exact CNF.eval_nil σ
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [suffixStepCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfIff]
      intro i _ j _
      rw [Bool.eq_iff_iff, hδ, hρ, pathReach_singleton_iff]
    | cons s' rest' =>
      simp only [suffixStepCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfDisjPairsIff]
      intro i _ j _
      constructor
      · intro t ht
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        exact haux s (s' :: rest') i l j (List.cons_ne_nil s' rest')
      · rw [hρ, pathReach_cons_iff]
        constructor
        · rintro ⟨l, htr, hsuf⟩
          exact ⟨(stepVar (s :: s' :: rest') i l j, transVar s i l, sufVar (s' :: rest') l j),
            List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩,
            (hδ s i l).mpr htr, (hρ _ l j).mpr hsuf⟩
        · rintro ⟨t, ht, htr, hsuf⟩
          rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
          exact ⟨l, (hδ s i l).mp htr, (hρ _ l j).mp hsuf⟩

end SharedCNFBlocks

end Papers.arxiv_2401_01314
