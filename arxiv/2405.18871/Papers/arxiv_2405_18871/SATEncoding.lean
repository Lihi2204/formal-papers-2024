module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_18871.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# SAT Encoding for Minimal Separating DFAs

This file formalises the propositional SAT encoding of Appendix B.1 (`main.tex:635-683`,
constraints D1–D5 and Theorem 4) and the parity-game safety/co-safety encoding of Appendix C.2
(`main.tex:910-946`, constraints P1–P7), reusing `Cslib.Logic.PL.CNF` from
`CslibFrontier.Logics.Propositional.CNF`.

## Main definitions

* `Papers.arxiv_2405_18871.MinVar`: Propositional variables `e_{i,a,j}`, `f_i`, `d_{p,i}`.
* `Papers.arxiv_2405_18871.phiN`: CNF formula `φ^N_n` encoding constraints D1–D5.
* `Papers.arxiv_2405_18871.extractDFA`: Extraction of an `n`-state complete DFA from a
  satisfying assignment of `phiN`.
* `Papers.arxiv_2405_18871.phiSafety`: CNF formula encoding the parity-game safety/co-safety
  constraints P1–P7 (`main.tex:924-942`).

## Main results

* `Papers.arxiv_2405_18871.phiN_satisfiable_iff`: **Theorem 4** (`main.tex:677-680`):
  `φ^N_n` is satisfiable iff there exists a complete `n`-state separating DFA for `N`.
* `Papers.arxiv_2405_18871.phiN_length_le`: Explicit `O(n^3 |α| + n^2 |Q| |α|)` clause-count
  bound (`main.tex:682`).
* `Papers.arxiv_2405_18871.eval_phiSafety_eq_true_iff`: Semantic characterisation of the
  parity-game safety/co-safety constraints P1–P7.
-/

public section

namespace Papers.arxiv_2405_18871

open Cslib.Logic.PL

universe u v

/-! ### Propositional Variables and Constraints D1–D5 (Appendix B.1) -/

/-- Propositional variables of the SAT encoding `φ^N_n` (`main.tex:644-648, 662`):
* `edge i a j` represents `e_{i,a,j}` (transition `i --a--> j` in the candidate DFA),
* `accept i` represents `f_i` (state `i` is accepting),
* `prod p i` represents `d_{p,i}` (product reachability of `(p, i)`). -/
inductive MinVar (Q : Type v) (α : Type u) (n : ℕ) where
  | edge (i : Fin n) (a : α) (j : Fin n)
  | accept (i : Fin n)
  | prod (p : Q) (i : Fin n)
  deriving DecidableEq

/-- D1 (Determinism, `main.tex:655`): `¬e_{i,a,j} ∨ ¬e_{i,a,k}` for `0 ≤ j < k < n`. -/
@[expose] noncomputable def clausesD1 (Q : Type v) (α : Type u) [Fintype α] (n : ℕ) :
    CNF (MinVar Q α n) :=
  (List.finRange n).flatMap fun i ↦
    (Finset.univ : Finset α).toList.flatMap fun a ↦
      (List.finRange n).flatMap fun j ↦
        ((List.finRange n).filter (fun k ↦ j < k)).map fun k ↦
          [(MinVar.edge i a j, false), (MinVar.edge i a k, false)]

/-- D2 (Completeness, `main.tex:658`): `⋁_{0 ≤ j < n} e_{i,a,j}` for each `i` and `a`. -/
@[expose] noncomputable def clausesD2 (Q : Type v) (α : Type u) [Fintype α] (n : ℕ) :
    CNF (MinVar Q α n) :=
  (List.finRange n).flatMap fun i ↦
    (Finset.univ : Finset α).toList.map fun a ↦
      (List.finRange n).map fun j ↦ (MinVar.edge i a j, true)

/-- D3 (Initial condition, `main.tex:666`): `d_{ι, 0}` for every `ι ∈ N.starts`. -/
@[expose] noncomputable def clausesD3 {Q : Type v} {α : Type u} [Fintype Q]
    (N : Multi3DFA α Q) (n : ℕ) (hn : 0 < n) : CNF (MinVar Q α n) :=
  let _ := Classical.decPred (· ∈ N.starts)
  (Finset.univ.filter (· ∈ N.starts)).toList.map fun p ↦
    [(MinVar.prod p ⟨0, hn⟩, true)]

/-- D4.1 (Accepting states, `main.tex:669`): `d_{p,i} ⇒ f_i` for `p ∈ N.accept`. -/
@[expose] noncomputable def clausesD4_1 {Q : Type v} {α : Type u} [Fintype Q]
    (N : Multi3DFA α Q) (n : ℕ) : CNF (MinVar Q α n) :=
  let _ := Classical.decPred (· ∈ N.accept)
  (List.finRange n).flatMap fun i ↦
    (Finset.univ.filter (· ∈ N.accept)).toList.map fun p ↦
      [(MinVar.prod p i, false), (MinVar.accept i, true)]

/-- D4.2 (Rejecting states, `main.tex:670`): `d_{p,i} ⇒ ¬f_i` for `p ∈ N.reject`. -/
@[expose] noncomputable def clausesD4_2 {Q : Type v} {α : Type u} [Fintype Q]
    (N : Multi3DFA α Q) (n : ℕ) : CNF (MinVar Q α n) :=
  let _ := Classical.decPred (· ∈ N.reject)
  (List.finRange n).flatMap fun i ↦
    (Finset.univ.filter (· ∈ N.reject)).toList.map fun p ↦
      [(MinVar.prod p i, false), (MinVar.accept i, false)]

/-- D5 (Transition relation, `main.tex:673`): `d_{p,i} ∧ e_{i,a,j} ⇒ d_{p',j}` whenever
`N.step p a = some p'`. -/
@[expose] noncomputable def clausesD5 {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    (N : Multi3DFA α Q) (n : ℕ) : CNF (MinVar Q α n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      (Finset.univ : Finset Q).toList.flatMap fun p ↦
        (Finset.univ : Finset α).toList.flatMap fun a ↦
          match N.step p a with
          | some p' => [Clause.imp [MinVar.prod p i, MinVar.edge i a j] (MinVar.prod p' j)]
          | none => []

/-- Full CNF formula `φ^N_n` combining D1, D2, D3, D4.1, D4.2, and D5 (`main.tex:675`). -/
@[expose] noncomputable def phiN {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    (N : Multi3DFA α Q) (n : ℕ) (hn : 0 < n) : CNF (MinVar Q α n) :=
  clausesD1 Q α n ++ clausesD2 Q α n ++ clausesD3 N n hn ++
    clausesD4_1 N n ++ clausesD4_2 N n ++ clausesD5 N n

/-! ### Semantic Characterisation of D1–D5 -/

theorem eval_clausesD1_eq_true_iff {Q : Type v} {α : Type u} [Fintype α] {n : ℕ}
    (σ : MinVar Q α n → Bool) :
    (clausesD1 Q α n).eval σ = true ↔
      ∀ (i : Fin n) (a : α) (j k : Fin n), j < k →
        σ (MinVar.edge i a j) = true → σ (MinVar.edge i a k) = false := by
  simp only [clausesD1, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Finset.mem_univ, List.mem_filter, decide_eq_true_eq, true_and,
    forall_const, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h i a j k hjk hj
    rcases h i a j k hjk with h1 | h2
    · rw [hj] at h1; cases h1
    · exact h2
  · intro h i a j k hjk
    cases hj : σ (MinVar.edge i a j)
    · exact Or.inl rfl
    · exact Or.inr (h i a j k hjk hj)

theorem eval_clausesD2_eq_true_iff {Q : Type v} {α : Type u} [Fintype α] {n : ℕ}
    (σ : MinVar Q α n → Bool) :
    (clausesD2 Q α n).eval σ = true ↔
      ∀ (i : Fin n) (a : α), ∃ j : Fin n, σ (MinVar.edge i a j) = true := by
  simp only [clausesD2, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Finset.mem_univ, forall_const, Clause.eval_eq_true_iff, List.mem_map,
    true_and, exists_exists_eq_and]

theorem eval_clausesD3_eq_true_iff {Q : Type v} {α : Type u} [Fintype Q]
    {N : Multi3DFA α Q} {n : ℕ} {hn : 0 < n} (σ : MinVar Q α n → Bool) :
    (clausesD3 N n hn).eval σ = true ↔
      ∀ p ∈ N.starts, σ (MinVar.prod p ⟨0, hn⟩) = true := by
  simp only [clausesD3, CNF.eval_map_eq_true_iff, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left]

theorem eval_clausesD4_1_eq_true_iff {Q : Type v} {α : Type u} [Fintype Q]
    {N : Multi3DFA α Q} {n : ℕ} (σ : MinVar Q α n → Bool) :
    (clausesD4_1 N n).eval σ = true ↔
      ∀ (i : Fin n) (p : Q), p ∈ N.accept →
        σ (MinVar.prod p i) = true → σ (MinVar.accept i) = true := by
  simp only [clausesD4_1, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, forall_const,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · intro h i p hp hpi
    rcases h i p hp with h1 | h2
    · rw [hpi] at h1; cases h1
    · exact h2
  · intro h i p hp
    cases hpi : σ (MinVar.prod p i)
    · exact Or.inl rfl
    · exact Or.inr (h i p hp hpi)

theorem eval_clausesD4_2_eq_true_iff {Q : Type v} {α : Type u} [Fintype Q]
    {N : Multi3DFA α Q} {n : ℕ} (σ : MinVar Q α n → Bool) :
    (clausesD4_2 N n).eval σ = true ↔
      ∀ (i : Fin n) (p : Q), p ∈ N.reject →
        σ (MinVar.prod p i) = true → σ (MinVar.accept i) = false := by
  simp only [clausesD4_2, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, forall_const,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · intro h i p hp hpi
    rcases h i p hp with h1 | h2
    · rw [hpi] at h1; cases h1
    · exact h2
  · intro h i p hp
    cases hpi : σ (MinVar.prod p i)
    · exact Or.inl rfl
    · exact Or.inr (h i p hp hpi)

theorem eval_clausesD5_eq_true_iff {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    {N : Multi3DFA α Q} {n : ℕ} (σ : MinVar Q α n → Bool) :
    (clausesD5 N n).eval σ = true ↔
      ∀ (i j : Fin n) (p p' : Q) (a : α),
        N.step p a = some p' →
        σ (MinVar.prod p i) = true →
        σ (MinVar.edge i a j) = true →
        σ (MinVar.prod p' j) = true := by
  simp only [clausesD5, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList,
    Finset.mem_univ, forall_const]
  constructor
  · intro h i j p p' a hstep hpi heij
    have h1 := h i j p a
    rw [hstep] at h1
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
    exact h1 ⟨hpi, heij⟩
  · intro h i j p a
    cases hstep : N.step p a with
    | none => exact CNF.eval_nil σ
    | some p' =>
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      intro ⟨hpi, heij⟩
      exact h i j p p' a hstep hpi heij

theorem eval_phiN_eq_true_iff {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    {N : Multi3DFA α Q} {n : ℕ} {hn : 0 < n} (σ : MinVar Q α n → Bool) :
    (phiN N n hn).eval σ = true ↔
      (clausesD1 Q α n).eval σ = true ∧
      (clausesD2 Q α n).eval σ = true ∧
      (clausesD3 N n hn).eval σ = true ∧
      (clausesD4_1 N n).eval σ = true ∧
      (clausesD4_2 N n).eval σ = true ∧
      (clausesD5 N n).eval σ = true := by
  simp only [phiN, CNF.eval_append, Bool.and_eq_true, and_assoc]

/-! ### DFA Extraction and Theorem 4 (Appendix B.1) -/

/-- Determinism + completeness (D1 ∧ D2) guarantee a unique target state for every `(i, a)`. -/
theorem existsUnique_edge_of_D1_D2 {Q : Type v} {α : Type u} [Fintype α] {n : ℕ}
    {σ : MinVar Q α n → Bool}
    (h1 : (clausesD1 Q α n).eval σ = true) (h2 : (clausesD2 Q α n).eval σ = true)
    (i : Fin n) (a : α) :
    ∃! j : Fin n, σ (MinVar.edge i a j) = true := by
  rw [eval_clausesD1_eq_true_iff] at h1
  rw [eval_clausesD2_eq_true_iff] at h2
  rcases h2 i a with ⟨j, hj⟩
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have hf := h1 i a k j hlt hk
    rw [hj] at hf; cases hf
  · rfl
  · have hf := h1 i a j k hgt hj
    rw [hk] at hf; cases hf

/-- Extract the complete `n`-state DFA encoded by an assignment `σ` (`main.tex:650`). -/
@[expose] def extractDFA {Q : Type v} {α : Type u} {n : ℕ} (hn : 0 < n)
    (σ : MinVar Q α n → Bool) : DFA α (Fin n) where
  start := ⟨0, hn⟩
  step i a := ((List.finRange n).find? fun j ↦ σ (MinVar.edge i a j)).getD ⟨0, hn⟩
  accept := {i | σ (MinVar.accept i) = true}

theorem extractDFA_step_eq_of_edge {Q : Type v} {α : Type u} [Fintype α] {n : ℕ}
    {hn : 0 < n} {σ : MinVar Q α n → Bool}
    (h1 : (clausesD1 Q α n).eval σ = true) (h2 : (clausesD2 Q α n).eval σ = true)
    (i : Fin n) (a : α) (j : Fin n) :
    (extractDFA hn σ).step i a = j ↔ σ (MinVar.edge i a j) = true := by
  rcases existsUnique_edge_of_D1_D2 h1 h2 i a with ⟨j₀, hj₀, huniq⟩
  have hfind : (List.finRange n).find? (fun k ↦ σ (MinVar.edge i a k)) = some j₀ := by
    cases hf : (List.finRange n).find? (fun k ↦ σ (MinVar.edge i a k)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
      rw [hj₀] at hfalse
      exact absurd rfl hfalse
    | some k =>
      have hk := List.find?_some hf
      exact congrArg some (huniq k hk)
  change ((List.finRange n).find? fun k ↦ σ (MinVar.edge i a k)).getD ⟨0, hn⟩ = j ↔ _
  rw [hfind, Option.getD_some]
  constructor
  · intro h; subst h; exact hj₀
  · intro hj; exact (huniq j hj).symm

theorem extractDFA_isSeparatingDFA {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    {N : Multi3DFA α Q} {n : ℕ} {hn : 0 < n} {σ : MinVar Q α n → Bool}
    (hσ : (phiN N n hn).eval σ = true) :
    N.IsSeparatingDFA (extractDFA hn σ) := by
  rw [eval_phiN_eq_true_iff] at hσ
  rcases hσ with ⟨hD1, hD2, hD3, hD4_1, hD4_2, hD5⟩
  have hD3' := (eval_clausesD3_eq_true_iff σ).mp hD3
  have hD4_1' := (eval_clausesD4_1_eq_true_iff σ).mp hD4_1
  have hD4_2' := (eval_clausesD4_2_eq_true_iff σ).mp hD4_2
  have hD5' := (eval_clausesD5_eq_true_iff σ).mp hD5
  have hprod : ∀ (w : List α) (p p' : Q) (i : Fin n),
      σ (MinVar.prod p i) = true →
      N.evalFrom? p w = some p' →
      σ (MinVar.prod p' ((extractDFA hn σ).evalFrom i w)) = true := by
    intro w
    induction w with
    | nil =>
      intro p p' i hpi hev
      simp only [Multi3DFA.evalFrom?_nil, Option.some.injEq] at hev
      subst hev
      simpa only [DFA.evalFrom_nil] using hpi
    | cons a w ih =>
      intro p p' i hpi hev
      rw [Multi3DFA.evalFrom?_cons] at hev
      cases hstep : N.step p a with
      | none => simp [hstep] at hev
      | some q =>
        simp only [hstep, Option.bind_some] at hev
        have hedge : σ (MinVar.edge i a ((extractDFA hn σ).step i a)) = true :=
          (extractDFA_step_eq_of_edge hD1 hD2 i a _).mp rfl
        have hq := hD5' i ((extractDFA hn σ).step i a) p q a hstep hpi hedge
        rw [DFA.evalFrom_cons]
        exact ih q p' ((extractDFA hn σ).step i a) hq hev
  constructor
  · rintro w ⟨p, hp, ι, hι, hev⟩
    have hp_reach := hprod w ι p ⟨0, hn⟩ (hD3' ι hι) hev
    rw [DFA.mem_accepts]
    exact hD4_1' ((extractDFA hn σ).eval w) p hp hp_reach
  · rintro w ⟨p, hp, ι, hι, hev⟩ hacc
    have hp_reach := hprod w ι p ⟨0, hn⟩ (hD3' ι hι) hev
    rw [DFA.mem_accepts] at hacc
    have hfalse := hD4_2' ((extractDFA hn σ).eval w) p hp hp_reach
    change σ (MinVar.accept ((extractDFA hn σ).eval w)) = true at hacc
    rw [hacc] at hfalse
    cases hfalse

/-- Canonical satisfying assignment of `phiN N n hn` built from a separating DFA `D` whose
start state is `0`. -/
@[expose] noncomputable def assignmentOfDFA {Q : Type v} {α : Type u} {n : ℕ}
    (N : Multi3DFA α Q) (D : DFA α (Fin n)) : MinVar Q α n → Bool
  | .edge i a j => Classical.propDecidable (D.step i a = j) |>.decide
  | .accept i => Classical.propDecidable (i ∈ D.accept) |>.decide
  | .prod p i => Classical.propDecidable (∃ w, N.Reaches w p ∧ D.eval w = i) |>.decide

theorem assignmentOfDFA_edge_eq_true_iff {Q : Type v} {α : Type u} {n : ℕ}
    (N : Multi3DFA α Q) (D : DFA α (Fin n)) (i : Fin n) (a : α) (j : Fin n) :
    assignmentOfDFA N D (MinVar.edge i a j) = true ↔ D.step i a = j := by
  simp [assignmentOfDFA]

theorem assignmentOfDFA_edge_eq_false_iff {Q : Type v} {α : Type u} {n : ℕ}
    (N : Multi3DFA α Q) (D : DFA α (Fin n)) (i : Fin n) (a : α) (j : Fin n) :
    assignmentOfDFA N D (MinVar.edge i a j) = false ↔ D.step i a ≠ j := by
  simp [assignmentOfDFA]

theorem eval_phiN_assignmentOfDFA {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    {N : Multi3DFA α Q} {n : ℕ} {hn : 0 < n} {D : DFA α (Fin n)}
    (hstart : D.start = ⟨0, hn⟩) (hsep : N.IsSeparatingDFA D) :
    (phiN N n hn).eval (assignmentOfDFA N D) = true := by
  rw [eval_phiN_eq_true_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_clausesD1_eq_true_iff]
    intro i a j k hjk hj
    simp only [assignmentOfDFA, decide_eq_true_eq, decide_eq_false_iff_not] at hj ⊢
    intro hk
    exact ne_of_lt hjk (hj.symm.trans hk)
  · rw [eval_clausesD2_eq_true_iff]
    intro i a
    exact ⟨D.step i a, by simp [assignmentOfDFA]⟩
  · rw [eval_clausesD3_eq_true_iff]
    intro p hp
    simp only [assignmentOfDFA, decide_eq_true_eq]
    exact ⟨[], ⟨p, hp, rfl⟩, by rw [DFA.eval_nil, hstart]⟩
  · rw [eval_clausesD4_1_eq_true_iff]
    intro i p hp hpi
    simp only [assignmentOfDFA, decide_eq_true_eq] at hpi ⊢
    rcases hpi with ⟨w, hw, rfl⟩
    exact hsep.1 w ⟨p, hp, hw⟩
  · rw [eval_clausesD4_2_eq_true_iff]
    intro i p hp hpi
    simp only [assignmentOfDFA, decide_eq_true_eq, decide_eq_false_iff_not] at hpi ⊢
    rcases hpi with ⟨w, hw, rfl⟩
    exact hsep.2 w ⟨p, hp, hw⟩
  · rw [eval_clausesD5_eq_true_iff]
    intro i j p p' a hstep hpi heij
    simp only [assignmentOfDFA, decide_eq_true_eq] at hpi heij ⊢
    rcases hpi with ⟨w, ⟨ι, hι, hev⟩, rfl⟩
    refine ⟨w ++ [a], ⟨ι, hι, ?_⟩, ?_⟩
    · rw [Multi3DFA.evalFrom?_append, hev, Option.bind_some, Multi3DFA.evalFrom?_cons, hstep]
      rfl
    · rw [DFA.eval_append_singleton, heij]

/-- **Theorem 4** (Appendix B.1, `main.tex:677-680`): Given a multi-initial 3DFA / dDFA `N` and
`n > 0` (`main.tex:638, 643`), `φ^N_n` is satisfiable if and only if there exists a complete
separating DFA for `N` with `n` states. -/
theorem phiN_satisfiable_iff {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    (N : Multi3DFA α Q) (n : ℕ) (hn : 0 < n) :
    (phiN N n hn).Satisfiable ↔ ∃ D : DFA α (Fin n), N.IsSeparatingDFA D := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨extractDFA hn σ, extractDFA_isSeparatingDFA hσ⟩
  · rintro ⟨D, hD⟩
    let g : Fin n ≃ Fin n := Equiv.swap D.start ⟨0, hn⟩
    let D' : DFA α (Fin n) := DFA.reindex g D
    have hstart : D'.start = ⟨0, hn⟩ := by
      change g D.start = ⟨0, hn⟩
      exact Equiv.swap_apply_left D.start ⟨0, hn⟩
    have hsep : N.IsSeparatingDFA D' := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · rw [DFA.accepts_reindex]; exact hD.1 w hw
      · rw [DFA.accepts_reindex]; exact hD.2 w hw
    exact ⟨assignmentOfDFA N D', eval_phiN_assignmentOfDFA hstart hsep⟩

/-- Companion statement of Theorem 4 for a sample `S` when `N` recognises `S`. -/
theorem phiN_satisfiable_iff_sample {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    {N : Multi3DFA α Q} {S : LabelledSample α} (hN : N.Recognises S) (n : ℕ) (hn : 0 < n) :
    (phiN N n hn).Satisfiable ↔ ∃ D : DFA α (Fin n), IsSeparatingDFA S D := by
  rw [phiN_satisfiable_iff N n hn]
  simp only [Multi3DFA.isSeparatingDFA_iff_of_recognises hN]

/-! ### Clause-Count Bound for `φ^N_n` (`main.tex:682`) -/

private theorem length_flatMap_le {ι β : Type*} (l : List ι) (f : ι → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih (fun y hy ↦ hB y (List.mem_cons_of_mem x hy))
    linarith

/-- Explicit clause-count bound matching `main.tex:682`:
`|φ^N_n| = O(n^3 · |α| + n^2 · |Q| · |α|)` whenever `n > 0` and `|α| > 0`. -/
theorem phiN_length_le {Q : Type v} {α : Type u} [Fintype Q] [Fintype α]
    (N : Multi3DFA α Q) (n : ℕ) (hn : 0 < n) (hα : 0 < Fintype.card α) :
    (phiN N n hn).length ≤
      2 * n ^ 3 * Fintype.card α + 4 * n ^ 2 * Fintype.card Q * Fintype.card α := by
  have hD1 : (clausesD1 Q α n).length ≤ n ^ 3 * Fintype.card α := by
    unfold clausesD1
    refine le_trans (length_flatMap_le _ _ (Fintype.card α * (n * n)) ?_) ?_
    · intro i _
      refine le_trans (length_flatMap_le _ _ (n * n) ?_) ?_
      · intro a _
        refine le_trans (length_flatMap_le _ _ n ?_) ?_
        · intro j _
          rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        · rw [List.length_finRange]
      · rw [Finset.length_toList, Finset.card_univ]
    · rw [List.length_finRange]; nlinarith
  have hD2 : (clausesD2 Q α n).length ≤ n * Fintype.card α := by
    unfold clausesD2
    refine le_trans (length_flatMap_le _ _ (Fintype.card α) ?_) ?_
    · intro i _
      rw [List.length_map, Finset.length_toList, Finset.card_univ]
    · rw [List.length_finRange]
  have hD3 : (clausesD3 N n hn).length ≤ Fintype.card Q := by
    let _ := Classical.decPred (· ∈ N.starts)
    rw [clausesD3, List.length_map, Finset.length_toList]
    exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ])
  have hD4_1 : (clausesD4_1 N n).length ≤ n * Fintype.card Q := by
    let _ := Classical.decPred (· ∈ N.accept)
    unfold clausesD4_1
    refine le_trans (length_flatMap_le _ _ (Fintype.card Q) ?_) ?_
    · intro i _
      rw [List.length_map, Finset.length_toList]
      exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ])
    · rw [List.length_finRange]
  have hD4_2 : (clausesD4_2 N n).length ≤ n * Fintype.card Q := by
    let _ := Classical.decPred (· ∈ N.reject)
    unfold clausesD4_2
    refine le_trans (length_flatMap_le _ _ (Fintype.card Q) ?_) ?_
    · intro i _
      rw [List.length_map, Finset.length_toList]
      exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ])
    · rw [List.length_finRange]
  have hD5 : (clausesD5 N n).length ≤ n ^ 2 * Fintype.card Q * Fintype.card α := by
    unfold clausesD5
    refine le_trans (length_flatMap_le _ _ (n * (Fintype.card Q * Fintype.card α)) ?_) ?_
    · intro i _
      refine le_trans (length_flatMap_le _ _ (Fintype.card Q * Fintype.card α) ?_) ?_
      · intro j _
        refine le_trans (length_flatMap_le _ _ (Fintype.card α) ?_) ?_
        · intro p _
          refine le_trans (length_flatMap_le _ _ 1 ?_) ?_
          · intro a _; cases N.step p a <;> simp
          · rw [Finset.length_toList, Finset.card_univ, mul_one]
        · rw [Finset.length_toList, Finset.card_univ]
      · rw [List.length_finRange]
    · rw [List.length_finRange]; nlinarith
  have hn1 : 1 ≤ n := hn
  have hα1 : 1 ≤ Fintype.card α := hα
  have h_n_le_n3 : n ≤ n ^ 3 := by nlinarith
  have h_1_le_n2 : 1 ≤ n ^ 2 := by nlinarith
  have h_n_le_n2 : n ≤ n ^ 2 := by nlinarith
  have hD2' : (clausesD2 Q α n).length ≤ n ^ 3 * Fintype.card α :=
    le_trans hD2 (Nat.mul_le_mul_right _ h_n_le_n3)
  have hQ_le : Fintype.card Q ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
    calc Fintype.card Q = 1 * Fintype.card Q * 1 := by simp
      _ ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h_1_le_n2) hα1
  have hnQ_le : n * Fintype.card Q ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
    calc n * Fintype.card Q = n * Fintype.card Q * 1 := (mul_one _).symm
      _ ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h_n_le_n2) hα1
  have hD3' : (clausesD3 N n hn).length ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
    le_trans hD3 hQ_le
  have hD4_1' : (clausesD4_1 N n).length ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
    le_trans hD4_1 hnQ_le
  have hD4_2' : (clausesD4_2 N n).length ≤ n ^ 2 * Fintype.card Q * Fintype.card α :=
    le_trans hD4_2 hnQ_le
  simp only [phiN, List.length_append]
  linarith

/-! ### Parity-Game Safety / Co-Safety Encoding P1–P7 (Appendix C.2, `main.tex:910-946`) -/

/-- Opponent-parity colour predicate `a ∈ opp(c)` (`main.tex:920`): `a` has the opposite parity to
the highest colour `c - 1`. -/
@[expose] def isOppColour (c : ℕ) (a : Fin c) : Bool :=
  a.1 % 2 != (c - 1) % 2

theorem isOppColour_eq (c : ℕ) (a : Fin c) :
    isOppColour c a = (a.1 % 2 != (c - 1) % 2) := rfl

/-- P1 (Initial state loops, `main.tex:924-925`, using `odd(c)` in place of the source typo
`odd(s)`): initial state `0` self-loops on every colour of the same parity as `c - 1`. -/
@[expose] def clausesP1 (Q : Type v) (c n : ℕ) (hn : 0 < n) : CNF (MinVar Q (Fin c) n) :=
  ((List.finRange c).filter (fun a ↦ !isOppColour c a)).map fun a ↦
    [(MinVar.edge ⟨0, hn⟩ a ⟨0, hn⟩, true)]

/-- P2 (Initial state outgoing transitions, `main.tex:927-928`): on every opponent colour
`a ∈ opp(c)`, state `0` moves to some intermediate state `0 < i < n - 1`. -/
@[expose] def clausesP2 (Q : Type v) (c n : ℕ) (hn : 0 < n) : CNF (MinVar Q (Fin c) n) :=
  ((List.finRange c).filter (fun a ↦ isOppColour c a)).map fun a ↦
    ((List.finRange n).filter (fun i ↦ 0 < i.1 ∧ i.1 < n - 1)).map fun i ↦
      (MinVar.edge ⟨0, hn⟩ a i, true)

/-- P3 (Sink state incoming transitions, `main.tex:930`): no non-sink state `i < n - 1` moves to
the sink `n - 1` on a non-opponent colour `a ∉ opp(c)`. -/
@[expose] def clausesP3 (Q : Type v) (c n : ℕ) (hn : 0 < n) : CNF (MinVar Q (Fin c) n) :=
  ((List.finRange n).filter (fun i ↦ i.1 < n - 1)).flatMap fun i ↦
    ((List.finRange c).filter (fun a ↦ !isOppColour c a)).map fun a ↦
      [(MinVar.edge i a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, false)]

/-- P4 (Reset transitions, `main.tex:932-933`): every non-sink state `i < n - 1` resets to `0`
upon reading the highest colour `c - 1`. -/
@[expose] def clausesP4 (Q : Type v) (c n : ℕ) (hc : 0 < c) (hn : 0 < n) :
    CNF (MinVar Q (Fin c) n) :=
  ((List.finRange n).filter (fun i ↦ i.1 < n - 1)).map fun i ↦
    [(MinVar.edge i ⟨c - 1, Nat.sub_lt hc Nat.one_pos⟩ ⟨0, hn⟩, true)]

/-- P5 (Sink state loops, `main.tex:935-936`): the sink `n - 1` self-loops on every colour. -/
@[expose] def clausesP5 (Q : Type v) (c n : ℕ) (hn : 0 < n) : CNF (MinVar Q (Fin c) n) :=
  (List.finRange c).map fun a ↦
    [(MinVar.edge ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ a
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, true)]

/-- P6 (No loops on opponent colours, `main.tex:938-939`): no non-sink state `i < n - 1`
self-loops on an opponent colour `a ∈ opp(c)`. -/
@[expose] def clausesP6 (Q : Type v) (c n : ℕ) : CNF (MinVar Q (Fin c) n) :=
  ((List.finRange n).filter (fun i ↦ i.1 < n - 1)).flatMap fun i ↦
    ((List.finRange c).filter (fun a ↦ isOppColour c a)).map fun a ↦
      [(MinVar.edge i a i, false)]

/-- P7 (Acceptance, `main.tex:941-942`): safety acceptance (sink is the unique rejecting state)
when `c - 1` is even; co-safety acceptance (sink is the unique accepting state) when `c - 1` is
odd. -/
@[expose] def clausesP7 (Q : Type v) (c n : ℕ) (hn : 0 < n) : CNF (MinVar Q (Fin c) n) :=
  let isSafety : Bool := (c - 1) % 2 == 0
  (((List.finRange n).filter (fun i ↦ i.1 < n - 1)).map fun i ↦
      [(MinVar.accept i, isSafety)]) ++
    [[(MinVar.accept ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, !isSafety)]]

/-- Combined parity-game safety / co-safety CNF constraints P1–P7 (`main.tex:924-942`). -/
@[expose] def phiSafety (Q : Type v) (c n : ℕ) (hc : 0 < c) (hn : 0 < n) :
    CNF (MinVar Q (Fin c) n) :=
  clausesP1 Q c n hn ++ clausesP2 Q c n hn ++ clausesP3 Q c n hn ++
    clausesP4 Q c n hc hn ++ clausesP5 Q c n hn ++ clausesP6 Q c n ++ clausesP7 Q c n hn

/-- Semantic predicate on an `n`-state DFA over `Fin c` matching the parity-game safety/co-safety
constraints P1–P7 (`main.tex:924-942`). -/
@[expose] def IsParitySafetyDFA {c n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (D : DFA (Fin c) (Fin n)) : Prop :=
  let zero : Fin n := ⟨0, hn⟩
  let sink : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let top : Fin c := ⟨c - 1, Nat.sub_lt hc Nat.one_pos⟩
  D.start = zero ∧
  (∀ a : Fin c, isOppColour c a = false → D.step zero a = zero) ∧
  (∀ a : Fin c, isOppColour c a = true → 0 < (D.step zero a).1 ∧ (D.step zero a).1 < n - 1) ∧
  (∀ i : Fin n, i.1 < n - 1 → ∀ a : Fin c, isOppColour c a = false → D.step i a ≠ sink) ∧
  (∀ i : Fin n, i.1 < n - 1 → D.step i top = zero) ∧
  (∀ a : Fin c, D.step sink a = sink) ∧
  (∀ i : Fin n, i.1 < n - 1 → ∀ a : Fin c, isOppColour c a = true → D.step i a ≠ i) ∧
  (∀ i : Fin n, i.1 < n - 1 → (i ∈ D.accept ↔ (c - 1) % 2 = 0)) ∧
  (sink ∈ D.accept ↔ (c - 1) % 2 ≠ 0)

/-- Under D1 ∧ D2, a valuation `σ` satisfies `phiSafety` iff its extracted DFA satisfies the
parity-game safety/co-safety properties P1–P7. -/
theorem eval_phiSafety_eq_true_iff {Q : Type v} {c n : ℕ} (hc : 0 < c) (hn : 0 < n)
    {σ : MinVar Q (Fin c) n → Bool}
    (h1 : (clausesD1 Q (Fin c) n).eval σ = true)
    (h2 : (clausesD2 Q (Fin c) n).eval σ = true) :
    (phiSafety Q c n hc hn).eval σ = true ↔ IsParitySafetyDFA hc hn (extractDFA hn σ) := by
  have hstep := fun i a j ↦ extractDFA_step_eq_of_edge (hn := hn) h1 h2 i a j
  simp only [phiSafety, CNF.eval_append, Bool.and_eq_true, clausesP1, clausesP2, clausesP3,
    clausesP4, clausesP5, clausesP6, clausesP7, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff, CNF.eval_cons, CNF.eval_nil, Bool.and_true, List.mem_filter,
    List.mem_finRange, true_and, forall_const, decide_eq_true_eq, Clause.eval_eq_true_iff,
    List.mem_singleton, List.mem_map, exists_eq_left, exists_exists_and_eq_and,
    Bool.not_eq_true']
  unfold IsParitySafetyDFA
  dsimp only
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hP1, hP2⟩, hP3⟩, hP4⟩, hP5⟩, hP6⟩, hP7a, hP7b⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; exact (hstep _ _ _).mpr (hP1 a ha)
    · intro a ha
      rcases hP2 a ha with ⟨j, ⟨hj0, hjn⟩, hσj⟩
      rw [(hstep _ _ _).mpr hσj]; exact ⟨hj0, hjn⟩
    · intro i hi a ha heq
      have htrue := (hstep i a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).mp heq
      rw [hP3 i hi a ha] at htrue; cases htrue
    · intro i hi; exact (hstep _ _ _).mpr (hP4 i hi)
    · intro a; exact (hstep _ _ _).mpr (hP5 a)
    · intro i hi a ha heq
      have htrue := (hstep i a i).mp heq
      rw [hP6 i hi a ha] at htrue; cases htrue
    · intro i hi
      change σ (MinVar.accept i) = true ↔ (c - 1) % 2 = 0
      rw [hP7a i hi, beq_iff_eq]
    · change σ (MinVar.accept ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = true ↔ (c - 1) % 2 ≠ 0
      rw [hP7b, Bool.not_eq_true', beq_eq_false_iff_ne]
  · rintro ⟨_, hP1, hP2, hP3, hP4, hP5, hP6, hP7a, hP7b⟩
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro a ha; exact (hstep _ _ _).mp (hP1 a ha)
    · intro a ha
      exact ⟨_, hP2 a ha, (hstep _ _ _).mp rfl⟩
    · intro i hi a ha
      cases h : σ (MinVar.edge i a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      · rfl
      · exact absurd ((hstep _ _ _).mpr h) (hP3 i hi a ha)
    · intro i hi; exact (hstep _ _ _).mp (hP4 i hi)
    · intro a; exact (hstep _ _ _).mp (hP5 a)
    · intro i hi a ha
      cases h : σ (MinVar.edge i a i)
      · rfl
      · exact absurd ((hstep _ _ _).mpr h) (hP6 i hi a ha)
    · intro i hi
      have hiff : σ (MinVar.accept i) = true ↔ ((c - 1) % 2 == 0) = true := by
        rw [beq_iff_eq]; exact hP7a i hi
      exact Bool.eq_iff_iff.mpr hiff
    · have hiff : σ (MinVar.accept ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = true ↔
          (!((c - 1) % 2 == 0)) = true := by
        rw [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hP7b
      exact Bool.eq_iff_iff.mpr hiff

end Papers.arxiv_2405_18871
