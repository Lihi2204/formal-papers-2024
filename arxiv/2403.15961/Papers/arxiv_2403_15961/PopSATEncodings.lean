module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Faber, Adalat Jabrayilov, Petra
   Mutzel, "SAT Encoding of Partial Ordering Models for Graph Coloring Problems",
   arXiv:2403.15961, https://arxiv.org/abs/2403.15961. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2403_15961.SymmetryBreaking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial-Ordering and Hybrid SAT Encodings (`POP-S`, `POP-S-B`, `POPH-S`, `POPH-S-B`)

This module formalizes the partial-ordering and hybrid CNF SAT encodings from Sections 3.1 and 3.3
of Faber, Jabrayilov, and Mutzel (`arXiv:2403.15961`, `main.tex`,
lines 622–693 and 808–827) using `Cslib.Logic.PL.CNF`:

* Partial-ordering SAT encodings: `POP-S` (`popSATBasic`, `popSAT`) for GCP and `POP-S-B`
  (`popBCPSAT`) for BCP.
* Hybrid partial-ordering SAT encodings: `POPH-S` (`popHSAT`) for GCP and `POPH-S-B`
  (`popHBCPSAT`) for BCP.

## Main results

* `popSATBasic_satisfiable_iff`, `popSATBasic_length`, `popSATBasicPreassigned_length`,
  `popSAT_satisfiable_iff`, and `popSAT_symBreak_min_vertex_strictMono`: equisatisfiability,
  exact clause count `k(|V| + |E|)`, preassigned-variable reduction, and symmetry breaking for
  `POP-S`.
* `popBCPSAT_satisfiable_iff`, `popBCPSAT_length`, and `popBCPSAT_clause_length_le_four`:
  equisatisfiability, exact clause count `k(|V| + |E|)` (independent of `d`), and clause-width
  bound `≤ 4` for `POP-S-B`.
* `popHSAT_satisfiable_iff`, `popHBCPSAT_satisfiable_iff`, `popHBCPSAT_length`, and
  `popHBCPSAT_is_three_cnf`: equisatisfiability, exact clause count `(4k - 1)|V| + k|E|`, and
  3-CNF clause-width bound for `POPH-S` and `POPH-S-B`.
-/

public section

namespace Papers.arxiv_2403_15961

open Cslib.Logic.PL

private lemma clause_eval_append {V : Type*} (σ : V → Bool) (c₁ c₂ : Clause V) :
    Clause.eval σ (c₁ ++ c₂) = (Clause.eval σ c₁ || Clause.eval σ c₂) := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Bool.or_eq_true, Clause.eval_eq_true_iff,
    Clause.eval_eq_true_iff]
  simp only [List.mem_append]
  exact ⟨fun ⟨l, h, hv⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨l, h1, hv⟩) (fun h2 ↦ Or.inr ⟨l, h2, hv⟩),
    fun h ↦ h.elim (fun ⟨l, h1, hv⟩ ↦ ⟨l, Or.inl h1, hv⟩) (fun ⟨l, h2, hv⟩ ↦ ⟨l, Or.inr h2, hv⟩)⟩

private lemma list_length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx), List.length_cons]
    ring

/-! ### 1. Partial-Ordering SAT Encodings (`POP-S` and `POP-S-B`, `main.tex:627-677, 808-818`) -/

/-- Convert a Boolean partial-ordering assignment `σ : (Fin n × Fin k) → Bool` to integer `0/1`
values `Fin n → Fin k → ℤ`. -/
def boolToIntPop {n k : ℕ} (σ : Fin n × Fin k → Bool) (v : Fin n) (i : Fin k) : ℤ :=
  if σ (v, i) then 1 else 0

/-- Clauses (`POP-SAT:a`, `main.tex:629`): `¬y_{v, k}` for `v ∈ V` (when `k ≥ 1`). -/
def popLastFalseClauses (n k : ℕ) : CNF (Fin n × Fin k) :=
  if hk : 0 < k then
    (List.finRange n).map fun v ↦ [((v, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩), false)]
  else []

/-- Clauses (`POP-SAT:b`, `main.tex:630`): `y_{v, i} ∨ ¬y_{v, i+1}` for `v ∈ V`,
`i = 1, ..., k - 1`. -/
def popTransClauses (n k : ℕ) : CNF (Fin n × Fin k) :=
  (List.finRange n).flatMap fun v ↦
    (List.finRange (k - 1)).map fun i ↦
      [((v, ⟨i.val, by omega⟩), true), ((v, ⟨i.val + 1, by omega⟩), false)]

/-- Clauses (`POP-SAT:c`, `main.tex:631`): `y_{u, 1} ∨ y_{v, 1}` for `{u, v} ∈ E`. -/
def popGCPEdge1Clauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (Fin n × Fin k) :=
  if hk : 0 < k then
    (directedEdgeList G).map fun p ↦ [((p.1, ⟨0, hk⟩), true), ((p.2, ⟨0, hk⟩), true)]
  else []

/-- Clauses (`POP-SAT:d`, `main.tex:632`): `¬y_{u, i-1} ∨ y_{u, i} ∨ ¬y_{v, i-1} ∨ y_{v, i}` for
`{u, v} ∈ E`, `i = 2, ..., k`. -/
def popGCPEdgeStepClauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (Fin n × Fin k) :=
  (directedEdgeList G).flatMap fun p ↦
    (List.finRange (k - 1)).map fun i ↦
      [((p.1, ⟨i.val, by omega⟩), false), ((p.1, ⟨i.val + 1, by omega⟩), true),
       ((p.2, ⟨i.val, by omega⟩), false), ((p.2, ⟨i.val + 1, by omega⟩), true)]

/-- Base partial-ordering SAT encoding (`POP-SAT:a`–`POP-SAT:d`, `main.tex:628-634`). -/
def popSATBasic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (Fin n × Fin k) :=
  popLastFalseClauses n k ++ popTransClauses n k ++ popGCPEdge1Clauses G k ++
    popGCPEdgeStepClauses G k

/-- Weak symmetry-breaking clauses (`eq:weakAsymm_POP-S`, `main.tex:645`): `¬y_{v, v}`. -/
def popWeakAsymClauses (n k : ℕ) : CNF (Fin n × Fin k) :=
  ((List.finRange n).filter fun v ↦ decide (v.val < k)).map fun v ↦
    if hv : v.val < k then [((v, ⟨v.val, hv⟩), false)] else []

/-- Symmetry-breaking clauses (`POP-SAT:asym`, `main.tex:669`):
`¬y_{v, i} ∨ ⋁_{u = i-1}^{v-1} y_{u, i-1}` for `v ∈ V \ {1, |V|}`, `i = 2, ..., k`. -/
def popAsymClauses (n k : ℕ) : CNF (Fin n × Fin k) :=
  ((List.finRange n).filter fun v ↦ decide (0 < v.val ∧ v.val + 1 < n)).flatMap fun v ↦
    ((List.finRange k).filter fun i ↦ decide (0 < i.val)).map fun i ↦
      if hi : 0 < i.val then
        ((v, i), false) ::
          ((List.finRange n).filter fun u ↦ decide (i.val - 1 ≤ u.val ∧ u.val < v.val)).map
            fun u ↦ ((u, ⟨i.val - 1, by omega⟩), true)
      else []

/-- Full partial-ordering SAT encoding `POP-S` for the GCP (`main.tex:676`). -/
def popSAT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (Fin n × Fin k) :=
  popSATBasic G k ++ popWeakAsymClauses n k ++ popAsymClauses n k

/-- Single edge clause for `POPBCP-SAT` (`main.tex:813`), implementing
`¬y_{u, i-1} ∨ y_{u, i} ∨ ¬y_{v, i-d} ∨ y_{v, i+d-1}` over `Fin n × Fin k` after substituting the
boundary convention `y_{w, j} := true` for `j < 1` and `y_{w, j} := false` for `j > k`. -/
def popBCPEdgeClause {n k : ℕ} (u v : Fin n) (d : ℕ) (i : Fin k) : Clause (Fin n × Fin k) :=
  let l1 : Clause (Fin n × Fin k) :=
    if hi : 0 < i.val then [((u, ⟨i.val - 1, by omega⟩), false)] else []
  let l2 : Clause (Fin n × Fin k) := [((u, i), true)]
  let l3 : Clause (Fin n × Fin k) :=
    if h3 : d ≤ i.val then [((v, ⟨i.val - d, by omega⟩), false)] else []
  let l4 : Clause (Fin n × Fin k) :=
    if h4 : i.val + d - 1 < k then [((v, ⟨i.val + d - 1, h4⟩), true)] else []
  l1 ++ l2 ++ l3 ++ l4

/-- Bandwidth edge clauses (`POPBCP-SAT`, `main.tex:813`). -/
def popBCPEdgeClauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) : CNF (Fin n × Fin k) :=
  (directedEdgeList G).flatMap fun p ↦
    (List.finRange k).map fun i ↦ popBCPEdgeClause p.1 p.2 (d s(p.1, p.2)) i

/-- Full partial-ordering SAT encoding `POP-S-B` for the BCP (`main.tex:817`). -/
def popBCPSAT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) : CNF (Fin n × Fin k) :=
  popLastFalseClauses n k ++ popTransClauses n k ++ popBCPEdgeClauses G d k

/-- Every clause of `POP-S-B` has at most 4 literals. -/
theorem popBCPSAT_clause_length_le_four {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) :
    ∀ c ∈ popBCPSAT G d k, c.length ≤ 4 := by
  intro c hc
  simp only [popBCPSAT, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · simp only [popLastFalseClauses] at hc
    split_ifs at hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
    · simp at hc
  · simp only [popTransClauses, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc; simp
  · simp only [popBCPEdgeClauses, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨p, _, i, _, rfl⟩ := hc
    simp only [popBCPEdgeClause, List.length_append]
    have h1 : (if hi : 0 < i.val then [((p.1, (⟨i.val - 1, by omega⟩ : Fin k)), false)]
        else ([] : Clause (Fin n × Fin k))).length ≤ 1 := by split_ifs <;> simp
    have h3 : (if h3 : d s(p.1, p.2) ≤ i.val then
        [((p.2, (⟨i.val - d s(p.1, p.2), by omega⟩ : Fin k)), false)]
        else ([] : Clause (Fin n × Fin k))).length ≤ 1 := by split_ifs <;> simp
    have h4 : (if h4 : i.val + d s(p.1, p.2) - 1 < k then
        [((p.2, (⟨i.val + d s(p.1, p.2) - 1, h4⟩ : Fin k)), true)]
        else ([] : Clause (Fin n × Fin k))).length ≤ 1 := by split_ifs <;> simp
    simp only [List.length_singleton]
    omega

/-- Exact clause count of `popSATBasic` (`main.tex:637`): `k * (|V| + |E|)` for `k ≥ 1`. -/
theorem popSATBasic_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (popSATBasic G k).length = k * (n + G.edgeFinset.card) := by
  have hk0 : 0 < k := hk
  have h1 : (popLastFalseClauses n k).length = n := by simp [popLastFalseClauses, hk0]
  have h2 : (popTransClauses n k).length = n * (k - 1) := by
    rw [popTransClauses, list_length_flatMap_const _ _ (k - 1) (fun _ _ ↦ by simp),
      List.length_finRange]
  have h3 : (popGCPEdge1Clauses G k).length = G.edgeFinset.card := by
    simp [popGCPEdge1Clauses, hk0, length_directedEdgeList]
  have h4 : (popGCPEdgeStepClauses G k).length = G.edgeFinset.card * (k - 1) := by
    rw [popGCPEdgeStepClauses, list_length_flatMap_const _ _ (k - 1) (fun _ _ ↦ by simp),
      length_directedEdgeList]
  simp only [popSATBasic, List.length_append, h1, h2, h3, h4]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  calc n + n * (k - 1) + G.edgeFinset.card + G.edgeFinset.card * (k - 1)
      = ((k - 1) + 1) * (n + G.edgeFinset.card) := by ring
    _ = k * (n + G.edgeFinset.card) := by rw [← hk_eq]

/-- Exact clause count of `POP-S-B` (`main.tex:725, 783-789`): `k * (|V| + |E|)` for `k ≥ 1`,
completely independent of the edge weights `d`. -/
theorem popBCPSAT_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (popBCPSAT G d k).length = k * (n + G.edgeFinset.card) := by
  have hk0 : 0 < k := hk
  have h1 : (popLastFalseClauses n k).length = n := by simp [popLastFalseClauses, hk0]
  have h2 : (popTransClauses n k).length = n * (k - 1) := by
    rw [popTransClauses, list_length_flatMap_const _ _ (k - 1) (fun _ _ ↦ by simp),
      List.length_finRange]
  have h3 : (popBCPEdgeClauses G d k).length = G.edgeFinset.card * k := by
    rw [popBCPEdgeClauses, list_length_flatMap_const _ _ k (fun _ _ ↦ by simp),
      length_directedEdgeList]
  simp only [popBCPSAT, List.length_append, h1, h2, h3]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  calc n + n * (k - 1) + G.edgeFinset.card * k
      = ((k - 1) + 1) * n + G.edgeFinset.card * k := by ring
    _ = k * n + G.edgeFinset.card * k := by rw [← hk_eq]
    _ = k * (n + G.edgeFinset.card) := by ring

/-- Preassigned-variable variant of `popSATBasic` (`main.tex:637`): omitting clauses (`POP-SAT:a`)
reduces the number of clauses to `k * (|V| + |E|) - |V|` (with `y_{v, k} := false` fixed). -/
def popSATBasicPreassigned {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (Fin n × Fin k) :=
  popTransClauses n k ++ popGCPEdge1Clauses G k ++ popGCPEdgeStepClauses G k

/-- Exact clause count of the preassigned `POP-SAT` encoding (`main.tex:637`):
`k * (|V| + |E|) - |V|` for `k ≥ 1`. -/
theorem popSATBasicPreassigned_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (popSATBasicPreassigned G k).length = k * (n + G.edgeFinset.card) - n := by
  have h1 := popSATBasic_length G hk
  have h2 : (popSATBasic G k).length = (popLastFalseClauses n k).length +
      (popSATBasicPreassigned G k).length := by
    simp only [popSATBasic, popSATBasicPreassigned, List.length_append]
    omega
  have h3 : (popLastFalseClauses n k).length = n := by
    have hk0 : 0 < k := hk
    simp [popLastFalseClauses, hk0]
  omega

/-- Clauses (`POP-SAT:a`) and (`POP-SAT:b`) hold for a Boolean assignment `σ` if and only if
`boolToIntPop σ v` is a valid partial-ordering vector `IsPopVec` for every vertex `v`. -/
theorem eval_popLastFalse_and_trans_iff {n k : ℕ} (σ : Fin n × Fin k → Bool) :
    ((popLastFalseClauses n k).eval σ = true ∧ (popTransClauses n k).eval σ = true) ↔
      ∀ v : Fin n, IsPopVec (boolToIntPop σ v) := by
  constructor
  · rintro ⟨hlast, htrans⟩ v
    constructor
    · intro i
      unfold boolToIntPop
      cases σ (v, i)
      · exact IsBinary.zero
      · exact IsBinary.one
    · intro hk
      simp only [popLastFalseClauses, hk, ↓reduceDIte, CNF.eval_map_eq_true_iff] at hlast
      have hcl := hlast v (List.mem_finRange v)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        beq_iff_eq] at hcl
      simp [boolToIntPop, hcl]
    · intro i hi
      rw [popTransClauses, CNF.eval_flatMap_eq_true_iff] at htrans
      have hv := htrans v (List.mem_finRange v)
      rw [CNF.eval_map_eq_true_iff] at hv
      have hcl := hv ⟨i.val, by omega⟩ (List.mem_finRange _)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      unfold boolToIntPop
      rcases hcl with ht | hf
      · cases σ (v, ⟨i.val + 1, hi⟩) <;> simp [ht]
      · cases σ (v, i) <;> simp [hf]
  · intro hvec
    constructor
    · simp only [popLastFalseClauses]
      split_ifs with hk
      · rw [CNF.eval_map_eq_true_iff]
        intro v _
        have h0 := (hvec v).last_zero hk
        unfold boolToIntPop at h0
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq]
        cases hb : σ (v, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
        · rfl
        · simp [hb] at h0
      · rfl
    · rw [popTransClauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_map_eq_true_iff]
      intro i _
      have hiLt := i.isLt
      have hanti := (hvec v).antitone ⟨i.val, by omega⟩ (by change i.val + 1 < k; omega)
      unfold boolToIntPop at hanti
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq]
      cases h1 : σ (v, ⟨i.val, by omega⟩) <;> cases h2 : σ (v, ⟨i.val + 1, by omega⟩)
      · right; rfl
      · simp [h1, h2] at hanti
      · left; rfl
      · left; rfl

private lemma eval_popBCPEdgeClause_iff {n k : ℕ} (σ : Fin n × Fin k → Bool)
    (u v : Fin n) {d : ℕ} (hd : 1 ≤ d) (i : Fin k) :
    Clause.eval σ (popBCPEdgeClause u v d i) = true ↔
      popExt (boolToIntPop σ) u (i.val : ℤ) -
        popExt (boolToIntPop σ) u ((i.val : ℤ) + 1) +
        popExt (boolToIntPop σ) v ((i.val : ℤ) + 1 - d) -
        popExt (boolToIntPop σ) v ((i.val : ℤ) + d) ≤ 1 := by
  have hiLt := i.isLt
  simp only [popBCPEdgeClause, clause_eval_append, Bool.or_eq_true]
  have ht1 : Clause.eval σ (if hi : 0 < i.val then
      [((u, (⟨i.val - 1, by omega⟩ : Fin k)), false)] else []) = true ↔
      popExt (boolToIntPop σ) u (i.val : ℤ) = 0 := by
    by_cases hi : 0 < i.val
    · simp only [hi, ↓reduceDIte, popExt_fin_of_pos _ u i hi, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, beq_iff_eq, boolToIntPop]
      cases σ (u, ⟨i.val - 1, by omega⟩) <;> simp
    · have hi0 : (i.val : ℤ) < 1 := by omega
      simp only [hi, ↓reduceDIte, popExt_of_lt_one _ u hi0, Clause.eval_nil]
      decide
  have ht2 : Clause.eval σ ([((u, i), true)] : Clause (Fin n × Fin k)) = true ↔
      popExt (boolToIntPop σ) u ((i.val : ℤ) + 1) = 1 := by
    rw [popExt_succ_fin]
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq,
      boolToIntPop]
    cases σ (u, i) <;> simp
  have ht3 : Clause.eval σ (if h3 : d ≤ i.val then
      [((v, (⟨i.val - d, by omega⟩ : Fin k)), false)] else []) = true ↔
      popExt (boolToIntPop σ) v ((i.val : ℤ) + 1 - d) = 0 := by
    by_cases h3 : d ≤ i.val
    · have hidx : ((i.val : ℤ) + 1 - d) = ((⟨i.val - d, by omega⟩ : Fin k).val : ℤ) + 1 := by
        change (i.val : ℤ) + 1 - d = ((i.val - d : ℕ) : ℤ) + 1; omega
      rw [hidx, popExt_succ_fin]
      simp only [h3, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, beq_iff_eq, boolToIntPop]
      cases σ (v, ⟨i.val - d, by omega⟩) <;> simp
    · simp only [h3, ↓reduceDIte, popExt_of_lt_one _ v (show (i.val : ℤ) + 1 - d < 1 by omega),
        Clause.eval_nil]
      decide
  have ht4 : Clause.eval σ (if h4 : i.val + d - 1 < k then
      [((v, (⟨i.val + d - 1, h4⟩ : Fin k)), true)] else []) = true ↔
      popExt (boolToIntPop σ) v ((i.val : ℤ) + d) = 1 := by
    by_cases h4 : i.val + d - 1 < k
    · have hidx : ((i.val : ℤ) + d) = ((⟨i.val + d - 1, h4⟩ : Fin k).val : ℤ) + 1 := by
        change (i.val : ℤ) + d = ((i.val + d - 1 : ℕ) : ℤ) + 1; omega
      rw [hidx, popExt_succ_fin]
      simp only [h4, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, beq_iff_eq, boolToIntPop]
      cases σ (v, ⟨i.val + d - 1, h4⟩) <;> simp
    · simp only [h4, ↓reduceDIte, popExt_of_gt _ v (show (k : ℤ) < (i.val : ℤ) + d by omega),
        Clause.eval_nil]
      decide
  have hbin : ∀ (w : Fin n) (j : ℤ),
      popExt (boolToIntPop σ) w j = 0 ∨ popExt (boolToIntPop σ) w j = 1 := fun w j ↦
    (popExt_isBinary (fun u i ↦ by
      unfold boolToIntPop; cases σ (u, i)
      · exact IsBinary.zero
      · exact IsBinary.one) w j).zero_or_one
  rw [ht1, ht2, ht3, ht4]
  rcases hbin u (i.val : ℤ) with h1 | h1 <;>
  rcases hbin u ((i.val : ℤ) + 1) with h2 | h2 <;>
  rcases hbin v ((i.val : ℤ) + 1 - d) with h3 | h3 <;>
  rcases hbin v ((i.val : ℤ) + d) with h4 | h4 <;>
  simp [h1, h2, h3, h4]

/-- Exact equisatisfiability of `POP-S-B` (`main.tex:817`) with `BandwidthColorable` (for `k ≥ 1`
and positive edge distances). -/
theorem popBCPSAT_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ {u v : Fin n}, G.Adj u v → 1 ≤ d s(u, v)) :
    (popBCPSAT G d k).Satisfiable ↔ BandwidthColorable G d k := by
  have hk0 : 0 < k := hk
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [popBCPSAT, CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨hvec_eval, hedge⟩ := hσ
    have hvec : ∀ v : Fin n, IsPopVec (boolToIntPop σ v) :=
      (eval_popLastFalse_and_trans_iff σ).mp hvec_eval
    rw [popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff] at hedge
    refine ⟨⟨fun v ↦ ⟨popCount (boolToIntPop σ) v, popCount_lt (hvec v) hk0⟩, ?_⟩⟩
    intro u v hadj
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
    · have hp := hedge (u, v) ((mem_directedEdgeList G).mpr ⟨hlt, hadj⟩)
      rw [CNF.eval_map_eq_true_iff] at hp
      exact (popBCP_edge_iff (hvec u) (hvec v) hk0 (hpos hadj)).mp fun i ↦
        (eval_popBCPEdgeClause_iff σ u v (hpos hadj) i).mp (hp i (List.mem_finRange i))
    · have hp := hedge (v, u) ((mem_directedEdgeList G).mpr ⟨hgt, hadj.symm⟩)
      rw [CNF.eval_map_eq_true_iff] at hp
      have hdist := (popBCP_edge_iff (hvec v) (hvec u) hk0 (hpos hadj.symm)).mp fun i ↦
        (eval_popBCPEdgeClause_iff σ v u (hpos hadj.symm) i).mp (hp i (List.mem_finRange i))
      rw [Nat.dist_comm, Sym2.eq_swap] at hdist
      exact hdist
  · rintro ⟨c⟩
    let σ : Fin n × Fin k → Bool := fun vi ↦ decide (vi.2.val < (c.color vi.1).val)
    have hbool_eq : boolToIntPop σ = popOfColor c.color := by
      funext v i
      simp [boolToIntPop, σ, popOfColor_eq_ite]
    refine ⟨σ, ?_⟩
    simp only [popBCPSAT, CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_popLastFalse_and_trans_iff σ).mpr (by
      rw [hbool_eq]; exact fun v ↦ isPopVec_popOfColor c.color v), ?_⟩
    rw [popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff]
    intro p hp
    have hadj : G.Adj p.1 p.2 := ((mem_directedEdgeList G).mp hp).2
    rw [CNF.eval_map_eq_true_iff]
    intro i _
    rw [eval_popBCPEdgeClause_iff σ p.1 p.2 (hpos hadj) i, hbool_eq]
    exact ((popBCP_edge_iff (isPopVec_popOfColor c.color p.1) (isPopVec_popOfColor c.color p.2)
      hk0 (hpos hadj)).mpr (by rw [popCount_popOfColor, popCount_popOfColor]; exact c.valid hadj)) i

private lemma eval_popSATBasic_iff_eval_popBCPSAT_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (σ : Fin n × Fin k → Bool) :
    (popSATBasic G k).eval σ = true ↔ (popBCPSAT G (fun _ ↦ 1) k).eval σ = true := by
  have hk0 : 0 < k := hk
  simp only [popSATBasic, popBCPSAT, CNF.eval_append, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hlast, htrans⟩, he1⟩, hestep⟩
    refine ⟨⟨hlast, htrans⟩, ?_⟩
    rw [popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff]
    intro p hp
    rw [CNF.eval_map_eq_true_iff]
    intro i _
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hk0⟩ := Fin.ext hi
      rw [hi0]
      simp only [popGCPEdge1Clauses, hk0, ↓reduceDIte, CNF.eval_map_eq_true_iff] at he1
      simpa [popBCPEdgeClause, hk0] using he1 p hp
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
      have hiLt := i.isLt
      rw [popGCPEdgeStepClauses, CNF.eval_flatMap_eq_true_iff] at hestep
      have hcl := (CNF.eval_map_eq_true_iff _ _ _).mp (hestep p hp) ⟨i.val - 1, by omega⟩
        (List.mem_finRange _)
      have hcl_eq : popBCPEdgeClause p.1 p.2 1 i =
          [((p.1, ⟨i.val - 1, by omega⟩), false), ((p.1, i), true),
           ((p.2, ⟨i.val - 1, by omega⟩), false), ((p.2, i), true)] := by
        simp [popBCPEdgeClause, hpos, Nat.succ_le_of_lt hpos, hiLt]
      rw [hcl_eq]
      have hsub1 : (⟨(⟨i.val - 1, by omega⟩ : Fin (k - 1)).val, by dsimp; omega⟩ : Fin k) =
          ⟨i.val - 1, by omega⟩ := Fin.ext rfl
      have hsub2 : (⟨(⟨i.val - 1, by omega⟩ : Fin (k - 1)).val + 1, by dsimp; omega⟩ : Fin k) =
          i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      simpa [hsub1, hsub2] using hcl
  · rintro ⟨⟨hlast, htrans⟩, hbcp⟩
    refine ⟨⟨⟨hlast, htrans⟩, ?_⟩, ?_⟩
    · simp only [popGCPEdge1Clauses, hk0, ↓reduceDIte, CNF.eval_map_eq_true_iff]
      intro p hp
      rw [popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff] at hbcp
      have hcl := (CNF.eval_map_eq_true_iff _ _ _).mp (hbcp p hp) ⟨0, hk0⟩ (List.mem_finRange _)
      simpa [popBCPEdgeClause, hk0] using hcl
    · rw [popGCPEdgeStepClauses, CNF.eval_flatMap_eq_true_iff]
      intro p hp
      rw [CNF.eval_map_eq_true_iff]
      intro i _
      have hiLt := i.isLt
      rw [popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff] at hbcp
      have hcl := (CNF.eval_map_eq_true_iff _ _ _).mp (hbcp p hp) ⟨i.val + 1, by omega⟩
        (List.mem_finRange _)
      have hi1 : i.val + 1 < k := by omega
      have hcl_eq : popBCPEdgeClause p.1 p.2 1 (⟨i.val + 1, hi1⟩ : Fin k) =
          [((p.1, ⟨i.val, by omega⟩), false), ((p.1, ⟨i.val + 1, hi1⟩), true),
           ((p.2, ⟨i.val, by omega⟩), false), ((p.2, ⟨i.val + 1, hi1⟩), true)] := by
        simp [popBCPEdgeClause, hi1]
      rw [← hcl_eq]
      exact hcl

/-- Exact equisatisfiability of `popSATBasic` (`POP-SAT:a`–`d`, `main.tex:628-634`) with
`k`-colorability (for `k ≥ 1`). -/
theorem popSATBasic_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (popSATBasic G k).Satisfiable ↔ G.Colorable k := by
  rw [← bandwidthColorable_one_iff G k,
    ← popBCPSAT_satisfiable_iff G (fun _ ↦ 1) hk (fun _ ↦ le_rfl)]
  exact exists_congr fun σ ↦ eval_popSATBasic_iff_eval_popBCPSAT_one G hk σ

/-- Exact equisatisfiability of `POP-S` (with symmetry breaking, `main.tex:676`) with
`k`-colorability (for `k ≥ 1`). -/
theorem popSAT_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (popSAT G k).Satisfiable ↔ G.Colorable k := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [popSAT, CNF.eval_append, Bool.and_eq_true] at hσ
    exact (popSATBasic_satisfiable_iff G hk).mp ⟨σ, hσ.1.1⟩
  · rintro ⟨C⟩
    obtain ⟨C', hcan, _⟩ := exists_canonical_coloring C
    let σ : Fin n × Fin k → Bool := fun vi ↦ decide (vi.2.val < (C' vi.1).val)
    have hbool_eq : boolToIntPop σ = popOfColor C' := by
      funext v i; simp [boolToIntPop, σ, popOfColor_eq_ite]
    have hbasic : (popSATBasic G k).eval σ = true := by
      rw [eval_popSATBasic_iff_eval_popBCPSAT_one G hk σ]
      simp only [popBCPSAT, CNF.eval_append, Bool.and_eq_true]
      refine ⟨(eval_popLastFalse_and_trans_iff σ).mpr (by
        rw [hbool_eq]; exact fun v ↦ isPopVec_popOfColor C' v), ?_⟩
      rw [popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff]
      intro p hp
      have hadj : G.Adj p.1 p.2 := ((mem_directedEdgeList G).mp hp).2
      rw [CNF.eval_map_eq_true_iff]
      intro i _
      rw [eval_popBCPEdgeClause_iff σ p.1 p.2 le_rfl i, hbool_eq]
      have hne : (C' p.1).val ≠ (C' p.2).val := Fin.val_ne_of_ne (C'.valid hadj)
      have hdist : 1 ≤ Nat.dist (C' p.1).val (C' p.2).val := by
        simp only [Nat.dist]; omega
      exact ((popBCP_edge_iff (isPopVec_popOfColor C' p.1) (isPopVec_popOfColor C' p.2) hk
        le_rfl).mpr (by rw [popCount_popOfColor, popCount_popOfColor]; exact hdist)) i
    refine ⟨σ, ?_⟩
    simp only [popSAT, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨hbasic, ?_⟩, ?_⟩
    · rw [popWeakAsymClauses, CNF.eval_map_eq_true_iff]
      intro v hv
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
      simp only [hv, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Literal.eval_mk, beq_iff_eq, σ, decide_eq_false_iff_not]
      have hle := hcan.color_le_vertex v
      omega
    · rw [popAsymClauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_map_eq_true_iff]
      intro i hi
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      simp only [hi, ↓reduceDIte, Clause.eval_cons, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
        σ, decide_eq_false_iff_not]
      by_cases hlt : i.val < (C' v).val
      · right
        rw [Clause.eval_eq_true_iff]
        have hiLt := i.isLt
        obtain ⟨u, hu_ge, hu_lt, hcu⟩ := hcan.exists_earlier_color (Fin.lt_def.mpr hlt)
        refine ⟨((u, ⟨i.val - 1, by omega⟩), true), ?_, by
          simp only [decide_eq_true_eq, hcu]; omega⟩
        exact List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, by
          simp only [decide_eq_true_eq]; exact ⟨by omega, hu_lt⟩⟩, rfl⟩
      · left; exact hlt

/-- SAT-clause version of **Lemma (`main.tex:652-654`)**: any assignment satisfying (`POP-SAT:a`),
(`POP-SAT:b`), (`eq:weakAsymm_POP-S`), and (`POP-SAT:asym`) yields a coloring where nonempty
color classes have strictly increasing minimum vertices. -/
theorem popSAT_symBreak_min_vertex_strictMono {n k : ℕ} {σ : Fin n × Fin k → Bool}
    (hlast : (popLastFalseClauses n k).eval σ = true)
    (htrans : (popTransClauses n k).eval σ = true)
    (hweak : (popWeakAsymClauses n k).eval σ = true)
    (hasym : (popAsymClauses n k).eval σ = true)
    (i : Fin k) (hi : 0 < i.val)
    (hprev : (colorClassFinset (popDecodedColor (boolToIntPop σ)
      ((eval_popLastFalse_and_trans_iff σ).mp ⟨hlast, htrans⟩)
      (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ⟨i.val - 1, by omega⟩).Nonempty)
    (hcurr : (colorClassFinset (popDecodedColor (boolToIntPop σ)
      ((eval_popLastFalse_and_trans_iff σ).mp ⟨hlast, htrans⟩)
      (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) i).Nonempty) :
    (colorClassFinset (popDecodedColor (boolToIntPop σ)
      ((eval_popLastFalse_and_trans_iff σ).mp ⟨hlast, htrans⟩)
      (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ⟨i.val - 1, by omega⟩).min' hprev <
    (colorClassFinset (popDecodedColor (boolToIntPop σ)
      ((eval_popLastFalse_and_trans_iff σ).mp ⟨hlast, htrans⟩)
      (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) i).min' hcurr := by
  have hy := (eval_popLastFalse_and_trans_iff σ).mp ⟨hlast, htrans⟩
  have hw : PopWeakAsym (boolToIntPop σ) := PopWeakAsym.of_forall fun v hv ↦ by
    rw [popWeakAsymClauses, CNF.eval_map_eq_true_iff] at hweak
    have hcl := hweak v (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv]⟩)
    simp only [hv, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Literal.eval_mk, beq_iff_eq] at hcl
    simp [boolToIntPop, hcl]
  have ha : PopAsymSimplified (boolToIntPop σ) :=
      PopAsymSimplified.of_forall fun v hv1 hv2 j hj ↦ by
    rw [popAsymClauses, CNF.eval_flatMap_eq_true_iff] at hasym
    have hv := hasym v (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv1, hv2]⟩)
    rw [CNF.eval_map_eq_true_iff] at hv
    have hcl := hv j (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩)
    simp only [hj, ↓reduceDIte, Clause.eval_cons, Literal.eval_mk, Bool.or_eq_true,
      beq_iff_eq] at hcl
    rcases hcl with hf | hdisj
    · simp only [boolToIntPop, hf, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> norm_num
    · rw [Clause.eval_eq_true_iff] at hdisj
      obtain ⟨l, hl, hval⟩ := hdisj
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hl
      obtain ⟨u, hu_range, rfl⟩ := hl
      have hu_mem : u ∈ Finset.univ.filter
          (fun u : Fin n ↦ j.val - 1 ≤ u.val ∧ u.val < v.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_range⟩
      have hnonneg : ∀ w ∈ Finset.univ.filter
          (fun u : Fin n ↦ j.val - 1 ≤ u.val ∧ u.val < v.val),
          (0 : ℤ) ≤ boolToIntPop σ w ⟨j.val - 1, by omega⟩ := fun _ _ ↦ by
        unfold boolToIntPop; split_ifs <;> norm_num
      have hle := Finset.single_le_sum hnonneg hu_mem
      have h1 : boolToIntPop σ u ⟨j.val - 1, by omega⟩ = 1 := by simp [boolToIntPop, hval]
      have htop : boolToIntPop σ v j ≤ 1 := by unfold boolToIntPop; split_ifs <;> norm_num
      linarith
  exact pop_symBreak_min_vertex_strictMono hy hw ha i hi hprev hcurr

/-! ### 2. Hybrid Partial-Ordering SAT Encodings (`POPH-S` and `POPH-S-B`,
`main.tex:679-693, 819-827`) -/

/-- Variable type for the hybrid partial-ordering SAT encodings `POPH-S` and `POPH-S-B`. -/
inductive PopHSATVar (n k : ℕ) : Type
  /-- Assignment variable `x_{v, i}`. -/
  | x : Fin n → Fin k → PopHSATVar n k
  /-- Partial-ordering variable `y_{v, i}`. -/
  | y : Fin n → Fin k → PopHSATVar n k
  deriving DecidableEq

/-- Linking clauses (`POP-ASS1-S`–`POP-ASS5-S`, `main.tex:683-687`):
`x_{v, 1} ↔ ¬y_{v, 1}` and `x_{v, i} ↔ (y_{v, i-1} ∧ ¬y_{v, i})` for `i = 2, ..., k`. -/
def popHLinkClauses (n k : ℕ) : CNF (PopHSATVar n k) :=
  let c12 : CNF (PopHSATVar n k) :=
    if hk : 0 < k then
      (List.finRange n).flatMap fun v ↦
        [ [(PopHSATVar.x v ⟨0, hk⟩, true), (PopHSATVar.y v ⟨0, hk⟩, true)],
          [(PopHSATVar.x v ⟨0, hk⟩, false), (PopHSATVar.y v ⟨0, hk⟩, false)] ]
    else []
  let c345 : CNF (PopHSATVar n k) :=
    (List.finRange n).flatMap fun v ↦
      (List.finRange (k - 1)).flatMap fun i ↦
        [ [(PopHSATVar.x v ⟨i.val + 1, by omega⟩, false),
           (PopHSATVar.y v ⟨i.val, by omega⟩, true)],
          [(PopHSATVar.x v ⟨i.val + 1, by omega⟩, false),
           (PopHSATVar.y v ⟨i.val + 1, by omega⟩, false)],
          [(PopHSATVar.x v ⟨i.val + 1, by omega⟩, true),
           (PopHSATVar.y v ⟨i.val, by omega⟩, false),
           (PopHSATVar.y v ⟨i.val + 1, by omega⟩, true)] ]
  c12 ++ c345

/-- Hybrid GCP edge clauses (`ASS-SAT:b` lifted to `PopHSATVar`). -/
def popHGCPEdgeClauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (PopHSATVar n k) :=
  (directedEdgeList G).flatMap fun p ↦
    (List.finRange k).map fun i ↦ [(PopHSATVar.x p.1 i, false), (PopHSATVar.x p.2 i, false)]

/-- Hybrid assignment symmetry-breaking clauses (`eq:Asymm_ASS2-S` lifted to `PopHSATVar`). -/
def popHSymBreak2Clauses (n k : ℕ) : CNF (PopHSATVar n k) :=
  ((List.finRange n).filter fun v ↦ decide (0 < v.val ∧ v.val + 1 < n)).flatMap fun v ↦
    ((List.finRange k).filter fun i ↦ decide (0 < i.val)).map fun i ↦
      if hi : 0 < i.val then
        (PopHSATVar.x v i, false) ::
          ((List.finRange n).filter fun u ↦ decide (i.val - 1 ≤ u.val ∧ u.val < v.val)).map
            fun u ↦ (PopHSATVar.x u ⟨i.val - 1, by omega⟩, true)
      else []

/-- Full hybrid partial-ordering SAT encoding `POPH-S` for the GCP (`main.tex:692`). -/
def popHSAT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (PopHSATVar n k) :=
  (popLastFalseClauses n k).relabel (fun p ↦ PopHSATVar.y p.1 p.2) ++
    (popTransClauses n k).relabel (fun p ↦ PopHSATVar.y p.1 p.2) ++
    popHGCPEdgeClauses G k ++
    popHLinkClauses n k ++
    (popWeakAsymClauses n k).relabel (fun p ↦ PopHSATVar.y p.1 p.2) ++
    popHSymBreak2Clauses n k

/-- Single hybrid BCP edge clause (`POPHBCP-SAT`, `main.tex:822`):
`¬x_{u, i} ∨ ¬y_{v, i-d} ∨ y_{v, i+d-1}` after boundary substitution. -/
def popHBCPEdgeClause {n k : ℕ} (u v : Fin n) (d : ℕ) (i : Fin k) : Clause (PopHSATVar n k) :=
  let l1 : Clause (PopHSATVar n k) := [(PopHSATVar.x u i, false)]
  let l2 : Clause (PopHSATVar n k) :=
    if h2 : d ≤ i.val then [(PopHSATVar.y v ⟨i.val - d, by omega⟩, false)] else []
  let l3 : Clause (PopHSATVar n k) :=
    if h3 : i.val + d - 1 < k then [(PopHSATVar.y v ⟨i.val + d - 1, h3⟩, true)] else []
  l1 ++ l2 ++ l3

/-- Hybrid BCP edge clauses (`POPHBCP-SAT`, `main.tex:822`). -/
def popHBCPEdgeClauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) : CNF (PopHSATVar n k) :=
  (directedEdgeList G).flatMap fun p ↦
    (List.finRange k).map fun i ↦ popHBCPEdgeClause p.1 p.2 (d s(p.1, p.2)) i

/-- Full hybrid partial-ordering SAT encoding `POPH-S-B` for the BCP (`main.tex:826`). -/
def popHBCPSAT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) : CNF (PopHSATVar n k) :=
  (popLastFalseClauses n k).relabel (fun p ↦ PopHSATVar.y p.1 p.2) ++
    (popTransClauses n k).relabel (fun p ↦ PopHSATVar.y p.1 p.2) ++
    popHLinkClauses n k ++
    popHBCPEdgeClauses G d k

/-- `POPH-S-B` is a 3-CNF formula: every clause has at most 3 literals (`main.tex:822-826`). -/
theorem popHBCPSAT_is_three_cnf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) :
    ∀ c ∈ popHBCPSAT G d k, c.length ≤ 3 := by
  intro c hc
  simp only [popHBCPSAT, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · simp only [CNF.relabel, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    rw [Clause.length_relabel]
    simp only [popLastFalseClauses] at hc'
    split_ifs at hc'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc'; simp
    · simp at hc'
  · simp only [CNF.relabel, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    rw [Clause.length_relabel]
    simp only [popTransClauses, List.mem_flatMap, List.mem_map] at hc'
    obtain ⟨_, _, _, _, rfl⟩ := hc'; simp
  · simp only [popHLinkClauses, List.mem_append] at hc
    rcases hc with hc | hc
    · split_ifs at hc
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
        obtain ⟨_, _, rfl | rfl⟩ := hc <;> simp
      · simp at hc
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := hc <;> simp
  · simp only [popHBCPEdgeClauses, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨p, _, i, _, rfl⟩ := hc
    simp only [popHBCPEdgeClause, List.length_append, List.length_singleton]
    have h2 : (if h2 : d s(p.1, p.2) ≤ i.val then
        [(PopHSATVar.y p.2 ⟨i.val - d s(p.1, p.2), by omega⟩, false)]
        else ([] : Clause (PopHSATVar n k))).length ≤ 1 := by split_ifs <;> simp
    have h3 : (if h3 : i.val + d s(p.1, p.2) - 1 < k then
        [(PopHSATVar.y p.2 ⟨i.val + d s(p.1, p.2) - 1, h3⟩, true)]
        else ([] : Clause (PopHSATVar n k))).length ≤ 1 := by split_ifs <;> simp
    omega

/-- Exact clause count of `POPH-S-B` (`main.tex:826`): `(4k - 1)|V| + k|E|` for `k ≥ 1`,
completely independent of the edge weights `d`. -/
theorem popHBCPSAT_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (popHBCPSAT G d k).length = (4 * k - 1) * n + k * G.edgeFinset.card := by
  have hk0 : 0 < k := hk
  have hrel : ∀ φ : CNF (Fin n × Fin k),
      (φ.relabel fun p ↦ PopHSATVar.y p.1 p.2).length = φ.length := fun φ ↦ List.length_map _
  have h1 : (popLastFalseClauses n k).length = n := by simp [popLastFalseClauses, hk0]
  have h2 : (popTransClauses n k).length = n * (k - 1) := by
    rw [popTransClauses, list_length_flatMap_const _ _ (k - 1) (fun _ _ ↦ by simp),
      List.length_finRange]
  have hlink : (popHLinkClauses n k).length = n * 2 + n * ((k - 1) * 3) := by
    unfold popHLinkClauses
    simp only [hk0, ↓reduceDIte, List.length_append]
    rw [list_length_flatMap_const _ _ 2 (fun _ _ ↦ rfl),
      list_length_flatMap_const _ _ ((k - 1) * 3) (fun _ _ ↦ by
        rw [list_length_flatMap_const _ _ 3 (fun _ _ ↦ rfl), List.length_finRange]),
      List.length_finRange]
  have hedge : (popHBCPEdgeClauses G d k).length = G.edgeFinset.card * k := by
    rw [popHBCPEdgeClauses, list_length_flatMap_const _ _ k (fun _ _ ↦ by simp),
      length_directedEdgeList]
  simp only [popHBCPSAT, List.length_append, hrel, h1, h2, hlink, hedge]
  have h4k : 4 * k - 1 = 4 * (k - 1) + 3 := by omega
  rw [h4k]
  ring

private lemma eval_popHLinkClauses_iff {n k : ℕ} (σ : PopHSATVar n k → Bool) :
    (popHLinkClauses n k).eval σ = true ↔
      (∀ (v : Fin n) (hk : 0 < k),
        σ (PopHSATVar.x v ⟨0, hk⟩) = !σ (PopHSATVar.y v ⟨0, hk⟩)) ∧
      (∀ (v : Fin n) (i : Fin k) (hi : 0 < i.val),
        σ (PopHSATVar.x v i) =
          (σ (PopHSATVar.y v ⟨i.val - 1, by omega⟩) && !σ (PopHSATVar.y v i))) := by
  simp only [popHLinkClauses, CNF.eval_append, Bool.and_eq_true]
  constructor
  · rintro ⟨h12, h345⟩
    constructor
    · intro v hk
      simp only [hk, ↓reduceDIte, CNF.eval_flatMap_eq_true_iff] at h12
      have hv := h12 v (List.mem_finRange v)
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq] at hv
      cases hx : σ (PopHSATVar.x v ⟨0, hk⟩) <;> cases hy : σ (PopHSATVar.y v ⟨0, hk⟩) <;>
        simp_all
    · intro v i hi
      have hiLt := i.isLt
      rw [CNF.eval_flatMap_eq_true_iff] at h345
      have hv := (CNF.eval_flatMap_eq_true_iff _ _ _).mp (h345 v (List.mem_finRange v))
        ⟨i.val - 1, by omega⟩ (List.mem_finRange _)
      have hi_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ : Fin k) = i :=
        Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq, hi_eq] at hv
      cases hx : σ (PopHSATVar.x v i) <;>
      cases hy1 : σ (PopHSATVar.y v ⟨i.val - 1, by omega⟩) <;>
      cases hy2 : σ (PopHSATVar.y v i) <;> simp_all
  · rintro ⟨h0, hstep⟩
    constructor
    · split_ifs with hk
      · rw [CNF.eval_flatMap_eq_true_iff]
        intro v _
        have hx := h0 v hk
        simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq, hx]
        cases σ (PopHSATVar.y v ⟨0, hk⟩) <;> simp
      · rfl
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_flatMap_eq_true_iff]
      intro i _
      have hiLt := i.isLt
      have hx := hstep v ⟨i.val + 1, by omega⟩ (Nat.succ_pos i.val)
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
      have hpred : (⟨(⟨i.val + 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
          ⟨i.val, by omega⟩ := Fin.ext (by change i.val + 1 - 1 = i.val; omega)
      rw [hpred] at hx
      rw [hx]
      cases σ (PopHSATVar.y v ⟨i.val, by omega⟩) <;>
      cases σ (PopHSATVar.y v ⟨i.val + 1, by omega⟩) <;> simp

/-- Exact equisatisfiability of `POPH-S-B` (`main.tex:826`) with `BandwidthColorable` (for `k ≥ 1`
and positive edge distances). -/
theorem popHBCPSAT_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ {u v : Fin n}, G.Adj u v → 1 ≤ d s(u, v)) :
    (popHBCPSAT G d k).Satisfiable ↔ BandwidthColorable G d k := by
  rw [← popBCPSAT_satisfiable_iff G d hk hpos]
  have hedge_equiv : ∀ (σ : PopHSATVar n k → Bool),
      (popHLinkClauses n k).eval σ = true →
      ((popHBCPEdgeClauses G d k).eval σ = true ↔
        (popBCPEdgeClauses G d k).eval (fun p ↦ σ (PopHSATVar.y p.1 p.2)) = true) := by
    intro σ hlink
    obtain ⟨h0, hstep⟩ := (eval_popHLinkClauses_iff σ).mp hlink
    simp only [popHBCPEdgeClauses, popBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_map_eq_true_iff]
    refine forall₂_congr fun p _ ↦ forall₂_congr fun i _ ↦ ?_
    have hiLt := i.isLt
    let σy : Fin n × Fin k → Bool := fun q ↦ σ (PopHSATVar.y q.1 q.2)
    simp only [popHBCPEdgeClause, popBCPEdgeClause, clause_eval_append, Bool.or_eq_true]
    have hx_iff : Clause.eval σ [(PopHSATVar.x p.1 i, false)] = true ↔
        (Clause.eval σy (if hi : 0 < i.val then
          [((p.1, (⟨i.val - 1, by omega⟩ : Fin k)), false)] else []) = true ∨
         Clause.eval σy [((p.1, i), true)] = true) := by
      by_cases hi : 0 < i.val
      · have hx := hstep p.1 i hi
        simp only [hi, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Literal.eval_mk, beq_iff_eq, hx, σy]
        cases σ (PopHSATVar.y p.1 ⟨i.val - 1, by omega⟩) <;> cases σ (PopHSATVar.y p.1 i) <;> simp
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext (show i.val = 0 by omega)
        subst hi0
        have hx := h0 p.1 hk
        simp only [hi, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Literal.eval_mk, beq_iff_eq, hx, σy]
        cases σ (PopHSATVar.y p.1 ⟨0, hk⟩) <;> simp
    have htail2 : Clause.eval σ (if h2 : d s(p.1, p.2) ≤ i.val then
        [(PopHSATVar.y p.2 ⟨i.val - d s(p.1, p.2), by omega⟩, false)] else []) = true ↔
        Clause.eval σy (if h2 : d s(p.1, p.2) ≤ i.val then
        [((p.2, (⟨i.val - d s(p.1, p.2), by omega⟩ : Fin k)), false)] else []) = true := by
      by_cases h2 : d s(p.1, p.2) ≤ i.val <;> simp [h2, σy]
    have htail3 : Clause.eval σ (if h3 : i.val + d s(p.1, p.2) - 1 < k then
        [(PopHSATVar.y p.2 ⟨i.val + d s(p.1, p.2) - 1, h3⟩, true)] else []) = true ↔
        Clause.eval σy (if h3 : i.val + d s(p.1, p.2) - 1 < k then
        [((p.2, (⟨i.val + d s(p.1, p.2) - 1, h3⟩ : Fin k)), true)] else []) = true := by
      by_cases h3 : i.val + d s(p.1, p.2) - 1 < k <;> simp [h3, σy]
    change (_ ∨ _) ∨ _ ↔ ((_ ∨ _) ∨ _) ∨ _
    rw [hx_iff, htail2, htail3]
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [popHBCPSAT, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hσ
    refine ⟨fun p ↦ σ (PopHSATVar.y p.1 p.2), ?_⟩
    simp only [popBCPSAT, CNF.eval_append, Bool.and_eq_true]
    exact ⟨hσ.1.1, (hedge_equiv σ hσ.1.2).mp hσ.2⟩
  · rintro ⟨σy, hσy⟩
    simp only [popBCPSAT, CNF.eval_append, Bool.and_eq_true] at hσy
    let σ : PopHSATVar n k → Bool
      | .y v i => σy (v, i)
      | .x v i => if hi : 0 < i.val then σy (v, ⟨i.val - 1, by omega⟩) && !σy (v, i)
                  else !σy (v, i)
    have hlink : (popHLinkClauses n k).eval σ = true := by
      rw [eval_popHLinkClauses_iff]
      refine ⟨fun v hk' ↦ by simp [σ], fun v i hi ↦ by simp [σ, hi]⟩
    refine ⟨σ, ?_⟩
    simp only [popHBCPSAT, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
    exact ⟨⟨hσy.1, hlink⟩, (hedge_equiv σ hlink).mpr hσy.2⟩

/-- Exact equisatisfiability of `POPH-S` (`main.tex:692`) with `k`-colorability (for `k ≥ 1`). -/
theorem popHSAT_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (popHSAT G k).Satisfiable ↔ G.Colorable k := by
  have hk0 : 0 < k := hk
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [popHSAT, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hσ
    obtain ⟨⟨⟨⟨⟨hlast, htrans⟩, hedge⟩, hlink⟩, _⟩, _⟩ := hσ
    let σy : Fin n × Fin k → Bool := fun p ↦ σ (PopHSATVar.y p.1 p.2)
    have hvec : ∀ v : Fin n, IsPopVec (boolToIntPop σy v) :=
      (eval_popLastFalse_and_trans_iff σy).mp ⟨hlast, htrans⟩
    obtain ⟨h0, hstep⟩ := (eval_popHLinkClauses_iff σ).mp hlink
    have hx_char : ∀ (v : Fin n) (i : Fin k),
        σ (PopHSATVar.x v i) = true ↔ popCount (boolToIntPop σy) v = i.val := by
      intro v i
      by_cases hi : 0 < i.val
      · rw [hstep v i hi, Bool.and_eq_true, Bool.not_eq_true']
        have h1 : σy (v, ⟨i.val - 1, by omega⟩) = true ↔
            i.val - 1 < popCount (boolToIntPop σy) v := by
          have := eq_one_iff_lt_popCount (hvec v) ⟨i.val - 1, by omega⟩
          simpa [boolToIntPop] using this
        have h2 : σy (v, i) = false ↔ ¬ (i.val < popCount (boolToIntPop σy) v) := by
          have := eq_one_iff_lt_popCount (hvec v) i
          constructor
          · intro hf hlt
            have h1' := this.mpr hlt
            simp [boolToIntPop, hf] at h1'
          · intro hnot
            cases hb : σy (v, i)
            · rfl
            · exfalso; exact hnot (this.mp (by simp [boolToIntPop, hb]))
        change (σy (v, ⟨i.val - 1, by omega⟩) = true ∧ σy (v, i) = false) ↔ _
        rw [h1, h2]; omega
      · have hi0 : i = ⟨0, hk0⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0, h0 v hk0, Bool.not_eq_true']
        have := eq_one_iff_lt_popCount (hvec v) ⟨0, hk0⟩
        change σy (v, ⟨0, hk0⟩) = false ↔ popCount (boolToIntPop σy) v = 0
        constructor
        · intro hf
          by_contra hne
          have h1' := this.mpr (Nat.pos_of_ne_zero hne)
          simp [boolToIntPop, hf] at h1'
        · intro hzero
          cases hb : σy (v, ⟨0, hk0⟩)
          · rfl
          · have hlt := this.mp (by simp [boolToIntPop, hb])
            omega
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ ⟨popCount (boolToIntPop σy) v, popCount_lt (hvec v) hk0⟩) ?_⟩
    intro u v hadj heq
    have hval : popCount (boolToIntPop σy) u = popCount (boolToIntPop σy) v :=
      congrArg (Fin.val : Fin k → ℕ) heq
    let c : Fin k := ⟨popCount (boolToIntPop σy) u, popCount_lt (hvec u) hk0⟩
    have hxu : σ (PopHSATVar.x u c) = true := (hx_char u c).mpr rfl
    have hxv : σ (PopHSATVar.x v c) = true := (hx_char v c).mpr hval.symm
    rw [popHGCPEdgeClauses, CNF.eval_flatMap_eq_true_iff] at hedge
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
    · have hp := hedge (u, v) ((mem_directedEdgeList G).mpr ⟨hlt, hadj⟩)
      have hcl := (CNF.eval_map_eq_true_iff _ _ _).mp hp c (List.mem_finRange c)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      rcases hcl with h | h <;> simp_all
    · have hp := hedge (v, u) ((mem_directedEdgeList G).mpr ⟨hgt, hadj.symm⟩)
      have hcl := (CNF.eval_map_eq_true_iff _ _ _).mp hp c (List.mem_finRange c)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      rcases hcl with h | h <;> simp_all
  · rintro ⟨C⟩
    obtain ⟨C', hcan, _⟩ := exists_canonical_coloring C
    let σ : PopHSATVar n k → Bool
      | .x v i => decide (C' v = i)
      | .y v i => decide (i.val < (C' v).val)
    refine ⟨σ, ?_⟩
    simp only [popHSAT, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
    have hbool_eq : boolToIntPop (σ ∘ fun p : Fin n × Fin k ↦ PopHSATVar.y p.1 p.2) =
        popOfColor C' := by
      funext v i; simp [boolToIntPop, σ, popOfColor_eq_ite]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (eval_popLastFalse_and_trans_iff _).mpr (by
        rw [hbool_eq]; exact fun v ↦ isPopVec_popOfColor C' v)
    · rw [popHGCPEdgeClauses, CNF.eval_flatMap_eq_true_iff]
      intro p hp
      have hadj : G.Adj p.1 p.2 := ((mem_directedEdgeList G).mp hp).2
      rw [CNF.eval_map_eq_true_iff]
      intro i _
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq, σ, decide_eq_false_iff_not]
      by_cases h1 : C' p.1 = i
      · right; intro h2; exact C'.valid hadj (h1.trans h2.symm)
      · left; exact h1
    · rw [eval_popHLinkClauses_iff]
      refine ⟨fun v hk' ↦ ?_, fun v i hi ↦ ?_⟩
      · simp only [σ]
        by_cases h0 : C' v = ⟨0, hk'⟩
        · simp [h0]
        · have hpos : 0 < (C' v).val := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
          simp [h0, hpos]
      · simp only [σ]
        have hiLt := i.isLt
        by_cases hci : C' v = i
        · simp [hci, show i.val - 1 < i.val by omega]
        · have hne : (C' v).val ≠ i.val := fun h ↦ hci (Fin.ext h)
          by_cases hlt : i.val - 1 < (C' v).val
          · have hgt : i.val < (C' v).val := by omega
            simp [hci, hlt, hgt]
          · simp [hci, hlt]
    · rw [popWeakAsymClauses, CNF.eval_map_eq_true_iff]
      intro v hv
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
      simp only [hv, ↓reduceDIte, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Literal.eval_mk, beq_iff_eq, Function.comp_apply, σ, decide_eq_false_iff_not]
      have hle := hcan.color_le_vertex v
      omega
    · rw [popHSymBreak2Clauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_map_eq_true_iff]
      intro i hi
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      simp only [hi, ↓reduceDIte, Clause.eval_cons, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
        σ, decide_eq_false_iff_not]
      by_cases hcv : C' v = i
      · right
        rw [Clause.eval_eq_true_iff]
        have hiLt := i.isLt
        have hlt : (⟨i.val - 1, by omega⟩ : Fin k) < C' v := by
          rw [hcv]; exact Fin.lt_def.mpr (by change i.val - 1 < i.val; omega)
        obtain ⟨u, hu_ge, hu_lt, hcu⟩ := hcan.exists_earlier_color hlt
        refine ⟨(PopHSATVar.x u ⟨i.val - 1, by omega⟩, true), ?_, by simp [hcu]⟩
        exact List.mem_map.mpr
          ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hu_ge, hu_lt]⟩, rfl⟩
      · left; exact hcv

end Papers.arxiv_2403_15961
