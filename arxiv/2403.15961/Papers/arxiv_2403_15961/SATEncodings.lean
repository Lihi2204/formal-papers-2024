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
public import Papers.arxiv_2403_15961.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Sequential Counter and Assignment SAT Encodings (`ASS-S` and `ASS-S-B`)

This module formalizes the Sinz sequential counter at-most-one encoding and the assignment CNF SAT
encodings from Section 2.2 of Faber, Jabrayilov, and Mutzel (`arXiv:2403.15961`,
`main.tex`, lines 509–602) using `Cslib.Logic.PL.CNF`:

* Sequential counter at-most-one encoding (`eq:seq1`–`eq:seq4`, `main.tex:536-544`), including a
  disproof witnessing the missing negation on `s_{v, k-1}` in the literal text of (`eq:seq4`) and
  the exact correctness and `3k - 4` clause count of the standard Sinz sequential counter.
* Assignment SAT encodings: `ASS-S` (`assSAT`) for GCP and `ASS-S-B` (`assBCPSAT`) for BCP.

## Main results

* `seqAtMostOneLiteral_not_atMostOne`, `seqAtMostOne_length`, and `seqAtMostOne_satisfiable_iff`:
  counterexample to the literal typo in (`eq:seq4`) and full semantics + `3k - 4` clause count of
  the repaired Sinz sequential counter.
* `assSAT_satisfiable_iff` and `assBCPSAT_satisfiable_iff`: equisatisfiability of `ASS-S` and
  `ASS-S-B` with `SimpleGraph.Colorable` and `BandwidthColorable`.
* `mem_closeColorPairList`, `nodup_closeColorPairList`, and `assBCPSAT_length_eq`: structural and
  clause-count API used in the size comparison (`SizeAnalysis`).
-/

public section

namespace Papers.arxiv_2403_15961

open Cslib.Logic.PL

private lemma list_length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx), List.length_cons]
    ring

/-! ### 1. Sequential Counter At-Most-One Encoding (`eq:seq1`–`eq:seq4`, `main.tex:536-544`) -/

/-- Variables for a single vertex's sequential counter encoding: `k` color variables `x_i` and
`k - 1` auxiliary counter variables `s_j`. -/
inductive SeqVar (k : ℕ) : Type
  /-- Color assignment variable `x_i` for `i ∈ Fin k`. -/
  | x : Fin k → SeqVar k
  /-- Auxiliary counter variable `s_j` for `j ∈ Fin (k - 1)`. -/
  | s : Fin (k - 1) → SeqVar k
  deriving DecidableEq

/-- The literal sequential counter clauses printed in `main.tex:539-542`, where (`eq:seq4`) writes
`¬x_{v, k} ∨ s_{v, k-1}` (missing the negation on `s_{v, k-1}`). -/
def seqAtMostOneLiteral (k : ℕ) : CNF (SeqVar k) :=
  if hk : 2 ≤ k then
    let c1 : CNF (SeqVar k) := (List.finRange (k - 1)).map fun i ↦
      [(SeqVar.x ⟨i.val, by omega⟩, false), (SeqVar.s i, true)]
    let c2 : CNF (SeqVar k) := ((List.finRange (k - 1)).filter fun i ↦ 0 < i.val).map fun i ↦
      [(SeqVar.s ⟨i.val - 1, by omega⟩, false), (SeqVar.s i, true)]
    let c3 : CNF (SeqVar k) := ((List.finRange (k - 1)).filter fun i ↦ 0 < i.val).map fun i ↦
      [(SeqVar.x ⟨i.val, by omega⟩, false), (SeqVar.s ⟨i.val - 1, by omega⟩, false)]
    let c4 : CNF (SeqVar k) :=
      [[(SeqVar.x ⟨k - 1, by omega⟩, false), (SeqVar.s ⟨k - 2, by omega⟩, true)]]
    c1 ++ c2 ++ c3 ++ c4
  else []

/-- Disproof of the literal at-most-one claim for (`eq:seq1`)–(`eq:seq4`) (`main.tex:536-542`):
for `k = 2`, the assignment setting `x_1 = true`, `x_2 = true`, and `s_1 = true` satisfies all
literal clauses even though two distinct colors are assigned simultaneously. -/
theorem seqAtMostOneLiteral_not_atMostOne :
    ∃ σ : SeqVar 2 → Bool,
      (seqAtMostOneLiteral 2).eval σ = true ∧
      σ (SeqVar.x ⟨0, by omega⟩) = true ∧ σ (SeqVar.x ⟨1, by omega⟩) = true := by
  refine ⟨fun _ ↦ true, ?_, rfl, rfl⟩
  decide

/-- Standard Sinz (2005) sequential counter at-most-one encoding (`main.tex:539-542` with the
missing negation restored in (`eq:seq4`): `¬x_{v, k} ∨ ¬s_{v, k-1}`). -/
def seqAtMostOne (k : ℕ) : CNF (SeqVar k) :=
  if hk : 2 ≤ k then
    let c1 : CNF (SeqVar k) := (List.finRange (k - 1)).map fun i ↦
      [(SeqVar.x ⟨i.val, by omega⟩, false), (SeqVar.s i, true)]
    let c2 : CNF (SeqVar k) := ((List.finRange (k - 1)).filter fun i ↦ 0 < i.val).map fun i ↦
      [(SeqVar.s ⟨i.val - 1, by omega⟩, false), (SeqVar.s i, true)]
    let c3 : CNF (SeqVar k) := ((List.finRange (k - 1)).filter fun i ↦ 0 < i.val).map fun i ↦
      [(SeqVar.x ⟨i.val, by omega⟩, false), (SeqVar.s ⟨i.val - 1, by omega⟩, false)]
    let c4 : CNF (SeqVar k) :=
      [[(SeqVar.x ⟨k - 1, by omega⟩, false), (SeqVar.s ⟨k - 2, by omega⟩, false)]]
    c1 ++ c2 ++ c3 ++ c4
  else []

private lemma length_filter_pos_finRange (m : ℕ) :
    ((List.finRange m).filter fun i : Fin m ↦ decide (0 < i.val)).length = m - 1 := by
  have hnodup : ((List.finRange m).filter fun i : Fin m ↦ decide (0 < i.val)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hbij : ((List.finRange m).filter fun i : Fin m ↦ decide (0 < i.val)).toFinset.card =
      (Finset.range (m - 1)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val - 1) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hi
      have := i.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at ha hb
      exact Fin.ext (by omega)
    · intro r hr
      have hlt : r < m - 1 := Finset.mem_range.mp hr
      refine ⟨⟨r + 1, by omega⟩, ?_, by change r + 1 - 1 = r; omega⟩
      simp
  rw [hbij, Finset.card_range]

/-- Exact clause count of the sequential counter encoding: `3k - 4` clauses for `k ≥ 2`
(`main.tex:536`). -/
theorem seqAtMostOne_length {k : ℕ} (hk : 2 ≤ k) :
    (seqAtMostOne k).length = 3 * k - 4 := by
  simp only [seqAtMostOne, hk, ↓reduceDIte, List.length_append, List.length_map,
    List.length_finRange, List.length_singleton, length_filter_pos_finRange]
  omega

/-- Exact semantics of the repaired sequential counter encoding `seqAtMostOne k`: an assignment to
`x_1, ..., x_k` extends to a satisfying assignment of `seqAtMostOne k` if and only if at most one
`x_i` is `true`. -/
theorem seqAtMostOne_satisfiable_iff (k : ℕ) (xVal : Fin k → Bool) :
    (∃ sVal : Fin (k - 1) → Bool,
      (seqAtMostOne k).eval (fun v ↦ match v with | .x i => xVal i | .s j => sVal j) = true) ↔
    (∀ i j : Fin k, xVal i = true → xVal j = true → i = j) := by
  by_cases hk : 2 ≤ k
  · constructor
    · rintro ⟨sVal, heval⟩
      simp only [seqAtMostOne, hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true,
        CNF.eval_map_eq_true_iff, CNF.eval_cons, CNF.eval_nil, Bool.and_true] at heval
      obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := heval
      have hs_mono : ∀ {a b : Fin (k - 1)}, a ≤ b → sVal a = true → sVal b = true := by
        intro a b hab hsa
        obtain ⟨av, ha⟩ := a
        obtain ⟨bv, hb⟩ := b
        have hle : av ≤ bv := hab
        clear hab
        revert hb
        refine Nat.le_induction (m := av) (fun _ ↦ hsa) (fun m hm ih hmb ↦ ?_) bv hle
        have hprev : sVal ⟨m, by omega⟩ = true := ih (by omega)
        have hcl := hc2 ⟨m + 1, hmb⟩ (by simp)
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq] at hcl
        rcases hcl with hfalse | htrue
        · have hsub : (⟨(⟨m + 1, hmb⟩ : Fin (k - 1)).val - 1, by omega⟩ : Fin (k - 1)) =
              ⟨m, by omega⟩ := Fin.ext (by change m + 1 - 1 = m; omega)
          rw [hsub, hprev] at hfalse
          exact absurd hfalse (by decide)
        · exact htrue
      have hnot_lt : ∀ i j : Fin k, i < j → xVal i = true → xVal j = true → False := by
        intro i j hij hxi hxj
        have hiLt := i.isLt
        have hjLt := j.isLt
        have hi1 : i.val < k - 1 := by omega
        have hcl1 := hc1 ⟨i.val, hi1⟩ (List.mem_finRange _)
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq] at hcl1
        have hsi : sVal ⟨i.val, hi1⟩ = true := by
          rcases hcl1 with hfalse | htrue
          · have hiEq : (⟨(⟨i.val, hi1⟩ : Fin (k - 1)).val, by omega⟩ : Fin k) = i :=
              Fin.ext rfl
            rw [hiEq, hxi] at hfalse; exact absurd hfalse (by decide)
          · exact htrue
        have hsj : sVal ⟨j.val - 1, by omega⟩ = true :=
          hs_mono (Fin.le_def.mpr (show i.val ≤ j.val - 1 by omega)) hsi
        by_cases hjLast : j.val < k - 1
        · have hcl3 := hc3 ⟨j.val, hjLast⟩ (by simp; omega)
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
            Bool.or_eq_true, beq_iff_eq] at hcl3
          rcases hcl3 with hfalse | hfalse
          · have hjEq : (⟨(⟨j.val, hjLast⟩ : Fin (k - 1)).val, by omega⟩ : Fin k) = j :=
              Fin.ext rfl
            rw [hjEq, hxj] at hfalse; exact absurd hfalse (by decide)
          · have hjm : (⟨(⟨j.val, hjLast⟩ : Fin (k - 1)).val - 1, by omega⟩ : Fin (k - 1)) =
                ⟨j.val - 1, by omega⟩ := Fin.ext rfl
            rw [hjm, hsj] at hfalse; exact absurd hfalse (by decide)
        · have hjEq : j = ⟨k - 1, by omega⟩ := Fin.ext (show j.val = k - 1 by omega)
          have hjm : (⟨j.val - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ :=
            Fin.ext (show j.val - 1 = k - 2 by omega)
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
            Bool.or_eq_true, beq_iff_eq] at hc4
          rcases hc4 with hfalse | hfalse
          · rw [← hjEq, hxj] at hfalse; exact absurd hfalse (by decide)
          · rw [← hjm, hsj] at hfalse; exact absurd hfalse (by decide)
      intro i j hxi hxj
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim (hnot_lt i j hlt hxi hxj)
      · exact heq
      · exact False.elim (hnot_lt j i hgt hxj hxi)
    · intro hamo
      let sVal : Fin (k - 1) → Bool := fun j ↦ decide (∃ r : Fin k, r.val ≤ j.val ∧ xVal r = true)
      refine ⟨sVal, ?_⟩
      simp only [seqAtMostOne, hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true,
        CNF.eval_map_eq_true_iff, CNF.eval_cons, CNF.eval_nil, Bool.and_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i _
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq]
        by_cases hx : xVal ⟨i.val, by omega⟩ = true
        · right; exact decide_eq_true ⟨⟨i.val, by omega⟩, le_rfl, hx⟩
        · left; simpa using hx
      · intro i hi
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq]
        by_cases hs : sVal ⟨i.val - 1, by omega⟩ = true
        · right
          simp only [sVal, decide_eq_true_eq] at hs ⊢
          obtain ⟨r, hr_le, hxr⟩ := hs
          exact ⟨r, by omega, hxr⟩
        · left; simpa using hs
      · intro i hi
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq]
        by_cases hx : xVal ⟨i.val, by omega⟩ = true
        · right
          simp only [sVal, decide_eq_false_iff_not, not_exists, not_and]
          intro r hr hxr
          have heq := hamo r ⟨i.val, by omega⟩ hxr hx
          have : r.val = i.val := congrArg Fin.val heq
          omega
        · left; simpa using hx
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq]
        by_cases hx : xVal ⟨k - 1, by omega⟩ = true
        · right
          simp only [sVal, decide_eq_false_iff_not, not_exists, not_and]
          intro r hr hxr
          have heq := hamo r ⟨k - 1, by omega⟩ hxr hx
          have : r.val = k - 1 := congrArg Fin.val heq
          omega
        · left; simpa using hx
  · constructor
    · intro _ i j _ _
      have := i.isLt; have := j.isLt
      exact Fin.ext (by omega)
    · intro _
      refine ⟨fun _ ↦ false, ?_⟩
      simp [seqAtMostOne, hk]

/-! ### 2. Assignment SAT Encodings (`ASS-S` and `ASS-S-B`, `main.tex:523-601`) -/

/-- Variable type for the assignment SAT encodings `ASS-S` and `ASS-S-B`. -/
inductive AssSATVar (n k : ℕ) : Type
  /-- Color variable `x_{v, i}` (`v ∈ Fin n, i ∈ Fin k`). -/
  | x : Fin n → Fin k → AssSATVar n k
  /-- Auxiliary sequential-counter variable `s_{v, j}` (`v ∈ Fin n, j ∈ Fin (k - 1)`). -/
  | s : Fin n → Fin (k - 1) → AssSATVar n k
  deriving DecidableEq

/-- At-least-one color clauses (`ASS-SAT:a`, `main.tex:524`): `⋁_{i=1}^k x_{v, i}` for `v ∈ V`. -/
def assAtLeastOneClauses (n k : ℕ) : CNF (AssSATVar n k) :=
  (List.finRange n).map fun v ↦ (List.finRange k).map fun i ↦ (AssSATVar.x v i, true)

/-- GCP edge clauses (`ASS-SAT:b`, `main.tex:525`): `¬x_{u, i} ∨ ¬x_{v, i}` for `{u, v} ∈ E`. -/
def assGCPEdgeClauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    CNF (AssSATVar n k) :=
  (directedEdgeList G).flatMap fun p ↦
    (List.finRange k).map fun i ↦ [(AssSATVar.x p.1 i, false), (AssSATVar.x p.2 i, false)]

/-- Sequential at-most-one clauses lifted across all vertices `v ∈ Fin n` (`eq:seq1`–`eq:seq4`,
with repaired (`eq:seq4`)). -/
def assSeqClauses (n k : ℕ) : CNF (AssSATVar n k) :=
  (List.finRange n).flatMap fun v ↦
    (seqAtMostOne k).relabel fun
      | .x i => AssSATVar.x v i
      | .s j => AssSATVar.s v j

/-- Assignment symmetry-breaking unit clauses (`eq:Asymm_ASS1-S`, `main.tex:555`):
`¬x_{v, i}` for `i > v`. -/
def assSymBreak1Clauses (n k : ℕ) : CNF (AssSATVar n k) :=
  (List.finRange n).flatMap fun v ↦
    ((List.finRange k).filter fun i ↦ decide (v.val < i.val)).map fun i ↦ [(AssSATVar.x v i, false)]

/-- Assignment symmetry-breaking clauses (`eq:Asymm_ASS2-S`, `main.tex:556`):
`¬x_{v, i} ∨ ⋁_{u = i-1}^{v-1} x_{u, i-1}` for `v ∈ V \ {1, |V|}`, `i = 2, ..., k`. -/
def assSymBreak2Clauses (n k : ℕ) : CNF (AssSATVar n k) :=
  ((List.finRange n).filter fun v ↦ decide (0 < v.val ∧ v.val + 1 < n)).flatMap fun v ↦
    ((List.finRange k).filter fun i ↦ decide (0 < i.val)).map fun i ↦
      if hi : 0 < i.val then
        (AssSATVar.x v i, false) ::
          ((List.finRange n).filter fun u ↦ decide (i.val - 1 ≤ u.val ∧ u.val < v.val)).map
            fun u ↦ (AssSATVar.x u ⟨i.val - 1, by omega⟩, true)
      else []

/-- Full assignment SAT encoding `ASS-S` for the GCP (`main.tex:564-566`). -/
def assSAT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : CNF (AssSATVar n k) :=
  assAtLeastOneClauses n k ++ assGCPEdgeClauses G k ++ assSeqClauses n k ++
    assSymBreak1Clauses n k ++ assSymBreak2Clauses n k

/-- Ordered pairs `(i, j) ∈ Fin k × Fin k` with `|i - j| < d`. -/
def closeColorPairList (k d : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i ↦
    ((List.finRange k).filter fun j ↦ decide (Nat.dist i.val j.val < d)).map (i, ·)

/-- BCP edge clauses (`ASS-SAT-BCP:edge`, `main.tex:591`): `¬x_{u, i} ∨ ¬x_{v, j}` for every edge
`e = {u, v} ∈ E` and `i, j ∈ Fin k` with `|i - j| < d(e)`. -/
def assBCPEdgeClauses {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) : CNF (AssSATVar n k) :=
  (directedEdgeList G).flatMap fun p ↦
    (closeColorPairList k (d s(p.1, p.2))).map fun ij ↦
      [(AssSATVar.x p.1 ij.1, false), (AssSATVar.x p.2 ij.2, false)]

/-- Full assignment SAT encoding `ASS-S-B` for the BCP (`main.tex:598-600`). -/
def assBCPSAT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) : CNF (AssSATVar n k) :=
  assAtLeastOneClauses n k ++ assSeqClauses n k ++ assBCPEdgeClauses G d k

/-- Exact equisatisfiability of `ASS-S` (`main.tex:564-566`) with `k`-colorability. -/
theorem assSAT_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (assSAT G k).Satisfiable ↔ G.Colorable k := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [assSAT, CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨⟨⟨⟨halo, hedge⟩, _⟩, _⟩, _⟩ := hσ
    have hex : ∀ v : Fin n, ∃ i : Fin k, σ (AssSATVar.x v i) = true := by
      intro v
      rw [assAtLeastOneClauses, CNF.eval_map_eq_true_iff] at halo
      have hcl := halo v (List.mem_finRange v)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hval⟩ := hcl
      simp only [List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      exact ⟨i, hval⟩
    classical
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ (hex v).choose) ?_⟩
    intro u v hadj heq
    rw [assGCPEdgeClauses, CNF.eval_flatMap_eq_true_iff] at hedge
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
    · have hp := hedge (u, v) ((mem_directedEdgeList G).mpr ⟨hlt, hadj⟩)
      rw [CNF.eval_map_eq_true_iff] at hp
      have hcl := hp ((hex u).choose) (List.mem_finRange _)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      have hu := (hex u).choose_spec
      have hv := (hex v).choose_spec
      rw [← heq] at hv
      rcases hcl with h | h <;> simp_all
    · have hp := hedge (v, u) ((mem_directedEdgeList G).mpr ⟨hgt, hadj.symm⟩)
      rw [CNF.eval_map_eq_true_iff] at hp
      have hcl := hp ((hex u).choose) (List.mem_finRange _)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      have hu := (hex u).choose_spec
      have hv := (hex v).choose_spec
      rw [← heq] at hv
      rcases hcl with h | h <;> simp_all
  · rintro ⟨C⟩
    obtain ⟨C', hcan, _⟩ := exists_canonical_coloring C
    let xVal : Fin n → Fin k → Bool := fun v i ↦ decide (C' v = i)
    have hseq : ∀ v : Fin n, ∃ sVal : Fin (k - 1) → Bool,
        (seqAtMostOne k).eval (fun w ↦ match w with | .x i => xVal v i | .s j => sVal j) = true :=
      fun v ↦ (seqAtMostOne_satisfiable_iff k (xVal v)).mpr fun i j hi hj ↦ by
        simp only [xVal, decide_eq_true_eq] at hi hj
        exact hi.symm.trans hj
    classical
    let σ : AssSATVar n k → Bool
      | .x v i => xVal v i
      | .s v j => (hseq v).choose j
    refine ⟨σ, ?_⟩
    simp only [assSAT, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [assAtLeastOneClauses, CNF.eval_map_eq_true_iff]
      intro v _
      rw [Clause.eval_eq_true_iff]
      exact ⟨(AssSATVar.x v (C' v), true),
        List.mem_map.mpr ⟨C' v, List.mem_finRange _, rfl⟩, by simp [σ, xVal]⟩
    · rw [assGCPEdgeClauses, CNF.eval_flatMap_eq_true_iff]
      intro p hp
      have hadj : G.Adj p.1 p.2 := ((mem_directedEdgeList G).mp hp).2
      rw [CNF.eval_map_eq_true_iff]
      intro i _
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq, σ, xVal, decide_eq_false_iff_not]
      by_cases h1 : C' p.1 = i
      · right; intro h2; exact C'.valid hadj (h1.trans h2.symm)
      · left; exact h1
    · rw [assSeqClauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_relabel]
      have hcomp : (σ ∘ fun w : SeqVar k ↦ match w with
          | .x i => AssSATVar.x v i | .s j => AssSATVar.s v j) =
          (fun w : SeqVar k ↦ match w with | .x i => xVal v i | .s j => (hseq v).choose j) := by
        funext w; cases w <;> rfl
      rw [hcomp]
      exact (hseq v).choose_spec
    · rw [assSymBreak1Clauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_map_eq_true_iff]
      intro i hi
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        beq_iff_eq, σ, xVal, decide_eq_false_iff_not]
      intro heq
      have hle := hcan.color_le_vertex v
      rw [heq] at hle
      omega
    · rw [assSymBreak2Clauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_map_eq_true_iff]
      intro i hi
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      simp only [hi, ↓reduceDIte, Clause.eval_cons, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
        σ, xVal, decide_eq_false_iff_not]
      by_cases hcv : C' v = i
      · right
        rw [Clause.eval_eq_true_iff]
        have hiLt := i.isLt
        have hlt : (⟨i.val - 1, by omega⟩ : Fin k) < C' v := by
          rw [hcv]; exact Fin.lt_def.mpr (by change i.val - 1 < i.val; omega)
        obtain ⟨u, hu_ge, hu_lt, hcu⟩ := hcan.exists_earlier_color hlt
        refine ⟨(AssSATVar.x u ⟨i.val - 1, by omega⟩, true), ?_, by simp [hcu]⟩
        exact List.mem_map.mpr
          ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hu_ge, hu_lt]⟩, rfl⟩
      · left; exact hcv

/-- Exact equisatisfiability of `ASS-S-B` (`main.tex:598-600`) with `BandwidthColorable`. -/
theorem assBCPSAT_satisfiable_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) (k : ℕ) :
    (assBCPSAT G d k).Satisfiable ↔ BandwidthColorable G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [assBCPSAT, CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨⟨halo, _⟩, hedge⟩ := hσ
    have hex : ∀ v : Fin n, ∃ i : Fin k, σ (AssSATVar.x v i) = true := by
      intro v
      rw [assAtLeastOneClauses, CNF.eval_map_eq_true_iff] at halo
      have hcl := halo v (List.mem_finRange v)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hval⟩ := hcl
      simp only [List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      exact ⟨i, hval⟩
    classical
    refine ⟨⟨fun v ↦ (hex v).choose, ?_⟩⟩
    intro u v hadj
    rw [assBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff] at hedge
    by_contra hlt_d
    push Not at hlt_d
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
    · have hp := hedge (u, v) ((mem_directedEdgeList G).mpr ⟨hlt, hadj⟩)
      rw [CNF.eval_map_eq_true_iff] at hp
      have hmem : ((hex u).choose, (hex v).choose) ∈ closeColorPairList k (d s(u, v)) := by
        simp [closeColorPairList, hlt_d]
      have hcl := hp _ hmem
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      have hu := (hex u).choose_spec
      have hv := (hex v).choose_spec
      rcases hcl with h | h <;> simp_all
    · have hp := hedge (v, u) ((mem_directedEdgeList G).mpr ⟨hgt, hadj.symm⟩)
      rw [CNF.eval_map_eq_true_iff] at hp
      have hlt_d' : Nat.dist ((hex v).choose).val ((hex u).choose).val < d s(v, u) := by
        rw [Nat.dist_comm, Sym2.eq_swap]; exact hlt_d
      have hmem : ((hex v).choose, (hex u).choose) ∈ closeColorPairList k (d s(v, u)) := by
        simp [closeColorPairList, hlt_d']
      have hcl := hp _ hmem
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hcl
      have hu := (hex u).choose_spec
      have hv := (hex v).choose_spec
      rcases hcl with h | h <;> simp_all
  · rintro ⟨c⟩
    let xVal : Fin n → Fin k → Bool := fun v i ↦ decide (c.color v = i)
    have hseq : ∀ v : Fin n, ∃ sVal : Fin (k - 1) → Bool,
        (seqAtMostOne k).eval (fun w ↦ match w with | .x i => xVal v i | .s j => sVal j) = true :=
      fun v ↦ (seqAtMostOne_satisfiable_iff k (xVal v)).mpr fun i j hi hj ↦ by
        simp only [xVal, decide_eq_true_eq] at hi hj
        exact hi.symm.trans hj
    classical
    let σ : AssSATVar n k → Bool
      | .x v i => xVal v i
      | .s v j => (hseq v).choose j
    refine ⟨σ, ?_⟩
    simp only [assBCPSAT, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [assAtLeastOneClauses, CNF.eval_map_eq_true_iff]
      intro v _
      rw [Clause.eval_eq_true_iff]
      exact ⟨(AssSATVar.x v (c.color v), true),
        List.mem_map.mpr ⟨c.color v, List.mem_finRange _, rfl⟩, by simp [σ, xVal]⟩
    · rw [assSeqClauses, CNF.eval_flatMap_eq_true_iff]
      intro v _
      rw [CNF.eval_relabel]
      have hcomp : (σ ∘ fun w : SeqVar k ↦ match w with
          | .x i => AssSATVar.x v i | .s j => AssSATVar.s v j) =
          (fun w : SeqVar k ↦ match w with | .x i => xVal v i | .s j => (hseq v).choose j) := by
        funext w; cases w <;> rfl
      rw [hcomp]
      exact (hseq v).choose_spec
    · rw [assBCPEdgeClauses, CNF.eval_flatMap_eq_true_iff]
      intro p hp
      have hadj : G.Adj p.1 p.2 := ((mem_directedEdgeList G).mp hp).2
      rw [CNF.eval_map_eq_true_iff]
      intro ij hij
      simp only [closeColorPairList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at hij
      obtain ⟨i, j, hdist, rfl⟩ := hij
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq, σ, xVal, decide_eq_false_iff_not]
      by_cases h1 : c.color p.1 = i
      · right; intro h2
        have hval := c.valid hadj
        rw [h1, h2] at hval
        omega
      · left; exact h1


/-- Membership characterization for `closeColorPairList`. -/
theorem mem_closeColorPairList {k d : ℕ} {p : Fin k × Fin k} :
    p ∈ closeColorPairList k d ↔ Nat.dist p.1.val p.2.val < d := by
  cases p; simp [closeColorPairList]

/-- `closeColorPairList k d` has no duplicate entries. -/
theorem nodup_closeColorPairList (k d : ℕ) : (closeColorPairList k d).Nodup := by
  rw [closeColorPairList, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_finRange k).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · refine (List.nodup_finRange k).imp_of_mem fun {i₁ i₂} _ _ hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := hp₁
    obtain ⟨j₂, _, heq⟩ := hp₂
    exact hne (Prod.mk.inj heq).1.symm

/-- Decomposition of the clause count of `ASS-S-B` (`main.tex:598-600`) for `k ≥ 2`:
`(3k - 3) * n` vertex clauses plus the sum of edge-clause counts over `directedEdgeList G`. -/
theorem assBCPSAT_length_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (assBCPSAT G d k).length =
      (3 * k - 3) * n +
        ((directedEdgeList G).map
          fun p ↦ (closeColorPairList k (d s(p.1, p.2))).length).sum := by
  have hrel : ∀ v : Fin n,
      ((seqAtMostOne k).relabel fun
        | .x i => AssSATVar.x v i
        | .s j => AssSATVar.s v j).length = 3 * k - 4 := fun v ↦ by
    rw [CNF.relabel, List.length_map, seqAtMostOne_length hk]
  have halo : (assAtLeastOneClauses n k).length = n := by
    simp [assAtLeastOneClauses]
  have hseq : (assSeqClauses n k).length = n * (3 * k - 4) := by
    rw [assSeqClauses, list_length_flatMap_const _ _ (3 * k - 4) (fun v _ ↦ hrel v),
      List.length_finRange]
  have hedge : (assBCPEdgeClauses G d k).length =
      ((directedEdgeList G).map
        fun p ↦ (closeColorPairList k (d s(p.1, p.2))).length).sum := by
    simp only [assBCPEdgeClauses, List.length_flatMap, List.length_map]
  simp only [assBCPSAT, List.length_append, halo, hseq, hedge]
  have h3 : n + n * (3 * k - 4) = (3 * k - 3) * n := by
    have : (3 * k - 4) + 1 = 3 * k - 3 := by omega
    calc n + n * (3 * k - 4) = ((3 * k - 4) + 1) * n := by ring
      _ = (3 * k - 3) * n := by rw [this]
  omega

end Papers.arxiv_2403_15961
