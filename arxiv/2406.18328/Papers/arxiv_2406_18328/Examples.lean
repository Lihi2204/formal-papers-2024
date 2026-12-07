module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Baumgartner, Sicco Verwer, "PDFA
   Distillation via String Probability Queries", arXiv:2406.18328,
   https://arxiv.org/abs/2406.18328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18328.Hypothesis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete PDFA Examples, Non-Vacuity Witnesses, and Counterexamples

This module formalizes Figure 1 (`main.tex:89-119`) and provides:

1. An unconditional non-degenerate joint-hypothesis non-vacuity witness on the 3-state PDFA of
   Figure 1 (`fig1PDFA`), simultaneously instantiating Lemmas 1–3, Theorem 1 (both Repair 1 and
   Lookahead Repair 2), and the Section 3.3 counterexample parsing theorem.
2. Public compiling counterexamples under standard Lean axioms substantiating each item in
   `README.md` (`## Formalization Notes`):
   * `literal_alg23_refutes_lemma1`: a 5-state everywhere-proper PDFA (`P(aa) = 1/2`,
     `P(aaa) = 1/6`, `P(b) = 1/3`) where literal Algorithm 2 + Algorithm 3 + DFS on `fullTree 3`
     yields `dfsStringProbLiteral ... [a, a, a] = 0 ≠ 1/6 = P(aaa)`, refuting Lemma 1
     (`main.tex:431-434`).
   * `literal_alg23_refutes_lemma2_lemma3_theorem1`: a 3-state everywhere-proper PDFA
     (`P(a) = 1/2`, `P(bb) = 1/2`) where literal Algorithm 2 + Algorithm 3 + DFS on `fullTree d`
     for every `d ≥ 2` yields `m_lit(q₀, a) = 1 ≠ 1/2`, `π_lit(q₀, a) = 2/3 ≠ 1/2`, and exploding
     `π_lit(q_{bb}) = 3/2 ≠ 1`, refuting Lemmas 2–3 and Theorem 1 (`main.tex:442-467`).
   * `theorem1_requires_pos_pathProb`: a pair of 2- and 3-state everywhere-proper PDFAs
     (`cexZeroBranchPDFA`, `cexZeroBranchAltPDFA`) with identical `stringProb` and
     `pathProb [0] = 0` but distinct stopping probabilities (`1` vs `0`) at `mtr start [0]`
     (where `dfsPathProb [0] = 0` at every depth), showing estimator-independent
     unidentifiability regardless of `0 / 0` convention.
   * `lemma2_requires_proper_pdfa`: a 3-state division-by-zero-free improper PDFA
     (`cexImproperPDFA`, with `π(q₀) = 1/2`, `π(q₀, 0) = 1/4` to halting state `q₁`,
     `π(q₀, 1) = 1/4` to non-halting loop `q₂`) where `∑ b, m(q₀, b) = 1/4 > 0` and
     `dfsTransEst [] 0 = 1/2` for all `d ≥ 1`, failing to converge to both `P([0] Σ*) = 1/4`
     (Lemma 2) and `π(q₀, 0) = 1/4` (Theorem 1).
   * `literal_alg6_rejects_zero_error_merge`: under literal Algorithm 6 (`s_min ← 0`,
     `score < s_min`, `main.tex:284, 287`), even a zero-error self-merge on `fig1PDFA` is rejected.
   * `consistencyDist_zero_stopEst_singularity`: concrete witness of the `0 / 0 = 0` singularity in
     Equation (1) (`consistencyDist` vs `pathConsistencyDist`) when `P xb = 0` and
     `0 < dfsPathProb P T xb`.

## Main definitions

* `fig1PDFA`, `fig1RootApproxPDFA`: the 3-state PDFA from Figure 1 (`main.tex:89-119`) and a
  root-only 1-state hypothesis producing a counterexample `[1]`.
* `cexLemma1PDFA`, `cexLiteralLimitPDFA`, `cexZeroBranchPDFA`, `cexZeroBranchAltPDFA`,
  `cexImproperPDFA`: concrete PDFA counterexamples.

## Main results

* `fig1PDFA_isEverywhereProper`, `fig1PDFA_pathProb_pos`, `nonvacuity_main_theorems`.
* `literal_alg23_refutes_lemma1`, `literal_alg23_refutes_lemma2_lemma3_theorem1`.
* `theorem1_requires_pos_pathProb`, `lemma2_requires_proper_pdfa`,
  `literal_alg6_rejects_zero_error_merge`, `consistencyDist_zero_stopEst_singularity`.
-/

public section

namespace Papers.arxiv_2406_18328

open Filter Finset
open scoped Topology

/-! ### Figure 1: Three-State PDFA (`main.tex:89-119`) -/

/-- The three-state PDFA of Figure 1 (`main.tex:89-119`) over alphabet `Fin 2` (`0 = a`, `1 = b`)
and states `Fin 3` (`0 = q₀`, `1 = q₁`, `2 = q₂`):
* `q₀`: `π(q₀) = 0.1`, `a / 0.3 → q₀`, `b / 0.6 → q₁`;
* `q₁`: `π(q₁) = 0.3`, `a / 0.2 → q₀`, `b / 0.5 → q₂`;
* `q₂`: `π(q₂) = 0.1`, `a / 0.2 → q₂`, `b / 0.7 → q₂`. -/
noncomputable def fig1PDFA : PDFA (Fin 3) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 2
    | 2, 0 => 2
    | 2, 1 => 2
  transProb q a :=
    match q, a with
    | 0, 0 => 3 / 10
    | 0, 1 => 6 / 10
    | 1, 0 => 2 / 10
    | 1, 1 => 5 / 10
    | 2, 0 => 2 / 10
    | 2, 1 => 7 / 10
  stopProb q :=
    match q with
    | 0 => 1 / 10
    | 1 => 3 / 10
    | 2 => 1 / 10
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Figure 1's PDFA is everywhere proper (every stopping probability is at least `1 / 10`). -/
theorem fig1PDFA_isEverywhereProper : fig1PDFA.IsEverywhereProper :=
  fig1PDFA.isEverywhereProper_of_stopProb_pos_lower_bound (ε := 1 / 10) (by norm_num) fun q ↦ by
    fin_cases q <;> simp [fig1PDFA] ; norm_num

/-- Every finite string has strictly positive path probability in `fig1PDFA`. -/
theorem fig1PDFA_pathProbFrom_pos (q : Fin 3) (x : List (Fin 2)) :
    0 < fig1PDFA.pathProbFrom q x := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    rw [PDFA.pathProbFrom_cons]
    have htp : 0 < fig1PDFA.transProb q a := by
      fin_cases q <;> fin_cases a <;> simp [fig1PDFA]
    exact mul_pos htp (ih (fig1PDFA.tr q a))

theorem fig1PDFA_pathProb_pos (x : List (Fin 2)) : 0 < fig1PDFA.pathProb x := by
  rw [PDFA.pathProb_eq_pathProbFrom]
  exact fig1PDFA_pathProbFrom_pos 0 x

/-- Sample string probabilities in Figure 1: `π(λ) = 1/10`, `π(b) = 9/50`, `π(bb) = 3/100`. -/
theorem fig1PDFA_sample_probs :
    fig1PDFA.stringProb [] = 1 / 10 ∧
      fig1PDFA.stringProb [1] = 9 / 50 ∧
      fig1PDFA.stringProb [1, 1] = 3 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PDFA.stringProb_nil]; simp [fig1PDFA]
  · rw [PDFA.stringProb_eq_pathProb_mul_stopProb, PDFA.pathProb_eq_pathProbFrom]
    simp [Cslib.FLTS.mtr, fig1PDFA]
    norm_num
  · rw [PDFA.stringProb_eq_pathProb_mul_stopProb, PDFA.pathProb_eq_pathProbFrom]
    simp [Cslib.FLTS.mtr, fig1PDFA]
    norm_num

/-- A 1-state hypothesis matching `fig1PDFA` on `[]` (`π(λ) = 1/10`) while differing on `[1]`
(`0 ≠ 9/50`), giving a concrete Section 3.3 counterexample witness on `fullTree 0`. -/
noncomputable def fig1RootApproxPDFA : PDFA Unit (Fin 2) where
  start := ()
  tr _ _ := ()
  transProb _ a :=
    match a with
    | 0 => 9 / 10
    | 1 => 0
  stopProb _ := 1 / 10
  transProb_nonneg _ a := by fin_cases a <;> norm_num
  stopProb_nonneg _ := by norm_num
  sum_prob _ := by simp [Fin.sum_univ_two]; norm_num

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness**: on the 3-state Figure 1
PDFA and the exhausting full-tree sequence `fullTree d = extendFringe^[d] root`, Lemmas 1–3,
Theorem 1 (both Repair 1 and Lookahead Repair 2), and the Section 3.3 counterexample parsing
theorem all hold simultaneously on concrete strings. -/
theorem nonvacuity_main_theorems :
    fig1PDFA.IsEverywhereProper ∧
    (∀ d x, x ∈ (PrefixTree.fullTree d).nodes →
      dfsStringProb fig1PDFA.stringProb (PrefixTree.fullTree d) x = fig1PDFA.stringProb x) ∧
    (∀ d : ℕ, dfsStopEst fig1PDFA.stringProb (PrefixTree.fullTree d) [] = fig1PDFA.stringProb []) ∧
    (∀ a : Fin 2,
      Tendsto (fun d ↦ dfsTransEst fig1PDFA.stringProb (PrefixTree.fullTree d) [] a)
        atTop (𝓝 (prefixProb fig1PDFA.stringProb [a]))) ∧
    (∀ x : List (Fin 2), ∀ a : Fin 2,
      Tendsto (fun d ↦ repairedWeight fig1PDFA.stringProb (PrefixTree.fullTree d) x a)
        atTop (𝓝 (prefixProb fig1PDFA.stringProb (x ++ [a])))) ∧
    (∀ x : List (Fin 2), ∀ a : Fin 2,
      Tendsto (fun d ↦ dfsStopEst fig1PDFA.stringProb (PrefixTree.fullTree d) x)
        atTop (𝓝 (fig1PDFA.stopProb (fig1PDFA.mtr fig1PDFA.start x))) ∧
      Tendsto (fun d ↦ dfsTransEst fig1PDFA.stringProb (PrefixTree.fullTree d) x a)
        atTop (𝓝 (fig1PDFA.transProb (fig1PDFA.mtr fig1PDFA.start x) a))) ∧
    (∀ x : List (Fin 2), ∀ a : Fin 2,
      Tendsto (fun d ↦ dfsStopEstLookahead fig1PDFA.stringProb (PrefixTree.fullTree d) x)
        atTop (𝓝 (fig1PDFA.stopProb (fig1PDFA.mtr fig1PDFA.start x))) ∧
      Tendsto (fun d ↦ dfsTransEstLookahead fig1PDFA.stringProb (PrefixTree.fullTree d) x a)
        atTop (𝓝 (fig1PDFA.transProb (fig1PDFA.mtr fig1PDFA.start x) a))) ∧
    ((∀ y ∈ (PrefixTree.fullTree 0).nodes,
        |fig1PDFA.stringProb y - fig1RootApproxPDFA.stringProb y| ≤ 1 / 10) ∧
      IsCounterexample fig1PDFA.stringProb fig1RootApproxPDFA (1 / 10) [1] ∧
      ([1] : List (Fin 2)) ∉ (PrefixTree.fullTree 0).nodes ∧
      ∃! i : ℕ, i < ([1] : List (Fin 2)).length ∧
        ([1] : List (Fin 2)).take i ∈ (PrefixTree.fullTree 0).nodes ∧
        ([1] : List (Fin 2)).take (i + 1) ∉ (PrefixTree.fullTree 0).nodes) := by
  have hagree : ∀ y ∈ (PrefixTree.fullTree (α := Fin 2) 0).nodes,
      |fig1PDFA.stringProb y - fig1RootApproxPDFA.stringProb y| ≤ 1 / 10 := by
    intro y hy
    rw [PrefixTree.fullTree_zero, PrefixTree.mem_root_iff] at hy
    subst hy
    have h1 : fig1PDFA.stringProb [] = 1 / 10 := fig1PDFA_sample_probs.1
    have h2 : fig1RootApproxPDFA.stringProb [] = 1 / 10 := by
      rw [PDFA.stringProb_nil]
      rfl
    rw [h1, h2, sub_self, abs_zero]
    norm_num
  have hcex : IsCounterexample fig1PDFA.stringProb fig1RootApproxPDFA (1 / 10) [1] := by
    rw [isCounterexample_iff]
    have h1 : fig1PDFA.stringProb [1] = 9 / 50 := fig1PDFA_sample_probs.2.1
    have h2 : fig1RootApproxPDFA.stringProb [1] = 0 := by
      rw [PDFA.stringProb_eq_stringProbFrom, PDFA.stringProbFrom_cons]
      have htp : fig1RootApproxPDFA.transProb () 1 = 0 := rfl
      rw [htp, zero_mul]
    rw [h1, h2, sub_zero, abs_of_pos (by norm_num)]
    norm_num
  have hparse := counterexample_hits_undefined hagree hcex
  exact ⟨fig1PDFA_isEverywhereProper,
    fun d x hx ↦ lemma1_dfs_stringProb_eq_of_pdfa fig1PDFA (PrefixTree.fullTree d) hx,
    fun d ↦ lemma2_root_stopEst_eq fig1PDFA.stringProb (PrefixTree.fullTree d),
    fun a ↦ lemma2_root_transEst_tendsto fig1PDFA_isEverywhereProper.isProper.isStringDist
      PrefixTree.fullTree_isExhausting a,
    fun x a ↦ lemma3_weight_tendsto fig1PDFA.stringProb_nonneg fig1PDFA.summable_stringProb
      PrefixTree.fullTree_isExhausting x a,
    fun x a ↦ theorem1_pdfa fig1PDFA_isEverywhereProper.isProper PrefixTree.fullTree_isExhausting
      (fig1PDFA_pathProb_pos x) a,
    fun x a ↦ theorem1_lookahead_pdfa fig1PDFA_isEverywhereProper.isProper
      PrefixTree.fullTree_isExhausting (fig1PDFA_pathProb_pos x) a,
    hagree, hcex, hparse.1, hparse.2⟩

/-! ### Counterexample 1: Literal Algorithm 2 + Algorithm 3 Refutes Lemma 1 -/

/-- A 5-state everywhere-proper PDFA generating `P(aa) = 1/2`, `P(aaa) = 1/6`, `P(b) = 1/3`, and
`P(x) = 0` for all other strings (`0 = a`, `1 = b`). -/
noncomputable def cexLemma1PDFA : PDFA (Fin 5) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 1
    | 0, 1 => 3
    | 1, 0 => 2
    | 1, 1 => 4
    | 2, 0 => 3
    | 2, 1 => 4
    | 3, _ => 3
    | 4, _ => 4
  transProb q a :=
    match q, a with
    | 0, 0 => 2 / 3
    | 0, 1 => 1 / 3
    | 1, 0 => 1
    | 1, 1 => 0
    | 2, 0 => 1 / 4
    | 2, 1 => 0
    | 3, _ => 0
    | 4, _ => 0
  stopProb q :=
    match q with
    | 0 => 0
    | 1 => 0
    | 2 => 3 / 4
    | 3 => 1
    | 4 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] <;> norm_num

private theorem cexLemma1PDFA_stringProbFrom_three_four (q : Fin 5) (hq : q = 3 ∨ q = 4)
    (x : List (Fin 2)) : cexLemma1PDFA.stringProbFrom q x = if x = [] then 1 else 0 := by
  cases x with
  | nil =>
    rw [PDFA.stringProbFrom_nil]
    rcases hq with rfl | rfl <;> simp [cexLemma1PDFA]
  | cons a x =>
    rw [PDFA.stringProbFrom_cons]
    rcases hq with rfl | rfl <;> fin_cases a <;> simp [cexLemma1PDFA]

private theorem cexLemma1PDFA_stringProb_eval (x : List (Fin 2)) :
    cexLemma1PDFA.stringProb x =
      if x = [1] then (1 / 3 : ℝ)
      else if x = [0, 0] then 1 / 2
      else if x = [0, 0, 0] then 1 / 6
      else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexLemma1PDFA.stringProbFrom 0 x = _
  cases x with
  | nil =>
    rw [PDFA.stringProbFrom_nil]
    simp [cexLemma1PDFA]
  | cons a₁ r₁ =>
    match a₁ with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLemma1PDFA.tr 0 0 = 1 := rfl
      have htp : cexLemma1PDFA.transProb 0 0 = 2 / 3 := rfl
      rw [htr, htp]
      cases r₁ with
      | nil =>
        rw [PDFA.stringProbFrom_nil]
        simp [cexLemma1PDFA]
      | cons a₂ r₂ =>
        match a₂ with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htr2 : cexLemma1PDFA.tr 1 0 = 2 := rfl
          have htp2 : cexLemma1PDFA.transProb 1 0 = 1 := rfl
          rw [htr2, htp2]
          cases r₂ with
          | nil =>
            rw [PDFA.stringProbFrom_nil]
            have hs : cexLemma1PDFA.stopProb 2 = 3 / 4 := rfl
            rw [hs]
            norm_num
          | cons a₃ r₃ =>
            match a₃ with
            | 0 =>
              rw [PDFA.stringProbFrom_cons]
              have htr3 : cexLemma1PDFA.tr 2 0 = 3 := rfl
              have htp3 : cexLemma1PDFA.transProb 2 0 = 1 / 4 := rfl
              rw [htr3, htp3, cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
              cases r₃ with
              | nil => norm_num
              | cons _ _ => simp
            | 1 =>
              rw [PDFA.stringProbFrom_cons]
              have htp3 : cexLemma1PDFA.transProb 2 1 = 0 := rfl
              rw [htp3]
              simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htp2 : cexLemma1PDFA.transProb 1 1 = 0 := rfl
          rw [htp2]
          simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLemma1PDFA.tr 0 1 = 3 := rfl
      have htp : cexLemma1PDFA.transProb 0 1 = 1 / 3 := rfl
      rw [htr, htp, cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
      cases r₁ with
      | nil => norm_num
      | cons _ _ => simp

theorem cexLemma1PDFA_isEverywhereProper : cexLemma1PDFA.IsEverywhereProper := by
  rw [PDFA.isEverywhereProper_iff]
  intro q
  fin_cases q
  · dsimp
    rw [PDFA.isProperFrom_iff, show (0 : Fin 5) = cexLemma1PDFA.start from rfl]
    simp_rw [← PDFA.stringProb_eq_stringProbFrom]
    have hsupp : ∀ x : List (Fin 2),
        x ∉ ({[1], [0, 0], [0, 0, 0]} : Finset (List (Fin 2))) →
        cexLemma1PDFA.stringProb x = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [cexLemma1PDFA_stringProb_eval]
      simp [hx.1, hx.2.1, hx.2.2]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [cexLemma1PDFA_stringProb_eval]
    norm_num
  · dsimp
    rw [PDFA.isProperFrom_iff]
    have heval : ∀ x : List (Fin 2), cexLemma1PDFA.stringProbFrom 1 x =
        if x = [0] then (3 / 4 : ℝ) else if x = [0, 0] then 1 / 4 else 0 := by
      intro x
      cases x with
      | nil => simp [PDFA.stringProbFrom_nil, cexLemma1PDFA]
      | cons a r =>
        match a with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htr : cexLemma1PDFA.tr 1 0 = 2 := rfl
          have htp : cexLemma1PDFA.transProb 1 0 = 1 := rfl
          rw [htr, htp, one_mul]
          cases r with
          | nil => simp [PDFA.stringProbFrom_nil, cexLemma1PDFA]
          | cons a₂ r₂ =>
            match a₂ with
            | 0 =>
              rw [PDFA.stringProbFrom_cons]
              have htr2 : cexLemma1PDFA.tr 2 0 = 3 := rfl
              have htp2 : cexLemma1PDFA.transProb 2 0 = 1 / 4 := rfl
              rw [htr2, htp2, cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
              cases r₂ with
              | nil => norm_num
              | cons _ _ => simp
            | 1 =>
              rw [PDFA.stringProbFrom_cons]
              have htp2 : cexLemma1PDFA.transProb 2 1 = 0 := rfl
              rw [htp2, zero_mul]
              simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htp : cexLemma1PDFA.transProb 1 1 = 0 := rfl
          rw [htp, zero_mul]
          simp
    have hsupp : ∀ x : List (Fin 2), x ∉ ({[0], [0, 0]} : Finset (List (Fin 2))) →
        cexLemma1PDFA.stringProbFrom 1 x = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [heval]
      simp [hx.1, hx.2]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [heval]
    norm_num
  · dsimp
    rw [PDFA.isProperFrom_iff]
    have heval : ∀ x : List (Fin 2), cexLemma1PDFA.stringProbFrom 2 x =
        if x = [] then (3 / 4 : ℝ) else if x = [0] then 1 / 4 else 0 := by
      intro x
      cases x with
      | nil => simp [PDFA.stringProbFrom_nil, cexLemma1PDFA]
      | cons a r =>
        match a with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htr : cexLemma1PDFA.tr 2 0 = 3 := rfl
          have htp : cexLemma1PDFA.transProb 2 0 = 1 / 4 := rfl
          rw [htr, htp, cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
          cases r with
          | nil => norm_num
          | cons _ _ => simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htp : cexLemma1PDFA.transProb 2 1 = 0 := rfl
          rw [htp, zero_mul]
          simp
    have hsupp : ∀ x : List (Fin 2), x ∉ ({[], [0]} : Finset (List (Fin 2))) →
        cexLemma1PDFA.stringProbFrom 2 x = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [heval]
      simp [hx.1, hx.2]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [heval]
    norm_num
  · dsimp
    rw [PDFA.isProperFrom_iff]
    simp_rw [cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
    rw [tsum_ite_eq]
  · dsimp
    rw [PDFA.isProperFrom_iff]
    simp_rw [cexLemma1PDFA_stringProbFrom_three_four 4 (Or.inr rfl)]
    rw [tsum_ite_eq]

theorem cexLemma1PDFA_isProper : cexLemma1PDFA.IsProper :=
  cexLemma1PDFA_isEverywhereProper.isProper

private theorem sum_filter_of_support {P : List (Fin 2) → ℝ}
    {S : Finset (List (Fin 2))} (hsupp : ∀ y, y ∉ S → P y = 0)
    {T : PrefixTree (Fin 2)} (hST : S ⊆ T.nodes) (p : List (Fin 2) → Prop) [DecidablePred p] :
    ∑ y ∈ T.nodes.filter p, P y = ∑ y ∈ S.filter p, P y := by
  symm
  refine Finset.sum_subset (Finset.filter_subset_filter p hST) fun y hy hnot ↦ ?_
  rw [Finset.mem_filter] at hy hnot
  exact hsupp y fun hyS ↦ hnot ⟨hyS, hy.2⟩

/-- **Counterexample to Lemma 1 under literal Algorithm 2 + Algorithm 3**
(`main.tex:185, 201-208, 431-434`): on the proper PDFA `cexLemma1PDFA` and full depth-3
observation tree `fullTree 3`, literal Algorithm 2 + 3 double-counts `P(b) = 1/3`, causing
`dfsStopEstLiteral ... [0, 0] = 1`, `dfsTransEstLiteral ... [0, 0] 0 = 0`, and
`dfsStringProbLiteral ... [0, 0, 0] = 0 ≠ 1/6 = cexLemma1PDFA.stringProb [0, 0, 0]` even though
`[0, 0, 0] ∈ (fullTree 3).nodes` (and `initNodes (initNodeLiteral ...)` computes the exact
weights `literalWeight`). -/
theorem literal_alg23_refutes_lemma1 :
    cexLemma1PDFA.IsProper ∧
    ([0, 0, 0] : List (Fin 2)) ∈ (PrefixTree.fullTree 3).nodes ∧
    dfsStringProbLiteral cexLemma1PDFA.stringProb (PrefixTree.fullTree 3) [0, 0, 0] = 0 ∧
    cexLemma1PDFA.stringProb [0, 0, 0] = 1 / 6 ∧
    dfsStringProbLiteral cexLemma1PDFA.stringProb (PrefixTree.fullTree 3) [0, 0, 0] ≠
      cexLemma1PDFA.stringProb [0, 0, 0] := by
  let P := cexLemma1PDFA.stringProb
  let T := PrefixTree.fullTree (α := Fin 2) 3
  let S : Finset (List (Fin 2)) := {[1], [0, 0], [0, 0, 0]}
  have hsupp : ∀ y, y ∉ S → P y = 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [show P y = cexLemma1PDFA.stringProb y from rfl, cexLemma1PDFA_stringProb_eval]
    simp [hy.1, hy.2.1, hy.2.2]
  have hST : S ⊆ T.nodes := by
    intro y hy
    rw [PrefixTree.mem_fullTree_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  have hw00 : literalWeight P T [] 0 = 2 / 3 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([] ++ [0]) <+: y) = {[0, 0], [0, 0, 0]} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hw01 : literalWeight P T [] 1 = 2 / 3 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([] ++ [1]) <+: y) = {[1]} := by decide
    rw [hf, Finset.sum_singleton]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hPnil : P [] = 0 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hP0 : P [0] = 0 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hP00 : P [0, 0] = 1 / 2 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hP000 : P [0, 0, 0] = 1 / 6 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hp0 : dfsPathProbLiteral P T [0] = 1 / 2 := by
    have hstep := dfsPathProbLiteral_append_singleton P T [] 0
    simp only [List.nil_append, dfsPathProbLiteral_nil, one_mul] at hstep
    rw [hstep, dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, dfsPathProbLiteral_nil,
      div_one, hPnil, Fin.sum_univ_two, hw00, hw01]
    norm_num
  have hw10 : literalWeight P T [0] 0 = 7 / 6 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([0] ++ [0]) <+: y) = {[0, 0], [0, 0, 0]} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hw11 : literalWeight P T [0] 1 = 0 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([0] ++ [1]) <+: y) = ∅ := by decide
    rw [hf, Finset.sum_empty]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hp00 : dfsPathProbLiteral P T [0, 0] = 1 / 2 := by
    have hstep := dfsPathProbLiteral_append_singleton P T [0] 0
    rw [show [0] ++ [0] = ([0, 0] : List (Fin 2)) from rfl] at hstep
    rw [hstep, dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, hp0, hP0,
      Fin.sum_univ_two, hw10, hw11]
    norm_num
  have hstop00 : dfsStopEstLiteral P T [0, 0] = 1 := by
    rw [dfsStopEstLiteral_eq_div, hp00, hP00]
    norm_num
  have hp000 : dfsPathProbLiteral P T [0, 0, 0] = 0 := by
    have hstep := dfsPathProbLiteral_append_singleton P T [0, 0] 0
    rw [show [0, 0] ++ [0] = ([0, 0, 0] : List (Fin 2)) from rfl] at hstep
    rw [hstep, dfsTransEstLiteral_eq_normalize, hstop00]
    norm_num
  have hstr000 : dfsStringProbLiteral P T [0, 0, 0] = 0 := by
    rw [dfsStringProbLiteral_eq_mul, hp000, zero_mul]
  refine ⟨cexLemma1PDFA_isProper, (PrefixTree.mem_fullTree_iff 3 [0, 0, 0]).2 (by decide),
    hstr000, hP000, ?_⟩
  change dfsStringProbLiteral P T [0, 0, 0] ≠ P [0, 0, 0]
  rw [hstr000, hP000]
  norm_num

/-! ### Counterexample 2: Literal Algorithm 2 + Algorithm 3 Refutes Lemmas 2–3 and Theorem 1 -/

/-- A 3-state everywhere-proper PDFA generating `P(a) = 1/2`, `P(bb) = 1/2`, and `P(x) = 0` for
all other strings (`0 = a`, `1 = b`). -/
noncomputable def cexLiteralLimitPDFA : PDFA (Fin 3) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 2
    | 2, _ => 2
  transProb q a :=
    match q, a with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, _ => 0
  stopProb q :=
    match q with
    | 0 => 0
    | 1 => 0
    | 2 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] ; norm_num

private theorem cexLiteralLimitPDFA_stringProbFrom_two (x : List (Fin 2)) :
    cexLiteralLimitPDFA.stringProbFrom 2 x = if x = [] then 1 else 0 := by
  cases x with
  | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
  | cons a x =>
    rw [PDFA.stringProbFrom_cons]
    fin_cases a <;> simp [cexLiteralLimitPDFA]

private theorem cexLiteralLimitPDFA_stringProb_eval (x : List (Fin 2)) :
    cexLiteralLimitPDFA.stringProb x =
      if x = [0] then (1 / 2 : ℝ)
      else if x = [1, 1] then 1 / 2
      else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexLiteralLimitPDFA.stringProbFrom 0 x = _
  cases x with
  | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
  | cons a₁ r₁ =>
    match a₁ with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLiteralLimitPDFA.tr 0 0 = 2 := rfl
      have htp : cexLiteralLimitPDFA.transProb 0 0 = 1 / 2 := rfl
      rw [htr, htp, cexLiteralLimitPDFA_stringProbFrom_two]
      cases r₁ with
      | nil => norm_num
      | cons _ _ => simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLiteralLimitPDFA.tr 0 1 = 1 := rfl
      have htp : cexLiteralLimitPDFA.transProb 0 1 = 1 / 2 := rfl
      rw [htr, htp]
      cases r₁ with
      | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
      | cons a₂ r₂ =>
        match a₂ with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htp2 : cexLiteralLimitPDFA.transProb 1 0 = 0 := rfl
          rw [htp2]; simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htr2 : cexLiteralLimitPDFA.tr 1 1 = 2 := rfl
          have htp2 : cexLiteralLimitPDFA.transProb 1 1 = 1 := rfl
          rw [htr2, htp2, cexLiteralLimitPDFA_stringProbFrom_two]
          cases r₂ with
          | nil => norm_num
          | cons _ _ => simp

theorem cexLiteralLimitPDFA_isEverywhereProper : cexLiteralLimitPDFA.IsEverywhereProper := by
  rw [PDFA.isEverywhereProper_iff]
  intro q
  match q with
  | 0 =>
    rw [PDFA.isProperFrom_iff]
    change ∑' x : List (Fin 2), cexLiteralLimitPDFA.stringProbFrom cexLiteralLimitPDFA.start x = 1
    simp_rw [← PDFA.stringProb_eq_stringProbFrom]
    have hsupp : ∀ x : List (Fin 2), x ∉ ({[0], [1, 1]} : Finset (List (Fin 2))) →
        cexLiteralLimitPDFA.stringProb x = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [cexLiteralLimitPDFA_stringProb_eval]
      simp [hx.1, hx.2]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [cexLiteralLimitPDFA_stringProb_eval]
    norm_num
  | 1 =>
    rw [PDFA.isProperFrom_iff]
    have heval : ∀ x : List (Fin 2), cexLiteralLimitPDFA.stringProbFrom 1 x =
        if x = [1] then 1 else 0 := by
      intro x
      cases x with
      | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
      | cons a r =>
        match a with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htp : cexLiteralLimitPDFA.transProb 1 0 = 0 := rfl
          rw [htp]; simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htr : cexLiteralLimitPDFA.tr 1 1 = 2 := rfl
          have htp : cexLiteralLimitPDFA.transProb 1 1 = 1 := rfl
          rw [htr, htp, cexLiteralLimitPDFA_stringProbFrom_two]
          cases r <;> simp
    simp_rw [heval]
    rw [tsum_ite_eq]
  | 2 =>
    rw [PDFA.isProperFrom_iff]
    simp_rw [cexLiteralLimitPDFA_stringProbFrom_two]
    rw [tsum_ite_eq]

/-- **Counterexample to Lemma 2, Lemma 3, and Theorem 1 under literal Algorithm 2 + Algorithm 3**
(`main.tex:185, 201-208, 442-467`): on the 3-state everywhere-proper PDFA `cexLiteralLimitPDFA`,
along the exhausting sequence `fullTree d = extendFringe^[d] root`:
* For every `d ≥ 2`, `m_lit(q₀, a) = 1`, which does not converge to `P(a Σ*) = 1/2` (refuting
  Lemma 3);
* For every `d ≥ 2`, `π_lit(q₀, a) = 2/3`, which does not converge to `P(a Σ*) = 1/2` (refuting
  Lemma 2);
* For every `d ≥ 2`, `π_lit(q_{bb}) = 3/2 > 1` (exploding probability estimate), which does not
  converge to the true stopping probability `stopProb(mtr [1, 1]) = 1` (refuting Theorem 1). -/
theorem literal_alg23_refutes_lemma2_lemma3_theorem1 :
    cexLiteralLimitPDFA.IsEverywhereProper ∧
    0 < cexLiteralLimitPDFA.pathProb [1, 1] ∧
    (∀ d ≥ 2,
      literalWeight cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0 = 1 ∧
      dfsTransEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0 = 2 / 3 ∧
      dfsStopEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [1, 1] = 3 / 2) ∧
    ¬ Tendsto
        (fun d ↦ literalWeight cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (prefixProb cexLiteralLimitPDFA.stringProb [0])) ∧
    ¬ Tendsto
        (fun d ↦ dfsTransEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (prefixProb cexLiteralLimitPDFA.stringProb [0])) ∧
    ¬ Tendsto
        (fun d ↦ dfsStopEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [1, 1])
        atTop
        (𝓝 (cexLiteralLimitPDFA.stopProb
          (cexLiteralLimitPDFA.mtr cexLiteralLimitPDFA.start [1, 1]))) := by
  let P := cexLiteralLimitPDFA.stringProb
  let S : Finset (List (Fin 2)) := {[0], [1, 1]}
  have hsupp : ∀ y, y ∉ S → P y = 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [show P y = cexLiteralLimitPDFA.stringProb y from rfl, cexLiteralLimitPDFA_stringProb_eval]
    simp [hy.1, hy.2]
  have hpath11 : cexLiteralLimitPDFA.pathProb [1, 1] = 1 / 2 := by
    rw [PDFA.pathProb_eq_pathProbFrom]
    simp [cexLiteralLimitPDFA]
  have hpref0 : prefixProb P [0] = 1 / 2 := by
    rw [cexLiteralLimitPDFA_isEverywhereProper.prefixProb_eq_pathProb,
      PDFA.pathProb_eq_pathProbFrom]
    simp [cexLiteralLimitPDFA]
  have hstop11_true :
      cexLiteralLimitPDFA.stopProb (cexLiteralLimitPDFA.mtr cexLiteralLimitPDFA.start [1, 1]) = 1 :=
    rfl
  have hev : ∀ d ≥ 2,
      literalWeight P (PrefixTree.fullTree d) [] 0 = 1 ∧
      dfsTransEstLiteral P (PrefixTree.fullTree d) [] 0 = 2 / 3 ∧
      dfsStopEstLiteral P (PrefixTree.fullTree d) [1, 1] = 3 / 2 := by
    intro d hd
    let T := PrefixTree.fullTree (α := Fin 2) d
    have hST : S ⊆ T.nodes := by
      intro y hy
      rw [PrefixTree.mem_fullTree_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp <;> omega
    have hw00 : literalWeight P T [] 0 = 1 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([] ++ [0]) <+: y) = {[0]} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hw01 : literalWeight P T [] 1 = 1 / 2 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([] ++ [1]) <+: y) = {[1, 1]} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hPnil : P [] = 0 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
    have hP1 : P [1] = 0 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
    have hP11 : P [1, 1] = 1 / 2 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
    have htr00 : dfsTransEstLiteral P T [] 0 = 2 / 3 := by
      rw [dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, dfsPathProbLiteral_nil,
        div_one, hPnil, Fin.sum_univ_two, hw00, hw01]
      norm_num
    have htr01 : dfsTransEstLiteral P T [] 1 = 1 / 3 := by
      rw [dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, dfsPathProbLiteral_nil,
        div_one, hPnil, Fin.sum_univ_two, hw00, hw01]
      norm_num
    have hp1 : dfsPathProbLiteral P T [1] = 1 / 3 := by
      have hstep := dfsPathProbLiteral_append_singleton P T [] 1
      simp only [List.nil_append, dfsPathProbLiteral_nil, one_mul] at hstep
      rw [hstep, htr01]
    have hw10 : literalWeight P T [1] 0 = 0 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([1] ++ [0]) <+: y) = ∅ := by decide
      rw [hf, Finset.sum_empty]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hw11 : literalWeight P T [1] 1 = 1 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([1] ++ [1]) <+: y) = {[1, 1]} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hp11 : dfsPathProbLiteral P T [1, 1] = 1 / 3 := by
      have hstep := dfsPathProbLiteral_append_singleton P T [1] 1
      rw [show [1] ++ [1] = ([1, 1] : List (Fin 2)) from rfl] at hstep
      rw [hstep, dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, hp1, hP1,
        Fin.sum_univ_two, hw10, hw11]
      norm_num
    have hstop11 : dfsStopEstLiteral P T [1, 1] = 3 / 2 := by
      rw [dfsStopEstLiteral_eq_div, hp11, hP11]
      norm_num
    exact ⟨hw00, htr00, hstop11⟩
  refine ⟨cexLiteralLimitPDFA_isEverywhereProper, by linarith, hev, ?_, ?_, ?_⟩
  · intro ht
    have ht1 : Tendsto (fun d ↦ literalWeight P (PrefixTree.fullTree d) [] 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun d hd ↦ (hev d hd).1.symm⟩)
    have heq := tendsto_nhds_unique ht1 ht
    rw [hpref0] at heq
    norm_num at heq
  · intro ht
    have ht2 : Tendsto (fun d ↦ dfsTransEstLiteral P (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (2 / 3)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun d hd ↦ (hev d hd).2.1.symm⟩)
    have heq := tendsto_nhds_unique ht2 ht
    rw [hpref0] at heq
    norm_num at heq
  · intro ht
    have ht3 : Tendsto (fun d ↦ dfsStopEstLiteral P (PrefixTree.fullTree d) [1, 1])
        atTop (𝓝 (3 / 2)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun d hd ↦ (hev d hd).2.2.symm⟩)
    have heq := tendsto_nhds_unique ht3 ht
    rw [hstop11_true] at heq
    norm_num at heq

/-! ### Counterexample 3: Sharpness of Positive Path Probability in Theorem 1 -/

/-- A 2-state everywhere-proper PDFA with zero-probability transition `π(q₀, a) = 0`,
`π(q₀, b) = 1/2`, `π(q₀) = 1/2`, and `π(q₁) = 1`. -/
noncomputable def cexZeroBranchPDFA : PDFA (Fin 2) (Fin 2) where
  start := 0
  tr _ _ := 1
  transProb q a :=
    match q, a with
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 1, _ => 0
  stopProb q :=
    match q with
    | 0 => 1 / 2
    | 1 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] ; norm_num

/-- A 3-state everywhere-proper PDFA generating the exact same string distribution as
`cexZeroBranchPDFA` (`P(λ) = 1/2`, `P(b) = 1/2`), while giving the zero-probability child
`mtr [0]` stopping probability `0` (`π(q₁) = 0`) instead of `1`. -/
noncomputable def cexZeroBranchAltPDFA : PDFA (Fin 3) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, _ => 2
    | 2, _ => 2
  transProb q a :=
    match q, a with
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 1, 0 => 1
    | 1, 1 => 0
    | 2, _ => 0
  stopProb q :=
    match q with
    | 0 => 1 / 2
    | 1 => 0
    | 2 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two]; norm_num

private theorem cexZeroBranchPDFA_stringProbFrom_one (x : List (Fin 2)) :
    cexZeroBranchPDFA.stringProbFrom 1 x = if x = [] then 1 else 0 := by
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexZeroBranchPDFA]
  | cons a r =>
    rw [PDFA.stringProbFrom_cons]
    have htp : cexZeroBranchPDFA.transProb 1 a = 0 := by fin_cases a <;> rfl
    rw [htp, zero_mul]
    simp

private theorem cexZeroBranchPDFA_stringProb_eval (x : List (Fin 2)) :
    cexZeroBranchPDFA.stringProb x =
      if x = [] then (1 / 2 : ℝ) else if x = [1] then 1 / 2 else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexZeroBranchPDFA.stringProbFrom 0 x = _
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexZeroBranchPDFA]
  | cons a r =>
    match a with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htp : cexZeroBranchPDFA.transProb 0 0 = 0 := rfl
      rw [htp, zero_mul]
      simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexZeroBranchPDFA.tr 0 1 = 1 := rfl
      have htp : cexZeroBranchPDFA.transProb 0 1 = 1 / 2 := rfl
      rw [htr, htp, cexZeroBranchPDFA_stringProbFrom_one]
      cases r with
      | nil => norm_num
      | cons _ _ => simp

private theorem cexZeroBranchAltPDFA_stringProbFrom_two (x : List (Fin 2)) :
    cexZeroBranchAltPDFA.stringProbFrom 2 x = if x = [] then 1 else 0 := by
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexZeroBranchAltPDFA]
  | cons a r =>
    rw [PDFA.stringProbFrom_cons]
    have htp : cexZeroBranchAltPDFA.transProb 2 a = 0 := by fin_cases a <;> rfl
    rw [htp, zero_mul]
    simp

private theorem cexZeroBranchAltPDFA_stringProbFrom_one (x : List (Fin 2)) :
    cexZeroBranchAltPDFA.stringProbFrom 1 x = if x = [0] then 1 else 0 := by
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexZeroBranchAltPDFA]
  | cons a r =>
    match a with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexZeroBranchAltPDFA.tr 1 0 = 2 := rfl
      have htp : cexZeroBranchAltPDFA.transProb 1 0 = 1 := rfl
      rw [htr, htp, one_mul, cexZeroBranchAltPDFA_stringProbFrom_two]
      cases r with
      | nil => simp
      | cons _ _ => simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htp : cexZeroBranchAltPDFA.transProb 1 1 = 0 := rfl
      rw [htp, zero_mul]
      simp

private theorem cexZeroBranchAltPDFA_stringProb_eval (x : List (Fin 2)) :
    cexZeroBranchAltPDFA.stringProb x =
      if x = [] then (1 / 2 : ℝ) else if x = [1] then 1 / 2 else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexZeroBranchAltPDFA.stringProbFrom 0 x = _
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexZeroBranchAltPDFA]
  | cons a r =>
    match a with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htp : cexZeroBranchAltPDFA.transProb 0 0 = 0 := rfl
      rw [htp, zero_mul]
      simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexZeroBranchAltPDFA.tr 0 1 = 2 := rfl
      have htp : cexZeroBranchAltPDFA.transProb 0 1 = 1 / 2 := rfl
      rw [htr, htp, cexZeroBranchAltPDFA_stringProbFrom_two]
      cases r with
      | nil => norm_num
      | cons _ _ => simp

/-- **Sharpness of `0 < A.pathProb x` in Theorem 1** (`main.tex:466`): the two everywhere-proper
PDFAs `cexZeroBranchPDFA` and `cexZeroBranchAltPDFA` induce the exact same string distribution
`stringProb`, both have `pathProb [0] = 0` (and Algorithm 4's denominator `dfsPathProb ... [0] = 0`
at every depth `d`), yet have distinct target stopping probabilities `1 ≠ 0` at `mtr start [0]`.
Hence no estimator using only string probabilities `P = A.stringProb` (regardless of any `0 / 0`
totalization convention) can converge to the true stopping probability on both PDFAs. -/
theorem theorem1_requires_pos_pathProb :
    cexZeroBranchPDFA.IsEverywhereProper ∧
    cexZeroBranchAltPDFA.IsEverywhereProper ∧
    cexZeroBranchPDFA.stringProb = cexZeroBranchAltPDFA.stringProb ∧
    cexZeroBranchPDFA.pathProb [0] = 0 ∧
    cexZeroBranchAltPDFA.pathProb [0] = 0 ∧
    cexZeroBranchPDFA.stopProb (cexZeroBranchPDFA.mtr cexZeroBranchPDFA.start [0]) = 1 ∧
    cexZeroBranchAltPDFA.stopProb
      (cexZeroBranchAltPDFA.mtr cexZeroBranchAltPDFA.start [0]) = 0 ∧
    (∀ d : ℕ, dfsPathProb cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [0] = 0) ∧
    (∀ est : (List (Fin 2) → ℝ) → ℕ → ℝ,
      ¬ (Tendsto (est cexZeroBranchPDFA.stringProb) atTop
            (𝓝 (cexZeroBranchPDFA.stopProb
              (cexZeroBranchPDFA.mtr cexZeroBranchPDFA.start [0]))) ∧
          Tendsto (est cexZeroBranchAltPDFA.stringProb) atTop
            (𝓝 (cexZeroBranchAltPDFA.stopProb
              (cexZeroBranchAltPDFA.mtr cexZeroBranchAltPDFA.start [0]))))) := by
  have hprop1 : cexZeroBranchPDFA.IsEverywhereProper :=
    cexZeroBranchPDFA.isEverywhereProper_of_stopProb_pos_lower_bound (ε := 1 / 2) (by norm_num)
      fun q ↦ by fin_cases q <;> simp [cexZeroBranchPDFA] ; norm_num
  have hprop2 : cexZeroBranchAltPDFA.IsEverywhereProper := by
    rw [PDFA.isEverywhereProper_iff]
    intro q
    fin_cases q
    · dsimp
      rw [PDFA.isProperFrom_iff, show (0 : Fin 3) = cexZeroBranchAltPDFA.start from rfl]
      simp_rw [← PDFA.stringProb_eq_stringProbFrom]
      have hsupp : ∀ x : List (Fin 2), x ∉ ({[], [1]} : Finset (List (Fin 2))) →
          cexZeroBranchAltPDFA.stringProb x = 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [cexZeroBranchAltPDFA_stringProb_eval]
        simp [hx.1, hx.2]
      rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [cexZeroBranchAltPDFA_stringProb_eval]
      norm_num
    · dsimp
      rw [PDFA.isProperFrom_iff]
      simp_rw [cexZeroBranchAltPDFA_stringProbFrom_one]
      rw [tsum_ite_eq]
    · dsimp
      rw [PDFA.isProperFrom_iff]
      simp_rw [cexZeroBranchAltPDFA_stringProbFrom_two]
      rw [tsum_ite_eq]
  have hPeq : cexZeroBranchPDFA.stringProb = cexZeroBranchAltPDFA.stringProb := by
    funext x
    rw [cexZeroBranchPDFA_stringProb_eval, cexZeroBranchAltPDFA_stringProb_eval]
  have hpath1 : cexZeroBranchPDFA.pathProb [0] = 0 := by
    rw [PDFA.pathProb_eq_pathProbFrom]
    simp [cexZeroBranchPDFA]
  have hpath2 : cexZeroBranchAltPDFA.pathProb [0] = 0 := by
    rw [PDFA.pathProb_eq_pathProbFrom]
    simp [cexZeroBranchAltPDFA]
  have htrue1 : cexZeroBranchPDFA.stopProb
      (cexZeroBranchPDFA.mtr cexZeroBranchPDFA.start [0]) = 1 := rfl
  have htrue2 : cexZeroBranchAltPDFA.stopProb
      (cexZeroBranchAltPDFA.mtr cexZeroBranchAltPDFA.start [0]) = 0 := rfl
  have hden0 : ∀ d : ℕ,
      dfsPathProb cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [0] = 0 := by
    intro d
    have hstep := dfsPathProb_append_singleton cexZeroBranchPDFA.stringProb
      (PrefixTree.fullTree d) [] 0
    simp only [List.nil_append, dfsPathProb_nil, one_mul] at hstep
    have hw0 : repairedWeight cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [] 0 = 0 := by
      rw [repairedWeight_eq_sum]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy
      rcases hy.2 with ⟨r, rfl⟩
      rw [cexZeroBranchPDFA_stringProb_eval]
      simp
    rw [hstep, dfsTransEst_eq_normalize, hw0, mul_zero]
  refine ⟨hprop1, hprop2, hPeq, hpath1, hpath2, htrue1, htrue2, hden0, ?_⟩
  rintro est ⟨ht1, ht2⟩
  rw [← hPeq, htrue2] at ht2
  rw [htrue1] at ht1
  have heq := tendsto_nhds_unique ht1 ht2
  norm_num at heq

/-! ### Counterexample 4: Sharpness of Properness in Lemma 2 and Theorem 1 -/

/-- A 3-state improper PDFA satisfying `∑ a, π(q, a) + π(q) = 1` with `π(q₀) = 1/2`,
`π(q₀, 0) = 1/4` transitioning to halting state `q₁` (`π(q₁) = 1`), and `π(q₀, 1) = 1/4`
transitioning to a non-halting loop state `q₂` (`π(q₂) = 0`, `π(q₂, 0) = 1`). Every string
has exact probability `P(λ) = 1/2`, `P([0]) = 1/4`, and `0` otherwise, so `∑' x, P(x) = 3/4 < 1`.
-/
noncomputable def cexImproperPDFA : PDFA (Fin 3) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, _ => 1
    | 2, _ => 2
  transProb q a :=
    match q, a with
    | 0, 0 => 1 / 4
    | 0, 1 => 1 / 4
    | 1, _ => 0
    | 2, 0 => 1
    | 2, 1 => 0
  stopProb q :=
    match q with
    | 0 => 1 / 2
    | 1 => 1
    | 2 => 0
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two]; norm_num

private theorem cexImproperPDFA_stringProbFrom_one (x : List (Fin 2)) :
    cexImproperPDFA.stringProbFrom 1 x = if x = [] then 1 else 0 := by
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexImproperPDFA]
  | cons a r =>
    rw [PDFA.stringProbFrom_cons]
    have htp : cexImproperPDFA.transProb 1 a = 0 := by fin_cases a <;> rfl
    rw [htp, zero_mul]
    simp

private theorem cexImproperPDFA_stringProbFrom_two (x : List (Fin 2)) :
    cexImproperPDFA.stringProbFrom 2 x = 0 := by
  induction x with
  | nil => simp [PDFA.stringProbFrom_nil, cexImproperPDFA]
  | cons a r ih =>
    rw [PDFA.stringProbFrom_cons]
    have htr : cexImproperPDFA.tr 2 a = 2 := by fin_cases a <;> rfl
    rw [htr, ih, mul_zero]

private theorem cexImproperPDFA_stringProb_eval (x : List (Fin 2)) :
    cexImproperPDFA.stringProb x =
      if x = [] then (1 / 2 : ℝ) else if x = [0] then 1 / 4 else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexImproperPDFA.stringProbFrom 0 x = _
  cases x with
  | nil => simp [PDFA.stringProbFrom_nil, cexImproperPDFA]
  | cons a r =>
    match a with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexImproperPDFA.tr 0 0 = 1 := rfl
      have htp : cexImproperPDFA.transProb 0 0 = 1 / 4 := rfl
      rw [htr, htp, cexImproperPDFA_stringProbFrom_one]
      cases r with
      | nil => norm_num
      | cons _ _ => simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexImproperPDFA.tr 0 1 = 2 := rfl
      rw [htr, cexImproperPDFA_stringProbFrom_two, mul_zero]
      simp

/-- **Sharpness of properness in Lemma 2 and Theorem 1** (`main.tex:86, 444, 466`): on the
3-state improper PDFA `cexImproperPDFA`, for every `d ≥ 1` Algorithm 5's normalization
denominator `s = ∑ b, m(q₀, b) = 1/4` is strictly positive (zero division by zero), yet
`dfsTransEst [] 0 = 1/2` for all `d ≥ 1`, failing to converge to both `prefixProb P [0] = 1/4`
(Lemma 2) and `transProb 0 0 = 1/4` (Theorem 1). -/
theorem lemma2_requires_proper_pdfa :
    ¬ cexImproperPDFA.IsProper ∧
    0 < prefixProb cexImproperPDFA.stringProb [0] ∧
    prefixProb cexImproperPDFA.stringProb [0] = 1 / 4 ∧
    (∀ d ≥ 1,
      ∑ b : Fin 2, repairedWeight cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] b =
        1 / 4 ∧
      dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] 0 = 1 / 2) ∧
    ¬ Tendsto
        (fun d ↦ dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (prefixProb cexImproperPDFA.stringProb [0])) ∧
    ¬ Tendsto
        (fun d ↦ dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (cexImproperPDFA.transProb cexImproperPDFA.start 0)) := by
  let P := cexImproperPDFA.stringProb
  let S : Finset (List (Fin 2)) := {[], [0]}
  have hsupp : ∀ y, y ∉ S → P y = 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [show P y = cexImproperPDFA.stringProb y from rfl, cexImproperPDFA_stringProb_eval]
    simp [hy.1, hy.2]
  have hnotprop : ¬ cexImproperPDFA.IsProper := by
    rw [PDFA.isProper_iff]
    intro hp
    have htsum : ∑' x : List (Fin 2), cexImproperPDFA.stringProb x = 3 / 4 := by
      rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_singleton]
      change P [] + P [0] = 3 / 4
      simp only [P, cexImproperPDFA_stringProb_eval]
      norm_num
    rw [htsum] at hp
    norm_num at hp
  have hpref0 : prefixProb P [0] = 1 / 4 := by
    rw [prefixProb_eq_tsum]
    have hsupp0 : ∀ w : List (Fin 2), w ∉ ({[]} : Finset (List (Fin 2))) → P ([0] ++ w) = 0 := by
      intro w hw
      rw [Finset.mem_singleton] at hw
      change cexImproperPDFA.stringProb ([0] ++ w) = 0
      rw [cexImproperPDFA_stringProb_eval]
      simp [hw]
    rw [tsum_eq_sum hsupp0, Finset.sum_singleton]
    simp [P, cexImproperPDFA_stringProb_eval]
  have hev : ∀ d ≥ 1,
      ∑ b : Fin 2, repairedWeight P (PrefixTree.fullTree d) [] b = 1 / 4 ∧
      dfsTransEst P (PrefixTree.fullTree d) [] 0 = 1 / 2 := by
    intro d hd
    let T := PrefixTree.fullTree (α := Fin 2) d
    have hST : S ⊆ T.nodes := by
      intro y hy
      rw [PrefixTree.mem_fullTree_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp; omega
    have hw0 : repairedWeight P T [] 0 = 1 / 4 := by
      rw [repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([] ++ [0]) <+: y) = {[0]} := by decide
      rw [hf, Finset.sum_singleton]
      simp [P, cexImproperPDFA_stringProb_eval]
    have hw1 : repairedWeight P T [] 1 = 0 := by
      rw [repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([] ++ [1]) <+: y) = ∅ := by decide
      rw [hf, Finset.sum_empty]
    have hsum_w : ∑ b : Fin 2, repairedWeight P T [] b = 1 / 4 := by
      rw [Fin.sum_univ_two, hw0, hw1, add_zero]
    have hPnil : P [] = 1 / 2 := by simp [P, cexImproperPDFA_stringProb_eval]
    have htr0 : dfsTransEst P T [] 0 = 1 / 2 := by
      rw [dfsTransEst_eq_normalize, dfsStopEst_eq_div, dfsPathProb_nil, div_one,
        hPnil, hsum_w, hw0]
      norm_num
    exact ⟨hsum_w, htr0⟩
  have ht_half : Tendsto (fun d ↦ dfsTransEst P (PrefixTree.fullTree d) [] 0) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun d hd ↦ (hev d hd).2.symm⟩)
  refine ⟨hnotprop, by rw [hpref0]; norm_num, hpref0, hev, ?_, ?_⟩
  · intro ht
    have heq := tendsto_nhds_unique ht_half ht
    rw [hpref0] at heq
    norm_num at heq
  · intro ht
    have heq := tendsto_nhds_unique ht_half ht
    have htrue : cexImproperPDFA.transProb cexImproperPDFA.start 0 = 1 / 4 := rfl
    rw [htrue] at heq
    norm_num at heq

/-! ### Counterexample 5: Literal Algorithm 6 (`s_min ← 0`, `score < s_min`) -/

/-- **Counterexample to literal Algorithm 6** (`main.tex:284, 287`): on `fig1PDFA` with
`μ = 1/10`, the root `[]` is mergeable with itself with zero consistency distance `d([], []) = 0`,
yet the literal guard `score < s_min` with `s_min = 0` rejects it. -/
theorem literal_alg6_rejects_zero_error_merge :
    Mergeable fig1PDFA.stringProb (PrefixTree.fullTree 1) (1 / 10) [] [] ∧
    consistencyDist fig1PDFA.stringProb (PrefixTree.fullTree 1) [] [] = 0 ∧
    ¬ literalAlg6Admits fig1PDFA.stringProb (PrefixTree.fullTree 1) (1 / 10) [] [] :=
  ⟨Mergeable.refl fig1PDFA.stringProb_nonneg (fig1PDFA.sum_stringProb_finset_le_one _)
      (by norm_num) [],
    consistencyDist_self_eq_zero fig1PDFA.stringProb_nonneg
      (fig1PDFA.sum_stringProb_finset_le_one _) (PrefixTree.fullTree 1).nil_mem,
    not_literalAlg6Admits _ _ _ _ _⟩

/-! ### Counterexample 6: Zero-Denominator Singularity in Equation (1) (`consistencyDist`) -/

/-- Concrete witness of the `0 / 0 = 0` singularity in Equation (1) (`main.tex:268`,
`consistencyDist`): on `cexLiteralLimitPDFA.stringProb` and `T = PrefixTree.fullTree 2`,
the node `xb = [1]` has `P([1]) = 0` and `dfsStopEst P T [1] = 0`, while
`dfsPathProb P T [1] = 1/2 > 0` and `dfsStopEst P T [0] = 1 > 0`. Mathlib's `0 / 0 = 0` forces
`consistencyDist P T [0] [1] = 0` (making `Consistent P T 0 [0] [1]` hold vacuously), whereas
`pathConsistencyDist P T [0] [1] = 1/2 > 0`. -/
theorem consistencyDist_zero_stopEst_singularity :
    let P := cexLiteralLimitPDFA.stringProb
    let T := PrefixTree.fullTree (α := Fin 2) 2
    P [1] = 0 ∧
    0 < dfsPathProb P T [1] ∧
    0 < dfsStopEst P T [0] ∧
    Consistent P T 0 [0] [1] ∧
    consistencyDist P T [0] [1] = 0 ∧
    pathConsistencyDist P T [0] [1] = 1 / 2 := by
  let P := cexLiteralLimitPDFA.stringProb
  let T := PrefixTree.fullTree (α := Fin 2) 2
  let S : Finset (List (Fin 2)) := {[0], [1, 1]}
  have hsupp : ∀ y, y ∉ S → P y = 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [show P y = cexLiteralLimitPDFA.stringProb y from rfl, cexLiteralLimitPDFA_stringProb_eval]
    simp [hy.1, hy.2]
  have hST : S ⊆ T.nodes := by
    intro y hy
    rw [PrefixTree.mem_fullTree_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> decide
  have hw0 : repairedWeight P T [] 0 = 1 / 2 := by
    rw [repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([] ++ [0]) <+: y) = {[0]} := by decide
    rw [hf, Finset.sum_singleton]
    simp [P, cexLiteralLimitPDFA_stringProb_eval]
  have hw1 : repairedWeight P T [] 1 = 1 / 2 := by
    rw [repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([] ++ [1]) <+: y) = {[1, 1]} := by decide
    rw [hf, Finset.sum_singleton]
    simp [P, cexLiteralLimitPDFA_stringProb_eval]
  have hPnil : P [] = 0 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
  have hP0 : P [0] = 1 / 2 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
  have hP1 : P [1] = 0 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
  have hp0 : dfsPathProb P T [0] = 1 / 2 := by
    have hstep := dfsPathProb_append_singleton P T [] 0
    simp only [List.nil_append, dfsPathProb_nil, one_mul] at hstep
    rw [hstep, dfsTransEst_eq_normalize, dfsStopEst_eq_div, dfsPathProb_nil, div_one, hPnil,
      Fin.sum_univ_two, hw0, hw1]
    norm_num
  have hp1 : dfsPathProb P T [1] = 1 / 2 := by
    have hstep := dfsPathProb_append_singleton P T [] 1
    simp only [List.nil_append, dfsPathProb_nil, one_mul] at hstep
    rw [hstep, dfsTransEst_eq_normalize, dfsStopEst_eq_div, dfsPathProb_nil, div_one, hPnil,
      Fin.sum_univ_two, hw0, hw1]
    norm_num
  have hstop0 : dfsStopEst P T [0] = 1 := by
    rw [dfsStopEst_eq_div, hp0, hP0]
    norm_num
  have hsing := consistencyDist_lt_pathConsistencyDist_of_zero_stopEst
    (P := P) (T := T) (xr := [0]) (xb := [1]) hP1
    (by rw [hp1]; norm_num) (by rw [hstop0]; norm_num)
  have hpathDist : pathConsistencyDist P T [0] [1] = 1 / 2 := by
    rw [pathConsistencyDist_eq, hp1, hstop0, hP1]
    norm_num
  refine ⟨hP1, by rw [hp1]; norm_num, by rw [hstop0]; norm_num, ?_, hsing.1, hpathDist⟩
  rw [consistent_iff, hsing.1]

end Papers.arxiv_2406_18328
