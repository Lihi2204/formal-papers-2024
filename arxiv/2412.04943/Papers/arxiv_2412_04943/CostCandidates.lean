module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Nicole Funk, Jan
   Höckendorff, Christian Sohler, Vera Weil, "A Subquadratic Time Approximation Algorithm for
   Individually Fair k-Center", arXiv:2412.04943, https://arxiv.org/abs/2412.04943. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_04943.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 5.1: Cost Value Candidates (`CostCandidates`)

This module formalizes Section 5.1 of Ebbens, Funk, Höckendorff, Sohler, and Weil
(`arXiv:2412.04943`, `main.tex:312-375`):

* Fast `O(k n)` query-monad implementation `gonzalezProg` of Gonzalez's farthest-first traversal,
  verified as a `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst` traversal so that the upstream
  2-approximation theorem `IsFarthestFirst.centerDist_le_two_mul` applies directly.
* Algorithm 3 `CostCandidates` (`main.tex:318-331`): `costCandidatesProg`.
* Lemma `lem: CostCandidates` (`main.tex:334-375`):
  * `costCandidatesProg_spec`: existence of `\ell \in L` with
    `\Delta^*_\alpha \le \ell \le (1 + \varepsilon) \Delta^*_\alpha`, nonnegativity, exact size
    bound, and operation count.
  * `costCandidatesProg_size_and_time_real`: explicit `O(k^2 / \varepsilon)` size bound (for
    `\varepsilon \in (0, 1]`) and `O(k n + k^2 / \varepsilon)` running-time bound.
-/

public section

namespace Papers.arxiv_2412_04943

open Cslib (FreeM)

section GeometricGrid

/-- Number of geometric grid steps `\lceil \log_{1 + \varepsilon}(\text{ratio}) \rceil`. -/
noncomputable def gridSteps (ε ratio : ℝ) : ℕ :=
  Nat.ceil (Real.log ratio / Real.log (1 + ε))

/-- Pure geometric grid `\{ \frac{1}{2} (1 + \varepsilon)^j \cdot \text{base} \mid
j \in \{1, \dots, M\} \}` (`main.tex:325, 328`). -/
noncomputable def geometricGrid (ε base : ℝ) (M : ℕ) : List ℝ :=
  (List.range M).map fun j => (1 / 2 : ℝ) * (1 + ε) ^ (j + 1) * base

/-- Query-monad generation of `geometricGrid`, charging one elementary arithmetic step per
generated candidate. -/
@[expose] noncomputable def geometricGridProg {n : ℕ} (ε base : ℝ) :
    ℕ → FreeM (MetricOp n) (List ℝ)
  | 0 => pure []
  | m + 1 => do
    let rest ← geometricGridProg ε base m
    let _ ← tickStep
    pure (rest ++ [(1 / 2 : ℝ) * (1 + ε) ^ (m + 1) * base])

/-- `geometricGridProg` evaluates to `geometricGrid`. -/
@[simp] theorem eval_geometricGridProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (ε base : ℝ) (M : ℕ) :
    (geometricGridProg (n := n) ε base M).eval (metricOracle pts) = geometricGrid ε base M := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp [geometricGridProg, geometricGrid, List.range_succ, ih]

/-- `geometricGridProg` charges exactly `M` elementary steps. -/
@[simp] theorem countQueries_geometricGridProg {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (ε base : ℝ) (M : ℕ) :
    (geometricGridProg (n := n) ε base M).countQueries (metricOracle pts) = M := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp [geometricGridProg, ih]

/-- Every element of `geometricGrid` is nonnegative when `0 < ε` and `0 ≤ base`. -/
theorem geometricGrid_nonneg {ε base : ℝ} (hε : 0 < ε) (hb : 0 ≤ base) (M : ℕ) :
    ∀ x ∈ geometricGrid ε base M, 0 ≤ x := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
  positivity

/-- Length of `geometricGrid` is `M`. -/
@[simp] theorem length_geometricGrid (ε base : ℝ) (M : ℕ) :
    (geometricGrid ε base M).length = M := by
  simp [geometricGrid]

/-- For `0 < ε` and `1 < ratio`, `1 ≤ gridSteps ε ratio` and
`ratio ≤ (1 + ε) ^ gridSteps ε ratio`. -/
theorem gridSteps_spec {ε ratio : ℝ} (hε : 0 < ε) (hr : 1 < ratio) :
    1 ≤ gridSteps ε ratio ∧ ratio ≤ (1 + ε) ^ gridSteps ε ratio := by
  have hlog1 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hlogr : 0 < Real.log ratio := Real.log_pos hr
  have hdiv_pos : 0 < Real.log ratio / Real.log (1 + ε) := div_pos hlogr hlog1
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 fun h0 => by
      have hc : Real.log ratio / Real.log (1 + ε) ≤ (gridSteps ε ratio : ℝ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at hc
      linarith
  · have hc : Real.log ratio / Real.log (1 + ε) ≤ (gridSteps ε ratio : ℝ) := Nat.le_ceil _
    have hmul : Real.log ratio ≤ (gridSteps ε ratio : ℝ) * Real.log (1 + ε) :=
      (div_le_iff₀ hlog1).1 hc
    rw [← Real.log_pow] at hmul
    exact (Real.log_le_log_iff (by linarith) (by positivity)).1 hmul

/-- Elementary bound `\varepsilon / (1 + \varepsilon) \le \ln(1 + \varepsilon)` for
`\varepsilon > 0`. -/
theorem div_one_add_le_log_one_add {ε : ℝ} (hε : 0 < ε) :
    ε / (1 + ε) ≤ Real.log (1 + ε) := by
  have h1 : Real.log ((1 + ε)⁻¹) ≤ (1 + ε)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith))
  rw [Real.log_inv] at h1
  have h2 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
    have hpos : (1 + ε) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Upper bound `gridSteps ε ratio ≤ 1 + Real.log ratio * (1 + 1 / ε)` for `ε > 0`, `ratio ≥ 1`. -/
theorem gridSteps_le {ε ratio : ℝ} (hε : 0 < ε) (hr : 1 ≤ ratio) :
    (gridSteps ε ratio : ℝ) ≤ 1 + Real.log ratio + Real.log ratio / ε := by
  have hlog1 : ε / (1 + ε) ≤ Real.log (1 + ε) := div_one_add_le_log_one_add hε
  have hlogr : 0 ≤ Real.log ratio := Real.log_nonneg hr
  have hdiv : Real.log ratio / Real.log (1 + ε) ≤ Real.log ratio / (ε / (1 + ε)) :=
    div_le_div_of_nonneg_left hlogr (by positivity) hlog1
  have hrew : Real.log ratio / (ε / (1 + ε)) = Real.log ratio + Real.log ratio / ε := by
    have hne : ε ≠ 0 := hε.ne'
    have hne1 : 1 + ε ≠ 0 := by linarith
    field_simp
    ring
  have hceil : (gridSteps ε ratio : ℝ) < Real.log ratio / Real.log (1 + ε) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogr (Real.log_nonneg (by linarith)))
  linarith

/-- Elementary bound `Real.log 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hln := Real.log_le_log (by norm_num) h
  rwa [Real.log_exp] at hln

/-- Bound `gridSteps ε 4 ≤ 3 + 2 / ε` for `ε > 0`. -/
theorem gridSteps_four_le {ε : ℝ} (hε : 0 < ε) :
    (gridSteps ε 4 : ℝ) ≤ 3 + 2 / ε := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
    rw [this, Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  have hbase := gridSteps_le hε (ratio := 4) (by norm_num)
  have hdiv : Real.log 4 / ε ≤ 2 / ε := div_le_div_of_nonneg_right h4 hε.le
  linarith

/-- Bound `gridSteps ε 16 ≤ 5 + 4 / ε` for `ε > 0`. -/
theorem gridSteps_sixteen_le {ε : ℝ} (hε : 0 < ε) :
    (gridSteps ε 16 : ℝ) ≤ 5 + 4 / ε := by
  have h16 : Real.log 16 ≤ 4 := by
    have : Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by norm_num
    rw [this, Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  have hbase := gridSteps_le hε (ratio := 16) (by norm_num)
  have hdiv : Real.log 16 / ε ≤ 4 / ε := div_le_div_of_nonneg_right h16 hε.le
  linarith

/-- Covering lemma for `geometricGrid`: if `0 < ε`, `1 ≤ M`, and
`(1 / 2) * base ≤ x ≤ (1 / 2) * (1 + ε) ^ M * base`, then some `ℓ ∈ geometricGrid ε base M`
satisfies `x ≤ ℓ ≤ (1 + ε) * x`. -/
theorem exists_mem_geometricGrid {ε base x : ℝ} {M : ℕ} (hε : 0 < ε)
    (hM : 1 ≤ M) (hlo : (1 / 2 : ℝ) * base ≤ x)
    (hhi : x ≤ (1 / 2 : ℝ) * (1 + ε) ^ M * base) :
    ∃ ℓ ∈ geometricGrid ε base M, x ≤ ℓ ∧ ℓ ≤ (1 + ε) * x := by
  classical
  have hex : ∃ j : ℕ, x ≤ (1 / 2 : ℝ) * (1 + ε) ^ (j + 1) * base :=
    ⟨M - 1, by rwa [Nat.sub_add_cancel hM]⟩
  have hj_spec : x ≤ (1 / 2 : ℝ) * (1 + ε) ^ (Nat.find hex + 1) * base := Nat.find_spec hex
  have hj_le : Nat.find hex ≤ M - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hM])
  have hj_lt : Nat.find hex < M := by omega
  refine ⟨(1 / 2 : ℝ) * (1 + ε) ^ (Nat.find hex + 1) * base,
    List.mem_map.2 ⟨Nat.find hex, List.mem_range.2 hj_lt, rfl⟩, hj_spec, ?_⟩
  cases hfind : Nat.find hex with
  | zero =>
    calc (1 / 2 : ℝ) * (1 + ε) ^ 1 * base
        = (1 + ε) * ((1 / 2 : ℝ) * base) := by ring
      _ ≤ (1 + ε) * x := mul_le_mul_of_nonneg_left hlo (by linarith)
  | succ j' =>
    have hprev : ¬ (x ≤ (1 / 2 : ℝ) * (1 + ε) ^ (j' + 1) * base) :=
      Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self j')
    push Not at hprev
    calc (1 / 2 : ℝ) * (1 + ε) ^ (j' + 1 + 1) * base
        = (1 + ε) * ((1 / 2 : ℝ) * (1 + ε) ^ (j' + 1) * base) := by ring
      _ ≤ (1 + ε) * x := mul_le_mul_of_nonneg_left hprev.le (by linarith)

end GeometricGrid

/-! ### Fast `O(k n)` Query-Monad Implementation of Gonzalez's Algorithm -/

section FastGonzalez

/-- Convert `Option ℝ` (with `none` representing `\top`) to `WithTop ℝ`. -/
@[expose] def optionToWithTop : Option ℝ → WithTop ℝ
  | none => ⊤
  | some x => (x : WithTop ℝ)

/-- Compare two `Option ℝ` values in `FreeM (MetricOp n)` (`none` = `\top` is largest),
using at most 1 comparison query. -/
@[expose] def optionLeProg {n : ℕ} : Option ℝ → Option ℝ → FreeM (MetricOp n) Bool
  | _, none => pure true
  | none, some _ => pure false
  | some a, some b => askLe a b

/-- Evaluation of `optionLeProg` agrees with `≤` on `WithTop ℝ`. -/
@[simp] theorem eval_optionLeProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (a b : Option ℝ) :
    (optionLeProg (n := n) a b).eval (metricOracle pts) =
      by classical exact decide (optionToWithTop a ≤ optionToWithTop b) := by
  classical
  cases a <;> cases b <;>
    simp [optionLeProg, optionToWithTop]

/-- `optionLeProg` uses at most 1 query. -/
theorem countQueries_optionLeProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (a b : Option ℝ) :
    (optionLeProg (n := n) a b).countQueries (metricOracle pts) ≤ 1 := by
  cases a <;> cases b <;> simp [optionLeProg]

/-- Find a point in `xs` maximizing `minD : Fin n → Option ℝ` (starting from incumbent `best`),
charging at most `2 * xs.length` operations. -/
@[expose] def argmaxOptionLoopProg {n : ℕ} (minD : Fin n → Option ℝ) :
    List (Fin n) → Fin n → FreeM (MetricOp n) (Fin n)
  | [], best => pure best
  | j :: js, best => do
    let _ ← tickStep
    let better ← optionLeProg (minD best) (minD j)
    let nextBest := cond better j best
    argmaxOptionLoopProg minD js nextBest

/-- `argmaxOptionLoopProg` returns an element of `best :: xs` maximizing
`optionToWithTop ∘ minD`. -/
theorem eval_argmaxOptionLoopProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (minD : Fin n → Option ℝ) (xs : List (Fin n)) (best : Fin n) :
    let res := (argmaxOptionLoopProg minD xs best).eval (metricOracle pts)
    (res = best ∨ res ∈ xs) ∧
    optionToWithTop (minD best) ≤ optionToWithTop (minD res) ∧
    ∀ j ∈ xs, optionToWithTop (minD j) ≤ optionToWithTop (minD res) := by
  classical
  induction xs generalizing best with
  | nil => simp [argmaxOptionLoopProg]
  | cons j js ih =>
    simp only [argmaxOptionLoopProg, FreeM.eval_bind, eval_optionLeProg]
    set nextBest := cond (decide (optionToWithTop (minD best) ≤ optionToWithTop (minD j))) j best
    obtain ⟨hmem, hnb, hjs⟩ := ih nextBest
    have hge_best : optionToWithTop (minD best) ≤ optionToWithTop (minD nextBest) := by
      dsimp only [nextBest]
      by_cases h : optionToWithTop (minD best) ≤ optionToWithTop (minD j)
      · simp [h]
      · simp [h]
    have hge_j : optionToWithTop (minD j) ≤ optionToWithTop (minD nextBest) := by
      dsimp only [nextBest]
      by_cases h : optionToWithTop (minD best) ≤ optionToWithTop (minD j)
      · simp [h]
      · simp [h, le_of_not_ge h]
    refine ⟨?_, hge_best.trans hnb, ?_⟩
    · rcases hmem with h1 | h2
      · rw [h1]
        dsimp only [nextBest]
        by_cases h : optionToWithTop (minD best) ≤ optionToWithTop (minD j)
        · simp [h]
        · simp [h]
      · exact Or.inr (List.mem_cons_of_mem j h2)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hge_j.trans hnb
      · exact hjs x hx'

/-- `argmaxOptionLoopProg` uses at most `2 * xs.length` operations. -/
theorem countQueries_argmaxOptionLoopProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (minD : Fin n → Option ℝ) (xs : List (Fin n)) (best : Fin n) :
    (argmaxOptionLoopProg minD xs best).countQueries (metricOracle pts) ≤ 2 * xs.length := by
  induction xs generalizing best with
  | nil => simp [argmaxOptionLoopProg]
  | cons j js ih =>
    simp only [argmaxOptionLoopProg, FreeM.countQueries_bind, countQueries_tickStep,
      List.length_cons]
    have hle := countQueries_optionLeProg_le pts (minD best) (minD j)
    have hrec := ih (cond ((optionLeProg (n := n) (minD best) (minD j)).eval
      (metricOracle pts)) j best)
    omega

/-- Update `minD` on indices `js` with respect to a newly added center `c`, charging at most
`2 * js.length` operations (`1` distance query + `≤ 1` comparison per point). -/
@[expose] def updateMinDistProg {n : ℕ} (c : Fin n) (minD : Fin n → Option ℝ) :
    List (Fin n) → FreeM (MetricOp n) (Fin n → Option ℝ)
  | [] => pure minD
  | j :: js => do
    let d ← askDist j c
    let cur := minD j
    let keepOld ← optionLeProg cur (some d)
    let newVal := cond keepOld cur (some d)
    let rest ← updateMinDistProg c minD js
    pure (fun i => if i = j then newVal else rest i)

/-- Evaluation of `updateMinDistProg`: on every `j ∈ js`, `optionToWithTop (new j)` equals
`min (optionToWithTop (minD j)) (dist (pts j) (pts c))`. -/
theorem eval_updateMinDistProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (c : Fin n) (minD : Fin n → Option ℝ) (js : List (Fin n)) :
    ∀ i ∈ js,
      optionToWithTop ((updateMinDistProg c minD js).eval (metricOracle pts) i) =
        min (optionToWithTop (minD i)) (dist (pts i) (pts c) : WithTop ℝ) := by
  classical
  induction js with
  | nil => intro i hi; simp at hi
  | cons j js ih =>
    intro i hi
    simp only [updateMinDistProg, FreeM.eval_bind, FreeM.eval_pure, eval_askDist,
      eval_optionLeProg]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases h : optionToWithTop (minD i) ≤ optionToWithTop (some (dist (pts i) (pts c)))
      · simp only [h, decide_true, Bool.cond_true]
        exact (min_eq_left h).symm
      · simp only [h, decide_false, Bool.cond_false]
        exact (min_eq_right (le_of_not_ge h)).symm
    · simp only [hij, ↓reduceIte]
      exact ih i ((List.mem_cons.1 hi).resolve_left hij)

/-- `updateMinDistProg` uses at most `2 * js.length` operations. -/
theorem countQueries_updateMinDistProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (c : Fin n) (minD : Fin n → Option ℝ) (js : List (Fin n)) :
    (updateMinDistProg c minD js).countQueries (metricOracle pts) ≤ 2 * js.length := by
  induction js with
  | nil => simp [updateMinDistProg]
  | cons j js ih =>
    simp only [updateMinDistProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      countQueries_askDist, eval_askDist, List.length_cons]
    have hle := countQueries_optionLeProg_le pts (minD j) (some (dist (pts j) (pts c)))
    omega

/-- One round of fast Gonzalez (`O(n)` operations): pick a farthest point `c` and update all
running minimum distances. -/
@[expose] def gonzalezStepProg {n : ℕ} (hn : 0 < n)
    (centers : List (Fin n)) (minD : Fin n → Option ℝ) :
    FreeM (MetricOp n) (List (Fin n) × (Fin n → Option ℝ)) := do
  let c ← argmaxOptionLoopProg minD (List.finRange n) ⟨0, hn⟩
  let minD' ← updateMinDistProg c minD (List.finRange n)
  pure (centers ++ [c], minD')

/-- Fast `O(k n)` Gonzalez's algorithm in `FreeM (MetricOp n)` (`main.tex:323, 342`). -/
@[expose] def gonzalezProg {n : ℕ} (hn : 0 < n) :
    ℕ → FreeM (MetricOp n) (List (Fin n) × (Fin n → Option ℝ))
  | 0 => pure ([], fun _ => none)
  | k + 1 => do
    let (centers, minD) ← gonzalezProg hn k
    gonzalezStepProg hn centers minD

/-- Correctness of `gonzalezProg`: returns a farthest-first traversal on `Fin n` (under pullback
metric `fun i j => dist (e i) (e j)`) of length `k` together with the exact distance `centerDist`
from every point to the chosen centers. -/
theorem eval_gonzalezProg {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    (e : Fin (Fintype.card P) ≃ P) (k : ℕ) :
    let res := (gonzalezProg (Fintype.card_pos (α := P)) k).eval (metricOracle e)
    res.1.length = k ∧
    Cslib.Algorithms.Lean.KCenter.IsFarthestFirst (fun i j => dist (e i) (e j))
      (List.finRange (Fintype.card P)) res.1 ∧
    ∀ j : Fin (Fintype.card P),
      optionToWithTop (res.2 j) = centerDist (res.1.toFinset.map e.toEmbedding) (e j) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, .nil, fun j => ?_⟩
    simp [gonzalezProg, optionToWithTop, Cslib.Algorithms.Lean.KCenter.centerDist_empty]
  | succ k ih =>
    obtain ⟨hlen, hff, hminD⟩ := ih
    set prev := (gonzalezProg (Fintype.card_pos (α := P)) k).eval (metricOracle e)
    set c := (argmaxOptionLoopProg prev.2 (List.finRange (Fintype.card P))
      ⟨0, Fintype.card_pos (α := P)⟩).eval (metricOracle e)
    have harg := eval_argmaxOptionLoopProg e prev.2 (List.finRange (Fintype.card P))
      ⟨0, Fintype.card_pos (α := P)⟩
    have hupd := eval_updateMinDistProg e c prev.2 (List.finRange (Fintype.card P))
    have hres_eq : (gonzalezProg (Fintype.card_pos (α := P)) (k + 1)).eval (metricOracle e) =
        (prev.1 ++ [c], (updateMinDistProg c prev.2
          (List.finRange (Fintype.card P))).eval (metricOracle e)) := by
      simp [gonzalezProg, gonzalezStepProg, prev, c]
    have hcd_pull : ∀ j : Fin (Fintype.card P),
        Cslib.Algorithms.Lean.KCenter.centerDist (fun a b => dist (e a) (e b)) prev.1.toFinset j =
          centerDist (prev.1.toFinset.map e.toEmbedding) (e j) := by
      intro j
      simp [Cslib.Algorithms.Lean.KCenter.centerDist, Finset.inf_map, Function.comp_def]
    dsimp only
    rw [hres_eq]
    refine ⟨?_, ?_, ?_⟩
    · simp [hlen]
    · refine hff.snoc (List.mem_finRange c) ?_
      intro j _
      rw [hcd_pull j, hcd_pull c, ← hminD j, ← hminD c]
      exact harg.2.2 j (List.mem_finRange j)
    · intro j
      rw [hupd j (List.mem_finRange j), hminD j]
      have hset : ((prev.1 ++ [c]).toFinset.map e.toEmbedding) =
          insert (e c) (prev.1.toFinset.map e.toEmbedding) := by
        ext p; simp [or_comm]
      rw [hset]
      change min ((prev.1.toFinset.map e.toEmbedding).inf fun x => (dist (e j) x : WithTop ℝ))
        (dist (e j) (e c) : WithTop ℝ) =
        (insert (e c) (prev.1.toFinset.map e.toEmbedding)).inf fun x => (dist (e j) x : WithTop ℝ)
      rw [Finset.inf_insert]
      exact inf_comm _ _

/-- `gonzalezProg` uses at most `4 * k * n` operations (`O(k n)`). -/
theorem countQueries_gonzalezProg_le {P : Type*} [MetricSpace P] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → P) (k : ℕ) :
    (gonzalezProg hn k).countQueries (metricOracle pts) ≤ 4 * k * n := by
  induction k with
  | zero => simp [gonzalezProg]
  | succ k ih =>
    simp only [gonzalezProg, gonzalezStepProg, FreeM.countQueries_bind, FreeM.countQueries_pure,
      add_zero]
    have h1 := countQueries_argmaxOptionLoopProg_le pts
      ((gonzalezProg hn k).eval (metricOracle pts)).2 (List.finRange n) ⟨0, hn⟩
    have h2 := countQueries_updateMinDistProg_le pts
      ((argmaxOptionLoopProg ((gonzalezProg hn k).eval (metricOracle pts)).2
        (List.finRange n) ⟨0, hn⟩).eval (metricOracle pts))
      ((gonzalezProg hn k).eval (metricOracle pts)).2 (List.finRange n)
    simp only [List.length_finRange] at h1 h2
    have hmul : 4 * (k + 1) * n = 4 * k * n + 4 * n := by ring
    omega

/-- Compute the maximum of a real function `f : Fin n → ℝ` over `xs : List (Fin n)`, charging at
most `2 * xs.length` operations. -/
@[expose] def maxRealLoopProg {n : ℕ} (f : Fin n → ℝ) :
    List (Fin n) → ℝ → FreeM (MetricOp n) ℝ
  | [], cur => pure cur
  | j :: js, cur => do
    let _ ← tickStep
    let le ← askLe cur (f j)
    maxRealLoopProg f js (cond le (f j) cur)

/-- Evaluation of `maxRealLoopProg`. -/
theorem eval_maxRealLoopProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (f : Fin n → ℝ) (xs : List (Fin n)) (cur : ℝ) :
    let m := (maxRealLoopProg f xs cur).eval (metricOracle pts)
    cur ≤ m ∧ (∀ j ∈ xs, f j ≤ m) ∧ (m = cur ∨ ∃ j ∈ xs, m = f j) := by
  classical
  induction xs generalizing cur with
  | nil => simp [maxRealLoopProg]
  | cons j js ih =>
    simp only [maxRealLoopProg, FreeM.eval_bind, eval_askLe]
    set next := cond (decide (cur ≤ f j)) (f j) cur
    obtain ⟨h1, h2, h3⟩ := ih next
    have hcur_le : cur ≤ next := by
      dsimp only [next]
      by_cases h : cur ≤ f j
      · simp [h]
      · simp [h]
    have hfj_le : f j ≤ next := by
      dsimp only [next]
      by_cases h : cur ≤ f j
      · simp [h]
      · simp [h, le_of_not_ge h]
    refine ⟨hcur_le.trans h1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hfj_le.trans h1
      · exact h2 x hx'
    · rcases h3 with h3 | ⟨x, hx, h3⟩
      · rw [h3]
        dsimp only [next]
        by_cases h : cur ≤ f j
        · exact Or.inr ⟨j, List.mem_cons_self, by simp [h]⟩
        · exact Or.inl (by simp [h])
      · exact Or.inr ⟨x, List.mem_cons_of_mem j hx, h3⟩

/-- `maxRealLoopProg` uses at most `2 * xs.length` operations. -/
theorem countQueries_maxRealLoopProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (f : Fin n → ℝ) (xs : List (Fin n)) (cur : ℝ) :
    (maxRealLoopProg f xs cur).countQueries (metricOracle pts) ≤ 2 * xs.length := by
  induction xs generalizing cur with
  | nil => simp [maxRealLoopProg]
  | cons j js ih =>
    simp only [maxRealLoopProg, FreeM.countQueries_bind, countQueries_tickStep, countQueries_askLe,
      eval_askLe, List.length_cons]
    have hrec := ih (cond (by classical exact decide (cur ≤ f j)) (f j) cur)
    omega

end FastGonzalez

/-! ### Algorithm 3 (`CostCandidates`) and Lemma `lem: CostCandidates` -/

section CostCandidatesAlgo

/-- Generate pairwise candidate lists `L(g₁, g₂)` for fixed `g₁` and all `g₂ ∈ gs` with
`g₁ ≠ g₂` (`main.tex:327-329`). -/
@[expose] noncomputable def pairCandidatesRowProg {n : ℕ} (ε : ℝ) (g₁ : Fin n) :
    List (Fin n) → FreeM (MetricOp n) (List ℝ)
  | [] => pure []
  | g₂ :: gs => do
    let rest ← pairCandidatesRowProg ε g₁ gs
    if g₁ = g₂ then
      pure rest
    else do
      let d ← askDist g₁ g₂
      let grid ← geometricGridProg ε d (gridSteps ε 4)
      pure (grid ++ rest)

/-- Generate pairwise candidate lists `L(g₁, g₂)` for all `g₁ ∈ gs₁`, `g₂ ∈ gs₂` with
`g₁ ≠ g₂` (`main.tex:327-329`). -/
@[expose] noncomputable def pairCandidatesProg {n : ℕ} (ε : ℝ) (gs₂ : List (Fin n)) :
    List (Fin n) → FreeM (MetricOp n) (List ℝ)
  | [] => pure []
  | g₁ :: gs₁ => do
    let row ← pairCandidatesRowProg ε g₁ gs₂
    let rest ← pairCandidatesProg ε gs₂ gs₁
    pure (row ++ rest)

/-- Specification of `pairCandidatesRowProg`: membership, length, nonnegativity, and cost. -/
theorem pairCandidatesRowProg_spec {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    {ε : ℝ} (hε : 0 < ε) (g₁ : Fin n) (gs : List (Fin n)) :
    let L := (pairCandidatesRowProg ε g₁ gs).eval (metricOracle pts)
    (∀ g₂ ∈ gs, g₁ ≠ g₂ →
      ∀ x ∈ geometricGrid ε (dist (pts g₁) (pts g₂)) (gridSteps ε 4), x ∈ L) ∧
    (∀ x ∈ L, 0 ≤ x) ∧
    L.length ≤ gs.length * gridSteps ε 4 ∧
    (pairCandidatesRowProg ε g₁ gs).countQueries (metricOracle pts) ≤
      gs.length * (1 + gridSteps ε 4) := by
  induction gs with
  | nil => simp [pairCandidatesRowProg]
  | cons g₂ gs ih =>
    obtain ⟨hmem, hnn, hlen, hcost⟩ := ih
    by_cases heq : g₁ = g₂
    · simp only [pairCandidatesRowProg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero, ite_eq_left heq, List.length_cons]
      refine ⟨fun g hg hne x hx => ?_, hnn, ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg'
        · exact absurd heq hne
        · exact hmem g hg' hne x hx
      · have : (gs.length + 1) * gridSteps ε 4 = gs.length * gridSteps ε 4 + gridSteps ε 4 := by
          ring
        omega
      · have : (gs.length + 1) * (1 + gridSteps ε 4) =
            gs.length * (1 + gridSteps ε 4) + (1 + gridSteps ε 4) := by ring
        omega
    · simp only [pairCandidatesRowProg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero, ite_eq_right heq, eval_askDist, countQueries_askDist,
        eval_geometricGridProg, countQueries_geometricGridProg, List.length_append,
        length_geometricGrid, List.length_cons]
      refine ⟨fun g hg hne x hx => ?_, fun x hx => ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg'
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (hmem g hg' hne x hx)
      · rcases List.mem_append.1 hx with hx | hx
        · exact geometricGrid_nonneg hε dist_nonneg _ x hx
        · exact hnn x hx
      · have : (gs.length + 1) * gridSteps ε 4 = gs.length * gridSteps ε 4 + gridSteps ε 4 := by
          ring
        omega
      · have : (gs.length + 1) * (1 + gridSteps ε 4) =
            gs.length * (1 + gridSteps ε 4) + (1 + gridSteps ε 4) := by ring
        omega

/-- Specification of `pairCandidatesProg`: membership, length, nonnegativity, and cost. -/
theorem pairCandidatesProg_spec {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    {ε : ℝ} (hε : 0 < ε) (gs₁ gs₂ : List (Fin n)) :
    let L := (pairCandidatesProg ε gs₂ gs₁).eval (metricOracle pts)
    (∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, g₁ ≠ g₂ →
      ∀ x ∈ geometricGrid ε (dist (pts g₁) (pts g₂)) (gridSteps ε 4), x ∈ L) ∧
    (∀ x ∈ L, 0 ≤ x) ∧
    L.length ≤ gs₁.length * gs₂.length * gridSteps ε 4 ∧
    (pairCandidatesProg ε gs₂ gs₁).countQueries (metricOracle pts) ≤
      gs₁.length * gs₂.length * (1 + gridSteps ε 4) := by
  induction gs₁ with
  | nil => simp [pairCandidatesProg]
  | cons g₁ gs₁ ih =>
    obtain ⟨hrmem, hrnn, hrlen, hrcost⟩ := pairCandidatesRowProg_spec pts hε g₁ gs₂
    obtain ⟨hmem, hnn, hlen, hcost⟩ := ih
    simp only [pairCandidatesProg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      FreeM.countQueries_pure, add_zero, List.length_append, List.length_cons]
    refine ⟨fun a ha b hb hne x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_append_left _ (hrmem b hb hne x hx)
      · exact List.mem_append_right _ (hmem a ha' b hb hne x hx)
    · rcases List.mem_append.1 hx with hx | hx
      · exact hrnn x hx
      · exact hnn x hx
    · have hmul : (gs₁.length + 1) * gs₂.length * gridSteps ε 4 =
          gs₁.length * gs₂.length * gridSteps ε 4 + gs₂.length * gridSteps ε 4 := by ring
      omega
    · have hmul : (gs₁.length + 1) * gs₂.length * (1 + gridSteps ε 4) =
          gs₁.length * gs₂.length * (1 + gridSteps ε 4) +
            gs₂.length * (1 + gridSteps ε 4) := by ring
      omega

/-- **Algorithm 3 `CostCandidates`** (`main.tex:318-331`):
1. Compute `k` centers `C_G` and their running distances via `gonzalezProg` (`O(k n)`).
2. Compute `\Delta = \max_{p \in P} d(p, C_G)` (`O(n)`).
3. Form `L_0` (`gridSteps ε 16` candidates) and `L(g₁, g₂)` (`gridSteps ε 4` candidates per
   distinct pair in `C_G × C_G`). -/
@[expose] noncomputable def costCandidatesProg {n : ℕ} (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    FreeM (MetricOp n) (List ℝ) := do
  let (cg, minD) ← gonzalezProg hn k
  let Δ ← maxRealLoopProg (fun j => (minD j).getD 0) (List.finRange n) 0
  let L₀ ← geometricGridProg ε Δ (gridSteps ε 16)
  let Lpairs ← pairCandidatesProg ε cg cg
  pure (L₀ ++ Lpairs)

/-- **Lemma `lem: CostCandidates` (Approximation, Nonnegativity, Size, and Running Time)**
(`main.tex:334-375`): let `0 < k`, `α > 0`, and `ε > 0`.
1. Every candidate in `L` is nonnegative.
2. `|L| ≤ gridSteps ε 16 + k^2 * gridSteps ε 4` (which is `O(k^2 / ε)` for `ε ∈ (0, 1]`, and
   `O(k^2 (1 + 1 / ε))` for all `ε > 0`).
3. Operation count is at most `4 k n + 2 n + gridSteps ε 16 + k^2 (1 + gridSteps ε 4)`.
4. If a feasible solution for `α`-fair `k`-center exists with optimal cost `Δ*_α`, then there
   exists `ℓ ∈ L` such that `Δ*_α ≤ ℓ ≤ (1 + ε) Δ*_α`. -/
theorem costCandidatesProg_spec {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {α ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (e : Fin (Fintype.card P) ≃ P) :
    let prog := costCandidatesProg (Fintype.card_pos (α := P)) k ε
    let L := prog.eval (metricOracle e)
    (∀ x ∈ L, 0 ≤ x) ∧
    L.length ≤ gridSteps ε 16 + k * k * gridSteps ε 4 ∧
    prog.countQueries (metricOracle e) ≤
      4 * k * Fintype.card P + 2 * Fintype.card P +
        gridSteps ε 16 + k * k * (1 + gridSteps ε 4) ∧
    (∀ Δα : ℝ, (∃ C : Finset P, IsFeasible k α C) →
      fairOptCost P k α = (Δα : WithTop ℝ) →
      ∃ ℓ ∈ L, Δα ≤ ℓ ∧ ℓ ≤ (1 + ε) * Δα) := by
  classical
  have hgon := eval_gonzalezProg e k
  set gres := (gonzalezProg (Fintype.card_pos (α := P)) k).eval (metricOracle e)
  set cg := gres.1
  set minD := gres.2
  have hcg_len : cg.length = k := hgon.1
  have hcg_ff := hgon.2.1
  have hminD_eq : ∀ j : Fin (Fintype.card P),
      optionToWithTop (minD j) = centerDist (cg.toFinset.map e.toEmbedding) (e j) := hgon.2.2
  set Cg : Finset P := cg.toFinset.map e.toEmbedding
  have hCg_ne : Cg.Nonempty := by
    have hne : cg ≠ [] := by intro h; rw [h] at hcg_len; simp at hcg_len; omega
    obtain ⟨c, cs, hcg⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨e c, Finset.mem_map.2 ⟨c, List.mem_toFinset.2 (hcg ▸ List.mem_cons_self), rfl⟩⟩
  set f : Fin (Fintype.card P) → ℝ := fun j => (minD j).getD 0
  set Δ := (maxRealLoopProg f (List.finRange (Fintype.card P)) 0).eval (metricOracle e)
  have hmax := eval_maxRealLoopProg e f (List.finRange (Fintype.card P)) 0
  have hΔ0 : 0 ≤ Δ := hmax.1
  have hminD_some : ∀ j : Fin (Fintype.card P),
      (f j : WithTop ℝ) = centerDist Cg (e j) ∧ 0 ≤ f j := by
    intro j
    have hlt : centerDist Cg (e j) < ⊤ := by
      obtain ⟨c, hc⟩ := hCg_ne
      exact (Cslib.Algorithms.Lean.KCenter.centerDist_le_of_mem (d := dist) hc).trans_lt
        (WithTop.coe_lt_top _)
    have hcd : optionToWithTop (minD j) = centerDist Cg (e j) := hminD_eq j
    cases hmj : minD j with
    | none =>
      rw [hmj, optionToWithTop] at hcd
      rw [← hcd] at hlt
      exact absurd hlt (lt_irrefl _)
    | some d =>
      rw [hmj, optionToWithTop] at hcd
      have hd0 : 0 ≤ d := by
        obtain ⟨c, _, hle⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff.1 hcd.ge
        exact dist_nonneg.trans hle
      exact ⟨by simpa [f, hmj] using hcd, by simpa [f, hmj] using hd0⟩
  have hΔ_eq : (Δ : WithTop ℝ) = clusteringCost Cg := by
    have hmax_mem : Δ = 0 ∨ ∃ j ∈ List.finRange (Fintype.card P), Δ = f j := hmax.2.2
    refine le_antisymm ?_ ?_
    · rcases hmax_mem with h0 | ⟨j, _, hj⟩
      · rw [h0]
        obtain ⟨p⟩ := ‹Nonempty P›
        have h0_le : ((0 : ℝ) : WithTop ℝ) ≤ centerDist Cg p := by
          rw [le_centerDist_iff]
          intro c _
          exact WithTop.coe_le_coe.2 dist_nonneg
        exact h0_le.trans (Cslib.Algorithms.Lean.KCenter.centerDist_le_radius p)
      · rw [hj, (hminD_some j).1]
        exact Cslib.Algorithms.Lean.KCenter.centerDist_le_radius (e j)
    · rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
      intro p
      rw [← e.apply_symm_apply p]
      change centerDist Cg (e (e.symm p)) ≤ (Δ : WithTop ℝ)
      rw [← (hminD_some (e.symm p)).1]
      exact WithTop.coe_le_coe.2 (hmax.2.1 (e.symm p) (List.mem_finRange _))
  have hpairs := pairCandidatesProg_spec e hε cg cg
  have hL_eval : (costCandidatesProg (Fintype.card_pos (α := P)) k ε).eval (metricOracle e) =
      geometricGrid ε Δ (gridSteps ε 16) ++
        (pairCandidatesProg ε cg cg).eval (metricOracle e) := by
    simp only [costCandidatesProg, FreeM.eval_bind, FreeM.eval_pure, eval_geometricGridProg]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hL_eval, List.mem_append] at hx
    rcases hx with hx | hx
    · exact geometricGrid_nonneg hε hΔ0 _ x hx
    · exact hpairs.2.1 x hx
  · rw [hL_eval, List.length_append, length_geometricGrid]
    have hl := hpairs.2.2.1
    rw [hcg_len] at hl
    omega
  · have hc_gon := countQueries_gonzalezProg_le (Fintype.card_pos (α := P)) e k
    have hc_max := countQueries_maxRealLoopProg_le e f (List.finRange (Fintype.card P)) 0
    simp only [List.length_finRange] at hc_max
    have hc_pairs := hpairs.2.2.2
    rw [hcg_len] at hc_pairs
    have hbind : (costCandidatesProg (Fintype.card_pos (α := P)) k ε).countQueries
        (metricOracle e) =
        (gonzalezProg (Fintype.card_pos (α := P)) k).countQueries (metricOracle e) +
        (maxRealLoopProg f (List.finRange (Fintype.card P)) 0).countQueries (metricOracle e) +
        gridSteps ε 16 +
        (pairCandidatesProg ε cg cg).countQueries (metricOracle e) := by
      simp only [costCandidatesProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
        countQueries_geometricGridProg, add_assoc]
      rfl
    rw [hbind]
    omega
  · intro Δα hfeas hopt
    obtain ⟨Opt, hOpt_card, hOpt_eq⟩ :=
      Cslib.Algorithms.Lean.KCenter.exists_radius_eq_optRadius (dist : P → P → ℝ) k
    have hOpt_lt_top : Cslib.Algorithms.Lean.KCenter.optRadius (dist : P → P → ℝ) k < ⊤ :=
      Cslib.Algorithms.Lean.KCenter.optRadius_lt_top hk
    have hOpt_ne : Opt.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Cslib.Algorithms.Lean.KCenter.radius_empty] at hOpt_eq
      rw [← hOpt_eq] at hOpt_lt_top
      exact lt_irrefl _ hOpt_lt_top
    obtain ⟨p₁, c₁, _, _, hOpt_cost⟩ := exists_pair_dist_eq_clusteringCost hOpt_ne
    set Δstar : ℝ := dist p₁ c₁
    have hΔstar0 : 0 ≤ Δstar := dist_nonneg
    have hΔstar_eq : optKCenterCost P k = (Δstar : WithTop ℝ) :=
      hOpt_eq.symm.trans hOpt_cost
    have hΔ_ge : Δstar ≤ Δ := by
      have hle : optKCenterCost P k ≤ clusteringCost Cg :=
        Cslib.Algorithms.Lean.KCenter.optRadius_le_radius (by
          rw [Finset.card_map]
          exact (List.toFinset_card_le _).trans hcg_len.le)
      rw [hΔstar_eq, ← hΔ_eq, WithTop.coe_le_coe] at hle
      exact hle
    have hΔ_le : Δ ≤ 2 * Δstar := by
      set OptFin : Finset (Fin (Fintype.card P)) := Opt.map e.symm.toEmbedding
      have hOptFin_card : OptFin.card ≤ cg.length := by
        rw [Finset.card_map, hcg_len]
        exact hOpt_card
      have hcov : ∀ v ∈ List.finRange (Fintype.card P),
          ∃ c ∈ OptFin, dist (e v) (e c) ≤ Δstar := by
        intro v _
        have hle : centerDist Opt (e v) ≤ (Δstar : WithTop ℝ) := by
          rw [← hOpt_cost]
          exact Cslib.Algorithms.Lean.KCenter.centerDist_le_radius (e v)
        obtain ⟨q, hq, hdist⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff.1 hle
        exact ⟨e.symm q, Finset.mem_map.2 ⟨q, hq, rfl⟩, by simpa using hdist⟩
      have hrad : clusteringCost Cg ≤ ((2 * Δstar : ℝ) : WithTop ℝ) := by
        rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
        intro v
        have hcd := hcg_ff.centerDist_le_two_mul
          (fun a b => dist_comm (e a) (e b))
          (fun a b c => dist_triangle (e a) (e b) (e c))
          hOptFin_card hcov (List.mem_finRange (e.symm v))
        have hpull : Cslib.Algorithms.Lean.KCenter.centerDist (fun a b => dist (e a) (e b))
            cg.toFinset (e.symm v) = centerDist Cg v := by
          simp [Cg, Cslib.Algorithms.Lean.KCenter.centerDist, Finset.inf_map, Function.comp_def]
        rwa [hpull] at hcd
      rw [← hΔ_eq, WithTop.coe_le_coe] at hrad
      exact hrad
    have hΔstar_le_Δα : Δstar ≤ Δα := by
      have hle := optKCenterCost_le_fairOptCost (P := P) k α
      rw [hΔstar_eq, hopt, WithTop.coe_le_coe] at hle
      exact hle
    rcases le_or_gt Δα (8 * Δstar) with hcase1 | hcase2
    · have hgs16 := gridSteps_spec hε (ratio := 16) (by norm_num)
      have hlo : (1 / 2 : ℝ) * Δ ≤ Δα := by linarith
      have hhi : Δα ≤ (1 / 2 : ℝ) * (1 + ε) ^ gridSteps ε 16 * Δ := by
        have h8 : Δα ≤ 8 * Δ := by linarith
        have hmul : 8 * Δ ≤ (1 / 2 : ℝ) * (1 + ε) ^ gridSteps ε 16 * Δ := by
          have : (8 : ℝ) ≤ (1 / 2 : ℝ) * (1 + ε) ^ gridSteps ε 16 := by linarith [hgs16.2]
          exact mul_le_mul_of_nonneg_right this hΔ0
        exact h8.trans hmul
      obtain ⟨ℓ, hℓ_mem, hℓ_lo, hℓ_hi⟩ := exists_mem_geometricGrid hε hgs16.1 hlo hhi
      exact ⟨ℓ, by rw [hL_eval]; exact List.mem_append_left _ hℓ_mem, hℓ_lo, hℓ_hi⟩
    · obtain ⟨Optα, hOptα_feas, hOptα_eq⟩ := exists_feasible_eq_fairOptCost hfeas
      obtain ⟨p, cα, _, _, hpc_cost⟩ := exists_pair_dist_eq_clusteringCost hOptα_feas.nonempty
      have hpc_eq : dist p cα = Δα := by
        have h1 : (dist p cα : WithTop ℝ) = (Δα : WithTop ℝ) :=
          hpc_cost.symm.trans (hOptα_eq.trans hopt)
        exact WithTop.coe_injective h1
      have hCg_le : clusteringCost Cg ≤ ((2 * Δstar : ℝ) : WithTop ℝ) := by
        rw [← hΔ_eq]
        exact WithTop.coe_le_coe.2 hΔ_le
      have hp_near : ∃ g₁ ∈ cg, dist p (e g₁) ≤ 2 * Δstar := by
        have hle : centerDist Cg p ≤ ((2 * Δstar : ℝ) : WithTop ℝ) :=
          (Cslib.Algorithms.Lean.KCenter.centerDist_le_radius p).trans hCg_le
        obtain ⟨q, hq, hdist⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff.1 hle
        obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.1 hq
        exact ⟨g₁, List.mem_toFinset.1 hg₁, hdist⟩
      have hc_near : ∃ g₂ ∈ cg, dist cα (e g₂) ≤ 2 * Δstar := by
        have hle : centerDist Cg cα ≤ ((2 * Δstar : ℝ) : WithTop ℝ) :=
          (Cslib.Algorithms.Lean.KCenter.centerDist_le_radius cα).trans hCg_le
        obtain ⟨q, hq, hdist⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff.1 hle
        obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_map.1 hq
        exact ⟨g₂, List.mem_toFinset.1 hg₂, hdist⟩
      obtain ⟨g₁, hg₁, hdg₁⟩ := hp_near
      obtain ⟨g₂, hg₂, hdg₂⟩ := hc_near
      have hd_upper : dist (e g₁) (e g₂) ≤ 2 * Δα := by
        have htri1 : dist (e g₁) (e g₂) ≤ dist (e g₁) cα + dist cα (e g₂) :=
          dist_triangle (e g₁) cα (e g₂)
        have htri2 : dist (e g₁) cα ≤ dist (e g₁) p + dist p cα :=
          dist_triangle (e g₁) p cα
        rw [dist_comm (e g₁) p, hpc_eq] at htri2
        linarith
      have hd_lower : (1 / 2 : ℝ) * Δα ≤ dist (e g₁) (e g₂) := by
        have htri1 : dist p cα ≤ dist p (e g₂) + dist (e g₂) cα :=
          dist_triangle p (e g₂) cα
        have htri2 : dist p (e g₂) ≤ dist p (e g₁) + dist (e g₁) (e g₂) :=
          dist_triangle p (e g₁) (e g₂)
        rw [dist_comm (e g₂) cα, hpc_eq] at htri1
        linarith
      have hne : g₁ ≠ g₂ := by
        intro heq
        subst heq
        rw [dist_self] at hd_lower
        linarith
      have hgs4 := gridSteps_spec hε (ratio := 4) (by norm_num)
      have hlo : (1 / 2 : ℝ) * dist (e g₁) (e g₂) ≤ Δα := by linarith
      have hhi : Δα ≤ (1 / 2 : ℝ) * (1 + ε) ^ gridSteps ε 4 * dist (e g₁) (e g₂) := by
        have h2d : Δα ≤ 2 * dist (e g₁) (e g₂) := by linarith
        have hmul : 2 * dist (e g₁) (e g₂) ≤
            (1 / 2 : ℝ) * (1 + ε) ^ gridSteps ε 4 * dist (e g₁) (e g₂) := by
          have : (2 : ℝ) ≤ (1 / 2 : ℝ) * (1 + ε) ^ gridSteps ε 4 := by linarith [hgs4.2]
          exact mul_le_mul_of_nonneg_right this dist_nonneg
        exact h2d.trans hmul
      obtain ⟨ℓ, hℓ_mem, hℓ_lo, hℓ_hi⟩ := exists_mem_geometricGrid hε hgs4.1 hlo hhi
      exact ⟨ℓ, by
        rw [hL_eval]
        exact List.mem_append_right _ (hpairs.1 g₁ hg₁ g₂ hg₂ hne ℓ hℓ_mem), hℓ_lo, hℓ_hi⟩

/-- Explicit real-valued size and running-time bounds for **Lemma `lem: CostCandidates`**
(`main.tex:334-337`):
1. For all `k ≥ 1` and `ε > 0`, `|L| ≤ 8 k^2 + 6 k^2 / ε` (hence `|L| ≤ 14 k^2 / ε` for
   `ε ∈ (0, 1]`).
2. When `k ≤ n`, operation count is at most `15 k n + 6 k^2 / ε` (`O(k n + k^2 / ε)`). -/
theorem costCandidatesProg_size_and_time_real {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (e : Fin (Fintype.card P) ≃ P) :
    let prog := costCandidatesProg (Fintype.card_pos (α := P)) k ε
    let L := prog.eval (metricOracle e)
    (L.length : ℝ) ≤ 8 * (k : ℝ) ^ 2 + 6 * ((k : ℝ) ^ 2 / ε) ∧
    (ε ≤ 1 → (L.length : ℝ) ≤ 14 * ((k : ℝ) ^ 2 / ε)) ∧
    (k ≤ Fintype.card P →
      (prog.countQueries (metricOracle e) : ℝ) ≤
        15 * (k : ℝ) * (Fintype.card P : ℝ) + 6 * ((k : ℝ) ^ 2 / ε)) := by
  have hspec := costCandidatesProg_spec (α := 1) hk hε e
  have h4 := gridSteps_four_le hε
  have h16 := gridSteps_sixteen_le hε
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlen_cast : ((costCandidatesProg (Fintype.card_pos (α := P)) k ε).eval
      (metricOracle e)).length ≤ gridSteps ε 16 + k * k * gridSteps ε 4 := hspec.2.1
  have hlen_r : (((costCandidatesProg (Fintype.card_pos (α := P)) k ε).eval
      (metricOracle e)).length : ℝ) ≤
      (gridSteps ε 16 : ℝ) + (k : ℝ) ^ 2 * (gridSteps ε 4 : ℝ) := by
    have : (((costCandidatesProg (Fintype.card_pos (α := P)) k ε).eval
        (metricOracle e)).length : ℝ) ≤
        (gridSteps ε 16 : ℝ) + (k : ℝ) * (k : ℝ) * (gridSteps ε 4 : ℝ) := by
      exact_mod_cast hlen_cast
    linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
  have ht1 : (gridSteps ε 16 : ℝ) ≤ 5 * (k : ℝ) ^ 2 + 4 * ((k : ℝ) ^ 2 / ε) := by
    have h1 : (4 : ℝ) / ε ≤ 4 * ((k : ℝ) ^ 2 / ε) := by
      rw [show (4 : ℝ) * ((k : ℝ) ^ 2 / ε) = (4 * (k : ℝ) ^ 2) / ε by ring]
      rw [div_le_div_iff_of_pos_right hε]
      nlinarith
    nlinarith
  have hlen_bound : (((costCandidatesProg (Fintype.card_pos (α := P)) k ε).eval
      (metricOracle e)).length : ℝ) ≤ 8 * (k : ℝ) ^ 2 + 6 * ((k : ℝ) ^ 2 / ε) := by
    have ht2 : (k : ℝ) ^ 2 * (gridSteps ε 4 : ℝ) ≤ 3 * (k : ℝ) ^ 2 + 2 * ((k : ℝ) ^ 2 / ε) := by
      calc (k : ℝ) ^ 2 * (gridSteps ε 4 : ℝ)
          ≤ (k : ℝ) ^ 2 * (3 + 2 / ε) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 3 * (k : ℝ) ^ 2 + 2 * ((k : ℝ) ^ 2 / ε) := by ring
    linarith
  refine ⟨hlen_bound, ?_, ?_⟩
  · intro hε1
    have h1 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    linarith
  · intro hkn
    have hkn_r : (k : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hkn
    have hk2_le_kn : (k : ℝ) ^ 2 ≤ (k : ℝ) * (Fintype.card P : ℝ) := by nlinarith
    have hn_le_kn : (Fintype.card P : ℝ) ≤ (k : ℝ) * (Fintype.card P : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card P)]
    have hcost_r : ((costCandidatesProg (Fintype.card_pos (α := P)) k ε).countQueries
        (metricOracle e) : ℝ) ≤
        4 * (k : ℝ) * (Fintype.card P : ℝ) + 2 * (Fintype.card P : ℝ) +
          (gridSteps ε 16 : ℝ) + (k : ℝ) ^ 2 * (1 + (gridSteps ε 4 : ℝ)) := by
      have : ((costCandidatesProg (Fintype.card_pos (α := P)) k ε).countQueries
          (metricOracle e) : ℝ) ≤
          4 * (k : ℝ) * (Fintype.card P : ℝ) + 2 * (Fintype.card P : ℝ) +
            (gridSteps ε 16 : ℝ) + (k : ℝ) * (k : ℝ) * (1 + (gridSteps ε 4 : ℝ)) := by
        exact_mod_cast hspec.2.2.1
      linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
    have ht2 : (k : ℝ) ^ 2 * (1 + (gridSteps ε 4 : ℝ)) ≤
        4 * (k : ℝ) ^ 2 + 2 * ((k : ℝ) ^ 2 / ε) := by
      calc (k : ℝ) ^ 2 * (1 + (gridSteps ε 4 : ℝ))
          ≤ (k : ℝ) ^ 2 * (4 + 2 / ε) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = 4 * (k : ℝ) ^ 2 + 2 * ((k : ℝ) ^ 2 / ε) := by ring
    linarith

end CostCandidatesAlgo

end Papers.arxiv_2412_04943
