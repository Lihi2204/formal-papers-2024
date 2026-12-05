module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Tobias Seidel, Karl-Heinz Küfer, "Multicriteria Adjustable Regret Robust
   Optimization for Building Energy Supply Design", arXiv:2407.17833,
   https://arxiv.org/abs/2407.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17833.Convergence
public import Papers.arxiv_2407_17833.Monotonicity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Counterexamples for Source Discrepancies in arXiv:2407.17833

Constructs concrete minimax regret LP and two-stage energy design counterexamples in Lean under
standard Lean axioms documenting three discrepancies between displayed formulas/algorithms and
their mathematical hypotheses in `arXiv:2407.17833`:

1. **Missing second-stage nonnegativity `y_l ≥ 0` in `$MP^{C\&CG}(k)$`**
   (`ccgCounterLP`, `erratum_ccg_missing_recourse_nonnegativity_counterexample`): omitting `y_l ≥ 0`
   in the displayed formulation of `$MP^{C\&CG}(k)` makes `$MP^{C\&CG}(0)` unbounded below on a
   genuine minimax regret LP satisfying relatively complete recourse and subproblem boundedness.
2. **Last computed iterate `x_k` vs. best incumbent `x_{inc}` in Algorithm `\ref{alg:cg}`**
   (`cgCounterLP`, `erratum_cg_last_iterate_not_eps_optimal_counterexample`): at loop exit
   `ub_k - lb_k ≤ ε`, the last computed iterate `x_k` need not be `ε`-optimal (`totalObj (x 1) = 1`
   while `epigraphOptVal = 0`), whereas the incumbent `x (inc k)` attaining `ub k` is `ε`-optimal.
3. **Extraneous benchmark carbon constraint `co_2(d*, s*) ≤ c` in display `\eqref{Palphac}`**
   (`regretBenchmarkProblem`, `erratum_constraint_maro_benchmark_leakage_counterexample`):
   including `co_2(d*, s*) ≤ c` inside the constraint block of `\eqref{Palphac}` contradicts both
   the unconstrained benchmark definition of `costregret^p(d, s)` and the Section 4 comparison
   against carbon-constrained benchmarks, collapsing the optimal value from `3 / 4` to `0`.

## Main declarations

- `ccgCounterLP`, `erratum_ccg_missing_recourse_nonnegativity_counterexample`.
- `cgCounterLP`, `erratum_cg_last_iterate_not_eps_optimal_counterexample`.
- `regretBenchmarkProblem`, `erratum_constraint_maro_benchmark_leakage_counterexample`.

## Source correspondence

Addresses displayed formulations in `paper.tex` at lines 314–326
(`\eqref{Palphac}`), lines 735–741 (`$MP^{C\&CG}(k)$`), and lines 748–774 (Algorithm `\ref{alg:cg}`
and Theorem `\ref{dualconv}`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2407_17833

private lemma subproblemEval_subproblemVarOf {nx np ny nd nf nh : ℕ}
    (P : MinimaxRegretLP nx np ny nd nf nh) (π : Fin nd → ℝ) (p : Fin np → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (x : Fin nx → ℝ) :
    P.subproblemEval (subproblemVarOf π p x' y') x =
      (P.d - P.B *ᵥ x) ⬝ᵥ π - P.c ⬝ᵥ x' - p ⬝ᵥ (P.A *ᵥ y') := by
  rw [MinimaxRegretLP.subproblemEval_apply, subproblemPi_subproblemVarOf,
    subproblemP_subproblemVarOf, subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf]

/-! ### 1. Missing recourse nonnegativity `y_l ≥ 0` in `$MP^{C\&CG}(k)$` -/

/-- Genuine minimax regret LP used to demonstrate that omitting `y_l ≥ 0` in `$MP^{C\&CG}(k)`
makes the C&CG master problem unbounded below. -/
def ccgCounterLP : MinimaxRegretLP 1 1 2 1 2 1 where
  c := ![1]
  d := ![1]
  f := ![1, -2]
  h := ![1]
  A := Matrix.of ![![1, 2]]
  B := Matrix.of ![![1]]
  C := Matrix.of ![![1, 1]]
  E := Matrix.of ![![1], ![-1]]
  G := Matrix.of ![![1]]

/-- `ccgCounterLP` satisfies relatively complete recourse, subproblem boundedness, and
`epigraphOptVal = 0`, yet omitting `0 ≤ y` from the C&CG master constraints makes the displayed
master problem `$MP^{C\&CG}(0)` unbounded below. -/
theorem erratum_ccg_missing_recourse_nonnegativity_counterexample :
    ccgCounterLP.HasRelativelyCompleteRecourse ∧
      (∀ x', BddAbove ((fun w ↦ ccgCounterLP.subproblemEval w x') ''
        ccgCounterLP.subproblemPolyhedron)) ∧
      ccgCounterLP.epigraphOptVal = 0 ∧
      ∃ v ∈ ccgCounterLP.subproblemPolyhedron,
        ∀ M : ℝ, ∃ (x : Fin 1 → ℝ) (η : ℝ) (y : Fin 2 → ℝ),
          ccgCounterLP.IsFirstStageFeasible x ∧
          ccgCounterLP.d ≤ ccgCounterLP.B *ᵥ x + ccgCounterLP.C *ᵥ y ∧
          subproblemP v ⬝ᵥ (ccgCounterLP.A *ᵥ y) -
            ccgCounterLP.c ⬝ᵥ subproblemXStar v -
            subproblemP v ⬝ᵥ (ccgCounterLP.A *ᵥ subproblemYStar v) ≤ η ∧
          ccgCounterLP.c ⬝ᵥ x + η < M := by
  have hrcr : ccgCounterLP.HasRelativelyCompleteRecourse := by
    intro x hx
    refine ⟨![0, 0], ?_⟩
    have hx1 : 1 ≤ x 0 := by
      have h0 := hx.1 0
      simpa [ccgCounterLP, Matrix.mulVec, dotProduct] using h0
    simp only [MinimaxRegretLP.isSecondStageFeasible_iff, ccgCounterLP, Pi.le_def, Pi.add_apply,
      Pi.zero_apply, Fin.forall_fin_one, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, by norm_num, by norm_num⟩
  have hbdd : ∀ x', BddAbove ((fun w ↦ ccgCounterLP.subproblemEval w x') ''
      ccgCounterLP.subproblemPolyhedron) := by
    intro x'
    refine ⟨max (1 - x' 0) 0 * 2, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_subproblemPolyhedron_iff] at hw
    rcases hw with ⟨⟨hDual, hPi⟩, ⟨hPrice, hP⟩, ⟨_, hX, hY⟩⟩
    let pi0 := subproblemPi w 0
    let p0 := subproblemP w 0
    let x0 := subproblemXStar w 0
    let y0 := subproblemYStar w 0
    let y1 := subproblemYStar w 1
    have hD0 : pi0 ≤ p0 := by
      have h := hDual 0
      simpa [ccgCounterLP, pi0, p0, Matrix.mulVec, dotProduct] using h
    have hPr1 : -2 ≤ -p0 := by
      have h := hPrice 1
      simpa [ccgCounterLP, p0, Matrix.mulVec, dotProduct] using h
    have hpi0 : 0 ≤ pi0 := hPi 0
    have hp0 : 0 ≤ p0 := hP 0
    have hpiLe : pi0 ≤ 2 := by linarith
    have hx0 : 0 ≤ x0 := hX 0
    have hy0 : 0 ≤ y0 := hY 0
    have hy1 : 0 ≤ y1 := hY 1
    have hTerm1 : (1 - x' 0) * pi0 ≤ max (1 - x' 0) 0 * 2 := by
      rcases le_total (1 - x' 0) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hEval : ccgCounterLP.subproblemEval w x' =
        (1 - x' 0) * pi0 - x0 - p0 * (y0 + 2 * y1) := by
      rw [MinimaxRegretLP.subproblemEval_apply]
      simp only [ccgCounterLP, pi0, p0, x0, y0, y1, dotProduct, Pi.sub_apply, Matrix.mulVec,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    dsimp only
    rw [hEval]
    nlinarith
  let v0 : SubproblemVar 1 1 1 2 := subproblemVarOf ![0] ![1] ![1] ![0, 0]
  have hv0Mem : v0 ∈ ccgCounterLP.subproblemPolyhedron := by
    rw [mem_subproblemPolyhedron_iff]
    simp [v0, ccgCounterLP, Pi.le_def, Fin.forall_fin_two]
  have hv0Eval : ∀ x', ccgCounterLP.subproblemEval v0 x' = -1 := by
    intro x'
    dsimp only [v0]
    rw [subproblemEval_subproblemVarOf]
    simp [ccgCounterLP, Matrix.mulVec, dotProduct]
  have hOpt : ccgCounterLP.epigraphOptVal = 0 := by
    rw [MinimaxRegretLP.epigraphOptVal_def]
    have hx1 : ccgCounterLP.IsFirstStageFeasible ![1] := by
      simp [ccgCounterLP, Pi.le_def]
    have hSp1 : ccgCounterLP.spVal ![1] = -1 := by
      rw [← hv0Eval ![1]]
      refine (show IsGreatest ((fun w ↦ ccgCounterLP.subproblemEval w ![1]) ''
          ccgCounterLP.subproblemPolyhedron) (ccgCounterLP.subproblemEval v0 ![1]) from
        ⟨⟨v0, hv0Mem, rfl⟩, ?_⟩).csSup_eq
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_subproblemPolyhedron_iff] at hw
      rcases hw with ⟨_, ⟨hPrice, hP⟩, ⟨hBench, hX, hY⟩⟩
      let p0 := subproblemP w 0
      let x0 := subproblemXStar w 0
      let y0 := subproblemYStar w 0
      let y1 := subproblemYStar w 1
      have hp0 : 0 ≤ p0 := hP 0
      have hp1 : 1 ≤ p0 := by
        have h := hPrice 0
        simpa [ccgCounterLP, p0, Matrix.mulVec, dotProduct] using h
      have hb0 : 1 ≤ x0 + y0 + y1 := by
        have h := hBench 0
        simpa [ccgCounterLP, x0, y0, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          add_comm, add_left_comm, add_assoc] using h
      have hx0 : 0 ≤ x0 := hX 0
      have hy0 : 0 ≤ y0 := hY 0
      have hy1 : 0 ≤ y1 := hY 1
      have hEval : ccgCounterLP.subproblemEval w ![1] = -x0 - p0 * (y0 + 2 * y1) := by
        rw [MinimaxRegretLP.subproblemEval_apply]
        simp only [ccgCounterLP, p0, x0, y0, y1, dotProduct, Pi.sub_apply, Matrix.mulVec,
          Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      dsimp only
      rw [hEval, hv0Eval]
      nlinarith
    have hTot1 : ccgCounterLP.totalObj ![1] = 0 := by
      rw [MinimaxRegretLP.totalObj_apply, hSp1]
      simp [ccgCounterLP, dotProduct]
    have hMem0 : (0 : ℝ) ∈ (ccgCounterLP.totalObj ·) ''
        {x' | ccgCounterLP.IsFirstStageFeasible x'} :=
      ⟨![1], hx1, hTot1⟩
    have hLB : ∀ z ∈ (ccgCounterLP.totalObj ·) ''
        {x' | ccgCounterLP.IsFirstStageFeasible x'}, (0 : ℝ) ≤ z := by
      rintro _ ⟨x', hx', rfl⟩
      have hx'1 : 1 ≤ x' 0 := by
        have h0 := hx'.1 0
        simpa [ccgCounterLP, Matrix.mulVec, dotProduct] using h0
      have hc : 1 ≤ ccgCounterLP.c ⬝ᵥ x' := by
        simpa [ccgCounterLP, dotProduct] using hx'1
      have hsp : -1 ≤ ccgCounterLP.spVal x' :=
        hv0Eval x' ▸ le_csSup (hbdd x') ⟨v0, hv0Mem, rfl⟩
      dsimp only
      rw [MinimaxRegretLP.totalObj_apply]
      linarith
    exact le_antisymm (csInf_le ⟨0, hLB⟩ hMem0) (le_csInf ⟨0, hMem0⟩ hLB)
  refine ⟨hrcr, hbdd, hOpt, v0, hv0Mem, fun M ↦ ?_⟩
  let t : ℝ := max (1 - M) 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have htM : 1 - M ≤ t := le_max_left _ _
  refine ⟨![1], -t - 1, ![3 * t, -2 * t], by simp [ccgCounterLP, Pi.le_def], ?_, ?_, ?_⟩
  · simp [ccgCounterLP, Pi.le_def]
    linarith
  · simp only [v0, subproblemP_subproblemVarOf, subproblemXStar_subproblemVarOf,
      subproblemYStar_subproblemVarOf, ccgCounterLP, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp [ccgCounterLP, dotProduct]
    linarith

/-! ### 2. Last computed iterate `x_k` vs. best incumbent `x_{inc}` in Algorithm `\ref{alg:cg}` -/

/-- Genuine minimax regret LP showing that CG termination guarantees `ε`-optimality of the
incumbent `x (inc T)` attaining `ub T`, rather than the last computed iterate `x T`. -/
def cgCounterLP : MinimaxRegretLP 2 1 1 2 2 2 where
  c := ![0, 0]
  d := ![-1, 1]
  f := ![0, -1]
  h := ![1, -1]
  A := Matrix.of ![![1]]
  B := Matrix.of ![![-1, 0], ![1, 0]]
  C := Matrix.of ![![1], ![1]]
  E := Matrix.of ![![1], ![-1]]
  G := Matrix.of ![![1, 1], ![-1, -1]]

private lemma cgCounterLP_firstStage_iff (x : Fin 2 → ℝ) :
    cgCounterLP.IsFirstStageFeasible x ↔ x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  simp only [MinimaxRegretLP.isFirstStageFeasible_iff, cgCounterLP, Pi.le_def,
    Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
  constructor
  · rintro ⟨⟨h0, h1⟩, hx0, hx1⟩
    exact ⟨by linarith, hx0, hx1⟩
  · rintro ⟨hSum, hx0, hx1⟩
    exact ⟨⟨by linarith, by linarith⟩, hx0, hx1⟩

/-- On `cgCounterLP` (`epigraphOptVal = 0`) with `ε = 0`, there is a valid CG execution sequence
where step `0` is strictly non-terminal (`ub 0 - lb 0 = 1 > 0`) and step `1` satisfies
`ub 1 - lb 1 = 0 ≤ 0`, yet the last computed iterate `x 1 = ![0, 1]` has objective
`totalObj (x 1) = 1 > epigraphOptVal + 0`, while the incumbent `x (inc 1) = x 0` is optimal. -/
theorem erratum_cg_last_iterate_not_eps_optimal_counterexample :
    cgCounterLP.HasRelativelyCompleteRecourse ∧
      (∀ x', cgCounterLP.IsFirstStageFeasible x' →
        BddAbove ((fun w ↦ cgCounterLP.subproblemEval w x') ''
          cgCounterLP.subproblemPolyhedron)) ∧
      cgCounterLP.epigraphOptVal = 0 ∧
      ∃ (x : ℕ → Fin 2 → ℝ) (η : ℕ → ℝ) (v : ℕ → SubproblemVar 2 1 2 1)
        (lb ub : ℕ → ℝ) (inc : ℕ → ℕ),
        IsCGSequence cgCounterLP 0 x η v lb ub inc ∧
          ¬ (ub 0 - lb 0 ≤ 0) ∧
          ub 1 - lb 1 ≤ 0 ∧
          cgCounterLP.totalObj (x 1) = 1 ∧
          cgCounterLP.totalObj (x (inc 1)) = 0 := by
  have hrcr : cgCounterLP.HasRelativelyCompleteRecourse := by
    intro x hx
    rw [cgCounterLP_firstStage_iff] at hx
    refine ⟨![1], ?_⟩
    simp only [MinimaxRegretLP.isSecondStageFeasible_iff, cgCounterLP, Pi.le_def, Pi.add_apply,
      Pi.zero_apply, Fin.forall_fin_two, Fin.forall_fin_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  have hCoords : ∀ u ∈ cgCounterLP.subproblemPolyhedron,
      subproblemPi u 0 + subproblemPi u 1 ≤ subproblemP u 0 ∧
        0 ≤ subproblemPi u 0 ∧ 0 ≤ subproblemPi u 1 ∧
        0 ≤ subproblemP u 0 ∧ subproblemP u 0 ≤ 1 ∧
        1 ≤ subproblemXStar u 0 + subproblemYStar u 0 ∧
        0 ≤ subproblemXStar u 0 ∧ 0 ≤ subproblemXStar u 1 ∧
        0 ≤ subproblemYStar u 0 := by
    intro u hu
    rw [mem_subproblemPolyhedron_iff] at hu
    rcases hu with ⟨⟨hDual, hPi⟩, ⟨hPrice, hP⟩, ⟨hBench, hX, hY⟩⟩
    let pi0 := subproblemPi u 0
    let pi1 := subproblemPi u 1
    let p0 := subproblemP u 0
    let x0 := subproblemXStar u 0
    let y0 := subproblemYStar u 0
    have hDual0 : pi0 + pi1 ≤ p0 := by
      have h0 := hDual 0
      simpa [cgCounterLP, pi0, pi1, p0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hPrice1 : -1 ≤ -p0 := by
      have h1 := hPrice 1
      simpa [cgCounterLP, p0, Matrix.mulVec, dotProduct] using h1
    have hBench1 : 1 ≤ x0 + y0 := by
      have h1 := hBench 1
      simpa [cgCounterLP, x0, y0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    exact ⟨hDual0, hPi 0, hPi 1, hP 0, by linarith, hBench1, hX 0, hX 1, hY 0⟩
  have hEvalUpper : ∀ x', cgCounterLP.IsFirstStageFeasible x' →
      ∀ w ∈ cgCounterLP.subproblemPolyhedron, cgCounterLP.subproblemEval w x' ≤ 1 - x' 0 := by
    intro x' hx' w hw
    rw [cgCounterLP_firstStage_iff] at hx'
    obtain ⟨hDual, hpi0, hpi1, hp0, hp0Le, _, _, _, hy0⟩ := hCoords w hw
    let pi0 := subproblemPi w 0
    let pi1 := subproblemPi w 1
    let p0 := subproblemP w 0
    let y0 := subproblemYStar w 0
    change pi0 + pi1 ≤ p0 at hDual
    change 0 ≤ pi0 at hpi0
    change 0 ≤ pi1 at hpi1
    change 0 ≤ p0 at hp0
    change p0 ≤ 1 at hp0Le
    change 0 ≤ y0 at hy0
    have hEval : cgCounterLP.subproblemEval w x' =
        (-1 + x' 0) * pi0 + (1 - x' 0) * pi1 - p0 * y0 := by
      rw [MinimaxRegretLP.subproblemEval_apply]
      simp only [cgCounterLP, pi0, pi1, p0, y0, dotProduct, Pi.sub_apply, Matrix.mulVec,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hEval]
    nlinarith
  have hbdd : ∀ x', cgCounterLP.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ cgCounterLP.subproblemEval w x') ''
        cgCounterLP.subproblemPolyhedron) :=
    fun x' hx' ↦ ⟨1 - x' 0, by rintro _ ⟨w, hw, rfl⟩; exact hEvalUpper x' hx' w hw⟩
  let w0 : SubproblemVar 2 1 2 1 := subproblemVarOf ![0, 0] ![1] ![1, 0] ![1]
  let w1 : SubproblemVar 2 1 2 1 := subproblemVarOf ![0, 0] ![1] ![1, 0] ![0]
  let w2 : SubproblemVar 2 1 2 1 := subproblemVarOf ![0, 1] ![1] ![1, 0] ![0]
  have hw0Mem : w0 ∈ cgCounterLP.subproblemPolyhedron := by
    rw [mem_subproblemPolyhedron_iff]
    simp [w0, cgCounterLP, Pi.le_def, Fin.forall_fin_two]
  have hw1Mem : w1 ∈ cgCounterLP.subproblemPolyhedron := by
    rw [mem_subproblemPolyhedron_iff]
    simp [w1, cgCounterLP, Pi.le_def, Fin.forall_fin_two]
  have hw2Mem : w2 ∈ cgCounterLP.subproblemPolyhedron := by
    rw [mem_subproblemPolyhedron_iff]
    simp [w2, cgCounterLP, Pi.le_def, Fin.forall_fin_two]
  have hw1Ext : w1 ∈ Set.extremePoints ℝ cgCounterLP.subproblemPolyhedron := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hw1Mem, fun u hu w hw ⟨a, b, ha, hb, hab, hEq⟩ ↦ ?_⟩
    obtain ⟨_, upi0, upi1, _, up0Le, uBench, _, ux1, uy0⟩ := hCoords u hu
    obtain ⟨_, wpi0, wpi1, _, wp0Le, wBench, _, wx1, wy0⟩ := hCoords w hw
    have hcoord : ∀ r, a * u r + b * w r = w1 r := fun r ↦ by
      have hr := congrFun hEq r
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hr
    have hc_pi0 : a * subproblemPi u 0 + b * subproblemPi w 0 = 0 := hcoord (.inl (.inl 0))
    have hc_pi1 : a * subproblemPi u 1 + b * subproblemPi w 1 = 0 := hcoord (.inl (.inl 1))
    have hc_p0 : a * subproblemP u 0 + b * subproblemP w 0 = 1 := hcoord (.inl (.inr 0))
    have hc_x0 : a * subproblemXStar u 0 + b * subproblemXStar w 0 = 1 := hcoord (.inr (.inl 0))
    have hc_x1 : a * subproblemXStar u 1 + b * subproblemXStar w 1 = 0 := hcoord (.inr (.inl 1))
    have hc_y0 : a * subproblemYStar u 0 + b * subproblemYStar w 0 = 0 := hcoord (.inr (.inr 0))
    have epi0 : subproblemPi u 0 = 0 := by nlinarith only [ha, hb, upi0, wpi0, hc_pi0]
    have epi1 : subproblemPi u 1 = 0 := by nlinarith only [ha, hb, upi1, wpi1, hc_pi1]
    have ep0 : subproblemP u 0 = 1 := by nlinarith only [ha, hb, hab, up0Le, wp0Le, hc_p0]
    have ey0 : subproblemYStar u 0 = 0 := by nlinarith only [ha, hb, uy0, wy0, hc_y0]
    have ex0 : subproblemXStar u 0 = 1 := by
      nlinarith only [ha, hb, hab, uBench, wBench, uy0, wy0, hc_y0, hc_x0]
    have ex1 : subproblemXStar u 1 = 0 := by nlinarith only [ha, hb, ux1, wx1, hc_x1]
    ext r
    rcases r with (i | j) | (i | j)
    · fin_cases i <;> [exact epi0; exact epi1]
    · fin_cases j; exact ep0
    · fin_cases i <;> [exact ex0; exact ex1]
    · fin_cases j; exact ey0
  have hw2Ext : w2 ∈ Set.extremePoints ℝ cgCounterLP.subproblemPolyhedron := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hw2Mem, fun u hu w hw ⟨a, b, ha, hb, hab, hEq⟩ ↦ ?_⟩
    obtain ⟨uDual, upi0, _, _, up0Le, uBench, _, ux1, uy0⟩ := hCoords u hu
    obtain ⟨wDual, wpi0, _, _, wp0Le, wBench, _, wx1, wy0⟩ := hCoords w hw
    have hcoord : ∀ r, a * u r + b * w r = w2 r := fun r ↦ by
      have hr := congrFun hEq r
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hr
    have hc_pi0 : a * subproblemPi u 0 + b * subproblemPi w 0 = 0 := hcoord (.inl (.inl 0))
    have hc_pi1 : a * subproblemPi u 1 + b * subproblemPi w 1 = 1 := hcoord (.inl (.inl 1))
    have hc_p0 : a * subproblemP u 0 + b * subproblemP w 0 = 1 := hcoord (.inl (.inr 0))
    have hc_x0 : a * subproblemXStar u 0 + b * subproblemXStar w 0 = 1 := hcoord (.inr (.inl 0))
    have hc_x1 : a * subproblemXStar u 1 + b * subproblemXStar w 1 = 0 := hcoord (.inr (.inl 1))
    have hc_y0 : a * subproblemYStar u 0 + b * subproblemYStar w 0 = 0 := hcoord (.inr (.inr 0))
    have epi0 : subproblemPi u 0 = 0 := by nlinarith only [ha, hb, upi0, wpi0, hc_pi0]
    have ep0 : subproblemP u 0 = 1 := by nlinarith only [ha, hb, hab, up0Le, wp0Le, hc_p0]
    have epi1 : subproblemPi u 1 = 1 := by
      nlinarith only [ha, hb, hab, uDual, wDual, upi0, wpi0, up0Le, wp0Le, hc_pi0, hc_p0, hc_pi1]
    have ey0 : subproblemYStar u 0 = 0 := by nlinarith only [ha, hb, uy0, wy0, hc_y0]
    have ex0 : subproblemXStar u 0 = 1 := by
      nlinarith only [ha, hb, hab, uBench, wBench, uy0, wy0, hc_y0, hc_x0]
    have ex1 : subproblemXStar u 1 = 0 := by nlinarith only [ha, hb, ux1, wx1, hc_x1]
    ext r
    rcases r with (i | j) | (i | j)
    · fin_cases i <;> [exact epi0; exact epi1]
    · fin_cases j; exact ep0
    · fin_cases i <;> [exact ex0; exact ex1]
    · fin_cases j; exact ey0
  have hw0Eval : ∀ x', cgCounterLP.subproblemEval w0 x' = -1 := fun x' ↦ by
    dsimp only [w0]
    rw [subproblemEval_subproblemVarOf]
    simp [cgCounterLP, Matrix.mulVec, dotProduct]
  have hw1Eval : ∀ x', cgCounterLP.subproblemEval w1 x' = 0 := fun x' ↦ by
    dsimp only [w1]
    rw [subproblemEval_subproblemVarOf]
    simp [cgCounterLP, Matrix.mulVec, dotProduct]
  have hw2Eval : ∀ x', cgCounterLP.subproblemEval w2 x' = 1 - x' 0 := fun x' ↦ by
    dsimp only [w2]
    rw [subproblemEval_subproblemVarOf]
    simp [cgCounterLP, Matrix.mulVec, dotProduct]
  have hTotEq : ∀ x', cgCounterLP.IsFirstStageFeasible x' → cgCounterLP.totalObj x' = 1 - x' 0 := by
    intro x' hx'
    have hSp : cgCounterLP.spVal x' = 1 - x' 0 := by
      rw [← hw2Eval x']
      exact (show IsGreatest ((fun w ↦ cgCounterLP.subproblemEval w x') ''
          cgCounterLP.subproblemPolyhedron) (cgCounterLP.subproblemEval w2 x') from
        ⟨⟨w2, hw2Mem, rfl⟩,
          fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ (hw2Eval x').symm ▸ hEvalUpper x' hx' w hw⟩).csSup_eq
    rw [MinimaxRegretLP.totalObj_apply, hSp]
    simp [cgCounterLP, dotProduct]
  have hOpt : cgCounterLP.epigraphOptVal = 0 := by
    rw [MinimaxRegretLP.epigraphOptVal_def]
    have hx0Feas : cgCounterLP.IsFirstStageFeasible ![1, 0] :=
      (cgCounterLP_firstStage_iff ![1, 0]).mpr (by norm_num)
    have hTot0 : cgCounterLP.totalObj ![1, 0] = 0 := by
      rw [hTotEq ![1, 0] hx0Feas]
      norm_num
    have hMem0 : (0 : ℝ) ∈ (cgCounterLP.totalObj ·) ''
        {x' | cgCounterLP.IsFirstStageFeasible x'} :=
      ⟨![1, 0], hx0Feas, hTot0⟩
    have hLB : ∀ z ∈ (cgCounterLP.totalObj ·) ''
        {x' | cgCounterLP.IsFirstStageFeasible x'}, (0 : ℝ) ≤ z := by
      rintro _ ⟨x', hx', rfl⟩
      dsimp only
      rw [hTotEq x' hx']
      obtain ⟨_, _, hx1⟩ := (cgCounterLP_firstStage_iff x').mp hx'
      linarith
    exact le_antisymm (csInf_le ⟨0, hLB⟩ hMem0) (le_csInf ⟨0, hMem0⟩ hLB)
  let x : ℕ → Fin 2 → ℝ := fun t ↦ match t with
    | 0 => ![1, 0]
    | 1 => ![0, 1]
    | _ + 2 => ![1, 0]
  let η : ℕ → ℝ := fun t ↦ match t with | 0 => -1 | _ + 1 => 0
  let v : ℕ → SubproblemVar 2 1 2 1 := fun t ↦ match t with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | _ + 3 => w1
  let lb : ℕ → ℝ := fun t ↦ match t with | 0 => -1 | _ + 1 => 0
  let ub : ℕ → ℝ := fun _ ↦ 0
  let inc : ℕ → ℕ := fun _ ↦ 0
  have hxFeas : ∀ t, cgCounterLP.IsFirstStageFeasible (x t) := by
    intro t
    rcases t with _ | _ | m <;> rw [cgCounterLP_firstStage_iff] <;> norm_num [x]
  have hTot0 : cgCounterLP.totalObj (x 0) = 0 := by
    rw [hTotEq (x 0) (hxFeas 0)]
    norm_num [x]
  have hTot1 : cgCounterLP.totalObj (x 1) = 1 := by
    rw [hTotEq (x 1) (hxFeas 1)]
    norm_num [x]
  have hTotGe2 : ∀ m, cgCounterLP.totalObj (x (m + 2)) = 0 := by
    intro m
    rw [hTotEq (x (m + 2)) (hxFeas (m + 2))]
    norm_num [x]
  have hCG : IsCGSequence cgCounterLP 0 x η v lb ub inc := by
    refine ⟨le_rfl, hw0Mem, ?_, ?_, ?_, ?_, ?_, fun _ ↦ Nat.zero_le _,
      fun _ ↦ hTot0.symm, ?_⟩
    · intro t
      rcases t with _ | _ | k
      · refine ⟨⟨hxFeas 0, ?_⟩, ?_⟩
        · rintro w ⟨l, hl, rfl⟩
          rw [Nat.eq_zero_of_le_zero hl]
          exact le_of_eq (hw0Eval _)
        · rintro x' η' ⟨_, hCuts⟩
          have hCut0 := hCuts w0 ⟨0, le_rfl, rfl⟩
          rw [hw0Eval] at hCut0
          simp [x, η, cgCounterLP, dotProduct, hCut0]
      · refine ⟨⟨hxFeas 1, ?_⟩, ?_⟩
        · rintro w ⟨l, hl, rfl⟩
          rcases l with _ | m
          · exact le_trans (le_of_eq (hw0Eval _)) (by norm_num [η])
          · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hl)
            exact le_of_eq (hw1Eval _)
        · rintro x' η' ⟨_, hCuts⟩
          have hCut1 := hCuts w1 ⟨1, le_rfl, rfl⟩
          rw [hw1Eval] at hCut1
          simp [x, η, cgCounterLP, dotProduct, hCut1]
      · refine ⟨⟨hxFeas (k + 2), ?_⟩, ?_⟩
        · rintro w ⟨l, _, rfl⟩
          rcases l with _ | _ | _ | m
          · exact le_trans (le_of_eq (hw0Eval _)) (by norm_num [η])
          · exact le_of_eq (hw1Eval _)
          · exact le_trans (le_of_eq (hw2Eval _)) (by norm_num [x, η])
          · exact le_of_eq (hw1Eval _)
        · rintro x' η' ⟨_, hCuts⟩
          have hCut1 := hCuts w1 ⟨1, Nat.succ_le_succ (Nat.zero_le (k + 1)), rfl⟩
          rw [hw1Eval] at hCut1
          simp [x, η, cgCounterLP, dotProduct, hCut1]
    · intro t
      rcases t with _ | _ | m
      · exact hw1Ext
      · exact hw2Ext
      · exact hw1Ext
    · intro t
      rcases t with _ | _ | m
      · intro w hw
        dsimp only
        rw [hw1Eval]
        have hEq0 : (1 - (x 0) 0 : ℝ) = 0 := by norm_num [x]
        exact hEq0 ▸ hEvalUpper (x 0) (hxFeas 0) w hw
      · intro w hw
        dsimp only
        rw [hw2Eval]
        exact hEvalUpper (x 1) (hxFeas 1) w hw
      · intro w hw
        dsimp only
        rw [hw1Eval]
        have hEqm : (1 - (x (m + 2)) 0 : ℝ) = 0 := by norm_num [x]
        exact hEqm ▸ hEvalUpper (x (m + 2)) (hxFeas (m + 2)) w hw
    · intro t
      rcases t with _ | _ | m <;> simp [x, η, lb, cgCounterLP, dotProduct]
    · intro t
      rw [hOpt]
      rcases t with _ | _ | m <;> norm_num [lb]
    · intro t
      rcases t with _ | _ | m
      · exact le_of_eq hTot0.symm
      · exact le_trans (by norm_num [ub]) (le_of_eq hTot1.symm)
      · exact le_of_eq (hTotGe2 m).symm
  exact ⟨hrcr, hbdd, hOpt, x, η, v, lb, ub, inc, hCG, by norm_num [ub, lb],
    by norm_num [ub, lb], hTot1, hTot0⟩

/-! ### 3. Extraneous benchmark carbon constraint `co_2(d*, s*) ≤ c` in display `\eqref{Palphac}` -/

/-- Two-stage energy supply design problem demonstrating that including the benchmark carbon
constraint `co_2(d*, s*) ≤ c` directly inside `\eqref{Palphac}` collapses the optimal regret
value from `3 / 4` (`optRegretVal`) to `0` (`optCarbonRegretVal`). -/
def regretBenchmarkProblem : TwoStageEnergyProblem 1 1 2 1 where
  A := Matrix.of ![![0]]
  B := Matrix.of ![![-1, -1]]
  rhs := ![-1]
  costs p d s := p 0 * (d 0 + s 0)
  co2Inv d := d 0
  co2Op _d s := 2 * s 1
  uncertSet α := {p : Fin 1 → ℝ | 1 - α ≤ p 0 ∧ p 0 ≤ 1 + α}

private lemma regretBenchmarkProblem_pair_iff (d : Fin 1 → ℝ) (s : Fin 2 → ℝ) :
    IsPairFeasible regretBenchmarkProblem d s ↔
      1 ≤ s 0 + s 1 ∧ 0 ≤ d 0 ∧ 0 ≤ s 0 ∧ 0 ≤ s 1 := by
  simp only [isPairFeasible_iff, regretBenchmarkProblem, Pi.le_def, Fin.forall_fin_one,
    Fin.forall_fin_two, Pi.add_apply, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply]
  constructor
  · rintro ⟨h1, hd0, hs0, hs1⟩
    exact ⟨by linarith, hd0, hs0, hs1⟩
  · rintro ⟨h1, hd0, hs0, hs1⟩
    exact ⟨by linarith, hd0, ⟨hs0, hs1⟩⟩

private lemma regretBenchmarkProblem_carbon_iff (c : ℝ) (d : Fin 1 → ℝ) (s : Fin 2 → ℝ) :
    IsCarbonFeasible regretBenchmarkProblem c d s ↔
      1 ≤ s 0 + s 1 ∧ 0 ≤ d 0 ∧ 0 ≤ s 0 ∧ 0 ≤ s 1 ∧ d 0 + 2 * s 1 ≤ c := by
  rw [isCarbonFeasible_iff, regretBenchmarkProblem_pair_iff]
  simp only [co2_apply, regretBenchmarkProblem]
  tauto

private lemma regretBenchmarkProblem_minCost {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    minCost regretBenchmarkProblem p = 0 := by
  rw [minCost_def]
  have hMem : (0 : ℝ) ∈ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      regretBenchmarkProblem.costs p z.1 z.2) ''
      {z | IsPairFeasible regretBenchmarkProblem z.1 z.2} := by
    refine ⟨(![0], ![0, 1]), (regretBenchmarkProblem_pair_iff ![0] ![0, 1]).mpr ?_, ?_⟩
    · norm_num
    · simp [regretBenchmarkProblem]
  have hLB : ∀ y ∈ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      regretBenchmarkProblem.costs p z.1 z.2) ''
      {z | IsPairFeasible regretBenchmarkProblem z.1 z.2}, (0 : ℝ) ≤ y := by
    rintro _ ⟨⟨d, s⟩, hz, rfl⟩
    obtain ⟨_, hd0, hs0, _⟩ := (regretBenchmarkProblem_pair_iff d s).mp hz
    change 0 ≤ p 0 * (d 0 + s 0)
    positivity
  exact le_antisymm (csInf_le ⟨0, hLB⟩ hMem) (le_csInf ⟨0, hMem⟩ hLB)

private lemma regretBenchmarkProblem_minCostCarbon {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    minCostCarbon regretBenchmarkProblem 1 p = p 0 / 2 := by
  rw [minCostCarbon_def]
  have hMem : p 0 / 2 ∈ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      regretBenchmarkProblem.costs p z.1 z.2) ''
      {z | IsCarbonFeasible regretBenchmarkProblem 1 z.1 z.2} := by
    refine ⟨(![0], ![1 / 2, 1 / 2]),
      (regretBenchmarkProblem_carbon_iff 1 ![0] ![1 / 2, 1 / 2]).mpr ?_, ?_⟩
    · norm_num
    · simp [regretBenchmarkProblem]; ring
  have hLB : ∀ y ∈ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      regretBenchmarkProblem.costs p z.1 z.2) ''
      {z | IsCarbonFeasible regretBenchmarkProblem 1 z.1 z.2}, p 0 / 2 ≤ y := by
    rintro _ ⟨⟨d, s⟩, hz, rfl⟩
    obtain ⟨hSum, hd0, hs0, _, hCo2⟩ := (regretBenchmarkProblem_carbon_iff 1 d s).mp hz
    have hHalf : (1 / 2 : ℝ) ≤ d 0 + s 0 := by linarith
    change p 0 / 2 ≤ p 0 * (d 0 + s 0)
    nlinarith
  exact le_antisymm (csInf_le ⟨p 0 / 2, hLB⟩ hMem) (le_csInf ⟨p 0 / 2, hMem⟩ hLB)

/-- On `regretBenchmarkProblem` (`c = 1 > 0`, `α = 1 / 2`), relatively complete recourse holds,
the unconstrained-benchmark `\varepsilon`-constraint problem `$P(1 / 2, 1)` has optimal value
`optRegretVal = 3 / 4`, whereas adding the benchmark carbon constraint `co_2(d*, s*) ≤ c` from
display `\eqref{Palphac}` changes the optimal value to `optCarbonRegretVal = 0 < 3 / 4`. -/
theorem erratum_constraint_maro_benchmark_leakage_counterexample :
    HasRelativelyCompleteRecourse regretBenchmarkProblem 1 ∧
      optRegretVal regretBenchmarkProblem (1 / 2) 1 = 3 / 4 ∧
      optCarbonRegretVal regretBenchmarkProblem (1 / 2) 1 = 0 ∧
      optCarbonRegretVal regretBenchmarkProblem (1 / 2) 1 <
        optRegretVal regretBenchmarkProblem (1 / 2) 1 := by
  have hrcr : HasRelativelyCompleteRecourse regretBenchmarkProblem 1 := by
    intro d hd
    refine ⟨![1, 0], (regretBenchmarkProblem_carbon_iff 1 d ![1, 0]).mpr ?_⟩
    exact ⟨by norm_num, hd.1 0, by norm_num, le_rfl, by simpa [regretBenchmarkProblem] using hd.2⟩
  have hSecRegret : ∀ {d : Fin 1 → ℝ}, IsFirstStageCarbonFeasible regretBenchmarkProblem 1 d →
      ∀ {p : Fin 1 → ℝ}, 0 ≤ p 0 →
        secondStageRegret regretBenchmarkProblem 1 p d = p 0 * ((1 + 3 * d 0) / 2) := by
    intro d hd p hp
    have hd0 : 0 ≤ d 0 := hd.1 0
    have hd1 : d 0 ≤ 1 := hd.2
    let sStar : Fin 2 → ℝ := ![(1 + d 0) / 2, (1 - d 0) / 2]
    have hsStarFeas : IsCarbonFeasible regretBenchmarkProblem 1 d sStar :=
      (regretBenchmarkProblem_carbon_iff 1 d sStar).mpr
        ⟨by simp only [sStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            linarith,
         hd0,
         by simp only [sStar, Matrix.cons_val_zero]; linarith,
         by simp only [sStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith,
         by simp only [sStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith⟩
    have hsStarCost : costRegret regretBenchmarkProblem p d sStar = p 0 * ((1 + 3 * d 0) / 2) := by
      rw [costRegret_def, regretBenchmarkProblem_minCost hp, sub_zero]
      simp only [regretBenchmarkProblem, sStar, Matrix.cons_val_zero]
      ring
    rw [secondStageRegret_def]
    have hMem : p 0 * ((1 + 3 * d 0) / 2) ∈ (costRegret regretBenchmarkProblem p d ·) ''
        {s | IsCarbonFeasible regretBenchmarkProblem 1 d s} :=
      ⟨sStar, hsStarFeas, hsStarCost⟩
    have hLB : ∀ y ∈ (costRegret regretBenchmarkProblem p d ·) ''
        {s | IsCarbonFeasible regretBenchmarkProblem 1 d s},
        p 0 * ((1 + 3 * d 0) / 2) ≤ y := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hSum, _, _, _, hCo2⟩ := (regretBenchmarkProblem_carbon_iff 1 d s).mp hs
      have hHalf : (1 + 3 * d 0) / 2 ≤ d 0 + s 0 := by linarith
      dsimp only
      rw [costRegret_def, regretBenchmarkProblem_minCost hp, sub_zero]
      change p 0 * ((1 + 3 * d 0) / 2) ≤ p 0 * (d 0 + s 0)
      exact mul_le_mul_of_nonneg_left hHalf hp
    exact le_antisymm (csInf_le ⟨p 0 * ((1 + 3 * d 0) / 2), hLB⟩ hMem)
      (le_csInf ⟨p 0 * ((1 + 3 * d 0) / 2), hMem⟩ hLB)
  have hWorstRegret : ∀ {d : Fin 1 → ℝ}, IsFirstStageCarbonFeasible regretBenchmarkProblem 1 d →
      worstCaseRegret regretBenchmarkProblem (1 / 2) 1 d = 3 * ((1 + 3 * d 0) / 4) := by
    intro d hd
    have hd0 : 0 ≤ d 0 := hd.1 0
    rw [worstCaseRegret_def]
    have hpMem : ![3 / 2] ∈ regretBenchmarkProblem.uncertSet (1 / 2) := by
      change 1 - (1 / 2 : ℝ) ≤ (![3 / 2] : Fin 1 → ℝ) 0 ∧
        (![3 / 2] : Fin 1 → ℝ) 0 ≤ 1 + (1 / 2 : ℝ)
      norm_num
    have hValMem : 3 * ((1 + 3 * d 0) / 4) ∈
        (fun p ↦ secondStageRegret regretBenchmarkProblem 1 p d) ''
          regretBenchmarkProblem.uncertSet (1 / 2) := by
      refine ⟨![3 / 2], hpMem, ?_⟩
      dsimp only
      rw [hSecRegret hd (by norm_num)]
      simp only [Matrix.cons_val_zero]
      ring
    have hUB : ∀ y ∈ (fun p ↦ secondStageRegret regretBenchmarkProblem 1 p d) ''
        regretBenchmarkProblem.uncertSet (1 / 2), y ≤ 3 * ((1 + 3 * d 0) / 4) := by
      rintro _ ⟨p, hp, rfl⟩
      have hp' : 1 - (1 / 2 : ℝ) ≤ p 0 ∧ p 0 ≤ 1 + (1 / 2 : ℝ) := hp
      dsimp only
      rw [hSecRegret hd (by linarith)]
      nlinarith
    exact le_antisymm (csSup_le ⟨_, hValMem⟩ hUB) (le_csSup ⟨_, hUB⟩ hValMem)
  have hOpt : optRegretVal regretBenchmarkProblem (1 / 2) 1 = 3 / 4 := by
    rw [optRegretVal_def]
    have hdMem : IsFirstStageCarbonFeasible regretBenchmarkProblem 1 ![0] :=
      ⟨fun i ↦ by fin_cases i; norm_num, by simp [regretBenchmarkProblem]⟩
    have hMem : (3 / 4 : ℝ) ∈ (worstCaseRegret regretBenchmarkProblem (1 / 2) 1 ·) ''
        {d | IsFirstStageCarbonFeasible regretBenchmarkProblem 1 d} := by
      refine ⟨![0], hdMem, ?_⟩
      dsimp only
      rw [hWorstRegret hdMem]
      norm_num
    have hLB : ∀ z ∈ (worstCaseRegret regretBenchmarkProblem (1 / 2) 1 ·) ''
        {d | IsFirstStageCarbonFeasible regretBenchmarkProblem 1 d}, (3 / 4 : ℝ) ≤ z := by
      rintro _ ⟨d, hd, rfl⟩
      dsimp only
      rw [hWorstRegret hd]
      have hd0 : 0 ≤ d 0 := hd.1 0
      linarith
    exact le_antisymm (csInf_le ⟨3 / 4, hLB⟩ hMem) (le_csInf ⟨3 / 4, hMem⟩ hLB)
  have hOptCarbon : optCarbonRegretVal regretBenchmarkProblem (1 / 2) 1 = 0 := by
    rw [optCarbonRegretVal_def]
    have hd0 : IsFirstStageCarbonFeasible regretBenchmarkProblem 1 ![0] :=
      ⟨fun i ↦ by fin_cases i; norm_num, by simp [regretBenchmarkProblem]⟩
    have hWorst0 : worstCaseCarbonRegret regretBenchmarkProblem (1 / 2) 1 ![0] = 0 := by
      rw [worstCaseCarbonRegret_def]
      have hSub0 : ∀ p ∈ regretBenchmarkProblem.uncertSet (1 / 2),
          secondStageCarbonRegret regretBenchmarkProblem 1 p ![0] = 0 := by
        intro p hp
        have hp' : 1 - (1 / 2 : ℝ) ≤ p 0 ∧ p 0 ≤ 1 + (1 / 2 : ℝ) := hp
        have hpPos : 0 ≤ p 0 := by linarith
        rw [secondStageCarbonRegret_def]
        have hsMem : (0 : ℝ) ∈ (carbonConstrainedRegret regretBenchmarkProblem 1 p ![0] ·) ''
            {s | IsCarbonFeasible regretBenchmarkProblem 1 ![0] s} := by
          refine ⟨![1 / 2, 1 / 2],
            (regretBenchmarkProblem_carbon_iff 1 ![0] ![1 / 2, 1 / 2]).mpr (by norm_num), ?_⟩
          change p 0 * ((![0] : Fin 1 → ℝ) 0 + (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0) -
            minCostCarbon regretBenchmarkProblem 1 p = 0
          rw [regretBenchmarkProblem_minCostCarbon hpPos]
          norm_num
          ring
        have hsLB : ∀ y ∈ (carbonConstrainedRegret regretBenchmarkProblem 1 p ![0] ·) ''
            {s | IsCarbonFeasible regretBenchmarkProblem 1 ![0] s}, (0 : ℝ) ≤ y := by
          rintro _ ⟨s, hs, rfl⟩
          exact carbonConstrainedRegret_nonneg hs
            ⟨p 0 / 2, fun _ ⟨⟨d', s'⟩, hz, hEq⟩ ↦ hEq ▸ by
              obtain ⟨_, _, _, _, _⟩ := (regretBenchmarkProblem_carbon_iff 1 d' s').mp hz
              change p 0 / 2 ≤ p 0 * (d' 0 + s' 0)
              nlinarith⟩
        exact le_antisymm (csInf_le ⟨0, hsLB⟩ hsMem) (le_csInf ⟨0, hsMem⟩ hsLB)
      have hp1Mem : ![1] ∈ regretBenchmarkProblem.uncertSet (1 / 2) := by
        change 1 - (1 / 2 : ℝ) ≤ (![1] : Fin 1 → ℝ) 0 ∧ (![1] : Fin 1 → ℝ) 0 ≤ 1 + (1 / 2 : ℝ)
        norm_num
      have hImg : (fun p ↦ secondStageCarbonRegret regretBenchmarkProblem 1 p ![0]) ''
          regretBenchmarkProblem.uncertSet (1 / 2) = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨by rintro ⟨p, hp, rfl⟩; exact hSub0 p hp,
          fun h ↦ ⟨![1], hp1Mem, by rw [h, hSub0 ![1] hp1Mem]⟩⟩
      rw [hImg, csSup_singleton]
    have hMem0 : (0 : ℝ) ∈ (worstCaseCarbonRegret regretBenchmarkProblem (1 / 2) 1 ·) ''
        {d | IsFirstStageCarbonFeasible regretBenchmarkProblem 1 d} :=
      ⟨![0], hd0, hWorst0⟩
    have hp1Mem : ![1] ∈ regretBenchmarkProblem.uncertSet (1 / 2) := by
      change 1 - (1 / 2 : ℝ) ≤ (![1] : Fin 1 → ℝ) 0 ∧ (![1] : Fin 1 → ℝ) 0 ≤ 1 + (1 / 2 : ℝ)
      norm_num
    have hLB0 : ∀ z ∈ (worstCaseCarbonRegret regretBenchmarkProblem (1 / 2) 1 ·) ''
        {d | IsFirstStageCarbonFeasible regretBenchmarkProblem 1 d}, (0 : ℝ) ≤ z := by
      rintro _ ⟨d, hd, rfl⟩
      dsimp only
      rw [worstCaseCarbonRegret_def]
      refine le_csSup_of_le ⟨9 / 4, ?_⟩ ⟨![1], hp1Mem, rfl⟩ ?_
      · rintro _ ⟨p, hp, rfl⟩
        have hp' : 1 - (1 / 2 : ℝ) ≤ p 0 ∧ p 0 ≤ 1 + (1 / 2 : ℝ) := hp
        have hpPos : 0 ≤ p 0 := by linarith
        refine le_trans (csInf_le ⟨0, fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸
          carbonConstrainedRegret_nonneg hs ⟨p 0 / 2, fun _ ⟨⟨d', s'⟩, hz, hE⟩ ↦ hE ▸ by
            obtain ⟨_, _, _, _, _⟩ := (regretBenchmarkProblem_carbon_iff 1 d' s').mp hz
            change p 0 / 2 ≤ p 0 * (d' 0 + s' 0); nlinarith⟩⟩
          ⟨![1, 0], (regretBenchmarkProblem_carbon_iff 1 d ![1, 0]).mpr
            ⟨by norm_num, hd.1 0, by norm_num, le_rfl,
              by simpa [regretBenchmarkProblem] using hd.2⟩, rfl⟩) ?_
        change p 0 * (d 0 + (![1, 0] : Fin 2 → ℝ) 0) -
          minCostCarbon regretBenchmarkProblem 1 p ≤ 9 / 4
        rw [regretBenchmarkProblem_minCostCarbon hpPos]
        have hd1 : d 0 ≤ 1 := hd.2
        norm_num
        nlinarith
      · refine le_csInf ⟨_, ⟨![1, 0], (regretBenchmarkProblem_carbon_iff 1 d ![1, 0]).mpr
          ⟨by norm_num, hd.1 0, by norm_num, le_rfl,
            by simpa [regretBenchmarkProblem] using hd.2⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        exact carbonConstrainedRegret_nonneg hs ⟨1 / 2, fun _ ⟨⟨d', s'⟩, hz, hE⟩ ↦ hE ▸ by
          obtain ⟨_, _, _, _, _⟩ := (regretBenchmarkProblem_carbon_iff 1 d' s').mp hz
          change (1 : ℝ) / 2 ≤ (1 : ℝ) * (d' 0 + s' 0)
          nlinarith⟩
    exact le_antisymm (csInf_le ⟨0, hLB0⟩ hMem0) (le_csInf ⟨0, hMem0⟩ hLB0)
  exact ⟨hrcr, hOpt, hOptCarbon, by rw [hOpt, hOptCarbon]; norm_num⟩

end Papers.arxiv_2407_17833
