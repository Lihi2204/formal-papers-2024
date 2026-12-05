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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coupled Two-Stage Minimax Regret LP Instance and Multi-Step Convergence

Constructs an explicit non-diagonal `2 × 2` two-stage minimax regret linear program
`coupledMinimaxRegretLP` and verifies its joint non-vacuity and multi-step Column Generation (CG)
and Column-and-Constraint Generation (C&CG) convergence under standard Lean axioms:

- `coupledMinimaxRegretLP`: explicit `2 × 2` minimax regret LP with non-diagonal matrices
  `A, B, C, E, G`, relatively complete recourse (`coupledMinimaxRegretLP_relCompleteRecourse`),
  bounded subproblem objective (`coupledMinimaxRegretLP_bddAbove`), nonempty subproblem polyhedron
  blocks, and global epigraph optimal value `57 / 2` (`coupledMinimaxRegretLP_epigraphOptVal`).
- `exists_coupled_cg_and_ccg_sequences`: explicit multi-step `IsCGSequence` and `IsCCGSequence`
  execution traces (`ε = 0`) that are strictly non-terminal at iteration `0`
  (`ub 0 - lb 0 = 37 / 2 > 0`) and terminate at iteration `1` at the unique optimal first-stage
  decision `![3 / 2, 3 / 2]`.

## Main declarations

- `coupledMinimaxRegretLP`, `coupledMinimaxRegretLP_relCompleteRecourse`,
  `coupledMinimaxRegretLP_bddAbove`, `coupledMinimaxRegretLP_epigraphOptVal`,
  `exists_coupled_cg_and_ccg_sequences`.

## Source correspondence

Instantiates the two-stage minimax regret formulation `\eqref{primal}` / `\eqref{dualized}` and
Algorithm `\ref{alg:cg}` (`IsCGSequence` and `IsCCGSequence`, Theorem `\ref{dualconv}` and
Remark `\ref{primalcon}`) from Section 3.2 and Appendix B of
`paper.tex` on a concrete coupled instance.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2407_17833

/-- Coupled `2 × 2` minimax regret LP with non-diagonal matrices `A, B, C, E, G`. -/
def coupledMinimaxRegretLP : MinimaxRegretLP 2 2 2 2 2 2 where
  c := ![10, 10]
  d := ![3, 3]
  f := ![1, -2]
  h := ![3, 0]
  A := Matrix.of ![![5, 1], ![1, 5]]
  B := Matrix.of ![![2, 1], ![1, 2]]
  C := Matrix.of ![![2, 1], ![1, 2]]
  E := Matrix.of ![![1, 2], ![-1, -1]]
  G := Matrix.of ![![1, 1], ![1, 0]]

private lemma coupledMinimaxRegretLP_firstStage_iff (x : Fin 2 → ℝ) :
    coupledMinimaxRegretLP.IsFirstStageFeasible x ↔ 3 ≤ x 0 + x 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  simp only [MinimaxRegretLP.isFirstStageFeasible_iff, coupledMinimaxRegretLP, Pi.le_def,
    Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
  constructor
  · rintro ⟨⟨h0, _⟩, hx0, hx1⟩
    exact ⟨by linarith, hx0, hx1⟩
  · rintro ⟨h0, hx0, hx1⟩
    exact ⟨⟨by linarith, by linarith⟩, hx0, hx1⟩

private lemma coupledMinimaxRegretLP_subproblem_coords {v : SubproblemVar 2 2 2 2}
    (hv : v ∈ coupledMinimaxRegretLP.subproblemPolyhedron) :
    2 * subproblemPi v 0 + subproblemPi v 1 ≤
        5 * subproblemP v 0 + subproblemP v 1 ∧
      subproblemPi v 0 + 2 * subproblemPi v 1 ≤
        subproblemP v 0 + 5 * subproblemP v 1 ∧
      0 ≤ subproblemPi v 0 ∧ 0 ≤ subproblemPi v 1 ∧
      1 ≤ subproblemP v 0 + 2 * subproblemP v 1 ∧
      subproblemP v 0 + subproblemP v 1 ≤ 2 ∧
      0 ≤ subproblemP v 0 ∧ 0 ≤ subproblemP v 1 ∧
      3 ≤ 2 * subproblemXStar v 0 + subproblemXStar v 1 +
        2 * subproblemYStar v 0 + subproblemYStar v 1 ∧
      3 ≤ subproblemXStar v 0 + 2 * subproblemXStar v 1 +
        subproblemYStar v 0 + 2 * subproblemYStar v 1 ∧
      0 ≤ subproblemXStar v 0 ∧ 0 ≤ subproblemXStar v 1 ∧
      0 ≤ subproblemYStar v 0 ∧ 0 ≤ subproblemYStar v 1 := by
  rw [mem_subproblemPolyhedron_iff] at hv
  rcases hv with ⟨⟨hDual, hPi⟩, ⟨hPrice, hP⟩, ⟨hBench, hX, hY⟩⟩
  let pi0 := subproblemPi v 0
  let pi1 := subproblemPi v 1
  let p0 := subproblemP v 0
  let p1 := subproblemP v 1
  let x0 := subproblemXStar v 0
  let x1 := subproblemXStar v 1
  let y0 := subproblemYStar v 0
  let y1 := subproblemYStar v 1
  have hD0 : 2 * pi0 + pi1 ≤ 5 * p0 + p1 := by
    have h := hDual 0
    simpa [coupledMinimaxRegretLP, pi0, pi1, p0, p1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using h
  have hD1 : pi0 + 2 * pi1 ≤ p0 + 5 * p1 := by
    have h := hDual 1
    simpa [coupledMinimaxRegretLP, pi0, pi1, p0, p1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using h
  have hPr0 : 1 ≤ p0 + 2 * p1 := by
    have h := hPrice 0
    simpa [coupledMinimaxRegretLP, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hPr1 : -2 ≤ -p0 - p1 := by
    have h := hPrice 1
    simpa [coupledMinimaxRegretLP, p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      add_comm, add_left_comm, add_assoc] using h
  have hB0 : 3 ≤ 2 * x0 + x1 + 2 * y0 + y1 := by
    have h := hBench 0
    simpa [coupledMinimaxRegretLP, x0, x1, y0, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      add_comm, add_left_comm, add_assoc] using h
  have hB1 : 3 ≤ x0 + 2 * x1 + y0 + 2 * y1 := by
    have h := hBench 1
    simpa [coupledMinimaxRegretLP, x0, x1, y0, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      add_comm, add_left_comm, add_assoc] using h
  exact ⟨hD0, hD1, hPi 0, hPi 1, hPr0, by linarith, hP 0, hP 1, hB0, hB1, hX 0, hX 1, hY 0, hY 1⟩

private lemma coupledMinimaxRegretLP_bench_lower {v : SubproblemVar 2 2 2 2}
    (hv : v ∈ coupledMinimaxRegretLP.subproblemPolyhedron) :
    (3 / 2 : ℝ) ≤ coupledMinimaxRegretLP.c ⬝ᵥ subproblemXStar v +
      subproblemP v ⬝ᵥ (coupledMinimaxRegretLP.A *ᵥ subproblemYStar v) := by
  obtain ⟨_, _, _, _, hp1, _, hp0, hp1', _, hb2, hx0, hx1, hy0, hy1⟩ :=
    coupledMinimaxRegretLP_subproblem_coords hv
  let p0 := subproblemP v 0
  let p1 := subproblemP v 1
  let x0 := subproblemXStar v 0
  let x1 := subproblemXStar v 1
  let y0 := subproblemYStar v 0
  let y1 := subproblemYStar v 1
  change 1 ≤ p0 + 2 * p1 at hp1
  change 0 ≤ p0 at hp0
  change 0 ≤ p1 at hp1'
  change 3 ≤ x0 + 2 * x1 + y0 + 2 * y1 at hb2
  change 0 ≤ x0 at hx0
  change 0 ≤ x1 at hx1
  change 0 ≤ y0 at hy0
  change 0 ≤ y1 at hy1
  have hEq : coupledMinimaxRegretLP.c ⬝ᵥ subproblemXStar v +
      subproblemP v ⬝ᵥ (coupledMinimaxRegretLP.A *ᵥ subproblemYStar v) =
      10 * x0 + 10 * x1 + (5 * p0 + p1) * y0 + (p0 + 5 * p1) * y1 := by
    simp only [coupledMinimaxRegretLP, p0, p1, x0, x1, y0, y1, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [hEq]
  nlinarith

private lemma coupledMinimaxRegretLP_subproblem_upper_of_le {v : SubproblemVar 2 2 2 2}
    (hv : v ∈ coupledMinimaxRegretLP.subproblemPolyhedron) {x : Fin 2 → ℝ}
    (hx0 : 3 ≤ 2 * x 0 + x 1) (hx1 : 3 ≤ x 0 + 2 * x 1) :
    coupledMinimaxRegretLP.subproblemEval v x ≤ -(3 / 2 : ℝ) := by
  obtain ⟨_, _, hpi0, hpi1, _, _, _, _, _, _, _, _, _, _⟩ :=
    coupledMinimaxRegretLP_subproblem_coords hv
  have hBench := coupledMinimaxRegretLP_bench_lower hv
  let pi0 := subproblemPi v 0
  let pi1 := subproblemPi v 1
  change 0 ≤ pi0 at hpi0
  change 0 ≤ pi1 at hpi1
  have hPiEq : (coupledMinimaxRegretLP.d - coupledMinimaxRegretLP.B *ᵥ x) ⬝ᵥ subproblemPi v =
      (3 - (2 * x 0 + x 1)) * pi0 + (3 - (x 0 + 2 * x 1)) * pi1 := by
    simp only [coupledMinimaxRegretLP, pi0, pi1, dotProduct, Pi.sub_apply, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [MinimaxRegretLP.subproblemEval_apply]
  have hPiTerm :
      (coupledMinimaxRegretLP.d - coupledMinimaxRegretLP.B *ᵥ x) ⬝ᵥ subproblemPi v ≤ 0 := by
    rw [hPiEq]
    nlinarith
  linarith

/-- `coupledMinimaxRegretLP` satisfies relatively complete recourse. -/
theorem coupledMinimaxRegretLP_relCompleteRecourse :
    coupledMinimaxRegretLP.HasRelativelyCompleteRecourse := by
  intro x hx
  rw [coupledMinimaxRegretLP_firstStage_iff] at hx
  refine ⟨![2, 2], ?_⟩
  simp only [MinimaxRegretLP.isSecondStageFeasible_iff, coupledMinimaxRegretLP, Pi.le_def,
    Pi.add_apply, Pi.zero_apply, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩

/-- For every `x`, `coupledMinimaxRegretLP.subproblemEval · x` is bounded above on
`coupledMinimaxRegretLP.subproblemPolyhedron`. -/
theorem coupledMinimaxRegretLP_bddAbove (x : Fin 2 → ℝ) :
    BddAbove ((fun w ↦ coupledMinimaxRegretLP.subproblemEval w x) ''
      coupledMinimaxRegretLP.subproblemPolyhedron) := by
  let a0 := (coupledMinimaxRegretLP.d - coupledMinimaxRegretLP.B *ᵥ x) 0
  let a1 := (coupledMinimaxRegretLP.d - coupledMinimaxRegretLP.B *ᵥ x) 1
  refine ⟨max a0 0 * 6 + max a1 0 * 12 - 3 / 2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hd0, _, hpi0, hpi1, _, hps, hp0, hp1, _, _, _, _, _, _⟩ :=
    coupledMinimaxRegretLP_subproblem_coords hw
  have hBench := coupledMinimaxRegretLP_bench_lower hw
  have hpi0Le : subproblemPi w 0 ≤ 6 := by linarith
  have hpi1Le : subproblemPi w 1 ≤ 12 := by linarith
  have ha0 : a0 * subproblemPi w 0 ≤ max a0 0 * 6 := by
    rcases le_total a0 0 with h | h
    · have : max a0 0 = 0 := max_eq_right h
      rw [this]
      nlinarith
    · have : max a0 0 = a0 := max_eq_left h
      rw [this]
      nlinarith
  have ha1 : a1 * subproblemPi w 1 ≤ max a1 0 * 12 := by
    rcases le_total a1 0 with h | h
    · have : max a1 0 = 0 := max_eq_right h
      rw [this]
      nlinarith
    · have : max a1 0 = a1 := max_eq_left h
      rw [this]
      nlinarith
  dsimp only
  rw [MinimaxRegretLP.subproblemEval_apply]
  have hDot : (coupledMinimaxRegretLP.d - coupledMinimaxRegretLP.B *ᵥ x) ⬝ᵥ subproblemPi w =
      a0 * subproblemPi w 0 + a1 * subproblemPi w 1 :=
    Fin.sum_univ_two _
  linarith

private def sampleVertex0 : SubproblemVar 2 2 2 2 :=
  subproblemVarOf ![0, 0] ![1, 1] ![1, 1] ![0, 0]

private noncomputable def sampleVertex1 : SubproblemVar 2 2 2 2 :=
  subproblemVarOf ![0, 0] ![0, 1 / 2] ![0, 0] ![3, 0]

private lemma sampleVertex0_mem : sampleVertex0 ∈ coupledMinimaxRegretLP.subproblemPolyhedron := by
  rw [mem_subproblemPolyhedron_iff]
  simp only [sampleVertex0, subproblemPi_subproblemVarOf, subproblemP_subproblemVarOf,
    subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf,
    MinimaxRegretLP.isDualMultiplierFeasible_iff, MinimaxRegretLP.isPriceFeasible_iff,
    MinimaxRegretLP.isBenchmarkFeasible_iff, coupledMinimaxRegretLP, Pi.le_def, Pi.add_apply,
    Pi.zero_apply, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

private lemma sampleVertex1_mem : sampleVertex1 ∈ coupledMinimaxRegretLP.subproblemPolyhedron := by
  rw [mem_subproblemPolyhedron_iff]
  simp only [sampleVertex1, subproblemPi_subproblemVarOf, subproblemP_subproblemVarOf,
    subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf,
    MinimaxRegretLP.isDualMultiplierFeasible_iff, MinimaxRegretLP.isPriceFeasible_iff,
    MinimaxRegretLP.isBenchmarkFeasible_iff, coupledMinimaxRegretLP, Pi.le_def, Pi.add_apply,
    Pi.zero_apply, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

private lemma sampleVertex1_extremePoint :
    sampleVertex1 ∈ Set.extremePoints ℝ coupledMinimaxRegretLP.subproblemPolyhedron := by
  rw [mem_extremePoints_iff_left]
  refine ⟨sampleVertex1_mem, fun u hu w hw ⟨a, b, ha, hb, hab, hEq⟩ ↦ ?_⟩
  obtain ⟨_, _, upi0, upi1, upPrice, _, up0, up1, _, uBench1, ux0, ux1, uy0, uy1⟩ :=
    coupledMinimaxRegretLP_subproblem_coords hu
  obtain ⟨_, _, wpi0, wpi1, wpPrice, _, wp0, wp1, _, wBench1, wx0, wx1, wy0, wy1⟩ :=
    coupledMinimaxRegretLP_subproblem_coords hw
  have hcoord : ∀ r, a * u r + b * w r = sampleVertex1 r := fun r ↦ by
    have hr := congrFun hEq r
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hr
  have hc_pi0 : a * subproblemPi u 0 + b * subproblemPi w 0 = 0 := hcoord (.inl (.inl 0))
  have hc_pi1 : a * subproblemPi u 1 + b * subproblemPi w 1 = 0 := hcoord (.inl (.inl 1))
  have hc_p0 : a * subproblemP u 0 + b * subproblemP w 0 = 0 := hcoord (.inl (.inr 0))
  have hc_p1 : a * subproblemP u 1 + b * subproblemP w 1 = 1 / 2 := hcoord (.inl (.inr 1))
  have hc_x0 : a * subproblemXStar u 0 + b * subproblemXStar w 0 = 0 := hcoord (.inr (.inl 0))
  have hc_x1 : a * subproblemXStar u 1 + b * subproblemXStar w 1 = 0 := hcoord (.inr (.inl 1))
  have hc_y0 : a * subproblemYStar u 0 + b * subproblemYStar w 0 = 3 := hcoord (.inr (.inr 0))
  have hc_y1 : a * subproblemYStar u 1 + b * subproblemYStar w 1 = 0 := hcoord (.inr (.inr 1))
  have epi0 : subproblemPi u 0 = 0 := by nlinarith only [ha, hb, upi0, wpi0, hc_pi0]
  have epi1 : subproblemPi u 1 = 0 := by nlinarith only [ha, hb, upi1, wpi1, hc_pi1]
  have ep0 : subproblemP u 0 = 0 := by nlinarith only [ha, hb, up0, wp0, hc_p0]
  have ep1 : subproblemP u 1 = 1 / 2 := by
    nlinarith only [ha, hb, hab, upPrice, wpPrice, up0, wp0, hc_p0, hc_p1]
  have ex0 : subproblemXStar u 0 = 0 := by nlinarith only [ha, hb, ux0, wx0, hc_x0]
  have ex1 : subproblemXStar u 1 = 0 := by nlinarith only [ha, hb, ux1, wx1, hc_x1]
  have ey1 : subproblemYStar u 1 = 0 := by nlinarith only [ha, hb, uy1, wy1, hc_y1]
  have ey0 : subproblemYStar u 0 = 3 := by
    nlinarith only [ha, hb, hab, uBench1, wBench1, ux0, ux1, uy1, wx0, wx1, wy1,
      hc_x0, hc_x1, hc_y1, hc_y0]
  ext r
  rcases r with (i | j) | (i | j)
  · fin_cases i <;> [exact epi0; exact epi1]
  · fin_cases j <;> [exact ep0; exact ep1]
  · fin_cases i <;> [exact ex0; exact ex1]
  · fin_cases j <;> [exact ey0; exact ey1]

private lemma subproblemEval_subproblemVarOf {nx np ny nd nf nh : ℕ}
    (P : MinimaxRegretLP nx np ny nd nf nh) (π : Fin nd → ℝ) (p : Fin np → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (x : Fin nx → ℝ) :
    P.subproblemEval (subproblemVarOf π p x' y') x =
      (P.d - P.B *ᵥ x) ⬝ᵥ π - P.c ⬝ᵥ x' - p ⬝ᵥ (P.A *ᵥ y') := by
  rw [MinimaxRegretLP.subproblemEval_apply, subproblemPi_subproblemVarOf,
    subproblemP_subproblemVarOf, subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf]

private lemma sampleVertex1_eval (x : Fin 2 → ℝ) :
    coupledMinimaxRegretLP.subproblemEval sampleVertex1 x = -(3 / 2 : ℝ) := by
  dsimp only [sampleVertex1]
  rw [subproblemEval_subproblemVarOf]
  simp [coupledMinimaxRegretLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma sampleVertex0_eval (x : Fin 2 → ℝ) :
    coupledMinimaxRegretLP.subproblemEval sampleVertex0 x = -20 := by
  dsimp only [sampleVertex0]
  rw [subproblemEval_subproblemVarOf]
  simp [coupledMinimaxRegretLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

private lemma sampleVertex1_isMaxOn {x : Fin 2 → ℝ} (hx0 : 3 ≤ 2 * x 0 + x 1)
    (hx1 : 3 ≤ x 0 + 2 * x 1) :
    IsMaxOn (fun w ↦ coupledMinimaxRegretLP.subproblemEval w x)
      coupledMinimaxRegretLP.subproblemPolyhedron sampleVertex1 := by
  intro w hw
  dsimp only
  rw [sampleVertex1_eval]
  exact coupledMinimaxRegretLP_subproblem_upper_of_le hw hx0 hx1

/-- Both subproblem polyhedron blocks of `coupledMinimaxRegretLP` are nonempty and
`coupledMinimaxRegretLP.epigraphOptVal = 57 / 2`. -/
theorem coupledMinimaxRegretLP_epigraphOptVal :
    coupledMinimaxRegretLP.subproblemLeftPolyhedron.Nonempty ∧
      coupledMinimaxRegretLP.subproblemRightPolyhedron.Nonempty ∧
      coupledMinimaxRegretLP.epigraphOptVal = 57 / 2 := by
  have hImg := Optimization.image_prodPolyhedronEquiv_fromBlocks
    coupledMinimaxRegretLP.subproblemLeftMatrix coupledMinimaxRegretLP.subproblemLeftRhs
    coupledMinimaxRegretLP.subproblemRightMatrix coupledMinimaxRegretLP.subproblemRightRhs
  have hv1Prod :
      Optimization.prodPolyhedronEquiv (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) sampleVertex1 ∈
        coupledMinimaxRegretLP.subproblemLeftPolyhedron ×ˢ
          coupledMinimaxRegretLP.subproblemRightPolyhedron := by
    rw [MinimaxRegretLP.subproblemLeftPolyhedron_def,
      MinimaxRegretLP.subproblemRightPolyhedron_def, ← hImg]
    exact ⟨sampleVertex1, sampleVertex1_mem, rfl⟩
  have hneL : coupledMinimaxRegretLP.subproblemLeftPolyhedron.Nonempty := ⟨_, hv1Prod.1⟩
  have hneR : coupledMinimaxRegretLP.subproblemRightPolyhedron.Nonempty := ⟨_, hv1Prod.2⟩
  let xOpt : Fin 2 → ℝ := ![3 / 2, 3 / 2]
  have hxOptFeas : coupledMinimaxRegretLP.IsFirstStageFeasible xOpt :=
    (coupledMinimaxRegretLP_firstStage_iff xOpt).mpr (by norm_num [xOpt])
  have hSpOpt : coupledMinimaxRegretLP.spVal xOpt = -(3 / 2 : ℝ) := by
    have hMax : IsMaxOn (fun w ↦ coupledMinimaxRegretLP.subproblemEval w xOpt)
        coupledMinimaxRegretLP.subproblemPolyhedron sampleVertex1 :=
      sampleVertex1_isMaxOn (by norm_num [xOpt]) (by norm_num [xOpt])
    rw [← sampleVertex1_eval xOpt]
    exact (show IsGreatest ((fun w ↦ coupledMinimaxRegretLP.subproblemEval w xOpt) ''
        coupledMinimaxRegretLP.subproblemPolyhedron)
        (coupledMinimaxRegretLP.subproblemEval sampleVertex1 xOpt)
      from ⟨⟨sampleVertex1, sampleVertex1_mem, rfl⟩,
        fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hMax hw⟩).csSup_eq
  have hObjOpt : coupledMinimaxRegretLP.totalObj xOpt = 57 / 2 := by
    rw [MinimaxRegretLP.totalObj_apply, hSpOpt]
    simp [xOpt, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two]
    norm_num
  have hOptEq : coupledMinimaxRegretLP.epigraphOptVal = 57 / 2 := by
    rw [MinimaxRegretLP.epigraphOptVal_def]
    have hMem : (57 / 2 : ℝ) ∈ (coupledMinimaxRegretLP.totalObj ·) ''
        {x' | coupledMinimaxRegretLP.IsFirstStageFeasible x'} :=
      ⟨xOpt, hxOptFeas, hObjOpt⟩
    have hLB : ∀ z ∈ (coupledMinimaxRegretLP.totalObj ·) ''
        {x' | coupledMinimaxRegretLP.IsFirstStageFeasible x'}, (57 / 2 : ℝ) ≤ z := by
      rintro _ ⟨x', hx', rfl⟩
      dsimp only
      change coupledMinimaxRegretLP.IsFirstStageFeasible x' at hx'
      rw [coupledMinimaxRegretLP_firstStage_iff] at hx'
      have hc : 30 ≤ coupledMinimaxRegretLP.c ⬝ᵥ x' := by
        simp [coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two]
        linarith
      have hsp : -(3 / 2 : ℝ) ≤ coupledMinimaxRegretLP.spVal x' := by
        rw [← sampleVertex1_eval x']
        exact le_csSup (coupledMinimaxRegretLP_bddAbove x')
          ⟨sampleVertex1, sampleVertex1_mem, rfl⟩
      rw [MinimaxRegretLP.totalObj_apply]
      linarith
    exact le_antisymm (csInf_le ⟨57 / 2, hLB⟩ hMem) (le_csInf ⟨57 / 2, hMem⟩ hLB)
  exact ⟨hneL, hneR, hOptEq⟩

/-- Explicit multi-step CG and C&CG execution sequences on `coupledMinimaxRegretLP` (`ε = 0`) that
are non-terminal at step `0` (`ub 0 - lb 0 = 37 / 2 > 0`) and terminate at step `1` at
`![3 / 2, 3 / 2]`. -/
theorem exists_coupled_cg_and_ccg_sequences :
    ∃ (x : ℕ → Fin 2 → ℝ) (η : ℕ → ℝ) (v : ℕ → SubproblemVar 2 2 2 2)
      (lb ub : ℕ → ℝ) (inc : ℕ → ℕ),
      IsCGSequence coupledMinimaxRegretLP 0 x η v lb ub inc ∧
        IsCCGSequence coupledMinimaxRegretLP 0 x η v lb ub inc ∧
        ¬ (ub 0 - lb 0 ≤ 0) ∧
        ub 1 - lb 1 ≤ 0 ∧
        x 1 = ![3 / 2, 3 / 2] := by
  let x : ℕ → Fin 2 → ℝ := fun t ↦ match t with | 0 => ![3, 0] | _ + 1 => ![3 / 2, 3 / 2]
  let η : ℕ → ℝ := fun t ↦ match t with | 0 => -20 | _ + 1 => -(3 / 2 : ℝ)
  let v : ℕ → SubproblemVar 2 2 2 2 := fun t ↦
    match t with | 0 => sampleVertex0 | _ + 1 => sampleVertex1
  let lb : ℕ → ℝ := fun t ↦ match t with | 0 => 10 | _ + 1 => 57 / 2
  let ub : ℕ → ℝ := fun _ ↦ 57 / 2
  let inc : ℕ → ℕ := fun t ↦ t
  have hOptVal : coupledMinimaxRegretLP.epigraphOptVal = 57 / 2 :=
    coupledMinimaxRegretLP_epigraphOptVal.2.2
  have hxFeas : ∀ t, coupledMinimaxRegretLP.IsFirstStageFeasible (x t) := by
    intro t
    cases t <;> rw [coupledMinimaxRegretLP_firstStage_iff] <;> norm_num [x]
  have hxSubMax : ∀ t, IsMaxOn (fun w ↦ coupledMinimaxRegretLP.subproblemEval w (x t))
      coupledMinimaxRegretLP.subproblemPolyhedron (v (t + 1)) := by
    intro t
    cases t <;> exact sampleVertex1_isMaxOn (by norm_num [x]) (by norm_num [x])
  have hxTotal : ∀ t, coupledMinimaxRegretLP.totalObj (x t) = 57 / 2 := by
    intro t
    have hSp : coupledMinimaxRegretLP.spVal (x t) = -(3 / 2 : ℝ) := by
      rw [← sampleVertex1_eval (x t)]
      exact (show IsGreatest ((fun w ↦ coupledMinimaxRegretLP.subproblemEval w (x t)) ''
          coupledMinimaxRegretLP.subproblemPolyhedron)
          (coupledMinimaxRegretLP.subproblemEval (v (t + 1)) (x t)) from
        ⟨⟨v (t + 1), sampleVertex1_mem, rfl⟩,
          by rintro _ ⟨w, hw, rfl⟩; exact hxSubMax t hw⟩).csSup_eq
    rw [MinimaxRegretLP.totalObj_apply, hSp]
    cases t <;> simp [x, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hCG : IsCGSequence coupledMinimaxRegretLP 0 x η v lb ub inc := by
    refine ⟨le_rfl, sampleVertex0_mem, ?_, fun _ ↦ sampleVertex1_extremePoint, hxSubMax, ?_, ?_,
      fun _ ↦ le_rfl, fun t ↦ (hxTotal t).symm, fun t ↦ le_of_eq (hxTotal t).symm⟩
    · intro t
      cases t with
      | zero =>
        refine ⟨⟨hxFeas 0, ?_⟩, ?_⟩
        · rintro w ⟨l, hl, rfl⟩
          rw [Nat.eq_zero_of_le_zero hl]
          exact le_of_eq (sampleVertex0_eval _)
        · rintro x' η' ⟨hx', hCuts⟩
          rw [coupledMinimaxRegretLP_firstStage_iff] at hx'
          have hCut0 := hCuts sampleVertex0 ⟨0, le_rfl, rfl⟩
          rw [sampleVertex0_eval] at hCut0
          simp only [x, η, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hCut0 ⊢
          linarith
      | succ k =>
        refine ⟨⟨hxFeas (k + 1), ?_⟩, ?_⟩
        · rintro w ⟨l, _, rfl⟩
          cases l with
          | zero => exact le_trans (le_of_eq (sampleVertex0_eval _)) (by norm_num [η])
          | succ m => exact le_of_eq (sampleVertex1_eval _)
        · rintro x' η' ⟨hx', hCuts⟩
          rw [coupledMinimaxRegretLP_firstStage_iff] at hx'
          have hCut1 := hCuts sampleVertex1 ⟨1, Nat.succ_le_succ (Nat.zero_le k), rfl⟩
          rw [sampleVertex1_eval] at hCut1
          simp only [x, η, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hCut1 ⊢
          linarith
    · intro t
      cases t <;> simp [x, η, lb, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two] <;> norm_num
    · intro t
      rw [hOptVal]
      cases t <;> norm_num [lb]
  have hCCG : IsCCGSequence coupledMinimaxRegretLP 0 x η v lb ub inc := by
    refine ⟨le_rfl, sampleVertex0_mem, ?_, fun _ ↦ sampleVertex1_extremePoint, hxSubMax,
      hCG.obj_le_lb, hCG.lb_le_opt, hCG.inc_le, hCG.ub_eq_inc, hCG.ub_le_obj⟩
    intro t
    cases t with
    | zero =>
      refine ⟨⟨hxFeas 0, ?_⟩, ?_⟩
      · rintro w ⟨l, hl, rfl⟩
        rw [Nat.eq_zero_of_le_zero hl]
        refine ⟨![0, 0], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
        · simp [x, coupledMinimaxRegretLP, Pi.le_def, Fin.forall_fin_two]
        · simp only [v, sampleVertex0, subproblemP_subproblemVarOf,
            subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf, η,
            coupledMinimaxRegretLP, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          norm_num
      · rintro x' η' ⟨hx', hCuts⟩
        rw [coupledMinimaxRegretLP_firstStage_iff] at hx'
        obtain ⟨y, hy0, _, hyEta⟩ := hCuts sampleVertex0 ⟨0, le_rfl, rfl⟩
        simp only [sampleVertex0, subproblemP_subproblemVarOf,
          subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf,
          coupledMinimaxRegretLP, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hyEta
        have hy00 : 0 ≤ y 0 := hy0 0
        have hy01 : 0 ≤ y 1 := hy0 1
        simp only [x, η, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    | succ k =>
      refine ⟨⟨hxFeas (k + 1), ?_⟩, ?_⟩
      · rintro w ⟨l, _, rfl⟩
        refine ⟨![0, 0], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
        · simp [x, coupledMinimaxRegretLP, Pi.le_def, Fin.forall_fin_two]
          norm_num
        · cases l <;>
            simp only [v, sampleVertex0, sampleVertex1, subproblemP_subproblemVarOf,
              subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf, η,
              coupledMinimaxRegretLP, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one] <;>
            norm_num
      · rintro x' η' ⟨hx', hCuts⟩
        rw [coupledMinimaxRegretLP_firstStage_iff] at hx'
        obtain ⟨y, hy0, _, hyEta⟩ :=
          hCuts sampleVertex1 ⟨1, Nat.succ_le_succ (Nat.zero_le k), rfl⟩
        simp only [sampleVertex1, subproblemP_subproblemVarOf,
          subproblemXStar_subproblemVarOf, subproblemYStar_subproblemVarOf,
          coupledMinimaxRegretLP, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hyEta
        have hy00 : 0 ≤ y 0 := hy0 0
        have hy01 : 0 ≤ y 1 := hy0 1
        simp only [x, η, coupledMinimaxRegretLP, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
  exact ⟨x, η, v, lb, ub, inc, hCG, hCCG, by norm_num [ub, lb], by norm_num [ub, lb], rfl⟩

end Papers.arxiv_2407_17833
