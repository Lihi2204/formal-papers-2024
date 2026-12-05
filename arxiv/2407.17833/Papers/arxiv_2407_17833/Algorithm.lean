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

public import PaperLib.Optimization.LinearProgramming.BilinearVertex
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Minimax Regret LP Model, Second-Stage Duality, and Bilinear Subproblem Vertex Attainment

Formalization of the general minimax regret linear programming model, second-stage LP dualization,
and separable bilinear subproblem vertex attainment from Appendix B of
`arXiv:2407.17833` under standard Lean axioms:

- **General minimax regret LP and second-stage duality**: `MinimaxRegretLP`,
  `MinimaxRegretLP.IsFirstStageFeasible`, `MinimaxRegretLP.IsSecondStageFeasible`,
  `MinimaxRegretLP.IsPriceFeasible`, `MinimaxRegretLP.IsDualMultiplierFeasible`,
  `MinimaxRegretLP.IsBenchmarkFeasible`, `MinimaxRegretLP.HasRelativelyCompleteRecourse`,
  `primalMinimax_eq_reformulated`, `secondStage_weak_duality`, `secondStage_strong_duality`.
- **Bilinear subproblem and polyhedral vertex attainment**: `SubproblemVar`, `subproblemVarOf`,
  `subproblemPi`, `subproblemP`, `subproblemXStar`, `subproblemYStar`,
  `MinimaxRegretLP.subproblemLeftMatrix`, `MinimaxRegretLP.subproblemLeftRhs`,
  `MinimaxRegretLP.subproblemLeftPolyhedron`, `MinimaxRegretLP.subproblemRightMatrix`,
  `MinimaxRegretLP.subproblemRightRhs`, `MinimaxRegretLP.subproblemRightPolyhedron`,
  `MinimaxRegretLP.subproblemMatrix`, `MinimaxRegretLP.subproblemRhs`,
  `MinimaxRegretLP.subproblemPolyhedron`, `mem_subproblemPolyhedron_iff`,
  `isLineFreeMatrix_subproblemMatrix`, `finite_extremePoints_subproblemPolyhedron`,
  `MinimaxRegretLP.subproblemEval`, `subproblemEval_eq_bilinear`,
  `exists_extremePoint_isMaxOn_subproblem`, `isEpigraphFeasible_iff_forall_extremePoint`.

## Main declarations

- `MinimaxRegretLP`, `IsFirstStageFeasible`, `IsSecondStageFeasible`, `IsPriceFeasible`,
  `IsDualMultiplierFeasible`, `IsBenchmarkFeasible`, `HasRelativelyCompleteRecourse`.
- `primalMinimax_eq_reformulated`, `secondStage_weak_duality`, `secondStage_strong_duality`.
- `SubproblemVar`, `subproblemVarOf`, `subproblemPi`, `subproblemP`, `subproblemXStar`,
  `subproblemYStar`, `subproblemLeftMatrix`, `subproblemLeftRhs`, `subproblemLeftPolyhedron`,
  `subproblemRightMatrix`, `subproblemRightRhs`, `subproblemRightPolyhedron`, `subproblemMatrix`,
  `subproblemRhs`, `subproblemPolyhedron`, `subproblemEval`, `mem_subproblemLeftPolyhedron_iff`,
  `mem_subproblemRightPolyhedron_iff`, `mem_subproblemPolyhedron_iff`,
  `isLineFreeMatrix_subproblemMatrix`, `finite_extremePoints_subproblemPolyhedron`,
  `subproblemEval_eq_bilinear`, `exists_extremePoint_isMaxOn_subproblem`,
  `isEpigraphFeasible_iff_forall_extremePoint`.

## Source correspondence

Formalizes Appendix B.1 (`\eqref{primal}`, `\eqref{dualized}`), Appendix B.2 (subproblem `SP(x)`),
and the Konno bilinear vertex attainment step of Theorem `\ref{dualconv}` in
`paper.tex` (lines 651–710 and 776–806).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2407_17833

/-! ### 1. General Minimax Regret LP and Second-Stage Dualization -/

/-- General two-stage minimax regret linear program with uncertain objective prices `p` and
benchmark comparison decisions `(xStar, yStar)`. -/
@[ext]
structure MinimaxRegretLP (nx np ny nd nf nh : ℕ) where
  /-- First-stage objective cost vector `c`. -/
  c : Fin nx → ℝ
  /-- Second-stage right-hand side vector `d`. -/
  d : Fin nd → ℝ
  /-- Price uncertainty set right-hand side vector `f`. -/
  f : Fin nf → ℝ
  /-- First-stage constraint right-hand side vector `h`. -/
  h : Fin nh → ℝ
  /-- Recourse price-coupling matrix `A`. -/
  A : Matrix (Fin np) (Fin ny) ℝ
  /-- First-stage recourse technology matrix `B`. -/
  B : Matrix (Fin nd) (Fin nx) ℝ
  /-- Second-stage recourse matrix `C`. -/
  C : Matrix (Fin nd) (Fin ny) ℝ
  /-- Price uncertainty set constraint matrix `E`. -/
  E : Matrix (Fin nf) (Fin np) ℝ
  /-- First-stage constraint matrix `G`. -/
  G : Matrix (Fin nh) (Fin nx) ℝ

namespace MinimaxRegretLP

section FeasibilityPredicates

variable {nx np ny nd nf nh : ℕ} (P : MinimaxRegretLP nx np ny nd nf nh)

/-- First-stage feasibility for `x : Fin nx → ℝ`: `P.h ≤ P.G *ᵥ x` and `0 ≤ x`. -/
def IsFirstStageFeasible (x : Fin nx → ℝ) : Prop := P.h ≤ P.G *ᵥ x ∧ 0 ≤ x

lemma isFirstStageFeasible_def (x : Fin nx → ℝ) :
    P.IsFirstStageFeasible x = (P.h ≤ P.G *ᵥ x ∧ 0 ≤ x) := rfl

@[simp, grind =] lemma isFirstStageFeasible_iff {x : Fin nx → ℝ} :
    P.IsFirstStageFeasible x ↔ P.h ≤ P.G *ᵥ x ∧ 0 ≤ x := .rfl

/-- Second-stage feasibility for `y : Fin ny → ℝ` given `x`: `P.d ≤ P.B *ᵥ x + P.C *ᵥ y` and
`0 ≤ y`. -/
def IsSecondStageFeasible (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧ 0 ≤ y

lemma isSecondStageFeasible_def (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    P.IsSecondStageFeasible x y = (P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧ 0 ≤ y) := rfl

@[simp, grind =] lemma isSecondStageFeasible_iff {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    P.IsSecondStageFeasible x y ↔ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧ 0 ≤ y := .rfl

/-- Price uncertainty set membership for `p : Fin np → ℝ`: `P.f ≤ P.E *ᵥ p` and `0 ≤ p`. -/
def IsPriceFeasible (p : Fin np → ℝ) : Prop := P.f ≤ P.E *ᵥ p ∧ 0 ≤ p

lemma isPriceFeasible_def (p : Fin np → ℝ) :
    P.IsPriceFeasible p = (P.f ≤ P.E *ᵥ p ∧ 0 ≤ p) := rfl

@[simp, grind =] lemma isPriceFeasible_iff {p : Fin np → ℝ} :
    P.IsPriceFeasible p ↔ P.f ≤ P.E *ᵥ p ∧ 0 ≤ p := .rfl

/-- Dual multiplier feasibility for `π : Fin nd → ℝ` given price vector `p`:
`P.Cᵀ *ᵥ π ≤ P.Aᵀ *ᵥ p` and `0 ≤ π`. -/
def IsDualMultiplierFeasible (p : Fin np → ℝ) (π : Fin nd → ℝ) : Prop :=
  P.Cᵀ *ᵥ π ≤ P.Aᵀ *ᵥ p ∧ 0 ≤ π

lemma isDualMultiplierFeasible_def (p : Fin np → ℝ) (π : Fin nd → ℝ) :
    P.IsDualMultiplierFeasible p π = (P.Cᵀ *ᵥ π ≤ P.Aᵀ *ᵥ p ∧ 0 ≤ π) := rfl

@[simp, grind =] lemma isDualMultiplierFeasible_iff {p : Fin np → ℝ} {π : Fin nd → ℝ} :
    P.IsDualMultiplierFeasible p π ↔ P.Cᵀ *ᵥ π ≤ P.Aᵀ *ᵥ p ∧ 0 ≤ π := .rfl

/-- Benchmark feasibility for `(xStar, yStar)` in the hindsight regret term:
`P.d ≤ P.B *ᵥ xStar + P.C *ᵥ yStar`, `0 ≤ xStar`, and `0 ≤ yStar`. -/
def IsBenchmarkFeasible (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) : Prop :=
  P.d ≤ P.B *ᵥ xStar + P.C *ᵥ yStar ∧ 0 ≤ xStar ∧ 0 ≤ yStar

lemma isBenchmarkFeasible_def (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    P.IsBenchmarkFeasible xStar yStar =
      (P.d ≤ P.B *ᵥ xStar + P.C *ᵥ yStar ∧ 0 ≤ xStar ∧ 0 ≤ yStar) := rfl

@[simp, grind =] lemma isBenchmarkFeasible_iff {xStar : Fin nx → ℝ} {yStar : Fin ny → ℝ} :
    P.IsBenchmarkFeasible xStar yStar ↔
      P.d ≤ P.B *ᵥ xStar + P.C *ᵥ yStar ∧ 0 ≤ xStar ∧ 0 ≤ yStar := .rfl

/-- Relatively complete recourse: every first-stage feasible `x` admits a feasible second-stage
recourse decision `y`. -/
def HasRelativelyCompleteRecourse : Prop :=
  ∀ x, P.IsFirstStageFeasible x → ∃ y, P.IsSecondStageFeasible x y

lemma hasRelativelyCompleteRecourse_def :
    P.HasRelativelyCompleteRecourse =
      (∀ x, P.IsFirstStageFeasible x → ∃ y, P.IsSecondStageFeasible x y) := rfl

@[simp, grind =] lemma hasRelativelyCompleteRecourse_iff :
    P.HasRelativelyCompleteRecourse ↔
      ∀ x, P.IsFirstStageFeasible x → ∃ y, P.IsSecondStageFeasible x y := .rfl

/-- Equivalence between `P.IsSecondStageFeasible x y` and canonical inequality-form primal LP
feasibility `LinearProgramming.IsIneqPrimalFeasible P.C (P.d - P.B *ᵥ x) y`. -/
lemma isSecondStageFeasible_iff_isIneqPrimalFeasible
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    P.IsSecondStageFeasible x y ↔
      LinearProgramming.IsIneqPrimalFeasible P.C (P.d - P.B *ᵥ x) y := by
  rw [isSecondStageFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  refine and_congr ?_ Iff.rfl
  simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply]
  exact forall_congr' fun i ↦ sub_le_iff_le_add'.symm

/-- Equivalence between `P.IsDualMultiplierFeasible p π` and canonical inequality-form dual LP
feasibility `LinearProgramming.IsIneqDualFeasible P.C (P.Aᵀ *ᵥ p) π`. -/
lemma isDualMultiplierFeasible_iff_isIneqDualFeasible
    (p : Fin np → ℝ) (π : Fin nd → ℝ) :
    P.IsDualMultiplierFeasible p π ↔
      LinearProgramming.IsIneqDualFeasible P.C (P.Aᵀ *ᵥ p) π := by
  rw [isDualMultiplierFeasible_iff, LinearProgramming.isIneqDualFeasible_iff]
  rfl

/-- Adjoint identity `p ⬝ᵥ (P.A *ᵥ y) = (P.Aᵀ *ᵥ p) ⬝ᵥ y`. -/
lemma price_dotProduct_mulVec_eq (p : Fin np → ℝ) (y : Fin ny → ℝ) :
    p ⬝ᵥ (P.A *ᵥ y) = (P.Aᵀ *ᵥ p) ⬝ᵥ y := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

end FeasibilityPredicates

end MinimaxRegretLP

export MinimaxRegretLP (IsFirstStageFeasible IsSecondStageFeasible IsPriceFeasible
  IsDualMultiplierFeasible IsBenchmarkFeasible HasRelativelyCompleteRecourse)

section PrimalAndDualReformulation

variable {nx np ny nd nf nh : ℕ}

/-- Primal minimax regret reformulation moving the hindsight benchmark minimization into the
outer maximization over `(xStar, yStar)`. -/
theorem primalMinimax_eq_reformulated
    (P : MinimaxRegretLP nx np ny nd nf nh)
    (x : Fin nx → ℝ) (p : Fin np → ℝ)
    (hne : {w : (Fin nx → ℝ) × (Fin ny → ℝ) | P.IsBenchmarkFeasible w.1 w.2}.Nonempty)
    (hbdd : BddBelow ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦
      P.c ⬝ᵥ w.1 + p ⬝ᵥ (P.A *ᵥ w.2)) ''
      {w : (Fin nx → ℝ) × (Fin ny → ℝ) | P.IsBenchmarkFeasible w.1 w.2})) :
    P.c ⬝ᵥ x +
        sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) -
        sInf ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦
          P.c ⬝ᵥ w.1 + p ⬝ᵥ (P.A *ᵥ w.2)) ''
          {w : (Fin nx → ℝ) × (Fin ny → ℝ) | P.IsBenchmarkFeasible w.1 w.2}) =
      sSup ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦
        P.c ⬝ᵥ x +
          sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) -
          P.c ⬝ᵥ w.1 - p ⬝ᵥ (P.A *ᵥ w.2)) ''
        {w : (Fin nx → ℝ) × (Fin ny → ℝ) | P.IsBenchmarkFeasible w.1 w.2}) := by
  let S : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
    {w | P.IsBenchmarkFeasible w.1 w.2}
  let g : (Fin nx → ℝ) × (Fin ny → ℝ) → ℝ := fun w ↦ P.c ⬝ᵥ w.1 + p ⬝ᵥ (P.A *ᵥ w.2)
  let K : ℝ := P.c ⬝ᵥ x + sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y})
  let U : Set ℝ := (fun w ↦ K - P.c ⬝ᵥ w.1 - p ⬝ᵥ (P.A *ᵥ w.2)) '' S
  change K - sInf (g '' S) = sSup U
  have hBne : (g '' S).Nonempty := hne.image g
  have hUne : U.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hne
    exact ⟨_, ⟨w₀, hw₀, rfl⟩⟩
  have hUbdd : BddAbove U := by
    refine ⟨K - sInf (g '' S), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hle : sInf (g '' S) ≤ g w := csInf_le hbdd ⟨w, hw, rfl⟩
    dsimp [g] at hle
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hBne (lt_add_of_pos_right (sInf (g '' S)) hε)
    have hmem : K - P.c ⬝ᵥ w.1 - p ⬝ᵥ (P.A *ᵥ w.2) ∈ U := ⟨w, hw, rfl⟩
    have hle : K - P.c ⬝ᵥ w.1 - p ⬝ᵥ (P.A *ᵥ w.2) ≤ sSup U := le_csSup hUbdd hmem
    dsimp [g] at hlt
    linarith
  · refine csSup_le hUne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle : sInf (g '' S) ≤ g w := csInf_le hbdd ⟨w, hw, rfl⟩
    dsimp [g] at hle
    linarith

/-- Second-stage weak LP duality: for any second-stage feasible `y` and dual multiplier feasible
`π`, `(P.d - P.B *ᵥ x) ⬝ᵥ π ≤ p ⬝ᵥ (P.A *ᵥ y)`. -/
theorem secondStage_weak_duality
    (P : MinimaxRegretLP nx np ny nd nf nh)
    {x : Fin nx → ℝ} {p : Fin np → ℝ} {y : Fin ny → ℝ} {π : Fin nd → ℝ}
    (hy : P.IsSecondStageFeasible x y) (hπ : P.IsDualMultiplierFeasible p π) :
    (P.d - P.B *ᵥ x) ⬝ᵥ π ≤ p ⬝ᵥ (P.A *ᵥ y) := by
  rw [P.price_dotProduct_mulVec_eq p y]
  exact LinearProgramming.ineq_weak_duality
    ((P.isSecondStageFeasible_iff_isIneqPrimalFeasible x y).mp hy)
    ((P.isDualMultiplierFeasible_iff_isIneqDualFeasible p π).mp hπ)

/-- Second-stage strong LP duality: when both second-stage primal and dual are feasible, the
infimal second-stage cost equals the supremal dual objective and both attain their optima at
equal values. -/
theorem secondStage_strong_duality
    (P : MinimaxRegretLP nx np ny nd nf nh)
    (x : Fin nx → ℝ) (p : Fin np → ℝ)
    (hP : ∃ y, P.IsSecondStageFeasible x y)
    (hD : ∃ π, P.IsDualMultiplierFeasible p π) :
    sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) =
        sSup ((fun π ↦ (P.d - P.B *ᵥ x) ⬝ᵥ π) '' {π | P.IsDualMultiplierFeasible p π}) ∧
      ∃ yStar πStar,
        P.IsSecondStageFeasible x yStar ∧
        (∀ y, P.IsSecondStageFeasible x y → p ⬝ᵥ (P.A *ᵥ yStar) ≤ p ⬝ᵥ (P.A *ᵥ y)) ∧
        P.IsDualMultiplierFeasible p πStar ∧
        (∀ π, P.IsDualMultiplierFeasible p π →
          (P.d - P.B *ᵥ x) ⬝ᵥ π ≤ (P.d - P.B *ᵥ x) ⬝ᵥ πStar) ∧
        p ⬝ᵥ (P.A *ᵥ yStar) = (P.d - P.B *ᵥ x) ⬝ᵥ πStar := by
  obtain ⟨y, hy⟩ := hP
  obtain ⟨π, hπ⟩ := hD
  have hP' : ∃ y, LinearProgramming.IsIneqPrimalFeasible P.C (P.d - P.B *ᵥ x) y :=
    ⟨y, (P.isSecondStageFeasible_iff_isIneqPrimalFeasible x y).mp hy⟩
  have hD' : ∃ π, LinearProgramming.IsIneqDualFeasible P.C (P.Aᵀ *ᵥ p) π :=
    ⟨π, (P.isDualMultiplierFeasible_iff_isIneqDualFeasible p π).mp hπ⟩
  have hEqVal := LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible hP' hD'
  have hSetP : {y | P.IsSecondStageFeasible x y} =
      {y | LinearProgramming.IsIneqPrimalFeasible P.C (P.d - P.B *ᵥ x) y} :=
    Set.ext fun y ↦ P.isSecondStageFeasible_iff_isIneqPrimalFeasible x y
  have hSetD : {π | P.IsDualMultiplierFeasible p π} =
      {π | LinearProgramming.IsIneqDualFeasible P.C (P.Aᵀ *ᵥ p) π} :=
    Set.ext fun π ↦ P.isDualMultiplierFeasible_iff_isIneqDualFeasible p π
  have hFunP : (fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) = ((P.Aᵀ *ᵥ p) ⬝ᵥ ·) :=
    funext fun y ↦ P.price_dotProduct_mulVec_eq p y
  obtain ⟨yStar, πStar, hyOpt, hπOpt, hAtt⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP' hD'
  refine ⟨?_, yStar, πStar, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFunP, hSetP, hSetD]
    exact hEqVal
  · exact (P.isSecondStageFeasible_iff_isIneqPrimalFeasible x yStar).mpr
      hyOpt.isIneqPrimalFeasible
  · intro y hy
    rw [P.price_dotProduct_mulVec_eq p yStar, P.price_dotProduct_mulVec_eq p y]
    exact hyOpt.le_dotProduct ((P.isSecondStageFeasible_iff_isIneqPrimalFeasible x y).mp hy)
  · exact (P.isDualMultiplierFeasible_iff_isIneqDualFeasible p πStar).mpr
      hπOpt.isIneqDualFeasible
  · intro π hπ
    exact hπOpt.dotProduct_le ((P.isDualMultiplierFeasible_iff_isIneqDualFeasible p π).mp hπ)
  · rw [P.price_dotProduct_mulVec_eq p yStar]
    exact hAtt

end PrimalAndDualReformulation

/-! ### 2. Bilinear Subproblem and Polyhedral Vertex Attainment -/

/-- Ambient coordinate space for the dualized bilinear subproblem variables
`(π, p, xStar, yStar)`. -/
abbrev SubproblemVar (nd np nx ny : ℕ) : Type :=
  ((Fin nd ⊕ Fin np) ⊕ (Fin nx ⊕ Fin ny)) → ℝ

/-- Constructor packing `(π, p, xStar, yStar)` into `SubproblemVar nd np nx ny`. -/
def subproblemVarOf {nd np nx ny : ℕ}
    (π : Fin nd → ℝ) (p : Fin np → ℝ) (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    SubproblemVar nd np nx ny :=
  Sum.elim (Sum.elim π p) (Sum.elim xStar yStar)

/-- Definitional equality for `subproblemVarOf`. -/
lemma subproblemVarOf_def {nd np nx ny : ℕ}
    (π : Fin nd → ℝ) (p : Fin np → ℝ) (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    subproblemVarOf π p xStar yStar = Sum.elim (Sum.elim π p) (Sum.elim xStar yStar) := rfl

section SubproblemProjections

variable {nd np nx ny : ℕ}

/-- Extract the second-stage dual multiplier vector `π : Fin nd → ℝ` from `v`. -/
def subproblemPi (v : SubproblemVar nd np nx ny) : Fin nd → ℝ :=
  fun i ↦ v (.inl (.inl i))

lemma subproblemPi_def (v : SubproblemVar nd np nx ny) :
    subproblemPi v = fun i ↦ v (.inl (.inl i)) := rfl

@[simp, grind =] lemma subproblemPi_apply (v : SubproblemVar nd np nx ny) (i : Fin nd) :
    subproblemPi v i = v (.inl (.inl i)) := rfl

/-- Extract the price vector `p : Fin np → ℝ` from `v`. -/
def subproblemP (v : SubproblemVar nd np nx ny) : Fin np → ℝ :=
  fun j ↦ v (.inl (.inr j))

lemma subproblemP_def (v : SubproblemVar nd np nx ny) :
    subproblemP v = fun j ↦ v (.inl (.inr j)) := rfl

@[simp, grind =] lemma subproblemP_apply (v : SubproblemVar nd np nx ny) (j : Fin np) :
    subproblemP v j = v (.inl (.inr j)) := rfl

/-- Extract the benchmark first-stage vector `xStar : Fin nx → ℝ` from `v`. -/
def subproblemXStar (v : SubproblemVar nd np nx ny) : Fin nx → ℝ :=
  fun i ↦ v (.inr (.inl i))

lemma subproblemXStar_def (v : SubproblemVar nd np nx ny) :
    subproblemXStar v = fun i ↦ v (.inr (.inl i)) := rfl

@[simp, grind =] lemma subproblemXStar_apply (v : SubproblemVar nd np nx ny) (i : Fin nx) :
    subproblemXStar v i = v (.inr (.inl i)) := rfl

/-- Extract the benchmark second-stage vector `yStar : Fin ny → ℝ` from `v`. -/
def subproblemYStar (v : SubproblemVar nd np nx ny) : Fin ny → ℝ :=
  fun j ↦ v (.inr (.inr j))

lemma subproblemYStar_def (v : SubproblemVar nd np nx ny) :
    subproblemYStar v = fun j ↦ v (.inr (.inr j)) := rfl

@[simp, grind =] lemma subproblemYStar_apply (v : SubproblemVar nd np nx ny) (j : Fin ny) :
    subproblemYStar v j = v (.inr (.inr j)) := rfl

@[simp] lemma subproblemPi_subproblemVarOf (π : Fin nd → ℝ) (p : Fin np → ℝ)
    (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    subproblemPi (subproblemVarOf π p xStar yStar) = π := rfl

@[simp] lemma subproblemP_subproblemVarOf (π : Fin nd → ℝ) (p : Fin np → ℝ)
    (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    subproblemP (subproblemVarOf π p xStar yStar) = p := rfl

@[simp] lemma subproblemXStar_subproblemVarOf (π : Fin nd → ℝ) (p : Fin np → ℝ)
    (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    subproblemXStar (subproblemVarOf π p xStar yStar) = xStar := rfl

@[simp] lemma subproblemYStar_subproblemVarOf (π : Fin nd → ℝ) (p : Fin np → ℝ)
    (xStar : Fin nx → ℝ) (yStar : Fin ny → ℝ) :
    subproblemYStar (subproblemVarOf π p xStar yStar) = yStar := rfl

end SubproblemProjections

namespace MinimaxRegretLP

section SubproblemDefs

variable {nx np ny nd nf nh : ℕ} (P : MinimaxRegretLP nx np ny nd nf nh)

/-- Left constraint matrix of the decoupled subproblem polyhedron for `(π, p)`. -/
def subproblemLeftMatrix :
    Matrix ((Fin ny ⊕ Fin nf) ⊕ (Fin nd ⊕ Fin np)) (Fin nd ⊕ Fin np) ℝ :=
  Matrix.fromRows
    (Matrix.fromRows (Matrix.fromCols P.Cᵀ (-P.Aᵀ))
      (Matrix.fromCols (0 : Matrix (Fin nf) (Fin nd) ℝ) (-P.E)))
    (-1)

lemma subproblemLeftMatrix_def :
    P.subproblemLeftMatrix =
      Matrix.fromRows
        (Matrix.fromRows (Matrix.fromCols P.Cᵀ (-P.Aᵀ))
          (Matrix.fromCols (0 : Matrix (Fin nf) (Fin nd) ℝ) (-P.E)))
        (-1) := rfl

/-- Right-hand side of the left subproblem polyhedron for `(π, p)`. -/
def subproblemLeftRhs : (Fin ny ⊕ Fin nf) ⊕ (Fin nd ⊕ Fin np) → ℝ :=
  Sum.elim (Sum.elim (0 : Fin ny → ℝ) (-P.f)) (0 : Fin nd ⊕ Fin np → ℝ)

lemma subproblemLeftRhs_def :
    P.subproblemLeftRhs =
      Sum.elim (Sum.elim (0 : Fin ny → ℝ) (-P.f)) (0 : Fin nd ⊕ Fin np → ℝ) := rfl

/-- Left subproblem polyhedron cutting out feasible `(π, p)`. -/
def subproblemLeftPolyhedron : Set ((Fin nd ⊕ Fin np) → ℝ) :=
  P.subproblemLeftMatrix.halfspacePolyhedron P.subproblemLeftRhs

lemma subproblemLeftPolyhedron_def : P.subproblemLeftPolyhedron =
    P.subproblemLeftMatrix.halfspacePolyhedron P.subproblemLeftRhs := rfl

/-- Right constraint matrix of the decoupled subproblem polyhedron for `(xStar, yStar)`. -/
def subproblemRightMatrix :
    Matrix (Fin nd ⊕ (Fin nx ⊕ Fin ny)) (Fin nx ⊕ Fin ny) ℝ :=
  Matrix.fromRows (Matrix.fromCols (-P.B) (-P.C)) (-1)

lemma subproblemRightMatrix_def : P.subproblemRightMatrix =
    Matrix.fromRows (Matrix.fromCols (-P.B) (-P.C)) (-1) := rfl

/-- Right-hand side of the right subproblem polyhedron for `(xStar, yStar)`. -/
def subproblemRightRhs : Fin nd ⊕ (Fin nx ⊕ Fin ny) → ℝ :=
  Sum.elim (-P.d) 0

lemma subproblemRightRhs_def : P.subproblemRightRhs = Sum.elim (-P.d) 0 := rfl

/-- Right subproblem polyhedron cutting out feasible `(xStar, yStar)`. -/
def subproblemRightPolyhedron : Set ((Fin nx ⊕ Fin ny) → ℝ) :=
  P.subproblemRightMatrix.halfspacePolyhedron P.subproblemRightRhs

lemma subproblemRightPolyhedron_def : P.subproblemRightPolyhedron =
    P.subproblemRightMatrix.halfspacePolyhedron P.subproblemRightRhs := rfl

/-- Block-diagonal constraint matrix of the subproblem feasible polyhedron. -/
def subproblemMatrix :
    Matrix
      (((Fin ny ⊕ Fin nf) ⊕ (Fin nd ⊕ Fin np)) ⊕ (Fin nd ⊕ (Fin nx ⊕ Fin ny)))
      ((Fin nd ⊕ Fin np) ⊕ (Fin nx ⊕ Fin ny)) ℝ :=
  Matrix.fromBlocks P.subproblemLeftMatrix 0 0 P.subproblemRightMatrix

lemma subproblemMatrix_def : P.subproblemMatrix =
    Matrix.fromBlocks P.subproblemLeftMatrix 0 0 P.subproblemRightMatrix := rfl

/-- Right-hand side vector of the subproblem feasible polyhedron. -/
def subproblemRhs :
    ((Fin ny ⊕ Fin nf) ⊕ (Fin nd ⊕ Fin np)) ⊕ (Fin nd ⊕ (Fin nx ⊕ Fin ny)) → ℝ :=
  Sum.elim P.subproblemLeftRhs P.subproblemRightRhs

lemma subproblemRhs_def : P.subproblemRhs = Sum.elim P.subproblemLeftRhs P.subproblemRightRhs := rfl

/-- Feasible polyhedron `S` of the dualized bilinear subproblem `SP(x)`, independent of `x`. -/
def subproblemPolyhedron : Set (SubproblemVar nd np nx ny) :=
  P.subproblemMatrix.halfspacePolyhedron P.subproblemRhs

lemma subproblemPolyhedron_def :
    P.subproblemPolyhedron = P.subproblemMatrix.halfspacePolyhedron P.subproblemRhs := rfl

/-- Subproblem objective evaluation at `v = (π, p, xStar, yStar)` for first-stage decision `x`:
`(P.d - P.B *ᵥ x) ⬝ᵥ subproblemPi v - P.c ⬝ᵥ subproblemXStar v -`
`subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v)`. -/
def subproblemEval (v : SubproblemVar nd np nx ny) (x : Fin nx → ℝ) : ℝ :=
  (P.d - P.B *ᵥ x) ⬝ᵥ subproblemPi v - P.c ⬝ᵥ subproblemXStar v -
    subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v)

lemma subproblemEval_def (v : SubproblemVar nd np nx ny) (x : Fin nx → ℝ) :
    P.subproblemEval v x =
      (P.d - P.B *ᵥ x) ⬝ᵥ subproblemPi v - P.c ⬝ᵥ subproblemXStar v -
        subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) := rfl

@[simp, grind =] lemma subproblemEval_apply (v : SubproblemVar nd np nx ny) (x : Fin nx → ℝ) :
    P.subproblemEval v x =
      (P.d - P.B *ᵥ x) ⬝ᵥ subproblemPi v - P.c ⬝ᵥ subproblemXStar v -
        subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) := rfl

end SubproblemDefs

end MinimaxRegretLP

export MinimaxRegretLP (subproblemLeftMatrix subproblemLeftRhs subproblemLeftPolyhedron
  subproblemRightMatrix subproblemRightRhs subproblemRightPolyhedron subproblemMatrix
  subproblemRhs subproblemPolyhedron subproblemEval)

section SubproblemVertexTheory

variable {nx np ny nd nf nh : ℕ}

/-- Membership characterization of `P.subproblemLeftPolyhedron` in terms of dual-multiplier and
price feasibility. -/
theorem mem_subproblemLeftPolyhedron_iff
    (P : MinimaxRegretLP nx np ny nd nf nh) (h₁ : (Fin nd ⊕ Fin np) → ℝ) :
    h₁ ∈ P.subproblemLeftPolyhedron ↔
      P.IsDualMultiplierFeasible (h₁ ∘ Sum.inr) (h₁ ∘ Sum.inl) ∧
        P.IsPriceFeasible (h₁ ∘ Sum.inr) := by
  rw [MinimaxRegretLP.subproblemLeftPolyhedron_def, Matrix.mem_halfspacePolyhedron_iff,
    MinimaxRegretLP.subproblemLeftMatrix_def, MinimaxRegretLP.subproblemLeftRhs_def,
    Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec,
    Matrix.fromCols_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, zero_add]
  constructor
  · intro h
    have hTop : P.Cᵀ *ᵥ (h₁ ∘ Sum.inl) + -(P.Aᵀ *ᵥ (h₁ ∘ Sum.inr)) ≤ 0 := fun j ↦
      by simpa using h (.inl (.inl j))
    have hMid : -(P.E *ᵥ (h₁ ∘ Sum.inr)) ≤ -P.f := fun k ↦
      by simpa using h (.inl (.inr k))
    have hNonneg : 0 ≤ h₁ := fun r ↦ by
      have hr := h (.inr r)
      simpa using hr
    refine ⟨⟨fun j ↦ ?_, fun i ↦ hNonneg (.inl i)⟩, ⟨fun k ↦ ?_, fun j ↦ hNonneg (.inr j)⟩⟩
    · have hj := hTop j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
      linarith
    · have hk := hMid k
      simp only [Pi.neg_apply] at hk
      linarith
  · rintro ⟨⟨hDual, hPi⟩, ⟨hPrice, hP⟩⟩ ((j | k) | (i | j))
    · simpa [sub_eq_add_neg] using hDual j
    · simpa using neg_le_neg (hPrice k)
    · simpa using hPi i
    · simpa using hP j

/-- Membership characterization of `P.subproblemRightPolyhedron` in terms of benchmark
feasibility. -/
theorem mem_subproblemRightPolyhedron_iff
    (P : MinimaxRegretLP nx np ny nd nf nh) (h₂ : (Fin nx ⊕ Fin ny) → ℝ) :
    h₂ ∈ P.subproblemRightPolyhedron ↔
      P.IsBenchmarkFeasible (h₂ ∘ Sum.inl) (h₂ ∘ Sum.inr) := by
  rw [MinimaxRegretLP.subproblemRightPolyhedron_def, Matrix.mem_halfspacePolyhedron_iff,
    MinimaxRegretLP.subproblemRightMatrix_def, MinimaxRegretLP.subproblemRightRhs_def,
    Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    have hTop : -(P.B *ᵥ (h₂ ∘ Sum.inl)) + -(P.C *ᵥ (h₂ ∘ Sum.inr)) ≤ -P.d := fun i ↦
      by simpa using h (.inl i)
    have hNonneg : 0 ≤ h₂ := fun r ↦ by
      have hr := h (.inr r)
      simpa using hr
    refine ⟨fun i ↦ ?_, fun i ↦ hNonneg (.inl i), fun j ↦ hNonneg (.inr j)⟩
    have hi := hTop i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  · rintro ⟨hBench, hX, hY⟩ (i | (i | j))
    · have hi := neg_le_neg (hBench i)
      simpa [add_comm, sub_eq_add_neg] using hi
    · simpa using hX i
    · simpa using hY j

/-- Membership characterization of `P.subproblemPolyhedron` in terms of dual multiplier, price,
and benchmark feasibility. -/
theorem mem_subproblemPolyhedron_iff
    (P : MinimaxRegretLP nx np ny nd nf nh) (v : SubproblemVar nd np nx ny) :
    v ∈ P.subproblemPolyhedron ↔
      P.IsDualMultiplierFeasible (subproblemP v) (subproblemPi v) ∧
        P.IsPriceFeasible (subproblemP v) ∧
        P.IsBenchmarkFeasible (subproblemXStar v) (subproblemYStar v) := by
  have hImg := Optimization.image_prodPolyhedronEquiv_fromBlocks
    P.subproblemLeftMatrix P.subproblemLeftRhs
    P.subproblemRightMatrix P.subproblemRightRhs
  have hMem : Optimization.prodPolyhedronEquiv (Fin nd ⊕ Fin np) (Fin nx ⊕ Fin ny) v ∈
      P.subproblemLeftPolyhedron ×ˢ P.subproblemRightPolyhedron ↔
        v ∈ P.subproblemPolyhedron := by
    rw [MinimaxRegretLP.subproblemLeftPolyhedron_def,
      MinimaxRegretLP.subproblemRightPolyhedron_def, ← hImg]
    exact (Optimization.prodPolyhedronEquiv
      (Fin nd ⊕ Fin np) (Fin nx ⊕ Fin ny)).injective.mem_set_image
  rw [← hMem, Set.mem_prod, Optimization.prodPolyhedronEquiv_apply,
    mem_subproblemLeftPolyhedron_iff, mem_subproblemRightPolyhedron_iff]
  exact and_assoc

/-- The block-diagonal subproblem matrix `P.subproblemMatrix` is line-free (pointed). -/
theorem isLineFreeMatrix_subproblemMatrix
    (P : MinimaxRegretLP nx np ny nd nf nh) :
    LinearProgramming.IsLineFreeMatrix P.subproblemMatrix := by
  rw [MinimaxRegretLP.subproblemMatrix_def]
  exact Optimization.isLineFreeMatrix_fromBlocks
    (LinearProgramming.isLineFreeMatrix_fromRows_neg_one _)
    (LinearProgramming.isLineFreeMatrix_fromRows_neg_one _)

/-- The subproblem polyhedron `P.subproblemPolyhedron` has finitely many extreme points. -/
theorem finite_extremePoints_subproblemPolyhedron
    (P : MinimaxRegretLP nx np ny nd nf nh) :
    (Set.extremePoints ℝ P.subproblemPolyhedron).Finite :=
  Optimization.finite_extremePoints_halfspacePolyhedron P.subproblemMatrix P.subproblemRhs

/-- Identification of `P.subproblemEval v x` with the separable block bilinear form in Konno's
bilinear polyhedral vertex theorem. -/
theorem subproblemEval_eq_bilinear
    (P : MinimaxRegretLP nx np ny nd nf nh)
    (v : SubproblemVar nd np nx ny) (x : Fin nx → ℝ) :
    P.subproblemEval v x =
      (Sum.elim (P.d - P.B *ᵥ x) (0 : Fin np → ℝ)) ⬝ᵥ (v ∘ Sum.inl) +
        (Sum.elim (-P.c) (0 : Fin ny → ℝ)) ⬝ᵥ (v ∘ Sum.inr) +
        (v ∘ Sum.inl) ⬝ᵥ
          ((Matrix.fromBlocks (0 : Matrix (Fin nd) (Fin nx) ℝ) 0 0 (-P.A)) *ᵥ (v ∘ Sum.inr)) := by
  have h1 : (Sum.elim (P.d - P.B *ᵥ x) (0 : Fin np → ℝ)) ⬝ᵥ (v ∘ Sum.inl) =
      (P.d - P.B *ᵥ x) ⬝ᵥ subproblemPi v := by
    simp [dotProduct, Fintype.sum_sum_type]
  have h2 : (Sum.elim (-P.c) (0 : Fin ny → ℝ)) ⬝ᵥ (v ∘ Sum.inr) =
      -(P.c ⬝ᵥ subproblemXStar v) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have h3 : (v ∘ Sum.inl) ⬝ᵥ
      ((Matrix.fromBlocks (0 : Matrix (Fin nd) (Fin nx) ℝ) 0 0 (-P.A)) *ᵥ (v ∘ Sum.inr)) =
      -(subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v)) := by
    simp [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec,
      dotProduct, Fintype.sum_sum_type]
    rfl
  rw [MinimaxRegretLP.subproblemEval_apply, h1, h2, h3]
  ring

/-- **Subproblem vertex attainment**: whenever both blocks of the subproblem polyhedron are
nonempty and the subproblem objective is bounded above, `P.subproblemEval · x` attains its global
maximum over `P.subproblemPolyhedron` at an extreme point of `P.subproblemPolyhedron`. -/
theorem exists_extremePoint_isMaxOn_subproblem
    (P : MinimaxRegretLP nx np ny nd nf nh) (x : Fin nx → ℝ)
    (hneL : P.subproblemLeftPolyhedron.Nonempty)
    (hneR : P.subproblemRightPolyhedron.Nonempty)
    (hbdd : BddAbove ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron)) :
    ∃ vStar ∈ Set.extremePoints ℝ P.subproblemPolyhedron,
      IsMaxOn (fun v ↦ P.subproblemEval v x) P.subproblemPolyhedron vStar := by
  let a₁ : Fin nd ⊕ Fin np → ℝ := Sum.elim (P.d - P.B *ᵥ x) 0
  let a₂ : Fin nx ⊕ Fin ny → ℝ := Sum.elim (-P.c) 0
  let Q : Matrix (Fin nd ⊕ Fin np) (Fin nx ⊕ Fin ny) ℝ := Matrix.fromBlocks 0 0 0 (-P.A)
  have hFun : (fun v ↦ P.subproblemEval v x) =
      fun v : SubproblemVar nd np nx ny ↦
        a₁ ⬝ᵥ (v ∘ Sum.inl) + a₂ ⬝ᵥ (v ∘ Sum.inr) + (v ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (v ∘ Sum.inr)) := by
    ext v
    exact subproblemEval_eq_bilinear P v x
  rw [hFun]
  exact Optimization.exists_extremePoint_isMaxOn_bilinear_sum
    hneL hneR
    (LinearProgramming.isLineFreeMatrix_fromRows_neg_one _)
    (LinearProgramming.isLineFreeMatrix_fromRows_neg_one _)
    (hFun ▸ hbdd)

/-- **Semi-infinite to finite vertex epigraph equivalence**: for any `x` and `η`, the semi-infinite
epigraph constraint `∀ v ∈ P.subproblemPolyhedron, P.subproblemEval v x ≤ η` holds if and only if
it holds on the finite set `Set.extremePoints ℝ P.subproblemPolyhedron`. -/
theorem isEpigraphFeasible_iff_forall_extremePoint
    (P : MinimaxRegretLP nx np ny nd nf nh) (x : Fin nx → ℝ) (η : ℝ)
    (hneL : P.subproblemLeftPolyhedron.Nonempty)
    (hneR : P.subproblemRightPolyhedron.Nonempty)
    (hbdd : BddAbove ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron)) :
    (∀ v ∈ P.subproblemPolyhedron, P.subproblemEval v x ≤ η) ↔
      (∀ v ∈ Set.extremePoints ℝ P.subproblemPolyhedron, P.subproblemEval v x ≤ η) := by
  refine ⟨fun h v hv ↦ h v (extremePoints_subset hv), fun h v hv ↦ ?_⟩
  obtain ⟨vStar, hvStarExt, hvStarMax⟩ :=
    exists_extremePoint_isMaxOn_subproblem P x hneL hneR hbdd
  exact le_trans (hvStarMax hv) (h vStar hvStarExt)

end SubproblemVertexTheory

namespace MinimaxRegretLP

section ObjectiveDefs

variable {nx np ny nd nf nh : ℕ} (P : MinimaxRegretLP nx np ny nd nf nh)

/-- Subproblem optimal value `sp(x)` at first-stage decision `x`. -/
noncomputable def spVal (x : Fin nx → ℝ) : ℝ :=
  sSup ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron)

lemma spVal_def (x : Fin nx → ℝ) :
    P.spVal x = sSup ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron) := rfl

@[simp, grind =] lemma spVal_apply (x : Fin nx → ℝ) :
    P.spVal x = sSup ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron) := rfl

/-- Total minimax regret objective `P.c ⬝ᵥ x + P.spVal x` at first-stage decision `x`. -/
noncomputable def totalObj (x : Fin nx → ℝ) : ℝ := P.c ⬝ᵥ x + P.spVal x

lemma totalObj_def (x : Fin nx → ℝ) : P.totalObj x = P.c ⬝ᵥ x + P.spVal x := rfl

@[simp, grind =] lemma totalObj_apply (x : Fin nx → ℝ) :
    P.totalObj x = P.c ⬝ᵥ x + P.spVal x := rfl

/-- Global optimal value of the minimax regret problem over first-stage feasible decisions. -/
noncomputable def epigraphOptVal : ℝ := sInf ((P.totalObj ·) '' {x | P.IsFirstStageFeasible x})

lemma epigraphOptVal_def :
    P.epigraphOptVal = sInf ((P.totalObj ·) '' {x | P.IsFirstStageFeasible x}) := rfl

end ObjectiveDefs

end MinimaxRegretLP

export MinimaxRegretLP (spVal totalObj epigraphOptVal)

section ThreeStageBridge

variable {nx np ny nd nf nh : ℕ}

/-- **Three-stage minimax regret equivalence**: under nonempty left and right subproblem blocks,
second-stage primal and dual feasibility for all feasible prices, benchmark boundedness below, and
subproblem boundedness above, `P.totalObj x` equals the exact three-stage minimax regret objective
`\sup_{p \in P} (c^T x + \inf_y p^T A y - \inf_{x*, y*} (c^T x* + p^T A y*))` of `\eqref{primal}`
and `\eqref{dualized}`. -/
theorem totalObj_eq_threeStageMinimaxRegret
    (P : MinimaxRegretLP nx np ny nd nf nh) (x : Fin nx → ℝ)
    (hneL : P.subproblemLeftPolyhedron.Nonempty)
    (hneR : P.subproblemRightPolyhedron.Nonempty)
    (hRec : ∀ p, P.IsPriceFeasible p →
      (∃ y, P.IsSecondStageFeasible x y) ∧ (∃ π, P.IsDualMultiplierFeasible p π))
    (hbddBench : ∀ p, P.IsPriceFeasible p →
      BddBelow ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ P.c ⬝ᵥ w.1 + p ⬝ᵥ (P.A *ᵥ w.2)) ''
        {w | P.IsBenchmarkFeasible w.1 w.2}))
    (hbddSub : BddAbove ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron)) :
    P.totalObj x =
      sSup ((fun p ↦ P.c ⬝ᵥ x +
        sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) -
        sInf ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ P.c ⬝ᵥ w.1 + p ⬝ᵥ (P.A *ᵥ w.2)) ''
          {w | P.IsBenchmarkFeasible w.1 w.2})) '' {p | P.IsPriceFeasible p}) := by
  let S_B : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) := {w | P.IsBenchmarkFeasible w.1 w.2}
  let F : (Fin np → ℝ) → ℝ := fun p ↦ P.c ⬝ᵥ x +
    sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) -
    sInf ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ P.c ⬝ᵥ w.1 + p ⬝ᵥ (P.A *ᵥ w.2)) '' S_B)
  obtain ⟨h₁, hh₁⟩ := hneL
  obtain ⟨h₂, hh₂⟩ := hneR
  obtain ⟨hDual0, hPi0⟩ := (mem_subproblemLeftPolyhedron_iff P h₁).mp hh₁
  have hB0 : P.IsBenchmarkFeasible (h₂ ∘ Sum.inl) (h₂ ∘ Sum.inr) :=
    (mem_subproblemRightPolyhedron_iff P h₂).mp hh₂
  have hBne : S_B.Nonempty := ⟨(h₂ ∘ Sum.inl, h₂ ∘ Sum.inr), hB0⟩
  have hPolyNe : P.subproblemPolyhedron.Nonempty :=
    ⟨subproblemVarOf (h₁ ∘ Sum.inl) (h₁ ∘ Sum.inr) (h₂ ∘ Sum.inl) (h₂ ∘ Sum.inr),
      (mem_subproblemPolyhedron_iff P _).mpr ⟨hDual0, hPi0, hB0⟩⟩
  have hFpLe : ∀ p, P.IsPriceFeasible p → F p ≤ P.totalObj x := by
    intro p hp
    obtain ⟨hP, hD⟩ := hRec p hp
    obtain ⟨hEqVal, _, πStar, _, _, hπStar, hπMax, _⟩ := secondStage_strong_duality P x p hP hD
    have hRef := primalMinimax_eq_reformulated P x p hBne (hbddBench p hp)
    change F p = sSup ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ P.c ⬝ᵥ x +
      sInf ((fun y ↦ p ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) -
      P.c ⬝ᵥ w.1 - p ⬝ᵥ (P.A *ᵥ w.2)) '' S_B) at hRef
    have hPiEq : sSup ((fun π ↦ (P.d - P.B *ᵥ x) ⬝ᵥ π) ''
        {π | P.IsDualMultiplierFeasible p π}) = (P.d - P.B *ᵥ x) ⬝ᵥ πStar :=
      (show IsGreatest ((fun π ↦ (P.d - P.B *ᵥ x) ⬝ᵥ π) ''
          {π | P.IsDualMultiplierFeasible p π}) ((P.d - P.B *ᵥ x) ⬝ᵥ πStar) from
        ⟨⟨πStar, hπStar, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact hπMax π' hπ'⟩).csSup_eq
    rw [hRef, hEqVal, hPiEq]
    refine csSup_le (hBne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    let v : SubproblemVar nd np nx ny := subproblemVarOf πStar p w.1 w.2
    have hvMem : v ∈ P.subproblemPolyhedron :=
      (mem_subproblemPolyhedron_iff P v).mpr ⟨hπStar, hp, hw⟩
    have hSubLe : P.subproblemEval v x ≤ P.spVal x :=
      le_csSup hbddSub ⟨v, hvMem, rfl⟩
    rw [MinimaxRegretLP.subproblemEval_apply, subproblemPi_subproblemVarOf,
      subproblemP_subproblemVarOf, subproblemXStar_subproblemVarOf,
      subproblemYStar_subproblemVarOf] at hSubLe
    dsimp only
    rw [MinimaxRegretLP.totalObj_apply]
    linarith
  have hFBdd : BddAbove (F '' {p | P.IsPriceFeasible p}) :=
    ⟨P.totalObj x, by rintro _ ⟨p, hp, rfl⟩; exact hFpLe p hp⟩
  refine le_antisymm ?_ (csSup_le ⟨F _, ⟨h₁ ∘ Sum.inr, hPi0, rfl⟩⟩ fun _ ⟨p, hp, hEq⟩ ↦
    hEq ▸ hFpLe p hp)
  rw [MinimaxRegretLP.totalObj_apply]
  have hSubUpper : P.spVal x ≤ sSup (F '' {p | P.IsPriceFeasible p}) - P.c ⬝ᵥ x := by
    refine csSup_le (hPolyNe.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hDual, hPrice, hBench⟩ := (mem_subproblemPolyhedron_iff P v).mp hv
    obtain ⟨⟨y0, hy0⟩, _⟩ := hRec (subproblemP v) hPrice
    have hPiLeSec : (P.d - P.B *ᵥ x) ⬝ᵥ subproblemPi v ≤
        sInf ((fun y ↦ subproblemP v ⬝ᵥ (P.A *ᵥ y)) '' {y | P.IsSecondStageFeasible x y}) :=
      le_csInf ⟨_, ⟨y0, hy0, rfl⟩⟩ fun _ ⟨y, hy, hEq⟩ ↦
        hEq ▸ secondStage_weak_duality P hy hDual
    have hBenchLe : sInf ((fun w : (Fin nx → ℝ) × (Fin ny → ℝ) ↦
          P.c ⬝ᵥ w.1 + subproblemP v ⬝ᵥ (P.A *ᵥ w.2)) '' S_B) ≤
        P.c ⬝ᵥ subproblemXStar v + subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) :=
      csInf_le (hbddBench (subproblemP v) hPrice)
        ⟨(subproblemXStar v, subproblemYStar v), hBench, rfl⟩
    have hFMem : F (subproblemP v) ≤ sSup (F '' {p | P.IsPriceFeasible p}) :=
      le_csSup hFBdd ⟨subproblemP v, hPrice, rfl⟩
    dsimp only
    rw [MinimaxRegretLP.subproblemEval_apply]
    dsimp only [F] at hFMem
    linarith
  linarith

end ThreeStageBridge
end Papers.arxiv_2407_17833
