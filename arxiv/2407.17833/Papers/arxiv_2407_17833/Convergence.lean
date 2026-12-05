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

public import Papers.arxiv_2407_17833.Algorithm
public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Finite Convergence of CG and C&CG Algorithms for Minimax Regret

Formalization of the semi-infinite epigraph reformulation, Constraint Generation (CG), and
Column-and-Constraint Generation (C&CG) finite convergence theorems from Appendix B.2–B.3 of
`arXiv:2407.17833` under standard Lean axioms:

- **Master problem predicates**: `MinimaxRegretLP.IsCGMasterFeasible`,
  `MinimaxRegretLP.IsCGMasterOptimal`, `MinimaxRegretLP.IsCCGMasterFeasible`,
  `MinimaxRegretLP.IsCCGMasterOptimal`.
- **Constraint Generation (CG) finite convergence**: `cgMaster_lower_bound`, `IsCGSequence`,
  `cg_finite_termination_and_eps_optimal`, `cg_last_iterate_eps_optimal_of_eq_ub`,
  `cg_exact_if_vertex_repeats`.
- **Column-and-Constraint Generation (C&CG) finite convergence and step bound**:
  `ccgMaster_lower_bound`, `IsCCGSequence`, `ccg_finite_termination_and_step_bound`.
- **Mixed-integer first-stage extension**: `MinimaxRegretLP.IsMixedIntFirstStageFeasible`,
  `MinimaxRegretLP.mixedIntEpigraphOptVal`, `MinimaxRegretLP.IsMixedIntCGMasterFeasible`,
  `MinimaxRegretLP.IsMixedIntCGMasterOptimal`, `MinimaxRegretLP.IsMixedIntCCGMasterFeasible`,
  `MinimaxRegretLP.IsMixedIntCCGMasterOptimal`, `IsMixedIntCGSequence`, `IsMixedIntCCGSequence`,
  `cg_ccg_mixedInteger_finite_termination`.

## Main declarations

- `IsCGMasterFeasible`, `IsCGMasterOptimal`, `cgMaster_lower_bound`, `IsCGSequence`,
  `cg_finite_termination_and_eps_optimal`, `cg_last_iterate_eps_optimal_of_eq_ub`,
  `cg_exact_if_vertex_repeats`.
- `IsCCGMasterFeasible`, `IsCCGMasterOptimal`, `ccgMaster_lower_bound`, `IsCCGSequence`,
  `ccg_finite_termination_and_step_bound`.
- `IsMixedIntFirstStageFeasible`, `mixedIntEpigraphOptVal`, `IsMixedIntCGMasterFeasible`,
  `IsMixedIntCGMasterOptimal`, `IsMixedIntCCGMasterFeasible`, `IsMixedIntCCGMasterOptimal`,
  `IsMixedIntCGSequence`, `IsMixedIntCCGSequence`, `cg_ccg_mixedInteger_finite_termination`.

## Source correspondence

Formalizes Appendix B.2 (`MP^{CG}(k)`, `MP^{C&CG}(k)`, Algorithm `\ref{alg:cg}`) and Appendix B.3
(Theorem `\ref{dualconv}`, Remark `\ref{primalcon}`, and the mixed-integer first-stage remark) of
`paper.tex` (lines 711–816).

## Formalization Notes

1. In Appendix B.2 (`paper.tex`, lines 736–741), the displayed formulation of `MP^{C&CG}(k)` omits
   the nonnegativity constraint `y_l ≥ 0` on recourse copies (present in `\eqref{primal}`, line
   678); `IsCCGMasterFeasible` restores `0 ≤ y` so second-stage weak duality holds against
   `π ≥ 0`.
2. In Algorithm `\ref{alg:cg}` (`paper.tex`, lines 747–764), `ub` tracks the running minimum
   objective across iterations rather than necessarily the objective at the last computed iterate
   `x_k`, and the loop increments `k` before returning `x_k`; `IsCGSequence` and `IsCCGSequence`
   track the incumbent index `inc t ≤ t` attaining `ub t`, with
   `cg_last_iterate_eps_optimal_of_eq_ub` recovering last-iterate `\varepsilon`-optimality
   when `totalObj P (x T) = ub T`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2407_17833

namespace MinimaxRegretLP

section MasterDefs

variable {nx np ny nd nf nh : ℕ} (P : MinimaxRegretLP nx np ny nd nf nh)

/-- Master feasibility for the Constraint Generation (CG) master problem on `V`:
`x` is first-stage feasible and `P.subproblemEval v x ≤ η` for all `v ∈ V`. -/
def IsCGMasterFeasible (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsFirstStageFeasible x ∧ ∀ v ∈ V, P.subproblemEval v x ≤ η

lemma isCGMasterFeasible_def (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsCGMasterFeasible V x η =
      (P.IsFirstStageFeasible x ∧ ∀ v ∈ V, P.subproblemEval v x ≤ η) := rfl

@[simp, grind =] lemma isCGMasterFeasible_iff {V : Set (SubproblemVar nd np nx ny)}
    {x : Fin nx → ℝ} {η : ℝ} :
    P.IsCGMasterFeasible V x η ↔
      P.IsFirstStageFeasible x ∧ ∀ v ∈ V, P.subproblemEval v x ≤ η := .rfl

/-- Master optimality for the CG master problem on `V`: `(x, η)` is CG master feasible and
minimizes `P.c ⬝ᵥ x' + η'`. -/
def IsCGMasterOptimal (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsCGMasterFeasible V x η ∧
    ∀ x' η', P.IsCGMasterFeasible V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η'

lemma isCGMasterOptimal_def (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsCGMasterOptimal V x η =
      (P.IsCGMasterFeasible V x η ∧
        ∀ x' η', P.IsCGMasterFeasible V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η') := rfl

@[simp, grind =] lemma isCGMasterOptimal_iff {V : Set (SubproblemVar nd np nx ny)}
    {x : Fin nx → ℝ} {η : ℝ} :
    P.IsCGMasterOptimal V x η ↔
      P.IsCGMasterFeasible V x η ∧
        ∀ x' η', P.IsCGMasterFeasible V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η' := .rfl

/-- Master feasibility for the Column-and-Constraint Generation (C&CG) master problem on `V`
(with recourse nonnegativity `0 ≤ y` restored): `x` is first-stage feasible and for each `v ∈ V`
there exists `y ≥ 0` with `P.d ≤ P.B *ᵥ x + P.C *ᵥ y` and
`subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -`
`subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η`. -/
def IsCCGMasterFeasible (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsFirstStageFeasible x ∧
    ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧
      subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
        subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η

lemma isCCGMasterFeasible_def (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsCCGMasterFeasible V x η =
      (P.IsFirstStageFeasible x ∧
        ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧
          subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
            subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η) := rfl

@[simp, grind =] lemma isCCGMasterFeasible_iff {V : Set (SubproblemVar nd np nx ny)}
    {x : Fin nx → ℝ} {η : ℝ} :
    P.IsCCGMasterFeasible V x η ↔
      P.IsFirstStageFeasible x ∧
        ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧
          subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
            subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η := .rfl

/-- Master optimality for the C&CG master problem on `V`: `(x, η)` is C&CG master feasible and
minimizes `P.c ⬝ᵥ x' + η'`. -/
def IsCCGMasterOptimal (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsCCGMasterFeasible V x η ∧
    ∀ x' η', P.IsCCGMasterFeasible V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η'

lemma isCCGMasterOptimal_def (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsCCGMasterOptimal V x η =
      (P.IsCCGMasterFeasible V x η ∧
        ∀ x' η', P.IsCCGMasterFeasible V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η') := rfl

@[simp, grind =] lemma isCCGMasterOptimal_iff {V : Set (SubproblemVar nd np nx ny)}
    {x : Fin nx → ℝ} {η : ℝ} :
    P.IsCCGMasterOptimal V x η ↔
      P.IsCCGMasterFeasible V x η ∧
        ∀ x' η', P.IsCCGMasterFeasible V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η' := .rfl

/-- Mixed-integer first-stage feasibility restricting integer coordinates `I : Set (Fin nx)`. -/
def IsMixedIntFirstStageFeasible (I : Set (Fin nx)) (x : Fin nx → ℝ) : Prop :=
  P.IsFirstStageFeasible x ∧ x ∈ mixedIntPoints I

lemma isMixedIntFirstStageFeasible_def (I : Set (Fin nx)) (x : Fin nx → ℝ) :
    P.IsMixedIntFirstStageFeasible I x =
      (P.IsFirstStageFeasible x ∧ x ∈ mixedIntPoints I) := rfl

@[simp, grind =] lemma isMixedIntFirstStageFeasible_iff {I : Set (Fin nx)} {x : Fin nx → ℝ} :
    P.IsMixedIntFirstStageFeasible I x ↔
      P.IsFirstStageFeasible x ∧ x ∈ mixedIntPoints I := .rfl

/-- Global optimal value of the mixed-integer minimax regret problem. -/
noncomputable def mixedIntEpigraphOptVal (I : Set (Fin nx)) : ℝ :=
  sInf ((P.totalObj ·) '' {x | P.IsMixedIntFirstStageFeasible I x})

lemma mixedIntEpigraphOptVal_def (I : Set (Fin nx)) :
    P.mixedIntEpigraphOptVal I =
      sInf ((P.totalObj ·) '' {x | P.IsMixedIntFirstStageFeasible I x}) := rfl

/-- Mixed-integer CG master feasibility on `V` with integer-constrained coordinates `I`. -/
def IsMixedIntCGMasterFeasible (I : Set (Fin nx)) (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsMixedIntFirstStageFeasible I x ∧ ∀ v ∈ V, P.subproblemEval v x ≤ η

lemma isMixedIntCGMasterFeasible_def (I : Set (Fin nx))
    (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsMixedIntCGMasterFeasible I V x η =
      (P.IsMixedIntFirstStageFeasible I x ∧ ∀ v ∈ V, P.subproblemEval v x ≤ η) := rfl

@[simp, grind =] lemma isMixedIntCGMasterFeasible_iff {I : Set (Fin nx)}
    {V : Set (SubproblemVar nd np nx ny)} {x : Fin nx → ℝ} {η : ℝ} :
    P.IsMixedIntCGMasterFeasible I V x η ↔
      P.IsMixedIntFirstStageFeasible I x ∧ ∀ v ∈ V, P.subproblemEval v x ≤ η := .rfl

/-- Mixed-integer CG master optimality on `V` with integer-constrained coordinates `I`. -/
def IsMixedIntCGMasterOptimal (I : Set (Fin nx)) (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsMixedIntCGMasterFeasible I V x η ∧
    ∀ x' η', P.IsMixedIntCGMasterFeasible I V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η'

lemma isMixedIntCGMasterOptimal_def (I : Set (Fin nx))
    (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsMixedIntCGMasterOptimal I V x η =
      (P.IsMixedIntCGMasterFeasible I V x η ∧
        ∀ x' η', P.IsMixedIntCGMasterFeasible I V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η') := rfl

@[simp, grind =] lemma isMixedIntCGMasterOptimal_iff {I : Set (Fin nx)}
    {V : Set (SubproblemVar nd np nx ny)} {x : Fin nx → ℝ} {η : ℝ} :
    P.IsMixedIntCGMasterOptimal I V x η ↔
      P.IsMixedIntCGMasterFeasible I V x η ∧
        ∀ x' η', P.IsMixedIntCGMasterFeasible I V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η' := .rfl

/-- Mixed-integer C&CG master feasibility on `V` with integer-constrained coordinates `I`. -/
def IsMixedIntCCGMasterFeasible (I : Set (Fin nx)) (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsMixedIntFirstStageFeasible I x ∧
    ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧
      subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
        subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η

lemma isMixedIntCCGMasterFeasible_def (I : Set (Fin nx))
    (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsMixedIntCCGMasterFeasible I V x η =
      (P.IsMixedIntFirstStageFeasible I x ∧
        ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧
          subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
            subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η) := rfl

@[simp, grind =] lemma isMixedIntCCGMasterFeasible_iff {I : Set (Fin nx)}
    {V : Set (SubproblemVar nd np nx ny)} {x : Fin nx → ℝ} {η : ℝ} :
    P.IsMixedIntCCGMasterFeasible I V x η ↔
      P.IsMixedIntFirstStageFeasible I x ∧
        ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x + P.C *ᵥ y ∧
          subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
            subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η := .rfl

/-- Mixed-integer C&CG master optimality on `V` with integer-constrained coordinates `I`. -/
def IsMixedIntCCGMasterOptimal (I : Set (Fin nx)) (V : Set (SubproblemVar nd np nx ny))
    (x : Fin nx → ℝ) (η : ℝ) : Prop :=
  P.IsMixedIntCCGMasterFeasible I V x η ∧
    ∀ x' η', P.IsMixedIntCCGMasterFeasible I V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η'

lemma isMixedIntCCGMasterOptimal_def (I : Set (Fin nx))
    (V : Set (SubproblemVar nd np nx ny)) (x : Fin nx → ℝ) (η : ℝ) :
    P.IsMixedIntCCGMasterOptimal I V x η =
      (P.IsMixedIntCCGMasterFeasible I V x η ∧
        ∀ x' η', P.IsMixedIntCCGMasterFeasible I V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η') := rfl

@[simp, grind =] lemma isMixedIntCCGMasterOptimal_iff {I : Set (Fin nx)}
    {V : Set (SubproblemVar nd np nx ny)} {x : Fin nx → ℝ} {η : ℝ} :
    P.IsMixedIntCCGMasterOptimal I V x η ↔
      P.IsMixedIntCCGMasterFeasible I V x η ∧
        ∀ x' η', P.IsMixedIntCCGMasterFeasible I V x' η' → P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η' := .rfl

end MasterDefs

end MinimaxRegretLP

export MinimaxRegretLP (IsCGMasterFeasible IsCGMasterOptimal IsCCGMasterFeasible
  IsCCGMasterOptimal IsMixedIntFirstStageFeasible mixedIntEpigraphOptVal
  IsMixedIntCGMasterFeasible IsMixedIntCGMasterOptimal IsMixedIntCCGMasterFeasible
  IsMixedIntCCGMasterOptimal)

section AlgorithmSequencesAndConvergence

variable {nx np ny nd nf nh : ℕ}

private lemma spVal_eq_of_isMaxOn
    (P : MinimaxRegretLP nx np ny nd nf nh)
    {x : Fin nx → ℝ} {vStar : SubproblemVar nd np nx ny}
    (hvMem : vStar ∈ P.subproblemPolyhedron)
    (hvMax : IsMaxOn (fun v ↦ P.subproblemEval v x) P.subproblemPolyhedron vStar) :
    P.spVal x = P.subproblemEval vStar x := by
  rw [MinimaxRegretLP.spVal_apply]
  exact (show IsGreatest ((fun v ↦ P.subproblemEval v x) '' P.subproblemPolyhedron)
    (P.subproblemEval vStar x) from
    ⟨⟨vStar, hvMem, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hvMax hw⟩).csSup_eq

private lemma subproblemEval_le_spVal
    (P : MinimaxRegretLP nx np ny nd nf nh)
    {x : Fin nx → ℝ} {v : SubproblemVar nd np nx ny}
    (hbdd : BddAbove ((fun w ↦ P.subproblemEval w x) '' P.subproblemPolyhedron))
    (hv : v ∈ P.subproblemPolyhedron) :
    P.subproblemEval v x ≤ P.spVal x :=
  le_csSup hbdd ⟨v, hv, rfl⟩

private lemma bddBelow_restrictedTotalObj_of_cg
    (P : MinimaxRegretLP nx np ny nd nf nh) (Q : (Fin nx → ℝ) → Prop)
    {V : Set (SubproblemVar nd np nx ny)} (hV : V ⊆ P.subproblemPolyhedron)
    {x : Fin nx → ℝ} {η : ℝ}
    (hMin : ∀ x' η', Q x' → (∀ w ∈ V, P.subproblemEval w x' ≤ η') →
      P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η')
    (hbdd : ∀ x', Q x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    BddBelow ((P.totalObj ·) '' {x' | Q x'}) := by
  refine ⟨P.c ⬝ᵥ x + η, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact hMin x' (P.spVal x') hx' fun w hw ↦ subproblemEval_le_spVal P (hbdd x' hx') (hV hw)

/-- **CG master lower bound**: for any `V ⊆ P.subproblemPolyhedron`, an optimal solution `(x, η)`
of `MP^{CG}(V)` yields a valid lower bound `P.c ⬝ᵥ x + η ≤ P.epigraphOptVal`. -/
theorem cgMaster_lower_bound
    (P : MinimaxRegretLP nx np ny nd nf nh)
    {V : Set (SubproblemVar nd np nx ny)} (hV : V ⊆ P.subproblemPolyhedron)
    {x : Fin nx → ℝ} {η : ℝ} (hOpt : P.IsCGMasterOptimal V x η)
    (hne : {x' | P.IsFirstStageFeasible x'}.Nonempty)
    (hbdd : ∀ x', P.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    P.c ⬝ᵥ x + η ≤ P.epigraphOptVal := by
  rw [MinimaxRegretLP.epigraphOptVal_def]
  refine le_csInf (hne.image P.totalObj) ?_
  rintro _ ⟨x', hx', rfl⟩
  exact hOpt.2 x' (P.spVal x') ⟨hx', fun w hw ↦ subproblemEval_le_spVal P (hbdd x' hx') (hV hw)⟩

/-- Repaired incumbent-tracking Constraint Generation (CG) sequence for `P` with tolerance `ε ≥ 0`.
At step `t`, `(x t, η t)` solves `MP^{CG}(t)` on `{v l | l ≤ t}`, `v (t + 1)` is an extreme point
of `P.subproblemPolyhedron` solving `SP(x t)`, `P.c ⬝ᵥ x t + η t ≤ lb t ≤ P.epigraphOptVal`, and
`inc t ≤ t` attains `ub t = P.totalObj (x (inc t)) ≤ P.totalObj (x t)`. -/
structure IsCGSequence
    (P : MinimaxRegretLP nx np ny nd nf nh) (ε : ℝ)
    (x : ℕ → Fin nx → ℝ) (η : ℕ → ℝ)
    (v : ℕ → SubproblemVar nd np nx ny)
    (lb ub : ℕ → ℝ) (inc : ℕ → ℕ) : Prop where
  eps_nonneg : 0 ≤ ε
  v0_mem : v 0 ∈ P.subproblemPolyhedron
  master_opt : ∀ t, P.IsCGMasterOptimal {w | ∃ l ≤ t, v l = w} (x t) (η t)
  sub_ext : ∀ t, v (t + 1) ∈ Set.extremePoints ℝ P.subproblemPolyhedron
  sub_max : ∀ t, IsMaxOn (fun w ↦ P.subproblemEval w (x t)) P.subproblemPolyhedron (v (t + 1))
  obj_le_lb : ∀ t, P.c ⬝ᵥ x t + η t ≤ lb t
  lb_le_opt : ∀ t, lb t ≤ P.epigraphOptVal
  inc_le : ∀ t, inc t ≤ t
  ub_eq_inc : ∀ t, ub t = P.totalObj (x (inc t))
  ub_le_obj : ∀ t, ub t ≤ P.totalObj (x t)

private lemma cg_cuttingPlane_core
    (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
    {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
    {v : ℕ → SubproblemVar nd np nx ny}
    {lb ub : ℕ → ℝ}
    (heps : 0 ≤ ε)
    (hCutFeas : ∀ t, ∀ l ≤ t, P.subproblemEval (v l) (x t) ≤ η t)
    (hSubExt : ∀ t, v (t + 1) ∈ Set.extremePoints ℝ P.subproblemPolyhedron)
    (hSubMax : ∀ t, IsMaxOn (fun w ↦ P.subproblemEval w (x t)) P.subproblemPolyhedron (v (t + 1)))
    (hObjLb : ∀ t, P.c ⬝ᵥ x t + η t ≤ lb t)
    (hUbObj : ∀ t, ub t ≤ P.totalObj (x t)) :
    let nonterm : Set ℕ := {t | ¬ (ub t - lb t ≤ ε)}
    Set.InjOn (fun t ↦ v (t + 1)) nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
      ∃ T ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard, ub T - lb T ≤ ε := by
  refine Optimization.cuttingPlane_finite_termination
    (finite_extremePoints_subproblemPolyhedron P) P.subproblemEval x η
    (fun t ↦ v (t + 1)) (fun t ↦ ub t - lb t ≤ ε) ?_ ?_
  · intro s t hst _
    exact hCutFeas t (s + 1) hst
  · intro t ht
    refine ⟨hSubExt t, ?_⟩
    have hGap : ε < ub t - lb t := lt_of_not_ge ht
    have hSp : P.spVal (x t) = P.subproblemEval (v (t + 1)) (x t) :=
      spVal_eq_of_isMaxOn P (extremePoints_subset (hSubExt t)) (hSubMax t)
    have h1 := hObjLb t
    have h2 := hUbObj t
    rw [MinimaxRegretLP.totalObj_apply, hSp] at h2
    linarith

private lemma eps_optimal_of_bounds
    (P : MinimaxRegretLP nx np ny nd nf nh) (Q : (Fin nx → ℝ) → Prop)
    {x : Fin nx → ℝ} {lb ub ε : ℝ}
    (hx : Q x) (hBdd : BddBelow ((P.totalObj ·) '' {x' | Q x'}))
    (hGap : ub - lb ≤ ε) (hLb : lb ≤ sInf ((P.totalObj ·) '' {x' | Q x'}))
    (hUb : P.totalObj x ≤ ub) :
    Q x ∧ sInf ((P.totalObj ·) '' {x' | Q x'}) ≤ P.totalObj x ∧
      P.totalObj x ≤ sInf ((P.totalObj ·) '' {x' | Q x'}) + ε :=
  ⟨hx, csInf_le hBdd ⟨x, hx, rfl⟩, by linarith⟩

/-- **Finite convergence and incumbent `ε`-optimality of CG**:
1. Non-terminal steps `{t | ¬ (ub t - lb t ≤ ε)}` are injective under `fun t ↦ v (t + 1)` into
   `Set.extremePoints ℝ P.subproblemPolyhedron`, finite, and bounded in cardinality by
   `(Set.extremePoints ℝ P.subproblemPolyhedron).ncard`.
2. Termination `ub T - lb T ≤ ε` holds at some step
   `T ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard`.
3. At any terminated step `T`, the incumbent `x (inc T)` is first-stage feasible and `ε`-optimal
   for `P.epigraphOptVal`. -/
theorem cg_finite_termination_and_eps_optimal
    (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
    {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
    {v : ℕ → SubproblemVar nd np nx ny}
    {lb ub : ℕ → ℝ} {inc : ℕ → ℕ}
    (seq : IsCGSequence P ε x η v lb ub inc)
    (hbdd : ∀ x', P.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    let nonterm : Set ℕ := {t | ¬ (ub t - lb t ≤ ε)}
    Set.InjOn (fun t ↦ v (t + 1)) nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
      (∃ T ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard, ub T - lb T ≤ ε) ∧
      (∀ T, ub T - lb T ≤ ε →
        P.IsFirstStageFeasible (x (inc T)) ∧
          P.epigraphOptVal ≤ P.totalObj (x (inc T)) ∧
          P.totalObj (x (inc T)) ≤ P.epigraphOptVal + ε) := by
  have hCore := cg_cuttingPlane_core P seq.eps_nonneg
    (fun t l hl ↦ (seq.master_opt t).1.2 (v l) ⟨l, hl, rfl⟩)
    seq.sub_ext seq.sub_max seq.obj_le_lb seq.ub_le_obj
  refine ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, fun T hTerm ↦ ?_⟩
  have hV0Sub : {w | ∃ l ≤ 0, v l = w} ⊆ P.subproblemPolyhedron := fun w ⟨l, hl, hEq⟩ ↦
    hEq ▸ Nat.eq_zero_of_le_zero hl ▸ seq.v0_mem
  exact eps_optimal_of_bounds P P.IsFirstStageFeasible (seq.master_opt (inc T)).1.1
    (bddBelow_restrictedTotalObj_of_cg P P.IsFirstStageFeasible hV0Sub
      (fun x' η' hx' hCuts ↦ (seq.master_opt 0).2 x' η' ⟨hx', hCuts⟩) hbdd)
    hTerm (seq.lb_le_opt T) (seq.ub_eq_inc T ▸ le_rfl)

/-- Last-iterate `ε`-optimality of CG at any terminated step `T` where `P.totalObj (x T) = ub T`. -/
theorem cg_last_iterate_eps_optimal_of_eq_ub
    (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
    {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
    {v : ℕ → SubproblemVar nd np nx ny}
    {lb ub : ℕ → ℝ} {inc : ℕ → ℕ}
    (seq : IsCGSequence P ε x η v lb ub inc)
    (hbdd : ∀ x', P.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron))
    {T : ℕ} (hTerm : ub T - lb T ≤ ε) (hEqUb : P.totalObj (x T) = ub T) :
    P.IsFirstStageFeasible (x T) ∧
      P.epigraphOptVal ≤ P.totalObj (x T) ∧
      P.totalObj (x T) ≤ P.epigraphOptVal + ε := by
  have hV0Sub : {w | ∃ l ≤ 0, v l = w} ⊆ P.subproblemPolyhedron := fun w ⟨l, hl, hEq⟩ ↦
    hEq ▸ Nat.eq_zero_of_le_zero hl ▸ seq.v0_mem
  exact eps_optimal_of_bounds P P.IsFirstStageFeasible (seq.master_opt T).1.1
    (bddBelow_restrictedTotalObj_of_cg P P.IsFirstStageFeasible hV0Sub
      (fun x' η' hx' hCuts ↦ (seq.master_opt 0).2 x' η' ⟨hx', hCuts⟩) hbdd)
    hTerm (seq.lb_le_opt T) (le_of_eq hEqUb)

/-- Exact global optimality of `x T` in CG whenever the subproblem vertex `v (T + 1)` already
appeared among `{v l | l ≤ T}`. -/
theorem cg_exact_if_vertex_repeats
    (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
    {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
    {v : ℕ → SubproblemVar nd np nx ny}
    {lb ub : ℕ → ℝ} {inc : ℕ → ℕ}
    (seq : IsCGSequence P ε x η v lb ub inc)
    (hbdd : ∀ x', P.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron))
    {T l : ℕ} (hl : l ≤ T) (hRep : v (T + 1) = v l) :
    P.IsFirstStageFeasible (x T) ∧ P.totalObj (x T) = P.epigraphOptVal := by
  have hFeas : P.IsFirstStageFeasible (x T) := (seq.master_opt T).1.1
  have hV0Sub : {w | ∃ k ≤ 0, v k = w} ⊆ P.subproblemPolyhedron := fun w ⟨k, hk, hEq⟩ ↦
    hEq ▸ Nat.eq_zero_of_le_zero hk ▸ seq.v0_mem
  have hBddBelow : BddBelow ((P.totalObj ·) '' {x' | P.IsFirstStageFeasible x'}) :=
    bddBelow_restrictedTotalObj_of_cg P P.IsFirstStageFeasible hV0Sub
      (fun x' η' hx' hCuts ↦ (seq.master_opt 0).2 x' η' ⟨hx', hCuts⟩) hbdd
  have hOptLe : P.epigraphOptVal ≤ P.totalObj (x T) :=
    csInf_le hBddBelow ⟨x T, hFeas, rfl⟩
  have hSp : P.spVal (x T) = P.subproblemEval (v (T + 1)) (x T) :=
    spVal_eq_of_isMaxOn P (extremePoints_subset (seq.sub_ext T)) (seq.sub_max T)
  have hCut : P.subproblemEval (v l) (x T) ≤ η T :=
    (seq.master_opt T).1.2 (v l) ⟨l, hl, rfl⟩
  have hLeOpt : P.totalObj (x T) ≤ P.epigraphOptVal := by
    rw [MinimaxRegretLP.totalObj_apply, hSp, hRep]
    linarith [seq.obj_le_lb T, seq.lb_le_opt T]
  exact ⟨hFeas, le_antisymm hLeOpt hOptLe⟩

private lemma ccg_spVal_recourse_of_relCompleteRecourse
    (P : MinimaxRegretLP nx np ny nd nf nh)
    {V : Set (SubproblemVar nd np nx ny)} (hV : V ⊆ P.subproblemPolyhedron)
    {x' : Fin nx → ℝ} (hRec : ∃ y, P.IsSecondStageFeasible x' y)
    (hbdd : BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    ∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x' + P.C *ᵥ y ∧
      subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
        subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ P.spVal x' := by
  intro v hv
  have hvPoly := (mem_subproblemPolyhedron_iff P v).mp (hV hv)
  obtain ⟨_, yStar, πStar, hyStar, _, hπStar, _, hEq⟩ :=
    secondStage_strong_duality P x' (subproblemP v) hRec ⟨subproblemPi v, hvPoly.1⟩
  let v' : SubproblemVar nd np nx ny :=
    subproblemVarOf πStar (subproblemP v) (subproblemXStar v) (subproblemYStar v)
  have hv'Mem : v' ∈ P.subproblemPolyhedron :=
    (mem_subproblemPolyhedron_iff P v').mpr ⟨hπStar, hvPoly.2.1, hvPoly.2.2⟩
  have hEvalLe : P.subproblemEval v' x' ≤ P.spVal x' :=
    subproblemEval_le_spVal P hbdd hv'Mem
  refine ⟨yStar, hyStar.2, hyStar.1, ?_⟩
  have hEvalEq : P.subproblemEval v' x' =
      subproblemP v ⬝ᵥ (P.A *ᵥ yStar) - P.c ⬝ᵥ subproblemXStar v -
        subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) := by
    simp [v', hEq]
  linarith

private lemma bddBelow_restrictedTotalObj_of_ccg
    (P : MinimaxRegretLP nx np ny nd nf nh) (Q : (Fin nx → ℝ) → Prop)
    (hrcr : ∀ x', Q x' → ∃ y, P.IsSecondStageFeasible x' y)
    {V : Set (SubproblemVar nd np nx ny)} (hV : V ⊆ P.subproblemPolyhedron)
    {x : Fin nx → ℝ} {η : ℝ}
    (hMin : ∀ x' η', Q x' →
      (∀ v ∈ V, ∃ y : Fin ny → ℝ, 0 ≤ y ∧ P.d ≤ P.B *ᵥ x' + P.C *ᵥ y ∧
        subproblemP v ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar v -
          subproblemP v ⬝ᵥ (P.A *ᵥ subproblemYStar v) ≤ η') →
      P.c ⬝ᵥ x + η ≤ P.c ⬝ᵥ x' + η')
    (hbdd : ∀ x', Q x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    BddBelow ((P.totalObj ·) '' {x' | Q x'}) := by
  refine ⟨P.c ⬝ᵥ x + η, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact hMin x' (P.spVal x') hx'
    (ccg_spVal_recourse_of_relCompleteRecourse P hV (hrcr x' hx') (hbdd x' hx'))

/-- **C&CG master lower bound**: under relatively complete recourse, for any
`V ⊆ P.subproblemPolyhedron`, an optimal solution `(x, η)` of `MP^{C&CG}(V)` yields a valid lower
bound `P.c ⬝ᵥ x + η ≤ P.epigraphOptVal`. -/
theorem ccgMaster_lower_bound
    (P : MinimaxRegretLP nx np ny nd nf nh)
    (hrcr : P.HasRelativelyCompleteRecourse)
    {V : Set (SubproblemVar nd np nx ny)} (hV : V ⊆ P.subproblemPolyhedron)
    {x : Fin nx → ℝ} {η : ℝ} (hOpt : P.IsCCGMasterOptimal V x η)
    (hne : {x' | P.IsFirstStageFeasible x'}.Nonempty)
    (hbdd : ∀ x', P.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    P.c ⬝ᵥ x + η ≤ P.epigraphOptVal := by
  rw [MinimaxRegretLP.epigraphOptVal_def]
  refine le_csInf (hne.image P.totalObj) ?_
  rintro _ ⟨x', hx', rfl⟩
  exact hOpt.2 x' (P.spVal x')
    ⟨hx', ccg_spVal_recourse_of_relCompleteRecourse P hV (hrcr x' hx') (hbdd x' hx')⟩

/-- Repaired incumbent-tracking Column-and-Constraint Generation (C&CG) sequence for `P` with
tolerance `ε ≥ 0`. -/
structure IsCCGSequence
    (P : MinimaxRegretLP nx np ny nd nf nh) (ε : ℝ)
    (x : ℕ → Fin nx → ℝ) (η : ℕ → ℝ)
    (v : ℕ → SubproblemVar nd np nx ny)
    (lb ub : ℕ → ℝ) (inc : ℕ → ℕ) : Prop where
  eps_nonneg : 0 ≤ ε
  v0_mem : v 0 ∈ P.subproblemPolyhedron
  master_opt : ∀ t, P.IsCCGMasterOptimal {w | ∃ l ≤ t, v l = w} (x t) (η t)
  sub_ext : ∀ t, v (t + 1) ∈ Set.extremePoints ℝ P.subproblemPolyhedron
  sub_max : ∀ t, IsMaxOn (fun w ↦ P.subproblemEval w (x t)) P.subproblemPolyhedron (v (t + 1))
  obj_le_lb : ∀ t, P.c ⬝ᵥ x t + η t ≤ lb t
  lb_le_opt : ∀ t, lb t ≤ P.epigraphOptVal
  inc_le : ∀ t, inc t ≤ t
  ub_eq_inc : ∀ t, ub t = P.totalObj (x (inc t))
  ub_le_obj : ∀ t, ub t ≤ P.totalObj (x t)

private noncomputable def pCutEval
    (P : MinimaxRegretLP nx np ny nd nf nh) (p : Fin np → ℝ) (x : Fin nx → ℝ) : ℝ :=
  sSup ((fun w ↦ P.subproblemEval w x) '' {w ∈ P.subproblemPolyhedron | subproblemP w = p})

private lemma ccg_cuttingPlane_core
    (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
    {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
    {v : ℕ → SubproblemVar nd np nx ny}
    {lb ub : ℕ → ℝ}
    (heps : 0 ≤ ε)
    (hCutFeas : ∀ t, ∀ l ≤ t, ∃ y : Fin ny → ℝ,
      0 ≤ y ∧ P.d ≤ P.B *ᵥ x t + P.C *ᵥ y ∧
        subproblemP (v l) ⬝ᵥ (P.A *ᵥ y) - P.c ⬝ᵥ subproblemXStar (v l) -
          subproblemP (v l) ⬝ᵥ (P.A *ᵥ subproblemYStar (v l)) ≤ η t)
    (hSubExt : ∀ t, v (t + 1) ∈ Set.extremePoints ℝ P.subproblemPolyhedron)
    (hSubMax : ∀ t, IsMaxOn (fun w ↦ P.subproblemEval w (x t)) P.subproblemPolyhedron (v (t + 1)))
    (hObjLb : ∀ t, P.c ⬝ᵥ x t + η t ≤ lb t)
    (hUbObj : ∀ t, ub t ≤ P.totalObj (x t)) :
    let nonterm : Set ℕ := {t | ¬ (ub t - lb t ≤ ε)}
    Set.InjOn (fun t ↦ subproblemP (v (t + 1))) nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
      (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ≤
        (Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
      ∃ T ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard,
        ub T - lb T ≤ ε := by
  have hPoolFin : (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).Finite :=
    (finite_extremePoints_subproblemPolyhedron P).image subproblemP
  have hCore := Optimization.cuttingPlane_finite_termination
    hPoolFin (pCutEval P) x η (fun t ↦ subproblemP (v (t + 1))) (fun t ↦ ub t - lb t ≤ ε) ?_ ?_
  · refine ⟨hCore.1, hCore.2.1, hCore.2.2.1,
      Set.ncard_image_le (finite_extremePoints_subproblemPolyhedron P), hCore.2.2.2⟩
  · intro s t hst _
    obtain ⟨y, hyNonneg, hyCon, hyEta⟩ := hCutFeas t (s + 1) hst
    have hyFeas : P.IsSecondStageFeasible (x t) y := ⟨hyCon, hyNonneg⟩
    let Sp : Set (SubproblemVar nd np nx ny) :=
      {w ∈ P.subproblemPolyhedron | subproblemP w = subproblemP (v (s + 1))}
    have hSpNe : ((fun w ↦ P.subproblemEval w (x t)) '' Sp).Nonempty :=
      ⟨P.subproblemEval (v (s + 1)) (x t), v (s + 1),
        ⟨extremePoints_subset (hSubExt s), rfl⟩, rfl⟩
    refine csSup_le hSpNe ?_
    rintro _ ⟨w, ⟨hwPoly, hwP⟩, rfl⟩
    have hwFeas := (mem_subproblemPolyhedron_iff P w).mp hwPoly
    have hWeak : (P.d - P.B *ᵥ x t) ⬝ᵥ subproblemPi w ≤
        subproblemP (v (s + 1)) ⬝ᵥ (P.A *ᵥ y) := by
      rw [← hwP]
      exact secondStage_weak_duality P hyFeas hwFeas.1
    have hvPoly := (mem_subproblemPolyhedron_iff P (v (s + 1))).mp
      (extremePoints_subset (hSubExt s))
    let w' : SubproblemVar nd np nx ny :=
      subproblemVarOf (subproblemPi (v (s + 1))) (subproblemP (v (s + 1)))
        (subproblemXStar w) (subproblemYStar w)
    have hw'Mem : w' ∈ P.subproblemPolyhedron :=
      (mem_subproblemPolyhedron_iff P w').mpr ⟨hvPoly.1, hvPoly.2.1, hwFeas.2.2⟩
    have hMaxS : P.subproblemEval w' (x s) ≤ P.subproblemEval (v (s + 1)) (x s) :=
      hSubMax s hw'Mem
    have hBench :
        -P.c ⬝ᵥ subproblemXStar w - subproblemP (v (s + 1)) ⬝ᵥ (P.A *ᵥ subproblemYStar w) ≤
          -P.c ⬝ᵥ subproblemXStar (v (s + 1)) -
            subproblemP (v (s + 1)) ⬝ᵥ (P.A *ᵥ subproblemYStar (v (s + 1))) := by
      rw [MinimaxRegretLP.subproblemEval_apply, subproblemPi_subproblemVarOf,
        subproblemP_subproblemVarOf, subproblemXStar_subproblemVarOf,
        subproblemYStar_subproblemVarOf, MinimaxRegretLP.subproblemEval_apply] at hMaxS
      simp only [sub_eq_add_neg, neg_dotProduct] at hMaxS ⊢
      linarith
    dsimp only
    rw [MinimaxRegretLP.subproblemEval_apply, hwP]
    simp only [sub_eq_add_neg, neg_dotProduct] at hWeak hBench hyEta ⊢
    linarith
  · intro t ht
    refine ⟨⟨v (t + 1), hSubExt t, rfl⟩, ?_⟩
    have hGap : ε < ub t - lb t := lt_of_not_ge ht
    have hSp : P.spVal (x t) = P.subproblemEval (v (t + 1)) (x t) :=
      spVal_eq_of_isMaxOn P (extremePoints_subset (hSubExt t)) (hSubMax t)
    have h1 := hObjLb t
    have h2 := hUbObj t
    rw [MinimaxRegretLP.totalObj_apply, hSp] at h2
    have hLt : η t < P.subproblemEval (v (t + 1)) (x t) := by linarith
    have hCutEq :
        pCutEval P (subproblemP (v (t + 1))) (x t) = P.subproblemEval (v (t + 1)) (x t) := by
      refine (show IsGreatest ((fun w ↦ P.subproblemEval w (x t)) ''
          {w ∈ P.subproblemPolyhedron | subproblemP w = subproblemP (v (t + 1))})
          (P.subproblemEval (v (t + 1)) (x t)) from ?_).csSup_eq
      refine ⟨⟨v (t + 1), ⟨extremePoints_subset (hSubExt t), rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨w, ⟨hwPoly, _⟩, rfl⟩
      exact hSubMax t hwPoly
    linarith

/-- **Finite convergence and `p`-projection step bound for C&CG**:
1. Non-terminal steps `{t | ¬ (ub t - lb t ≤ ε)}` are injective under
   `fun t ↦ subproblemP (v (t + 1))` into
   `subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron`,
   finite, and bounded in cardinality by
   `(subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ≤`
   `(Set.extremePoints ℝ P.subproblemPolyhedron).ncard`.
2. Termination `ub T - lb T ≤ ε` holds at some step
   `T ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard`.
3. Under relatively complete recourse and subproblem upper boundedness, at any terminated step `T`,
   the incumbent `x (inc T)` is first-stage feasible and `ε`-optimal for `P.epigraphOptVal`. -/
theorem ccg_finite_termination_and_step_bound
    (P : MinimaxRegretLP nx np ny nd nf nh) {ε : ℝ}
    {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
    {v : ℕ → SubproblemVar nd np nx ny}
    {lb ub : ℕ → ℝ} {inc : ℕ → ℕ}
    (seq : IsCCGSequence P ε x η v lb ub inc)
    (hrcr : P.HasRelativelyCompleteRecourse)
    (hbdd : ∀ x', P.IsFirstStageFeasible x' →
      BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) :
    let nonterm : Set ℕ := {t | ¬ (ub t - lb t ≤ ε)}
    Set.InjOn (fun t ↦ subproblemP (v (t + 1))) nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
      (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ≤
        (Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
      (∃ T ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard,
        ub T - lb T ≤ ε) ∧
      (∀ T, ub T - lb T ≤ ε →
        P.IsFirstStageFeasible (x (inc T)) ∧
          P.epigraphOptVal ≤ P.totalObj (x (inc T)) ∧
          P.totalObj (x (inc T)) ≤ P.epigraphOptVal + ε) := by
  have hCore := ccg_cuttingPlane_core P seq.eps_nonneg
    (fun t l hl ↦ (seq.master_opt t).1.2 (v l) ⟨l, hl, rfl⟩)
    seq.sub_ext seq.sub_max seq.obj_le_lb seq.ub_le_obj
  refine ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2, fun T hTerm ↦ ?_⟩
  have hV0Sub : {w | ∃ l ≤ 0, v l = w} ⊆ P.subproblemPolyhedron := fun w ⟨l, hl, hEq⟩ ↦
    hEq ▸ Nat.eq_zero_of_le_zero hl ▸ seq.v0_mem
  exact eps_optimal_of_bounds P P.IsFirstStageFeasible (seq.master_opt (inc T)).1.1
    (bddBelow_restrictedTotalObj_of_ccg P P.IsFirstStageFeasible hrcr hV0Sub
      (fun x' η' hx' hCuts ↦ (seq.master_opt 0).2 x' η' ⟨hx', hCuts⟩) hbdd)
    hTerm (seq.lb_le_opt T) (seq.ub_eq_inc T ▸ le_rfl)

/-- Repaired incumbent-tracking CG sequence for mixed-integer first-stage coordinates `I`. -/
structure IsMixedIntCGSequence
    (P : MinimaxRegretLP nx np ny nd nf nh) (I : Set (Fin nx)) (ε : ℝ)
    (x : ℕ → Fin nx → ℝ) (η : ℕ → ℝ)
    (v : ℕ → SubproblemVar nd np nx ny)
    (lb ub : ℕ → ℝ) (inc : ℕ → ℕ) : Prop where
  eps_nonneg : 0 ≤ ε
  v0_mem : v 0 ∈ P.subproblemPolyhedron
  master_opt : ∀ t, P.IsMixedIntCGMasterOptimal I {w | ∃ l ≤ t, v l = w} (x t) (η t)
  sub_ext : ∀ t, v (t + 1) ∈ Set.extremePoints ℝ P.subproblemPolyhedron
  sub_max : ∀ t, IsMaxOn (fun w ↦ P.subproblemEval w (x t)) P.subproblemPolyhedron (v (t + 1))
  obj_le_lb : ∀ t, P.c ⬝ᵥ x t + η t ≤ lb t
  lb_le_opt : ∀ t, lb t ≤ P.mixedIntEpigraphOptVal I
  inc_le : ∀ t, inc t ≤ t
  ub_eq_inc : ∀ t, ub t = P.totalObj (x (inc t))
  ub_le_obj : ∀ t, ub t ≤ P.totalObj (x t)

/-- Repaired incumbent-tracking C&CG sequence for mixed-integer first-stage coordinates `I`. -/
structure IsMixedIntCCGSequence
    (P : MinimaxRegretLP nx np ny nd nf nh) (I : Set (Fin nx)) (ε : ℝ)
    (x : ℕ → Fin nx → ℝ) (η : ℕ → ℝ)
    (v : ℕ → SubproblemVar nd np nx ny)
    (lb ub : ℕ → ℝ) (inc : ℕ → ℕ) : Prop where
  eps_nonneg : 0 ≤ ε
  v0_mem : v 0 ∈ P.subproblemPolyhedron
  master_opt : ∀ t, P.IsMixedIntCCGMasterOptimal I {w | ∃ l ≤ t, v l = w} (x t) (η t)
  sub_ext : ∀ t, v (t + 1) ∈ Set.extremePoints ℝ P.subproblemPolyhedron
  sub_max : ∀ t, IsMaxOn (fun w ↦ P.subproblemEval w (x t)) P.subproblemPolyhedron (v (t + 1))
  obj_le_lb : ∀ t, P.c ⬝ᵥ x t + η t ≤ lb t
  lb_le_opt : ∀ t, lb t ≤ P.mixedIntEpigraphOptVal I
  inc_le : ∀ t, inc t ≤ t
  ub_eq_inc : ∀ t, ub t = P.totalObj (x (inc t))
  ub_le_obj : ∀ t, ub t ≤ P.totalObj (x t)

/-- **Mixed-integer first-stage finite convergence for CG and C&CG**: when first-stage feasibility
is intersected with `mixedIntPoints I`, both CG and C&CG terminate within the exact same finite
vertex / `p`-projection step bounds and achieve `ε`-optimality on `P.mixedIntEpigraphOptVal I`. -/
theorem cg_ccg_mixedInteger_finite_termination
    (P : MinimaxRegretLP nx np ny nd nf nh) (I : Set (Fin nx)) :
    (∀ {ε : ℝ} {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
        {v : ℕ → SubproblemVar nd np nx ny} {lb ub : ℕ → ℝ} {inc : ℕ → ℕ},
      IsMixedIntCGSequence P I ε x η v lb ub inc →
      (∀ x', P.IsMixedIntFirstStageFeasible I x' →
        BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) →
      let nonterm : Set ℕ := {t | ¬ (ub t - lb t ≤ ε)}
      Set.InjOn (fun t ↦ v (t + 1)) nonterm ∧
        nonterm.Finite ∧
        nonterm.ncard ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
        (∃ T ≤ (Set.extremePoints ℝ P.subproblemPolyhedron).ncard, ub T - lb T ≤ ε) ∧
        (∀ T, ub T - lb T ≤ ε →
          P.IsMixedIntFirstStageFeasible I (x (inc T)) ∧
            P.mixedIntEpigraphOptVal I ≤ P.totalObj (x (inc T)) ∧
            P.totalObj (x (inc T)) ≤ P.mixedIntEpigraphOptVal I + ε)) ∧
    (∀ {ε : ℝ} {x : ℕ → Fin nx → ℝ} {η : ℕ → ℝ}
        {v : ℕ → SubproblemVar nd np nx ny} {lb ub : ℕ → ℝ} {inc : ℕ → ℕ},
      IsMixedIntCCGSequence P I ε x η v lb ub inc →
      (∀ x', P.IsMixedIntFirstStageFeasible I x' → ∃ y, P.IsSecondStageFeasible x' y) →
      (∀ x', P.IsMixedIntFirstStageFeasible I x' →
        BddAbove ((fun w ↦ P.subproblemEval w x') '' P.subproblemPolyhedron)) →
      let nonterm : Set ℕ := {t | ¬ (ub t - lb t ≤ ε)}
      Set.InjOn (fun t ↦ subproblemP (v (t + 1))) nonterm ∧
        nonterm.Finite ∧
        nonterm.ncard ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
        (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard ≤
          (Set.extremePoints ℝ P.subproblemPolyhedron).ncard ∧
        (∃ T ≤ (subproblemP '' Set.extremePoints ℝ P.subproblemPolyhedron).ncard,
          ub T - lb T ≤ ε) ∧
        (∀ T, ub T - lb T ≤ ε →
          P.IsMixedIntFirstStageFeasible I (x (inc T)) ∧
            P.mixedIntEpigraphOptVal I ≤ P.totalObj (x (inc T)) ∧
            P.totalObj (x (inc T)) ≤ P.mixedIntEpigraphOptVal I + ε)) := by
  refine ⟨?_, ?_⟩
  · intro ε x η v lb ub inc seq hbdd
    have hCore := cg_cuttingPlane_core P seq.eps_nonneg
      (fun t l hl ↦ (seq.master_opt t).1.2 (v l) ⟨l, hl, rfl⟩)
      seq.sub_ext seq.sub_max seq.obj_le_lb seq.ub_le_obj
    refine ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, fun T hTerm ↦ ?_⟩
    have hV0Sub : {w | ∃ l ≤ 0, v l = w} ⊆ P.subproblemPolyhedron := fun w ⟨l, hl, hEq⟩ ↦
      hEq ▸ Nat.eq_zero_of_le_zero hl ▸ seq.v0_mem
    exact eps_optimal_of_bounds P (P.IsMixedIntFirstStageFeasible I) (seq.master_opt (inc T)).1.1
      (bddBelow_restrictedTotalObj_of_cg P (P.IsMixedIntFirstStageFeasible I) hV0Sub
        (fun x' η' hx' hCuts ↦ (seq.master_opt 0).2 x' η' ⟨hx', hCuts⟩) hbdd)
      hTerm (seq.lb_le_opt T) (seq.ub_eq_inc T ▸ le_rfl)
  · intro ε x η v lb ub inc seq hrcr hbdd
    have hCore := ccg_cuttingPlane_core P seq.eps_nonneg
      (fun t l hl ↦ (seq.master_opt t).1.2 (v l) ⟨l, hl, rfl⟩)
      seq.sub_ext seq.sub_max seq.obj_le_lb seq.ub_le_obj
    refine ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2, fun T hTerm ↦ ?_⟩
    have hV0Sub : {w | ∃ l ≤ 0, v l = w} ⊆ P.subproblemPolyhedron := fun w ⟨l, hl, hEq⟩ ↦
      hEq ▸ Nat.eq_zero_of_le_zero hl ▸ seq.v0_mem
    exact eps_optimal_of_bounds P (P.IsMixedIntFirstStageFeasible I) (seq.master_opt (inc T)).1.1
      (bddBelow_restrictedTotalObj_of_ccg P (P.IsMixedIntFirstStageFeasible I) hrcr hV0Sub
        (fun x' η' hx' hCuts ↦ (seq.master_opt 0).2 x' η' ⟨hx', hCuts⟩) hbdd)
      hTerm (seq.lb_le_opt T) (seq.ub_eq_inc T ▸ le_rfl)

end AlgorithmSequencesAndConvergence

end Papers.arxiv_2407_17833
