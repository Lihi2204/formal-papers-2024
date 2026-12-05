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

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multicriteria Adjustable Regret Robust Optimization Model

This module formalizes the two-stage adjustable energy supply optimization model, cost regret and
carbon-constrained benchmark regret, and the scalarized `\varepsilon`-constraint MARO formulation
from `arXiv:2407.17833` under standard Lean axioms:

- **Two-stage adjustable energy supply model**: `TwoStageEnergyProblem` packaging first-stage
  design dimensions `d : Fin nd → ℝ`, second-stage operating controls `s : Fin ns → ℝ`,
  parameterized price uncertainty sets `uncertSet α : Set (Fin np → ℝ)`, linear constraints
  `A *ᵥ d + B *ᵥ s ≤ rhs`, price-dependent costs, and the investment/operational carbon emission
  decomposition `co2 d s = co2Inv d + co2Op d s`, together with pair feasibility, carbon
  feasibility, first-stage carbon feasibility, and relatively complete recourse.
- **Cost regret and carbon-constrained benchmark regret**: `minCost`, `costRegret`,
  `minCostCarbon`, `carbonConstrainedRegret`, nonnegativity, benchmark comparison
  `carbonConstrainedRegret ≤ costRegret`, and redundancy of the first-stage investment carbon
  bound under nonnegative operational emissions.
- **Scalarized `\varepsilon`-constraint problem and constraint MARO-efficiency**:
  `secondStageRegret`, `worstCaseRegret`, `optRegretVal`, `IsConstraintMAROOpt`, the worst-case
  regret guarantees `exists_control_le_worstCaseRegret` and
  `exists_control_le_optRegretVal_of_isConstraintMAROOpt`, and bridges to
  `Multiobjective.IsWeaklyEfficient` and `Multiobjective.IsEfficient`.

## Main declarations

- `TwoStageEnergyProblem`, `TwoStageEnergyProblem.co2`, `IsPairFeasible`, `IsCarbonFeasible`,
  `IsFirstStageCarbonFeasible`, `HasRelativelyCompleteRecourse`.
- `minCost`, `costRegret`, `minCostCarbon`, `carbonConstrainedRegret`, `costRegret_nonneg`,
  `carbonConstrainedRegret_nonneg`, `minCost_le_minCostCarbon`, `minCostCarbon_antitone`,
  `carbonConstrainedRegret_le_costRegret`,
  `isFirstStageCarbonFeasible_of_isCarbonFeasible_of_nonneg`.
- `secondStageRegret`, `worstCaseRegret`, `optRegretVal`, `secondStageCarbonRegret`,
  `worstCaseCarbonRegret`, `optCarbonRegretVal`, `secondStagePairRegret`, `worstCasePairRegret`,
  `secondStageCo2`, `worstCaseCo2`, `worstCaseCo2_eq_secondStageCo2`, `IsConstraintMAROOpt`,
  `isConstraintMAROOpt_of_worstCaseRegret_le_optRegretVal`,
  `costRegret_le_worstCaseRegret_of_isMinOn`, `exists_control_le_worstCaseRegret`,
  `exists_control_le_optRegretVal_of_isConstraintMAROOpt`,
  `isWeaklyEfficient_of_isConstraintMAROOpt`, `isWeaklyEfficient_pair_of_isConstraintMAROOpt`,
  `isWeaklyEfficient_epsConstraint_of_isConstraintMAROOpt`,
  `isEfficient_of_unique_isConstraintMAROOpt`.

## Source correspondence

Formalizes Sections 2 and 3 of `arXiv:2407.17833`
(`paper.tex`, lines 271–342, `\eqref{Palpha}` and `\eqref{Palphac}`).

## Formalization Notes

In `\eqref{Palphac}` (`paper.tex`, line 322), the constraint `co_2(d*, s*) ≤ c` appears inside the
baseline scalarized problem, whereas Section 4.4 (`paper.tex`, lines 521–527) clarifies that
`\eqref{Palphac}` compares against all pair-feasible benchmarks `(d*, s*)` (`costRegret`) and that
restricting `(d*, s*)` by `co_2(d*, s*) ≤ c` (`carbonConstrainedRegret`) is the modified
carbon-constrained benchmark variant studied separately. Both formulations are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2407_17833

open scoped Matrix

/-! ### Two-stage adjustable energy supply design model -/

section TwoStageModel

/-- Two-stage adjustable robust energy supply design problem with `m` linear constraints, `nd`
first-stage design variables, `ns` second-stage operating control variables, and `np` uncertain
resource prices. -/
@[ext]
structure TwoStageEnergyProblem (m nd ns np : ℕ) where
  /-- First-stage constraint matrix `A` acting on design vector `d`. -/
  A : Matrix (Fin m) (Fin nd) ℝ
  /-- Second-stage constraint matrix `B` acting on control vector `s`. -/
  B : Matrix (Fin m) (Fin ns) ℝ
  /-- Right-hand side vector `rhs` of the linear constraints `A *ᵥ d + B *ᵥ s ≤ rhs`. -/
  rhs : Fin m → ℝ
  /-- Annual cost function `costs p d s` under price scenario `p`. -/
  costs : (Fin np → ℝ) → (Fin nd → ℝ) → (Fin ns → ℝ) → ℝ
  /-- Investment (life-cycle) carbon emissions `co2Inv d` of design `d`. -/
  co2Inv : (Fin nd → ℝ) → ℝ
  /-- Operational carbon emissions `co2Op d s` of design `d` under controls `s`. -/
  co2Op : (Fin nd → ℝ) → (Fin ns → ℝ) → ℝ
  /-- Parameterized price uncertainty set `uncertSet α` of size `α`. -/
  uncertSet : ℝ → Set (Fin np → ℝ)

namespace TwoStageEnergyProblem

variable {m nd ns np : ℕ}

/-- Total carbon emissions `co2 prob d s = prob.co2Inv d + prob.co2Op d s`, decomposing annual
emissions into investment and operational components. -/
def co2 (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ) (s : Fin ns → ℝ) : ℝ :=
  prob.co2Inv d + prob.co2Op d s

/-- Definitional equality for `TwoStageEnergyProblem.co2`. -/
theorem co2_def (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ) (s : Fin ns → ℝ) :
    prob.co2 d s = prob.co2Inv d + prob.co2Op d s := rfl

/-- Evaluation lemma for `TwoStageEnergyProblem.co2`. -/
@[simp, grind =]
theorem co2_apply (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ) (s : Fin ns → ℝ) :
    prob.co2 d s = prob.co2Inv d + prob.co2Op d s := rfl

end TwoStageEnergyProblem

export TwoStageEnergyProblem (co2 co2_def co2_apply)

variable {m nd ns np : ℕ}

/-- Joint feasibility of a design `d` and second-stage control `s`: nonnegativity `0 ≤ d`, `0 ≤ s`
and satisfaction of the linear system constraints `prob.A *ᵥ d + prob.B *ᵥ s ≤ prob.rhs`. -/
def IsPairFeasible (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ)
    (s : Fin ns → ℝ) : Prop :=
  prob.A *ᵥ d + prob.B *ᵥ s ≤ prob.rhs ∧ 0 ≤ d ∧ 0 ≤ s

/-- Definitional equality for `IsPairFeasible`. -/
theorem isPairFeasible_def (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ)
    (s : Fin ns → ℝ) :
    IsPairFeasible prob d s = (prob.A *ᵥ d + prob.B *ᵥ s ≤ prob.rhs ∧ 0 ≤ d ∧ 0 ≤ s) := rfl

/-- Logical characterization of `IsPairFeasible`. -/
@[simp, grind =]
theorem isPairFeasible_iff {prob : TwoStageEnergyProblem m nd ns np} {d : Fin nd → ℝ}
    {s : Fin ns → ℝ} :
    IsPairFeasible prob d s ↔ prob.A *ᵥ d + prob.B *ᵥ s ≤ prob.rhs ∧ 0 ≤ d ∧ 0 ≤ s := Iff.rfl

/-- Carbon-constrained feasibility of `(d, s)` at limit `c`: pair feasibility together with
`prob.co2 d s ≤ c`. -/
def IsCarbonFeasible (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ) (d : Fin nd → ℝ)
    (s : Fin ns → ℝ) : Prop :=
  IsPairFeasible prob d s ∧ prob.co2 d s ≤ c

/-- Definitional equality for `IsCarbonFeasible`. -/
theorem isCarbonFeasible_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ) (d : Fin nd → ℝ)
    (s : Fin ns → ℝ) :
    IsCarbonFeasible prob c d s = (IsPairFeasible prob d s ∧ prob.co2 d s ≤ c) := rfl

/-- Logical characterization of `IsCarbonFeasible`. -/
@[simp, grind =]
theorem isCarbonFeasible_iff {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ} {d : Fin nd → ℝ}
    {s : Fin ns → ℝ} :
    IsCarbonFeasible prob c d s ↔ IsPairFeasible prob d s ∧ prob.co2 d s ≤ c := Iff.rfl

/-- Pair-feasibility projection for `IsCarbonFeasible`. -/
theorem IsCarbonFeasible.pairFeasible {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    {d : Fin nd → ℝ} {s : Fin ns → ℝ} (h : IsCarbonFeasible prob c d s) :
    IsPairFeasible prob d s := h.1

/-- Carbon-bound projection for `IsCarbonFeasible`. -/
theorem IsCarbonFeasible.co2_le {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    {d : Fin nd → ℝ} {s : Fin ns → ℝ} (h : IsCarbonFeasible prob c d s) : prob.co2 d s ≤ c :=
  h.2

/-- Monotonicity of `IsCarbonFeasible` in the carbon limit `c`. -/
theorem IsCarbonFeasible.mono_carbon {prob : TwoStageEnergyProblem m nd ns np} {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) {d : Fin nd → ℝ} {s : Fin ns → ℝ} (h : IsCarbonFeasible prob c₁ d s) :
    IsCarbonFeasible prob c₂ d s := ⟨h.1, le_trans h.2 hc⟩

/-- First-stage carbon feasibility of design `d` at carbon limit `c`: `0 ≤ d` and
`prob.co2Inv d ≤ c`. -/
def IsFirstStageCarbonFeasible (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (d : Fin nd → ℝ) : Prop :=
  0 ≤ d ∧ prob.co2Inv d ≤ c

/-- Definitional equality for `IsFirstStageCarbonFeasible`. -/
theorem isFirstStageCarbonFeasible_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (d : Fin nd → ℝ) : IsFirstStageCarbonFeasible prob c d = (0 ≤ d ∧ prob.co2Inv d ≤ c) := rfl

/-- Logical characterization of `IsFirstStageCarbonFeasible`. -/
@[simp, grind =]
theorem isFirstStageCarbonFeasible_iff {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    {d : Fin nd → ℝ} : IsFirstStageCarbonFeasible prob c d ↔ 0 ≤ d ∧ prob.co2Inv d ≤ c := Iff.rfl

/-- Monotonicity of `IsFirstStageCarbonFeasible` in the carbon limit `c`. -/
theorem IsFirstStageCarbonFeasible.mono_carbon {prob : TwoStageEnergyProblem m nd ns np}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {d : Fin nd → ℝ} (h : IsFirstStageCarbonFeasible prob c₁ d) :
    IsFirstStageCarbonFeasible prob c₂ d := ⟨h.1, le_trans h.2 hc⟩

/-- Relatively complete recourse at carbon limit `c`: every first-stage carbon-feasible design `d`
admits at least one carbon-feasible second-stage control `s`. -/
def HasRelativelyCompleteRecourse (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ) : Prop :=
  ∀ d, IsFirstStageCarbonFeasible prob c d → ∃ s, IsCarbonFeasible prob c d s

/-- Definitional equality for `HasRelativelyCompleteRecourse`. -/
theorem hasRelativelyCompleteRecourse_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ) :
    HasRelativelyCompleteRecourse prob c =
      (∀ d, IsFirstStageCarbonFeasible prob c d → ∃ s, IsCarbonFeasible prob c d s) := rfl

/-- Logical characterization of `HasRelativelyCompleteRecourse`. -/
@[simp, grind =]
theorem hasRelativelyCompleteRecourse_iff {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ} :
    HasRelativelyCompleteRecourse prob c ↔
      ∀ d, IsFirstStageCarbonFeasible prob c d → ∃ s, IsCarbonFeasible prob c d s := Iff.rfl

/-- Under `HasRelativelyCompleteRecourse prob c`, any first-stage carbon-feasible design `d` has a
nonempty second-stage carbon-feasible control set. -/
theorem HasRelativelyCompleteRecourse.nonempty_secondStage
    {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    (hrec : HasRelativelyCompleteRecourse prob c) {d : Fin nd → ℝ}
    (hd : IsFirstStageCarbonFeasible prob c d) : {s | IsCarbonFeasible prob c d s}.Nonempty :=
  hrec d hd

end TwoStageModel

/-! ### Cost regret and carbon-constrained benchmark regret -/

section RegretDefinitions

variable {m nd ns np : ℕ}

/-- Minimum achievable cost under price scenario `p` over all pair-feasible `(d*, s*)`. -/
noncomputable def minCost (prob : TwoStageEnergyProblem m nd ns np) (p : Fin np → ℝ) : ℝ :=
  sInf ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
    {z | IsPairFeasible prob z.1 z.2})

/-- Definitional equality for `minCost`. -/
theorem minCost_def (prob : TwoStageEnergyProblem m nd ns np) (p : Fin np → ℝ) : minCost prob p =
    sInf ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsPairFeasible prob z.1 z.2}) := rfl

/-- Cost regret `prob.costs p d s - minCost prob p` of `(d, s)` under price scenario `p`. -/
noncomputable def costRegret (prob : TwoStageEnergyProblem m nd ns np) (p : Fin np → ℝ)
    (d : Fin nd → ℝ) (s : Fin ns → ℝ) : ℝ :=
  prob.costs p d s - minCost prob p

/-- Definitional equality for `costRegret`. -/
theorem costRegret_def (prob : TwoStageEnergyProblem m nd ns np) (p : Fin np → ℝ)
    (d : Fin nd → ℝ) (s : Fin ns → ℝ) :
    costRegret prob p d s = prob.costs p d s - minCost prob p := rfl

/-- Minimum achievable cost under price scenario `p` over carbon-feasible `(d*, s*)` at carbon
limit `c`. -/
noncomputable def minCostCarbon (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) : ℝ :=
  sInf ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
    {z | IsCarbonFeasible prob c z.1 z.2})

/-- Definitional equality for `minCostCarbon`. -/
theorem minCostCarbon_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ) (p : Fin np → ℝ) :
    minCostCarbon prob c p = sInf ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsCarbonFeasible prob c z.1 z.2}) := rfl

/-- Carbon-constrained benchmark regret `prob.costs p d s - minCostCarbon prob c p`, comparing
against benchmarks `(d*, s*)` that also respect the carbon limit `c`. -/
noncomputable def carbonConstrainedRegret (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) (s : Fin ns → ℝ) : ℝ :=
  prob.costs p d s - minCostCarbon prob c p

/-- Definitional equality for `carbonConstrainedRegret`. -/
theorem carbonConstrainedRegret_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) (s : Fin ns → ℝ) :
    carbonConstrainedRegret prob c p d s = prob.costs p d s - minCostCarbon prob c p := rfl

/-- Cost regret is nonnegative for any pair-feasible `(d, s)` when the benchmark cost set is
bounded below. -/
theorem costRegret_nonneg {prob : TwoStageEnergyProblem m nd ns np} {p : Fin np → ℝ}
    {d : Fin nd → ℝ} {s : Fin ns → ℝ} (hfeas : IsPairFeasible prob d s)
    (hbdd : BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsPairFeasible prob z.1 z.2})) : 0 ≤ costRegret prob p d s := by
  rw [costRegret_def, sub_nonneg, minCost_def]; exact csInf_le hbdd ⟨(d, s), hfeas, rfl⟩

/-- Carbon-constrained regret is nonnegative for any carbon-feasible `(d, s)` when the
carbon-constrained benchmark cost set is bounded below. -/
theorem carbonConstrainedRegret_nonneg {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    {p : Fin np → ℝ} {d : Fin nd → ℝ} {s : Fin ns → ℝ} (hfeas : IsCarbonFeasible prob c d s)
    (hbdd : BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsCarbonFeasible prob c z.1 z.2})) : 0 ≤ carbonConstrainedRegret prob c p d s := by
  rw [carbonConstrainedRegret_def, sub_nonneg, minCostCarbon_def]
  exact csInf_le hbdd ⟨(d, s), hfeas, rfl⟩

/-- Restricting benchmark decisions to carbon-feasible pairs cannot decrease the minimum cost. -/
theorem minCost_le_minCostCarbon {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    {p : Fin np → ℝ}
    (hbdd : BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsPairFeasible prob z.1 z.2}))
    (hne : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c z.1 z.2}.Nonempty) :
    minCost prob p ≤ minCostCarbon prob c p := by
  rw [minCost_def, minCostCarbon_def]
  exact csInf_le_csInf hbdd (hne.image _) (Set.image_mono fun _ hz ↦ hz.1)

/-- Monotonicity (antitonicity) of `minCostCarbon` in the carbon limit `c`. -/
theorem minCostCarbon_antitone {prob : TwoStageEnergyProblem m nd ns np} {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) {p : Fin np → ℝ}
    (hbdd : BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsCarbonFeasible prob c₂ z.1 z.2}))
    (hne : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c₁ z.1 z.2}.Nonempty) :
    minCostCarbon prob c₂ p ≤ minCostCarbon prob c₁ p := by
  rw [minCostCarbon_def, minCostCarbon_def]
  exact csInf_le_csInf hbdd (hne.image _) (Set.image_mono fun _ hz ↦ hz.mono_carbon hc)

/-- Comparing against carbon-feasible benchmarks reduces regret relative to unconstrained
benchmarks. -/
theorem carbonConstrainedRegret_le_costRegret {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ}
    {p : Fin np → ℝ} {d : Fin nd → ℝ} {s : Fin ns → ℝ}
    (hbdd : BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsPairFeasible prob z.1 z.2}))
    (hne : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c z.1 z.2}.Nonempty) :
    carbonConstrainedRegret prob c p d s ≤ costRegret prob p d s := by
  rw [carbonConstrainedRegret_def, costRegret_def]
  exact sub_le_sub_left (minCost_le_minCostCarbon hbdd hne) (prob.costs p d s)

/-- When operational carbon emissions `prob.co2Op d s` are nonnegative, total carbon feasibility
`IsCarbonFeasible prob c d s` automatically implies first-stage carbon feasibility
`prob.co2Inv d ≤ c`. -/
theorem isFirstStageCarbonFeasible_of_isCarbonFeasible_of_nonneg
    {prob : TwoStageEnergyProblem m nd ns np} {c : ℝ} {d : Fin nd → ℝ} {s : Fin ns → ℝ}
    (hfeas : IsCarbonFeasible prob c d s) (hop : 0 ≤ prob.co2Op d s) :
    IsFirstStageCarbonFeasible prob c d := by
  refine ⟨hfeas.1.2.1, ?_⟩
  have hco2 := hfeas.2
  rw [co2_apply] at hco2
  linarith

end RegretDefinitions

/-! ### Scalarized `\varepsilon`-constraint problem and constraint MARO-efficiency -/

section ConstraintMARO

variable {m nd ns np : ℕ}

/-- Second-stage minimum cost regret at price scenario `p` and design `d` subject to the carbon
limit `c`. -/
noncomputable def secondStageRegret (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) : ℝ :=
  sInf ((costRegret prob p d ·) '' {s | IsCarbonFeasible prob c d s})

/-- Definitional equality for `secondStageRegret`. -/
theorem secondStageRegret_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) : secondStageRegret prob c p d =
      sInf ((costRegret prob p d ·) '' {s | IsCarbonFeasible prob c d s}) := rfl

/-- Worst-case second-stage cost regret of design `d` over the price uncertainty set
`prob.uncertSet α` at carbon limit `c`. -/
noncomputable def worstCaseRegret (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ)
    (d : Fin nd → ℝ) : ℝ :=
  sSup ((fun p ↦ secondStageRegret prob c p d) '' prob.uncertSet α)

/-- Definitional equality for `worstCaseRegret`. -/
theorem worstCaseRegret_def (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ) (d : Fin nd → ℝ) :
    worstCaseRegret prob α c d =
      sSup ((fun p ↦ secondStageRegret prob c p d) '' prob.uncertSet α) := rfl

/-- Optimal worst-case cost regret value of the scalarized `\varepsilon`-constraint problem over
first-stage carbon-feasible designs at uncertainty size `α` and carbon limit `c`. -/
noncomputable def optRegretVal (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ) : ℝ :=
  sInf ((worstCaseRegret prob α c ·) '' {d | IsFirstStageCarbonFeasible prob c d})

/-- Definitional equality for `optRegretVal`. -/
theorem optRegretVal_def (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ) :
    optRegretVal prob α c =
      sInf ((worstCaseRegret prob α c ·) '' {d | IsFirstStageCarbonFeasible prob c d}) := rfl

/-- Second-stage minimum carbon-constrained regret at price scenario `p` and design `d` subject to
carbon limit `c`. -/
noncomputable def secondStageCarbonRegret (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) : ℝ :=
  sInf ((carbonConstrainedRegret prob c p d ·) '' {s | IsCarbonFeasible prob c d s})

/-- Definitional equality for `secondStageCarbonRegret`. -/
theorem secondStageCarbonRegret_def (prob : TwoStageEnergyProblem m nd ns np) (c : ℝ)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) : secondStageCarbonRegret prob c p d =
      sInf ((carbonConstrainedRegret prob c p d ·) '' {s | IsCarbonFeasible prob c d s}) := rfl

/-- Worst-case carbon-constrained regret of design `d` over `prob.uncertSet α` at carbon limit
`c`. -/
noncomputable def worstCaseCarbonRegret (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ)
    (d : Fin nd → ℝ) : ℝ :=
  sSup ((fun p ↦ secondStageCarbonRegret prob c p d) '' prob.uncertSet α)

/-- Definitional equality for `worstCaseCarbonRegret`. -/
theorem worstCaseCarbonRegret_def (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ)
    (d : Fin nd → ℝ) : worstCaseCarbonRegret prob α c d =
      sSup ((fun p ↦ secondStageCarbonRegret prob c p d) '' prob.uncertSet α) := rfl

/-- Optimal worst-case carbon-constrained regret value over first-stage carbon-feasible designs at
uncertainty size `α` and carbon limit `c`. -/
noncomputable def optCarbonRegretVal (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ) : ℝ :=
  sInf ((worstCaseCarbonRegret prob α c ·) '' {d | IsFirstStageCarbonFeasible prob c d})

/-- Definitional equality for `optCarbonRegretVal`. -/
theorem optCarbonRegretVal_def (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ) :
    optCarbonRegretVal prob α c =
      sInf ((worstCaseCarbonRegret prob α c ·) ''
        {d | IsFirstStageCarbonFeasible prob c d}) := rfl

/-- Unconstrained-carbon second-stage minimum cost regret at price scenario `p` and design `d`. -/
noncomputable def secondStagePairRegret (prob : TwoStageEnergyProblem m nd ns np)
    (p : Fin np → ℝ) (d : Fin nd → ℝ) : ℝ :=
  sInf ((costRegret prob p d ·) '' {s | IsPairFeasible prob d s})

/-- Definitional equality for `secondStagePairRegret`. -/
theorem secondStagePairRegret_def (prob : TwoStageEnergyProblem m nd ns np) (p : Fin np → ℝ)
    (d : Fin nd → ℝ) : secondStagePairRegret prob p d =
      sInf ((costRegret prob p d ·) '' {s | IsPairFeasible prob d s}) := rfl

/-- Unconstrained-carbon worst-case cost regret of design `d` over `prob.uncertSet α`. -/
noncomputable def worstCasePairRegret (prob : TwoStageEnergyProblem m nd ns np) (α : ℝ)
    (d : Fin nd → ℝ) : ℝ :=
  sSup ((fun p ↦ secondStagePairRegret prob p d) '' prob.uncertSet α)

/-- Definitional equality for `worstCasePairRegret`. -/
theorem worstCasePairRegret_def (prob : TwoStageEnergyProblem m nd ns np) (α : ℝ)
    (d : Fin nd → ℝ) : worstCasePairRegret prob α d =
      sSup ((fun p ↦ secondStagePairRegret prob p d) '' prob.uncertSet α) := rfl

/-- Second-stage minimum carbon emissions of design `d` over pair-feasible controls `s`. -/
noncomputable def secondStageCo2 (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ) : ℝ :=
  sInf ((prob.co2 d ·) '' {s | IsPairFeasible prob d s})

/-- Definitional equality for `secondStageCo2`. -/
theorem secondStageCo2_def (prob : TwoStageEnergyProblem m nd ns np) (d : Fin nd → ℝ) :
    secondStageCo2 prob d = sInf ((prob.co2 d ·) '' {s | IsPairFeasible prob d s}) := rfl

/-- Worst-case second-stage minimum carbon emissions of design `d` over `prob.uncertSet α`. -/
noncomputable def worstCaseCo2 (prob : TwoStageEnergyProblem m nd ns np) (α : ℝ)
    (d : Fin nd → ℝ) : ℝ :=
  sSup ((fun _p ↦ secondStageCo2 prob d) '' prob.uncertSet α)

/-- Definitional equality for `worstCaseCo2`. -/
theorem worstCaseCo2_def (prob : TwoStageEnergyProblem m nd ns np) (α : ℝ) (d : Fin nd → ℝ) :
    worstCaseCo2 prob α d = sSup ((fun _p ↦ secondStageCo2 prob d) '' prob.uncertSet α) := rfl

/-- When `prob.uncertSet α` is nonempty, `worstCaseCo2 prob α d` equals `secondStageCo2 prob d`. -/
theorem worstCaseCo2_eq_secondStageCo2 {prob : TwoStageEnergyProblem m nd ns np} {α : ℝ}
    (hne : (prob.uncertSet α).Nonempty) (d : Fin nd → ℝ) :
    worstCaseCo2 prob α d = secondStageCo2 prob d := by
  rw [worstCaseCo2_def, hne.image_const, csSup_singleton]

/-- `d` is constraint MARO-optimal at uncertainty size `α` and carbon limit `c` if `d` is
first-stage carbon-feasible and minimizes `worstCaseRegret prob α c` over all first-stage
carbon-feasible designs. -/
def IsConstraintMAROOpt (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ)
    (d : Fin nd → ℝ) : Prop :=
  IsFirstStageCarbonFeasible prob c d ∧
    IsMinOn (worstCaseRegret prob α c) {d' | IsFirstStageCarbonFeasible prob c d'} d

/-- Definitional equality for `IsConstraintMAROOpt`. -/
theorem isConstraintMAROOpt_def (prob : TwoStageEnergyProblem m nd ns np) (α c : ℝ)
    (d : Fin nd → ℝ) : IsConstraintMAROOpt prob α c d =
      (IsFirstStageCarbonFeasible prob c d ∧
        IsMinOn (worstCaseRegret prob α c) {d' | IsFirstStageCarbonFeasible prob c d'} d) := rfl

/-- Logical characterization of `IsConstraintMAROOpt`. -/
@[simp, grind =]
theorem isConstraintMAROOpt_iff {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ}
    {d : Fin nd → ℝ} : IsConstraintMAROOpt prob α c d ↔
      IsFirstStageCarbonFeasible prob c d ∧
        IsMinOn (worstCaseRegret prob α c) {d' | IsFirstStageCarbonFeasible prob c d'} d :=
  Iff.rfl

/-- Any first-stage carbon-feasible design `d` whose worst-case regret is at most `optRegretVal`
(when `worstCaseRegret` is bounded below on first-stage carbon-feasible designs) is constraint
MARO-optimal. -/
theorem isConstraintMAROOpt_of_worstCaseRegret_le_optRegretVal
    {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ} {d : Fin nd → ℝ}
    (hd : IsFirstStageCarbonFeasible prob c d)
    (hbdd : BddBelow ((worstCaseRegret prob α c ·) '' {d' | IsFirstStageCarbonFeasible prob c d'}))
    (hle : worstCaseRegret prob α c d ≤ optRegretVal prob α c) :
    IsConstraintMAROOpt prob α c d :=
  ⟨hd, fun _d' hd' ↦ le_trans hle (csInf_le hbdd ⟨_d', hd', rfl⟩)⟩

/-- Any carbon-feasible control `s` attaining the second-stage regret infimum at `p ∈ uncertSet α`
satisfies `costRegret prob p d s ≤ worstCaseRegret prob α c d`. -/
theorem costRegret_le_worstCaseRegret_of_isMinOn {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ} {p : Fin np → ℝ} {s : Fin ns → ℝ}
    (hp : p ∈ prob.uncertSet α)
    (hbdd : BddAbove ((fun p' ↦ secondStageRegret prob c p' d) '' prob.uncertSet α))
    (hs : IsCarbonFeasible prob c d s)
    (hmin : IsMinOn (costRegret prob p d) {s' | IsCarbonFeasible prob c d s'} s) :
    costRegret prob p d s ≤ worstCaseRegret prob α c d := by
  have h1 : costRegret prob p d s ≤ secondStageRegret prob c p d := by
    rw [secondStageRegret_def]
    exact le_csInf ⟨_, ⟨s, hs, rfl⟩⟩ fun _ ⟨s', hs', h⟩ ↦ h ▸ hmin hs'
  exact le_trans h1 (le_csSup hbdd ⟨p, hp, rfl⟩)

/-- Worst-case regret control guarantee: for any design `d` and price scenario
`p ∈ prob.uncertSet α`, if the second-stage regret infimum is attained at some carbon-feasible
control, then that control `s` is pair-feasible, satisfies
`costRegret prob p d s ≤ worstCaseRegret prob α c d`, and satisfies `prob.co2 d s ≤ c`. -/
theorem exists_control_le_worstCaseRegret {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ}
    {p : Fin np → ℝ} (hp : p ∈ prob.uncertSet α)
    (hbdd : BddAbove ((fun p' ↦ secondStageRegret prob c p' d) '' prob.uncertSet α))
    (hatt : ∃ s ∈ {s' | IsCarbonFeasible prob c d s'},
      IsMinOn (costRegret prob p d) {s' | IsCarbonFeasible prob c d s'} s) :
    ∃ s, IsPairFeasible prob d s ∧ costRegret prob p d s ≤ worstCaseRegret prob α c d ∧
      prob.co2 d s ≤ c :=
  let ⟨s, hs, hmin⟩ := hatt
  ⟨s, hs.1, costRegret_le_worstCaseRegret_of_isMinOn hp hbdd hs hmin, hs.2⟩

/-- Optimal-value form of the constraint MARO-efficiency guarantee: under `IsConstraintMAROOpt`, the
attained second-stage control `s` satisfies `costRegret prob p d s ≤ optRegretVal prob α c`. -/
theorem exists_control_le_optRegretVal_of_isConstraintMAROOpt
    {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ} {d : Fin nd → ℝ}
    (hopt : IsConstraintMAROOpt prob α c d) {p : Fin np → ℝ} (hp : p ∈ prob.uncertSet α)
    (hbdd_p : BddAbove ((fun p' ↦ secondStageRegret prob c p' d) '' prob.uncertSet α))
    (hatt : ∃ s ∈ {s' | IsCarbonFeasible prob c d s'},
      IsMinOn (costRegret prob p d) {s' | IsCarbonFeasible prob c d s'} s) :
    ∃ s, IsPairFeasible prob d s ∧ costRegret prob p d s ≤ optRegretVal prob α c ∧
      prob.co2 d s ≤ c := by
  obtain ⟨s, hpair, hreg, hco2⟩ := exists_control_le_worstCaseRegret hp hbdd_p hatt
  have hval : worstCaseRegret prob α c d ≤ optRegretVal prob α c := by
    rw [optRegretVal_def]
    exact le_csInf ⟨_, ⟨d, hopt.1, rfl⟩⟩ fun _ ⟨d', hd', h⟩ ↦ h ▸ hopt.2 hd'
  exact ⟨s, hpair, le_trans hreg hval, hco2⟩

/-- Weak Pareto efficiency of a constraint MARO-optimal design `d` for the bi-objective
`(worstCaseRegret prob α c, worstCaseCo2 prob α)` on first-stage carbon-feasible designs. -/
theorem isWeaklyEfficient_of_isConstraintMAROOpt {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ} (hopt : IsConstraintMAROOpt prob α c d) :
    Multiobjective.IsWeaklyEfficient {d' | IsFirstStageCarbonFeasible prob c d'}
      (fun d' ↦ ![worstCaseRegret prob α c d', worstCaseCo2 prob α d']) d :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord 0 hopt.1 hopt.2

/-- Weak Pareto efficiency of a constraint MARO-optimal design `d` for the `c`-independent
bi-objective `(worstCasePairRegret prob α, worstCaseCo2 prob α)` when `worstCaseCo2 prob α d ≤ c`
and every competitor `d'` satisfies `c ≤ worstCaseCo2 prob α d'`. -/
theorem isWeaklyEfficient_pair_of_isConstraintMAROOpt {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ} (hopt : IsConstraintMAROOpt prob α c d)
    (hd_co2 : worstCaseCo2 prob α d ≤ c)
    (hcomp : ∀ d', IsFirstStageCarbonFeasible prob c d' → c ≤ worstCaseCo2 prob α d') :
    Multiobjective.IsWeaklyEfficient {d' | IsFirstStageCarbonFeasible prob c d'}
      (fun d' ↦ ![worstCasePairRegret prob α d', worstCaseCo2 prob α d']) d :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord 1 hopt.1
    fun d' hd' ↦ le_trans hd_co2 (hcomp d' hd')

/-- Weak Pareto efficiency on the `\varepsilon`-constraint feasible set
`{d' | IsFirstStageCarbonFeasible prob c d' ∧ worstCaseCo2 prob α d' ≤ c}`. -/
theorem isWeaklyEfficient_epsConstraint_of_isConstraintMAROOpt
    {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ} {d : Fin nd → ℝ}
    (hopt : IsConstraintMAROOpt prob α c d) (hd_co2 : worstCaseCo2 prob α d ≤ c) :
    Multiobjective.IsWeaklyEfficient
      {d' | IsFirstStageCarbonFeasible prob c d' ∧ worstCaseCo2 prob α d' ≤ c}
      (fun d' ↦ ![worstCaseRegret prob α c d', worstCaseCo2 prob α d']) d :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord 0 ⟨hopt.1, hd_co2⟩
    fun _ hd' ↦ hopt.2 hd'.1

/-- Strict Pareto efficiency (`Multiobjective.IsEfficient`) on the `\varepsilon`-constraint feasible
set `{d' | IsFirstStageCarbonFeasible prob c d' ∧ worstCaseCo2 prob α d' ≤ c}` when `d` is the
unique minimizer of `worstCaseRegret prob α c` on that set. -/
theorem isEfficient_of_unique_isConstraintMAROOpt {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ} (hopt : IsConstraintMAROOpt prob α c d)
    (hd_co2 : worstCaseCo2 prob α d ≤ c)
    (huniq : ∀ d', IsFirstStageCarbonFeasible prob c d' → worstCaseCo2 prob α d' ≤ c →
      d' ≠ d → worstCaseRegret prob α c d < worstCaseRegret prob α c d') :
    Multiobjective.IsEfficient
      {d' | IsFirstStageCarbonFeasible prob c d' ∧ worstCaseCo2 prob α d' ≤ c}
      (fun d' ↦ ![worstCaseRegret prob α c d', worstCaseCo2 prob α d']) d := by
  refine Multiobjective.isEfficient_of_strictMinOn_weightedObj (w := ![1, 0])
    ⟨hopt.1, hd_co2⟩ (fun i ↦ by fin_cases i <;> norm_num) fun d' hd' hne ↦ ?_
  simp only [Multiobjective.weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
  exact huniq d' hd'.1 hd'.2 hne

end ConstraintMARO

end Papers.arxiv_2407_17833
