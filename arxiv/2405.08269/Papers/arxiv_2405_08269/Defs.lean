module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On saturation of the
   discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces",
   arXiv:2405.08269, https://arxiv.org/abs/2405.08269. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for Nonlinear Tikhonov Regularization and the Discrepancy Principle

This module defines the variational setup, parameter-choice rules, structural operator
assumptions, and uniform worst-case convergence rates studied in Qinian Jin's paper
*On saturation of the discrepancy principle for nonlinear Tikhonov regularization in Hilbert
spaces* (`arXiv:2405.08269`).

## Main declarations

* `Papers.arxiv_2405_08269.tikhonovFunctional`: the nonlinear Tikhonov functional
  `x ↦ ‖F x - yDelta‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2`.
* `Papers.arxiv_2405_08269.IsMinNormSolution`: an `xStar`-minimum-norm solution `xDag` of
  `F x = y` in `domF`.
* `Papers.arxiv_2405_08269.IsTikhonovMinimizer`: a global minimizer of the Tikhonov functional
  over `domF`.
* `Papers.arxiv_2405_08269.SatisfiesDiscrepancyPrinciple`: Morozov's discrepancy principle
  `‖F (xReg alpha yDelta) - yDelta‖ = tau * delta`.
* `Papers.arxiv_2405_08269.sequentialGrid` and
  `Papers.arxiv_2405_08269.SatisfiesSequentialDiscrepancyPrinciple`: the geometric grid
  `{alpha0 * gamma ^ j | j : ℕ}` and the sequential discrepancy principle.
* `Papers.arxiv_2405_08269.SatisfiesRangeCondition`: the local Fréchet-derivative range
  factorization `F' x = F' z ∘L R` with `‖id - R‖ ≤ kappa0 * ‖x - z‖` on `Metric.ball xDag rho`.
* `Papers.arxiv_2405_08269.SatisfiesImageCondition`: the local Fréchet-derivative image
  factorization `F' x = S ∘L F' z` with `‖id - S‖ ≤ kappa1 * ‖x - z‖` on `Metric.ball xDag rho`.
* `Papers.arxiv_2405_08269.SatisfiesLipschitzFDeriv`: local Lipschitz continuity of the
  Fréchet derivative `F'` on `Metric.ball xDag rho`.
* `Papers.arxiv_2405_08269.HasUniformRateLittleOSqrt`: uniform `o(delta^(1/2))` worst-case
  convergence rate as `delta → 0⁺` over all perturbations `‖yDelta - y‖ ≤ delta`.

## Source correspondence

* Equations (1)–(3) (Section 1).
* Rule 1 (Section 1): `SatisfiesDiscrepancyPrinciple`.
* Assumption 1 (Section 2): `SatisfiesRangeCondition`.
* Assumption 2 (Section 2): `SatisfiesImageCondition`.
* Rule 2 (Section 2): `sequentialGrid`, `SatisfiesSequentialDiscrepancyPrinciple`.
* Assumption 3 (Section 2): `SatisfiesLipschitzFDeriv`.
* Equations (8) and (13) (Section 2): `HasUniformRateLittleOSqrt`.
-/

public section

namespace Papers.arxiv_2405_08269

open Filter Topology
open scoped Asymptotics

section Tikhonov

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- The nonlinear Tikhonov regularization objective
`‖F x - yDelta‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2` with initial guess `xStar`, noisy data `yDelta`,
and regularization parameter `alpha`. -/
def tikhonovFunctional (F : X → Y) (xStar : X) (yDelta : Y) (alpha : ℝ) (x : X) : ℝ :=
  ‖F x - yDelta‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2

/-- Evaluation of `tikhonovFunctional` at any point `x`. -/
@[simp]
theorem tikhonovFunctional_apply (F : X → Y) (xStar : X) (yDelta : Y) (alpha : ℝ) (x : X) :
    tikhonovFunctional F xStar yDelta alpha x = ‖F x - yDelta‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2 := by
  unfold tikhonovFunctional
  rfl

/-- An element `xAlpha ∈ domF` is a Tikhonov regularized solution for parameter `alpha` and noisy
data `yDelta` if it minimizes `tikhonovFunctional F xStar yDelta alpha` over `domF`. -/
def IsTikhonovMinimizer (F : X → Y) (domF : Set X) (xStar : X) (yDelta : Y) (alpha : ℝ)
    (xAlpha : X) : Prop :=
  xAlpha ∈ domF ∧
    ∀ x ∈ domF,
      tikhonovFunctional F xStar yDelta alpha xAlpha ≤ tikhonovFunctional F xStar yDelta alpha x

/-- Characterization of `IsTikhonovMinimizer`. -/
@[simp]
theorem isTikhonovMinimizer_iff (F : X → Y) (domF : Set X) (xStar : X) (yDelta : Y) (alpha : ℝ)
    (xAlpha : X) :
    IsTikhonovMinimizer F domF xStar yDelta alpha xAlpha ↔
      xAlpha ∈ domF ∧
        ∀ x ∈ domF,
          tikhonovFunctional F xStar yDelta alpha xAlpha ≤
            tikhonovFunctional F xStar yDelta alpha x := by
  unfold IsTikhonovMinimizer
  rfl

/-- Uniform worst-case convergence rate `sup {‖xReg (alpha delta yDelta) yDelta - xDag‖ |
‖yDelta - y‖ ≤ delta} = o(delta^(1/2))` as `delta → 0⁺`. -/
def HasUniformRateLittleOSqrt (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) (y : Y) (xDag : X) : Prop :=
  ∀ ε > 0, ∀ᶠ delta in 𝓝[>] (0 : ℝ),
    ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
      ‖xReg (alpha delta yDelta) yDelta - xDag‖ ≤ ε * Real.sqrt delta

/-- Characterization of `HasUniformRateLittleOSqrt`. -/
@[simp]
theorem hasUniformRateLittleOSqrt_iff (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ) (y : Y) (xDag : X) :
    HasUniformRateLittleOSqrt xReg alpha y xDag ↔
      ∀ ε > 0, ∀ᶠ delta in 𝓝[>] (0 : ℝ),
        ∀ yDelta : Y, ‖yDelta - y‖ ≤ delta →
          ‖xReg (alpha delta yDelta) yDelta - xDag‖ ≤ ε * Real.sqrt delta := by
  unfold HasUniformRateLittleOSqrt
  rfl

/-- Equivalence between `HasUniformRateLittleOSqrt` and `Asymptotics.IsLittleO` of the
worst-case supremum error `sSup {‖xReg (alpha delta yDelta) yDelta - xDag‖ | ‖yDelta - y‖ ≤ delta}`
with respect to `Real.sqrt` along `𝓝[>] (0 : ℝ)`, guarded by eventual upper boundedness. -/
theorem hasUniformRateLittleOSqrt_iff_isLittleO_sSup (xReg : ℝ → Y → X) (alpha : ℝ → Y → ℝ)
    (y : Y) (xDag : X) :
    HasUniformRateLittleOSqrt xReg alpha y xDag ↔
      (∀ᶠ delta in 𝓝[>] (0 : ℝ),
        BddAbove {r : ℝ | ∃ yDelta : Y, ‖yDelta - y‖ ≤ delta ∧
          r = ‖xReg (alpha delta yDelta) yDelta - xDag‖}) ∧
      ((fun delta : ℝ ↦
          sSup {r : ℝ | ∃ yDelta : Y, ‖yDelta - y‖ ≤ delta ∧
            r = ‖xReg (alpha delta yDelta) yDelta - xDag‖}) =o[𝓝[>] (0 : ℝ)] Real.sqrt) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · filter_upwards [h 1 zero_lt_one] with delta hdelta
      refine ⟨1 * Real.sqrt delta, ?_⟩
      rintro r ⟨yDelta, hy, rfl⟩
      exact hdelta yDelta hy
    · rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [self_mem_nhdsWithin, h c hc] with delta (hdelta0 : 0 < delta) hdelta
      have hne : {r : ℝ | ∃ yDelta : Y, ‖yDelta - y‖ ≤ delta ∧
          r = ‖xReg (alpha delta yDelta) yDelta - xDag‖}.Nonempty :=
        ⟨‖xReg (alpha delta y) y - xDag‖, y, by simp [hdelta0.le], rfl⟩
      have hnonneg : 0 ≤ sSup {r : ℝ | ∃ yDelta : Y, ‖yDelta - y‖ ≤ delta ∧
          r = ‖xReg (alpha delta yDelta) yDelta - xDag‖} := by
        have hb : BddAbove {r : ℝ | ∃ yDelta : Y, ‖yDelta - y‖ ≤ delta ∧
            r = ‖xReg (alpha delta yDelta) yDelta - xDag‖} :=
          ⟨c * Real.sqrt delta, by rintro r ⟨yDelta, hy, rfl⟩; exact hdelta yDelta hy⟩
        exact (norm_nonneg _).trans (le_csSup hb ⟨y, by simp [hdelta0.le], rfl⟩)
      rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.sqrt_nonneg delta)]
      exact csSup_le hne (by rintro r ⟨yDelta, hy, rfl⟩; exact hdelta yDelta hy)
  · rintro ⟨hbdd, ho⟩ ε hε
    rw [Asymptotics.isLittleO_iff] at ho
    filter_upwards [self_mem_nhdsWithin, hbdd, ho hε] with delta (hdelta0 : 0 < delta) hb hsup
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg delta)] at hsup
    intro yDelta hy
    have hle : ‖xReg (alpha delta yDelta) yDelta - xDag‖ ≤
        sSup {r : ℝ | ∃ yDelta : Y, ‖yDelta - y‖ ≤ delta ∧
          r = ‖xReg (alpha delta yDelta) yDelta - xDag‖} :=
      le_csSup hb ⟨yDelta, hy, rfl⟩
    exact hle.trans ((le_abs_self _).trans hsup)

end Tikhonov

section MinNorm

variable {X Y : Type*} [NormedAddCommGroup X]

/-- An element `xDag` of `domF` is an `xStar`-minimum-norm solution of `F x = y` if `F xDag = y`
and `‖xDag - xStar‖ ≤ ‖x - xStar‖` for every `x ∈ domF` solving `F x = y`. -/
def IsMinNormSolution (F : X → Y) (domF : Set X) (y : Y) (xStar xDag : X) : Prop :=
  xDag ∈ domF ∧ F xDag = y ∧ ∀ x ∈ domF, F x = y → ‖xDag - xStar‖ ≤ ‖x - xStar‖

/-- Characterization of `IsMinNormSolution`. -/
@[simp]
theorem isMinNormSolution_iff (F : X → Y) (domF : Set X) (y : Y) (xStar xDag : X) :
    IsMinNormSolution F domF y xStar xDag ↔
      xDag ∈ domF ∧ F xDag = y ∧ ∀ x ∈ domF, F x = y → ‖xDag - xStar‖ ≤ ‖x - xStar‖ := by
  unfold IsMinNormSolution
  rfl

end MinNorm

section Discrepancy

variable {X Y : Type*} [NormedAddCommGroup Y]

/-- Morozov's discrepancy principle: `alpha > 0` satisfies
`‖F (xReg alpha yDelta) - yDelta‖ = tau * delta`. -/
def SatisfiesDiscrepancyPrinciple (F : X → Y) (xReg : ℝ → Y → X) (tau delta : ℝ) (yDelta : Y)
    (alpha : ℝ) : Prop :=
  0 < alpha ∧ ‖F (xReg alpha yDelta) - yDelta‖ = tau * delta

/-- Characterization of `SatisfiesDiscrepancyPrinciple`. -/
@[simp]
theorem satisfiesDiscrepancyPrinciple_iff (F : X → Y) (xReg : ℝ → Y → X) (tau delta : ℝ)
    (yDelta : Y) (alpha : ℝ) :
    SatisfiesDiscrepancyPrinciple F xReg tau delta yDelta alpha ↔
      0 < alpha ∧ ‖F (xReg alpha yDelta) - yDelta‖ = tau * delta := by
  unfold SatisfiesDiscrepancyPrinciple
  rfl

/-- The geometric candidate grid `{alpha0 * gamma ^ j | j : ℕ}` used in the sequential
discrepancy principle. -/
def sequentialGrid (alpha0 gamma : ℝ) : Set ℝ :=
  Set.range fun j : ℕ ↦ alpha0 * gamma ^ j

/-- Membership characterization for `sequentialGrid`. -/
@[simp]
theorem mem_sequentialGrid_iff (alpha0 gamma alpha : ℝ) :
    alpha ∈ sequentialGrid alpha0 gamma ↔ ∃ j : ℕ, alpha0 * gamma ^ j = alpha := by
  unfold sequentialGrid
  rfl

/-- Every element of `sequentialGrid alpha0 gamma` is strictly positive when `0 < alpha0` and
`0 < gamma`. -/
theorem sequentialGrid_pos {alpha0 gamma alpha : ℝ} (ha0 : 0 < alpha0) (hg : 0 < gamma)
    (hmem : alpha ∈ sequentialGrid alpha0 gamma) : 0 < alpha := by
  rcases (mem_sequentialGrid_iff alpha0 gamma alpha).1 hmem with ⟨j, rfl⟩
  exact mul_pos ha0 (pow_pos hg j)

/-- The sequential discrepancy principle: `alpha` is the largest number in
`sequentialGrid alpha0 gamma` satisfying `‖F (xReg alpha yDelta) - yDelta‖ ≤ tau * delta`. -/
def SatisfiesSequentialDiscrepancyPrinciple (F : X → Y) (xReg : ℝ → Y → X)
    (tau alpha0 gamma delta : ℝ) (yDelta : Y) (alpha : ℝ) : Prop :=
  alpha ∈ sequentialGrid alpha0 gamma ∧
    ‖F (xReg alpha yDelta) - yDelta‖ ≤ tau * delta ∧
    ∀ beta ∈ sequentialGrid alpha0 gamma,
      alpha < beta → tau * delta < ‖F (xReg beta yDelta) - yDelta‖

/-- Characterization of `SatisfiesSequentialDiscrepancyPrinciple`. -/
@[simp]
theorem satisfiesSequentialDiscrepancyPrinciple_iff (F : X → Y) (xReg : ℝ → Y → X)
    (tau alpha0 gamma delta : ℝ) (yDelta : Y) (alpha : ℝ) :
    SatisfiesSequentialDiscrepancyPrinciple F xReg tau alpha0 gamma delta yDelta alpha ↔
      alpha ∈ sequentialGrid alpha0 gamma ∧
        ‖F (xReg alpha yDelta) - yDelta‖ ≤ tau * delta ∧
        ∀ beta ∈ sequentialGrid alpha0 gamma,
          alpha < beta → tau * delta < ‖F (xReg beta yDelta) - yDelta‖ := by
  unfold SatisfiesSequentialDiscrepancyPrinciple
  rfl

end Discrepancy

section OperatorAssumptions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local Fréchet-derivative range factorization condition on `Metric.ball xDag rho`:
`Metric.ball xDag rho ⊆ domF`, `F` has Fréchet derivative `F' x` at every
`x ∈ Metric.ball xDag rho`, and for all `x, z ∈ Metric.ball xDag rho` there exists
`R : X →L[ℝ] X` such that `F' x = (F' z).comp R` and
`‖ContinuousLinearMap.id ℝ X - R‖ ≤ kappa0 * ‖x - z‖`. -/
def SatisfiesRangeCondition (F : X → Y) (F' : X → X →L[ℝ] Y) (domF : Set X) (xDag : X)
    (rho kappa0 : ℝ) : Prop :=
  0 < rho ∧ 0 ≤ kappa0 ∧ Metric.ball xDag rho ⊆ domF ∧
    (∀ x ∈ Metric.ball xDag rho, HasFDerivAt F (F' x) x) ∧
    ∀ x ∈ Metric.ball xDag rho, ∀ z ∈ Metric.ball xDag rho,
      ∃ R : X →L[ℝ] X,
        F' x = (F' z).comp R ∧ ‖ContinuousLinearMap.id ℝ X - R‖ ≤ kappa0 * ‖x - z‖

/-- Characterization of `SatisfiesRangeCondition`. -/
@[simp]
theorem satisfiesRangeCondition_iff (F : X → Y) (F' : X → X →L[ℝ] Y) (domF : Set X) (xDag : X)
    (rho kappa0 : ℝ) :
    SatisfiesRangeCondition F F' domF xDag rho kappa0 ↔
      0 < rho ∧ 0 ≤ kappa0 ∧ Metric.ball xDag rho ⊆ domF ∧
        (∀ x ∈ Metric.ball xDag rho, HasFDerivAt F (F' x) x) ∧
        ∀ x ∈ Metric.ball xDag rho, ∀ z ∈ Metric.ball xDag rho,
          ∃ R : X →L[ℝ] X,
            F' x = (F' z).comp R ∧ ‖ContinuousLinearMap.id ℝ X - R‖ ≤ kappa0 * ‖x - z‖ := by
  unfold SatisfiesRangeCondition
  rfl

/-- Local Fréchet-derivative image factorization condition on `Metric.ball xDag rho`:
for all `x, z ∈ Metric.ball xDag rho` there exists `S : Y →L[ℝ] Y` such that
`F' x = S.comp (F' z)` and `‖ContinuousLinearMap.id ℝ Y - S‖ ≤ kappa1 * ‖x - z‖`. -/
def SatisfiesImageCondition (F' : X → X →L[ℝ] Y) (xDag : X) (rho kappa1 : ℝ) : Prop :=
  0 ≤ kappa1 ∧
    ∀ x ∈ Metric.ball xDag rho, ∀ z ∈ Metric.ball xDag rho,
      ∃ S : Y →L[ℝ] Y,
        F' x = S.comp (F' z) ∧ ‖ContinuousLinearMap.id ℝ Y - S‖ ≤ kappa1 * ‖x - z‖

/-- Characterization of `SatisfiesImageCondition`. -/
@[simp]
theorem satisfiesImageCondition_iff (F' : X → X →L[ℝ] Y) (xDag : X) (rho kappa1 : ℝ) :
    SatisfiesImageCondition F' xDag rho kappa1 ↔
      0 ≤ kappa1 ∧
        ∀ x ∈ Metric.ball xDag rho, ∀ z ∈ Metric.ball xDag rho,
          ∃ S : Y →L[ℝ] Y,
            F' x = S.comp (F' z) ∧ ‖ContinuousLinearMap.id ℝ Y - S‖ ≤ kappa1 * ‖x - z‖ := by
  unfold SatisfiesImageCondition
  rfl

/-- Local Lipschitz continuity of the Fréchet derivative `F'` on `Metric.ball xDag rho`:
`Metric.ball xDag rho ⊆ domF`, `F` has Fréchet derivative `F' x` at every
`x ∈ Metric.ball xDag rho`, and `‖F' x - F' z‖ ≤ L * ‖x - z‖` for all
`x, z ∈ Metric.ball xDag rho`. -/
def SatisfiesLipschitzFDeriv (F : X → Y) (F' : X → X →L[ℝ] Y) (domF : Set X) (xDag : X)
    (rho L : ℝ) : Prop :=
  0 < rho ∧ 0 ≤ L ∧ Metric.ball xDag rho ⊆ domF ∧
    (∀ x ∈ Metric.ball xDag rho, HasFDerivAt F (F' x) x) ∧
    ∀ x ∈ Metric.ball xDag rho, ∀ z ∈ Metric.ball xDag rho, ‖F' x - F' z‖ ≤ L * ‖x - z‖

/-- Characterization of `SatisfiesLipschitzFDeriv`. -/
@[simp]
theorem satisfiesLipschitzFDeriv_iff (F : X → Y) (F' : X → X →L[ℝ] Y) (domF : Set X) (xDag : X)
    (rho L : ℝ) :
    SatisfiesLipschitzFDeriv F F' domF xDag rho L ↔
      0 < rho ∧ 0 ≤ L ∧ Metric.ball xDag rho ⊆ domF ∧
        (∀ x ∈ Metric.ball xDag rho, HasFDerivAt F (F' x) x) ∧
        ∀ x ∈ Metric.ball xDag rho, ∀ z ∈ Metric.ball xDag rho, ‖F' x - F' z‖ ≤ L * ‖x - z‖ := by
  unfold SatisfiesLipschitzFDeriv
  rfl

end OperatorAssumptions

end Papers.arxiv_2405_08269
