module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09805.EvolutionBielecki
public import Papers.arxiv_2409_09805.MatricesFixedPoint

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Mutual Control and Observability for Abstract Evolution Systems

This module formalizes Section 3 (*Mutual control for abstract evolution equations*) of Radu Precup
and Andrei Stan, *On equilibrium in control problems with applications to evolution systems*
(`arXiv:2409.09805v1`), under standard Lean axioms:

1. **Fixed-point formulation of the mutual control problem**: parameterized operators
   `obsParamOp₁` and `obsParamOp₂` on `C(Set.Icc (0 : ℝ) T, X)` with prescribed initial-state
   parameters `(α, β) ∈ X × X`, the coupled fixed-point operators `obsOp₁` and `obsOp₂` obtained
   by specializing `(α, β) = (x(0), y(0))`, and equivalence between fixed points of
   `(obsOp₁, obsOp₂)` and mild solutions of the mutual control problem
   (`isFixedPt_obsOp_iff_isMutualControlMildSolution`).
2. **Literal transcription of the initial Section 3.1 display and counterexample**: operators
   `obsOpLiteral₁` and `obsOpLiteral₂` transcribing the display without the `S(t)` factor on the
   `∫_0^T` integral term, together with a counterexample (`counterexample_lemma31_literal_obsOp`)
   on `X = ℝ` under the contraction semigroup `S(t) = e^{-t} id`.
3. **Observability existence theorem via Perov and Schauder fixed-point methods**: the `2 × 2`
   contraction matrix `observabilityMatrix`, unique parameterized fixed-point solvability and
   continuous dependence on `(α, β)` (`existsUnique_fixedPt_obsParamOp`,
   `continuous_fixedPt_obsParamOp`), and existence of mild solutions to the mutual control problem
   for compact `C₀`-semigroups (`exists_mutualControlMildSolution_observability`), accompanied by
   a concrete nonlinear witness (`exists_example_observability`).

## Main declarations

* `Papers.arxiv_2409_09805.obsParamOp₁`, `Papers.arxiv_2409_09805.obsParamOp₂`
* `Papers.arxiv_2409_09805.obsOp₁`, `Papers.arxiv_2409_09805.obsOp₂`
* `Papers.arxiv_2409_09805.isFixedPt_obsOp_iff_isMutualControlMildSolution`,
  `Papers.arxiv_2409_09805.isFixedPt_obsOp_iff_isMutualControlMildSolution_of_pos`
* `Papers.arxiv_2409_09805.obsOpLiteral₁`, `Papers.arxiv_2409_09805.obsOpLiteral₂`,
  `Papers.arxiv_2409_09805.counterexample_lemma31_literal_obsOp`
* `Papers.arxiv_2409_09805.observabilityMatrix`
* `Papers.arxiv_2409_09805.existsUnique_fixedPt_obsParamOp`,
  `Papers.arxiv_2409_09805.continuous_fixedPt_obsParamOp`
* `Papers.arxiv_2409_09805.exists_mutualControlMildSolution_observability_of_bound_Icc`,
  `Papers.arxiv_2409_09805.exists_mutualControlMildSolution_observability`,
  `Papers.arxiv_2409_09805.exists_example_observability`

## Source correspondence

From `main.tex` (`arXiv:2409.09805v1`, lines 365--734):

* Section 3.1 (lines 384--502, fixed-point formulation `\label{eq1}`, and Lemma 3.1):
  `obsOp₁`, `obsOp₂`, `isFixedPt_obsOp_iff_isMutualControlMildSolution`,
  `isFixedPt_obsOp_iff_isMutualControlMildSolution_of_pos`, `obsOpLiteral₁`, `obsOpLiteral₂`,
  `counterexample_lemma31_literal_obsOp`.
* Section 3.2, equation (3.8) (`\label{r0}`, lines 536--546):
  `observabilityMatrix`, `observabilityMatrix_zero_zero`, `observabilityMatrix_zero_one`,
  `observabilityMatrix_one_zero`, `observabilityMatrix_one_one`, `observabilityMatrix_nonneg`.
* Section 3.2, Theorem 3.2 (`\label{teorema cu Perov}`, lines 520--721):
  `obsParamOp₁`, `obsParamOp₂`, `existsUnique_fixedPt_obsParamOp`,
  `continuous_fixedPt_obsParamOp`,
  `exists_mutualControlMildSolution_observability_of_bound_Icc`,
  `exists_mutualControlMildSolution_observability`, `exists_example_observability`.

## Formalization Notes

* **Section 3.1, display defining `(N₁, N₂)` and Lemma 3.1** (`arXiv:2409.09805v1`, lines
  417--423): In the initial display for `N₁(x, y)(t)` and `N₂(x, y)(t)`, the semigroup operator
  `S(t)` is omitted in front of the `∫_0^T S(T - s)(F(x(s), y(s)) - k G(x(s), y(s))) ds` terms in
  lines 418 and 421, whereas `S(t)` (specialized to `S(T)` at `t = T` in lines 468 and 474, and
  written explicitly as `S(t)` in lines 566 and 572) is used in the proof of Lemma 3.1 and in
  Theorem 3.2. Under the literal formulas without `S(t)` (`obsOpLiteral₁`, `obsOpLiteral₂`), a
  fixed point need not satisfy either the mild evolution equations or the controllability relation,
  as witnessed on `X = ℝ` with `S(t) = e^{-t} id`, `T = a = b = k = 1`, `F = 1`, `G = 0` in
  `counterexample_lemma31_literal_obsOp`. Restoring `S(t)` (`obsOp₁`, `obsOp₂`) yields the full
  equivalence `isFixedPt_obsOp_iff_isMutualControlMildSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09805

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. Parameterized and coupled fixed-point operators on `C([0, T]; X)` -/

section Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- First parameterized mutual-control operator on `C(Set.Icc (0 : ℝ) T, X)` with initial-state
parameters `(α, β) ∈ X × X`, mapping `(x, y)` to
`t ↦ (1 / a) • S(t)(S(T)α - k • S(T)β + (k * b) • β) + (1 / a) • S(t) I_{F,G}(x, y) +
(duhamelIcc S hT w_F)(t)`, where `I_{F,G}(x, y)` is the terminal Duhamel integral of `F - k • G`. -/
noncomputable def obsParamOp₁ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  (1 / a) • semigroupOrbit S T (S.realOperator T α - k • S.realOperator T β + (k * b) • β) +
    (1 / a) • semigroupOrbit S T
      (duhamelIcc S hT
        (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
    duhamelIcc S hT (pairCompContinuousMap F hF x y)

/-- Definitional expansion of `obsParamOp₁`. -/
theorem obsParamOp₁_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsParamOp₁ S hT a b k F G hF hG α β x y =
      (1 / a) • semigroupOrbit S T (S.realOperator T α - k • S.realOperator T β + (k * b) • β) +
        (1 / a) • semigroupOrbit S T
          (duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) := by
  rfl

/-- Pointwise evaluation of `obsParamOp₁` in terms of `S.realOperator` and `duhamelIcc`. -/
@[simp, grind =]
theorem obsParamOp₁_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsParamOp₁ S hT a b k F G hF hG α β x y t =
      (1 / a) • S.realOperator (t : ℝ)
          (S.realOperator T α - k • S.realOperator T β + (k * b) • β) +
        (1 / a) • S.realOperator (t : ℝ)
          (duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) t := by
  simp only [obsParamOp₁_def, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    semigroupOrbit_apply]

/-- Explicit Bochner-integral evaluation of `obsParamOp₁` at `t ∈ Set.Icc (0 : ℝ) T`. -/
theorem obsParamOp₁_apply_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsParamOp₁ S hT a b k F G hF hG α β x y t =
      (1 / a) • S.realOperator (t : ℝ)
          (S.realOperator T α - k • S.realOperator T β + (k * b) • β) +
        (1 / a) • S.realOperator (t : ℝ)
          (∫ s in (0 : ℝ)..T, S.realOperator (T - s)
            (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) -
              k • G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
          (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))) := by
  simp only [obsParamOp₁_apply, duhamelIcc_apply, coe_iccEnd, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, pairCompContinuousMap_apply]

/-- Decomposition of `obsParamOp₁` into a single homogeneous orbit plus the Duhamel integral. -/
theorem obsParamOp₁_eq_semigroupOrbit_add_duhamelIcc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsParamOp₁ S hT a b k F G hF hG α β x y =
      semigroupOrbit S T ((1 / a) •
        (S.realOperator T α - k • S.realOperator T β + (k * b) • β +
          duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT))) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) := by
  ext t
  simp only [obsParamOp₁_apply, ContinuousMap.add_apply, semigroupOrbit_apply, map_smul, map_add,
    smul_add]

/-- Evaluation of `obsParamOp₁` at the initial time `iccZero hT`. -/
theorem obsParamOp₁_iccZero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsParamOp₁ S hT a b k F G hF hG α β x y (iccZero hT) =
      (1 / a) • (S.realOperator T α - k • S.realOperator T β + (k * b) • β +
        duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) := by
  rw [obsParamOp₁_eq_semigroupOrbit_add_duhamelIcc, ContinuousMap.add_apply,
    semigroupOrbit_iccZero, duhamelIcc_iccZero, add_zero]

/-- Second parameterized mutual-control operator on `C(Set.Icc (0 : ℝ) T, X)` with initial-state
parameters `(α, β) ∈ X × X`, mapping `(x, y)` to
`t ↦ (1 / (k * b)) • S(t)(-S(T)α + k • S(T)β + a • α) - (1 / (k * b)) • S(t) I_{F,G}(x, y) +
(duhamelIcc S hT w_G)(t)`. -/
noncomputable def obsParamOp₂ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  (1 / (k * b)) • semigroupOrbit S T (-S.realOperator T α + k • S.realOperator T β + a • α) -
    (1 / (k * b)) • semigroupOrbit S T
      (duhamelIcc S hT
        (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
    duhamelIcc S hT (pairCompContinuousMap G hG x y)

/-- Definitional expansion of `obsParamOp₂`. -/
theorem obsParamOp₂_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsParamOp₂ S hT a b k F G hF hG α β x y =
      (1 / (k * b)) • semigroupOrbit S T (-S.realOperator T α + k • S.realOperator T β + a • α) -
        (1 / (k * b)) • semigroupOrbit S T
          (duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap G hG x y) := by
  rfl

/-- Pointwise evaluation of `obsParamOp₂` in terms of `S.realOperator` and `duhamelIcc`. -/
@[simp, grind =]
theorem obsParamOp₂_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsParamOp₂ S hT a b k F G hF hG α β x y t =
      (1 / (k * b)) • S.realOperator (t : ℝ)
          (-S.realOperator T α + k • S.realOperator T β + a • α) -
        (1 / (k * b)) • S.realOperator (t : ℝ)
          (duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap G hG x y) t := by
  simp only [obsParamOp₂_def, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, semigroupOrbit_apply]

/-- Explicit Bochner-integral evaluation of `obsParamOp₂` at `t ∈ Set.Icc (0 : ℝ) T`. -/
theorem obsParamOp₂_apply_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsParamOp₂ S hT a b k F G hF hG α β x y t =
      (1 / (k * b)) • S.realOperator (t : ℝ)
          (-S.realOperator T α + k • S.realOperator T β + a • α) -
        (1 / (k * b)) • S.realOperator (t : ℝ)
          (∫ s in (0 : ℝ)..T, S.realOperator (T - s)
            (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) -
              k • G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
          (G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))) := by
  simp only [obsParamOp₂_apply, duhamelIcc_apply, coe_iccEnd, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, pairCompContinuousMap_apply]

/-- Decomposition of `obsParamOp₂` into a single homogeneous orbit plus the Duhamel integral. -/
theorem obsParamOp₂_eq_semigroupOrbit_add_duhamelIcc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsParamOp₂ S hT a b k F G hF hG α β x y =
      semigroupOrbit S T ((1 / (k * b)) •
        (-S.realOperator T α + k • S.realOperator T β + a • α -
          duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT))) +
        duhamelIcc S hT (pairCompContinuousMap G hG x y) := by
  ext t
  simp only [obsParamOp₂_apply, ContinuousMap.add_apply, semigroupOrbit_apply, map_smul, map_sub,
    smul_sub]

/-- Evaluation of `obsParamOp₂` at the initial time `iccZero hT`. -/
theorem obsParamOp₂_iccZero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (α β : X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsParamOp₂ S hT a b k F G hF hG α β x y (iccZero hT) =
      (1 / (k * b)) • (-S.realOperator T α + k • S.realOperator T β + a • α -
        duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) := by
  rw [obsParamOp₂_eq_semigroupOrbit_add_duhamelIcc, ContinuousMap.add_apply,
    semigroupOrbit_iccZero, duhamelIcc_iccZero, add_zero]

/-- First coupled fixed-point operator on `C(Set.Icc (0 : ℝ) T, X)` for the mutual control problem,
obtained from `obsParamOp₁` by setting `(α, β) = (x (iccZero hT), y (iccZero hT))`. -/
noncomputable def obsOp₁ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  obsParamOp₁ S hT a b k F G hF hG (x (iccZero hT)) (y (iccZero hT)) x y

/-- Definitional expansion of `obsOp₁`. -/
theorem obsOp₁_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsOp₁ S hT a b k F G hF hG x y =
      obsParamOp₁ S hT a b k F G hF hG (x (iccZero hT)) (y (iccZero hT)) x y := by
  rfl

/-- Pointwise evaluation of `obsOp₁`. -/
@[simp, grind =]
theorem obsOp₁_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOp₁ S hT a b k F G hF hG x y t =
      (1 / a) • S.realOperator (t : ℝ)
          (S.realOperator T (x (iccZero hT)) - k • S.realOperator T (y (iccZero hT)) +
            (k * b) • y (iccZero hT)) +
        (1 / a) • S.realOperator (t : ℝ)
          (duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) t := by
  rw [obsOp₁_def, obsParamOp₁_apply]

/-- Explicit Bochner-integral evaluation of `obsOp₁` at `t ∈ Set.Icc (0 : ℝ) T`. -/
theorem obsOp₁_apply_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOp₁ S hT a b k F G hF hG x y t =
      (1 / a) • S.realOperator (t : ℝ)
          (S.realOperator T (x (iccZero hT)) - k • S.realOperator T (y (iccZero hT)) +
            (k * b) • y (iccZero hT)) +
        (1 / a) • S.realOperator (t : ℝ)
          (∫ s in (0 : ℝ)..T, S.realOperator (T - s)
            (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) -
              k • G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
          (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))) :=
  obsParamOp₁_apply_integral S hT a b k F G hF hG (x (iccZero hT)) (y (iccZero hT)) x y t

/-- Second coupled fixed-point operator on `C(Set.Icc (0 : ℝ) T, X)` for the mutual control
problem, obtained from `obsParamOp₂` by setting `(α, β) = (x (iccZero hT), y (iccZero hT))`. -/
noncomputable def obsOp₂ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  obsParamOp₂ S hT a b k F G hF hG (x (iccZero hT)) (y (iccZero hT)) x y

/-- Definitional expansion of `obsOp₂`. -/
theorem obsOp₂_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsOp₂ S hT a b k F G hF hG x y =
      obsParamOp₂ S hT a b k F G hF hG (x (iccZero hT)) (y (iccZero hT)) x y := by
  rfl

/-- Pointwise evaluation of `obsOp₂`. -/
@[simp, grind =]
theorem obsOp₂_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOp₂ S hT a b k F G hF hG x y t =
      (1 / (k * b)) • S.realOperator (t : ℝ)
          (-S.realOperator T (x (iccZero hT)) + k • S.realOperator T (y (iccZero hT)) +
            a • x (iccZero hT)) -
        (1 / (k * b)) • S.realOperator (t : ℝ)
          (duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap G hG x y) t := by
  rw [obsOp₂_def, obsParamOp₂_apply]

/-- Explicit Bochner-integral evaluation of `obsOp₂` at `t ∈ Set.Icc (0 : ℝ) T`. -/
theorem obsOp₂_apply_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOp₂ S hT a b k F G hF hG x y t =
      (1 / (k * b)) • S.realOperator (t : ℝ)
          (-S.realOperator T (x (iccZero hT)) + k • S.realOperator T (y (iccZero hT)) +
            a • x (iccZero hT)) -
        (1 / (k * b)) • S.realOperator (t : ℝ)
          (∫ s in (0 : ℝ)..T, S.realOperator (T - s)
            (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) -
              k • G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
          (G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))) :=
  obsParamOp₂_apply_integral S hT a b k F G hF hG (x (iccZero hT)) (y (iccZero hT)) x y t

/-! ### 2. Fixed-point equivalence for the mutual control problem -/

/-- For `0 ≤ T` and nonzero proportionality constants `a ≠ 0`, `b ≠ 0`, `k ≠ 0`, a pair
`(x, y) ∈ C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X)` is a fixed point of `(obsOp₁, obsOp₂)`
if and only if `(x, y)` is a mild solution of the coupled evolution equations satisfying the mutual
controllability condition `x(T) - a • x(0) = k • (y(T) - b • y(0))`. -/
theorem isFixedPt_obsOp_iff_isMutualControlMildSolution
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    {a b k : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0)
    {F G : X → X → X} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    (x = obsOp₁ S hT a b k F G hF hG x y ∧ y = obsOp₂ S hT a b k F G hF hG x y) ↔
      IsMutualControlMildSolution S hT a b k F G x y := by
  rw [isMutualControlMildSolution_iff_duhamelIcc hT hF hG]
  let x₀ : X := x (iccZero hT)
  let y₀ : X := y (iccZero hT)
  let wF : C(Set.Icc (0 : ℝ) T, X) := pairCompContinuousMap F hF x y
  let wG : C(Set.Icc (0 : ℝ) T, X) := pairCompContinuousMap G hG x y
  let IF : X := duhamelIcc S hT wF (iccEnd hT)
  let IG : X := duhamelIcc S hT wG (iccEnd hT)
  have hIFG : duhamelIcc S hT (wF - k • wG) (iccEnd hT) = IF - k • IG := by
    rw [duhamelIcc_sub, duhamelIcc_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply]
  have hkb : k * b ≠ 0 := mul_ne_zero hk hb
  constructor
  · rintro ⟨hx, hy⟩
    have hx0 : x₀ = (1 / a) •
        (S.realOperator T x₀ - k • S.realOperator T y₀ + (k * b) • y₀ + (IF - k • IG)) := by
      have h0 := DFunLike.congr_fun hx (iccZero hT)
      rwa [obsOp₁_def, obsParamOp₁_iccZero, hIFG] at h0
    have hy0 : y₀ = (1 / (k * b)) •
        (-S.realOperator T x₀ + k • S.realOperator T y₀ + a • x₀ - (IF - k • IG)) := by
      have h0 := DFunLike.congr_fun hy (iccZero hT)
      rwa [obsOp₂_def, obsParamOp₂_iccZero, hIFG] at h0
    have hx_mild : x = semigroupOrbit S T x₀ + duhamelIcc S hT wF := by
      rwa [obsOp₁_def, obsParamOp₁_eq_semigroupOrbit_add_duhamelIcc, hIFG, ← hx0] at hx
    have hy_mild : y = semigroupOrbit S T y₀ + duhamelIcc S hT wG := by
      rwa [obsOp₂_def, obsParamOp₂_eq_semigroupOrbit_add_duhamelIcc, hIFG, ← hy0] at hy
    refine ⟨hx_mild, hy_mild, ?_⟩
    have ha_x0 : a • x₀ =
        S.realOperator T x₀ - k • S.realOperator T y₀ + (k * b) • y₀ + (IF - k • IG) := by
      conv_lhs => rw [hx0]
      rw [smul_smul, mul_one_div_cancel ha, one_smul]
    have hxT : x (iccEnd hT) = S.realOperator T x₀ + IF := by
      simpa only [ContinuousMap.add_apply, semigroupOrbit_apply, coe_iccEnd] using
        DFunLike.congr_fun hx_mild (iccEnd hT)
    have hyT : y (iccEnd hT) = S.realOperator T y₀ + IG := by
      simpa only [ContinuousMap.add_apply, semigroupOrbit_apply, coe_iccEnd] using
        DFunLike.congr_fun hy_mild (iccEnd hT)
    rw [hxT, hyT, ha_x0]
    module
  · rintro ⟨hx_mild, hy_mild, hctrl⟩
    have hxT : x (iccEnd hT) = S.realOperator T x₀ + IF := by
      simpa only [ContinuousMap.add_apply, semigroupOrbit_apply, coe_iccEnd] using
        DFunLike.congr_fun hx_mild (iccEnd hT)
    have hyT : y (iccEnd hT) = S.realOperator T y₀ + IG := by
      simpa only [ContinuousMap.add_apply, semigroupOrbit_apply, coe_iccEnd] using
        DFunLike.congr_fun hy_mild (iccEnd hT)
    rw [hxT, hyT] at hctrl
    have hbra₁ : S.realOperator T x₀ - k • S.realOperator T y₀ + (k * b) • y₀ + (IF - k • IG) =
        a • x₀ := by
      have hdiff : (S.realOperator T x₀ - k • S.realOperator T y₀ + (k * b) • y₀ +
          (IF - k • IG)) - a • x₀ =
          ((S.realOperator T x₀ + IF) - a • x₀) - k • ((S.realOperator T y₀ + IG) - b • y₀) := by
        module
      exact sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr hctrl))
    have hbra₂ : -S.realOperator T x₀ + k • S.realOperator T y₀ + a • x₀ - (IF - k • IG) =
        (k * b) • y₀ := by
      have hdiff : (-S.realOperator T x₀ + k • S.realOperator T y₀ + a • x₀ - (IF - k • IG)) -
          (k * b) • y₀ =
          k • ((S.realOperator T y₀ + IG) - b • y₀) - ((S.realOperator T x₀ + IF) - a • x₀) := by
        module
      exact sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr hctrl.symm))
    have hz₁ : (1 / a) •
        (S.realOperator T x₀ - k • S.realOperator T y₀ + (k * b) • y₀ + (IF - k • IG)) = x₀ := by
      rw [hbra₁, smul_smul, one_div_mul_cancel ha, one_smul]
    have hz₂ : (1 / (k * b)) •
        (-S.realOperator T x₀ + k • S.realOperator T y₀ + a • x₀ - (IF - k • IG)) = y₀ := by
      rw [hbra₂, smul_smul, one_div_mul_cancel hkb, one_smul]
    rw [obsOp₁_def, obsParamOp₁_eq_semigroupOrbit_add_duhamelIcc, obsOp₂_def,
      obsParamOp₂_eq_semigroupOrbit_add_duhamelIcc, hIFG, hz₁, hz₂]
    exact ⟨hx_mild, hy_mild⟩

/-- Specialization of `isFixedPt_obsOp_iff_isMutualControlMildSolution` to strictly positive
parameters `0 < a`, `0 < b`, `0 < k`. -/
theorem isFixedPt_obsOp_iff_isMutualControlMildSolution_of_pos
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    {F G : X → X → X} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    (x = obsOp₁ S hT a b k F G hF hG x y ∧ y = obsOp₂ S hT a b k F G hF hG x y) ↔
      IsMutualControlMildSolution S hT a b k F G x y :=
  isFixedPt_obsOp_iff_isMutualControlMildSolution S hT ha.ne' hb.ne' hk.ne' hF hG x y

/-! ### 3. Literal operator transcription without `S(t)` and counterexample -/

/-- Literal transcription of the first operator formula without the `S(t)` factor in front of the
terminal integral `(1 / a) • ∫_0^T S(T - s)(F(x(s), y(s)) - k • G(x(s), y(s))) ds`. -/
noncomputable def obsOpLiteral₁ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  (1 / a) • semigroupOrbit S T
      (S.realOperator T (x (iccZero hT)) - k • S.realOperator T (y (iccZero hT)) +
        (k * b) • y (iccZero hT)) +
    ContinuousMap.const (Set.Icc (0 : ℝ) T)
      ((1 / a) • duhamelIcc S hT
        (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
    duhamelIcc S hT (pairCompContinuousMap F hF x y)

/-- Definitional expansion of `obsOpLiteral₁`. -/
theorem obsOpLiteral₁_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsOpLiteral₁ S hT a b k F G hF hG x y =
      (1 / a) • semigroupOrbit S T
          (S.realOperator T (x (iccZero hT)) - k • S.realOperator T (y (iccZero hT)) +
            (k * b) • y (iccZero hT)) +
        ContinuousMap.const (Set.Icc (0 : ℝ) T)
          ((1 / a) • duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) := by
  rfl

/-- Pointwise evaluation of `obsOpLiteral₁`. -/
@[simp, grind =]
theorem obsOpLiteral₁_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOpLiteral₁ S hT a b k F G hF hG x y t =
      (1 / a) • S.realOperator (t : ℝ)
          (S.realOperator T (x (iccZero hT)) - k • S.realOperator T (y (iccZero hT)) +
            (k * b) • y (iccZero hT)) +
        (1 / a) • duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT) +
        duhamelIcc S hT (pairCompContinuousMap F hF x y) t := by
  simp only [obsOpLiteral₁_def, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.const_apply, semigroupOrbit_apply]

/-- Explicit Bochner-integral evaluation of `obsOpLiteral₁` at `t ∈ Set.Icc (0 : ℝ) T`. -/
theorem obsOpLiteral₁_apply_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOpLiteral₁ S hT a b k F G hF hG x y t =
      (1 / a) • S.realOperator (t : ℝ)
          (S.realOperator T (x (iccZero hT)) - k • S.realOperator T (y (iccZero hT)) +
            (k * b) • y (iccZero hT)) +
        (1 / a) • (∫ s in (0 : ℝ)..T, S.realOperator (T - s)
          (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) -
            k • G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
          (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))) := by
  simp only [obsOpLiteral₁_apply, duhamelIcc_apply, coe_iccEnd, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, pairCompContinuousMap_apply]

/-- Literal transcription of the second operator formula without the `S(t)` factor in front of the
terminal integral `-(1 / (k * b)) • ∫_0^T S(T - s)(F(x(s), y(s)) - k • G(x(s), y(s))) ds`. -/
noncomputable def obsOpLiteral₂ (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) :=
  (1 / (k * b)) • semigroupOrbit S T
      (-S.realOperator T (x (iccZero hT)) + k • S.realOperator T (y (iccZero hT)) +
        a • x (iccZero hT)) -
    ContinuousMap.const (Set.Icc (0 : ℝ) T)
      ((1 / (k * b)) • duhamelIcc S hT
        (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
    duhamelIcc S hT (pairCompContinuousMap G hG x y)

/-- Definitional expansion of `obsOpLiteral₂`. -/
theorem obsOpLiteral₂_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) :
    obsOpLiteral₂ S hT a b k F G hF hG x y =
      (1 / (k * b)) • semigroupOrbit S T
          (-S.realOperator T (x (iccZero hT)) + k • S.realOperator T (y (iccZero hT)) +
            a • x (iccZero hT)) -
        ContinuousMap.const (Set.Icc (0 : ℝ) T)
          ((1 / (k * b)) • duhamelIcc S hT
            (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)) +
        duhamelIcc S hT (pairCompContinuousMap G hG x y) := by
  rfl

/-- Pointwise evaluation of `obsOpLiteral₂`. -/
@[simp, grind =]
theorem obsOpLiteral₂_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOpLiteral₂ S hT a b k F G hF hG x y t =
      (1 / (k * b)) • S.realOperator (t : ℝ)
          (-S.realOperator T (x (iccZero hT)) + k • S.realOperator T (y (iccZero hT)) +
            a • x (iccZero hT)) -
        (1 / (k * b)) • duhamelIcc S hT
          (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT) +
        duhamelIcc S hT (pairCompContinuousMap G hG x y) t := by
  simp only [obsOpLiteral₂_def, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, ContinuousMap.const_apply, semigroupOrbit_apply]

/-- Explicit Bochner-integral evaluation of `obsOpLiteral₂` at `t ∈ Set.Icc (0 : ℝ) T`. -/
theorem obsOpLiteral₂_apply_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (x y : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    obsOpLiteral₂ S hT a b k F G hF hG x y t =
      (1 / (k * b)) • S.realOperator (t : ℝ)
          (-S.realOperator T (x (iccZero hT)) + k • S.realOperator T (y (iccZero hT)) +
            a • x (iccZero hT)) -
        (1 / (k * b)) • (∫ s in (0 : ℝ)..T, S.realOperator (T - s)
          (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)) -
            k • G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
          (G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s))) := by
  simp only [obsOpLiteral₂_apply, duhamelIcc_apply, coe_iccEnd, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, pairCompContinuousMap_apply]

end Operators

section LiteralCounterexample

/-- Scalar exponential decay `C₀`-contraction semigroup `t ↦ e^{-t} id` on `ℝ`. -/
private noncomputable def expDecayContractionSemigroup :
    TauCeti.Semigroups.ContractionSemigroup ℝ where
  toFun t := Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  map_zero' := by simp
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [NNReal.coe_add, neg_add, Real.exp_add, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  continuousAt_zero' v := by
    have hcont : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * v) :=
      (Real.continuous_exp.comp NNReal.continuous_coe.neg).mul continuous_const
    exact hcont.continuousAt
  contracting t := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-(t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans hexp

private lemma expDecay_realOperator_apply {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    expDecayContractionSemigroup.toStronglyContinuousSemigroup.realOperator t v =
      Real.exp (-t) * v := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change (Real.exp (-(t.toNNReal : ℝ)) • ContinuousLinearMap.id ℝ ℝ) v = Real.exp (-t) * v
  rw [Real.coe_toNNReal t ht, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]

private lemma expDecay_norm_realOperator {t : ℝ} (ht : 0 ≤ t) :
    ‖expDecayContractionSemigroup.toStronglyContinuousSemigroup.realOperator t‖ =
      Real.exp (-t) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖Real.exp (-(t.toNNReal : ℝ)) • ContinuousLinearMap.id ℝ ℝ‖ = Real.exp (-t)
  rw [Real.coe_toNNReal t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    ContinuousLinearMap.norm_id, mul_one]

private lemma isCompactSemigroup_expDecay :
    IsCompactSemigroup expDecayContractionSemigroup.toStronglyContinuousSemigroup := by
  rw [isCompactSemigroup_iff]
  intro t _
  change IsCompactOperator (fun v : ℝ ↦ Real.exp (-(t : ℝ)) • v)
  exact isCompactOperator_id.smul (Real.exp (-(t : ℝ)))

private lemma integral_exp_neg_sub_one (r : ℝ) :
    (∫ s in (0 : ℝ)..r, Real.exp (-(r - s))) = 1 - Real.exp (-r) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun u : ℝ ↦ Real.exp (u - r)) (Real.exp (-(r - s))) s := fun s _ ↦ by
    simpa only [mul_one, neg_sub] using ((hasDerivAt_id' s).sub_const r).exp
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(r - s))) volume 0 r :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, zero_sub, Real.exp_zero]

/-- Counterexample showing that without the `S(t)` factor on the terminal `∫_0^T` integral term,
fixed points of `(obsOpLiteral₁, obsOpLiteral₂)` need not solve `IsMutualControlMildSolution`:
on the Banach space `ℝ` with the compact contraction semigroup `S(t) = e^{-t} id`, `T = 1 > 0`,
`a = b = k = 1 > 0`, and constant continuous maps `F = 1`, `G = 0`, there exist explicit
`x, y ∈ C(Set.Icc (0 : ℝ) 1, ℝ)` fixed by `(obsOpLiteral₁, obsOpLiteral₂)` for which both mild
evolution equations and the proportional controllability condition fail. -/
theorem counterexample_lemma31_literal_obsOp :
    ∃ (S : TauCeti.Semigroups.ContractionSemigroup ℝ)
      (hF : Continuous (Function.uncurry (fun _ _ : ℝ ↦ (1 : ℝ))))
      (hG : Continuous (Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ))))
      (x y : C(Set.Icc (0 : ℝ) 1, ℝ)),
      IsCompactSemigroup S.toStronglyContinuousSemigroup ∧
      x = obsOpLiteral₁ S.toStronglyContinuousSemigroup zero_le_one 1 1 1
            (fun _ _ ↦ 1) (fun _ _ ↦ 0) hF hG x y ∧
      y = obsOpLiteral₂ S.toStronglyContinuousSemigroup zero_le_one 1 1 1
            (fun _ _ ↦ 1) (fun _ _ ↦ 0) hF hG x y ∧
      x (iccEnd zero_le_one) - (1 : ℝ) • x (iccZero zero_le_one) ≠
        (1 : ℝ) • (y (iccEnd zero_le_one) - (1 : ℝ) • y (iccZero zero_le_one)) ∧
      ¬ IsMutualControlMildSolution S.toStronglyContinuousSemigroup zero_le_one 1 1 1
          (fun _ _ ↦ 1) (fun _ _ ↦ 0) x y := by
  let S := expDecayContractionSemigroup
  let S₀ := S.toStronglyContinuousSemigroup
  have hF : Continuous (Function.uncurry (fun _ _ : ℝ ↦ (1 : ℝ))) := continuous_const
  have hG : Continuous (Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ))) := continuous_const
  let x : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ Real.exp (-(t : ℝ)) * Real.exp (-1) + (1 - Real.exp (-1)) + (1 - Real.exp (-(t : ℝ))),
      (((Real.continuous_exp.comp continuous_subtype_val.neg).mul continuous_const).add
        continuous_const).add
        (continuous_const.sub (Real.continuous_exp.comp continuous_subtype_val.neg))⟩
  let y : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ (Real.exp (-(t : ℝ)) - 1) * (1 - Real.exp (-1)),
      ((Real.continuous_exp.comp continuous_subtype_val.neg).sub continuous_const).mul
        continuous_const⟩
  have hx0 : x (iccZero zero_le_one) = 1 := by
    simp only [x, ContinuousMap.coe_mk, coe_iccZero, neg_zero, Real.exp_zero]; ring
  have hy0 : y (iccZero zero_le_one) = 0 := by
    simp only [y, ContinuousMap.coe_mk, coe_iccZero, neg_zero, Real.exp_zero]; ring
  have hx1 : x (iccEnd zero_le_one) =
      Real.exp (-1) * Real.exp (-1) + (1 - Real.exp (-1)) + (1 - Real.exp (-1)) := by
    simp only [x, ContinuousMap.coe_mk, coe_iccEnd]
  have hy1 : y (iccEnd zero_le_one) = (Real.exp (-1) - 1) * (1 - Real.exp (-1)) := by
    simp only [y, ContinuousMap.coe_mk, coe_iccEnd]
  have hduhamel_one : ∀ t : Set.Icc (0 : ℝ) 1,
      duhamelIcc S₀ zero_le_one (pairCompContinuousMap (fun _ _ : ℝ ↦ (1 : ℝ)) hF x y) t =
        1 - Real.exp (-(t : ℝ)) := fun t ↦ by
    rw [duhamelIcc_apply]
    have hcongr : (∫ s in (0 : ℝ)..(t : ℝ),
        S₀.realOperator ((t : ℝ) - s) (1 : ℝ)) = ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-((t : ℝ) - s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_le : s ≤ (t : ℝ) := (Set.uIcc_of_le t.2.1 ▸ hs).2
      rw [expDecay_realOperator_apply (sub_nonneg.mpr hs_le) 1, mul_one]
    simpa only [pairCompContinuousMap_apply, hcongr] using integral_exp_neg_sub_one (t : ℝ)
  have hduhamel_zero : ∀ t : Set.Icc (0 : ℝ) 1,
      duhamelIcc S₀ zero_le_one (pairCompContinuousMap (fun _ _ : ℝ ↦ (0 : ℝ)) hG x y) t = 0 :=
    fun t ↦ by simp [duhamelIcc_apply]
  have hIFG : duhamelIcc S₀ zero_le_one
      (pairCompContinuousMap (fun _ _ : ℝ ↦ (1 : ℝ)) hF x y -
        (1 : ℝ) • pairCompContinuousMap (fun _ _ : ℝ ↦ (0 : ℝ)) hG x y)
      (iccEnd zero_le_one) = 1 - Real.exp (-1) := by
    rw [duhamelIcc_sub, duhamelIcc_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      hduhamel_one (iccEnd zero_le_one), hduhamel_zero (iccEnd zero_le_one), coe_iccEnd, smul_zero,
      sub_zero]
  have hsq_pos : 0 < (1 - Real.exp (-1)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨S, hF, hG, x, y, isCompactSemigroup_expDecay, ?_, ?_, ?_, ?_⟩
  · ext t
    rw [obsOpLiteral₁_apply, hx0, hy0, hIFG, hduhamel_one t,
      expDecay_realOperator_apply zero_le_one 1, expDecay_realOperator_apply zero_le_one 0,
      expDecay_realOperator_apply t.2.1]
    simp only [x, ContinuousMap.coe_mk, smul_eq_mul]
    ring
  · ext t
    rw [obsOpLiteral₂_apply, hx0, hy0, hIFG, hduhamel_zero t,
      expDecay_realOperator_apply zero_le_one 1, expDecay_realOperator_apply zero_le_one 0,
      expDecay_realOperator_apply t.2.1]
    simp only [y, ContinuousMap.coe_mk, smul_eq_mul]
    ring
  · rw [hx0, hy0, hx1, hy1]
    simp only [one_smul, smul_zero, sub_zero]
    intro heq
    have hdiff : (Real.exp (-1) * Real.exp (-1) + (1 - Real.exp (-1)) + (1 - Real.exp (-1)) - 1) -
        (Real.exp (-1) - 1) * (1 - Real.exp (-1)) = 2 * (1 - Real.exp (-1)) ^ 2 := by ring
    linarith [sub_eq_zero.mpr heq]
  · rw [isMutualControlMildSolution_iff]
    rintro ⟨hx_mild, -, -⟩
    have h1 := hx_mild (iccEnd zero_le_one)
    have hrhs : S₀.realOperator ((iccEnd zero_le_one : Set.Icc (0 : ℝ) 1) : ℝ)
          (x (iccZero zero_le_one)) +
        (∫ s in (0 : ℝ)..((iccEnd zero_le_one : Set.Icc (0 : ℝ) 1) : ℝ),
          S₀.realOperator (((iccEnd zero_le_one : Set.Icc (0 : ℝ) 1) : ℝ) - s) 1) = 1 := by
      have hint_eq := hduhamel_one (iccEnd zero_le_one)
      rw [duhamelIcc_apply] at hint_eq
      simp only [pairCompContinuousMap_apply, coe_iccEnd] at hint_eq ⊢
      rw [hx0, expDecay_realOperator_apply zero_le_one 1, hint_eq]
      ring
    rw [hrhs, hx1] at h1
    have hsq_eq : Real.exp (-1) * Real.exp (-1) + (1 - Real.exp (-1)) + (1 - Real.exp (-1)) - 1 =
        (1 - Real.exp (-1)) ^ 2 := by ring
    linarith

end LiteralCounterexample

/-! ### 4. Observability contraction matrix and parameterized Perov fixed points -/

/-- The `2 × 2` Perov contraction matrix governing the parameterized mutual-control operator
`(obsParamOp₁, obsParamOp₂)` on `C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X)`. -/
def observabilityMatrix (T C_A a b k a_F b_F a_G b_G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (T * C_A) • Matrix.of
    ![![(1 / a) * C_A * (a_F + k * a_G) + a_F,
        (1 / a) * C_A * (b_F + k * b_G) + b_F],
      ![(1 / (k * b)) * C_A * (a_F + k * a_G) + a_G,
        (1 / (k * b)) * C_A * (b_F + k * b_G) + b_G]]

/-- Definitional expansion of `observabilityMatrix`. -/
theorem observabilityMatrix_def (T C_A a b k a_F b_F a_G b_G : ℝ) :
    observabilityMatrix T C_A a b k a_F b_F a_G b_G =
      (T * C_A) • Matrix.of
        ![![(1 / a) * C_A * (a_F + k * a_G) + a_F,
            (1 / a) * C_A * (b_F + k * b_G) + b_F],
          ![(1 / (k * b)) * C_A * (a_F + k * a_G) + a_G,
            (1 / (k * b)) * C_A * (b_F + k * b_G) + b_G]] := by
  rfl

/-- Top-left `(0, 0)` entry of `observabilityMatrix`. -/
@[simp, grind =]
theorem observabilityMatrix_zero_zero (T C_A a b k a_F b_F a_G b_G : ℝ) :
    observabilityMatrix T C_A a b k a_F b_F a_G b_G 0 0 =
      T * C_A * ((1 / a) * C_A * (a_F + k * a_G) + a_F) := by
  simp [observabilityMatrix]

/-- Top-right `(0, 1)` entry of `observabilityMatrix`. -/
@[simp, grind =]
theorem observabilityMatrix_zero_one (T C_A a b k a_F b_F a_G b_G : ℝ) :
    observabilityMatrix T C_A a b k a_F b_F a_G b_G 0 1 =
      T * C_A * ((1 / a) * C_A * (b_F + k * b_G) + b_F) := by
  simp [observabilityMatrix]

/-- Bottom-left `(1, 0)` entry of `observabilityMatrix`. -/
@[simp, grind =]
theorem observabilityMatrix_one_zero (T C_A a b k a_F b_F a_G b_G : ℝ) :
    observabilityMatrix T C_A a b k a_F b_F a_G b_G 1 0 =
      T * C_A * ((1 / (k * b)) * C_A * (a_F + k * a_G) + a_G) := by
  simp [observabilityMatrix]

/-- Bottom-right `(1, 1)` entry of `observabilityMatrix`. -/
@[simp, grind =]
theorem observabilityMatrix_one_one (T C_A a b k a_F b_F a_G b_G : ℝ) :
    observabilityMatrix T C_A a b k a_F b_F a_G b_G 1 1 =
      T * C_A * ((1 / (k * b)) * C_A * (b_F + k * b_G) + b_G) := by
  simp [observabilityMatrix]

/-- Entrywise nonnegativity of `observabilityMatrix` under nonnegative parameter bounds. -/
theorem observabilityMatrix_nonneg {T C_A a b k a_F b_F a_G b_G : ℝ}
    (hT : 0 ≤ T) (hCA : 0 ≤ C_A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F) (ha_G : 0 ≤ a_G) (hb_G : 0 ≤ b_G) :
    ∀ i j, 0 ≤ observabilityMatrix T C_A a b k a_F b_F a_G b_G i j := by
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · refine ⟨by rw [observabilityMatrix_zero_zero]; positivity,
      by rw [observabilityMatrix_zero_one]; positivity⟩
  · refine ⟨by rw [observabilityMatrix_one_zero]; positivity,
      by rw [observabilityMatrix_one_one]; positivity⟩

section LipschitzHelpers

private lemma continuous_uncurry_of_lipschitz {X : Type*} [SeminormedAddCommGroup X]
    {F : X → X → X} {a_F b_F : ℝ} (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F)
    (hF_lip : ∀ x x' y y' : X, ‖F x y - F x' y'‖ ≤ a_F * ‖x - x'‖ + b_F * ‖y - y'‖) :
    Continuous (Function.uncurry F) := by
  let L : ℝ≥0 := ⟨a_F + b_F, add_nonneg ha_F hb_F⟩
  refine (LipschitzWith.of_dist_le_mul (K := L) fun p q ↦ ?_).continuous
  change dist (F p.1 p.2) (F q.1 q.2) ≤ (a_F + b_F) * dist p q
  rw [dist_eq_norm]
  have h1 : ‖p.1 - q.1‖ ≤ dist p q := dist_eq_norm p.1 q.1 ▸ le_max_left (dist p.1 q.1) _
  have h2 : ‖p.2 - q.2‖ ≤ dist p q := dist_eq_norm p.2 q.2 ▸ le_max_right _ (dist p.2 q.2)
  exact (hF_lip p.1 q.1 p.2 q.2).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h1 ha_F)
      (mul_le_mul_of_nonneg_left h2 hb_F)).trans_eq (add_mul a_F b_F (dist p q)).symm)

private lemma norm_pairComp_sub_le {X : Type*} [NormedAddCommGroup X] {T : ℝ} {F : X → X → X}
    (hF : Continuous (Function.uncurry F)) {a_F b_F : ℝ} (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F)
    (hF_lip : ∀ u u' v v' : X, ‖F u v - F u' v'‖ ≤ a_F * ‖u - u'‖ + b_F * ‖v - v'‖)
    (x x' y y' : C(Set.Icc (0 : ℝ) T, X)) :
    ‖pairCompContinuousMap F hF x y - pairCompContinuousMap F hF x' y'‖ ≤
      a_F * ‖x - x'‖ + b_F * ‖y - y'‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  simp only [ContinuousMap.sub_apply, pairCompContinuousMap_apply]
  exact (hF_lip (x s) (x' s) (y s) (y' s)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((x - x').norm_coe_le_norm s) ha_F)
      (mul_le_mul_of_nonneg_left ((y - y').norm_coe_le_norm s) hb_F))

private lemma continuous_eval_at {α X : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup X] (t : α) :
    Continuous (fun w : C(α, X) ↦ w t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun w w' ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ContinuousMap.sub_apply] using
      (w - w').norm_coe_le_norm t).continuous

end LipschitzHelpers

section Existence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma add_add_sub_add_add {G : Type*} [AddCommGroup G] (u₁ u₂ u₃ v₁ v₂ v₃ : G) :
    (u₁ + u₂ + u₃) - (v₁ + v₂ + v₃) = (u₁ - v₁) + (u₂ - v₂) + (u₃ - v₃) := by abel

private lemma sub_add_sub_sub_add {G : Type*} [AddCommGroup G] (u₁ u₂ u₃ v₁ v₂ v₃ : G) :
    (u₁ - u₂ + u₃) - (v₁ - v₂ + v₃) = (u₁ - v₁) - (u₂ - v₂) + (u₃ - v₃) := by abel

private lemma norm_smul_orbit_le (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T C_A c B : ℝ} (hc : 0 ≤ c) (hCA_nn : 0 ≤ C_A)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A)
    {u : X} (hu : ‖u‖ ≤ B) :
    ‖c • semigroupOrbit S T u‖ ≤ c * C_A * B := by
  rw [norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((norm_semigroupOrbit_le_of_bound S hCA_nn hCA u).trans
      (mul_le_mul_of_nonneg_left hu hCA_nn)) hc

/-- Joint perturbation estimate for `(obsParamOp₁, obsParamOp₂)` in both `(α, β)` and `(x, y)`. -/
private lemma norm_obsParamOp_sub_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a_F b_F a_G b_G : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F) (ha_G : 0 ≤ a_G) (hb_G : 0 ≤ b_G)
    (hF_lip : ∀ u u' v v' : X, ‖F u v - F u' v'‖ ≤ a_F * ‖u - u'‖ + b_F * ‖v - v'‖)
    (hG_lip : ∀ u u' v v' : X, ‖G u v - G u' v'‖ ≤ a_G * ‖u - u'‖ + b_G * ‖v - v'‖)
    (α α' β β' : X) (x x' y y' : C(Set.Icc (0 : ℝ) T, X)) :
    let M := observabilityMatrix T C_A a b k a_F b_F a_G b_G
    let C₀ := (1 / a + 1 / (k * b)) * C_A * (C_A + k * C_A + k * b + a)
    ‖obsParamOp₁ S hT a b k F G hF hG α β x y -
        obsParamOp₁ S hT a b k F G hF hG α' β' x' y'‖ ≤
      C₀ * (‖α - α'‖ + ‖β - β'‖) + M 0 0 * ‖x - x'‖ + M 0 1 * ‖y - y'‖ ∧
    ‖obsParamOp₂ S hT a b k F G hF hG α β x y -
        obsParamOp₂ S hT a b k F G hF hG α' β' x' y'‖ ≤
      C₀ * (‖α - α'‖ + ‖β - β'‖) + M 1 0 * ‖x - x'‖ + M 1 1 * ‖y - y'‖ := by
  intro M C₀
  have hCA_nn : 0 ≤ C_A := (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, hT⟩)
  have hST_le : ‖S.realOperator T‖ ≤ C_A := hCA T ⟨hT, le_rfl⟩
  let wF := pairCompContinuousMap F hF x y
  let wF' := pairCompContinuousMap F hF x' y'
  let wG := pairCompContinuousMap G hG x y
  let wG' := pairCompContinuousMap G hG x' y'
  have hwF := norm_pairComp_sub_le hF ha_F hb_F hF_lip x x' y y'
  have hwG := norm_pairComp_sub_le hG ha_G hb_G hG_lip x x' y y'
  have hwFG : ‖(wF - k • wG) - (wF' - k • wG')‖ ≤
      (a_F + k * a_G) * ‖x - x'‖ + (b_F + k * b_G) * ‖y - y'‖ := by
    have heq : (wF - k • wG) - (wF' - k • wG') = (wF - wF') - k • (wG - wG') := by module
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hk.le]
    exact (add_le_add hwF (mul_le_mul_of_nonneg_left hwG hk.le)).trans_eq (by ring)
  let Idiff : X :=
    duhamelIcc S hT (wF - k • wG) (iccEnd hT) - duhamelIcc S hT (wF' - k • wG') (iccEnd hT)
  have hIdiff : ‖Idiff‖ ≤
      T * C_A * ((a_F + k * a_G) * ‖x - x'‖ + (b_F + k * b_G) * ‖y - y'‖) := by
    have hIdiff_eq : Idiff = duhamelIcc S hT ((wF - k • wG) - (wF' - k • wG')) (iccEnd hT) :=
      (DFunLike.congr_fun (duhamelIcc_sub S hT (wF - k • wG) (wF' - k • wG')) (iccEnd hT)).symm
    rw [hIdiff_eq]
    have h_eval : ‖duhamelIcc S hT ((wF - k • wG) - (wF' - k • wG')) (iccEnd hT)‖ ≤
        T * C_A * ‖(wF - k • wG) - (wF' - k • wG')‖ := by
      simpa only [coe_iccEnd] using
        norm_duhamelIcc_apply_le S hT hCA ((wF - k • wG) - (wF' - k • wG')) (iccEnd hT)
    exact h_eval.trans (mul_le_mul_of_nonneg_left hwFG (mul_nonneg hT hCA_nn))
  have hST_α : ‖S.realOperator T (α - α')‖ ≤ C_A * ‖α - α'‖ :=
    ((S.realOperator T).le_opNorm (α - α')).trans
      (mul_le_mul_of_nonneg_right hST_le (norm_nonneg _))
  have hST_β : ‖S.realOperator T (β - β')‖ ≤ C_A * ‖β - β'‖ :=
    ((S.realOperator T).le_opNorm (β - β')).trans
      (mul_le_mul_of_nonneg_right hST_le (norm_nonneg _))
  have horbit_sub : ∀ u v : X, semigroupOrbit S T u - semigroupOrbit S T v =
      semigroupOrbit S T (u - v) := fun u v ↦ by ext t; simp [map_sub]
  have h1a : 0 ≤ 1 / a := one_div_nonneg.mpr ha.le
  have h1kb : 0 ≤ 1 / (k * b) := one_div_nonneg.mpr (mul_pos hk hb).le
  let K_ab : ℝ := C_A + k * C_A + k * b + a
  have hK_ab_nn : 0 ≤ K_ab := by dsimp [K_ab]; positivity
  constructor
  · let init₁ : X :=
      (S.realOperator T α - k • S.realOperator T β + (k * b) • β) -
        (S.realOperator T α' - k • S.realOperator T β' + (k * b) • β')
    have hinit₁_norm : ‖init₁‖ ≤ K_ab * (‖α - α'‖ + ‖β - β'‖) := by
      have heq : init₁ =
          S.realOperator T (α - α') - k • S.realOperator T (β - β') + (k * b) • (β - β') := by
        dsimp [init₁]; rw [map_sub, map_sub]; module
      rw [heq]
      refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hk.le,
        Real.norm_of_nonneg (mul_pos hk hb).le]
      refine (add_le_add (add_le_add hST_α (mul_le_mul_of_nonneg_left hST_β hk.le)) le_rfl).trans ?_
      have hdiff : 0 ≤ (k * C_A + k * b + a) * ‖α - α'‖ + (C_A + a) * ‖β - β'‖ := by positivity
      dsimp [K_ab]; linarith
    have hsplit₁ : obsParamOp₁ S hT a b k F G hF hG α β x y -
        obsParamOp₁ S hT a b k F G hF hG α' β' x' y' =
        (1 / a) • semigroupOrbit S T init₁ +
          (1 / a) • semigroupOrbit S T Idiff + duhamelIcc S hT (wF - wF') := by
      rw [obsParamOp₁_def, obsParamOp₁_def, add_add_sub_add_add, ← smul_sub, ← smul_sub,
        horbit_sub, horbit_sub, ← duhamelIcc_sub]
    have ht₁ : ‖(1 / a) • semigroupOrbit S T init₁‖ ≤ C₀ * (‖α - α'‖ + ‖β - β'‖) := by
      refine (norm_smul_orbit_le S h1a hCA_nn hCA hinit₁_norm).trans ?_
      rw [← mul_assoc]
      have hcoef : (1 / a) * C_A * K_ab ≤ C₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1kb)
          hCA_nn) hK_ab_nn
      exact mul_le_mul_of_nonneg_right hcoef (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have ht₂ := norm_smul_orbit_le S h1a hCA_nn hCA hIdiff
    have ht₃ : ‖duhamelIcc S hT (wF - wF')‖ ≤ T * C_A * (a_F * ‖x - x'‖ + b_F * ‖y - y'‖) :=
      (norm_duhamelIcc_le S hT hCA (wF - wF')).trans
        (mul_le_mul_of_nonneg_left hwF (mul_nonneg hT hCA_nn))
    rw [hsplit₁]
    refine (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht₁ ht₂) ht₃)).trans_eq ?_
    simp only [M, observabilityMatrix_zero_zero, observabilityMatrix_zero_one]; ring
  · let init₂ : X :=
      (-S.realOperator T α + k • S.realOperator T β + a • α) -
        (-S.realOperator T α' + k • S.realOperator T β' + a • α')
    have hinit₂_norm : ‖init₂‖ ≤ K_ab * (‖α - α'‖ + ‖β - β'‖) := by
      have heq : init₂ =
          -S.realOperator T (α - α') + k • S.realOperator T (β - β') + a • (α - α') := by
        dsimp [init₂]; rw [map_sub, map_sub]; module
      rw [heq]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg ha.le]
      refine (add_le_add (add_le_add hST_α (mul_le_mul_of_nonneg_left hST_β hk.le)) le_rfl).trans ?_
      have hdiff : 0 ≤ (k * C_A + k * b) * ‖α - α'‖ + (C_A + k * b + a) * ‖β - β'‖ := by positivity
      dsimp [K_ab]; linarith
    have hsplit₂ : obsParamOp₂ S hT a b k F G hF hG α β x y -
        obsParamOp₂ S hT a b k F G hF hG α' β' x' y' =
        (1 / (k * b)) • semigroupOrbit S T init₂ -
          (1 / (k * b)) • semigroupOrbit S T Idiff + duhamelIcc S hT (wG - wG') := by
      rw [obsParamOp₂_def, obsParamOp₂_def, sub_add_sub_sub_add, ← smul_sub, ← smul_sub,
        horbit_sub, horbit_sub, ← duhamelIcc_sub]
    have ht₁ : ‖(1 / (k * b)) • semigroupOrbit S T init₂‖ ≤ C₀ * (‖α - α'‖ + ‖β - β'‖) := by
      refine (norm_smul_orbit_le S h1kb hCA_nn hCA hinit₂_norm).trans ?_
      rw [← mul_assoc]
      have hcoef : (1 / (k * b)) * C_A * K_ab ≤ C₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h1a)
          hCA_nn) hK_ab_nn
      exact mul_le_mul_of_nonneg_right hcoef (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have ht₂ := norm_smul_orbit_le S h1kb hCA_nn hCA hIdiff
    have ht₃ : ‖duhamelIcc S hT (wG - wG')‖ ≤ T * C_A * (a_G * ‖x - x'‖ + b_G * ‖y - y'‖) :=
      (norm_duhamelIcc_le S hT hCA (wG - wG')).trans
        (mul_le_mul_of_nonneg_left hwG (mul_nonneg hT hCA_nn))
    rw [hsplit₂]
    refine (((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht₁ ht₂) ht₃)).trans_eq ?_
    simp only [M, observabilityMatrix_one_zero, observabilityMatrix_one_one]; ring

/-- Under Lipschitz conditions on `F` and `G` and convergence to zero of `observabilityMatrix`, for
every `(α, β) ∈ X × X` the parameterized operator `(obsParamOp₁, obsParamOp₂)` admits a unique
fixed point in `C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X)` via Perov's fixed-point
theorem. -/
theorem existsUnique_fixedPt_obsParamOp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a_F b_F a_G b_G : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F) (ha_G : 0 ≤ a_G) (hb_G : 0 ≤ b_G)
    (hF_lip : ∀ u u' v v' : X, ‖F u v - F u' v'‖ ≤ a_F * ‖u - u'‖ + b_F * ‖v - v'‖)
    (hG_lip : ∀ u u' v v' : X, ‖G u v - G u' v'‖ ≤ a_G * ‖u - u'‖ + b_G * ‖v - v'‖)
    (hM_conv : IsConvergentToZero (observabilityMatrix T C_A a b k a_F b_F a_G b_G))
    (α β : X) :
    ∃! p : C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X),
      p.1 = obsParamOp₁ S hT a b k F G hF hG α β p.1 p.2 ∧
      p.2 = obsParamOp₂ S hT a b k F G hF hG α β p.1 p.2 := by
  have hCA_nn : 0 ≤ C_A := (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, hT⟩)
  let M := observabilityMatrix T C_A a b k a_F b_F a_G b_G
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    observabilityMatrix_nonneg hT hCA_nn ha.le hb.le hk.le ha_F hb_F ha_G hb_G
  let N₁ : C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X) → C(Set.Icc (0 : ℝ) T, X) :=
    fun p ↦ obsParamOp₁ S hT a b k F G hF hG α β p.1 p.2
  let N₂ : C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X) → C(Set.Icc (0 : ℝ) T, X) :=
    fun p ↦ obsParamOp₂ S hT a b k F G hF hG α β p.1 p.2
  have hcontr : ∀ x u y v : C(Set.Icc (0 : ℝ) T, X),
      dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v ∧
      dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v := by
    intro x u y v
    obtain ⟨h1, h2⟩ := norm_obsParamOp_sub_le S hT ha hb hk hCA hF hG ha_F hb_F ha_G hb_G
      hF_lip hG_lip α α β β x u y v
    simp only [sub_self, norm_zero, add_zero, mul_zero, zero_add] at h1 h2
    simpa only [N₁, N₂, dist_eq_norm] using And.intro h1 h2
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_fixedPt_perov_prod_of_isConvergentToZero hM_nn hM_conv
    hcontr
  exact ⟨p, ⟨congr_arg Prod.fst hp, congr_arg Prod.snd hp⟩,
    fun q hq ↦ hp_uniq q (Prod.ext hq.1 hq.2)⟩

/-- Continuous dependence on `(α, β) ∈ X × X` of the fixed point `(x_{α,β}, y_{α,β})` of
`(obsParamOp₁, obsParamOp₂)` established via `(1 - M)⁻¹` vector comparison. -/
theorem continuous_fixedPt_obsParamOp
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a_F b_F a_G b_G : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F) (ha_G : 0 ≤ a_G) (hb_G : 0 ≤ b_G)
    (hF_lip : ∀ u u' v v' : X, ‖F u v - F u' v'‖ ≤ a_F * ‖u - u'‖ + b_F * ‖v - v'‖)
    (hG_lip : ∀ u u' v v' : X, ‖G u v - G u' v'‖ ≤ a_G * ‖u - u'‖ + b_G * ‖v - v'‖)
    (hM_conv : IsConvergentToZero (observabilityMatrix T C_A a b k a_F b_F a_G b_G))
    {sol : X × X → C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X)}
    (hsol : ∀ p : X × X,
      (sol p).1 = obsParamOp₁ S hT a b k F G hF hG p.1 p.2 (sol p).1 (sol p).2 ∧
      (sol p).2 = obsParamOp₂ S hT a b k F G hF hG p.1 p.2 (sol p).1 (sol p).2) :
    Continuous sol := by
  have hCA_nn : 0 ≤ C_A := (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, hT⟩)
  let M := observabilityMatrix T C_A a b k a_F b_F a_G b_G
  have hM_nn : ∀ i j, 0 ≤ M i j :=
    observabilityMatrix_nonneg hT hCA_nn ha.le hb.le hk.le ha_F hb_F ha_G hb_G
  obtain ⟨_, hinv_nn⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hM_nn).mp hM_conv
  let C₀ : ℝ := (1 / a + 1 / (k * b)) * C_A * (C_A + k * C_A + k * b + a)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let w : Fin 2 → ℝ := (1 - M)⁻¹ *ᵥ ![1, 1]
  have hw_nn : ∀ i, 0 ≤ w i := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] <;>
      exact add_nonneg (hinv_nn _ 0) (hinv_nn _ 1)
  let L_const : ℝ := 2 * C₀ * max (w 0) (w 1)
  have hL_nn : 0 ≤ L_const :=
    mul_nonneg (mul_nonneg zero_le_two hC₀_nn) (le_max_of_le_left (hw_nn 0))
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L_const, hL_nn⟩) fun p q ↦ ?_).continuous
  let u : Fin 2 → ℝ := ![‖(sol p).1 - (sol q).1‖, ‖(sol p).2 - (sol q).2‖]
  let δ : ℝ := C₀ * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)
  have hδ_le : δ ≤ 2 * C₀ * dist p q := by
    have hp1 : ‖p.1 - q.1‖ ≤ dist p q := dist_eq_norm p.1 q.1 ▸ le_max_left (dist p.1 q.1) _
    have hp2 : ‖p.2 - q.2‖ ≤ dist p q := dist_eq_norm p.2 q.2 ▸ le_max_right _ (dist p.2 q.2)
    dsimp [δ]; linarith [mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) hC₀_nn]
  let c : Fin 2 → ℝ := δ • ![1, 1]
  have hu_le : ∀ i, u i ≤ (M *ᵥ u) i + c i := by
    obtain ⟨hb1, hb2⟩ := norm_obsParamOp_sub_le S hT ha hb hk hCA hF hG ha_F hb_F ha_G hb_G
      hF_lip hG_lip p.1 q.1 p.2 q.2 (sol p).1 (sol q).1 (sol p).2 (sol q).2
    rw [← (hsol p).1, ← (hsol q).1] at hb1
    rw [← (hsol p).2, ← (hsol q).2] at hb2
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
      simp only [u, c, δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, mul_one] <;>
      linarith
  have hinv_le := vec_le_inv_one_sub_mulVec hM_nn hM_conv hu_le
  have hc_mul : (1 - M)⁻¹ *ᵥ c = δ • w := Matrix.mulVec_smul _ δ _
  have hcomp0 : ‖(sol p).1 - (sol q).1‖ ≤ L_const * dist p q := by
    have h0 := hinv_le 0; rw [hc_mul] at h0
    simp only [u, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
    exact h0.trans ((mul_le_mul hδ_le (le_max_left _ _) (hw_nn 0) (by positivity)).trans_eq
      (by dsimp [L_const]; ring))
  have hcomp1 : ‖(sol p).2 - (sol q).2‖ ≤ L_const * dist p q := by
    have h1 := hinv_le 1; rw [hc_mul] at h1
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h1
    exact h1.trans ((mul_le_mul hδ_le (le_max_right _ _) (hw_nn 1) (by positivity)).trans_eq
      (by dsimp [L_const]; ring))
  change max (dist (sol p).1 (sol q).1) (dist (sol p).2 (sol q).2) ≤ L_const * dist p q
  rw [dist_eq_norm, dist_eq_norm]
  exact max_le hcomp0 hcomp1

/-! ### 5. Existence of mild solutions to the mutual control problem -/

/-- Algebraic reduction along `β = -(a / (k * b)) • α`: if `((1 / 2) * (1 / a + 1 / b)) • S(T)α +
(1 / (2 * a)) • I_{F,G}(x, y) = α` for a fixed point `(x, y)` of `(obsParamOp₁, obsParamOp₂)` at
`(α, -(a / (k * b)) • α)`, then `(x(0), y(0)) = (α, -(a / (k * b)) • α)`. -/
private lemma initial_eq_of_fixedPt_obsParamOp_subspace
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T a b k : ℝ}
    (hT : 0 ≤ T) (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0)
    {F G : X → X → X} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    {α : X} {x y : C(Set.Icc (0 : ℝ) T, X)}
    (hx_fp : x = obsParamOp₁ S hT a b k F G hF hG α (-(a / (k * b)) • α) x y)
    (hy_fp : y = obsParamOp₂ S hT a b k F G hF hG α (-(a / (k * b)) • α) x y)
    (hΨ_fp : ((1 / 2) * (1 / a + 1 / b)) • S.realOperator T α +
      (1 / (2 * a)) • duhamelIcc S hT
        (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT) = α) :
    x (iccZero hT) = α ∧ y (iccZero hT) = -(a / (k * b)) • α := by
  let β : X := -(a / (k * b)) • α
  let I_val : X := duhamelIcc S hT
    (pairCompContinuousMap F hF x y - k • pairCompContinuousMap G hG x y) (iccEnd hT)
  have hkb : k * b ≠ 0 := mul_ne_zero hk hb
  have hβ_kb : (k * b) • β = -(a • α) := by
    dsimp [β]; rw [smul_smul, show (k * b) * -(a / (k * b)) = -a by field_simp [hkb], neg_smul]
  have hβ_ST : -k • S.realOperator T β = (a / b) • S.realOperator T α := by
    dsimp [β]; rw [map_smul, smul_smul, show -k * -(a / (k * b)) = a / b by field_simp [hk, hb]]
  have hx0_raw : x (iccZero hT) =
      (1 / a) • (S.realOperator T α - k • S.realOperator T β + (k * b) • β + I_val) := by
    simpa only [obsParamOp₁_iccZero] using DFunLike.congr_fun hx_fp (iccZero hT)
  have hy0_raw : y (iccZero hT) =
      (1 / (k * b)) • (-S.realOperator T α + k • S.realOperator T β + a • α - I_val) := by
    simpa only [obsParamOp₂_iccZero] using DFunLike.congr_fun hy_fp (iccZero hT)
  have hx0_eq : x (iccZero hT) =
      (1 / a + 1 / b) • S.realOperator T α - α + (1 / a) • I_val := by
    have hsub : S.realOperator T α - k • S.realOperator T β + (k * b) • β =
        (1 + a / b) • S.realOperator T α - a • α := by
      calc S.realOperator T α - k • S.realOperator T β + (k * b) • β
          = S.realOperator T α + (-k • S.realOperator T β) + (k * b) • β := by module
        _ = S.realOperator T α + (a / b) • S.realOperator T α + -(a • α) := by rw [hβ_ST, hβ_kb]
        _ = (1 + a / b) • S.realOperator T α - a • α := by
            rw [add_smul, one_smul, sub_eq_add_neg]
    rw [hx0_raw, hsub, smul_add, smul_sub, smul_smul, smul_smul, one_div_mul_cancel ha, one_smul,
      show (1 / a) * (1 + a / b) = 1 / a + 1 / b by field_simp [ha, hb]]
  have hx0_star : x (iccZero hT) = α := by
    have h2Ψ : (1 / a + 1 / b) • S.realOperator T α + (1 / a) • I_val = (2 : ℝ) • α := by
      calc (1 / a + 1 / b) • S.realOperator T α + (1 / a) • I_val
          = (2 : ℝ) • (((1 / 2) * (1 / a + 1 / b)) • S.realOperator T α +
              (1 / (2 * a)) • I_val) := by
            rw [smul_add, smul_smul, smul_smul,
              show 2 * ((1 / 2) * (1 / a + 1 / b)) = 1 / a + 1 / b by ring,
              show 2 * (1 / (2 * a)) = 1 / a by field_simp [ha]]
        _ = (2 : ℝ) • α := by rw [hΨ_fp]
    rw [hx0_eq]
    calc (1 / a + 1 / b) • S.realOperator T α - α + (1 / a) • I_val
        = ((1 / a + 1 / b) • S.realOperator T α + (1 / a) • I_val) - α := by module
      _ = ((1 : ℝ) + 1) • α - α := by rw [h2Ψ]; norm_num
      _ = α := by rw [add_smul, one_smul, add_sub_cancel_right]
  have hsum_zero : a • x (iccZero hT) + (k * b) • y (iccZero hT) = 0 := by
    have ha_x : a • x (iccZero hT) =
        S.realOperator T α - k • S.realOperator T β + (k * b) • β + I_val := by
      rw [hx0_raw, smul_smul, mul_one_div_cancel ha, one_smul]
    have hkb_y : (k * b) • y (iccZero hT) =
        -S.realOperator T α + k • S.realOperator T β + a • α - I_val := by
      rw [hy0_raw, smul_smul, mul_one_div_cancel hkb, one_smul]
    rw [ha_x, hkb_y]
    calc (S.realOperator T α - k • S.realOperator T β + (k * b) • β + I_val) +
          (-S.realOperator T α + k • S.realOperator T β + a • α - I_val)
        = (k * b) • β + a • α := by module
      _ = -(a • α) + a • α := by rw [hβ_kb]
      _ = 0 := neg_add_cancel _
  refine ⟨hx0_star, ?_⟩
  rw [hx0_star] at hsum_zero
  have hkb_y : (k * b) • y (iccZero hT) = -(a • α) := eq_neg_of_add_eq_zero_right hsum_zero
  calc y (iccZero hT)
      = (1 / (k * b)) • ((k * b) • y (iccZero hT)) := by
        rw [smul_smul, one_div_mul_cancel hkb, one_smul]
    _ = (1 / (k * b)) • -(a • α) := by rw [hkb_y]
    _ = -(a / (k * b)) • α := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring

/-- Existence of a mild solution `(x, y)` to the coupled evolution system with proportional mutual
controllability condition on `Set.Icc (0 : ℝ) T`, assuming an operator-norm bound `C_A` for `S` on
`Set.Icc (0 : ℝ) T`, global Lipschitz conditions on `F` and `G`, boundedness of `F - k • G`,
convergence to zero of `observabilityMatrix`, compactness of `S`, and
`‖S(T)‖ < 2 / (1 / a + 1 / b)`. -/
theorem exists_mutualControlMildSolution_observability_of_bound_Icc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T a b k C_A a_F b_F a_G b_G : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A)
    {F G : X → X → X}
    (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F) (ha_G : 0 ≤ a_G) (hb_G : 0 ≤ b_G)
    (hF_lip : ∀ x x' y y' : X, ‖F x y - F x' y'‖ ≤ a_F * ‖x - x'‖ + b_F * ‖y - y'‖)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a_G * ‖x - x'‖ + b_G * ‖y - y'‖)
    (hFG_bdd : Bornology.IsBounded (Set.range (fun p : X × X ↦ F p.1 p.2 - k • G p.1 p.2)))
    (hM_conv : IsConvergentToZero (observabilityMatrix T C_A a b k a_F b_F a_G b_G))
    (hS_compact : IsCompactSemigroup S)
    (hST_norm : ‖S.realOperator T‖ < 2 / (1 / a + 1 / b)) :
    ∃ x y : C(Set.Icc (0 : ℝ) T, X), IsMutualControlMildSolution S hT.le a b k F G x y := by
  have hF : Continuous (Function.uncurry F) := continuous_uncurry_of_lipschitz ha_F hb_F hF_lip
  have hG : Continuous (Function.uncurry G) := continuous_uncurry_of_lipschitz ha_G hb_G hG_lip
  have hCA_nn : 0 ≤ C_A := (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, hT.le⟩)
  let sol : X × X → C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X) := fun p ↦
    Classical.choose (existsUnique_fixedPt_obsParamOp S hT.le ha hb hk hCA hF hG
      ha_F hb_F ha_G hb_G hF_lip hG_lip hM_conv p.1 p.2)
  have hsol_spec : ∀ p : X × X,
      (sol p).1 = obsParamOp₁ S hT.le a b k F G hF hG p.1 p.2 (sol p).1 (sol p).2 ∧
      (sol p).2 = obsParamOp₂ S hT.le a b k F G hF hG p.1 p.2 (sol p).1 (sol p).2 := fun p ↦
    (Classical.choose_spec (existsUnique_fixedPt_obsParamOp S hT.le ha hb hk hCA hF hG
      ha_F hb_F ha_G hb_G hF_lip hG_lip hM_conv p.1 p.2)).1
  have hsol_cont : Continuous sol :=
    continuous_fixedPt_obsParamOp S hT.le ha hb hk hCA hF hG ha_F hb_F ha_G hb_G
      hF_lip hG_lip hM_conv hsol_spec
  let β_map : X → X := fun α ↦ -(a / (k * b)) • α
  let x_α : X → C(Set.Icc (0 : ℝ) T, X) := fun α ↦ (sol (α, β_map α)).1
  let y_α : X → C(Set.Icc (0 : ℝ) T, X) := fun α ↦ (sol (α, β_map α)).2
  have hxy_cont : Continuous (fun α : X ↦ (x_α α, y_α α)) :=
    hsol_cont.comp (continuous_id.prodMk (continuous_id.const_smul _))
  let wFG : X → C(Set.Icc (0 : ℝ) T, X) := fun α ↦
    pairCompContinuousMap F hF (x_α α) (y_α α) -
      k • pairCompContinuousMap G hG (x_α α) (y_α α)
  have hwFG_cont : Continuous wFG :=
    ((continuous_pairCompContinuousMap hF).comp hxy_cont).sub
      (((continuous_pairCompContinuousMap hG).comp hxy_cont).const_smul k)
  let I_α : X → X := fun α ↦ duhamelIcc S hT.le (wFG α) (iccEnd hT.le)
  have hI_cont : Continuous I_α :=
    (continuous_eval_at (iccEnd hT.le)).comp ((continuous_duhamelIcc S hT.le).comp hwFG_cont)
  let c₁ : ℝ := (1 / 2) * (1 / a + 1 / b)
  let c₂ : ℝ := 1 / (2 * a)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  let Ψ : X → X := fun α ↦ c₁ • S.realOperator T α + c₂ • I_α α
  have hΨ_cont : Continuous Ψ :=
    ((S.realOperator T).continuous.const_smul c₁).add (hI_cont.const_smul c₂)
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hFG_bdd
  let B : ℝ := max B₀ 0
  have hwFG_norm : ∀ α : X, ‖wFG α‖ ≤ B := fun α ↦
    (ContinuousMap.norm_le _ (le_max_right B₀ 0)).mpr fun s ↦ by
      simp only [wFG, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        pairCompContinuousMap_apply]
      exact (hB₀ _ ⟨(x_α α s, y_α α s), rfl⟩).trans (le_max_left B₀ 0)
  have hI_norm : ∀ α : X, ‖I_α α‖ ≤ T * C_A * B := fun α ↦ by
    have h_eval : ‖I_α α‖ ≤ T * C_A * ‖wFG α‖ := by
      simpa only [I_α, coe_iccEnd] using
        norm_duhamelIcc_apply_le S hT.le hCA (wFG α) (iccEnd hT.le)
    exact h_eval.trans (mul_le_mul_of_nonneg_left (hwFG_norm α) (mul_nonneg hT.le hCA_nn))
  let q : ℝ := c₁ * ‖S.realOperator T‖
  have h1q_pos : 0 < 1 - q := by
    have h_ab : 0 < 1 / a + 1 / b := by positivity
    have hmul : (1 / a + 1 / b) * ‖S.realOperator T‖ < 2 := (lt_div_iff₀' h_ab).mp hST_norm
    dsimp [q, c₁]; linarith
  let M₀ : ℝ := c₂ * (T * C_A * B)
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀, B]; positivity
  let R : ℝ := M₀ / (1 - q)
  have hR_nn : 0 ≤ R := div_nonneg hM₀_nn h1q_pos.le
  have hΨ_ball : ∀ α ∈ closedBall (0 : X) R, Ψ α ∈ closedBall (0 : X) R := fun α hα ↦ by
    rw [mem_closedBall_zero_iff] at hα ⊢
    have hq_nn : 0 ≤ q := mul_nonneg hc₁_pos.le (norm_nonneg _)
    have hR_eq : q * R + M₀ = R := by linarith [mul_div_cancel₀ M₀ h1q_pos.ne']
    calc ‖c₁ • S.realOperator T α + c₂ • I_α α‖
        ≤ ‖c₁ • S.realOperator T α‖ + ‖c₂ • I_α α‖ := norm_add_le _ _
      _ = c₁ * ‖S.realOperator T α‖ + c₂ * ‖I_α α‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁_pos.le, Real.norm_of_nonneg hc₂_pos.le]
      _ ≤ c₁ * (‖S.realOperator T‖ * ‖α‖) + c₂ * (T * C_A * B) :=
          add_le_add (mul_le_mul_of_nonneg_left ((S.realOperator T).le_opNorm α) hc₁_pos.le)
            (mul_le_mul_of_nonneg_left (hI_norm α) hc₂_pos.le)
      _ = q * ‖α‖ + M₀ := by dsimp [q, M₀]; ring
      _ ≤ q * R + M₀ := add_le_add (mul_le_mul_of_nonneg_left hα hq_nn) le_rfl
      _ = R := hR_eq
  let K₀ : Set X := closure ((S.realOperator T : X →ₗ[ℝ] X) '' closedBall (0 : X) R)
  have hK₁ : IsCompact ((fun u : X ↦ c₁ • u) '' K₀) :=
    ((hS_compact.isCompactOperator_realOperator hT).isCompact_closure_image_closedBall
      (f := (S.realOperator T : X →ₗ[ℝ] X)) R).image (continuous_id.const_smul c₁)
  have hW_bdd : Bornology.IsBounded (Set.range wFG) :=
    isBounded_iff_forall_norm_le.mpr ⟨B, fun _ ⟨α, hα⟩ ↦ hα ▸ hwFG_norm α⟩
  let K_I : Set X :=
    closure ((fun w : C(Set.Icc (0 : ℝ) T, X) ↦ duhamelIcc S hT.le w (iccEnd hT.le)) ''
      Set.range wFG)
  have hK₂ : IsCompact ((fun u : X ↦ c₂ • u) '' K_I) :=
    (hS_compact.isCompact_closure_duhamel_eval hT.le (iccEnd hT.le) hW_bdd).image
      (continuous_id.const_smul c₂)
  let K : Set X :=
    (fun p : X × X ↦ p.1 + p.2) '' (((fun u : X ↦ c₁ • u) '' K₀) ×ˢ ((fun u : X ↦ c₂ • u) '' K_I))
  have hK : IsCompact K := (hK₁.prod hK₂).image continuous_add
  have hΨ_K : ∀ α ∈ closedBall (0 : X) R, Ψ α ∈ K := fun α hα ↦
    ⟨(c₁ • S.realOperator T α, c₂ • I_α α),
      ⟨⟨S.realOperator T α, subset_closure ⟨α, hα, rfl⟩, rfl⟩,
       ⟨I_α α, subset_closure ⟨wFG α, ⟨α, rfl⟩, rfl⟩, rfl⟩⟩, rfl⟩
  obtain ⟨α_star, -, hΨ_fp⟩ := exists_fixed_point_on_closedBall hR_nn hΨ_cont hΨ_ball hK hΨ_K
  obtain ⟨hx_fp, hy_fp⟩ := hsol_spec (α_star, β_map α_star)
  obtain ⟨hx0_star, hy0_star⟩ := initial_eq_of_fixedPt_obsParamOp_subspace S hT.le ha.ne' hb.ne'
    hk.ne' hF hG hx_fp hy_fp hΨ_fp
  refine ⟨x_α α_star, y_α α_star, ?_⟩
  rw [← isFixedPt_obsOp_iff_isMutualControlMildSolution_of_pos S hT.le ha hb hk hF hG,
    obsOp₁_def, obsOp₂_def, hx0_star, hy0_star]
  exact ⟨hx_fp, hy_fp⟩

/-- Existence of a mild solution `(x, y) ∈ C(Set.Icc (0 : ℝ) T, X) × C(Set.Icc (0 : ℝ) T, X)` to
the abstract evolution mutual control problem under global Lipschitz conditions on `F` and `G`,
boundedness of `F - k • G` on `X × X`, convergence to zero of `observabilityMatrix`, compactness of
the `C₀`-semigroup `S`, and `‖S.realOperator T‖ < 2 / (1 / a + 1 / b)`. -/
theorem exists_mutualControlMildSolution_observability
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T a b k C_A a_F b_F a_G b_G : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * T), ‖S.realOperator t‖ ≤ C_A) {F G : X → X → X}
    (ha_F : 0 ≤ a_F) (hb_F : 0 ≤ b_F) (ha_G : 0 ≤ a_G) (hb_G : 0 ≤ b_G)
    (hF_lip : ∀ x x' y y' : X, ‖F x y - F x' y'‖ ≤ a_F * ‖x - x'‖ + b_F * ‖y - y'‖)
    (hG_lip : ∀ x x' y y' : X, ‖G x y - G x' y'‖ ≤ a_G * ‖x - x'‖ + b_G * ‖y - y'‖)
    (hFG_bdd : Bornology.IsBounded (Set.range (fun p : X × X ↦ F p.1 p.2 - k • G p.1 p.2)))
    (hM_conv : IsConvergentToZero (observabilityMatrix T C_A a b k a_F b_F a_G b_G))
    (hS_compact : IsCompactSemigroup S)
    (hST_norm : ‖S.realOperator T‖ < 2 / (1 / a + 1 / b)) :
    ∃ x y : C(Set.Icc (0 : ℝ) T, X), IsMutualControlMildSolution S hT.le a b k F G x y :=
  exists_mutualControlMildSolution_observability_of_bound_Icc S hT ha hb hk
    (fun t ht ↦ hCA t ⟨ht.1, by linarith [ht.2]⟩) ha_F hb_F ha_G hb_G hF_lip hG_lip
    hFG_bdd hM_conv hS_compact hST_norm

end Existence

/-! ### 6. Joint hypothesis satisfiability on a coupled nonlinear evolution system -/

section NonVacuity

private def unitClamp (u : ℝ) : ℝ := max (-1) (min 1 u)

private lemma norm_unitClamp_le (u : ℝ) : ‖unitClamp u‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left (-1) (min 1 u), max_le (by norm_num) (min_le_left 1 u)⟩

private lemma norm_unitClamp_sub_le (u v : ℝ) : ‖unitClamp u - unitClamp v‖ ≤ ‖u - v‖ := by
  have h1 : LipschitzWith 1 (fun r : ℝ ↦ min (1 : ℝ) r) :=
    LipschitzWith.const_min LipschitzWith.id 1
  have h2 : LipschitzWith 1 unitClamp := LipschitzWith.const_max h1 (-1)
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h2.dist_le_mul u v

/-- Concrete coupled nonlinear non-vacuity witness showing that all hypotheses of
`exists_mutualControlMildSolution_observability` hold simultaneously for the compact contraction
semigroup `S(t) = e^{-t} id` on `ℝ`, `T = a = b = k = C_A = 1`, and bounded coupled Lipschitz
nonlinearities `F(x, y) = (1 / 10) * clamp(x) + (1 / 20) * clamp(y)` and
`G(x, y) = (1 / 20) * clamp(x) + (1 / 10) * clamp(y)`. -/
theorem exists_example_observability :
    ∃ (S : TauCeti.Semigroups.ContractionSemigroup ℝ) (F G : ℝ → ℝ → ℝ),
      (∀ u v : ℝ, F u v ≠ F 0 0 → u ≠ 0 ∨ v ≠ 0) ∧ F 1 0 ≠ F 0 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * 1),
        ‖S.toStronglyContinuousSemigroup.realOperator t‖ ≤ 1) ∧
      (∀ x x' y y' : ℝ,
        ‖F x y - F x' y'‖ ≤ (1 / 10 : ℝ) * ‖x - x'‖ + (1 / 20 : ℝ) * ‖y - y'‖) ∧
      (∀ x x' y y' : ℝ,
        ‖G x y - G x' y'‖ ≤ (1 / 20 : ℝ) * ‖x - x'‖ + (1 / 10 : ℝ) * ‖y - y'‖) ∧
      Bornology.IsBounded (Set.range (fun p : ℝ × ℝ ↦ F p.1 p.2 - (1 : ℝ) • G p.1 p.2)) ∧
      IsConvergentToZero (observabilityMatrix 1 1 1 1 1 (1 / 10) (1 / 20) (1 / 20) (1 / 10)) ∧
      IsCompactSemigroup S.toStronglyContinuousSemigroup ∧
      ‖S.toStronglyContinuousSemigroup.realOperator 1‖ < 2 / (1 / 1 + 1 / 1) ∧
      ∃ x y : C(Set.Icc (0 : ℝ) 1, ℝ),
        IsMutualControlMildSolution S.toStronglyContinuousSemigroup zero_le_one 1 1 1 F G x y := by
  let S := expDecayContractionSemigroup
  let F : ℝ → ℝ → ℝ := fun u v ↦ (1 / 10 : ℝ) * unitClamp u + (1 / 20 : ℝ) * unitClamp v
  let G : ℝ → ℝ → ℝ := fun u v ↦ (1 / 20 : ℝ) * unitClamp u + (1 / 10 : ℝ) * unitClamp v
  have hCA : ∀ t ∈ Set.Icc (0 : ℝ) (2 * 1),
      ‖S.toStronglyContinuousSemigroup.realOperator t‖ ≤ 1 := fun t _ ↦
    norm_realOperator_contraction_le_one S t
  have hlip_pair : ∀ (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → ∀ x x' y y' : ℝ,
      ‖(c₁ * unitClamp x + c₂ * unitClamp y) - (c₁ * unitClamp x' + c₂ * unitClamp y')‖ ≤
        c₁ * ‖x - x'‖ + c₂ * ‖y - y'‖ := fun c₁ c₂ hc₁ hc₂ x x' y y' ↦ by
    have hsplit : (c₁ * unitClamp x + c₂ * unitClamp y) -
        (c₁ * unitClamp x' + c₂ * unitClamp y') =
        c₁ • (unitClamp x - unitClamp x') + c₂ • (unitClamp y - unitClamp y') := by
      simp only [smul_eq_mul]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_unitClamp_sub_le x x') hc₁)
      (mul_le_mul_of_nonneg_left (norm_unitClamp_sub_le y y') hc₂)
  have hF_lip : ∀ x x' y y' : ℝ,
      ‖F x y - F x' y'‖ ≤ (1 / 10 : ℝ) * ‖x - x'‖ + (1 / 20 : ℝ) * ‖y - y'‖ :=
    hlip_pair (1 / 10) (1 / 20) (by norm_num) (by norm_num)
  have hG_lip : ∀ x x' y y' : ℝ,
      ‖G x y - G x' y'‖ ≤ (1 / 20 : ℝ) * ‖x - x'‖ + (1 / 10 : ℝ) * ‖y - y'‖ :=
    hlip_pair (1 / 20) (1 / 10) (by norm_num) (by norm_num)
  have hFG_bdd : Bornology.IsBounded
      (Set.range (fun p : ℝ × ℝ ↦ F p.1 p.2 - (1 : ℝ) • G p.1 p.2)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩
    dsimp only
    have hdiff : F u v - (1 : ℝ) • G u v =
        (1 / 20 : ℝ) • unitClamp u - (1 / 20 : ℝ) • unitClamp v := by
      dsimp [F, G, smul_eq_mul]; ring
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := norm_unitClamp_le u
    have h2 := norm_unitClamp_le v
    norm_num at h1 h2 ⊢
    linarith
  have hM_nn : ∀ i j,
      0 ≤ observabilityMatrix 1 1 1 1 1 (1 / 10) (1 / 20) (1 / 20) (1 / 10) i j :=
    observabilityMatrix_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM_conv :
      IsConvergentToZero (observabilityMatrix 1 1 1 1 1 (1 / 10) (1 / 20) (1 / 20) (1 / 10)) := by
    rw [isConvergentToZero_fin_two_entry_iff hM_nn]
    norm_num
  have hST_norm : ‖S.toStronglyContinuousSemigroup.realOperator 1‖ < 2 / (1 / 1 + 1 / 1) := by
    rw [expDecay_norm_realOperator zero_le_one]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨S, F, G, ?_, ?_, hCA, hF_lip, hG_lip, hFG_bdd, hM_conv, isCompactSemigroup_expDecay,
    hST_norm, ?_⟩
  · intro u v hne
    by_contra! h0
    exact hne (by rw [h0.1, h0.2])
  · dsimp [F, unitClamp]; norm_num
  · exact exists_mutualControlMildSolution_observability S.toStronglyContinuousSemigroup
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hCA (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hF_lip hG_lip hFG_bdd hM_conv isCompactSemigroup_expDecay
      hST_norm

end NonVacuity

end Papers.arxiv_2409_09805

end

end
