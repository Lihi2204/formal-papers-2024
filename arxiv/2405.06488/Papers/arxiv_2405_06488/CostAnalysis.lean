module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Novo, Eduardo Terrés, "Can Neural
   Networks learn Finite Elements?", arXiv:2405.06488 (v1), https://arxiv.org/abs/2405.06488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2405_06488.SUPG

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Cost-Function Discretization, Source Discrepancies, and Weight Regularization

This module formalizes the neural network finite-element reproduction theorem, the discrete PDE
cost functionals for the diffusion-dominated and SUPG-stabilized convection-dominated regimes
(including both literal source formulas and sharp repaired formulations), and `L²` parameter
regularization from Novo and Terrés (`arXiv:2405.06488v1`), under standard Lean axioms.
Downstream learning-regime comparisons (free-hidden nodal blindness versus fixed-hidden unique
recovery and the convection-dominated inviscid limit cost) are formalized in
`Papers.arxiv_2405_06488.LearningAnalysis`.

## Main declarations

- **Exact network realization (`Proposition 1`)**: `galerkinMimicParams`,
  `evalMimicNet_galerkinMimicParams`, `evalMimicNet_galerkinMimicParams_eq_h10RepL`,
  `exists_ne_mimicParams_eq_galerkinFEFun`, `supgMimicParams`, `evalMimicNet_supgMimicParams`,
  `exists_ne_mimicParams_eq_supgFEFun`, `upwindGalerkinMimicParams`,
  `evalMimicNet_upwindGalerkinMimicParams`.
- **Discrete diffusion bracket & Galerkin cost**: `discreteDiffusionBracket`,
  `stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket`, `paperLiteralGalerkinCost`,
  `galerkinCost`, `paperLiteralGalerkinCost_galerkinFEFun_eq`,
  `paperLiteralGalerkinCost_galerkinFEFun_pos`, `paperLiteralGalerkinCost_uniformTwo_pos`,
  `galerkinCost_nonneg`, `galerkinCost_residual_eq`, `galerkinCost_eq_zero_iff`,
  `galerkinCost_galerkinFEFun`, `galerkinCost_evalMimicNet_galerkinMimicParams`,
  `isMinOn_galerkinCost_galerkinMimicParams`.
- **SUPG cost & mesh comparison**: `paperLiteralSupgCost`, `uniformSupgCost`, `supgCost`,
  `supgCoeffVec_ne_zero`, `supgFESolution_ne_zero`,
  `paperLiteralSupgCost_uniformPartition_supgFEFun_eq`,
  `paperLiteralSupgCost_uniformPartition_supgFEFun_pos`, `paperLiteralSupgCost_uniformTwo_pos`,
  `uniformSupgCost_nonuniformTwo_supgFEFun_pos`, `supgCost_uniformPartition_eq_uniformSupgCost`,
  `supgCost_eq_zero_iff`, `uniformSupgCost_eq_zero_iff`,
  `uniformSupgCost_uniformPartition_eq_zero_iff`, `supgCost_evalMimicNet_supgMimicParams`,
  `isMinOn_supgCost_supgMimicParams`, `isMinOn_uniformSupgCost_uniformPartition_supgMimicParams`.
- **`L²` weight regularization**: `paramNormSq`, `paramNormSq_nonneg`, `paramNormSq_eq_zero_iff`,
  `regularizedGalerkinCost`, `regularizedSupgCost`, `regularizedGalerkinCost_pos`,
  `regularizedSupgCost_pos`.

## Source correspondence

From `NN_fem_v_final_3.tex` (`arXiv:2405.06488v1`):
- Section 2, Proposition 1 (`\label{prop1}`, lines 196–232): `galerkinMimicParams`,
  `evalMimicNet_galerkinMimicParams`, `evalMimicNet_galerkinMimicParams_eq_h10RepL`,
  `exists_ne_mimicParams_eq_galerkinFEFun`, `supgMimicParams`, `evalMimicNet_supgMimicParams`.
- Section 2, cost functions `\eqref{cost_1}` and `\eqref{cost_2}` (lines 237–253):
  `discreteDiffusionBracket`, `paperLiteralGalerkinCost`, `galerkinCost`,
  `galerkinCost_eq_zero_iff`, `isMinOn_galerkinCost_galerkinMimicParams`, `paperLiteralSupgCost`,
  `uniformSupgCost`, `supgCost`, `supgCost_eq_zero_iff`, `isMinOn_supgCost_supgMimicParams`.
- Section 3, `L²` parameter regularization `β ‖w‖²` (lines 257–258): `paramNormSq`,
  `regularizedGalerkinCost`, `regularizedSupgCost`, `regularizedGalerkinCost_pos`,
  `regularizedSupgCost_pos`.

## Formalization Notes

- **Sign of the diffusion bracket in `\eqref{cost_1}` and `\eqref{cost_2}` (lines 238–240,
  249–251)**: The discrete bracket
  `-(1/h_{i-1}) F(x_{i-1}) + (1/h_{i-1} + 1/h_i) F(x_i) - (1/h_i) F(x_{i+1})`
  equals `(K u)_i` (the nodal stiffness row corresponding to `-u''`, already carrying the minus
  sign from integration by parts). Multiplying this bracket by `-ε` instead of `+ε` yields
  `-ε (K u)_i + (C u)_i - f_i = -2 ε (K u)_i` when `A u = (ε K + C) u = f`. Because `K` is
  positive definite and `u_h ≠ 0` (and `u_h^s ≠ 0`) for every `N ≥ 2` and `ε > 0`, the literal
  displayed expressions satisfy `paperLiteralGalerkinCost > 0` at `u_h` and
  `paperLiteralSupgCost > 0` at `u_h^s` (`paperLiteralGalerkinCost_galerkinFEFun_pos`,
  `paperLiteralSupgCost_uniformPartition_supgFEFun_pos`). Replacing `-ε` by `+ε` gives
  `galerkinCost` and `supgCost`, which vanish if and only if `F` matches `u_h` (respectively
  `u_h^s`) at all partition nodes `x_0, ..., x_N`.
- **Right-hand-side load term in `\eqref{cost_2}` on non-uniform partitions (lines 249–253)**:
  Even after repairing `-ε` to `+ε` (`uniformSupgCost`), `\eqref{cost_2}` retains the standard
  Galerkin load `(h_{i-1} + h_i) / 2`, whereas Brooks–Hughes SUPG with `δ_k = h_k / 2` on
  `(x_k, x_{k+1})` produces nodal load `(h_{i-1} + h_i)/2 + δ_{i-1} - δ_i = h_{i-1}`. The two
  loads coincide on every uniform partition (`supgCost_uniformPartition_eq_uniformSupgCost`)—as in
  all numerical experiments in Section 3—and differ on non-uniform partitions such as `![0, 1/3, 1]`
  (`uniformSupgCost_nonuniformTwo_supgFEFun_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06488

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace Topology Matrix

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Exact ReLU Network Realization of `u_h` and `u_h^s` (`Proposition 1`) -/

section NetworkRealization

/-- Stacked three-layer ReLU network parameters `(W^{[2]}, b^{[2]}, W^{[3]})` realizing the
standard Galerkin finite element approximation `u_h`. -/
def galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : MimicNetParams N :=
  mimicParamsOfCoeffs hN x (galerkinCoeffVec hN hx hε)

/-- Definitional unfolding of `galerkinMimicParams`. -/
theorem galerkinMimicParams_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinMimicParams hN hx hε = mimicParamsOfCoeffs hN x (galerkinCoeffVec hN hx hε) := by rfl

/-- Hidden-layer weight entry of `galerkinMimicParams` on block `(i, r)`. -/
@[simp, grind =]
theorem w2_galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (k : Fin (3 * (N - 1))) (col : Fin 1) :
    (galerkinMimicParams hN hx hε).w2 k col =
      basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col := by
  rw [galerkinMimicParams_def, w2_mimicParamsOfCoeffs]

/-- Hidden-layer bias entry of `galerkinMimicParams` on block `(i, r)`. -/
@[simp, grind =]
theorem b2_galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (k : Fin (3 * (N - 1))) :
    (galerkinMimicParams hN hx hε).b2 k =
      basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 := by
  rw [galerkinMimicParams_def, b2_mimicParamsOfCoeffs]

/-- Output-layer weight entry of `galerkinMimicParams`: block `i` scales `basisW3` by
`u_h(x_{i+1}) = galerkinCoeffVec hN hx hε i`. -/
@[simp, grind =]
theorem w3_galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (row : Fin 1) (k : Fin (3 * (N - 1))) :
    (galerkinMimicParams hN hx hε).w3 row k =
      galerkinCoeffVec hN hx hε ((hiddenBlockEquiv N).symm k).1 *
        basisW3 row ((hiddenBlockEquiv N).symm k).2 := by
  rw [galerkinMimicParams_def, w3_mimicParamsOfCoeffs]

/-- Pointwise finite-element reproduction: `evalMimicNet (galerkinMimicParams hN hx hε)` agrees
with `galerkinFEFun hN hx hε` at every `t : ℝ`. -/
theorem evalMimicNet_galerkinMimicParams_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    evalMimicNet (galerkinMimicParams hN hx hε) t = galerkinFEFun hN hx hε t := by
  rw [galerkinMimicParams_def, evalMimicNet_mimicParamsOfCoeffs hN hx, galerkinFEFun_apply]

/-- Exact functional identity `F = u_h` on `ℝ` for the three-layer ReLU neural network with
parameters `galerkinMimicParams hN hx hε`. -/
theorem evalMimicNet_galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    evalMimicNet (galerkinMimicParams hN hx hε) = galerkinFEFun hN hx hε :=
  funext (evalMimicNet_galerkinMimicParams_apply hN hx hε)

/-- On `[0, 1]`, `evalMimicNet (galerkinMimicParams hN hx hε)` coincides with the continuous
Sobolev representative `h10RepL (galerkinFESolution hN hx hε)`. -/
theorem evalMimicNet_galerkinMimicParams_eq_h10RepL {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : Icc (0 : ℝ) 1) :
    evalMimicNet (galerkinMimicParams hN hx hε) t.1 =
      h10RepL (galerkinFESolution hN hx hε) t := by
  rw [evalMimicNet_galerkinMimicParams_apply, h10RepL_galerkinFESolution_apply]

/-- When `N = 1`, `3 * (N - 1) = 0`, so `MimicNetParams 1` is a subsingleton (witnessing that
`2 ≤ N` is sharp for the existence of distinct parameter tuples realizing `u_h`). -/
instance instSubsingletonMimicNetParamsOne : Subsingleton (MimicNetParams 1) :=
  ⟨fun _ _ ↦ (mimicNetParamsEquiv 1).injective (funext fun k ↦ Fin.elim0 k)⟩

/-- Positive-homogeneity non-uniqueness of optimal network weights for `u_h`: for `2 ≤ N`,
`0 < α`, and `α ≠ 1`, rescaling `galerkinMimicParams` by `α` produces a distinct parameter tuple
whose realized network function still equals `galerkinFEFun` identically on `ℝ`. -/
theorem exists_ne_mimicParams_eq_galerkinFEFun {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    let hN := Nat.zero_lt_of_lt hN2
    rescaleMimicParams α (galerkinMimicParams hN hx hε) ≠ galerkinMimicParams hN hx hε ∧
      evalMimicNet (rescaleMimicParams α (galerkinMimicParams hN hx hε)) =
        galerkinFEFun hN hx hε := by
  let hN := Nat.zero_lt_of_lt hN2
  obtain ⟨hne, heval⟩ :=
    exists_ne_mimicParams_eq_nodalHatExpansion hN2 hx (galerkinCoeffVec hN hx hε) hα hα1
  refine ⟨?_, funext fun t ↦ ?_⟩
  · simpa only [galerkinMimicParams_def] using hne
  · rw [galerkinMimicParams_def, heval t, galerkinFEFun_apply]

/-- Stacked three-layer ReLU network parameters realizing the Brooks–Hughes SUPG finite element
approximation `u_h^s`. -/
def supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : MimicNetParams N :=
  mimicParamsOfCoeffs hN x (supgCoeffVec hN hx hε)

/-- Definitional unfolding of `supgMimicParams`. -/
theorem supgMimicParams_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgMimicParams hN hx hε = mimicParamsOfCoeffs hN x (supgCoeffVec hN hx hε) := by rfl

@[simp, grind =]
theorem w2_supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (k : Fin (3 * (N - 1))) (col : Fin 1) :
    (supgMimicParams hN hx hε).w2 k col =
      basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col := by
  rw [supgMimicParams_def, w2_mimicParamsOfCoeffs]

@[simp, grind =]
theorem b2_supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (k : Fin (3 * (N - 1))) :
    (supgMimicParams hN hx hε).b2 k =
      basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 := by
  rw [supgMimicParams_def, b2_mimicParamsOfCoeffs]

@[simp, grind =]
theorem w3_supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (row : Fin 1) (k : Fin (3 * (N - 1))) :
    (supgMimicParams hN hx hε).w3 row k =
      supgCoeffVec hN hx hε ((hiddenBlockEquiv N).symm k).1 *
        basisW3 row ((hiddenBlockEquiv N).symm k).2 := by
  rw [supgMimicParams_def, w3_mimicParamsOfCoeffs]

/-- Pointwise reproduction of `supgFEFun` by `evalMimicNet (supgMimicParams hN hx hε)`. -/
theorem evalMimicNet_supgMimicParams_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    evalMimicNet (supgMimicParams hN hx hε) t = supgFEFun hN hx hε t := by
  rw [supgMimicParams_def, evalMimicNet_mimicParamsOfCoeffs hN hx, supgFEFun_apply]

/-- Exact functional reproduction `evalMimicNet (supgMimicParams hN hx hε) = supgFEFun hN hx hε`.
-/
theorem evalMimicNet_supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    evalMimicNet (supgMimicParams hN hx hε) = supgFEFun hN hx hε :=
  funext (evalMimicNet_supgMimicParams_apply hN hx hε)

/-- On `[0, 1]`, `evalMimicNet (supgMimicParams hN hx hε)` agrees with the continuous
representative `h10RepL (supgFESolution hN hx hε)`. -/
theorem evalMimicNet_supgMimicParams_eq_h10RepL {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : Icc (0 : ℝ) 1) :
    evalMimicNet (supgMimicParams hN hx hε) t.1 = h10RepL (supgFESolution hN hx hε) t := by
  rw [evalMimicNet_supgMimicParams_apply, h10RepL_supgFESolution_apply]

/-- Positive-homogeneity non-uniqueness of optimal network weights for `u_h^s`: for `2 ≤ N`,
`0 < α`, and `α ≠ 1`, rescaling `supgMimicParams` by `α` produces a distinct parameter tuple
whose realized network function still equals `supgFEFun` identically on `ℝ`. -/
theorem exists_ne_mimicParams_eq_supgFEFun {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    let hN := Nat.zero_lt_of_lt hN2
    rescaleMimicParams α (supgMimicParams hN hx hε) ≠ supgMimicParams hN hx hε ∧
      evalMimicNet (rescaleMimicParams α (supgMimicParams hN hx hε)) = supgFEFun hN hx hε := by
  let hN := Nat.zero_lt_of_lt hN2
  obtain ⟨hne, heval⟩ :=
    exists_ne_mimicParams_eq_nodalHatExpansion hN2 hx (supgCoeffVec hN hx hε) hα hα1
  refine ⟨?_, funext fun t ↦ ?_⟩
  · simpa only [supgMimicParams_def] using hne
  · rw [supgMimicParams_def, heval t, supgFEFun_apply]

/-- Stacked three-layer ReLU network parameters realizing `upwindGalerkinFEFun`. -/
def upwindGalerkinMimicParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    MimicNetParams N :=
  mimicParamsOfCoeffs hN x (upwindGalerkinCoeffVec hN x ε)

/-- Definitional unfolding of `upwindGalerkinMimicParams`. -/
theorem upwindGalerkinMimicParams_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    upwindGalerkinMimicParams hN x ε =
      mimicParamsOfCoeffs hN x (upwindGalerkinCoeffVec hN x ε) := by rfl

@[simp, grind =]
theorem w2_upwindGalerkinMimicParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (k : Fin (3 * (N - 1))) (col : Fin 1) :
    (upwindGalerkinMimicParams hN x ε).w2 k col =
      basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col := by
  rw [upwindGalerkinMimicParams_def, w2_mimicParamsOfCoeffs]

@[simp, grind =]
theorem b2_upwindGalerkinMimicParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (k : Fin (3 * (N - 1))) :
    (upwindGalerkinMimicParams hN x ε).b2 k =
      basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 := by
  rw [upwindGalerkinMimicParams_def, b2_mimicParamsOfCoeffs]

@[simp, grind =]
theorem w3_upwindGalerkinMimicParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (row : Fin 1) (k : Fin (3 * (N - 1))) :
    (upwindGalerkinMimicParams hN x ε).w3 row k =
      upwindGalerkinCoeffVec hN x ε ((hiddenBlockEquiv N).symm k).1 *
        basisW3 row ((hiddenBlockEquiv N).symm k).2 := by
  rw [upwindGalerkinMimicParams_def, w3_mimicParamsOfCoeffs]

/-- Pointwise reproduction of `upwindGalerkinFEFun` by `upwindGalerkinMimicParams` on any strict
subdivision `x` of `[0, 1]`. -/
theorem evalMimicNet_upwindGalerkinMimicParams_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε t : ℝ) :
    evalMimicNet (upwindGalerkinMimicParams hN x ε) t = upwindGalerkinFEFun hN x ε t := by
  rw [upwindGalerkinMimicParams_def, evalMimicNet_mimicParamsOfCoeffs hN hx,
    upwindGalerkinFEFun_apply]

/-- Exact functional reproduction `evalMimicNet (upwindGalerkinMimicParams hN x ε) =
upwindGalerkinFEFun hN x ε` on any strict subdivision `x` of `[0, 1]`. -/
theorem evalMimicNet_upwindGalerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) :
    evalMimicNet (upwindGalerkinMimicParams hN x ε) = upwindGalerkinFEFun hN x ε :=
  funext (evalMimicNet_upwindGalerkinMimicParams_apply hN hx ε)

end NetworkRealization

/-! ### 2. Discrete PDE Cost Functions, Source Discrepancies, and Repaired Zero-Cost Theorems -/

section CostFunctions

/-- Discrete second-difference diffusion bracket at interior index `i : Fin (N - 1)`:
`-(1 / h_{i-1}) F(x_{i-1}) + (1 / h_{i-1} + 1 / h_i) F(x_i) - (1 / h_i) F(x_{i+1})`,
representing the `i`-th row `(K u)_i` of the linear finite element stiffness operator when
`F(x_0) = F(x_N) = 0`. -/
def discreteDiffusionBracket {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (F : ℝ → ℝ) (i : Fin (N - 1)) : ℝ :=
  -(1 / meshStep x ⟨i.val, by omega⟩) * F (x ⟨i.val, by omega⟩) +
    (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) *
      F (x ⟨i.val + 1, by omega⟩) -
    (1 / meshStep x ⟨i.val + 1, by omega⟩) * F (x ⟨i.val + 2, by omega⟩)

/-- Definitional unfolding of `discreteDiffusionBracket`. -/
theorem discreteDiffusionBracket_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (F : ℝ → ℝ) :
    discreteDiffusionBracket hN x F = fun i : Fin (N - 1) ↦
      -(1 / meshStep x ⟨i.val, by omega⟩) * F (x ⟨i.val, by omega⟩) +
        (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) *
          F (x ⟨i.val + 1, by omega⟩) -
        (1 / meshStep x ⟨i.val + 1, by omega⟩) * F (x ⟨i.val + 2, by omega⟩) := by rfl

@[simp, grind =]
theorem discreteDiffusionBracket_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (F : ℝ → ℝ) (i : Fin (N - 1)) :
    discreteDiffusionBracket hN x F i =
      -(1 / meshStep x ⟨i.val, by omega⟩) * F (x ⟨i.val, by omega⟩) +
        (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) *
          F (x ⟨i.val + 1, by omega⟩) -
        (1 / meshStep x ⟨i.val + 1, by omega⟩) * F (x ⟨i.val + 2, by omega⟩) := by rfl

private lemma mulVec_tridiag_apply {N : ℕ} (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (v : Fin (N - 1) → ℝ) (i : Fin (N - 1))
    (hzero : ∀ j : Fin (N - 1), j ≠ i → j.val + 1 ≠ i.val → i.val + 1 ≠ j.val → M i j = 0) :
    (M *ᵥ v) i =
      (if h : 0 < i.val then M i ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ else 0) +
        M i i * v i +
        (if h : i.val + 1 < N - 1 then M i ⟨i.val + 1, by omega⟩ * v ⟨i.val + 1, by omega⟩
          else 0) := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hL : 0 < i.val
  · by_cases hR : i.val + 1 < N - 1
    · let jL : Fin (N - 1) := ⟨i.val - 1, by omega⟩
      let jR : Fin (N - 1) := ⟨i.val + 1, hR⟩
      have hLi : jL ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [jL] at this; omega
      have hLR : jL ≠ jR := fun h ↦ by have := congrArg Fin.val h; dsimp [jL, jR] at this; omega
      have hiR : i ≠ jR := fun h ↦ by have := congrArg Fin.val h; dsimp [jR] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({jL, i, jR} : Finset (Fin (N - 1))))]
      · rw [Finset.sum_insert (by simp [hLi, hLR]), Finset.sum_pair hiR]
        simp only [hL, hR, ↓reduceDIte, jL, jR]
        ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : j.val + 1 ≠ i.val := fun h ↦ hj.1 (Fin.ext (by dsimp [jL]; omega))
        have h2 : i.val + 1 ≠ j.val := fun h ↦ hj.2.2 (Fin.ext (by dsimp [jR]; omega))
        rw [hzero j hj.2.1 h1 h2, zero_mul]
    · let jL : Fin (N - 1) := ⟨i.val - 1, by omega⟩
      have hLi : jL ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [jL] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({jL, i} : Finset (Fin (N - 1))))]
      · rw [Finset.sum_pair hLi]
        simp only [hL, hR, ↓reduceDIte, jL, add_zero]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : j.val + 1 ≠ i.val := fun h ↦ hj.1 (Fin.ext (by dsimp [jL]; omega))
        have h2 : i.val + 1 ≠ j.val := by have := j.isLt; omega
        rw [hzero j hj.2 h1 h2, zero_mul]
  · by_cases hR : i.val + 1 < N - 1
    · let jR : Fin (N - 1) := ⟨i.val + 1, hR⟩
      have hiR : i ≠ jR := fun h ↦ by have := congrArg Fin.val h; dsimp [jR] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({i, jR} : Finset (Fin (N - 1))))]
      · rw [Finset.sum_pair hiR]
        simp only [hL, hR, ↓reduceDIte, jR, zero_add]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : j.val + 1 ≠ i.val := by omega
        have h2 : i.val + 1 ≠ j.val := fun h ↦ hj.2 (Fin.ext (by dsimp [jR]; omega))
        rw [hzero j hj.1 h1 h2, zero_mul]
    · rw [Finset.sum_eq_single i]
      · simp only [hL, hR, ↓reduceDIte, zero_add, add_zero]
      · intro j _ hji
        have h1 : j.val + 1 ≠ i.val := by omega
        have h2 : i.val + 1 ≠ j.val := by have := j.isLt; omega
        rw [hzero j hji h1 h2, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma left_neighbor_term_eq {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    {F : ℝ → ℝ} (hF0 : F (x 0) = 0) (c : ℝ) (i : Fin (N - 1)) :
    (if h : 0 < i.val then c * F (x ⟨(⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩)
      else 0) = c * F (x ⟨i.val, by omega⟩) := by
  by_cases hL : 0 < i.val
  · rw [dite_eq_left hL]
    congr 2; exact congrArg x (Fin.ext (by dsimp; omega))
  · rw [dite_eq_right hL]
    have hi0 : (⟨i.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by dsimp; omega)
    rw [hi0, hF0, mul_zero]

private lemma right_neighbor_term_eq {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    {F : ℝ → ℝ} (hFN : F (x (Fin.last N)) = 0) (c : ℝ) (i : Fin (N - 1)) :
    (if h : i.val + 1 < N - 1 then c * F (x ⟨(⟨i.val + 1, h⟩ : Fin (N - 1)).val + 1, by omega⟩)
      else 0) = c * F (x ⟨i.val + 2, by omega⟩) := by
  by_cases hR : i.val + 1 < N - 1
  · rw [dite_eq_left hR]
  · rw [dite_eq_right hR]
    have hiN : (⟨i.val + 2, by omega⟩ : Fin (N + 1)) = Fin.last N :=
      Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hiN, hFN, mul_zero]

/-- When `F(x_0) = 0` and `F(x_N) = 0`, `discreteDiffusionBracket hN x F i` equals the `i`-th
entry of `stiffnessMatrix hN x` applied to the interior nodal vector `j ↦ F(x_{j+1})`. -/
theorem stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket {N : ℕ} (hN : 0 < N)
    (x : Fin (N + 1) → ℝ) {F : ℝ → ℝ} (hF0 : F (x 0) = 0) (hFN : F (x (Fin.last N)) = 0)
    (i : Fin (N - 1)) :
    (stiffnessMatrix hN x *ᵥ fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) i =
      discreteDiffusionBracket hN x F i := by
  rw [mulVec_tridiag_apply (stiffnessMatrix hN x) _ i fun j hji h1 h2 ↦ by
    have hij : i ≠ j := hji.symm
    simp [stiffnessMatrix_apply, hij, h1, h2]]
  have hdiag : stiffnessMatrix hN x i i =
      1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩ := by
    simp [stiffnessMatrix_apply]
  have hleft : (if h : 0 < i.val then
      stiffnessMatrix hN x i ⟨i.val - 1, by omega⟩ *
        F (x ⟨(⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩) else 0) =
      -(1 / meshStep x ⟨i.val, by omega⟩) * F (x ⟨i.val, by omega⟩) := by
    rw [← left_neighbor_term_eq hN x hF0 (-(1 / meshStep x ⟨i.val, by omega⟩)) i]
    by_cases hL : 0 < i.val
    · rw [dite_eq_left hL, dite_eq_left hL]
      congr 1
      have hne : i ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have h1 : (⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1 = i.val := by dsimp; omega
      simp [stiffnessMatrix_apply, hne, h1]
    · simp [hL]
  have hright : (if h : i.val + 1 < N - 1 then
      stiffnessMatrix hN x i ⟨i.val + 1, h⟩ *
        F (x ⟨(⟨i.val + 1, h⟩ : Fin (N - 1)).val + 1, by omega⟩) else 0) =
      -(1 / meshStep x ⟨i.val + 1, by omega⟩) * F (x ⟨i.val + 2, by omega⟩) := by
    rw [← right_neighbor_term_eq hN x hFN (-(1 / meshStep x ⟨i.val + 1, by omega⟩)) i]
    by_cases hR : i.val + 1 < N - 1
    · rw [dite_eq_left hR, dite_eq_left hR]
      congr 1
      have hne : i ≠ ⟨i.val + 1, hR⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have h1 : ¬ ((⟨i.val + 1, hR⟩ : Fin (N - 1)).val + 1 = i.val) := by dsimp; omega
      simp [stiffnessMatrix_apply, hne, h1]
    · simp [hR]
  rw [hleft, hdiag, hright, discreteDiffusionBracket_apply]
  ring

private lemma convectionMatrix_mulVec_interior_eq {N : ℕ} (hN : 0 < N)
    (x : Fin (N + 1) → ℝ) {F : ℝ → ℝ} (hF0 : F (x 0) = 0) (hFN : F (x (Fin.last N)) = 0)
    (i : Fin (N - 1)) :
    (convectionMatrix N *ᵥ fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) i =
      (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) := by
  rw [mulVec_tridiag_apply (convectionMatrix N) _ i fun j _ h1 h2 ↦ by
    simp [convectionMatrix_apply, h1, h2]]
  have hdiag : convectionMatrix N i i = 0 := by simp [convectionMatrix_apply]
  have hleft : (if h : 0 < i.val then
      convectionMatrix N i ⟨i.val - 1, by omega⟩ *
        F (x ⟨(⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩) else 0) =
      -(1 / 2 : ℝ) * F (x ⟨i.val, by omega⟩) := by
    rw [← left_neighbor_term_eq hN x hF0 (-(1 / 2 : ℝ)) i]
    by_cases hL : 0 < i.val
    · rw [dite_eq_left hL, dite_eq_left hL]
      congr 1
      have h1 : (⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1 = i.val := by dsimp; omega
      simp [convectionMatrix_apply, h1]
    · simp [hL]
  have hright : (if h : i.val + 1 < N - 1 then
      convectionMatrix N i ⟨i.val + 1, h⟩ *
        F (x ⟨(⟨i.val + 1, h⟩ : Fin (N - 1)).val + 1, by omega⟩) else 0) =
      (1 / 2 : ℝ) * F (x ⟨i.val + 2, by omega⟩) := by
    rw [← right_neighbor_term_eq hN x hFN (1 / 2 : ℝ) i]
    by_cases hR : i.val + 1 < N - 1
    · rw [dite_eq_left hR, dite_eq_left hR]
      congr 1
      have h1 : ¬ ((⟨i.val + 1, hR⟩ : Fin (N - 1)).val + 1 = i.val) := by dsimp; omega
      simp [convectionMatrix_apply, h1]
    · simp [hR]
  rw [hleft, hdiag, hright]
  ring

private lemma upwindConvectionMatrix_mulVec_interior_eq {N : ℕ} (hN : 0 < N)
    (x : Fin (N + 1) → ℝ) {F : ℝ → ℝ} (hF0 : F (x 0) = 0) (i : Fin (N - 1)) :
    (upwindConvectionMatrix N *ᵥ fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) i =
      F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩) := by
  rw [mulVec_tridiag_apply (upwindConvectionMatrix N) _ i fun j hji h1 _ ↦ by
    have hij : i ≠ j := hji.symm
    simp [upwindConvectionMatrix_apply, hij, h1]]
  have hdiag : upwindConvectionMatrix N i i = 1 := by simp [upwindConvectionMatrix_apply]
  have hleft : (if h : 0 < i.val then
      upwindConvectionMatrix N i ⟨i.val - 1, by omega⟩ *
        F (x ⟨(⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩) else 0) =
      (-1 : ℝ) * F (x ⟨i.val, by omega⟩) := by
    rw [← left_neighbor_term_eq hN x hF0 (-1 : ℝ) i]
    by_cases hL : 0 < i.val
    · rw [dite_eq_left hL, dite_eq_left hL]
      congr 1
      have hne : i ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have h1 : (⟨i.val - 1, by omega⟩ : Fin (N - 1)).val + 1 = i.val := by dsimp; omega
      simp [upwindConvectionMatrix_apply, hne, h1]
    · simp [hL]
  have hright : (if h : i.val + 1 < N - 1 then
      upwindConvectionMatrix N i ⟨i.val + 1, h⟩ *
        F (x ⟨(⟨i.val + 1, h⟩ : Fin (N - 1)).val + 1, by omega⟩) else 0) = 0 := by
    by_cases hR : i.val + 1 < N - 1
    · rw [dite_eq_left hR]
      have hne : i ≠ ⟨i.val + 1, hR⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have h1 : ¬ ((⟨i.val + 1, hR⟩ : Fin (N - 1)).val + 1 = i.val) := by dsimp; omega
      simp [upwindConvectionMatrix_apply, hne, h1]
    · simp [hR]
  rw [hleft, hdiag, hright]
  ring

/-- Literal displayed standard Galerkin cost functional carrying `-ε` in front of
`discreteDiffusionBracket`. -/
def paperLiteralGalerkinCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (ε : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (N - 1),
    (-ε * discreteDiffusionBracket hN x F i +
      (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
      (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
    F 0 ^ 2 + F 1 ^ 2

/-- Definitional unfolding of `paperLiteralGalerkinCost`. -/
theorem paperLiteralGalerkinCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    paperLiteralGalerkinCost hN x ε = fun F : ℝ → ℝ ↦
      (∑ i : Fin (N - 1),
        (-ε * discreteDiffusionBracket hN x F i +
          (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

@[simp, grind =]
theorem paperLiteralGalerkinCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (ε : ℝ) (F : ℝ → ℝ) :
    paperLiteralGalerkinCost hN x ε F =
      (∑ i : Fin (N - 1),
        (-ε * discreteDiffusionBracket hN x F i +
          (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

/-- Consistent standard Galerkin finite element cost functional (with `+ε` multiplying
`discreteDiffusionBracket`), measuring the squared Euclidean residual of `(ε K + C) u = f` plus
squared endpoint values `F(0)^2 + F(1)^2`. -/
def galerkinCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (N - 1),
    (ε * discreteDiffusionBracket hN x F i +
      (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
      (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
    F 0 ^ 2 + F 1 ^ 2

/-- Definitional unfolding of `galerkinCost`. -/
theorem galerkinCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    galerkinCost hN x ε = fun F : ℝ → ℝ ↦
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x F i +
          (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

@[simp, grind =]
theorem galerkinCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) :
    galerkinCost hN x ε F =
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x F i +
          (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

/-- Nonnegativity of `galerkinCost`. -/
theorem galerkinCost_nonneg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) :
    0 ≤ galerkinCost hN x ε F := by
  rw [galerkinCost_apply]
  positivity

/-- When `F 0 = 0` and `F 1 = 0`, the `i`-th interior residual inside `galerkinCost` equals the
`i`-th entry of `systemMatrix hN x ε *ᵥ u - loadVector hN x` for `u_j = F(x_{j+1})`. -/
theorem galerkinCost_residual_eq {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {F : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (i : Fin (N - 1)) :
    ε * discreteDiffusionBracket hN x F i +
        (1 / 2) * (F (x ⟨i.val + 2, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
        (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩) =
      (systemMatrix hN x ε *ᵥ (fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) -
        loadVector hN x) i := by
  have hx0 : F (x 0) = 0 := hx.isIntervalSubdivision.apply_zero.symm ▸ hF0
  have hxN : F (x (Fin.last N)) = 0 := hx.isIntervalSubdivision.apply_last.symm ▸ hF1
  rw [Pi.sub_apply, systemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul,
    stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket hN x hx0 hxN i,
    convectionMatrix_mulVec_interior_eq hN x hx0 hxN i, loadVector_apply]
  ring

/-- Evaluating `paperLiteralGalerkinCost` at the Galerkin finite element approximation `u_h` leaves
the uncancelled stiffness residual `∑ i, (-2 ε (K u_h)_i) ^ 2`. -/
theorem paperLiteralGalerkinCost_galerkinFEFun_eq {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    paperLiteralGalerkinCost hN x ε (galerkinFEFun hN hx hε) =
      ∑ i : Fin (N - 1),
        (-2 * ε * (stiffnessMatrix hN x *ᵥ galerkinCoeffVec hN hx hε) i) ^ 2 := by
  have hF0 : galerkinFEFun hN hx hε 0 = 0 := by
    rw [galerkinFEFun_apply, nodalHatExpansion_zero hN hx]
  have hF1 : galerkinFEFun hN hx hε 1 = 0 := by
    rw [galerkinFEFun_apply, nodalHatExpansion_one hN hx]
  have hv : (fun j : Fin (N - 1) ↦ galerkinFEFun hN hx hε (x ⟨j.val + 1, by omega⟩)) =
      galerkinCoeffVec hN hx hε := by
    ext j
    rw [galerkinFEFun_apply, nodalHatExpansion_apply_interiorNode hN hx.strictMono]
  rw [paperLiteralGalerkinCost_apply, hF0, hF1, zero_pow two_ne_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hres := galerkinCost_residual_eq hN hx ε hF0 hF1 i
  rw [hv, systemMatrix_mulVec_galerkinCoeffVec hN hx hε, sub_self, Pi.zero_apply] at hres
  have hx0 : galerkinFEFun hN hx hε (x 0) = 0 := hx.isIntervalSubdivision.apply_zero.symm ▸ hF0
  have hxN : galerkinFEFun hN hx hε (x (Fin.last N)) = 0 :=
    hx.isIntervalSubdivision.apply_last.symm ▸ hF1
  have hK := stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket hN x hx0 hxN i
  rw [hv] at hK
  congr 1
  rw [hK]
  linarith

private lemma sum_sq_neg_two_mul_stiffness_pos {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {u : Fin (N - 1) → ℝ} (hu : u ≠ 0) :
    0 < ∑ i : Fin (N - 1), (-2 * ε * (stiffnessMatrix (Nat.zero_lt_of_lt hN2) x *ᵥ u) i) ^ 2 := by
  let hN := Nat.zero_lt_of_lt hN2
  have hnonneg :
      0 ≤ ∑ i : Fin (N - 1), (-2 * ε * (stiffnessMatrix hN x *ᵥ u) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0.symm
  have hKu : stiffnessMatrix hN x *ᵥ u = 0 := by
    ext i
    have hi := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    have h2e : -2 * ε ≠ 0 := mul_ne_zero (by norm_num) hε.ne'
    exact (mul_eq_zero.mp hi).resolve_left h2e
  have hpd := (posDef_stiffnessMatrix hN hx).dotProduct_mulVec_pos hu
  simp only [star_trivial, hKu, dotProduct_zero, lt_self_iff_false] at hpd

/-- Discrepancy theorem for `paperLiteralGalerkinCost`: for every `2 ≤ N`, every strict
subdivision `x` of `[0, 1]`, and every `ε > 0`, the literal `-ε` expression is strictly positive
at the Galerkin finite element solution `u_h` (and therefore never equals `0`). -/
theorem paperLiteralGalerkinCost_galerkinFEFun_pos {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    0 < paperLiteralGalerkinCost (Nat.zero_lt_of_lt hN2) x ε
      (galerkinFEFun (Nat.zero_lt_of_lt hN2) hx hε) := by
  rw [paperLiteralGalerkinCost_galerkinFEFun_eq (Nat.zero_lt_of_lt hN2) hx hε]
  exact sum_sq_neg_two_mul_stiffness_pos hN2 hx hε (galerkinCoeffVec_ne_zero hN2 hx hε)

/-- Concrete diffusion-dominated instance (`N = 2`, `uniformPartition 2`, `ε = 1 / 10`) witnessing
`paperLiteralGalerkinCost > 0` at `u_h`. -/
theorem paperLiteralGalerkinCost_uniformTwo_pos :
    0 < paperLiteralGalerkinCost (by decide : 0 < 2) (uniformPartition 2) (1 / 10)
      (galerkinFEFun (by decide : 0 < 2)
        (isStrictIntervalSubdivision_uniformPartition (by decide : 0 < 2))
        (by norm_num : (0 : ℝ) < 1 / 10)) :=
  paperLiteralGalerkinCost_galerkinFEFun_pos (by decide : 2 ≤ 2)
    (isStrictIntervalSubdivision_uniformPartition (by decide : 0 < 2))
    (by norm_num : (0 : ℝ) < 1 / 10)

private lemma sum_sq_add_boundary_eq_zero_iff {m : ℕ} (r : Fin m → ℝ) (a b : ℝ) :
    (∑ i : Fin m, r i ^ 2) + a ^ 2 + b ^ 2 = 0 ↔ (∀ i : Fin m, r i = 0) ∧ a = 0 ∧ b = 0 := by
  have hs : 0 ≤ ∑ i : Fin m, r i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  constructor
  · intro h
    have hab : (∑ i : Fin m, r i ^ 2) + a ^ 2 = 0 ∧ b ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (add_nonneg hs ha) hb).mp h
    have hsa : (∑ i : Fin m, r i ^ 2) = 0 ∧ a ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg hs ha).mp hab.1
    exact ⟨fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsa.1 i (Finset.mem_univ i)),
      sq_eq_zero_iff.mp hsa.2, sq_eq_zero_iff.mp hab.2⟩
  · rintro ⟨hr, rfl, rfl⟩
    simp [hr]

private lemma eq_nodalHatExpansion_nodes_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (F : ℝ → ℝ) :
    ((fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) = c ∧ F 0 = 0 ∧ F 1 = 0) ↔
      ∀ j : Fin (N + 1), F (x j) = nodalHatExpansion hN x c (x j) := by
  constructor
  · rintro ⟨hint, hF0, hF1⟩ j
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj, hx.isIntervalSubdivision.apply_zero, hF0, nodalHatExpansion_zero hN hx]
    · by_cases hjN : j.val = N
      · have hj : j = Fin.last N := Fin.ext hjN
        rw [hj, hx.isIntervalSubdivision.apply_last, hF1, nodalHatExpansion_one hN hx]
      · let i : Fin (N - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
        have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hj, nodalHatExpansion_apply_interiorNode hN hx.strictMono c i]
        exact congrFun hint i
  · intro hall
    refine ⟨funext fun i ↦ ?_, ?_, ?_⟩
    · simpa only [nodalHatExpansion_apply_interiorNode hN hx.strictMono c i] using
        hall ⟨i.val + 1, by omega⟩
    · simpa only [hx.isIntervalSubdivision.apply_zero, nodalHatExpansion_zero hN hx] using hall 0
    · simpa only [hx.isIntervalSubdivision.apply_last, nodalHatExpansion_one hN hx] using
        hall (Fin.last N)

/-- Exact zero-cost characterization for `galerkinCost`: for `0 < N`, strict subdivision `x`, and
`0 < ε`, `galerkinCost hN x ε F = 0` if and only if `F` matches `galerkinFEFun hN hx hε` at every
partition node `x_0, ..., x_N`. -/
theorem galerkinCost_eq_zero_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ) :
    galerkinCost hN x ε F = 0 ↔
      ∀ j : Fin (N + 1), F (x j) = galerkinFEFun hN hx hε (x j) := by
  rw [galerkinCost_apply, sum_sq_add_boundary_eq_zero_iff, galerkinFEFun_def,
    ← eq_nodalHatExpansion_nodes_iff hN hx]
  constructor
  · rintro ⟨hres, hF0, hF1⟩
    refine ⟨mulVec_injective_systemMatrix hN hx hε ?_, hF0, hF1⟩
    rw [systemMatrix_mulVec_galerkinCoeffVec hN hx hε]
    ext i
    exact sub_eq_zero.mp ((galerkinCost_residual_eq hN hx ε hF0 hF1 i).symm.trans (hres i))
  · rintro ⟨hv, hF0, hF1⟩
    refine ⟨fun i ↦ ?_, hF0, hF1⟩
    rw [galerkinCost_residual_eq hN hx ε hF0 hF1 i, hv,
      systemMatrix_mulVec_galerkinCoeffVec hN hx hε, sub_self, Pi.zero_apply]

/-- The Galerkin finite element approximation `u_h` achieves `galerkinCost = 0`. -/
theorem galerkinCost_galerkinFEFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinCost hN x ε (galerkinFEFun hN hx hε) = 0 :=
  (galerkinCost_eq_zero_iff hN hx hε _).mpr fun _ ↦ rfl

/-- Evaluating `galerkinCost` on the network realized by `galerkinMimicParams` yields `0`. -/
theorem galerkinCost_evalMimicNet_galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinCost hN x ε (evalMimicNet (galerkinMimicParams hN hx hε)) = 0 := by
  rw [evalMimicNet_galerkinMimicParams, galerkinCost_galerkinFEFun]

/-- Global optimality of `galerkinMimicParams` for the unregularized neural-network optimization
problem `P ↦ galerkinCost hN x ε (evalMimicNet P)` over `MimicNetParams N`. -/
theorem isMinOn_galerkinCost_galerkinMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (fun P : MimicNetParams N ↦ galerkinCost hN x ε (evalMimicNet P))
      Set.univ (galerkinMimicParams hN hx hε) := by
  rw [isMinOn_univ_iff]
  intro P
  rw [galerkinCost_evalMimicNet_galerkinMimicParams]
  exact galerkinCost_nonneg hN x ε (evalMimicNet P)

/-- Literal displayed SUPG cost functional carrying `-ε` in front of `discreteDiffusionBracket`
and standard Galerkin load `(h_{i-1} + h_i) / 2`. -/
def paperLiteralSupgCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (N - 1),
    (-ε * discreteDiffusionBracket hN x F i +
      (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
      (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
    F 0 ^ 2 + F 1 ^ 2

/-- Definitional unfolding of `paperLiteralSupgCost`. -/
theorem paperLiteralSupgCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    paperLiteralSupgCost hN x ε = fun F : ℝ → ℝ ↦
      (∑ i : Fin (N - 1),
        (-ε * discreteDiffusionBracket hN x F i +
          (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

@[simp, grind =]
theorem paperLiteralSupgCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (ε : ℝ) (F : ℝ → ℝ) :
    paperLiteralSupgCost hN x ε F =
      (∑ i : Fin (N - 1),
        (-ε * discreteDiffusionBracket hN x F i +
          (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

/-- Upwind-Galerkin cost functional repairing `-ε` to `+ε` while retaining the symmetric load
`(h_{i-1} + h_i) / 2` (which agrees with `supgCost` on every uniform partition). -/
def uniformSupgCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (N - 1),
    (ε * discreteDiffusionBracket hN x F i +
      (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
      (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
    F 0 ^ 2 + F 1 ^ 2

/-- Definitional unfolding of `uniformSupgCost`. -/
theorem uniformSupgCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    uniformSupgCost hN x ε = fun F : ℝ → ℝ ↦
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x F i +
          (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

@[simp, grind =]
theorem uniformSupgCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) :
    uniformSupgCost hN x ε F =
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x F i +
          (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩)) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

/-- Consistent Brooks–Hughes SUPG cost functional on an arbitrary partition `x` (with `+ε`
diffusion sign and consistent SUPG load `h_{i-1}` corresponding to `δ_k = h_k / 2`). -/
def supgCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (N - 1),
    (ε * discreteDiffusionBracket hN x F i +
      (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
      meshStep x ⟨i.val, by omega⟩) ^ 2) +
    F 0 ^ 2 + F 1 ^ 2

/-- Definitional unfolding of `supgCost`. -/
theorem supgCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    supgCost hN x ε = fun F : ℝ → ℝ ↦
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x F i +
          (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          meshStep x ⟨i.val, by omega⟩) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

@[simp, grind =]
theorem supgCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) :
    supgCost hN x ε F =
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x F i +
          (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
          meshStep x ⟨i.val, by omega⟩) ^ 2) +
        F 0 ^ 2 + F 1 ^ 2 := by rfl

/-- Nonnegativity of `supgCost`. -/
theorem supgCost_nonneg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) :
    0 ≤ supgCost hN x ε F := by
  rw [supgCost_apply]; positivity

/-- Nonnegativity of `uniformSupgCost`. -/
theorem uniformSupgCost_nonneg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) (F : ℝ → ℝ) :
    0 ≤ uniformSupgCost hN x ε F := by
  rw [uniformSupgCost_apply]; positivity

/-- On `uniformPartition N`, `supgCost` and `uniformSupgCost` coincide identically for all `F`. -/
theorem supgCost_uniformPartition_eq_uniformSupgCost {N : ℕ} (hN : 0 < N) (ε : ℝ) (F : ℝ → ℝ) :
    supgCost hN (uniformPartition N) ε F = uniformSupgCost hN (uniformPartition N) ε F := by
  rw [supgCost_apply, uniformSupgCost_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [meshStep_uniformPartition hN ⟨i.val, by omega⟩,
    meshStep_uniformPartition hN ⟨i.val + 1, by omega⟩]
  ring

/-- When `F 0 = 0` and `F 1 = 0`, the `i`-th interior residual inside `supgCost` equals
`(supgSystemMatrix hN x ε *ᵥ u - supgLoadVector hN x) i`. -/
theorem supgCost_residual_eq {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {F : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (i : Fin (N - 1)) :
    ε * discreteDiffusionBracket hN x F i +
        (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
        meshStep x ⟨i.val, by omega⟩ =
      (supgSystemMatrix hN x ε *ᵥ (fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) -
        supgLoadVector hN x) i := by
  have hx0 : F (x 0) = 0 := hx.isIntervalSubdivision.apply_zero.symm ▸ hF0
  have hxN : F (x (Fin.last N)) = 0 := hx.isIntervalSubdivision.apply_last.symm ▸ hF1
  rw [Pi.sub_apply, supgSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul,
    stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket hN x hx0 hxN i,
    upwindConvectionMatrix_mulVec_interior_eq hN x hx0 i, supgLoadVector_apply]

/-- When `F 0 = 0` and `F 1 = 0`, the `i`-th interior residual inside `uniformSupgCost` equals
`(supgSystemMatrix hN x ε *ᵥ u - loadVector hN x) i`. -/
theorem uniformSupgCost_residual_eq {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {F : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (i : Fin (N - 1)) :
    ε * discreteDiffusionBracket hN x F i +
        (F (x ⟨i.val + 1, by omega⟩) - F (x ⟨i.val, by omega⟩)) -
        (1 / 2) * (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩) =
      (supgSystemMatrix hN x ε *ᵥ (fun j : Fin (N - 1) ↦ F (x ⟨j.val + 1, by omega⟩)) -
        loadVector hN x) i := by
  have hx0 : F (x 0) = 0 := hx.isIntervalSubdivision.apply_zero.symm ▸ hF0
  have hxN : F (x (Fin.last N)) = 0 := hx.isIntervalSubdivision.apply_last.symm ▸ hF1
  rw [Pi.sub_apply, supgSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul,
    stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket hN x hx0 hxN i,
    upwindConvectionMatrix_mulVec_interior_eq hN x hx0 i, loadVector_apply]
  ring

/-- For `2 ≤ N`, the Brooks–Hughes SUPG nodal vector `supgCoeffVec` is nonzero. -/
theorem supgCoeffVec_ne_zero {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgCoeffVec (Nat.zero_lt_of_lt hN2) hx hε ≠ 0 := by
  intro h0
  let hN := Nat.zero_lt_of_lt hN2
  have hsys := supgSystemMatrix_mulVec_supgCoeffVec hN hx hε
  rw [h0, Matrix.mulVec_zero] at hsys
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  have hf := congrFun hsys i0
  rw [Pi.zero_apply, supgLoadVector_apply] at hf
  linarith [meshStep_pos hx ⟨0, by omega⟩]

/-- For `2 ≤ N`, the SUPG finite element solution `supgFESolution` is nonzero in `H_0^1(0, 1)`. -/
theorem supgFESolution_ne_zero {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgFESolution (Nat.zero_lt_of_lt hN2) hx hε ≠ 0 := by
  intro h0
  apply supgCoeffVec_ne_zero hN2 hx hε
  ext i
  rw [supgCoeffVec_apply, h0, map_zero, ContinuousMap.zero_apply, Pi.zero_apply]

/-- On `uniformPartition N`, evaluating `paperLiteralSupgCost` at `supgFEFun` leaves the squared
stiffness residual `∑ i, (-2 ε (K u_h^s)_i) ^ 2`. -/
theorem paperLiteralSupgCost_uniformPartition_supgFEFun_eq {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    paperLiteralSupgCost hN (uniformPartition N) ε
        (supgFEFun hN (isStrictIntervalSubdivision_uniformPartition hN) hε) =
      ∑ i : Fin (N - 1),
        (-2 * ε * (stiffnessMatrix hN (uniformPartition N) *ᵥ
          supgCoeffVec hN (isStrictIntervalSubdivision_uniformPartition hN) hε) i) ^ 2 := by
  let hx := isStrictIntervalSubdivision_uniformPartition hN
  have hF0 : supgFEFun hN hx hε 0 = 0 := by
    rw [supgFEFun_apply, nodalHatExpansion_zero hN hx]
  have hF1 : supgFEFun hN hx hε 1 = 0 := by
    rw [supgFEFun_apply, nodalHatExpansion_one hN hx]
  have hv : (fun j : Fin (N - 1) ↦ supgFEFun hN hx hε (uniformPartition N ⟨j.val + 1, by omega⟩)) =
      supgCoeffVec hN hx hε := by
    ext j
    rw [supgFEFun_apply, nodalHatExpansion_apply_interiorNode hN hx.strictMono]
  rw [paperLiteralSupgCost_apply, hF0, hF1, zero_pow two_ne_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hres := uniformSupgCost_residual_eq hN hx ε hF0 hF1 i
  rw [hv, supgSystemMatrix_mulVec_supgCoeffVec hN hx hε, supgLoadVector_uniformPartition hN,
    sub_self, Pi.zero_apply] at hres
  have hx0 : supgFEFun hN hx hε (uniformPartition N 0) = 0 :=
    hx.isIntervalSubdivision.apply_zero.symm ▸ hF0
  have hxN : supgFEFun hN hx hε (uniformPartition N (Fin.last N)) = 0 :=
    hx.isIntervalSubdivision.apply_last.symm ▸ hF1
  have hK := stiffnessMatrix_mulVec_interior_eq_discreteDiffusionBracket hN
    (uniformPartition N) hx0 hxN i
  rw [hv] at hK
  congr 1
  rw [hK]
  linarith

/-- Discrepancy theorem for `paperLiteralSupgCost` on uniform partitions: for every `2 ≤ N` and
`ε > 0`, the literal `-ε` SUPG cost evaluated at `supgFEFun` is strictly positive. -/
theorem paperLiteralSupgCost_uniformPartition_supgFEFun_pos {N : ℕ} (hN2 : 2 ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    0 < paperLiteralSupgCost (Nat.zero_lt_of_lt hN2) (uniformPartition N) ε
      (supgFEFun (Nat.zero_lt_of_lt hN2)
        (isStrictIntervalSubdivision_uniformPartition (Nat.zero_lt_of_lt hN2)) hε) := by
  let hN := Nat.zero_lt_of_lt hN2
  let hx := isStrictIntervalSubdivision_uniformPartition hN
  rw [paperLiteralSupgCost_uniformPartition_supgFEFun_eq hN hε]
  exact sum_sq_neg_two_mul_stiffness_pos hN2 hx hε (supgCoeffVec_ne_zero hN2 hx hε)

/-- Concrete convection-dominated instance (`N = 2`, `uniformPartition 2`, `ε = 1 / 1000`)
witnessing `paperLiteralSupgCost > 0` at `u_h^s`. -/
theorem paperLiteralSupgCost_uniformTwo_pos :
    0 < paperLiteralSupgCost (by decide : 0 < 2) (uniformPartition 2) (1 / 1000)
      (supgFEFun (by decide : 0 < 2)
        (isStrictIntervalSubdivision_uniformPartition (by decide : 0 < 2))
        (by norm_num : (0 : ℝ) < 1 / 1000)) :=
  paperLiteralSupgCost_uniformPartition_supgFEFun_pos (by decide : 2 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 1000)

/-- Exact zero-cost characterization for `supgCost` on an arbitrary strict subdivision `x` of
`[0, 1]`: `supgCost hN x ε F = 0` if and only if `F` agrees with `supgFEFun hN hx hε` at every
node `x_0, ..., x_N`. -/
theorem supgCost_eq_zero_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ) :
    supgCost hN x ε F = 0 ↔
      ∀ j : Fin (N + 1), F (x j) = supgFEFun hN hx hε (x j) := by
  rw [supgCost_apply, sum_sq_add_boundary_eq_zero_iff, supgFEFun_def,
    ← eq_nodalHatExpansion_nodes_iff hN hx]
  constructor
  · rintro ⟨hres, hF0, hF1⟩
    refine ⟨mulVec_injective_supgSystemMatrix hN hx hε ?_, hF0, hF1⟩
    rw [supgSystemMatrix_mulVec_supgCoeffVec hN hx hε]
    ext i
    exact sub_eq_zero.mp ((supgCost_residual_eq hN hx ε hF0 hF1 i).symm.trans (hres i))
  · rintro ⟨hv, hF0, hF1⟩
    refine ⟨fun i ↦ ?_, hF0, hF1⟩
    rw [supgCost_residual_eq hN hx ε hF0 hF1 i, hv,
      supgSystemMatrix_mulVec_supgCoeffVec hN hx hε, sub_self, Pi.zero_apply]

/-- Exact zero-cost characterization for `uniformSupgCost` on an arbitrary strict subdivision `x`
of `[0, 1]`: `uniformSupgCost hN x ε F = 0` if and only if `F` agrees with `upwindGalerkinFEFun`
at every node `x_0, ..., x_N`. -/
theorem uniformSupgCost_eq_zero_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ) :
    uniformSupgCost hN x ε F = 0 ↔
      ∀ j : Fin (N + 1), F (x j) = upwindGalerkinFEFun hN x ε (x j) := by
  rw [uniformSupgCost_apply, sum_sq_add_boundary_eq_zero_iff, upwindGalerkinFEFun_def,
    ← eq_nodalHatExpansion_nodes_iff hN hx]
  constructor
  · rintro ⟨hres, hF0, hF1⟩
    refine ⟨mulVec_injective_supgSystemMatrix hN hx hε ?_, hF0, hF1⟩
    rw [supgSystemMatrix_mulVec_upwindGalerkinCoeffVec hN hx hε]
    ext i
    exact sub_eq_zero.mp ((uniformSupgCost_residual_eq hN hx ε hF0 hF1 i).symm.trans (hres i))
  · rintro ⟨hv, hF0, hF1⟩
    refine ⟨fun i ↦ ?_, hF0, hF1⟩
    rw [uniformSupgCost_residual_eq hN hx ε hF0 hF1 i, hv,
      supgSystemMatrix_mulVec_upwindGalerkinCoeffVec hN hx hε, sub_self, Pi.zero_apply]

/-- On `uniformPartition N`, `uniformSupgCost` vanishes if and only if `F` agrees with
`supgFEFun` at every node `x_0, ..., x_N`. -/
theorem uniformSupgCost_uniformPartition_eq_zero_iff {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (F : ℝ → ℝ) :
    uniformSupgCost hN (uniformPartition N) ε F = 0 ↔
      ∀ j : Fin (N + 1), F (uniformPartition N j) =
        supgFEFun hN (isStrictIntervalSubdivision_uniformPartition hN) hε
          (uniformPartition N j) := by
  rw [← supgCost_uniformPartition_eq_uniformSupgCost,
    supgCost_eq_zero_iff hN (isStrictIntervalSubdivision_uniformPartition hN) hε]

/-- Non-uniform partition discrepancy for `uniformSupgCost`: on `nonuniformPartitionTwo`
(`![0, 1/3, 1]`) for every `ε > 0`, even after repairing `-ε` to `+ε`, the symmetric-load cost
`uniformSupgCost` is strictly positive at the Brooks–Hughes SUPG solution `supgFEFun`. -/
theorem uniformSupgCost_nonuniformTwo_supgFEFun_pos {ε : ℝ} (hε : 0 < ε) :
    0 < uniformSupgCost (by decide : 0 < 2) nonuniformPartitionTwo ε
      (supgFEFun (by decide : 0 < 2) isStrictIntervalSubdivision_nonuniformTwo hε) := by
  let hN2 : 0 < 2 := by decide
  let hx := isStrictIntervalSubdivision_nonuniformTwo
  refine lt_of_le_of_ne (uniformSupgCost_nonneg hN2 nonuniformPartitionTwo ε _) fun h0 ↦ ?_
  have hall := (uniformSupgCost_eq_zero_iff hN2 hx hε _).mp h0.symm
  apply supgCoeffVec_nonuniformTwo_ne_upwindGalerkinCoeffVec hε
  ext i
  fin_cases i
  have hnode := hall ⟨(0 : Fin 1).val + 1, by decide⟩
  rw [supgFEFun_apply, upwindGalerkinFEFun_apply,
    nodalHatExpansion_apply_interiorNode hN2 hx.strictMono _ (0 : Fin 1),
    nodalHatExpansion_apply_interiorNode hN2 hx.strictMono _ (0 : Fin 1)] at hnode
  exact hnode

/-- The Brooks–Hughes SUPG finite element approximation `u_h^s` achieves `supgCost = 0`. -/
theorem supgCost_supgFEFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgCost hN x ε (supgFEFun hN hx hε) = 0 :=
  (supgCost_eq_zero_iff hN hx hε _).mpr fun _ ↦ rfl

/-- Evaluating `supgCost` on the network realized by `supgMimicParams` yields `0`. -/
theorem supgCost_evalMimicNet_supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgCost hN x ε (evalMimicNet (supgMimicParams hN hx hε)) = 0 := by
  rw [evalMimicNet_supgMimicParams, supgCost_supgFEFun]

/-- Global optimality of `supgMimicParams` for `P ↦ supgCost hN x ε (evalMimicNet P)` over
`MimicNetParams N`. -/
theorem isMinOn_supgCost_supgMimicParams {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (fun P : MimicNetParams N ↦ supgCost hN x ε (evalMimicNet P))
      Set.univ (supgMimicParams hN hx hε) := by
  rw [isMinOn_univ_iff]
  intro P
  rw [supgCost_evalMimicNet_supgMimicParams]
  exact supgCost_nonneg hN x ε (evalMimicNet P)

/-- On `uniformPartition N`, `uniformSupgCost` evaluated on `supgMimicParams` equals `0`. -/
theorem uniformSupgCost_uniformPartition_evalMimicNet_supgMimicParams {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    uniformSupgCost hN (uniformPartition N) ε
      (evalMimicNet (supgMimicParams hN (isStrictIntervalSubdivision_uniformPartition hN) hε)) =
      0 := by
  rw [← supgCost_uniformPartition_eq_uniformSupgCost, supgCost_evalMimicNet_supgMimicParams]

/-- On `uniformPartition N`, `supgMimicParams` globally minimizes `uniformSupgCost` over
`MimicNetParams N`. -/
theorem isMinOn_uniformSupgCost_uniformPartition_supgMimicParams {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (fun P : MimicNetParams N ↦ uniformSupgCost hN (uniformPartition N) ε (evalMimicNet P))
      Set.univ (supgMimicParams hN (isStrictIntervalSubdivision_uniformPartition hN) hε) := by
  rw [isMinOn_univ_iff]
  intro P
  rw [uniformSupgCost_uniformPartition_evalMimicNet_supgMimicParams]
  exact uniformSupgCost_nonneg hN (uniformPartition N) ε (evalMimicNet P)

end CostFunctions

/-! ### 3. `L²` Weight Regularization and Strict Positivity of Regularized Cost -/

section Regularization

/-- Squared Euclidean (`L²`) norm `‖w‖²` of the flattened `9 * (N - 1)`-dimensional vector of all
weights and biases in `P : MimicNetParams N`. -/
def paramNormSq {N : ℕ} (P : MimicNetParams N) : ℝ :=
  ∑ l : Fin (9 * (N - 1)), (mimicNetParamsEquiv N P l) ^ 2

/-- Definitional unfolding of `paramNormSq`. -/
theorem paramNormSq_def {N : ℕ} (P : MimicNetParams N) :
    paramNormSq P = ∑ l : Fin (9 * (N - 1)), (mimicNetParamsEquiv N P l) ^ 2 := by rfl

/-- Nonnegativity `0 ≤ paramNormSq P`. -/
theorem paramNormSq_nonneg {N : ℕ} (P : MimicNetParams N) : 0 ≤ paramNormSq P := by
  rw [paramNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The zero parameter tuple has `paramNormSq 0 = 0`. -/
@[simp, grind =]
theorem paramNormSq_zero (N : ℕ) : paramNormSq (0 : MimicNetParams N) = 0 := by
  rw [paramNormSq_def, map_zero]
  simp

/-- `paramNormSq P = 0` if and only if `P = 0`. -/
@[grind =]
theorem paramNormSq_eq_zero_iff {N : ℕ} (P : MimicNetParams N) :
    paramNormSq P = 0 ↔ P = 0 := by
  rw [paramNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    apply (mimicNetParamsEquiv N).injective
    rw [map_zero]
    ext l
    exact sq_eq_zero_iff.mp (h l (Finset.mem_univ l))
  · rintro rfl
    intro l _
    rw [map_zero, Pi.zero_apply, zero_pow two_ne_zero]

/-- Strict positivity `0 < paramNormSq P` if and only if `P ≠ 0`. -/
theorem paramNormSq_pos_iff {N : ℕ} (P : MimicNetParams N) :
    0 < paramNormSq P ↔ P ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hne ↦ lt_of_le_of_ne (paramNormSq_nonneg P)
    (fun h0 ↦ hne ((paramNormSq_eq_zero_iff P).mp h0.symm))⟩
  rw [h0, paramNormSq_zero] at h
  exact lt_irrefl 0 h

/-- Evaluating the three-layer ReLU network at `P = 0` yields the identically zero function. -/
@[grind =]
theorem evalMimicNet_zero {N : ℕ} (t : ℝ) : evalMimicNet (0 : MimicNetParams N) t = 0 := by
  rw [evalMimicNet_eq_sum]
  simp

/-- At the zero function `fun _ ↦ 0`, `galerkinCost` equals the squared norm of `loadVector`. -/
theorem galerkinCost_zero_eq {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    galerkinCost hN x ε (fun _ ↦ 0) = ∑ i : Fin (N - 1), (loadVector hN x i) ^ 2 := by
  rw [galerkinCost_apply]
  simp only [discreteDiffusionBracket_apply, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero,
    loadVector_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `2 ≤ N` and any strict subdivision `x` of `[0, 1]`, `galerkinCost` at `0` is strictly
positive. -/
theorem galerkinCost_zero_pos {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) :
    0 < galerkinCost (Nat.zero_lt_of_lt hN2) x ε (fun _ ↦ 0) := by
  let hN := Nat.zero_lt_of_lt hN2
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  rw [galerkinCost_zero_eq]
  have hi0 : 0 < (loadVector hN x i0) ^ 2 := by
    rw [loadVector_apply]
    exact sq_pos_of_pos (half_pos (add_pos (meshStep_pos hx _) (meshStep_pos hx _)))
  exact lt_of_lt_of_le hi0
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0))

/-- At the zero function `fun _ ↦ 0`, `supgCost` equals the squared norm of `supgLoadVector`. -/
theorem supgCost_zero_eq {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    supgCost hN x ε (fun _ ↦ 0) = ∑ i : Fin (N - 1), (supgLoadVector hN x i) ^ 2 := by
  rw [supgCost_apply]
  simp only [discreteDiffusionBracket_apply, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero,
    supgLoadVector_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `2 ≤ N` and any strict subdivision `x` of `[0, 1]`, `supgCost` at `0` is strictly
positive. -/
theorem supgCost_zero_pos {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) :
    0 < supgCost (Nat.zero_lt_of_lt hN2) x ε (fun _ ↦ 0) := by
  let hN := Nat.zero_lt_of_lt hN2
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  rw [supgCost_zero_eq]
  have hi0 : 0 < (supgLoadVector hN x i0) ^ 2 := by
    rw [supgLoadVector_apply]
    exact sq_pos_of_pos (meshStep_pos hx _)
  exact lt_of_lt_of_le hi0
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0))

/-- `L²`-regularized standard Galerkin neural-network cost `galerkinCost + β ‖w‖²`. -/
def regularizedGalerkinCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε β : ℝ)
    (P : MimicNetParams N) : ℝ :=
  galerkinCost hN x ε (evalMimicNet P) + β * paramNormSq P

/-- Definitional unfolding of `regularizedGalerkinCost`. -/
theorem regularizedGalerkinCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε β : ℝ) :
    regularizedGalerkinCost hN x ε β =
      fun P : MimicNetParams N ↦ galerkinCost hN x ε (evalMimicNet P) + β * paramNormSq P := by rfl

@[simp, grind =]
theorem regularizedGalerkinCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε β : ℝ)
    (P : MimicNetParams N) :
    regularizedGalerkinCost hN x ε β P =
      galerkinCost hN x ε (evalMimicNet P) + β * paramNormSq P := by rfl

/-- At `β = 0`, `regularizedGalerkinCost` reduces to `galerkinCost`. -/
theorem regularizedGalerkinCost_zero_reg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (P : MimicNetParams N) :
    regularizedGalerkinCost hN x ε 0 P = galerkinCost hN x ε (evalMimicNet P) := by
  simp

/-- Nonnegativity of `regularizedGalerkinCost` when `0 ≤ β`. -/
theorem regularizedGalerkinCost_nonneg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (P : MimicNetParams N) :
    0 ≤ regularizedGalerkinCost hN x ε β P :=
  add_nonneg (galerkinCost_nonneg hN x ε _) (mul_nonneg hβ (paramNormSq_nonneg P))

/-- Strict positivity of `regularizedGalerkinCost` for `2 ≤ N` and `0 < β`: no parameter
configuration `P : MimicNetParams N` can achieve zero regularized cost, because `P = 0` incurs
positive PDE load residual while `P ≠ 0` incurs positive weight penalty `β ‖w‖²`. -/
theorem regularizedGalerkinCost_pos {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {β : ℝ} (hβ : 0 < β)
    (P : MimicNetParams N) :
    0 < regularizedGalerkinCost (Nat.zero_lt_of_lt hN2) x ε β P := by
  let hN := Nat.zero_lt_of_lt hN2
  rw [regularizedGalerkinCost_apply]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [paramNormSq_zero, mul_zero, add_zero,
      show evalMimicNet (0 : MimicNetParams N) = fun _ ↦ 0 from funext evalMimicNet_zero]
    exact galerkinCost_zero_pos hN2 hx ε
  · exact add_pos_of_nonneg_of_pos (galerkinCost_nonneg hN x ε _)
      (mul_pos hβ ((paramNormSq_pos_iff P).mpr hP))

/-- `L²`-regularized Brooks–Hughes SUPG neural-network cost `supgCost + β ‖w‖²`. -/
def regularizedSupgCost {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε β : ℝ)
    (P : MimicNetParams N) : ℝ :=
  supgCost hN x ε (evalMimicNet P) + β * paramNormSq P

/-- Definitional unfolding of `regularizedSupgCost`. -/
theorem regularizedSupgCost_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε β : ℝ) :
    regularizedSupgCost hN x ε β =
      fun P : MimicNetParams N ↦ supgCost hN x ε (evalMimicNet P) + β * paramNormSq P := by rfl

@[simp, grind =]
theorem regularizedSupgCost_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε β : ℝ)
    (P : MimicNetParams N) :
    regularizedSupgCost hN x ε β P =
      supgCost hN x ε (evalMimicNet P) + β * paramNormSq P := by rfl

/-- At `β = 0`, `regularizedSupgCost` reduces to `supgCost`. -/
theorem regularizedSupgCost_zero_reg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (P : MimicNetParams N) :
    regularizedSupgCost hN x ε 0 P = supgCost hN x ε (evalMimicNet P) := by
  simp

/-- Nonnegativity of `regularizedSupgCost` when `0 ≤ β`. -/
theorem regularizedSupgCost_nonneg {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (P : MimicNetParams N) :
    0 ≤ regularizedSupgCost hN x ε β P :=
  add_nonneg (supgCost_nonneg hN x ε _) (mul_nonneg hβ (paramNormSq_nonneg P))

/-- Strict positivity of `regularizedSupgCost` for `2 ≤ N` and `0 < β`. -/
theorem regularizedSupgCost_pos {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {β : ℝ} (hβ : 0 < β)
    (P : MimicNetParams N) :
    0 < regularizedSupgCost (Nat.zero_lt_of_lt hN2) x ε β P := by
  let hN := Nat.zero_lt_of_lt hN2
  rw [regularizedSupgCost_apply]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [paramNormSq_zero, mul_zero, add_zero,
      show evalMimicNet (0 : MimicNetParams N) = fun _ ↦ 0 from funext evalMimicNet_zero]
    exact supgCost_zero_pos hN2 hx ε
  · exact add_pos_of_nonneg_of_pos (supgCost_nonneg hN x ε _)
      (mul_pos hβ ((paramNormSq_pos_iff P).mpr hP))

end Regularization

end Papers.arxiv_2405_06488

end
