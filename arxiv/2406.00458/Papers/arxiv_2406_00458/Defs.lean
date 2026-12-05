module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions for the Pancreatic Insulin Distribution Model

Defines the parameter structure, state spaces, reaction nonlinearity, boundary matrix, and
Jacobian linearization for the one-dimensional pancreatic glucose--insulin PDE/ODE model of Hu,
Yang, Johnson, and Li (`arXiv:2406.00458v1`).

## Main declarations

* `Papers.arxiv_2406_00458.Params`: strictly positive biological and geometric parameters
  `(L, c, G_in, a, b, d_i, σ, α₁, α₂)` with `α₁ ≥ 1`, `α₂ ≥ 1`.
* `Papers.arxiv_2406_00458.tableOneParams`: concrete physiological parameter instance from Table 1
  (`c = 4.2`, `L = 15`, `b = 9`, `G_in = 0.06`, `a = 10⁻⁵`, `σ = 15`, `d_i = 0.04`,
  `α₁ = 1`, `α₂ = 2`).
* `Papers.arxiv_2406_00458.State`: `EuclideanSpace ℝ (Fin 2)` representing `(G, I)`.
* `Papers.arxiv_2406_00458.SpaceX`, `Papers.arxiv_2406_00458.SpaceY`: Banach spaces
  `C([0, L], ℝ)` and `C([0, L], ℝ) × C([0, L], ℝ)` with product `L²` norm via `WithLp 2`, plus
  positive cones `SpaceXPos` and `SpaceYPos`.
* `Papers.arxiv_2406_00458.boundaryMatrix`: diagonal `2 × 2` boundary ratio matrix
  `diag(α₁, α₂)`.
* `Papers.arxiv_2406_00458.reactionVec`, `Papers.arxiv_2406_00458.reactionMap`: the Hill-type
  reaction vector field `f(G, I) = (G_in - a G I, σ G² / (b² + G²) - d_i I)` on `ℝ × ℝ`, `State`,
  and `SpaceY`.
* `Papers.arxiv_2406_00458.jacobianMatrix`, `Papers.arxiv_2406_00458.jacobianCLM`: the `2 × 2`
  Jacobian matrix `B(G, I)` of `f` and its continuous linear map on `State`.
* `Papers.arxiv_2406_00458.matrixToCLM`, `Papers.arxiv_2406_00458.matrixToCLMAlgHom`: algebra
  isomorphism-compatible embedding `Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] (State →L[ℝ] State)` with
  Frobenius operator-norm bound.
* `Papers.arxiv_2406_00458.nonlinearRemainder`,
  `Papers.arxiv_2406_00458.reactionVec_sub_eq_jacobian_add_remainder`: the quadratic remainder
  `F(u) = f(u) - f(u⋆) - B(u⋆)(u - u⋆)` and its quadratic and local Lipschitz bounds
  (`norm_nonlinearRemainder_le`, `norm_nonlinearRemainder_sub_le`).
* `Papers.arxiv_2406_00458.reactionMap_lipschitzOn_closedBall`: explicit local Lipschitz bound for
  the Nemytskii reaction operator `reactionMap` on every closed ball of `SpaceY`.

## Source correspondence

* `PancModel_v04-2019.tex` (`arXiv:2406.00458v1`):
  - Section 2 (`\label{Sec:model}`, eq. `\label{Model_pancreas}`):
    `Papers.arxiv_2406_00458.Params`, `Papers.arxiv_2406_00458.SpaceX`,
    `Papers.arxiv_2406_00458.SpaceXPos`, `Papers.arxiv_2406_00458.SpaceYPos`,
    `Papers.arxiv_2406_00458.boundaryMatrix`, `Papers.arxiv_2406_00458.reactionMap`,
    `Papers.arxiv_2406_00458.reactionMap_lipschitzOn_closedBall`.
  - Section 3.1--3.2:
    `Papers.arxiv_2406_00458.jacobianMatrix`, `Papers.arxiv_2406_00458.nonlinearRemainder`,
    `Papers.arxiv_2406_00458.reactionVec_sub_eq_jacobian_add_remainder`.
  - Section 4: `Papers.arxiv_2406_00458.tableOneParams`.

## Formalization notes

None in this module; see `Papers/arxiv_2406_00458/README.md` (`## Formalization Notes`) for
notes on later sections.
-/

@[expose] public section

open Set Metric
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2406_00458

/-- Positive physical and physiological parameters for the one-dimensional pancreatic
glucose--insulin model (`arXiv:2406.00458v1`, Section 2). -/
@[ext]
structure Params where
  /-- Length `L > 0` of the pancreatic vein interval `[0, L]`. -/
  L : ℝ
  /-- Blood flow convection speed `c > 0`. -/
  c : ℝ
  /-- Constant peripheral glucose inflow `G_in > 0`. -/
  gIn : ℝ
  /-- Insulin sensitivity index `a > 0`. -/
  a : ℝ
  /-- Half-saturation constant `b > 0` of glucose-triggered insulin secretion. -/
  b : ℝ
  /-- Insulin degradation rate `d_i > 0`. -/
  dI : ℝ
  /-- Constant insulin secretion capacity `σ > 0`. -/
  σ : ℝ
  /-- Glucose boundary ratio `α₁ ≥ 1` in `G(L, t) = α₁ G(0, t)`. -/
  α₁ : ℝ
  /-- Insulin boundary ratio `α₂ ≥ 1` in `I(L, t) = α₂ I(0, t)`. -/
  α₂ : ℝ
  /-- Positivity of `L`. -/
  hL : 0 < L
  /-- Positivity of `c`. -/
  hc : 0 < c
  /-- Positivity of `G_in`. -/
  hgIn : 0 < gIn
  /-- Positivity of `a`. -/
  ha : 0 < a
  /-- Positivity of `b`. -/
  hb : 0 < b
  /-- Positivity of `d_i`. -/
  hdI : 0 < dI
  /-- Positivity of `σ`. -/
  hσ : 0 < σ
  /-- Lower bound `1 ≤ α₁`. -/
  hα₁ : 1 ≤ α₁
  /-- Lower bound `1 ≤ α₂`. -/
  hα₂ : 1 ≤ α₂

namespace Params

/-- Positivity of the glucose boundary ratio `α₁`. -/
lemma α₁_pos (p : Params) : 0 < p.α₁ := lt_of_lt_of_le zero_lt_one p.hα₁

/-- Positivity of the insulin boundary ratio `α₂`. -/
lemma α₂_pos (p : Params) : 0 < p.α₂ := lt_of_lt_of_le zero_lt_one p.hα₂

/-- Nonnegativity of the interval length `L`. -/
lemma L_nonneg (p : Params) : 0 ≤ p.L := p.hL.le

/-- Rescaled parameters with unit convection speed `c = 1` and effective length `L / c`
(Section 3 of the source paper). -/
noncomputable def toUnitSpeed (p : Params) : Params where
  L := p.L / p.c
  c := 1
  gIn := p.gIn
  a := p.a
  b := p.b
  dI := p.dI
  σ := p.σ
  α₁ := p.α₁
  α₂ := p.α₂
  hL := div_pos p.hL p.hc
  hc := zero_lt_one
  hgIn := p.hgIn
  ha := p.ha
  hb := p.hb
  hdI := p.hdI
  hσ := p.hσ
  hα₁ := p.hα₁
  hα₂ := p.hα₂

@[simp] lemma toUnitSpeed_L (p : Params) : p.toUnitSpeed.L = p.L / p.c := rfl
@[simp] lemma toUnitSpeed_c (p : Params) : p.toUnitSpeed.c = 1 := rfl
@[simp] lemma toUnitSpeed_gIn (p : Params) : p.toUnitSpeed.gIn = p.gIn := rfl
@[simp] lemma toUnitSpeed_a (p : Params) : p.toUnitSpeed.a = p.a := rfl
@[simp] lemma toUnitSpeed_b (p : Params) : p.toUnitSpeed.b = p.b := rfl
@[simp] lemma toUnitSpeed_dI (p : Params) : p.toUnitSpeed.dI = p.dI := rfl
@[simp] lemma toUnitSpeed_σ (p : Params) : p.toUnitSpeed.σ = p.σ := rfl
@[simp] lemma toUnitSpeed_α₁ (p : Params) : p.toUnitSpeed.α₁ = p.α₁ := rfl
@[simp] lemma toUnitSpeed_α₂ (p : Params) : p.toUnitSpeed.α₂ = p.α₂ := rfl

end Params

/-- Physiological parameter set from Table 1 of `arXiv:2406.00458v1` (hyperglycemic mean flow
speed `c = 4.2` cm/min, `L = 15` cm, `b = 9` mM, `G_in = 0.06` mM, `a = 10⁻⁵` mM/pM,
`σ = 15` pM/mM, `d_i = 0.04` min⁻¹, `α₁ = 1`, `α₂ = 2`). -/
noncomputable def tableOneParams : Params where
  L := 15
  c := 4.2
  gIn := 0.06
  a := 1e-5
  b := 9
  dI := 0.04
  σ := 15
  α₁ := 1
  α₂ := 2
  hL := by norm_num
  hc := by norm_num
  hgIn := by norm_num
  ha := by norm_num
  hb := by norm_num
  hdI := by norm_num
  hσ := by norm_num
  hα₁ := by norm_num
  hα₂ := by norm_num

/-- Simple unit-scale parameter set with `α₁ = 2`, `α₂ = 2`, `c = 1`, useful for explicit
intended-domain sanity checks and counterexamples. -/
noncomputable def unitParams : Params where
  L := 1
  c := 1
  gIn := 1
  a := 1
  b := 1
  dI := 1
  σ := 1
  α₁ := 2
  α₂ := 2
  hL := by norm_num
  hc := by norm_num
  hgIn := by norm_num
  ha := by norm_num
  hb := by norm_num
  hdI := by norm_num
  hσ := by norm_num
  hα₁ := by norm_num
  hα₂ := by norm_num

/-! ### State space and Banach function spaces -/

/-- Two-dimensional Euclidean state space `ℝ²` with the standard `L²` norm for `(G, I)`. -/
abbrev State := EuclideanSpace ℝ (Fin 2)

/-- Construct a `State` vector `(G, I) ∈ ℝ²`. -/
noncomputable def mkState (G I : ℝ) : State :=
  WithLp.toLp 2 ![G, I]

@[simp] lemma mkState_apply_zero (G I : ℝ) : mkState G I 0 = G := rfl
@[simp] lemma mkState_apply_one (G I : ℝ) : mkState G I 1 = I := rfl

lemma norm_mkState_sq (G I : ℝ) : ‖mkState G I‖ ^ 2 = G ^ 2 + I ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [mkState, Fin.sum_univ_two]

lemma norm_mkState (G I : ℝ) : ‖mkState G I‖ = Real.sqrt (G ^ 2 + I ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mkState G I)), norm_mkState_sq]

/-- Spatial interval `[0, L]` as a subtype of `ℝ`. -/
abbrev Domain (L : ℝ) := Set.Icc (0 : ℝ) L

/-- Scalar Banach space `X = C([0, L], ℝ)` equipped with the supremum norm. -/
abbrev SpaceX (L : ℝ) := BoundedContinuousFunction (Domain L) ℝ

/-- Product Banach space `Y = X × X` equipped with the Euclidean product norm
`‖(φ, ψ)‖_Y = √(‖φ‖_X² + ‖ψ‖_X²)`, matching Section 2 of the source paper. -/
abbrev SpaceY (L : ℝ) := WithLp 2 (SpaceX L × SpaceX L)

/-- Positive cone `X₊ = {φ ∈ C([0, L], ℝ) | ∀ x, 0 ≤ φ(x)}`. -/
def SpaceXPos (L : ℝ) : Set (SpaceX L) :=
  {φ | ∀ x, 0 ≤ φ x}

lemma spaceXPos_def (L : ℝ) : SpaceXPos L = {φ : SpaceX L | ∀ x, 0 ≤ φ x} := rfl

@[simp, grind =]
lemma mem_spaceXPos_iff {L : ℝ} {φ : SpaceX L} : φ ∈ SpaceXPos L ↔ ∀ x, 0 ≤ φ x := Iff.rfl

/-- Positive cone `Y₊ = X₊ × X₊` in `SpaceY L`. -/
def SpaceYPos (L : ℝ) : Set (SpaceY L) :=
  {u | u.ofLp.1 ∈ SpaceXPos L ∧ u.ofLp.2 ∈ SpaceXPos L}

lemma spaceYPos_def (L : ℝ) :
    SpaceYPos L = {u : SpaceY L | u.ofLp.1 ∈ SpaceXPos L ∧ u.ofLp.2 ∈ SpaceXPos L} := rfl

@[simp, grind =]
lemma mem_spaceYPos_iff {L : ℝ} {u : SpaceY L} :
    u ∈ SpaceYPos L ↔ (∀ x, 0 ≤ u.ofLp.1 x) ∧ (∀ x, 0 ≤ u.ofLp.2 x) := Iff.rfl

lemma norm_spaceY_sq {L : ℝ} (u : SpaceY L) :
    ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 u
  exact h

lemma norm_spaceY_fst_le {L : ℝ} (u : SpaceY L) : ‖u.ofLp.1‖ ≤ ‖u‖ := by
  have h1 : ‖u.ofLp.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_spaceY_sq]
    linarith [sq_nonneg ‖u.ofLp.2‖]
  nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u]

lemma norm_spaceY_snd_le {L : ℝ} (u : SpaceY L) : ‖u.ofLp.2‖ ≤ ‖u‖ := by
  have h1 : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_spaceY_sq]
    linarith [sq_nonneg ‖u.ofLp.1‖]
  nlinarith [norm_nonneg u.ofLp.2, norm_nonneg u]

/-! ### Boundary matrix, Hill reaction term, Jacobian, and Taylor remainder -/

/-- The `2 × 2` diagonal boundary ratio matrix `D = diag(α₁, α₂)`. -/
def boundaryMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![p.α₁, p.α₂]

lemma boundaryMatrix_def (p : Params) :
    boundaryMatrix p = Matrix.diagonal ![p.α₁, p.α₂] := rfl

@[simp] lemma boundaryMatrix_00 (p : Params) : boundaryMatrix p 0 0 = p.α₁ := by
  simp [boundaryMatrix]
@[simp] lemma boundaryMatrix_01 (p : Params) : boundaryMatrix p 0 1 = 0 := by
  simp [boundaryMatrix]
@[simp] lemma boundaryMatrix_10 (p : Params) : boundaryMatrix p 1 0 = 0 := by
  simp [boundaryMatrix]
@[simp] lemma boundaryMatrix_11 (p : Params) : boundaryMatrix p 1 1 = p.α₂ := by
  simp [boundaryMatrix]

lemma det_boundaryMatrix (p : Params) : (boundaryMatrix p).det = p.α₁ * p.α₂ := by
  simp [boundaryMatrix, Matrix.det_diagonal, Fin.prod_univ_two]

/-- Hill-type glucose-triggered insulin secretion function `h(G) = σ G² / (b² + G²)`. -/
noncomputable def hillSecretion (p : Params) (G : ℝ) : ℝ :=
  p.σ * G ^ 2 / (p.b ^ 2 + G ^ 2)

lemma hillSecretion_def (p : Params) (G : ℝ) :
    hillSecretion p G = p.σ * G ^ 2 / (p.b ^ 2 + G ^ 2) := rfl

lemma denom_hill_pos (p : Params) (G : ℝ) : 0 < p.b ^ 2 + G ^ 2 := by
  have hb2 : 0 < p.b ^ 2 := sq_pos_of_pos p.hb
  linarith [sq_nonneg G]

lemma hillSecretion_nonneg (p : Params) (G : ℝ) : 0 ≤ hillSecretion p G :=
  div_nonneg (mul_nonneg p.hσ.le (sq_nonneg G)) (denom_hill_pos p G).le

lemma hillSecretion_lt_sigma (p : Params) (G : ℝ) : hillSecretion p G < p.σ := by
  rw [hillSecretion, div_lt_iff₀ (denom_hill_pos p G)]
  have hb2 : 0 < p.b ^ 2 := sq_pos_of_pos p.hb
  nlinarith [p.hσ]

/-- Derivative of the Hill secretion function: `h'(G) = 2 σ b² G / (b² + G²)²`. -/
lemma hasDerivAt_hillSecretion (p : Params) (G : ℝ) :
    HasDerivAt (hillSecretion p) (2 * p.σ * p.b ^ 2 * G / (p.b ^ 2 + G ^ 2) ^ 2) G := by
  unfold hillSecretion
  have hnum : HasDerivAt (fun x : ℝ ↦ p.σ * x ^ 2) (p.σ * (2 * G)) G := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * G) G := by
      simpa using hasDerivAt_pow 2 G
    exact hpow.const_mul p.σ
  have hden : HasDerivAt (fun x : ℝ ↦ p.b ^ 2 + x ^ 2) (2 * G) G := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * G) G := by
      simpa using hasDerivAt_pow 2 G
    simpa using hpow.const_add (p.b ^ 2)
  have hdiv := hnum.div hden (denom_hill_pos p G).ne'
  convert hdiv using 1
  ring

/-- Global Lipschitz bound on the Hill secretion function `G ↦ σ G² / (b² + G²)` on all of `ℝ`:
`|h(G₁) - h(G₂)| ≤ (σ / b) * |G₁ - G₂|`. -/
lemma abs_hillSecretion_sub_le (p : Params) (G₁ G₂ : ℝ) :
    |hillSecretion p G₁ - hillSecretion p G₂| ≤ (p.σ / p.b) * |G₁ - G₂| := by
  have hd : ∀ x : ℝ, ‖2 * p.σ * p.b ^ 2 * x / (p.b ^ 2 + x ^ 2) ^ 2‖ ≤ p.σ / p.b := by
    intro x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (denom_hill_pos p x))]
    rw [div_le_div_iff₀ (sq_pos_of_pos (denom_hill_pos p x)) p.hb]
    have h2 : 2 * p.b * |x| ≤ p.b ^ 2 + x ^ 2 := by
      have hsq : 0 ≤ (p.b - |x|) ^ 2 := sq_nonneg _
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have h3 : (p.b ^ 2) ≤ p.b ^ 2 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
    have hnum_eq : |2 * p.σ * p.b ^ 2 * x| = p.σ * p.b * (2 * p.b * |x|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos p.hσ, abs_of_pos (sq_pos_of_pos p.hb)]
      ring
    rw [hnum_eq]
    have hprod : p.b ^ 2 * (2 * p.b * |x|) ≤ (p.b ^ 2 + x ^ 2) ^ 2 := by
      have hnonneg : 0 ≤ 2 * p.b * |x| :=
        mul_nonneg (mul_nonneg (by norm_num) p.hb.le) (abs_nonneg x)
      calc p.b ^ 2 * (2 * p.b * |x|)
          ≤ (p.b ^ 2 + x ^ 2) * (p.b ^ 2 + x ^ 2) :=
            mul_le_mul h3 h2 hnonneg (denom_hill_pos p x).le
        _ = (p.b ^ 2 + x ^ 2) ^ 2 := by ring
    nlinarith [p.hσ]
  let K : ℝ≥0 := ⟨p.σ / p.b, div_nonneg p.hσ.le p.hb.le⟩
  have hlip : LipschitzWith K (hillSecretion p) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_hillSecretion p x).differentiableAt)
      fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_hillSecretion p x).deriv]
        exact hd x
  have hdist := hlip.dist_le_mul G₁ G₂
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

/-- First component of the reaction vector field: `f₁(G, I) = G_in - a G I`. -/
def reactionG (p : Params) (G I : ℝ) : ℝ :=
  p.gIn - p.a * G * I

lemma reactionG_def (p : Params) (G I : ℝ) : reactionG p G I = p.gIn - p.a * G * I := rfl

/-- Second component of the reaction vector field: `f₂(G, I) = σ G² / (b² + G²) - d_i I`. -/
noncomputable def reactionI (p : Params) (G I : ℝ) : ℝ :=
  hillSecretion p G - p.dI * I

lemma reactionI_def (p : Params) (G I : ℝ) :
    reactionI p G I = hillSecretion p G - p.dI * I := rfl

/-- Reaction vector field `f : State → State` for the spatially homogeneous ODE system. -/
noncomputable def reactionVec (p : Params) (u : State) : State :=
  mkState (reactionG p (u 0) (u 1)) (reactionI p (u 0) (u 1))

lemma reactionVec_def (p : Params) (u : State) :
    reactionVec p u = mkState (reactionG p (u 0) (u 1)) (reactionI p (u 0) (u 1)) := rfl

@[simp] lemma reactionVec_apply_zero (p : Params) (u : State) :
    reactionVec p u 0 = p.gIn - p.a * u 0 * u 1 := rfl

@[simp] lemma reactionVec_apply_one (p : Params) (u : State) :
    reactionVec p u 1 = hillSecretion p (u 0) - p.dI * u 1 := rfl

/-- The `2 × 2` Jacobian matrix `B(G, I)` of the reaction vector field `reactionVec` at `(G, I)`. -/
noncomputable def jacobianMatrix (p : Params) (G I : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-p.a * I, -p.a * G],
              ![2 * p.σ * p.b ^ 2 * G / (p.b ^ 2 + G ^ 2) ^ 2, -p.dI]]

lemma jacobianMatrix_def (p : Params) (G I : ℝ) :
    jacobianMatrix p G I =
      Matrix.of ![![-p.a * I, -p.a * G],
                  ![2 * p.σ * p.b ^ 2 * G / (p.b ^ 2 + G ^ 2) ^ 2, -p.dI]] := rfl

@[simp] lemma jacobianMatrix_00 (p : Params) (G I : ℝ) :
    jacobianMatrix p G I 0 0 = -p.a * I := rfl
@[simp] lemma jacobianMatrix_01 (p : Params) (G I : ℝ) :
    jacobianMatrix p G I 0 1 = -p.a * G := rfl
@[simp] lemma jacobianMatrix_10 (p : Params) (G I : ℝ) :
    jacobianMatrix p G I 1 0 = 2 * p.σ * p.b ^ 2 * G / (p.b ^ 2 + G ^ 2) ^ 2 := rfl
@[simp] lemma jacobianMatrix_11 (p : Params) (G I : ℝ) :
    jacobianMatrix p G I 1 1 = -p.dI := rfl

/-- Action of a `2 × 2` real matrix on `State = EuclideanSpace ℝ (Fin 2)` as a continuous
linear map. -/
noncomputable def matrixToCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap.comp
      (M.mulVecLin.comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap))

lemma matrixToCLM_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixToCLM M = LinearMap.toContinuousLinearMap
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap.comp
        (M.mulVecLin.comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap)) := rfl

lemma matrixToCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : State) (i : Fin 2) :
    matrixToCLM M v i = (M *ᵥ (fun j ↦ v j)) i := rfl

/-- `matrixToCLM` as a real algebra homomorphism
`Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] (State →L[ℝ] State)`. -/
noncomputable def matrixToCLMAlgHom : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] (State →L[ℝ] State) where
  toFun := matrixToCLM
  map_one' := by ext v i; simp [matrixToCLM_apply]
  map_mul' A B := by ext v i; simp [matrixToCLM_apply, Matrix.mulVec_mulVec]
  map_zero' := by ext v i; simp [matrixToCLM_apply]
  map_add' A B := by ext v i; simp [matrixToCLM_apply, Matrix.add_mulVec]
  commutes' r := by
    ext v i
    simp [matrixToCLM_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]

@[simp] lemma matrixToCLMAlgHom_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixToCLMAlgHom M = matrixToCLM M := rfl

/-- Frobenius operator-norm bound for `matrixToCLM M : State →L[ℝ] State`. -/
lemma norm_matrixToCLM_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖matrixToCLM M‖ ≤
      Real.sqrt ((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖matrixToCLM M v‖ ^ 2 ≤
      ((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, matrixToCLM_apply,
      Matrix.mulVec, dotProduct]
    have h0 : (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 ≤
        ((M 0 0) ^ 2 + (M 0 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      have hnn : 0 ≤ (M 0 0 * v 1 - M 0 1 * v 0) ^ 2 := sq_nonneg _
      linarith
    have h1 : (M 1 0 * v 0 + M 1 1 * v 1) ^ 2 ≤
        ((M 1 0) ^ 2 + (M 1 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      have hnn : 0 ≤ (M 1 0 * v 1 - M 1 1 * v 0) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hle : ‖matrixToCLM M v‖ ^ 2 ≤
      (Real.sqrt ((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  nlinarith [norm_nonneg (matrixToCLM M v),
    mul_nonneg (Real.sqrt_nonneg ((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2))
      (norm_nonneg v)]

/-- The Jacobian `jacobianMatrix p G I` viewed as a continuous linear map `State →L[ℝ] State`. -/
noncomputable def jacobianCLM (p : Params) (G I : ℝ) : State →L[ℝ] State :=
  matrixToCLM (jacobianMatrix p G I)

lemma jacobianCLM_def (p : Params) (G I : ℝ) :
    jacobianCLM p G I = matrixToCLM (jacobianMatrix p G I) := rfl

lemma jacobianCLM_apply (p : Params) (G I : ℝ) (v : State) (i : Fin 2) :
    jacobianCLM p G I v i = (jacobianMatrix p G I *ᵥ (fun j ↦ v j)) i := rfl

/-- The nonlinear Taylor remainder `F(u)` around a reference state `u⋆ = (G⋆, I⋆)`:
`F₁(G, I) = -a (I - I⋆)(G - G⋆)` and
`F₂(G, I) = (σ b² (G - G⋆)² / (b² + G⋆²)²) * (1 - (G + G⋆)² / (b² + G²))`
(Section 3.2 of the source paper). -/
noncomputable def nonlinearRemainder (p : Params) (uStar u : State) : State :=
  mkState
    (-p.a * (u 1 - uStar 1) * (u 0 - uStar 0))
    (p.σ * p.b ^ 2 * (u 0 - uStar 0) ^ 2 / (p.b ^ 2 + uStar 0 ^ 2) ^ 2 *
      (1 - (u 0 + uStar 0) ^ 2 / (p.b ^ 2 + u 0 ^ 2)))

lemma nonlinearRemainder_def (p : Params) (uStar u : State) :
    nonlinearRemainder p uStar u =
      mkState
        (-p.a * (u 1 - uStar 1) * (u 0 - uStar 0))
        (p.σ * p.b ^ 2 * (u 0 - uStar 0) ^ 2 / (p.b ^ 2 + uStar 0 ^ 2) ^ 2 *
          (1 - (u 0 + uStar 0) ^ 2 / (p.b ^ 2 + u 0 ^ 2))) := rfl

@[simp] lemma nonlinearRemainder_self (p : Params) (uStar : State) :
    nonlinearRemainder p uStar uStar = 0 := by
  ext i
  fin_cases i <;> simp [nonlinearRemainder]

/-- Exact algebraic decomposition `f(u) - f(u⋆) = B(u⋆)(u - u⋆) + F(u)` (Section 3.2,
eq. `\label{Model:pancreasII}`). In particular, when `f(u⋆) = 0`, `f(u) = B(u⋆)(u - u⋆) + F(u)`. -/
theorem reactionVec_sub_eq_jacobian_add_remainder (p : Params) (uStar u : State) :
    reactionVec p u - reactionVec p uStar =
      jacobianCLM p (uStar 0) (uStar 1) (u - uStar) + nonlinearRemainder p uStar u := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.add_apply, reactionVec_apply_zero,
      jacobianCLM, matrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      jacobianMatrix_00, jacobianMatrix_01, nonlinearRemainder, mkState_apply_zero]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, reactionVec_apply_one,
      hillSecretion, jacobianCLM, matrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      jacobianMatrix_10, jacobianMatrix_11, nonlinearRemainder, mkState_apply_one]
    have hden1 : p.b ^ 2 + u 0 ^ 2 ≠ 0 := (denom_hill_pos p (u 0)).ne'
    have hden2 : p.b ^ 2 + uStar 0 ^ 2 ≠ 0 := (denom_hill_pos p (uStar 0)).ne'
    field_simp [hden1, hden2]
    ring

/-- Derivative of the Hill secretion derivative `h'(G) = 2 σ b² G / (b² + G²)²`:
`h''(G) = 2 σ b² (b² - 3 G²) / (b² + G²)³`, bounded globally by `2 σ / b²`. -/
lemma abs_hillSecretion_deriv_sub_le (p : Params) (x y : ℝ) :
    |2 * p.σ * p.b ^ 2 * x / (p.b ^ 2 + x ^ 2) ^ 2 -
      2 * p.σ * p.b ^ 2 * y / (p.b ^ 2 + y ^ 2) ^ 2| ≤
      (2 * p.σ / p.b ^ 2) * |x - y| := by
  let dh : ℝ → ℝ := fun t ↦ 2 * p.σ * p.b ^ 2 * t / (p.b ^ 2 + t ^ 2) ^ 2
  let d2h : ℝ → ℝ := fun t ↦ 2 * p.σ * p.b ^ 2 * (p.b ^ 2 - 3 * t ^ 2) / (p.b ^ 2 + t ^ 2) ^ 3
  have hd : ∀ t : ℝ, HasDerivAt dh (d2h t) t := by
    intro t
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * p.σ * p.b ^ 2 * s) (2 * p.σ * p.b ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * p.σ * p.b ^ 2)
    have hden_in : HasDerivAt (fun s : ℝ ↦ p.b ^ 2 + s ^ 2) (2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      simpa using hp.const_add (p.b ^ 2)
    have hden : HasDerivAt (fun s : ℝ ↦ (p.b ^ 2 + s ^ 2) ^ 2)
        (2 * (p.b ^ 2 + t ^ 2) * (2 * t)) t := by
      have := hden_in.pow 2
      convert this using 1
      ring
    have hdiv := hnum.div hden (pow_ne_zero 2 (denom_hill_pos p t).ne')
    convert hdiv using 1
    dsimp only [d2h]
    have hden0 : p.b ^ 2 + t ^ 2 ≠ 0 := (denom_hill_pos p t).ne'
    field_simp [hden0]
    ring
  have hbound : ∀ t : ℝ, ‖d2h t‖ ≤ 2 * p.σ / p.b ^ 2 := by
    intro t
    dsimp only [d2h]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (denom_hill_pos p t) 3)]
    rw [div_le_div_iff₀ (pow_pos (denom_hill_pos p t) 3) (sq_pos_of_pos p.hb)]
    have hsb_pos : 0 ≤ 2 * p.σ * p.b ^ 2 := mul_nonneg (mul_nonneg (by norm_num) p.hσ.le)
      (sq_nonneg p.b)
    have habs_num : |2 * p.σ * p.b ^ 2 * (p.b ^ 2 - 3 * t ^ 2)| =
        2 * p.σ * p.b ^ 2 * |p.b ^ 2 - 3 * t ^ 2| := by
      rw [abs_mul, abs_of_nonneg hsb_pos]
    have htri : |p.b ^ 2 - 3 * t ^ 2| ≤ p.b ^ 2 + 3 * t ^ 2 := by
      calc |p.b ^ 2 - 3 * t ^ 2| ≤ |p.b ^ 2| + |3 * t ^ 2| := abs_sub _ _
        _ = p.b ^ 2 + 3 * t ^ 2 := by
          rw [abs_of_pos (sq_pos_of_pos p.hb), abs_of_nonneg (by positivity)]
    have hpoly : p.b ^ 4 * (p.b ^ 2 + 3 * t ^ 2) ≤ (p.b ^ 2 + t ^ 2) ^ 3 := by
      have hnn : 0 ≤ 3 * p.b ^ 2 * t ^ 4 + t ^ 6 := by positivity
      linarith [show (p.b ^ 2 + t ^ 2) ^ 3 =
        p.b ^ 4 * (p.b ^ 2 + 3 * t ^ 2) + (3 * p.b ^ 2 * t ^ 4 + t ^ 6) by ring]
    rw [habs_num]
    calc 2 * p.σ * p.b ^ 2 * |p.b ^ 2 - 3 * t ^ 2| * p.b ^ 2
        ≤ 2 * p.σ * p.b ^ 2 * (p.b ^ 2 + 3 * t ^ 2) * p.b ^ 2 := by
          gcongr
      _ = 2 * p.σ * (p.b ^ 4 * (p.b ^ 2 + 3 * t ^ 2)) := by ring
      _ ≤ 2 * p.σ * (p.b ^ 2 + t ^ 2) ^ 3 := by
          exact mul_le_mul_of_nonneg_left hpoly (by norm_num; exact p.hσ.le)
  let K : ℝ≥0 := ⟨2 * p.σ / p.b ^ 2, div_nonneg (mul_nonneg (by norm_num) p.hσ.le)
    (sq_nonneg p.b)⟩
  have hlip : LipschitzWith K dh :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hd t).differentiableAt) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hd t).deriv]
      exact hbound t
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

/-- Uniform local Lipschitz bound for `nonlinearRemainder p uStar` on `closedBall uStar R`:
`‖F(u) - F(v)‖ ≤ (2 * a + 2 * σ / b²) * R * ‖u - v‖` for `‖u - uStar‖ ≤ R` and `‖v - uStar‖ ≤ R`. -/
theorem norm_nonlinearRemainder_sub_le (p : Params) (uStar : State) {R : ℝ} (hR : 0 ≤ R)
    {u v : State} (hu : ‖u - uStar‖ ≤ R) (hv : ‖v - uStar‖ ≤ R) :
    ‖nonlinearRemainder p uStar u - nonlinearRemainder p uStar v‖ ≤
      (2 * p.a + 2 * p.σ / p.b ^ 2) * R * ‖u - v‖ := by
  have coord_le : ∀ (w : State) (i : Fin 2), |w i| ≤ ‖w‖ := fun w i ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hu0 : |u 0 - uStar 0| ≤ R := (coord_le (u - uStar) 0).trans hu
  have hu1 : |u 1 - uStar 1| ≤ R := (coord_le (u - uStar) 1).trans hu
  have hv0 : |v 0 - uStar 0| ≤ R := (coord_le (v - uStar) 0).trans hv
  have hdx0 : |u 0 - v 0| ≤ ‖u - v‖ := coord_le (u - v) 0
  have hdx1 : |u 1 - v 1| ≤ ‖u - v‖ := coord_le (u - v) 1
  have hcomp0 : |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 0| ≤
      2 * p.a * R * ‖u - v‖ := by
    have heq : (nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 0 =
        -p.a * ((u 1 - uStar 1) * (u 0 - v 0) + (v 0 - uStar 0) * (u 1 - v 1)) := by
      simp only [PiLp.sub_apply, nonlinearRemainder, mkState_apply_zero]
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos p.ha]
    have htri : |(u 1 - uStar 1) * (u 0 - v 0) + (v 0 - uStar 0) * (u 1 - v 1)| ≤
        |u 1 - uStar 1| * |u 0 - v 0| + |v 0 - uStar 0| * |u 1 - v 1| := by
      calc |(u 1 - uStar 1) * (u 0 - v 0) + (v 0 - uStar 0) * (u 1 - v 1)|
          ≤ |(u 1 - uStar 1) * (u 0 - v 0)| + |(v 0 - uStar 0) * (u 1 - v 1)| := abs_add_le _ _
        _ = |u 1 - uStar 1| * |u 0 - v 0| + |v 0 - uStar 0| * |u 1 - v 1| := by simp only [abs_mul]
    have hmul : |u 1 - uStar 1| * |u 0 - v 0| + |v 0 - uStar 0| * |u 1 - v 1| ≤
        R * ‖u - v‖ + R * ‖u - v‖ := by gcongr
    have hstep := mul_le_mul_of_nonneg_left (htri.trans hmul) p.ha.le
    linarith
  have hcomp1 : |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 1| ≤
      (2 * p.σ / p.b ^ 2) * R * ‖u - v‖ := by
    have hrel : (nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 1 =
        (hillSecretion p (u 0) - hillSecretion p (v 0)) -
          (2 * p.σ * p.b ^ 2 * uStar 0 / (p.b ^ 2 + uStar 0 ^ 2) ^ 2) * (u 0 - v 0) := by
      have hu_dec := congrArg (fun w : State ↦ w 1)
        (reactionVec_sub_eq_jacobian_add_remainder p uStar u)
      have hv_dec := congrArg (fun w : State ↦ w 1)
        (reactionVec_sub_eq_jacobian_add_remainder p uStar v)
      simp only [PiLp.sub_apply, PiLp.add_apply, reactionVec_apply_one, jacobianCLM,
        matrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobianMatrix_10,
        jacobianMatrix_11] at hu_dec hv_dec
      change (nonlinearRemainder p uStar u).ofLp 1 - (nonlinearRemainder p uStar v).ofLp 1 = _
      linarith
    rw [hrel]
    rcases eq_or_ne (u 0) (v 0) with h0 | h0
    · simp only [h0, sub_self, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) p.hσ.le)
        (sq_nonneg p.b)) hR) (norm_nonneg _)
    · have hlt : min (u 0) (v 0) < max (u 0) (v 0) := min_lt_max.mpr h0
      obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (hillSecretion p)
        (fun t ↦ 2 * p.σ * p.b ^ 2 * t / (p.b ^ 2 + t ^ 2) ^ 2) hlt
        (fun t _ ↦ (hasDerivAt_hillSecretion p t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_hillSecretion p t)
      have hdiff_eq : hillSecretion p (u 0) - hillSecretion p (v 0) =
          (2 * p.σ * p.b ^ 2 * ξ / (p.b ^ 2 + ξ ^ 2) ^ 2) * (u 0 - v 0) := by
        have hslope : hillSecretion p (max (u 0) (v 0)) - hillSecretion p (min (u 0) (v 0)) =
            (2 * p.σ * p.b ^ 2 * ξ / (p.b ^ 2 + ξ ^ 2) ^ 2) *
              (max (u 0) (v 0) - min (u 0) (v 0)) := by
          rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hEq
          linarith
        rcases lt_or_gt_of_ne h0 with hlt0 | hgt0
        · rw [min_eq_left hlt0.le, max_eq_right hlt0.le] at hslope
          linarith
        · rw [min_eq_right hgt0.le, max_eq_left hgt0.le] at hslope
          linarith
      have hξ_dist : |ξ - uStar 0| ≤ R := by
        rw [abs_le]
        have hu0' := abs_le.mp hu0
        have hv0' := abs_le.mp hv0
        have hmin : uStar 0 - R ≤ ξ :=
          (le_min (by linarith [hu0'.1]) (by linarith [hv0'.1])).trans hξ.1.le
        have hmax : ξ ≤ uStar 0 + R :=
          hξ.2.le.trans (max_le (by linarith [hu0'.2]) (by linarith [hv0'.2]))
        exact ⟨by linarith, by linarith⟩
      rw [hdiff_eq, ← sub_mul, abs_mul]
      have hcoeff : 0 ≤ 2 * p.σ / p.b ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) p.hσ.le) (sq_nonneg p.b)
      calc |2 * p.σ * p.b ^ 2 * ξ / (p.b ^ 2 + ξ ^ 2) ^ 2 -
              2 * p.σ * p.b ^ 2 * uStar 0 / (p.b ^ 2 + uStar 0 ^ 2) ^ 2| * |u 0 - v 0|
          ≤ ((2 * p.σ / p.b ^ 2) * |ξ - uStar 0|) * |u 0 - v 0| :=
            mul_le_mul_of_nonneg_right
              (abs_hillSecretion_deriv_sub_le p ξ (uStar 0)) (abs_nonneg _)
        _ ≤ ((2 * p.σ / p.b ^ 2) * R) * ‖u - v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ_dist hcoeff) hdx0
              (abs_nonneg _) (mul_nonneg hcoeff hR)
        _ = (2 * p.σ / p.b ^ 2) * R * ‖u - v‖ := by ring
  have hnorm_sum : ‖nonlinearRemainder p uStar u - nonlinearRemainder p uStar v‖ ≤
      |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 0| +
        |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 1| := by
    have hsq : ‖nonlinearRemainder p uStar u - nonlinearRemainder p uStar v‖ ^ 2 ≤
        (|(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 0| +
          |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have ha0 : 0 ≤ |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v).ofLp 0| :=
        abs_nonneg _
      have ha1 : 0 ≤ |(nonlinearRemainder p uStar u - nonlinearRemainder p uStar v).ofLp 1| :=
        abs_nonneg _
      rw [← sq_abs ((nonlinearRemainder p uStar u - nonlinearRemainder p uStar v).ofLp 0),
        ← sq_abs ((nonlinearRemainder p uStar u - nonlinearRemainder p uStar v).ofLp 1)]
      nlinarith
    nlinarith [norm_nonneg (nonlinearRemainder p uStar u - nonlinearRemainder p uStar v),
      abs_nonneg ((nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 0),
      abs_nonneg ((nonlinearRemainder p uStar u - nonlinearRemainder p uStar v) 1)]
  linarith

/-- Quadratic upper bound for the Taylor remainder `nonlinearRemainder p uStar u`:
`‖F(u)‖ ≤ (2 * a + 2 * σ / b²) * ‖u - uStar‖²` for all `u : State`. -/
theorem norm_nonlinearRemainder_le (p : Params) (uStar u : State) :
    ‖nonlinearRemainder p uStar u‖ ≤
      (2 * p.a + 2 * p.σ / p.b ^ 2) * ‖u - uStar‖ ^ 2 := by
  have h := norm_nonlinearRemainder_sub_le p uStar (norm_nonneg (u - uStar))
    le_rfl (by rw [sub_self, norm_zero]; exact norm_nonneg _)
  rw [nonlinearRemainder_self, sub_zero] at h
  calc ‖nonlinearRemainder p uStar u‖
      ≤ (2 * p.a + 2 * p.σ / p.b ^ 2) * ‖u - uStar‖ * ‖u - uStar‖ := h
    _ = (2 * p.a + 2 * p.σ / p.b ^ 2) * ‖u - uStar‖ ^ 2 := by ring

/-- The Nemytskii reaction operator `f : SpaceY p.L → SpaceY p.L` induced pointwise by
`reactionG` and `reactionI` (Section 2 of the source paper). -/
noncomputable def reactionMap (p : Params) (u : SpaceY p.L) : SpaceY p.L :=
  WithLp.toLp 2
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ reactionG p (u.ofLp.1 x) (u.ofLp.2 x),
        continuous_const.sub ((continuous_const.mul u.ofLp.1.continuous).mul u.ofLp.2.continuous)⟩,
     BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ reactionI p (u.ofLp.1 x) (u.ofLp.2 x),
        ((continuous_const.mul (u.ofLp.1.continuous.pow 2)).div
          (continuous_const.add (u.ofLp.1.continuous.pow 2))
          (fun x ↦ (denom_hill_pos p (u.ofLp.1 x)).ne')).sub
          (continuous_const.mul u.ofLp.2.continuous)⟩)

@[simp] lemma reactionMap_apply_fst (p : Params) (u : SpaceY p.L) (x : Domain p.L) :
    WithLp.fst (reactionMap p u) x = p.gIn - p.a * WithLp.fst u x * WithLp.snd u x := rfl

@[simp] lemma reactionMap_apply_snd (p : Params) (u : SpaceY p.L) (x : Domain p.L) :
    WithLp.snd (reactionMap p u) x =
      hillSecretion p (WithLp.fst u x) - p.dI * WithLp.snd u x := rfl

/-- Explicit local Lipschitz constant for `reactionMap p` on the closed ball `closedBall 0 R`
in `SpaceY p.L`. -/
theorem reactionMap_lipschitzOn_closedBall (p : Params) {R : ℝ} (hR : 0 ≤ R) :
    ∀ u v : SpaceY p.L, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖reactionMap p u - reactionMap p v‖ ≤
        (2 * p.a * R + p.σ / p.b + p.dI) * ‖u - v‖ := by
  intro u v hu hv
  have h1 : ‖(reactionMap p u - reactionMap p v).ofLp.1‖ ≤ 2 * p.a * R * ‖u - v‖ := by
    rw [BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.ha.le) hR) (norm_nonneg _))]
    intro x
    have hdiff : (reactionMap p u - reactionMap p v).ofLp.1 x =
        -p.a * (u.ofLp.1 x - v.ofLp.1 x) * u.ofLp.2 x -
          p.a * v.ofLp.1 x * (u.ofLp.2 x - v.ofLp.2 x) := by
      change (p.gIn - p.a * u.ofLp.1 x * u.ofLp.2 x) -
        (p.gIn - p.a * v.ofLp.1 x * v.ofLp.2 x) = _
      ring
    rw [Real.norm_eq_abs, hdiff]
    have hu2 : |u.ofLp.2 x| ≤ R :=
      (BoundedContinuousFunction.norm_coe_le_norm u.ofLp.2 x).trans
        ((norm_spaceY_snd_le u).trans hu)
    have hv1 : |v.ofLp.1 x| ≤ R :=
      (BoundedContinuousFunction.norm_coe_le_norm v.ofLp.1 x).trans
        ((norm_spaceY_fst_le v).trans hv)
    have hdx1 : |u.ofLp.1 x - v.ofLp.1 x| ≤ ‖u - v‖ := by
      have := BoundedContinuousFunction.norm_coe_le_norm (u.ofLp.1 - v.ofLp.1) x
      exact this.trans (norm_spaceY_fst_le (u - v))
    have hdx2 : |u.ofLp.2 x - v.ofLp.2 x| ≤ ‖u - v‖ := by
      have := BoundedContinuousFunction.norm_coe_le_norm (u.ofLp.2 - v.ofLp.2) x
      exact this.trans (norm_spaceY_snd_le (u - v))
    calc |-p.a * (u.ofLp.1 x - v.ofLp.1 x) * u.ofLp.2 x -
            p.a * v.ofLp.1 x * (u.ofLp.2 x - v.ofLp.2 x)|
        ≤ |-p.a * (u.ofLp.1 x - v.ofLp.1 x) * u.ofLp.2 x| +
          |p.a * v.ofLp.1 x * (u.ofLp.2 x - v.ofLp.2 x)| :=
          abs_sub _ _
      _ = p.a * |u.ofLp.1 x - v.ofLp.1 x| * |u.ofLp.2 x| +
          p.a * |v.ofLp.1 x| * |u.ofLp.2 x - v.ofLp.2 x| := by
          simp only [abs_mul, abs_neg, abs_of_pos p.ha]
      _ ≤ p.a * ‖u - v‖ * R + p.a * R * ‖u - v‖ := by
          have ha_nn : 0 ≤ p.a := p.ha.le
          have t1 : p.a * |u.ofLp.1 x - v.ofLp.1 x| * |u.ofLp.2 x| ≤ p.a * ‖u - v‖ * R :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdx1 ha_nn) hu2 (abs_nonneg _)
              (mul_nonneg ha_nn (norm_nonneg _))
          have t2 : p.a * |v.ofLp.1 x| * |u.ofLp.2 x - v.ofLp.2 x| ≤ p.a * R * ‖u - v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv1 ha_nn) hdx2 (abs_nonneg _)
              (mul_nonneg ha_nn hR)
          linarith
      _ = 2 * p.a * R * ‖u - v‖ := by ring
  have h2 : ‖(reactionMap p u - reactionMap p v).ofLp.2‖ ≤ (p.σ / p.b + p.dI) * ‖u - v‖ := by
    rw [BoundedContinuousFunction.norm_le
      (mul_nonneg (add_nonneg (div_nonneg p.hσ.le p.hb.le) p.hdI.le) (norm_nonneg _))]
    intro x
    have hdiff : (reactionMap p u - reactionMap p v).ofLp.2 x =
        (hillSecretion p (u.ofLp.1 x) - hillSecretion p (v.ofLp.1 x)) -
          p.dI * (u.ofLp.2 x - v.ofLp.2 x) := by
      change (hillSecretion p (u.ofLp.1 x) - p.dI * u.ofLp.2 x) -
        (hillSecretion p (v.ofLp.1 x) - p.dI * v.ofLp.2 x) = _
      ring
    rw [Real.norm_eq_abs, hdiff]
    have hdx1 : |u.ofLp.1 x - v.ofLp.1 x| ≤ ‖u - v‖ := by
      have := BoundedContinuousFunction.norm_coe_le_norm (u.ofLp.1 - v.ofLp.1) x
      exact this.trans (norm_spaceY_fst_le (u - v))
    have hdx2 : |u.ofLp.2 x - v.ofLp.2 x| ≤ ‖u - v‖ := by
      have := BoundedContinuousFunction.norm_coe_le_norm (u.ofLp.2 - v.ofLp.2) x
      exact this.trans (norm_spaceY_snd_le (u - v))
    calc |(hillSecretion p (u.ofLp.1 x) - hillSecretion p (v.ofLp.1 x)) -
            p.dI * (u.ofLp.2 x - v.ofLp.2 x)|
        ≤ |hillSecretion p (u.ofLp.1 x) - hillSecretion p (v.ofLp.1 x)| +
          |p.dI * (u.ofLp.2 x - v.ofLp.2 x)| :=
          abs_sub _ _
      _ ≤ (p.σ / p.b) * |u.ofLp.1 x - v.ofLp.1 x| + p.dI * |u.ofLp.2 x - v.ofLp.2 x| := by
          rw [abs_mul, abs_of_pos p.hdI]
          linarith [abs_hillSecretion_sub_le p (u.ofLp.1 x) (v.ofLp.1 x)]
      _ ≤ (p.σ / p.b) * ‖u - v‖ + p.dI * ‖u - v‖ := by
          have hs : 0 ≤ p.σ / p.b := div_nonneg p.hσ.le p.hb.le
          nlinarith [p.hdI]
      _ = (p.σ / p.b + p.dI) * ‖u - v‖ := by ring
  have hnorm : ‖reactionMap p u - reactionMap p v‖ ≤
      ‖(reactionMap p u - reactionMap p v).ofLp.1‖ +
        ‖(reactionMap p u - reactionMap p v).ofLp.2‖ := by
    have hsq : ‖reactionMap p u - reactionMap p v‖ ^ 2 ≤
        (‖(reactionMap p u - reactionMap p v).ofLp.1‖ +
          ‖(reactionMap p u - reactionMap p v).ofLp.2‖) ^ 2 := by
      rw [norm_spaceY_sq]
      nlinarith [norm_nonneg (reactionMap p u - reactionMap p v).ofLp.1,
        norm_nonneg (reactionMap p u - reactionMap p v).ofLp.2]
    nlinarith [norm_nonneg (reactionMap p u - reactionMap p v),
      norm_nonneg (reactionMap p u - reactionMap p v).ofLp.1,
      norm_nonneg (reactionMap p u - reactionMap p v).ofLp.2]
  linarith

end Papers.arxiv_2406_00458
