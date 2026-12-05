module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03989.SharedSparsityPenalty
public import PaperLib.Optimization.Control.VariationalDiscretization
public import PaperLib.Optimization.Minimax.ParametricEnvelope
public import Mathlib.Analysis.Convex.Strong

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reduced-Space Shared-Sparsity Optimization and Propositions 1–2

Formalization of the linear-quadratic reduced-space formulation, strong convexity, existence and
uniqueness of optimal controls, quantitative smoothing error bounds, and concrete interval box
witness from Sections 2.3 and 2.5 of Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train
solution to uncertain optimization problems with shared sparsity penalty* (`arXiv:2411.03989`,
`2025-09-17` staged revision), proved under standard Lean axioms.

## Main declarations

- **Reduced-space objectives and integral representations**: `reducedSparsityObjective`,
  `reducedHalfSparsityObjective`, `IsReducedSparsityMinimizer`, `IsReducedHalfSparsityMinimizer`,
  `two_mul_reducedTrackingCost_eq_integral`, `reducedSparsityObjective_eq_integral`, and
  `contLagrangian_lq_eq_reducedHalfSparsityObjective`.
- **Strong convexity and optimal-control existence/uniqueness**:
  `strongConvexOn_reducedTrackingCost`, `strongConvexOn_reducedHalfSparsityObjective`,
  `strongConvexOn_reducedSparsityObjective`, `existsUnique_reducedHalfSparsityMinimizer`,
  `existsUnique_reducedSparsityMinimizer`, `pdeControlToState`,
  `existsUnique_pdeReducedSparsityMinimizer`, `existsUnique_pdeReducedSparsityMinimizer_integral`,
  and `existsUnique_pdeSubspaceReducedSparsityMinimizer_integral`.
- **Quantitative smoothing convergence rate**: `norm_sq_halfMinimizer_sub_le`,
  `norm_sq_minimizer_sub_le`, `norm_sq_minimizer_sub_le_prop2`, `norm_minimizer_sub_le_sqrt`,
  `norm_sq_pdeMinimizer_sub_le`, `norm_sq_pdeSubspaceMinimizer_sub_le`, and
  `exists_reducedSparsity_interval_witness`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 421–443, 556–567 (`\eqref{eq:RP}`, `\eqref{eq:RP_lin}`): `reducedSparsityObjective`,
  `reducedHalfSparsityObjective`, `IsReducedSparsityMinimizer`, `IsReducedHalfSparsityMinimizer`,
  `two_mul_reducedTrackingCost_eq_integral`, `reducedSparsityObjective_eq_integral`,
  `contLagrangian_lq_eq_reducedHalfSparsityObjective`.
- `sparsity2.tex` lines 572–578 (Proposition 1): `strongConvexOn_reducedTrackingCost`,
  `strongConvexOn_reducedHalfSparsityObjective`, `strongConvexOn_reducedSparsityObjective`,
  `pdeControlToState`, `existsUnique_reducedHalfSparsityMinimizer`,
  `existsUnique_reducedSparsityMinimizer`, `existsUnique_pdeReducedSparsityMinimizer`,
  `existsUnique_pdeReducedSparsityMinimizer_integral`,
  `existsUnique_pdeSubspaceReducedSparsityMinimizer_integral`.
- `sparsity2.tex` lines 579–587 (Proposition 2): `norm_sq_halfMinimizer_sub_le`,
  `norm_sq_minimizer_sub_le`, `norm_sq_minimizer_sub_le_prop2`, `norm_minimizer_sub_le_sqrt`,
  `norm_sq_pdeMinimizer_sub_le`, `norm_sq_pdeSubspaceMinimizer_sub_le`,
  `exists_reducedSparsity_interval_witness`.

## Formalization Notes

None. For the unscaled objective `\eqref{eq:RP_lin}`, strong convexity has modulus `2 * α` and
yields the sharper bound `‖u_ε - u_0‖ ^ 2 ≤ (1 / 2) * ε * β * α⁻¹ * |D|`, hence in particular
`≤ ε * β * α⁻¹ * |D|`; for the `(1 / 2)`-scaled objective of Section 2.3, strong convexity has
modulus `α` and yields `‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * |D|` sharply.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03989

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Reduced-Space Objectives and Integral Equivalences -/

section ObjectivesAndIntegrals

/-- Unscaled reduced-space objective
`2 * OptimalControl.reducedTrackingCost S y₀ y_d α u + sharedSparsityPenalty μ_x μ_ξ β ε u`
for the affine control-to-state map `u ↦ y₀ + S u`. -/
def reducedSparsityObjective {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) : ℝ :=
  (2 : ℝ) * OptimalControl.reducedTrackingCost S y₀ y_d α u +
    sharedSparsityPenalty μ_x μ_ξ β ε u

lemma reducedSparsityObjective_def {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ) :
    reducedSparsityObjective S y₀ y_d α β ε = fun u ↦
      (2 : ℝ) * OptimalControl.reducedTrackingCost S y₀ y_d α u +
        sharedSparsityPenalty μ_x μ_ξ β ε u := by rfl

@[simp, grind =]
lemma reducedSparsityObjective_apply {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    reducedSparsityObjective S y₀ y_d α β ε u =
      (2 : ℝ) * OptimalControl.reducedTrackingCost S y₀ y_d α u +
        sharedSparsityPenalty μ_x μ_ξ β ε u := by rfl

/-- Half-scaled reduced-space objective
`OptimalControl.reducedTrackingCost S y₀ y_d α u + sharedSparsityPenalty μ_x μ_ξ β ε u`. -/
def reducedHalfSparsityObjective {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) : ℝ :=
  OptimalControl.reducedTrackingCost S y₀ y_d α u + sharedSparsityPenalty μ_x μ_ξ β ε u

lemma reducedHalfSparsityObjective_def {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ) :
    reducedHalfSparsityObjective S y₀ y_d α β ε = fun u ↦
      OptimalControl.reducedTrackingCost S y₀ y_d α u +
        sharedSparsityPenalty μ_x μ_ξ β ε u := by rfl

@[simp, grind =]
lemma reducedHalfSparsityObjective_apply {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    reducedHalfSparsityObjective S y₀ y_d α β ε u =
      OptimalControl.reducedTrackingCost S y₀ y_d α u +
        sharedSparsityPenalty μ_x μ_ξ β ε u := by rfl

/-- `u` is a minimizer of `reducedSparsityObjective S y₀ y_d α β ε` over `U_ad`. -/
def IsReducedSparsityMinimizer {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) : Prop :=
  u ∈ U_ad ∧ ∀ v ∈ U_ad,
    reducedSparsityObjective S y₀ y_d α β ε u ≤ reducedSparsityObjective S y₀ y_d α β ε v

lemma isReducedSparsityMinimizer_def {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    IsReducedSparsityMinimizer S y₀ y_d α β ε U_ad u = (u ∈ U_ad ∧ ∀ v ∈ U_ad,
      reducedSparsityObjective S y₀ y_d α β ε u ≤
        reducedSparsityObjective S y₀ y_d α β ε v) := by rfl

@[simp, grind =]
lemma isReducedSparsityMinimizer_iff {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    {S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y} {y₀ y_d : Y} {α β ε : ℝ}
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} {u : Lp ℝ 2 (μ_x.prod μ_ξ)} :
    IsReducedSparsityMinimizer S y₀ y_d α β ε U_ad u ↔ u ∈ U_ad ∧ ∀ v ∈ U_ad,
      reducedSparsityObjective S y₀ y_d α β ε u ≤
        reducedSparsityObjective S y₀ y_d α β ε v := by rfl

/-- `u` is a minimizer of `reducedHalfSparsityObjective S y₀ y_d α β ε` over `U_ad`. -/
def IsReducedHalfSparsityMinimizer {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) : Prop :=
  u ∈ U_ad ∧ ∀ v ∈ U_ad,
    reducedHalfSparsityObjective S y₀ y_d α β ε u ≤
      reducedHalfSparsityObjective S y₀ y_d α β ε v

lemma isReducedHalfSparsityMinimizer_def {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) (α β ε : ℝ)
    (U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    IsReducedHalfSparsityMinimizer S y₀ y_d α β ε U_ad u = (u ∈ U_ad ∧ ∀ v ∈ U_ad,
      reducedHalfSparsityObjective S y₀ y_d α β ε u ≤
        reducedHalfSparsityObjective S y₀ y_d α β ε v) := by rfl

@[simp, grind =]
lemma isReducedHalfSparsityMinimizer_iff {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    {S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y} {y₀ y_d : Y} {α β ε : ℝ}
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} {u : Lp ℝ 2 (μ_x.prod μ_ξ)} :
    IsReducedHalfSparsityMinimizer S y₀ y_d α β ε U_ad u ↔ u ∈ U_ad ∧ ∀ v ∈ U_ad,
      reducedHalfSparsityObjective S y₀ y_d α β ε u ≤
        reducedHalfSparsityObjective S y₀ y_d α β ε v := by rfl

private lemma lp_norm_sq_eq_integral_integral {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] (μ_x : Measure Ω_x) (μ_ξ : Measure Ω_ξ) [SFinite μ_x] [SFinite μ_ξ]
    (f : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    ‖f‖ ^ 2 = ∫ x, ∫ ξ, (f (x, ξ)) ^ 2 ∂μ_ξ ∂μ_x := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact integral_prod _ (Lp.memLp f).integrable_sq

/-- When `Y = Lp ℝ 2 (μ_x.prod μ_ξ)`, twice `OptimalControl.reducedTrackingCost` equals the
iterated spatial-stochastic integral of the quadratic tracking integrand. -/
theorem two_mul_reducedTrackingCost_eq_integral {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ} [SFinite μ_x] [SFinite μ_ξ]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ))
    (y₀ y_d : Lp ℝ 2 (μ_x.prod μ_ξ)) (α : ℝ) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    (2 : ℝ) * OptimalControl.reducedTrackingCost S y₀ y_d α u =
      ∫ x, ∫ ξ, ((y₀ + S u - y_d) (x, ξ) ^ 2 + α * (u (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x := by
  rw [OptimalControl.reducedTrackingCost_apply]
  have h1 : (2 : ℝ) * ((1 / 2 : ℝ) * ‖y₀ + S u - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2) =
      ‖y₀ + S u - y_d‖ ^ 2 + α * ‖u‖ ^ 2 := by ring
  rw [h1, lp_norm_sq_eq_integral_integral, lp_norm_sq_eq_integral_integral]
  have h_int_y := (Lp.memLp (y₀ + S u - y_d)).integrable_sq
  have h_int_u := (Lp.memLp u).integrable_sq.const_mul α
  have h_eq : α * ∫ x, ∫ ξ, (u (x, ξ)) ^ 2 ∂μ_ξ ∂μ_x =
      ∫ x, ∫ ξ, α * (u (x, ξ)) ^ 2 ∂μ_ξ ∂μ_x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul]
  rw [h_eq, ← integral_integral_add h_int_y h_int_u]

/-- Iterated integral expansion of `reducedSparsityObjective` when `Y = Lp ℝ 2 (μ_x.prod μ_ξ)`. -/
theorem reducedSparsityObjective_eq_integral {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ} [SFinite μ_x] [SFinite μ_ξ]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ))
    (y₀ y_d : Lp ℝ 2 (μ_x.prod μ_ξ)) (α β ε : ℝ) (u : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    reducedSparsityObjective S y₀ y_d α β ε u =
      (∫ x, ∫ ξ, ((y₀ + S u - y_d) (x, ξ) ^ 2 + α * (u (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
        sharedSparsityPenalty μ_x μ_ξ β ε u := by
  rw [reducedSparsityObjective_apply, two_mul_reducedTrackingCost_eq_integral]

/-- On the state solution `y = y₀ + S u`, the linear-quadratic continuous Lagrangian
`contLagrangian` equals `reducedHalfSparsityObjective` independently of `lam`. -/
theorem contLagrangian_lq_eq_reducedHalfSparsityObjective {Ω_x Ω_ξ : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ} [SFinite μ_x] [SFinite μ_ξ]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ))
    (y₀ y_d : Lp ℝ 2 (μ_x.prod μ_ξ))
    (c : Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ) → Lp ℝ 2 (μ_x.prod μ_ξ))
    (hc : ∀ u, c (y₀ + S u) u = 0) (α β ε : ℝ) (u lam : Lp ℝ 2 (μ_x.prod μ_ξ)) :
    contLagrangian μ_x μ_ξ
      (fun y ξ ↦ (1 / 2 : ℝ) * ∫ x, (y (x, ξ) - y_d (x, ξ)) ^ 2 ∂μ_x)
      (fun u' ξ ↦ (α / 2) * ∫ x, (u' (x, ξ)) ^ 2 ∂μ_x)
      c β ε (y₀ + S u) u lam =
      reducedHalfSparsityObjective S y₀ y_d α β ε u := by
  rw [contLagrangian_eq_sub_inner, hc u, inner_zero_right, sub_zero,
    reducedHalfSparsityObjective_apply, OptimalControl.reducedTrackingCost_apply]
  have hsq : ∀ f : Lp ℝ 2 (μ_x.prod μ_ξ),
      ∫ ξ, ∫ x, (f (x, ξ)) ^ 2 ∂μ_x ∂μ_ξ = ‖f‖ ^ 2 := fun f ↦ by
    rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact (integral_prod_symm _ (Lp.memLp f).integrable_sq).symm
  have hdiff_ae : (fun z : Ω_x × Ω_ξ ↦ ((y₀ + S u) z - y_d z) ^ 2) =ᵐ[μ_x.prod μ_ξ]
      fun z ↦ ((y₀ + S u - y_d) z) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (y₀ + S u) y_d] with z hz
    rw [hz, Pi.sub_apply]
  have hdiff_int : Integrable (fun z : Ω_x × Ω_ξ ↦ ((y₀ + S u) z - y_d z) ^ 2)
      (μ_x.prod μ_ξ) :=
    (Lp.memLp (y₀ + S u - y_d)).integrable_sq.congr hdiff_ae.symm
  have h1 : ∫ ξ, (1 / 2 : ℝ) * ∫ x, ((y₀ + S u) (x, ξ) - y_d (x, ξ)) ^ 2 ∂μ_x ∂μ_ξ =
      (1 / 2 : ℝ) * ‖y₀ + S u - y_d‖ ^ 2 := by
    rw [integral_const_mul, ← integral_prod_symm _ hdiff_int, integral_congr_ae hdiff_ae,
      integral_prod_symm _ (Lp.memLp (y₀ + S u - y_d)).integrable_sq, hsq]
  have h2 : ∫ ξ, (α / 2) * ∫ x, (u (x, ξ)) ^ 2 ∂μ_x ∂μ_ξ = (α / 2) * ‖u‖ ^ 2 := by
    rw [integral_const_mul, hsq]
  rw [h1, h2]

end ObjectivesAndIntegrals

/-! ### 2. Strong Convexity and Proposition 1 (Existence and Uniqueness) -/

section StrongConvexityAndExistence

private lemma convexOn_half_norm_affine_sq {U Y : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : U →L[ℝ] Y) (y₀ y_d : Y) {C : Set U} (hC : Convex ℝ C) :
    ConvexOn ℝ C (fun u ↦ (1 / 2 : ℝ) * ‖y₀ + S u - y_d‖ ^ 2) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set v : Y := y₀ + S x - y_d
  set w : Y := y₀ + S y - y_d
  have haff : y₀ + S (a • x + b • y) - y_d = a • v + b • w := by
    rw [map_add, map_smul, map_smul]
    have h1 : y₀ - y_d = (a + b) • (y₀ - y_d) := by rw [hab, one_smul]
    calc y₀ + (a • S x + b • S y) - y_d
        = (y₀ - y_d) + (a • S x + b • S y) := by abel
      _ = (a + b) • (y₀ - y_d) + (a • S x + b • S y) := by rw [← h1]
      _ = a • v + b • w := by
          dsimp only [v, w]
          rw [add_smul, smul_sub, smul_sub, smul_sub, smul_sub, smul_add, smul_add]
          abel
  have htri : ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := by
    calc ‖a • v + b • w‖
        ≤ ‖a • v‖ + ‖b • w‖ := norm_add_le _ _
      _ = a * ‖v‖ + b * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • v + b • w‖ ^ 2 ≤ (a * ‖v‖ + b * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * ‖v‖ + b * ‖w‖) ^ 2 ≤ a * ‖v‖ ^ 2 + b * ‖w‖ ^ 2 := by
    have hident : (a + b) * (a * ‖v‖ ^ 2 + b * ‖w‖ ^ 2) - (a * ‖v‖ + b * ‖w‖) ^ 2 =
        a * b * (‖v‖ - ‖w‖) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (‖v‖ - ‖w‖) ^ 2 := by positivity
    rw [hab, one_mul] at hident
    linarith
  have hcomb : ‖a • v + b • w‖ ^ 2 ≤ a * ‖v‖ ^ 2 + b * ‖w‖ ^ 2 := hsq1.trans hsq2
  rw [haff]
  linarith

/-- On any convex set `C` of an inner-product control space `U`,
`OptimalControl.reducedTrackingCost S y₀ y_d α` is `α`-strongly convex. -/
theorem strongConvexOn_reducedTrackingCost {U Y : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : U →L[ℝ] Y) (y₀ y_d : Y) {C : Set U} (hC : Convex ℝ C) (α : ℝ) :
    StrongConvexOn C α (OptimalControl.reducedTrackingCost S y₀ y_d α) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun u ↦ OptimalControl.reducedTrackingCost S y₀ y_d α u - α / (2 : ℝ) * ‖u‖ ^ 2) =
      fun u ↦ (1 / 2 : ℝ) * ‖y₀ + S u - y_d‖ ^ 2 := by
    ext u
    rw [OptimalControl.reducedTrackingCost_apply]
    ring
  rw [heq]
  exact convexOn_half_norm_affine_sq S y₀ y_d hC

/-- For `0 ≤ β`, `reducedHalfSparsityObjective S y₀ y_d α β ε` is `α`-strongly convex on any
convex subset `C`. -/
theorem strongConvexOn_reducedHalfSparsityObjective {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) {α β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    {C : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hC : Convex ℝ C) :
    StrongConvexOn C α (reducedHalfSparsityObjective S y₀ y_d α β ε) := by
  rw [strongConvexOn_iff_convex]
  have htrack := convexOn_half_norm_affine_sq S y₀ y_d hC
  have hpen := (convexOn_sharedSparsityPenalty μ_x μ_ξ hβ ε).subset (subset_univ C) hC
  refine (htrack.add hpen).congr fun u _ ↦ ?_
  simp only [Pi.add_apply, reducedHalfSparsityObjective_apply,
    OptimalControl.reducedTrackingCost_apply]
  ring

/-- For `0 ≤ β`, `reducedSparsityObjective S y₀ y_d α β ε` is `(2 * α)`-strongly convex on any
convex subset `C`. -/
theorem strongConvexOn_reducedSparsityObjective {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) {α β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    {C : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hC : Convex ℝ C) :
    StrongConvexOn C (2 * α) (reducedSparsityObjective S y₀ y_d α β ε) := by
  rw [strongConvexOn_iff_convex]
  have htrack := (convexOn_half_norm_affine_sq S y₀ y_d hC).smul (zero_le_two : (0 : ℝ) ≤ 2)
  have hpen := (convexOn_sharedSparsityPenalty μ_x μ_ξ hβ ε).subset (subset_univ C) hC
  refine (htrack.add hpen).congr fun u _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, reducedSparsityObjective_apply,
    OptimalControl.reducedTrackingCost_apply]
  ring

private lemma continuous_reducedTrackingCost {U Y : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : U →L[ℝ] Y) (y₀ y_d : Y) (α : ℝ) :
    Continuous (OptimalControl.reducedTrackingCost S y₀ y_d α) := by
  rw [OptimalControl.reducedTrackingCost_def]
  have h : (fun u ↦ OptimalControl.trackingCost y_d α (y₀ + S u) u) =
      fun u ↦ (1 / 2 : ℝ) * ‖y₀ + S u - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 := by
    ext u; exact OptimalControl.trackingCost_apply y_d α (y₀ + S u) u
  rw [h]
  fun_prop

/-- Existence and uniqueness of the optimal control for the half-scaled reduced shared-sparsity
objective `reducedHalfSparsityObjective` over any nonempty closed convex admissible set `U_ad`
when `0 < α` and `0 ≤ β`. -/
theorem existsUnique_reducedHalfSparsityMinimizer {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ε : ℝ) {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))}
    (hclosed : IsClosed U_ad) (hne : U_ad.Nonempty) (hconv : Convex ℝ U_ad) :
    ∃! u : Lp ℝ 2 (μ_x.prod μ_ξ),
      IsReducedHalfSparsityMinimizer S y₀ y_d α β ε U_ad u := by
  have hcont : Continuous (reducedHalfSparsityObjective S y₀ y_d α β ε) := by
    rw [reducedHalfSparsityObjective_def]
    exact (continuous_reducedTrackingCost S y₀ y_d α).add
      (continuous_sharedSparsityPenalty μ_x μ_ξ β ε)
  have hex := PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hclosed hne hα
    (strongConvexOn_reducedHalfSparsityObjective S y₀ y_d hβ ε hconv)
    hcont.continuousOn.lowerSemicontinuousOn
  simpa only [isReducedHalfSparsityMinimizer_iff, isMinOn_iff] using hex

/-- Existence and uniqueness of the optimal control for the unscaled reduced shared-sparsity
objective `reducedSparsityObjective` over any nonempty closed convex admissible set `U_ad`
when `0 < α` and `0 ≤ β`. -/
theorem existsUnique_reducedSparsityMinimizer {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ε : ℝ) {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))}
    (hclosed : IsClosed U_ad) (hne : U_ad.Nonempty) (hconv : Convex ℝ U_ad) :
    ∃! u : Lp ℝ 2 (μ_x.prod μ_ξ),
      IsReducedSparsityMinimizer S y₀ y_d α β ε U_ad u := by
  have hcont : Continuous (reducedSparsityObjective S y₀ y_d α β ε) := by
    rw [reducedSparsityObjective_def]
    exact (continuous_const.mul (continuous_reducedTrackingCost S y₀ y_d α)).add
      (continuous_sharedSparsityPenalty μ_x μ_ξ β ε)
  have h2α : 0 < 2 * α := by linarith
  have hex := PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hclosed hne h2α
    (strongConvexOn_reducedSparsityObjective S y₀ y_d hβ ε hconv)
    hcont.continuousOn.lowerSemicontinuousOn
  simpa only [isReducedSparsityMinimizer_iff, isMinOn_iff] using hex

/-- Affine PDE control-to-state map `u ↦ A⁻¹(B u + f)` associated with an invertible linear state
operator `A : Y ≃L[ℝ] Z`, control operator `B : U →L[ℝ] Z`, and right-hand side `f : Z`. -/
def pdeControlToState {U Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (f : Z) (u : U) : Y :=
  A.symm (B u + f)

lemma pdeControlToState_def {U Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (f : Z) :
    pdeControlToState A B f = fun u ↦ A.symm (B u + f) := by rfl

@[simp, grind =]
lemma pdeControlToState_apply {U Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (f : Z) (u : U) :
    pdeControlToState A B f u = A.symm (B u + f) := by rfl

/-- `pdeControlToState A B f u` is the unique solution `y : Y` to the linear constraint
`A y - B u - f = 0`, written in affine form `A⁻¹ f + (A⁻¹ ∘ B) u`. -/
theorem pdeControlToState_eq_affine {U Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (f : Z) (u : U) :
    pdeControlToState A B f u = A.symm f + (A.symm.toContinuousLinearMap.comp B) u ∧
      A (pdeControlToState A B f u) - B u - f = 0 := by
  rw [pdeControlToState_apply]
  refine ⟨by rw [map_add, ContinuousLinearMap.comp_apply, add_comm]; rfl, ?_⟩
  rw [A.apply_symm_apply]
  abel

/-- Existence and uniqueness of the optimal control for the PDE-constrained reduced shared-sparsity
problem with invertible state operator `A : Y ≃L[ℝ] Z`, control operator `B`, forcing `f`, and
target state `y_d`. -/
theorem existsUnique_pdeReducedSparsityMinimizer {Ω_x Ω_ξ Y Z : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y ≃L[ℝ] Z) (B : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Z) (f : Z) (y_d : Y)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ε : ℝ)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))}
    (hclosed : IsClosed U_ad) (hne : U_ad.Nonempty) (hconv : Convex ℝ U_ad) :
    ∃! u : Lp ℝ 2 (μ_x.prod μ_ξ),
      IsReducedSparsityMinimizer (A.symm.toContinuousLinearMap.comp B) (A.symm f)
        y_d α β ε U_ad u :=
  existsUnique_reducedSparsityMinimizer (A.symm.toContinuousLinearMap.comp B) (A.symm f) y_d
    hα hβ ε hclosed hne hconv

/-- Iterated-integral form of existence and uniqueness for the linear PDE-constrained reduced
shared-sparsity problem when the state space is `Lp ℝ 2 (μ_x.prod μ_ξ)`. -/
theorem existsUnique_pdeReducedSparsityMinimizer_integral {Ω_x Ω_ξ Z : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Lp ℝ 2 (μ_x.prod μ_ξ) ≃L[ℝ] Z)
    (B : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Z) (f : Z)
    (y_d : Lp ℝ 2 (μ_x.prod μ_ξ))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ε : ℝ)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))}
    (hclosed : IsClosed U_ad) (hne : U_ad.Nonempty) (hconv : Convex ℝ U_ad) :
    ∃! u : Lp ℝ 2 (μ_x.prod μ_ξ), u ∈ U_ad ∧ ∀ v ∈ U_ad,
      (∫ x, ∫ ξ, ((A.symm (B u + f) - y_d) (x, ξ) ^ 2 + α * (u (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
          sharedSparsityPenalty μ_x μ_ξ β ε u ≤
        (∫ x, ∫ ξ, ((A.symm (B v + f) - y_d) (x, ξ) ^ 2 + α * (v (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
          sharedSparsityPenalty μ_x μ_ξ β ε v := by
  have hobj : ∀ w : Lp ℝ 2 (μ_x.prod μ_ξ),
      reducedSparsityObjective (A.symm.toContinuousLinearMap.comp B) (A.symm f) y_d α β ε w =
        (∫ x, ∫ ξ, ((A.symm (B w + f) - y_d) (x, ξ) ^ 2 + α * (w (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
          sharedSparsityPenalty μ_x μ_ξ β ε w := fun w ↦ by
    rw [reducedSparsityObjective_eq_integral]
    have hstate : A.symm f + (A.symm.toContinuousLinearMap.comp B) w = A.symm (B w + f) := by
      rw [map_add, ContinuousLinearMap.comp_apply, add_comm]
      rfl
    rw [hstate]
  simpa only [isReducedSparsityMinimizer_iff, hobj] using
    existsUnique_pdeReducedSparsityMinimizer A B f y_d hα hβ ε hclosed hne hconv

/-- Iterated-integral existence and uniqueness theorem for the reduced shared-sparsity problem on a
general normed state space `Y` continuously embedded into `Lp ℝ 2 (μ_x.prod μ_ξ)` via
`ι_Y : Y →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ)` with invertible linear state operator `A : Y ≃L[ℝ] Z`. -/
theorem existsUnique_pdeSubspaceReducedSparsityMinimizer_integral {Ω_x Ω_ξ Y Z : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : Y ≃L[ℝ] Z)
    (ι_Y : Y →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ)) (B : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Z) (f : Z)
    (y_d : Lp ℝ 2 (μ_x.prod μ_ξ)) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ε : ℝ)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))}
    (hclosed : IsClosed U_ad) (hne : U_ad.Nonempty) (hconv : Convex ℝ U_ad) :
    ∃! u : Lp ℝ 2 (μ_x.prod μ_ξ), u ∈ U_ad ∧ ∀ v ∈ U_ad,
      (∫ x, ∫ ξ, ((ι_Y (A.symm (B u + f)) - y_d) (x, ξ) ^ 2 + α * (u (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
          sharedSparsityPenalty μ_x μ_ξ β ε u ≤
        (∫ x, ∫ ξ, ((ι_Y (A.symm (B v + f)) - y_d) (x, ξ) ^ 2 + α * (v (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
          sharedSparsityPenalty μ_x μ_ξ β ε v := by
  let S := ι_Y.comp (A.symm.toContinuousLinearMap.comp B)
  have hobj (w : Lp ℝ 2 (μ_x.prod μ_ξ)) :
      reducedSparsityObjective S (ι_Y (A.symm f)) y_d α β ε w =
        (∫ x, ∫ ξ, ((ι_Y (A.symm (B w + f)) - y_d) (x, ξ) ^ 2 + α * (w (x, ξ)) ^ 2) ∂μ_ξ ∂μ_x) +
          sharedSparsityPenalty μ_x μ_ξ β ε w := by
    rw [reducedSparsityObjective_eq_integral]
    have hstate : ι_Y (A.symm f) + S w = ι_Y (A.symm (B w + f)) := by
      dsimp only [S]; rw [A.symm.map_add, ι_Y.map_add, add_comm]; rfl
    rw [hstate]
  simpa only [isReducedSparsityMinimizer_iff, hobj] using
    existsUnique_reducedSparsityMinimizer S (ι_Y (A.symm f)) y_d hα hβ ε hclosed hne hconv

end StrongConvexityAndExistence

/-! ### 3. Proposition 2 (Smoothing Error Bounds for Optimal Controls) -/

section SmoothingConvergence

/-- Quantitative smoothing error bound for the half-scaled reduced shared-sparsity objective:
`‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * μ_x.real Set.univ` when `0 < α`, `0 ≤ β`, and `0 ≤ ε`. -/
theorem norm_sq_halfMinimizer_sub_le {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hconv : Convex ℝ U_ad)
    {u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)}
    (hu_ε : IsReducedHalfSparsityMinimizer S y₀ y_d α β ε U_ad u_ε)
    (hu_0 : IsReducedHalfSparsityMinimizer S y₀ y_d α β 0 U_ad u_0) :
    ‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * μ_x.real Set.univ := by
  have h1 := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_reducedHalfSparsityObjective S y₀ y_d hβ 0 hconv)
    hu_0.1 (isMinOn_iff.mpr hu_0.2) hu_ε.1
  have h2 := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_reducedHalfSparsityObjective S y₀ y_d hβ ε hconv)
    hu_ε.1 (isMinOn_iff.mpr hu_ε.2) hu_0.1
  rw [norm_sub_rev u_0 u_ε] at h2
  simp only [reducedHalfSparsityObjective_apply] at h1 h2
  have hpen_ge := sharedSparsityPenalty_zero_le μ_x μ_ξ hβ ε u_ε
  have hpen_le := sharedSparsityPenalty_sub_zero_le μ_x μ_ξ hβ ε u_0
  rw [abs_of_nonneg hε] at hpen_le
  have hsum : α * ‖u_ε - u_0‖ ^ 2 ≤ ε * β * μ_x.real Set.univ := by linarith
  calc ‖u_ε - u_0‖ ^ 2
      = α⁻¹ * (α * ‖u_ε - u_0‖ ^ 2) := by rw [inv_mul_cancel_left₀ hα.ne']
    _ ≤ α⁻¹ * (ε * β * μ_x.real Set.univ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hα.le)
    _ = ε * β * α⁻¹ * μ_x.real Set.univ := by ring

/-- Sharp `(1 / 2)`-factor smoothing error bound for the unscaled reduced shared-sparsity
objective: `‖u_ε - u_0‖ ^ 2 ≤ (1 / 2) * ε * β * α⁻¹ * μ_x.real Set.univ`. -/
theorem norm_sq_minimizer_sub_le {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hconv : Convex ℝ U_ad)
    {u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)}
    (hu_ε : IsReducedSparsityMinimizer S y₀ y_d α β ε U_ad u_ε)
    (hu_0 : IsReducedSparsityMinimizer S y₀ y_d α β 0 U_ad u_0) :
    ‖u_ε - u_0‖ ^ 2 ≤ (1 / 2 : ℝ) * ε * β * α⁻¹ * μ_x.real Set.univ := by
  have h1 := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_reducedSparsityObjective S y₀ y_d hβ 0 hconv)
    hu_0.1 (isMinOn_iff.mpr hu_0.2) hu_ε.1
  have h2 := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_reducedSparsityObjective S y₀ y_d hβ ε hconv)
    hu_ε.1 (isMinOn_iff.mpr hu_ε.2) hu_0.1
  rw [norm_sub_rev u_0 u_ε] at h2
  simp only [reducedSparsityObjective_apply] at h1 h2
  have hpen_ge := sharedSparsityPenalty_zero_le μ_x μ_ξ hβ ε u_ε
  have hpen_le := sharedSparsityPenalty_sub_zero_le μ_x μ_ξ hβ ε u_0
  rw [abs_of_nonneg hε] at hpen_le
  have hsum : (2 * α) * ‖u_ε - u_0‖ ^ 2 ≤ ε * β * μ_x.real Set.univ := by linarith
  have h2α : (2 * α) ≠ 0 := mul_ne_zero two_ne_zero hα.ne'
  calc ‖u_ε - u_0‖ ^ 2
      = (2 * α)⁻¹ * ((2 * α) * ‖u_ε - u_0‖ ^ 2) := by rw [inv_mul_cancel_left₀ h2α]
    _ ≤ (2 * α)⁻¹ * (ε * β * μ_x.real Set.univ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 2 : ℝ) * ε * β * α⁻¹ * μ_x.real Set.univ := by
        rw [mul_inv]; ring

/-- Smoothing error bound for the unscaled reduced shared-sparsity objective:
`‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * μ_x.real Set.univ`. -/
theorem norm_sq_minimizer_sub_le_prop2 {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hconv : Convex ℝ U_ad)
    {u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)}
    (hu_ε : IsReducedSparsityMinimizer S y₀ y_d α β ε U_ad u_ε)
    (hu_0 : IsReducedSparsityMinimizer S y₀ y_d α β 0 U_ad u_0) :
    ‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * μ_x.real Set.univ := by
  have hsharp := norm_sq_minimizer_sub_le S y₀ y_d hα hβ hε hconv hu_ε hu_0
  have hnonneg : 0 ≤ ε * β * α⁻¹ * μ_x.real Set.univ := by positivity
  linarith

/-- Square-root decay rate `O(ε^{1/2})` of the control smoothing error:
`‖u_ε - u_0‖ ≤ √(ε * β * α⁻¹ * μ_x.real Set.univ)`. -/
theorem norm_minimizer_sub_le_sqrt {Ω_x Ω_ξ Y : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Y) (y₀ y_d : Y)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hconv : Convex ℝ U_ad)
    {u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)}
    (hu_ε : IsReducedSparsityMinimizer S y₀ y_d α β ε U_ad u_ε)
    (hu_0 : IsReducedSparsityMinimizer S y₀ y_d α β 0 U_ad u_0) :
    ‖u_ε - u_0‖ ≤ Real.sqrt (ε * β * α⁻¹ * μ_x.real Set.univ) :=
  Real.le_sqrt_of_sq_le (norm_sq_minimizer_sub_le_prop2 S y₀ y_d hα hβ hε hconv hu_ε hu_0)

/-- Smoothing error bound specialized to the PDE-constrained reduced shared-sparsity problem with
invertible state operator `A : Y ≃L[ℝ] Z`. -/
theorem norm_sq_pdeMinimizer_sub_le {Ω_x Ω_ξ Y Z : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y ≃L[ℝ] Z) (B : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Z) (f : Z) (y_d : Y)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hconv : Convex ℝ U_ad)
    {u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)}
    (hu_ε : IsReducedSparsityMinimizer (A.symm.toContinuousLinearMap.comp B) (A.symm f)
      y_d α β ε U_ad u_ε)
    (hu_0 : IsReducedSparsityMinimizer (A.symm.toContinuousLinearMap.comp B) (A.symm f)
      y_d α β 0 U_ad u_0) :
    ‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * μ_x.real Set.univ :=
  norm_sq_minimizer_sub_le_prop2 (A.symm.toContinuousLinearMap.comp B) (A.symm f) y_d
    hα hβ hε hconv hu_ε hu_0

/-- Quantitative smoothing error bound for the reduced shared-sparsity problem on a general
normed state space `Y` continuously embedded into `Lp ℝ 2 (μ_x.prod μ_ξ)` via
`ι_Y : Y →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ)` with invertible linear state operator `A : Y ≃L[ℝ] Z`. -/
theorem norm_sq_pdeSubspaceMinimizer_sub_le {Ω_x Ω_ξ Y Z : Type*} [MeasurableSpace Ω_x]
    [MeasurableSpace Ω_ξ] {μ_x : Measure Ω_x} {μ_ξ : Measure Ω_ξ}
    [IsFiniteMeasure μ_x] [SFinite μ_ξ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : Y ≃L[ℝ] Z)
    (ι_Y : Y →L[ℝ] Lp ℝ 2 (μ_x.prod μ_ξ)) (B : Lp ℝ 2 (μ_x.prod μ_ξ) →L[ℝ] Z) (f : Z)
    (y_d : Lp ℝ 2 (μ_x.prod μ_ξ)) {α β ε : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ))} (hconv : Convex ℝ U_ad)
    {u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)}
    (hu_ε : IsReducedSparsityMinimizer (ι_Y.comp (A.symm.toContinuousLinearMap.comp B))
      (ι_Y (A.symm f)) y_d α β ε U_ad u_ε)
    (hu_0 : IsReducedSparsityMinimizer (ι_Y.comp (A.symm.toContinuousLinearMap.comp B))
      (ι_Y (A.symm f)) y_d α β 0 U_ad u_0) :
    ‖u_ε - u_0‖ ^ 2 ≤ ε * β * α⁻¹ * μ_x.real Set.univ :=
  norm_sq_minimizer_sub_le_prop2 (ι_Y.comp (A.symm.toContinuousLinearMap.comp B))
    (ι_Y (A.symm f)) y_d hα hβ hε hconv hu_ε hu_0

end SmoothingConvergence

/-! ### 4. Concrete Interval Box Witness -/

section IntervalBoxWitness

private lemma isClosed_ae_box {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : ℝ) :
    IsClosed {u : Lp ℝ 2 μ | ∀ᵐ z ∂μ, a ≤ u z ∧ u z ≤ b} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem_all : ∀ᵐ z ∂μ, ∀ n : ℕ, a ≤ f (φ n) z ∧ f (φ n) z ≤ b :=
    ae_all_iff.mpr fun n ↦ hf (φ n)
  filter_upwards [hφ_ae, hmem_all] with z hz_lim hz_mem
  exact ⟨ge_of_tendsto' hz_lim fun n ↦ (hz_mem n).1,
    le_of_tendsto' hz_lim fun n ↦ (hz_mem n).2⟩

private lemma convex_ae_box {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : ℝ) :
    Convex ℝ {u : Lp ℝ 2 μ | ∀ᵐ z ∂μ, a ≤ u z ∧ u z ≤ b} := by
  intro u hu v hv t s ht hs hts
  filter_upwards [hu, hv, Lp.coeFn_add (t • u) (s • v), Lp.coeFn_smul t u, Lp.coeFn_smul s v]
    with z huz hvz hadd htu hsv
  have hval : (t • u + s • v) z = t * u z + s * v z := by
    rw [hadd, Pi.add_apply, htu, hsv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hval]
  exact ⟨by have ha1 : a = (t + s) * a := by rw [hts, one_mul]
            nlinarith [huz.1, hvz.1, mul_le_mul_of_nonneg_left huz.1 ht,
              mul_le_mul_of_nonneg_left hvz.1 hs],
         by have hb1 : b = (t + s) * b := by rw [hts, one_mul]
            nlinarith [huz.2, hvz.2, mul_le_mul_of_nonneg_left huz.2 ht,
              mul_le_mul_of_nonneg_left hvz.2 hs]⟩

private lemma norm_sq_const_toLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : μ.real Set.univ = 1) (c : ℝ) :
    ‖(memLp_const c (p := 2) (μ := μ)).toLp (fun _ : Ω ↦ c)‖ ^ 2 = c ^ 2 := by
  set kc : Lp ℝ 2 μ := (memLp_const c (p := 2) (μ := μ)).toLp (fun _ : Ω ↦ c)
  rw [← real_inner_self_eq_norm_sq kc, L2.inner_def]
  have hcong : ∫ z, ⟪kc z, kc z⟫_ℝ ∂μ = ∫ _ : Ω, c ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const c (p := 2) (μ := μ)).coeFn_toLp] with z hz
    rw [hz]
    simp [sq]
  rw [hcong, integral_const, hμ, one_smul]

/-- Concrete non-vacuity witness on the spatial domain `[0, 1]` equipped with Lebesgue measure and
the normalized uniform probability measure on `[-1, 1]`, with pointwise box constraints
`-1 ≤ u(x, ξ) ≤ 1`, nontrivial target `y_d ≠ 0`, and active unsmoothed minimizer `u_0 ≠ 0`
simultaneously inhabiting unique existence and the `O(ε)` squared-norm smoothing bound for every
`ε > 0`. -/
theorem exists_reducedSparsity_interval_witness {ε : ℝ} (hε : 0 < ε) :
    let μ_x : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let μ_ξ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
    let U_ad : Set (Lp ℝ 2 (μ_x.prod μ_ξ)) :=
      {u | ∀ᵐ z ∂(μ_x.prod μ_ξ), (-1 : ℝ) ≤ u z ∧ u z ≤ 1}
    IsProbabilityMeasure μ_x ∧ IsProbabilityMeasure μ_ξ ∧
      IsClosed U_ad ∧ U_ad.Nonempty ∧ Convex ℝ U_ad ∧
      ∃ (y_d u_ε u_0 : Lp ℝ 2 (μ_x.prod μ_ξ)), y_d ≠ 0 ∧ u_0 ≠ 0 ∧
        (∃! u, IsReducedSparsityMinimizer (ContinuousLinearMap.id ℝ _) 0 y_d 1 1 ε U_ad u) ∧
        IsReducedSparsityMinimizer (ContinuousLinearMap.id ℝ _) 0 y_d 1 1 ε U_ad u_ε ∧
        IsReducedSparsityMinimizer (ContinuousLinearMap.id ℝ _) 0 y_d 1 1 0 U_ad u_0 ∧
        ‖u_ε - u_0‖ ^ 2 ≤ ε := by
  intro μ_x μ_ξ U_ad
  have hμx_univ : μ_x Set.univ = 1 := by
    dsimp only [μ_x]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hμξ_univ : μ_ξ Set.univ = 1 := by
    dsimp only [μ_ξ]; rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = (2 : ℝ≥0∞) := by norm_num
    rw [h2, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob_x : IsProbabilityMeasure μ_x := ⟨hμx_univ⟩
  have hprob_ξ : IsProbabilityMeasure μ_ξ := ⟨hμξ_univ⟩
  have hμx_real : μ_x.real Set.univ = 1 := by rw [measureReal_def, hμx_univ, ENNReal.toReal_one]
  have hμξ_real : μ_ξ.real Set.univ = 1 := by rw [measureReal_def, hμξ_univ, ENNReal.toReal_one]
  have hμprod_real : (μ_x.prod μ_ξ).real Set.univ = 1 := by
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, hμx_univ, hμξ_univ,
      mul_one, ENNReal.toReal_one]
  have hclosed : IsClosed U_ad := isClosed_ae_box (μ_x.prod μ_ξ) (-1) 1
  have hconv : Convex ℝ U_ad := convex_ae_box (μ_x.prod μ_ξ) (-1) 1
  let hmem1 := memLp_const (1 : ℝ) (p := 2) (μ := μ_x.prod μ_ξ)
  let u_one : Lp ℝ 2 (μ_x.prod μ_ξ) := hmem1.toLp (fun _ ↦ 1)
  have hu_one_mem : u_one ∈ U_ad := by
    filter_upwards [hmem1.coeFn_toLp] with z hz; rw [hz]; exact ⟨by norm_num, le_rfl⟩
  have hne : U_ad.Nonempty := ⟨u_one, hu_one_mem⟩
  let hmem3 := memLp_const (3 : ℝ) (p := 2) (μ := μ_x.prod μ_ξ)
  let y_d : Lp ℝ 2 (μ_x.prod μ_ξ) := hmem3.toLp (fun _ ↦ 3)
  have hyd_norm : ‖y_d‖ ^ 2 = 9 := by
    dsimp only [y_d, hmem3]
    rw [norm_sq_const_toLp (μ_x.prod μ_ξ) hμprod_real 3]
    norm_num
  have hyd_ne : y_d ≠ 0 := by intro h0; rw [h0, norm_zero] at hyd_norm; norm_num at hyd_norm
  obtain ⟨u_ε, hu_ε, huniq_ε⟩ := existsUnique_reducedSparsityMinimizer
    (ContinuousLinearMap.id ℝ _) 0 y_d zero_lt_one zero_le_one ε hclosed hne hconv
  obtain ⟨u_0, hu_0, _⟩ := existsUnique_reducedSparsityMinimizer
    (ContinuousLinearMap.id ℝ _) 0 y_d zero_lt_one zero_le_one 0 hclosed hne hconv
  have hu0_ne : u_0 ≠ 0 := by
    intro hu0_zero
    have hle := hu_0.2 u_one hu_one_mem
    rw [hu0_zero] at hle
    have h_obj_zero : reducedSparsityObjective (ContinuousLinearMap.id ℝ _) 0 y_d 1 1 0 0 = 9 := by
      rw [reducedSparsityObjective_apply, OptimalControl.reducedTrackingCost_apply,
        sharedSparsityPenalty_zero_eps]
      have hpen0 : ∫ x, Real.sqrt (∫ ξ, ((0 : Lp ℝ 2 (μ_x.prod μ_ξ)) (x, ξ)) ^ 2 ∂μ_ξ) ∂μ_x =
          0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (μ_x.prod μ_ξ))] with x hx
        have hslice : ∫ ξ, ((0 : Lp ℝ 2 (μ_x.prod μ_ξ)) (x, ξ)) ^ 2 ∂μ_ξ = 0 := by
          refine integral_eq_zero_of_ae ?_; filter_upwards [hx] with ξ hξ; rw [hξ]; simp
        rw [hslice, Real.sqrt_zero]; rfl
      simp only [map_zero, add_zero, zero_sub, norm_neg, norm_zero, hpen0, mul_zero]
      linarith [hyd_norm]
    have h_diff_norm : ‖0 + (ContinuousLinearMap.id ℝ _) u_one - y_d‖ ^ 2 = 4 := by
      have hsub_eq : 0 + (ContinuousLinearMap.id ℝ _) u_one - y_d =
          (memLp_const (-2 : ℝ) (p := 2) (μ := μ_x.prod μ_ξ)).toLp (fun _ ↦ -2) := by
        rw [zero_add, ContinuousLinearMap.id_apply, Lp.ext_iff]
        filter_upwards [Lp.coeFn_sub u_one y_d, hmem1.coeFn_toLp, hmem3.coeFn_toLp,
          (memLp_const (-2 : ℝ) (p := 2) (μ := μ_x.prod μ_ξ)).coeFn_toLp] with z hsub h1 h3 hm2
        dsimp only [u_one, y_d] at hsub
        rw [hsub, Pi.sub_apply, h1, h3, hm2]; norm_num
      rw [hsub_eq, norm_sq_const_toLp (μ_x.prod μ_ξ) hμprod_real]; norm_num
    have hu1_norm : ‖u_one‖ ^ 2 = 1 := by
      simpa [u_one, hmem1] using norm_sq_const_toLp (μ_x.prod μ_ξ) hμprod_real 1
    have hpen1 : sharedSparsityPenalty μ_x μ_ξ 1 0 u_one = 1 := by
      rw [sharedSparsityPenalty_zero_eps, one_mul]
      have hcongr : ∫ x, Real.sqrt (∫ ξ, (u_one (x, ξ)) ^ 2 ∂μ_ξ) ∂μ_x = ∫ _ : ℝ, (1 : ℝ) ∂μ_x := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hmem1.coeFn_toLp] with x hx
        have hslice : ∫ ξ, (u_one (x, ξ)) ^ 2 ∂μ_ξ = ∫ _ : ℝ, (1 : ℝ) ∂μ_ξ := by
          refine integral_congr_ae ?_
          filter_upwards [hx] with ξ hξ; dsimp only [u_one]; rw [hξ, one_pow]
        rw [hslice, integral_const, hμξ_real, one_smul, Real.sqrt_one]
      rw [hcongr, integral_const, hμx_real, one_smul]
    have h_obj_one :
        reducedSparsityObjective (ContinuousLinearMap.id ℝ _) 0 y_d 1 1 0 u_one = 6 := by
      rw [reducedSparsityObjective_apply, OptimalControl.reducedTrackingCost_apply,
        h_diff_norm, hu1_norm, hpen1]
      norm_num
    linarith
  have herr := norm_sq_minimizer_sub_le_prop2 (ContinuousLinearMap.id ℝ _) 0 y_d
    zero_lt_one zero_le_one hε.le hconv hu_ε hu_0
  rw [hμx_real] at herr
  exact ⟨⟨hμx_univ⟩, ⟨hμξ_univ⟩, hclosed, hne, hconv, y_d, u_ε, u_0,
    hyd_ne, hu0_ne, ⟨u_ε, hu_ε, huniq_ε⟩, hu_ε, hu_0, by linarith⟩

end IntervalBoxWitness

end Papers.arxiv_2411_03989
