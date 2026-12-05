/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v1), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Formulation, Quadratic Approximations, and Structural Assumptions

This module formalizes the convex constrained optimization problem, geometric projection
primitives, quadratic upper approximations, and standing assumptions (Assumptions 1–3) for the
Stochastic Moving Ball Approximation (SMBA) algorithm.

## Main declarations

- `constraintSet`, `feasibleSet`, `optVal`, `optSet`: constraint sublevel sets,
  the intersection feasible set `Y ∩ ⋂ ξ, {x | h x ξ ≤ 0}`, the optimal value, and the global
  minimizer set on `X`.
- `convex_feasibleSet`, `isClosed_feasibleSet`, `convex_optSet`: convexity and
  closedness of the feasible set and optimal set.
- `hilbertProj`: metric projection onto nonempty closed convex subsets of a real Hilbert
  space, with variational, firm Pythagorean, nonexpansive, continuity, measurability, and
  `Metric.infDist` APIs.
- `IsStrongSubgradOn`: Assumption 1 (`\eqref{as:strg_conv_fsmooth}`) with convexity, strong
  convexity, quadratic growth `\eqref{eq:QGsmooth}`, uniqueness of the minimizer when `μ > 0`, and
  closedness of the optimal set without differentiability.
- `quadApprox`, `quadBallCenter`, `quadBallRadius`, `quadBall`: quadratic upper
  approximation `q_g(y; x)` and its ball rewriting `(2 / L) q_g(y; x) = ‖y - c‖ ^ 2 - R`.
- `IsSmoothConstraint`: Assumption 2 (`\eqref{eq:smooth_hsmooth}`), proving the smooth descent
  lemma on convex `Y` and supporting-hyperplane inequalities for convex smooth constraints.
- `IsLinearRegular`: Assumption 3 (`\eqref{eq:lin_regsmooth}`), the stochastic linear
  regularity condition relating `dist(y, X) ^ 2` to `∫ (h(y, ξ))_+ ^ 2 dP`.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Sections 1–2:

- `\eqref{eq:probsmooth}`: `constraintSet`, `feasibleSet`, `optVal`, `optSet`.
- Section 2 quadratic model: `quadApprox`, `quadBallCenter`, `quadBallRadius`,
  `quadBall`, `two_div_mul_quadApprox`, `mem_quadBall_iff_norm_sq`,
  `quadBall_eq_closedBall`, `quadBall_eq_empty`.
- `\label{assumption1smooth}`, `\eqref{as:strg_conv_fsmooth}`, `\eqref{eq:QGsmooth}`:
  `IsStrongSubgradOn`, `IsStrongSubgradOn.strongConvexOn`,
  `IsStrongSubgradOn.quadGrowth`, `IsStrongSubgradOn.subsingleton_optSet`,
  `IsStrongSubgradOn.isClosed_optSet`.
- `\label{assumption2smooth}`, `\eqref{eq:smooth_hsmooth}`:
  `IsSmoothConstraint`, `IsSmoothConstraint.descent`,
  `IsSmoothConstraint.supportingHyperplane`.
- `\label{assumption3smooth}`, `\eqref{eq:lin_regsmooth}`: `IsLinearRegular`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Feasible set, optimal value, and optimal set -/

section ProblemSets

variable {E Ω : Type*}

/-- Individual constraint sublevel set `{x : E | h x ξ ≤ 0}` for constraint index `ξ`. -/
def constraintSet (h : E → Ω → ℝ) (ξ : Ω) : Set E :=
  {x : E | h x ξ ≤ 0}

/-- Definitional equality for `constraintSet`. -/
theorem constraintSet_def (h : E → Ω → ℝ) (ξ : Ω) :
    constraintSet h ξ = {x : E | h x ξ ≤ 0} :=
  rfl

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
theorem mem_constraintSet_iff {h : E → Ω → ℝ} {ξ : Ω} {x : E} :
    x ∈ constraintSet h ξ ↔ h x ξ ≤ 0 :=
  Iff.rfl

/-- Feasible set `Y ∩ ⋂ ξ, {x | h x ξ ≤ 0}` of the constrained optimization problem. -/
def feasibleSet (Y : Set E) (h : E → Ω → ℝ) : Set E :=
  Y ∩ ⋂ ξ : Ω, constraintSet h ξ

/-- Definitional equality for `feasibleSet`. -/
theorem feasibleSet_def (Y : Set E) (h : E → Ω → ℝ) :
    feasibleSet Y h = Y ∩ ⋂ ξ : Ω, constraintSet h ξ :=
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {Y : Set E} {h : E → Ω → ℝ} {x : E} :
    x ∈ feasibleSet Y h ↔ x ∈ Y ∧ ∀ ξ : Ω, h x ξ ≤ 0 := by
  simp [feasibleSet_def]

/-- The feasible set `feasibleSet Y h` is contained in the base set `Y`. -/
theorem feasibleSet_subset_left (Y : Set E) (h : E → Ω → ℝ) : feasibleSet Y h ⊆ Y :=
  inter_subset_left

/-- Every point of `feasibleSet Y h` satisfies `h x ξ ≤ 0` for all `ξ`. -/
theorem mem_constraint_nonpos_of_mem_feasibleSet {Y : Set E} {h : E → Ω → ℝ} {x : E}
    (hx : x ∈ feasibleSet Y h) (ξ : Ω) : h x ξ ≤ 0 :=
  (mem_feasibleSet_iff.mp hx).2 ξ

/-- Optimal value `sInf (f '' X)` of minimizing `f` over `X`. -/
def optVal (X : Set E) (f : E → ℝ) : ℝ :=
  sInf (f '' X)

/-- Definitional equality for `optVal`. -/
theorem optVal_def (X : Set E) (f : E → ℝ) : optVal X f = sInf (f '' X) :=
  rfl

/-- Any point `x ∈ X` bounds `optVal X f` from above when `f '' X` is bounded below. -/
theorem optVal_le_of_mem {X : Set E} {f : E → ℝ} (hBdd : BddBelow (f '' X)) {x : E}
    (hx : x ∈ X) : optVal X f ≤ f x :=
  csInf_le hBdd (mem_image_of_mem f hx)

/-- If every `x ∈ X` satisfies `a ≤ f x` and `X` is nonempty, then `a ≤ optVal X f`. -/
theorem le_optVal_of_forall_le {X : Set E} {f : E → ℝ} (hne : X.Nonempty) {a : ℝ}
    (hle : ∀ x ∈ X, a ≤ f x) : a ≤ optVal X f :=
  le_csInf (hne.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)

/-- Global optimal solution set `{x ∈ X | IsMinOn f X x}` for minimizing `f` over `X`. -/
def optSet (X : Set E) (f : E → ℝ) : Set E :=
  {x ∈ X | IsMinOn f X x}

/-- Definitional equality for `optSet`. -/
theorem optSet_def (X : Set E) (f : E → ℝ) : optSet X f = {x ∈ X | IsMinOn f X x} :=
  rfl

/-- Membership characterization for `optSet`. -/
@[simp, grind =]
theorem mem_optSet_iff {X : Set E} {f : E → ℝ} {x : E} :
    x ∈ optSet X f ↔ x ∈ X ∧ IsMinOn f X x :=
  Iff.rfl

/-- Every optimal point belongs to the feasible set `X`. -/
theorem optSet_subset (X : Set E) (f : E → ℝ) : optSet X f ⊆ X :=
  fun _ hx ↦ hx.1

/-- An optimal point attains the optimal value `optVal X f`. -/
theorem f_eq_optVal_of_mem_optSet {X : Set E} {f : E → ℝ} {x : E} (hx : x ∈ optSet X f) :
    f x = optVal X f := by
  have hBdd : BddBelow (f '' X) := ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 hy⟩
  exact le_antisymm (le_optVal_of_forall_le ⟨x, hx.1⟩ fun y hy ↦ hx.2 hy)
    (optVal_le_of_mem hBdd hx.1)

/-- When `optSet X f` is nonempty, `f '' X` is bounded below. -/
theorem bddBelow_image_of_optSet_nonempty {X : Set E} {f : E → ℝ}
    (hne : (optSet X f).Nonempty) : BddBelow (f '' X) := by
  rcases hne with ⟨xStar, hxStar⟩
  exact ⟨f xStar, by rintro _ ⟨y, hy, rfl⟩; exact hxStar.2 hy⟩

/-- Under `BddBelow (f '' X)`, `x ∈ optSet X f` iff `x ∈ X` and `f x = optVal X f`. -/
theorem mem_optSet_iff_optVal {X : Set E} {f : E → ℝ} (hBdd : BddBelow (f '' X)) {x : E} :
    x ∈ optSet X f ↔ x ∈ X ∧ f x = optVal X f := by
  refine ⟨fun hx ↦ ⟨hx.1, f_eq_optVal_of_mem_optSet hx⟩, fun ⟨hx, hfx⟩ ↦ ⟨hx, ?_⟩⟩
  intro y hy
  simpa [hfx] using optVal_le_of_mem hBdd hy

/-- When `optSet X f` is nonempty, `optVal X f ≤ f x` for all `x ∈ X`. -/
theorem optVal_le_of_optSet_nonempty {X : Set E} {f : E → ℝ}
    (hne : (optSet X f).Nonempty) {x : E} (hx : x ∈ X) : optVal X f ≤ f x :=
  optVal_le_of_mem (bddBelow_image_of_optSet_nonempty hne) hx

end ProblemSets

section SetProperties

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of the feasible set `feasibleSet Y h` when `Y` is convex and each `h(·, ξ)` is
convex on `Y`. -/
theorem convex_feasibleSet {Y : Set E} {h : E → Ω → ℝ} (hY : Convex ℝ Y)
    (hh : ∀ ξ : Ω, ConvexOn ℝ Y (fun x ↦ h x ξ)) : Convex ℝ (feasibleSet Y h) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  refine ⟨hY hx.1 hy.1 ha hb hab, fun ξ ↦ ?_⟩
  have hconv := (hh ξ).2 hx.1 hy.1 ha hb hab
  have hle : a * h x ξ + b * h y ξ ≤ 0 := by nlinarith [hx.2 ξ, hy.2 ξ]
  exact hconv.trans hle

omit [NormedSpace ℝ E] in
/-- Closedness of the feasible set `feasibleSet Y h` when `Y` is closed and each `h(·, ξ)` is
continuous on `Y`. -/
theorem isClosed_feasibleSet {Y : Set E} {h : E → Ω → ℝ} (hY : IsClosed Y)
    (hh : ∀ ξ : Ω, ContinuousOn (fun x ↦ h x ξ) Y) : IsClosed (feasibleSet Y h) := by
  by_cases hΩ : Nonempty Ω
  · have hstep : ∀ ξ : Ω, IsClosed (Y ∩ constraintSet h ξ) := fun ξ ↦
      (hh ξ).preimage_isClosed_of_isClosed hY isClosed_Iic
    have heq' : feasibleSet Y h = ⋂ ξ : Ω, (Y ∩ constraintSet h ξ) := by
      ext x
      simp only [mem_feasibleSet_iff, mem_iInter, mem_inter_iff, mem_constraintSet_iff]
      obtain ⟨ξ₀⟩ := hΩ
      exact ⟨fun ⟨hxY, hxi⟩ ξ ↦ ⟨hxY, hxi ξ⟩, fun hxi ↦ ⟨(hxi ξ₀).1, fun ξ ↦ (hxi ξ).2⟩⟩
    rw [heq']
    exact isClosed_iInter hstep
  · rw [not_nonempty_iff] at hΩ
    have heq' : feasibleSet Y h = Y := by
      ext x
      simp [mem_feasibleSet_iff, IsEmpty.forall_iff]
    simpa [heq'] using hY

/-- Convexity of the optimal set `optSet X f` when `X` is convex and `f` is convex on `X`. -/
theorem convex_optSet {X : Set E} {f : E → ℝ} (hX : Convex ℝ X) (hf : ConvexOn ℝ X f) :
    Convex ℝ (optSet X f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  have hconv : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa only [smul_eq_mul] using hf.2 hx.1 hy.1 ha hb hab
  have hbound : a * f x + b * f y ≤ (a + b) * f z := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hz) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hz) hb)
  rw [hab, one_mul] at hbound
  exact hconv.trans hbound

end SetProperties

/-! ### Hilbert metric projection onto closed convex sets -/

section HilbertProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Metric projection of `z : E` onto a nonempty closed convex subset `K` of a real Hilbert
space `E`. -/
def hilbertProj (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (z : E) : E :=
  GameTheory.hilbertProjection K hne hcl.isComplete hconv z

/-- Definitional equality for `hilbertProj`. -/
theorem hilbertProj_def (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (z : E) :
    hilbertProj K hne hcl hconv z =
      GameTheory.hilbertProjection K hne hcl.isComplete hconv z :=
  rfl

/-- The Hilbert metric projection always belongs to `K`. -/
theorem hilbertProj_mem (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (z : E) : hilbertProj K hne hcl hconv z ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcl.isComplete hconv z

/-- Obtuse-angle variational characterization of `hilbertProj`:
`⟪z - Π_K z, y - Π_K z⟫ ≤ 0` for all `y ∈ K`. -/
theorem inner_hilbertProj_le_zero {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E) {y : E} (hy : y ∈ K) :
    ⟪z - hilbertProj K hne hcl hconv z, y - hilbertProj K hne hcl hconv z⟫ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv z hy

/-- Unique variational characterization of `hilbertProj`. -/
theorem eq_hilbertProj_iff {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {z p : E} :
    p = hilbertProj K hne hcl hconv z ↔ p ∈ K ∧ ∀ y ∈ K, ⟪z - p, y - p⟫ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv

/-- Points in `K` are fixed by `hilbertProj`. -/
@[simp, grind =]
theorem hilbertProj_eq_self {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {z : E} (hz : z ∈ K) :
    hilbertProj K hne hcl hconv z = z :=
  GameTheory.hilbertProjection_eq_self hne hcl.isComplete hconv hz

/-- Idempotence of `hilbertProj`. -/
@[simp, grind =]
theorem hilbertProj_idem (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (z : E) :
    hilbertProj K hne hcl hconv (hilbertProj K hne hcl hconv z) =
      hilbertProj K hne hcl hconv z :=
  GameTheory.hilbertProjection_idem K hne hcl.isComplete hconv z

/-- Firm Pythagorean inequality for `hilbertProj`: for any `y ∈ K`,
`‖Π_K z - y‖ ^ 2 + ‖z - Π_K z‖ ^ 2 ≤ ‖z - y‖ ^ 2`. -/
theorem norm_hilbertProj_sub_sq_add_sq_le {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E) {y : E} (hy : y ∈ K) :
    ‖hilbertProj K hne hcl hconv z - y‖ ^ 2 + ‖z - hilbertProj K hne hcl hconv z‖ ^ 2 ≤
      ‖z - y‖ ^ 2 := by
  set p := hilbertProj K hne hcl hconv z
  have hexp : ‖z - y‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, p - y⟫ + ‖p - y‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (z - p) (p - y)
  have hvi : 0 ≤ ⟪z - p, p - y⟫ := by
    have hle := inner_hilbertProj_le_zero hne hcl hconv z hy
    rw [show y - p = -(p - y) by abel, inner_neg_right] at hle
    linarith
  linarith

/-- Squared distance minimization for `hilbertProj`:
`‖z - Π_K z‖ ^ 2 ≤ ‖z - y‖ ^ 2` for all `y ∈ K`. -/
theorem norm_sub_hilbertProj_sq_le {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E) {y : E} (hy : y ∈ K) :
    ‖z - hilbertProj K hne hcl hconv z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  linarith [norm_hilbertProj_sub_sq_add_sq_le hne hcl hconv z hy,
    sq_nonneg ‖hilbertProj K hne hcl hconv z - y‖]

/-- Distance minimization for `hilbertProj`:
`‖z - Π_K z‖ ≤ ‖z - y‖` for all `y ∈ K`. -/
theorem norm_sub_hilbertProj_le_norm_sub {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E) {y : E} (hy : y ∈ K) :
    ‖z - hilbertProj K hne hcl hconv z‖ ≤ ‖z - y‖ := by
  have hsq := norm_sub_hilbertProj_sq_le hne hcl hconv z hy
  by_contra! hlt
  nlinarith [norm_nonneg (z - hilbertProj K hne hcl hconv z), norm_nonneg (z - y)]

/-- `1`-Lipschitz continuity of `hilbertProj`. -/
theorem lipschitzWith_one_hilbertProj (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) : LipschitzWith 1 (hilbertProj K hne hcl hconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection K hne hcl.isComplete hconv

/-- Nonexpansiveness of `hilbertProj`: `‖Π_K x - Π_K y‖ ≤ ‖x - y‖`. -/
theorem norm_hilbertProj_sub_hilbertProj_le (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (x y : E) :
    ‖hilbertProj K hne hcl hconv x - hilbertProj K hne hcl hconv y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using
    (lipschitzWith_one_hilbertProj K hne hcl hconv).dist_le_mul x y

/-- Squared nonexpansiveness of `hilbertProj`: `‖Π_K x - Π_K y‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_hilbertProj_sub_hilbertProj_sq_le (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (x y : E) :
    ‖hilbertProj K hne hcl hconv x - hilbertProj K hne hcl hconv y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hle := norm_hilbertProj_sub_hilbertProj_le K hne hcl hconv x y
  exact sq_le_sq' (by linarith [norm_nonneg (hilbertProj K hne hcl hconv x -
    hilbertProj K hne hcl hconv y), norm_nonneg (x - y)]) hle

/-- Continuity of `hilbertProj`. -/
theorem continuous_hilbertProj (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) : Continuous (hilbertProj K hne hcl hconv) :=
  GameTheory.continuous_hilbertProjection K hne hcl.isComplete hconv

/-- Borel measurability of `hilbertProj`. -/
theorem measurable_hilbertProj [MeasurableSpace E] [BorelSpace E] (K : Set E) (hne : K.Nonempty)
    (hcl : IsClosed K) (hconv : Convex ℝ K) : Measurable (hilbertProj K hne hcl hconv) :=
  (continuous_hilbertProj K hne hcl hconv).measurable

/-- The norm `‖z - Π_K z‖` equals `Metric.infDist z K`. -/
theorem norm_sub_hilbertProj_eq_infDist (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E) :
    ‖z - hilbertProj K hne hcl hconv z‖ = Metric.infDist z K := by
  rw [hilbertProj_def, GameTheory.norm_sub_hilbertProjection_eq_iInf]
  simp only [Metric.infDist_eq_iInf, dist_eq_norm]

/-- Squared distance to `K` equals `‖z - Π_K z‖ ^ 2`. -/
theorem infDist_sq_eq_norm_sub_hilbertProj_sq (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : E) :
    Metric.infDist z K ^ 2 = ‖z - hilbertProj K hne hcl hconv z‖ ^ 2 := by
  rw [norm_sub_hilbertProj_eq_infDist]

end HilbertProjection

section Distance

variable {E : Type*} [PseudoMetricSpace E]

/-- Continuity of squared distance `z ↦ Metric.infDist z K ^ 2`. -/
theorem continuous_infDist_sq (K : Set E) : Continuous (fun z : E ↦ Metric.infDist z K ^ 2) :=
  (Metric.continuous_infDist_pt K).pow 2

/-- Borel measurability of squared distance `z ↦ Metric.infDist z K ^ 2`. -/
theorem measurable_infDist_sq [MeasurableSpace E] [BorelSpace E] (K : Set E) :
    Measurable (fun z : E ↦ Metric.infDist z K ^ 2) :=
  (continuous_infDist_sq K).measurable

end Distance

/-! ### Assumption 1: (Strong) convexity subgradient condition and quadratic growth -/

section Assumption1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong convexity subgradient condition: `0 ≤ μ` and `gf` satisfies
`f x + ⟪gf x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y` for all `x, y ∈ Y`. -/
def IsStrongSubgradOn (Y : Set E) (μ : ℝ) (f : E → ℝ) (gf : E → E) : Prop :=
  0 ≤ μ ∧ ∀ x ∈ Y, ∀ y ∈ Y, f x + ⟪gf x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- Definitional equality for `IsStrongSubgradOn`. -/
theorem isStrongSubgradOn_def (Y : Set E) (μ : ℝ) (f : E → ℝ) (gf : E → E) :
    IsStrongSubgradOn Y μ f gf =
      (0 ≤ μ ∧ ∀ x ∈ Y, ∀ y ∈ Y, f x + ⟪gf x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) :=
  rfl

/-- Logical equivalence unfolding `IsStrongSubgradOn`. -/
@[simp, grind =]
theorem isStrongSubgradOn_iff {Y : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E} :
    IsStrongSubgradOn Y μ f gf ↔
      0 ≤ μ ∧ ∀ x ∈ Y, ∀ y ∈ Y, f x + ⟪gf x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  Iff.rfl

namespace IsStrongSubgradOn

/-- Nonnegativity of the strong convexity parameter `μ`. -/
theorem nonneg {Y : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (h : IsStrongSubgradOn Y μ f gf) : 0 ≤ μ :=
  h.1

/-- Tangent paraboloid lower bound on `Y`. -/
theorem tangent_le {Y : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (h : IsStrongSubgradOn Y μ f gf) {x y : E} (hx : x ∈ Y) (hy : y ∈ Y) :
    f x + ⟪gf x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  h.2 x hx y hy

/-- Monotonicity of `IsStrongSubgradOn` in `0 ≤ μ' ≤ μ`. -/
theorem mono {Y : Set E} {μ μ' : ℝ} {f : E → ℝ} {gf : E → E}
    (h : IsStrongSubgradOn Y μ f gf) (hμ' : 0 ≤ μ') (hle : μ' ≤ μ) :
    IsStrongSubgradOn Y μ' f gf := by
  refine ⟨hμ', fun x hx y hy ↦ ?_⟩
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  nlinarith [h.tangent_le hx hy]

/-- Every `μ`-strong subgradient pair satisfies the convex (`μ = 0`) subgradient inequality. -/
theorem zero {Y : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (h : IsStrongSubgradOn Y μ f gf) : IsStrongSubgradOn Y 0 f gf :=
  h.mono le_rfl h.nonneg

/-- `IsStrongSubgradOn Y μ f gf` on a convex set `Y` implies `StrongConvexOn Y μ f` (without
assuming differentiability of `f`). -/
theorem strongConvexOn {Y : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (hY : Convex ℝ Y) (h : IsStrongSubgradOn Y μ f gf) : StrongConvexOn Y μ f := by
  refine ⟨hY, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ Y := hY hx hy ha hb hab
  have hxz : x - z = b • (x - y) := by
    have ha' : 1 - a = b := by linarith
    calc
      x - (a • x + b • y) = (1 - a) • x - b • y := by module
      _ = b • (x - y) := by rw [ha', smul_sub]
  have hyz : y - z = (-a) • (x - y) := by
    have hb' : 1 - b = a := by linarith
    calc
      y - (a • x + b • y) = -a • x + (1 - b) • y := by module
      _ = (-a) • (x - y) := by rw [hb']; module
  have hnxz : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hnyz : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
  have h1 := h.tangent_le hz hx
  have h2 := h.tangent_le hz hy
  rw [hnxz, hxz, real_inner_smul_right] at h1
  rw [hnyz, hyz, real_inner_smul_right] at h2
  have hmul1 : a * (f z + b * ⟪gf z, x - y⟫ + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) ≤ a * f x :=
    mul_le_mul_of_nonneg_left h1 ha
  have hmul2 : b * (f z + -a * ⟪gf z, x - y⟫ + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) ≤ b * f y :=
    mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  have hcomb : (a + b) * f z + a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) ≤ a * f x + b * f y := by
    linarith
  rw [hab, one_mul, mul_one] at hcomb
  linarith

/-- `IsStrongSubgradOn Y μ f gf` on a convex set `Y` implies `ConvexOn ℝ Y f`. -/
theorem convexOn {Y : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (hY : Convex ℝ Y) (h : IsStrongSubgradOn Y μ f gf) : ConvexOn ℝ Y f :=
  strongConvexOn_zero.mp (h.zero.strongConvexOn hY)

/-- Quadratic growth: if `X ⊆ Y` is convex and `xStar ∈ X` minimizes `f` on `X`, then
`μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar` for all `x ∈ X`. -/
theorem quadGrowth {Y X : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (hY : Convex ℝ Y) (hX : Convex ℝ X) (hXY : X ⊆ Y) (h : IsStrongSubgradOn Y μ f gf)
    {xStar : E} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) {x : E} (hx : x ∈ X) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have hsc : StrongConvexOn X μ f :=
    ⟨hX, fun u hu v hv a b ha hb hab ↦ (h.strongConvexOn hY).2 (hXY hu) (hXY hv) ha hb hab⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2) ≤ f x - f xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • xStar + t • x ∈ X := hX hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hconv := hsc.2 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_t : f xStar ≤ f ((1 - t) • xStar + t • x) := hmin hmem
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    have hmul : t * ((1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2)) ≤ t * (f x - f xStar) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (μ / 2 * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- When `μ > 0` and `X ⊆ Y` is convex, the optimal set `optSet X f` is a subsingleton. -/
theorem subsingleton_optSet {Y X : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (hY : Convex ℝ Y) (hX : Convex ℝ X) (hXY : X ⊆ Y) (h : IsStrongSubgradOn Y μ f gf)
    (hμ : 0 < μ) : (optSet X f).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  have hqg := h.quadGrowth hY hX hXY hx₁.1 hx₁.2 hx₂.1
  have heq : f x₂ = f x₁ := by
    rw [f_eq_optVal_of_mem_optSet hx₂, f_eq_optVal_of_mem_optSet hx₁]
  have hle : μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ 0 := by linarith
  have hμ2 : 0 < μ / 2 := half_pos hμ
  have hnorm0 : ‖x₂ - x₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hμ2
  have hnormeq : ‖x₂ - x₁‖ = 0 := by
    nlinarith [sq_nonneg ‖x₂ - x₁‖, norm_nonneg (x₂ - x₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnormeq)).symm

/-- Closedness of the optimal set `optSet X f` from `IsStrongSubgradOn Y μ f gf` alone (no
continuity assumption on `f`), whenever `X ⊆ Y` is closed and `f '' X` is bounded below. -/
theorem isClosed_optSet {Y X : Set E} {μ : ℝ} {f : E → ℝ} {gf : E → E}
    (hX : IsClosed X) (hXY : X ⊆ Y) (hBdd : BddBelow (f '' X))
    (h : IsStrongSubgradOn Y μ f gf) : IsClosed (optSet X f) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hyX : y ∈ X := hX.closure_subset (closure_mono (optSet_subset X f) hy)
  rw [mem_optSet_iff_optVal hBdd]
  refine ⟨hyX, le_antisymm ?_ (optVal_le_of_mem hBdd hyX)⟩
  have hbound : ∀ ε > 0, f y ≤ optVal X f + ε := by
    intro ε hε
    have hδ : 0 < ε / (‖gf y‖ + 1) := div_pos hε (by linarith [norm_nonneg (gf y)])
    rw [Metric.mem_closure_iff] at hy
    obtain ⟨z, hz, hyz⟩ := hy (ε / (‖gf y‖ + 1)) hδ
    have hzX : z ∈ X := hz.1
    have htan := h.tangent_le (hXY hyX) (hXY hzX)
    have hmu : 0 ≤ μ / 2 * ‖z - y‖ ^ 2 :=
      mul_nonneg (div_nonneg h.nonneg zero_le_two) (sq_nonneg _)
    have hcs : -⟪gf y, z - y⟫ ≤ ‖gf y‖ * ‖z - y‖ := by
      have h1 := real_inner_le_norm (-(gf y)) (z - y)
      simpa [inner_neg_left, norm_neg] using h1
    have hdist : ‖z - y‖ < ε / (‖gf y‖ + 1) := by
      simpa [dist_eq_norm, norm_sub_rev] using hyz
    have hmul : ‖gf y‖ * ‖z - y‖ ≤ ε := by
      have h1 : ‖gf y‖ * ‖z - y‖ ≤ ‖gf y‖ * (ε / (‖gf y‖ + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
      have h2 : ‖gf y‖ * (ε / (‖gf y‖ + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith [norm_nonneg (gf y)])]
        nlinarith [norm_nonneg (gf y)]
      exact h1.trans h2
    have hfz : f z = optVal X f := f_eq_optVal_of_mem_optSet hz
    linarith
  exact le_of_forall_pos_le_add hbound

end IsStrongSubgradOn

end Assumption1

/-! ### Quadratic upper approximation and moving balls -/

section QuadraticBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic upper approximation `q_g(y; x) = g x + ⟪gg x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
def quadApprox (g : E → ℝ) (gg : E → E) (L : ℝ) (x y : E) : ℝ :=
  g x + ⟪gg x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2

/-- Definitional equality for `quadApprox`. -/
theorem quadApprox_def (g : E → ℝ) (gg : E → E) (L : ℝ) (x y : E) :
    quadApprox g gg L x y = g x + ⟪gg x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  rfl

/-- Center `c_{x, g} = x - L⁻¹ • gg x` of the ball corresponding to `quadApprox`. -/
def quadBallCenter (gg : E → E) (L : ℝ) (x : E) : E :=
  x - L⁻¹ • gg x

/-- Definitional equality for `quadBallCenter`. -/
theorem quadBallCenter_def (gg : E → E) (L : ℝ) (x : E) :
    quadBallCenter gg L x = x - L⁻¹ • gg x :=
  rfl

/-- Squared-radius parameter `R_{x, g} = ‖gg x‖ ^ 2 / L ^ 2 - 2 * g x / L` of `quadApprox`. -/
def quadBallRadius (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) : ℝ :=
  ‖gg x‖ ^ 2 / L ^ 2 - 2 * g x / L

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `quadBallRadius`. -/
theorem quadBallRadius_def (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) :
    quadBallRadius g gg L x = ‖gg x‖ ^ 2 / L ^ 2 - 2 * g x / L :=
  rfl

/-- Sublevel ball `{y : E | quadApprox g gg L x y ≤ 0}` of the quadratic upper approximation. -/
def quadBall (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) : Set E :=
  {y : E | quadApprox g gg L x y ≤ 0}

/-- Definitional equality for `quadBall`. -/
theorem quadBall_def (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) :
    quadBall g gg L x = {y : E | quadApprox g gg L x y ≤ 0} :=
  rfl

/-- Membership characterization for `quadBall`. -/
@[simp, grind =]
theorem mem_quadBall_iff {g : E → ℝ} {gg : E → E} {L : ℝ} {x y : E} :
    y ∈ quadBall g gg L x ↔ quadApprox g gg L x y ≤ 0 :=
  Iff.rfl

/-- Exact algebraic rewriting `(2 / L) * q_g(y; x) = ‖y - c_{x, g}‖ ^ 2 - R_{x, g}`. -/
theorem two_div_mul_quadApprox {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : L ≠ 0) (x y : E) :
    (2 / L) * quadApprox g gg L x y =
      ‖y - quadBallCenter gg L x‖ ^ 2 - quadBallRadius g gg L x := by
  rw [quadApprox_def, quadBallCenter_def, quadBallRadius_def]
  have hsplit : y - (x - L⁻¹ • gg x) = (y - x) + L⁻¹ • gg x := by abel
  rw [hsplit, norm_add_sq_real, real_inner_smul_right, real_inner_comm (y - x) (gg x),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  field_simp
  ring

/-- Ball membership equivalence `y ∈ quadBall g gg L x ↔ ‖y - c_{x, g}‖ ^ 2 ≤ R_{x, g}` for
`0 < L`. -/
theorem mem_quadBall_iff_norm_sq {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) (x y : E) :
    y ∈ quadBall g gg L x ↔ ‖y - quadBallCenter gg L x‖ ^ 2 ≤ quadBallRadius g gg L x := by
  rw [mem_quadBall_iff]
  have hrew := two_div_mul_quadApprox (g := g) (gg := gg) hL.ne' x y
  have hpos : 0 < 2 / L := div_pos two_pos hL
  constructor
  · intro hle
    have hmul : (2 / L) * quadApprox g gg L x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hle
    linarith
  · intro hle
    have hmul : (2 / L) * quadApprox g gg L x y ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hpos

/-- When `0 ≤ R_{x, g}`, `quadBall` coincides with the closed ball centered at `quadBallCenter` of
radius `Real.sqrt (quadBallRadius g gg L x)`. -/
theorem quadBall_eq_closedBall {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hR : 0 ≤ quadBallRadius g gg L x) :
    quadBall g gg L x =
      Metric.closedBall (quadBallCenter gg L x) (Real.sqrt (quadBallRadius g gg L x)) := by
  ext y
  rw [mem_quadBall_iff_norm_sq hL, Metric.mem_closedBall, dist_eq_norm,
    ← Real.sqrt_le_sqrt_iff hR, Real.sqrt_sq (norm_nonneg _)]

/-- When `R_{x, g} < 0`, `quadBall` is empty. -/
theorem quadBall_eq_empty {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hR : quadBallRadius g gg L x < 0) : quadBall g gg L x = ∅ := by
  ext y
  rw [mem_quadBall_iff_norm_sq hL, mem_empty_iff_false, iff_false]
  linarith [sq_nonneg ‖y - quadBallCenter gg L x‖]

/-- Distance from `x` to the ball center `quadBallCenter gg L x` equals `‖gg x‖ / L` for
`0 < L`. -/
theorem norm_sub_quadBallCenter {gg : E → E} {L : ℝ} (hL : 0 < L) (x : E) :
    ‖x - quadBallCenter gg L x‖ = ‖gg x‖ / L := by
  rw [quadBallCenter_def, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    inv_mul_eq_div]

/-- Squared distance from `x` to `quadBallCenter gg L x` equals `‖gg x‖ ^ 2 / L ^ 2`. -/
theorem norm_sub_quadBallCenter_sq {gg : E → E} (L : ℝ) (x : E) :
    ‖x - quadBallCenter gg L x‖ ^ 2 = ‖gg x‖ ^ 2 / L ^ 2 := by
  rw [quadBallCenter_def, sub_sub_cancel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    div_eq_inv_mul]

/-- Closedness of `quadBall` for any `x` whenever `0 < L`. -/
theorem isClosed_quadBall {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) (x : E) :
    IsClosed (quadBall g gg L x) := by
  have heq : quadBall g gg L x = {y : E | ‖y - quadBallCenter gg L x‖ ^ 2 ≤
      quadBallRadius g gg L x} := by
    ext y
    exact mem_quadBall_iff_norm_sq hL x y
  rw [heq]
  exact isClosed_Iic.preimage ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)

/-- Convexity of `quadBall` for any `x` whenever `0 < L`. -/
theorem convex_quadBall {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) (x : E) :
    Convex ℝ (quadBall g gg L x) := by
  by_cases hR : 0 ≤ quadBallRadius g gg L x
  · rw [quadBall_eq_closedBall hL hR]
    exact convex_closedBall _ _
  · rw [quadBall_eq_empty hL (not_le.mp hR)]
    exact convex_empty

end QuadraticBall

/-! ### Assumption 2: Smoothness of functional constraints -/

section Assumption2

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth constraint condition: for every constraint index `ξ : Ω`, `L ξ > 0`, `h(·, ξ)` is
Fréchet differentiable at every `x ∈ Y` with gradient `gh x ξ`, and `gh(·, ξ)` is `L ξ`-Lipschitz
continuous on `Y`. -/
def IsSmoothConstraint (Y : Set E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) : Prop :=
  (∀ ξ : Ω, 0 < L ξ) ∧
    (∀ ξ : Ω, ∀ x ∈ Y, HasFDerivAt (fun z ↦ h z ξ) (innerSL ℝ (gh x ξ)) x) ∧
    ∀ ξ : Ω, ∀ x ∈ Y, ∀ y ∈ Y, ‖gh x ξ - gh y ξ‖ ≤ L ξ * ‖x - y‖

/-- Definitional equality for `IsSmoothConstraint`. -/
theorem isSmoothConstraint_def (Y : Set E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) :
    IsSmoothConstraint Y h gh L =
      ((∀ ξ : Ω, 0 < L ξ) ∧
        (∀ ξ : Ω, ∀ x ∈ Y, HasFDerivAt (fun z ↦ h z ξ) (innerSL ℝ (gh x ξ)) x) ∧
        ∀ ξ : Ω, ∀ x ∈ Y, ∀ y ∈ Y, ‖gh x ξ - gh y ξ‖ ≤ L ξ * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsSmoothConstraint`. -/
@[simp, grind =]
theorem isSmoothConstraint_iff {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} :
    IsSmoothConstraint Y h gh L ↔
      (∀ ξ : Ω, 0 < L ξ) ∧
        (∀ ξ : Ω, ∀ x ∈ Y, HasFDerivAt (fun z ↦ h z ξ) (innerSL ℝ (gh x ξ)) x) ∧
        ∀ ξ : Ω, ∀ x ∈ Y, ∀ y ∈ Y, ‖gh x ξ - gh y ξ‖ ≤ L ξ * ‖x - y‖ :=
  Iff.rfl

namespace IsSmoothConstraint

/-- Each constraint smoothness constant `L ξ` is strictly positive. -/
theorem pos_L {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (ξ : Ω) : 0 < L ξ :=
  hs.1 ξ

/-- Each constraint smoothness constant `L ξ` is nonnegative. -/
theorem nonneg_L {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (ξ : Ω) : 0 ≤ L ξ :=
  (hs.pos_L ξ).le

/-- Fréchet differentiability of `h(·, ξ)` at every `x ∈ Y`. -/
theorem hasFDerivAt {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (ξ : Ω) {x : E} (hx : x ∈ Y) :
    HasFDerivAt (fun z ↦ h z ξ) (innerSL ℝ (gh x ξ)) x :=
  hs.2.1 ξ x hx

/-- Lipschitz gradient bound `‖gh x ξ - gh y ξ‖ ≤ L ξ * ‖x - y‖` on `Y`. -/
theorem lipschitz_grad {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (ξ : Ω) {x y : E} (hx : x ∈ Y) (hy : y ∈ Y) :
    ‖gh x ξ - gh y ξ‖ ≤ L ξ * ‖x - y‖ :=
  hs.2.2 ξ x hx y hy

/-- Every `h(·, ξ)` is continuous on `Y` under `IsSmoothConstraint`. -/
theorem continuousOn {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (ξ : Ω) : ContinuousOn (fun z ↦ h z ξ) Y :=
  fun x hx ↦ (hs.hasFDerivAt ξ (x := x) hx).continuousAt.continuousWithinAt

/-- Smooth descent inequality: on convex `Y`,
`h y ξ ≤ h x ξ + ⟪gh x ξ, y - x⟫ + L ξ / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ Y`. -/
theorem descent {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hY : Convex ℝ Y) (hs : IsSmoothConstraint Y h gh L) (ξ : Ω) {x y : E}
    (hx : x ∈ Y) (hy : y ∈ Y) :
    h y ξ ≤ h x ξ + ⟪gh x ξ, y - x⟫ + L ξ / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := AffineMap.lineMap x y
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) Y := hY.mapsTo_lineMap hx hy
  let q : ℝ → ℝ := fun t ↦ h x ξ + t * ⟪gh x ξ, y - x⟫ + L ξ / 2 * ‖y - x‖ ^ 2 * t ^ 2
  let ψ : ℝ → ℝ := fun t ↦ q t - h (γ t) ξ
  have hq : ∀ t : ℝ, HasDerivAt q (⟪gh x ξ, y - x⟫ + L ξ * t * ‖y - x‖ ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ h x ξ + r * ⟪gh x ξ, y - x⟫)
        (1 * ⟪gh x ξ, y - x⟫) t :=
      ((hasDerivAt_id t).mul_const _).const_add (h x ξ)
    have h2 : HasDerivAt (fun r : ℝ ↦ L ξ / 2 * ‖y - x‖ ^ 2 * r ^ 2)
        (L ξ / 2 * ‖y - x‖ ^ 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (L ξ / 2 * ‖y - x‖ ^ 2)
    convert h1.add h2 using 1
    push_cast
    ring
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ h (γ r) ξ) (⟪gh (γ t) ξ, y - x⟫) t := fun t ht ↦ by
    have hc := HasFDerivAt.comp_hasDerivAt t (hs.hasFDerivAt ξ (hmaps ht))
      AffineMap.hasDerivAt_lineMap
    simpa [Function.comp_def, innerSL_apply_apply] using hc
  have hcont : ContinuousOn ψ (Icc (0 : ℝ) 1) := fun t ht ↦
    (hq t).continuousAt.continuousWithinAt.sub (hcomp t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ
        ((⟪gh x ξ, y - x⟫ - ⟪gh (γ t) ξ, y - x⟫) + L ξ * t * ‖y - x‖ ^ 2)
        (interior (Icc (0 : ℝ) 1)) t := by
    intro t ht
    have hsub := (hq t).sub (hcomp t (interior_subset ht))
    have heq : ⟪gh x ξ, y - x⟫ + L ξ * t * ‖y - x‖ ^ 2 - ⟪gh (γ t) ξ, y - x⟫ =
        (⟪gh x ξ, y - x⟫ - ⟪gh (γ t) ξ, y - x⟫) + L ξ * t * ‖y - x‖ ^ 2 := by ring
    rw [heq] at hsub
    exact hsub.hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      0 ≤ (⟪gh x ξ, y - x⟫ - ⟪gh (γ t) ξ, y - x⟫) + L ξ * t * ‖y - x‖ ^ 2 := by
    intro t ht
    rw [interior_Icc] at ht
    have hsub : γ t - x = t • (y - x) := by
      simp only [γ, AffineMap.lineMap_apply_module]
      module
    have hlip := hs.lipschitz_grad ξ hx (hmaps (Ioo_subset_Icc_self ht))
    have hnorm : ‖x - γ t‖ = t * ‖y - x‖ := by
      rw [norm_sub_rev, hsub, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [hnorm] at hlip
    have hcs : ⟪gh (γ t) ξ - gh x ξ, y - x⟫ ≤ L ξ * (t * ‖y - x‖) * ‖y - x‖ :=
      (real_inner_le_norm (gh (γ t) ξ - gh x ξ) (y - x)).trans <| by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))
    rw [inner_sub_left] at hcs
    linarith [sq ‖y - x‖]
  have hmono : MonotoneOn ψ (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont hderiv hnonneg
  have h01 : ψ 0 ≤ ψ 1 :=
    hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [ψ, q, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h01
  linarith

/-- First-order supporting-hyperplane inequality on `Y` for convex smooth constraints:
`h x ξ + ⟪gh x ξ, y - x⟫ ≤ h y ξ` for all `x, y ∈ Y`. -/
theorem supportingHyperplane {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ ξ : Ω, ConvexOn ℝ Y (fun z ↦ h z ξ))
    (ξ : Ω) {x y : E} (hx : x ∈ Y) (hy : y ∈ Y) :
    h x ξ + ⟪gh x ξ, y - x⟫ ≤ h y ξ := by
  have hsc : StrongConvexOn Y 0 (fun z ↦ h z ξ) := strongConvexOn_zero.mpr (hh ξ)
  have hle := hsc.add_add_le_of_hasFDerivWithinAt hx hy (hs.hasFDerivAt ξ hx).hasFDerivWithinAt
  simpa using hle

/-- Global `TauCeti.HasLipschitzGrad` with positive constants `L ξ` implies
`IsSmoothConstraint`. -/
theorem of_hasLipschitzGrad {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hpos : ∀ ξ : Ω, 0 < L ξ)
    (hlip : ∀ ξ : Ω, TauCeti.HasLipschitzGrad (L ξ) (fun z ↦ h z ξ) (fun z ↦ gh z ξ)) :
    IsSmoothConstraint Y h gh L :=
  ⟨hpos, fun ξ x _ ↦ (hlip ξ).hasFDerivAt x, fun ξ x _ y _ ↦ (hlip ξ).lipschitz x y⟩

end IsSmoothConstraint

end Assumption2

/-! ### Assumption 3: Stochastic linear regularity -/

section Assumption3

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]

/-- Stochastic linear regularity condition: there exists `c > 0` such that
`dist(y, X) ^ 2 ≤ c * ∫ ξ, (max (h y ξ) 0) ^ 2 ∂P` for all `y ∈ Y` (with `(max (h y ξ) 0) ^ 2`
integrable under `P` for every `y ∈ Y`). -/
def IsLinearRegular (Y X : Set E) (P : Measure Ω) (h : E → Ω → ℝ) (c : ℝ) : Prop :=
  0 < c ∧
    (∀ y ∈ Y, Integrable (fun ξ ↦ (max (h y ξ) 0) ^ 2) P) ∧
    ∀ y ∈ Y, Metric.infDist y X ^ 2 ≤ c * ∫ ξ, (max (h y ξ) 0) ^ 2 ∂P

/-- Definitional equality for `IsLinearRegular`. -/
theorem isLinearRegular_def (Y X : Set E) (P : Measure Ω) (h : E → Ω → ℝ) (c : ℝ) :
    IsLinearRegular Y X P h c =
      (0 < c ∧
        (∀ y ∈ Y, Integrable (fun ξ ↦ (max (h y ξ) 0) ^ 2) P) ∧
        ∀ y ∈ Y, Metric.infDist y X ^ 2 ≤ c * ∫ ξ, (max (h y ξ) 0) ^ 2 ∂P) :=
  rfl

/-- Logical equivalence unfolding `IsLinearRegular`. -/
@[simp, grind =]
theorem isLinearRegular_iff {Y X : Set E} {P : Measure Ω} {h : E → Ω → ℝ} {c : ℝ} :
    IsLinearRegular Y X P h c ↔
      0 < c ∧
        (∀ y ∈ Y, Integrable (fun ξ ↦ (max (h y ξ) 0) ^ 2) P) ∧
        ∀ y ∈ Y, Metric.infDist y X ^ 2 ≤ c * ∫ ξ, (max (h y ξ) 0) ^ 2 ∂P :=
  Iff.rfl

namespace IsLinearRegular

/-- Strict positivity of the linear regularity constant `c`. -/
theorem pos_c {Y X : Set E} {P : Measure Ω} {h : E → Ω → ℝ} {c : ℝ}
    (hr : IsLinearRegular Y X P h c) : 0 < c :=
  hr.1

/-- Integrability of `(max (h y ξ) 0) ^ 2` under `P` for every `y ∈ Y`. -/
theorem integrable {Y X : Set E} {P : Measure Ω} {h : E → Ω → ℝ} {c : ℝ}
    (hr : IsLinearRegular Y X P h c) {y : E} (hy : y ∈ Y) :
    Integrable (fun ξ ↦ (max (h y ξ) 0) ^ 2) P :=
  hr.2.1 y hy

/-- Linear regularity bound `Metric.infDist y X ^ 2 ≤ c * ∫ ξ, (max (h y ξ) 0) ^ 2 ∂P` for all
`y ∈ Y`. -/
theorem infDist_sq_le {Y X : Set E} {P : Measure Ω} {h : E → Ω → ℝ} {c : ℝ}
    (hr : IsLinearRegular Y X P h c) {y : E} (hy : y ∈ Y) :
    Metric.infDist y X ^ 2 ≤ c * ∫ ξ, (max (h y ξ) 0) ^ 2 ∂P :=
  hr.2.2 y hy

end IsLinearRegular

end Assumption3

end Papers.arxiv_2402_15016

end
