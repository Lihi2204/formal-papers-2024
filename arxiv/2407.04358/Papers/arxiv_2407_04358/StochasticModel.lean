/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Lin Xiao, "An Adaptive
   Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes", arXiv:2407.04358,
   https://arxiv.org/abs/2407.04358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2407_04358.PreliminaryLemmas

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Finite-Sum Optimization Model, Interpolation Gaps, and Trajectory API

Formalizes the finite-sum problem setup, interpolation and strong-convexity definitions, error
quantities (`Δ_int`, `Δ_pos`, `Δ_noise²`), stochastic NGN / annealed-NGN / SPS iterate processes,
and i.i.d. uniform index-sampling expectation and integrability infrastructure for Section 4 of
Antonio Orvieto and Lin Xiao, "An Adaptive Stochastic Gradient Method with Non-negative
Gauss-Newton Stepsizes" (`arXiv:2407.04358`).

## Main declarations

* `compInf`, `IsInterpolating`, `interpolationGap`, `positionGap`, `stochGradVar`,
  `stochGradNoiseSq`: finite-sum infima, interpolation predicate, and error quantities on
  canonical `TauCeti.finiteSumObj` and `TauCeti.finiteSumGrad` carriers.
* `strongConvexOn_univ_iff_first_order`, `strongConvexOn_zero_iff_convexOn`: first-order
  characterization of differentiable `μ`-strong convexity and convexity.
* `continuous_ngnStep`, `continuous_spsStep`: continuity of single-step NGN and SPS maps on any
  real inner product space (including across zero-loss and zero-gradient points).
* `stochStepIter`, `stochNgnStepsize`, `stochNgnIter`, `stochNgnAnnealedStepsize`,
  `stochNgnAnnealedIter`, `stochSpsIter`, `cesaroAvg`, `annealedWeight`, `annealedAvg`:
  stochastic optimization trajectories and ergodic / annealed averages.
* `IsUniformIndexSampling`, `uniformTrajectoryMeasure`, `isUniformIndexSampling_trajectory`,
  `isUniformIndexSampling_prod_trajectory`, `integral_step_avg_of_isUniformIndexSampling`:
  genuine probability-space i.i.d. uniform index sampling and step-wise conditional expectation
  reduction without separability restrictions on `H`.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358`):

* `\label{eq:erm}`, `\label{eq:NGN_app_dec}`:
  `hasLipschitzGrad_finiteSumObj_avg`, `stochNgnStepsize`, `stochNgnIter`,
  `stochNgnAnnealedStepsize`, `stochNgnAnnealedIter`, `stochNgnIter_fin1_eq_ngnIter`.
* Definition (Interpolation) and `\label{eq:errors}`: `compInf`, `IsInterpolating`,
  `interpolationGap`, `positionGap`, `forall_isMinOn_iff_interpolationGap_eq_zero`,
  `integral_uniformFinMeasure_sub_compInf`, `integral_uniformFinMeasure_compInf`.
* Definition: `strongConvexOn_univ_iff_first_order`,
  `strongConvexOn_zero_iff_convexOn`.
* Section 4.2.3 gradient-variance bound: `stochGradVar`, `stochGradNoiseSq`,
  `avg_norm_grad_sq_eq_add_stochGradVar`, `stochGradVar_le_stochGradNoiseSq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

section FiniteSumAndGaps

variable {H : Type*}

/-- Componentwise infimum `f_i^* := sInf (Set.range (f i))` for a finite-sum family
`f : Fin N → H → ℝ`. -/
def compInf {N : ℕ} (f : Fin N → H → ℝ) (i : Fin N) : ℝ :=
  sInf (Set.range (f i))

/-- Defining formula for `compInf`. -/
theorem compInf_def {N : ℕ} (f : Fin N → H → ℝ) (i : Fin N) :
    compInf f i = sInf (Set.range (f i)) := by rfl

/-- When `f i` is bounded below, `compInf f i ≤ f i x` for every `x : H`. -/
theorem compInf_le {N : ℕ} {f : Fin N → H → ℝ} {i : Fin N}
    (hbdd : BddBelow (Set.range (f i))) (x : H) :
    compInf f i ≤ f i x :=
  csInf_le hbdd (mem_range_self x)

/-- When `H` is nonempty and `f i` is everywhere non-negative, `0 ≤ compInf f i`. -/
theorem compInf_nonneg [Nonempty H] {N : ℕ} {f : Fin N → H → ℝ} {i : Fin N}
    (hf : ∀ x : H, 0 ≤ f i x) :
    0 ≤ compInf f i :=
  le_csInf (Set.range_nonempty (f i)) (by rintro _ ⟨x, rfl⟩; exact hf x)

/-- A finite-sum objective `f : Fin N → H → ℝ` satisfies **interpolation** if there exists a
common global minimizer `xStar : H` minimizing every component `f i` simultaneously. -/
def IsInterpolating {N : ℕ} (f : Fin N → H → ℝ) : Prop :=
  ∃ xStar : H, ∀ i : Fin N, IsMinOn (f i) univ xStar

/-- Unfolding characterization of `IsInterpolating`. -/
@[simp, grind =]
theorem isInterpolating_iff {N : ℕ} {f : Fin N → H → ℝ} :
    IsInterpolating f ↔ ∃ xStar : H, ∀ i : Fin N, IsMinOn (f i) univ xStar := by rfl

/-- Any simultaneous component minimizer `xStar` also globally minimizes
`TauCeti.finiteSumObj f`. -/
theorem isMinOn_finiteSumObj_of_forall_isMinOn {N : ℕ} {f : Fin N → H → ℝ} {xStar : H}
    (hmin : ∀ i : Fin N, IsMinOn (f i) univ xStar) :
    IsMinOn (TauCeti.finiteSumObj f) univ xStar := by
  rw [isMinOn_univ_iff]
  intro x
  rw [TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ isMinOn_univ_iff.1 (hmin i) x)
    (inv_nonneg.2 (Nat.cast_nonneg N))

/-- Interpolation gap `Δ_int(x^*) := N⁻¹ * ∑ i, (f_i(x^*) - f_i^*)`. -/
def interpolationGap {N : ℕ} (f : Fin N → H → ℝ) (xStar : H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (f i xStar - compInf f i)

/-- Defining formula for `interpolationGap`. -/
theorem interpolationGap_def {N : ℕ} (f : Fin N → H → ℝ) (xStar : H) :
    interpolationGap f xStar = (N : ℝ)⁻¹ * ∑ i : Fin N, (f i xStar - compInf f i) := by rfl

/-- Position gap `Δ_pos := N⁻¹ * ∑ i, f_i^*`. -/
def positionGap {N : ℕ} (f : Fin N → H → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, compInf f i

/-- Defining formula for `positionGap`. -/
theorem positionGap_def {N : ℕ} (f : Fin N → H → ℝ) :
    positionGap f = (N : ℝ)⁻¹ * ∑ i : Fin N, compInf f i := by rfl

/-- Expectation form of `interpolationGap` with respect to `ProbabilityTheory.uniformFinMeasure`. -/
theorem integral_uniformFinMeasure_sub_compInf {N : ℕ} (hN : 1 ≤ N) (f : Fin N → H → ℝ)
    (xStar : H) :
    ∫ i, (f i xStar - compInf f i) ∂(uniformFinMeasure N hN) = interpolationGap f xStar := by
  rw [integral_uniformFinMeasure, interpolationGap_def]

/-- Expectation form of `positionGap` with respect to `ProbabilityTheory.uniformFinMeasure`. -/
theorem integral_uniformFinMeasure_compInf {N : ℕ} (hN : 1 ≤ N) (f : Fin N → H → ℝ) :
    ∫ i, compInf f i ∂(uniformFinMeasure N hN) = positionGap f := by
  rw [integral_uniformFinMeasure, positionGap_def]

/-- Exact additive decomposition `Δ_int(x^*) + Δ_pos = f(x^*)`. -/
theorem interpolationGap_add_positionGap {N : ℕ} (f : Fin N → H → ℝ) (xStar : H) :
    interpolationGap f xStar + positionGap f = TauCeti.finiteSumObj f xStar := by
  rw [interpolationGap_def, positionGap_def, TauCeti.finiteSumObj_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ sub_add_cancel _ _

/-- Non-negativity of `interpolationGap` whenever every component `f i` is bounded below. -/
theorem interpolationGap_nonneg {N : ℕ} {f : Fin N → H → ℝ}
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i))) (xStar : H) :
    0 ≤ interpolationGap f xStar := by
  rw [interpolationGap_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (compInf_le (hbdd i) xStar))

/-- Non-negativity of `positionGap` whenever every component `f i` is non-negative. -/
theorem positionGap_nonneg [Nonempty H] {N : ℕ} {f : Fin N → H → ℝ}
    (hf : ∀ (i : Fin N) (x : H), 0 ≤ f i x) :
    0 ≤ positionGap f := by
  rw [positionGap_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ compInf_nonneg (hf i))

/-- For `N ≥ 1` and lower-bounded components `f i`, `xStar` simultaneously minimizes every `f i`
if and only if `interpolationGap f xStar = 0`. -/
theorem forall_isMinOn_iff_interpolationGap_eq_zero {N : ℕ} (hN : 1 ≤ N) {f : Fin N → H → ℝ}
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i))) (xStar : H) :
    (∀ i : Fin N, IsMinOn (f i) univ xStar) ↔ interpolationGap f xStar = 0 := by
  have : Nonempty H := ⟨xStar⟩
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  rw [interpolationGap_def, mul_eq_zero]
  simp only [inv_eq_zero, hN_ne, false_or]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ f i xStar - compInf f i :=
    fun i _ ↦ sub_nonneg.2 (compInf_le (hbdd i) xStar)
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  constructor
  · intro hmin i _
    have hle : f i xStar ≤ compInf f i :=
      le_csInf (Set.range_nonempty (f i))
        (by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 (hmin i) y)
    linarith [compInf_le (hbdd i) xStar]
  · intro hzero i
    rw [isMinOn_univ_iff]
    intro y
    have hi : f i xStar - compInf f i = 0 := hzero i (Finset.mem_univ i)
    linarith [compInf_le (hbdd i) y]

end FiniteSumAndGaps

section SmoothnessConvexityAndNoise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Average smoothness bound: if each `f i` has `L_i`-Lipschitz gradient `g i`, then
`TauCeti.finiteSumObj f` has `((N : ℝ)⁻¹ * ∑ i, L_i i)`-Lipschitz gradient
`TauCeti.finiteSumGrad g`. -/
theorem hasLipschitzGrad_finiteSumObj_avg {N : ℕ} {L_i : Fin N → ℝ}
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad ((N : ℝ)⁻¹ * ∑ i : Fin N, L_i i)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ (hsmooth i).nonneg), ?_, ?_⟩
  · intro x
    have hsum : HasFDerivAt (fun u ↦ ∑ i : Fin N, f i u)
        (∑ i : Fin N, innerSL ℝ (g i x)) x := by
      have hind : ∀ s : Finset (Fin N),
          HasFDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, innerSL ℝ (g i x)) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) x
        | insert a s ha ih =>
          simpa only [Finset.sum_insert ha] using ((hsmooth a).hasFDerivAt x).fun_add ih
      exact hind Finset.univ
    refine ((hsum.const_smul (N : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
    ext v
    simp [TauCeti.finiteSumGrad_def]
  · intro x y
    rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
    calc ‖∑ i : Fin N, (g i x - g i y)‖
        ≤ ∑ i : Fin N, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, L_i i * ‖x - y‖ :=
            Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y
      _ = (∑ i : Fin N, L_i i) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm

/-- **First-order characterization of differentiable `μ`-strong convexity** on `H`:
for any differentiable `f : H → ℝ` with gradient `g`, `StrongConvexOn univ μ f` holds if and only
if `∀ x y : H, f y + ⟪g y, x - y⟫ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f x`. -/
theorem strongConvexOn_univ_iff_first_order {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn univ μ f ↔
      ∀ x y : H, f y + ⟪g y, x - y⟫ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f x := by
  constructor
  · intro hsc x y
    exact hsc.add_inner_add_half_le_of_hasFDerivAt (hd y) x
  · intro hfo
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [smul_eq_mul]
    set z : H := a • x + b • y
    have hxz : x - z = b • (x - y) := by
      dsimp only [z]
      calc x - (a • x + b • y)
          = (1 : ℝ) • x - a • x - b • y := by rw [one_smul, sub_add_eq_sub_sub]
        _ = (1 - a) • x - b • y := by rw [sub_smul]
        _ = b • x - b • y := by rw [show 1 - a = b by linarith]
        _ = b • (x - y) := (smul_sub b x y).symm
    have hyz : y - z = -(a • (x - y)) := by
      dsimp only [z]
      calc y - (a • x + b • y)
          = (1 : ℝ) • y - b • y - a • x := by rw [one_smul]; abel
        _ = (1 - b) • y - a • x := by rw [sub_smul]
        _ = a • y - a • x := by rw [show 1 - b = a by linarith]
        _ = -(a • (x - y)) := by rw [smul_sub, neg_sub]
    have hmul_x := mul_le_mul_of_nonneg_left (hfo x z) ha
    have hmul_y := mul_le_mul_of_nonneg_left (hfo y z) hb
    have hin_cancel : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
      rw [hxz, hyz, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hnorm_comb :
        (μ / 2) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) = a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
      rw [hxz, hyz, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hb,
        Real.norm_of_nonneg ha, mul_pow, mul_pow]
      calc (μ / 2) * (a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2))
          = a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
        _ = a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hab, mul_one]
    have hf_comb : f z = a * f z + b * f z := by
      calc f z = (a + b) * f z := by rw [hab, one_mul]
        _ = a * f z + b * f z := add_mul a b (f z)
    linarith

/-- At `μ = 0`, `StrongConvexOn univ 0 f` coincides with `ConvexOn ℝ univ f`. -/
theorem strongConvexOn_zero_iff_convexOn {f : H → ℝ} :
    StrongConvexOn univ 0 f ↔ ConvexOn ℝ univ f :=
  strongConvexOn_zero

/-- Pointwise stochastic gradient variance `N⁻¹ * ∑ i, ‖∇f(x) - ∇f_i(x)‖^2`. -/
def stochGradVar {N : ℕ} (g : Fin N → H → H) (x : H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖TauCeti.finiteSumGrad g x - g i x‖ ^ 2

/-- Defining formula for `stochGradVar`. -/
theorem stochGradVar_def {N : ℕ} (g : Fin N → H → H) (x : H) :
    stochGradVar g x = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖TauCeti.finiteSumGrad g x - g i x‖ ^ 2 := by rfl

/-- Uniform stochastic gradient variance bound `Δ_noise² := sup_x stochGradVar g x`. -/
def stochGradNoiseSq {N : ℕ} (g : Fin N → H → H) : ℝ :=
  sSup (Set.range (stochGradVar g))

/-- Defining formula for `stochGradNoiseSq`. -/
theorem stochGradNoiseSq_def {N : ℕ} (g : Fin N → H → H) :
    stochGradNoiseSq g = sSup (Set.range (stochGradVar g)) := by rfl

/-- Non-negativity of `stochGradVar g x`. -/
theorem stochGradVar_nonneg {N : ℕ} (g : Fin N → H → H) (x : H) :
    0 ≤ stochGradVar g x := by
  rw [stochGradVar_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Under `BddAbove (Set.range (stochGradVar g))`, `stochGradVar g x ≤ stochGradNoiseSq g`. -/
theorem stochGradVar_le_stochGradNoiseSq {N : ℕ} {g : Fin N → H → H}
    (hbdd : BddAbove (Set.range (stochGradVar g))) (x : H) :
    stochGradVar g x ≤ stochGradNoiseSq g :=
  le_csSup hbdd (mem_range_self x)

/-- Non-negativity of `stochGradNoiseSq g` when `stochGradVar g` is bounded above. -/
theorem stochGradNoiseSq_nonneg {N : ℕ} {g : Fin N → H → H}
    (hbdd : BddAbove (Set.range (stochGradVar g))) :
    0 ≤ stochGradNoiseSq g :=
  (stochGradVar_nonneg g 0).trans (stochGradVar_le_stochGradNoiseSq hbdd 0)

/-- Expectation form of `stochGradVar` under `ProbabilityTheory.uniformFinMeasure`. -/
theorem integral_uniformFinMeasure_stochGradVar {N : ℕ} (hN : 1 ≤ N) (g : Fin N → H → H)
    (x : H) :
    ∫ i, ‖TauCeti.finiteSumGrad g x - g i x‖ ^ 2 ∂(uniformFinMeasure N hN) =
      stochGradVar g x := by
  rw [integral_uniformFinMeasure, stochGradVar_def]

/-- Exact bias-variance identity for finite-sum gradients (`N ≥ 1`):
`N⁻¹ * ∑ i, ‖g i x‖^2 = ‖∇f(x)‖^2 + stochGradVar g x`. -/
theorem avg_norm_grad_sq_eq_add_stochGradVar {N : ℕ} (hN : 1 ≤ N) (g : Fin N → H → H) (x : H) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i x‖ ^ 2 =
      ‖TauCeti.finiteSumGrad g x‖ ^ 2 + stochGradVar g x := by
  set gf := TauCeti.finiteSumGrad g x
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hsum_g : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gf, g i x⟫ = ‖gf‖ ^ 2 := by
    rw [← inner_sum, ← real_inner_smul_right, ← TauCeti.finiteSumGrad_def,
      real_inner_self_eq_norm_sq]
  have hexp : ∑ i : Fin N, ‖gf - g i x‖ ^ 2 =
      (N : ℝ) * ‖gf‖ ^ 2 - 2 * (∑ i : Fin N, ⟪gf, g i x⟫) + ∑ i : Fin N, ‖g i x‖ ^ 2 := by
    have hterm : ∀ i : Fin N, ‖gf - g i x‖ ^ 2 =
        ‖gf‖ ^ 2 - 2 * ⟪gf, g i x⟫ + ‖g i x‖ ^ 2 := fun i ↦ norm_sub_sq_real gf (g i x)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [stochGradVar_def, show TauCeti.finiteSumGrad g x = gf from rfl, hexp, mul_add, mul_sub,
    inv_mul_cancel_left₀ hN_ne]
  linarith [hsum_g]

end SmoothnessConvexityAndNoise

section StepContinuityAndMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuity of `x ↦ ngnStep σ f g x` for any `σ ≥ 0` and non-negative `L`-smooth `(f, g)`
(including across zeros of `f`, where `g` vanishes). -/
theorem continuous_ngnStep {L σ : ℝ} (hσ : 0 ≤ σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) :
    Continuous (ngnStep σ f g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases (hf_nonneg x₀).eq_or_lt with hfx0 | hfx_pos
  · have hgx0 : g x₀ = 0 := grad_eq_zero_of_obj_eq_zero hsmooth hf_nonneg hfx0.symm
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hσ0 : σ = 0
    · refine ⟨ε, hε, fun x hx ↦ ?_⟩
      simpa [ngnStep_def, ngnStepsize_def, hσ0] using hx
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousAt_iff.1 (hsmooth.continuous_grad.continuousAt (x := x₀))
          (ε / (2 * σ)) (div_pos hε (by positivity))
      refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁_pos, fun x hx ↦ ?_⟩
      have hx1 : dist x x₀ < ε / 2 := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 : dist x x₀ < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
      have hgn : ‖g x‖ < ε / (2 * σ) := by
        simpa [dist_eq_norm, hgx0] using hδ₁ hx2
      rw [dist_eq_norm, ngnStep_of_grad_eq_zero σ f hgx0, ngnStep_def, sub_right_comm]
      calc ‖(x - x₀) - ngnStepsize σ f g x • g x‖
          ≤ ‖x - x₀‖ + ‖ngnStepsize σ f g x • g x‖ := norm_sub_le _ _
        _ = dist x x₀ + |ngnStepsize σ f g x| * ‖g x‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_eq_abs]
        _ ≤ dist x x₀ + σ * ‖g x‖ := by
              gcongr
              rw [abs_of_nonneg (ngnStepsize_nonneg hσ (hf_nonneg x) g)]
              exact ngnStepsize_le hσ (hf_nonneg x) g
        _ < ε / 2 + σ * (ε / (2 * σ)) := by
              have hmul : σ * ‖g x‖ < σ * (ε / (2 * σ)) := mul_lt_mul_of_pos_left hgn hσ_pos
              linarith
        _ = ε := by field_simp [hσ_pos.ne']; ring
  · have hden_ne : 1 + (σ / (2 * f x₀)) * ‖g x₀‖ ^ 2 ≠ 0 := by
      have : 0 ≤ (σ / (2 * f x₀)) * ‖g x₀‖ ^ 2 := by positivity
      linarith
    have hstep_cont : ContinuousAt (ngnStepsize σ f g) x₀ := by
      have h2f : ContinuousAt (fun x ↦ 2 * f x) x₀ :=
        continuousAt_const.mul hsmooth.continuous.continuousAt
      have hdiv1 : ContinuousAt (fun x ↦ σ / (2 * f x)) x₀ :=
        continuousAt_const.div h2f (by positivity)
      have hgn_sq : ContinuousAt (fun x ↦ ‖g x‖ ^ 2) x₀ :=
        (hsmooth.continuous_grad.continuousAt.norm).pow 2
      have hden : ContinuousAt (fun x ↦ 1 + (σ / (2 * f x)) * ‖g x‖ ^ 2) x₀ :=
        continuousAt_const.add (hdiv1.mul hgn_sq)
      exact continuousAt_const.div hden hden_ne
    exact continuousAt_id.sub (hstep_cont.smul hsmooth.continuous_grad.continuousAt)

/-- Continuity of `x ↦ TauCeti.spsStep c γ_b fStar f (g x) x` for `c ≥ 0`, `γ_b ≥ 0`, and
lower-bounded `L`-smooth `(f, g)` (including across critical points `g x = 0`). -/
theorem continuous_spsStep {L c γ_b fStar : ℝ} (hc : 0 ≤ c) (hγb : 0 ≤ γ_b)
    {f : H → ℝ} {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : ∀ y : H, fStar ≤ f y) :
    Continuous (fun x ↦ TauCeti.spsStep c γ_b fStar f (g x) x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases eq_or_ne (g x₀) 0 with hgx0 | hgx_ne
  · rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hγb0 : γ_b = 0
    · refine ⟨ε, hε, fun x hx ↦ ?_⟩
      have hstep0 : ∀ y : H, TauCeti.spsStep c 0 fStar f (g y) y = y := fun y ↦ by
        rw [TauCeti.spsStep_def, TauCeti.spsStepsize_zero_cap (g y) hc (hmin y), zero_smul,
          sub_zero]
      simpa [hγb0, hstep0] using hx
    · have hγb_pos : 0 < γ_b := lt_of_le_of_ne hγb (Ne.symm hγb0)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousAt_iff.1 (hsmooth.continuous_grad.continuousAt (x := x₀))
          (ε / (2 * γ_b)) (div_pos hε (by positivity))
      refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁_pos, fun x hx ↦ ?_⟩
      have hx1 : dist x x₀ < ε / 2 := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 : dist x x₀ < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
      have hgn : ‖g x‖ < ε / (2 * γ_b) := by
        simpa [dist_eq_norm, hgx0] using hδ₁ hx2
      rw [dist_eq_norm, hgx0, TauCeti.spsStep_zero_grad, TauCeti.spsStep_def, sub_right_comm]
      calc ‖(x - x₀) - TauCeti.spsStepsize c γ_b fStar f (g x) x • g x‖
          ≤ ‖x - x₀‖ + ‖TauCeti.spsStepsize c γ_b fStar f (g x) x • g x‖ := norm_sub_le _ _
        _ = dist x x₀ + |TauCeti.spsStepsize c γ_b fStar f (g x) x| * ‖g x‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_eq_abs]
        _ ≤ dist x x₀ + γ_b * ‖g x‖ := by
              gcongr
              rw [abs_of_nonneg (TauCeti.spsStepsize_nonneg (g x) hc hγb (hmin x))]
              exact TauCeti.spsStepsize_le_cap c fStar f (g x) x hγb
        _ < ε / 2 + γ_b * (ε / (2 * γ_b)) := by
              have hmul : γ_b * ‖g x‖ < γ_b * (ε / (2 * γ_b)) :=
                mul_lt_mul_of_pos_left hgn hγb_pos
              linarith
        _ = ε := by field_simp [hγb_pos.ne']; ring
  · have hopen : IsOpen {x : H | g x ≠ 0} :=
      isOpen_ne.preimage hsmooth.continuous_grad
    have hev : ∀ᶠ x in 𝓝 x₀, TauCeti.spsStepsize c γ_b fStar f (g x) x =
        min ((f x - fStar) / (c * ‖g x‖ ^ 2)) γ_b := by
      filter_upwards [hopen.mem_nhds hgx_ne] with x hx
      rw [TauCeti.spsStepsize_of_ne_zero c γ_b fStar f x hx, TauCeti.spsUncappedStepsize_def]
    have hstep_cont : ContinuousAt (fun x ↦ TauCeti.spsStepsize c γ_b fStar f (g x) x) x₀ := by
      refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
      rcases hc.eq_or_lt with rfl | hc_pos
      · simp only [zero_mul, div_zero]
        exact continuousAt_const
      · have hden_ne : c * ‖g x₀‖ ^ 2 ≠ 0 :=
          mul_ne_zero hc_pos.ne' (pow_ne_zero 2 (norm_ne_zero_iff.2 hgx_ne))
        have hnum : ContinuousAt (fun x ↦ f x - fStar) x₀ :=
          hsmooth.continuous.continuousAt.sub continuousAt_const
        have hden : ContinuousAt (fun x ↦ c * ‖g x‖ ^ 2) x₀ :=
          continuousAt_const.mul ((hsmooth.continuous_grad.continuousAt.norm).pow 2)
        exact (hnum.div hden hden_ne).min continuousAt_const
    have h1 : ContinuousAt (fun x ↦ x - TauCeti.spsStepsize c γ_b fStar f (g x) x • g x) x₀ :=
      continuousAt_id.sub (hstep_cont.smul hsmooth.continuous_grad.continuousAt)
    simpa only [TauCeti.spsStep_def] using h1

end StepContinuityAndMeasurability

section StepMeasurability

/-- Borel measurability of `x ↦ ngnStepsize σ f g x` whenever `f` and `g` are continuous. -/
theorem measurable_ngnStepsize {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] (σ : ℝ) {f : H → ℝ} {g : H → H} (hf : Continuous f) (hg : Continuous g) :
    Measurable (ngnStepsize σ f g) := by
  have h1 : Measurable fun x ↦ 2 * f x := measurable_const.mul hf.measurable
  have h2 : Measurable fun x ↦ σ / (2 * f x) := measurable_const.div h1
  have h3 : Measurable fun x ↦ ‖g x‖ ^ 2 := (hg.norm.pow 2).measurable
  have h4 : Measurable fun x ↦ 1 + (σ / (2 * f x)) * ‖g x‖ ^ 2 :=
    measurable_const.add (h2.mul h3)
  change Measurable fun x ↦ σ / (1 + (σ / (2 * f x)) * ‖g x‖ ^ 2)
  exact measurable_const.div h4

end StepMeasurability

section StochasticTrajectories

/-- General stochastic recursion `x^{k+1}(ω) = step k (idx k ω) (x^k(ω))` driven by initial
random state `x₀ : Ω → H` and sampled index sequence `idx : ℕ → Ω → Fin N`. -/
def stochStepIter {Ω H : Type*} {N : ℕ} (step : ℕ → Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) : ℕ → Ω → H
  | 0 => x₀
  | k + 1 => fun ω ↦ step k (idx k ω) (stochStepIter step x₀ idx k ω)

/-- Initial state of `stochStepIter`. -/
@[simp, grind =]
theorem stochStepIter_zero {Ω H : Type*} {N : ℕ} (step : ℕ → Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) :
    stochStepIter step x₀ idx 0 = x₀ := by rfl

/-- Step equation of `stochStepIter`. -/
@[simp, grind =]
theorem stochStepIter_succ {Ω H : Type*} {N : ℕ} (step : ℕ → Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochStepIter step x₀ idx (k + 1) ω =
      step k (idx k ω) (stochStepIter step x₀ idx k ω) := by rfl

private def detHistMap {H : Type*} {N : ℕ} (step : ℕ → Fin N → H → H) :
    (k : ℕ) → H → (Fin k → Fin N) → H
  | 0, x, _ => x
  | k + 1, x, τ =>
      step k (τ ⟨k, Nat.lt_succ_self k⟩)
        (detHistMap step k x (fun t : Fin k ↦ τ t.castSucc))

private theorem stochStepIter_eq_detHistMap {Ω H : Type*} {N : ℕ} (step : ℕ → Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochStepIter step x₀ idx k ω =
      detHistMap step k (x₀ ω) (fun t : Fin k ↦ idx t ω) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [stochStepIter_succ, detHistMap]
    rw [ih]
    rfl

private theorem continuous_detHistMap {H : Type*} [TopologicalSpace H] {N : ℕ}
    {step : ℕ → Fin N → H → H} (hcont : ∀ k i, Continuous (step k i)) :
    ∀ (k : ℕ) (τ : Fin k → Fin N), Continuous (fun x : H ↦ detHistMap step k x τ)
  | 0, _ => continuous_id
  | k + 1, τ =>
      (hcont k (τ ⟨k, Nat.lt_succ_self k⟩)).comp
        (continuous_detHistMap hcont k (fun t : Fin k ↦ τ t.castSucc))

private theorem measurable_uncurry_fintype {X Γ Y : Type*} [MeasurableSpace X]
    [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace Y]
    {Φ : X → Γ → Y} (hΦ : ∀ τ : Γ, Measurable (fun x ↦ Φ x τ)) :
    Measurable (fun p : X × Γ ↦ Φ p.1 p.2) := by
  intro s hs
  have heq : (fun p : X × Γ ↦ Φ p.1 p.2) ⁻¹' s =
      ⋃ τ : Γ, ((fun x ↦ Φ x τ) ⁻¹' s) ×ˢ ({τ} : Set Γ) := by
    ext ⟨x, τ⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun τ ↦ (hΦ τ hs).prod (measurableSet_singleton τ)

variable {Ω H : Type*}

section IterSpecializations

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Stochastic NGN iterate sequence for fixed regularization `σ`. -/
def stochNgnIter (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) : ℕ → Ω → H :=
  stochStepIter (fun _ i ↦ ngnStep σ (f i) (g i)) x₀ idx

/-- Defining formula for `stochNgnIter`. -/
theorem stochNgnIter_def (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) :
    stochNgnIter σ f g x₀ idx = stochStepIter (fun _ i ↦ ngnStep σ (f i) (g i)) x₀ idx := by rfl

/-- Initial state `stochNgnIter σ f g x₀ idx 0 = x₀`. -/
@[simp, grind =]
theorem stochNgnIter_zero (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) :
    stochNgnIter σ f g x₀ idx 0 = x₀ := by rfl

/-- Stochastic NGN stepsize `γ_k` realized along `stochNgnIter`. -/
def stochNgnStepsize (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  ngnStepsize σ (f (idx k ω)) (g (idx k ω)) (stochNgnIter σ f g x₀ idx k ω)

/-- Defining formula for `stochNgnStepsize`. -/
theorem stochNgnStepsize_def (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnStepsize σ f g x₀ idx k ω =
      ngnStepsize σ (f (idx k ω)) (g (idx k ω)) (stochNgnIter σ f g x₀ idx k ω) := by rfl

/-- Recursive SGD update equation for `stochNgnIter`. -/
@[simp, grind =]
theorem stochNgnIter_succ (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnIter σ f g x₀ idx (k + 1) ω =
      ngnStep σ (f (idx k ω)) (g (idx k ω)) (stochNgnIter σ f g x₀ idx k ω) := by rfl

/-- Explicit SGD update identity `x^{k+1} = x^k - γ_k • ∇f_{i_k}(x^k)` in terms of
`stochNgnStepsize`. -/
theorem stochNgnIter_succ_eq_sub (σ : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnIter σ f g x₀ idx (k + 1) ω =
      stochNgnIter σ f g x₀ idx k ω -
        stochNgnStepsize σ f g x₀ idx k ω • g (idx k ω) (stochNgnIter σ f g x₀ idx k ω) := by
  rw [stochNgnIter_succ, ngnStep_def, stochNgnStepsize_def]

/-- Exact deterministic specialization at `N = 1`: `stochNgnIter` with a single component `(f₀, g₀)`
and deterministic initial point `x₀` reduces identically to `ngnIter σ f₀ g₀ x₀`. -/
theorem stochNgnIter_fin1_eq_ngnIter (σ : ℝ) (f₀ : H → ℝ) (g₀ : H → H) (x₀ : H)
    (idx : ℕ → Ω → Fin 1) (k : ℕ) (ω : Ω) :
    stochNgnIter σ (fun _ ↦ f₀) (fun _ ↦ g₀) (fun _ ↦ x₀) idx k ω = ngnIter σ f₀ g₀ x₀ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [stochNgnIter_succ, ih, ngnIter_succ]

/-- Annealed (time-dependent `σ : ℕ → ℝ`) stochastic NGN iterate sequence. -/
def stochNgnAnnealedIter (σ : ℕ → ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) : ℕ → Ω → H :=
  stochStepIter (fun k i ↦ ngnStep (σ k) (f i) (g i)) x₀ idx

/-- Defining formula for `stochNgnAnnealedIter`. -/
theorem stochNgnAnnealedIter_def (σ : ℕ → ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) :
    stochNgnAnnealedIter σ f g x₀ idx =
      stochStepIter (fun k i ↦ ngnStep (σ k) (f i) (g i)) x₀ idx := by rfl

/-- Initial state of `stochNgnAnnealedIter`. -/
@[simp, grind =]
theorem stochNgnAnnealedIter_zero (σ : ℕ → ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) :
    stochNgnAnnealedIter σ f g x₀ idx 0 = x₀ := by rfl

/-- Step equation of `stochNgnAnnealedIter`. -/
@[simp, grind =]
theorem stochNgnAnnealedIter_succ (σ : ℕ → ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnAnnealedIter σ f g x₀ idx (k + 1) ω =
      ngnStep (σ k) (f (idx k ω)) (g (idx k ω)) (stochNgnAnnealedIter σ f g x₀ idx k ω) := by rfl

/-- Annealed stochastic NGN stepsize `γ_k` realized along `stochNgnAnnealedIter`. -/
def stochNgnAnnealedStepsize (σ : ℕ → ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  ngnStepsize (σ k) (f (idx k ω)) (g (idx k ω)) (stochNgnAnnealedIter σ f g x₀ idx k ω)

/-- Defining formula for `stochNgnAnnealedStepsize`. -/
theorem stochNgnAnnealedStepsize_def (σ : ℕ → ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnAnnealedStepsize σ f g x₀ idx k ω =
      ngnStepsize (σ k) (f (idx k ω)) (g (idx k ω)) (stochNgnAnnealedIter σ f g x₀ idx k ω) := by
  rfl

/-- Exact deterministic specialization at `N = 1` for annealed NGN (`k ↦ σ k`). -/
def ngnAnnealedDetIter (σ : ℕ → ℝ) (f₀ : H → ℝ) (g₀ : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => ngnStep (σ k) f₀ g₀ (ngnAnnealedDetIter σ f₀ g₀ x₀ k)

@[simp, grind =]
theorem ngnAnnealedDetIter_zero (σ : ℕ → ℝ) (f₀ : H → ℝ) (g₀ : H → H) (x₀ : H) :
    ngnAnnealedDetIter σ f₀ g₀ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ngnAnnealedDetIter_succ (σ : ℕ → ℝ) (f₀ : H → ℝ) (g₀ : H → H) (x₀ : H) (k : ℕ) :
    ngnAnnealedDetIter σ f₀ g₀ x₀ (k + 1) =
      ngnStep (σ k) f₀ g₀ (ngnAnnealedDetIter σ f₀ g₀ x₀ k) := by rfl

/-- At `N = 1`, `stochNgnAnnealedIter` reduces identically to `ngnAnnealedDetIter`. -/
theorem stochNgnAnnealedIter_fin1_eq_det (σ : ℕ → ℝ) (f₀ : H → ℝ) (g₀ : H → H) (x₀ : H)
    (idx : ℕ → Ω → Fin 1) (k : ℕ) (ω : Ω) :
    stochNgnAnnealedIter σ (fun _ ↦ f₀) (fun _ ↦ g₀) (fun _ ↦ x₀) idx k ω =
      ngnAnnealedDetIter σ f₀ g₀ x₀ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [stochNgnAnnealedIter_succ, ih, ngnAnnealedDetIter_succ]

/-- Stochastic `SPS_max` iterate sequence built on `TauCeti.spsStep`. -/
def stochSpsIter (c γ_b : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H) (x₀ : Ω → H)
    (idx : ℕ → Ω → Fin N) : ℕ → Ω → H :=
  stochStepIter (fun _ i x ↦ TauCeti.spsStep c γ_b (compInf f i) (f i) (g i x) x) x₀ idx

/-- Defining formula for `stochSpsIter`. -/
theorem stochSpsIter_def (c γ_b : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) :
    stochSpsIter c γ_b f g x₀ idx =
      stochStepIter (fun _ i x ↦ TauCeti.spsStep c γ_b (compInf f i) (f i) (g i x) x) x₀ idx := by
  rfl

/-- Initial state of `stochSpsIter`. -/
@[simp, grind =]
theorem stochSpsIter_zero (c γ_b : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) :
    stochSpsIter c γ_b f g x₀ idx 0 = x₀ := by rfl

/-- Step equation of `stochSpsIter`. -/
@[simp, grind =]
theorem stochSpsIter_succ (c γ_b : ℝ) {N : ℕ} (f : Fin N → H → ℝ) (g : Fin N → H → H)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochSpsIter c γ_b f g x₀ idx (k + 1) ω =
      TauCeti.spsStep c γ_b (compInf f (idx k ω)) (f (idx k ω))
        (g (idx k ω) (stochSpsIter c γ_b f g x₀ idx k ω))
        (stochSpsIter c γ_b f g x₀ idx k ω) := by rfl

/-- Uniform Cesàro ergodic average `x̄^K = K⁻¹ • ∑_{k=0}^{K-1} x^k`. -/
def cesaroAvg (x : ℕ → Ω → H) (K : ℕ) (ω : Ω) : H :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x k ω

/-- Defining formula for `cesaroAvg`. -/
theorem cesaroAvg_def (x : ℕ → Ω → H) (K : ℕ) (ω : Ω) :
    cesaroAvg x K ω = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x k ω := by rfl

/-- Annealed averaging weight `p_{k, K} := σ_k / ∑_{j=0}^{K-1} σ_j`. -/
def annealedWeight (σ : ℕ → ℝ) (K k : ℕ) : ℝ :=
  σ k / ∑ j ∈ Finset.range K, σ j

/-- Defining formula for `annealedWeight`. -/
theorem annealedWeight_def (σ : ℕ → ℝ) (K k : ℕ) :
    annealedWeight σ K k = σ k / ∑ j ∈ Finset.range K, σ j := by rfl

/-- Weighted ergodic average `x̄^K = ∑_{k=0}^{K-1} p_{k, K} • x^k`. -/
def annealedAvg (σ : ℕ → ℝ) (x : ℕ → Ω → H) (K : ℕ) (ω : Ω) : H :=
  ∑ k ∈ Finset.range K, annealedWeight σ K k • x k ω

/-- Defining formula for `annealedAvg`. -/
theorem annealedAvg_def (σ : ℕ → ℝ) (x : ℕ → Ω → H) (K : ℕ) (ω : Ω) :
    annealedAvg σ x K ω = ∑ k ∈ Finset.range K, annealedWeight σ K k • x k ω := by rfl

/-- For `K ≥ 1` and `σ_k > 0`, `annealedWeight σ K` forms a non-negative simplex weighting on
`Finset.range K`. -/
theorem annealedWeight_nonneg_and_sum_eq_one {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) {K : ℕ}
    (hK : 1 ≤ K) :
    (∀ k ∈ Finset.range K, 0 ≤ annealedWeight σ K k) ∧
      ∑ k ∈ Finset.range K, annealedWeight σ K k = 1 := by
  have hsum_pos : 0 < ∑ j ∈ Finset.range K, σ j :=
    Finset.sum_pos (fun j _ ↦ hσ j) (Finset.nonempty_range_iff.2 (by omega))
  refine ⟨fun k _ ↦ div_nonneg (hσ k).le hsum_pos.le, ?_⟩
  simp_rw [annealedWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum_pos.ne'

end IterSpecializations

section UniformSamplingAndExpectation

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `IsUniformIndexSampling P x₀ idx` specifies that at every step `k : ℕ`, the sampled index
`idx k : Ω → Fin N` is measurable, uniformly distributed on `Fin N`
(`∀ i, P {ω | idx k ω = i} = (N : ℝ≥0∞)⁻¹`), and independent of
`(x₀, (idx 0, ..., idx (k - 1)))`. -/
def IsUniformIndexSampling {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) {N : ℕ} (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) : Prop :=
  (∀ k : ℕ, Measurable (idx k)) ∧
    (∀ (k : ℕ) (i : Fin N), P {ω | idx k ω = i} = (N : ℝ≥0∞)⁻¹) ∧
    ∀ k : ℕ, IndepFun (fun ω ↦ (x₀ ω, fun t : Fin k ↦ idx t ω)) (idx k) P

/-- Unfolding characterization of `IsUniformIndexSampling`. -/
@[simp, grind =]
theorem isUniformIndexSampling_iff {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {N : ℕ} {x₀ : Ω → H} {idx : ℕ → Ω → Fin N} :
    IsUniformIndexSampling P x₀ idx ↔
      (∀ k : ℕ, Measurable (idx k)) ∧
        (∀ (k : ℕ) (i : Fin N), P {ω | idx k ω = i} = (N : ℝ≥0∞)⁻¹) ∧
        ∀ k : ℕ, IndepFun (fun ω ↦ (x₀ ω, fun t : Fin k ↦ idx t ω)) (idx k) P := by rfl

/-- Real singleton probability `P.real {ω | idx k ω = i} = N⁻¹` under `IsUniformIndexSampling`. -/
theorem IsUniformIndexSampling.measureReal_eq {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} {N : ℕ} {x₀ : Ω → H}
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) (i : Fin N) :
    P.real {ω | idx k ω = i} = (N : ℝ)⁻¹ := by
  rw [measureReal_def, hsamp.2.1 k i, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Canonical infinite-horizon i.i.d. uniform index measure on `ℕ → Fin N`. -/
def uniformTrajectoryMeasure (N : ℕ) (hN : 1 ≤ N) : Measure (ℕ → Fin N) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure N hN)

/-- Defining formula for `uniformTrajectoryMeasure`. -/
theorem uniformTrajectoryMeasure_def (N : ℕ) (hN : 1 ≤ N) :
    uniformTrajectoryMeasure N hN = Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure N hN) := by
  rfl

/-- `uniformTrajectoryMeasure N hN` is a probability measure for every `N ≥ 1`. -/
instance instIsProbabilityMeasureUniformTrajectoryMeasure (N : ℕ) (hN : 1 ≤ N) :
    IsProbabilityMeasure (uniformTrajectoryMeasure N hN) := by
  rw [uniformTrajectoryMeasure_def]
  infer_instance

/-- Singleton coordinate law of `uniformTrajectoryMeasure N hN`. -/
theorem uniformTrajectoryMeasure_coord_eq {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (i : Fin N) :
    uniformTrajectoryMeasure N hN {ω : ℕ → Fin N | ω k = i} = (N : ℝ≥0∞)⁻¹ := by
  have hmap : Measure.map (fun ω : ℕ → Fin N ↦ ω k) (uniformTrajectoryMeasure N hN) =
      uniformFinMeasure N hN := by
    rw [uniformTrajectoryMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformFinMeasure N hN) k
  have happ := congrArg (fun μ : Measure (Fin N) ↦ μ ({i} : Set (Fin N))) hmap
  rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton i),
    uniformFinMeasure_apply_singleton] at happ
  exact happ

/-- Any i.i.d. uniform sequence `idx` on `(Ω, P)` satisfies `IsUniformIndexSampling` for any
deterministic initial point `fun _ ↦ c`. -/
theorem isUniformIndexSampling_of_iIndepFun_const {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} {N : ℕ} (c : H)
    {idx : ℕ → Ω → Fin N} (hmeas : ∀ k, Measurable (idx k))
    (hunif : ∀ k i, P {ω | idx k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hindep : iIndepFun idx P) :
    IsUniformIndexSampling P (fun _ ↦ c) idx := by
  refine ⟨hmeas, hunif, fun k ↦ ?_⟩
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
  have hfin := hindep.indepFun_finset (Finset.range k) {k} hdisj hmeas
  let φ : (∀ j : Finset.range k, Fin N) → H × (Fin k → Fin N) :=
    fun r ↦ (c, fun t : Fin k ↦ r ⟨t.1, Finset.mem_range.2 t.2⟩)
  let ψ : (∀ j : ({k} : Finset ℕ), Fin N) → Fin N :=
    fun r ↦ r ⟨k, Finset.mem_singleton_self k⟩
  have hφ : Measurable φ :=
    measurable_const.prodMk (measurable_pi_iff.2 fun t ↦ measurable_pi_apply _)
  have hψ : Measurable ψ := measurable_pi_apply _
  exact hfin.comp hφ hψ

/-- Canonical inhabitation: `uniformTrajectoryMeasure N hN` satisfies `IsUniformIndexSampling`
for coordinate projections `fun k ω ↦ ω k` and any deterministic start `c : H`. -/
theorem isUniformIndexSampling_trajectory {H : Type*} [MeasurableSpace H] {N : ℕ} (hN : 1 ≤ N)
    (c : H) :
    IsUniformIndexSampling (uniformTrajectoryMeasure N hN) (fun _ ↦ c) (fun k ω ↦ ω k) := by
  refine isUniformIndexSampling_of_iIndepFun_const c (fun k ↦ measurable_pi_apply k)
    (uniformTrajectoryMeasure_coord_eq hN) ?_
  rw [uniformTrajectoryMeasure_def]
  simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformFinMeasure N hN)
    (X := fun _ (j : Fin N) ↦ j) (fun _ ↦ measurable_id)

/-- Canonical inhabitation with a genuinely random initial point `x₀ : Ω₀ → H` on the product
measure `P₀.prod (uniformTrajectoryMeasure N hN)`. -/
theorem isUniformIndexSampling_prod_trajectory {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace H] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {N : ℕ} (hN : 1 ≤ N)
    {x₀ : Ω₀ → H} (hx₀ : Measurable x₀) :
    IsUniformIndexSampling (P₀.prod (uniformTrajectoryMeasure N hN))
      (fun p ↦ x₀ p.1) (fun k p ↦ p.2 k) := by
  set Q := uniformTrajectoryMeasure N hN
  refine ⟨fun k ↦ (measurable_pi_apply k).comp measurable_snd, ?_, ?_⟩
  · intro k i
    have hpre : {p : Ω₀ × (ℕ → Fin N) | p.2 k = i} = univ ×ˢ {ω : ℕ → Fin N | ω k = i} := by
      ext ⟨_, _⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    exact uniformTrajectoryMeasure_coord_eq hN k i
  · intro k
    have hiid : iIndepFun (fun (j : ℕ) (ω : ℕ → Fin N) ↦ ω j) Q := by
      rw [show Q = uniformTrajectoryMeasure N hN from rfl, uniformTrajectoryMeasure_def]
      simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformFinMeasure N hN)
        (X := fun _ (j : Fin N) ↦ j) (fun _ ↦ measurable_id)
    have hQ_indep : IndepFun (fun ω : ℕ → Fin N ↦ fun t : Fin k ↦ ω t) (fun ω ↦ ω k) Q := by
      have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by simp
      have hfin := hiid.indepFun_finset (Finset.range k) {k} hdisj (fun j ↦ measurable_pi_apply j)
      let φ : (∀ j : Finset.range k, Fin N) → (Fin k → Fin N) :=
        fun r t ↦ r ⟨t.1, Finset.mem_range.2 t.2⟩
      let ψ : (∀ j : ({k} : Finset ℕ), Fin N) → Fin N :=
        fun r ↦ r ⟨k, Finset.mem_singleton_self k⟩
      have hφ : Measurable φ := measurable_pi_iff.2 fun t ↦ measurable_pi_apply _
      have hψ : Measurable ψ := measurable_pi_apply _
      exact hfin.comp hφ hψ
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let S : (Fin k → Fin N) → Set Ω₀ := fun τ ↦ x₀ ⁻¹' {x : H | (x, τ) ∈ s}
    let hist : (ℕ → Fin N) → (Fin k → Fin N) := fun ω j ↦ ω j
    let A : (Fin k → Fin N) → Set (ℕ → Fin N) := fun τ ↦ hist ⁻¹' ({τ} : Set (Fin k → Fin N))
    let B : Set (ℕ → Fin N) := {ω | ω k ∈ t}
    have hhist_meas : Measurable hist := measurable_pi_iff.2 fun j ↦ measurable_pi_apply (j : ℕ)
    have hS_meas : ∀ τ, MeasurableSet (S τ) := fun τ ↦
      hx₀ (hs.preimage (measurable_id.prodMk measurable_const))
    have hA_meas : ∀ τ, MeasurableSet (A τ) := fun τ ↦ hhist_meas (measurableSet_singleton τ)
    have hB_meas : MeasurableSet B := (measurable_pi_apply k) ht
    have hpre_s : (fun p : Ω₀ × (ℕ → Fin N) ↦ (x₀ p.1, fun j : Fin k ↦ p.2 j)) ⁻¹' s =
        ⋃ τ ∈ (Finset.univ : Finset (Fin k → Fin N)), S τ ×ˢ A τ := by
      ext ⟨ω₀, ω⟩
      simp [S, A, hist]
    have hpre_t : (fun p : Ω₀ × (ℕ → Fin N) ↦ p.2 k) ⁻¹' t = univ ×ˢ B := by
      ext ⟨_, _⟩; simp [B]
    have hpre_inter :
        ((fun p : Ω₀ × (ℕ → Fin N) ↦ (x₀ p.1, fun j : Fin k ↦ p.2 j)) ⁻¹' s) ∩
          ((fun p : Ω₀ × (ℕ → Fin N) ↦ p.2 k) ⁻¹' t) =
        ⋃ τ ∈ (Finset.univ : Finset (Fin k → Fin N)), S τ ×ˢ (A τ ∩ B) := by
      ext ⟨ω₀, ω⟩
      simp [S, A, B, hist]
    have hdisj1 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k → Fin N)))
        (fun τ ↦ S τ ×ˢ A τ) := by
      intro τ₁ _ τ₂ _ hne
      refine Set.disjoint_left.2 ?_
      rintro ⟨_, ω⟩ ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k → Fin N)))
        (fun τ ↦ S τ ×ˢ (A τ ∩ B)) := by
      intro τ₁ _ τ₂ _ hne
      refine Set.disjoint_left.2 ?_
      rintro ⟨_, ω⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩
      exact hne (h1.symm.trans h2)
    rw [hpre_inter, hpre_s, hpre_t,
      measure_biUnion_finset hdisj2 (fun τ _ ↦ (hS_meas τ).prod ((hA_meas τ).inter hB_meas)),
      measure_biUnion_finset hdisj1 (fun τ _ ↦ (hS_meas τ).prod (hA_meas τ)),
      Measure.prod_prod, measure_univ, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hQ_eq : Q (A τ ∩ B) = Q (A τ) * Q B :=
      indepFun_iff_measure_inter_preimage_eq_mul.1 hQ_indep {τ} t (measurableSet_singleton τ) ht
    rw [Measure.prod_prod, Measure.prod_prod, hQ_eq, mul_assoc]

/-- Under continuous step maps `step k i`, `stochStepIter step x₀ idx k` is independent of `idx k`
whenever `IsUniformIndexSampling P x₀ idx` holds. -/
theorem indepFun_stochStepIter_idx {Ω H : Type*} [MeasurableSpace Ω] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} {N : ℕ}
    {step : ℕ → Fin N → H → H} (hcont : ∀ k i, Continuous (step k i))
    {x₀ : Ω → H} {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    IndepFun (stochStepIter step x₀ idx k) (idx k) P := by
  have hm : Measurable (fun p : H × (Fin k → Fin N) ↦ detHistMap step k p.1 p.2) :=
    measurable_uncurry_fintype fun τ ↦ (continuous_detHistMap hcont k τ).measurable
  have hcomp := (hsamp.2.2 k).comp hm measurable_id
  have heq : ((fun p : H × (Fin k → Fin N) ↦ detHistMap step k p.1 p.2) ∘
      fun ω ↦ (x₀ ω, fun t : Fin k ↦ idx t ω)) = stochStepIter step x₀ idx k := by
    ext ω
    exact (stochStepIter_eq_detHistMap step x₀ idx k ω).symm
  rwa [heq, Function.id_comp] at hcomp

/-- Strong measurability of `stochStepIter step x₀ idx k` from `StronglyMeasurable x₀` and
continuity of `step k i` (without requiring `SecondCountableTopology H`). -/
theorem stronglyMeasurable_stochStepIter {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {N : ℕ} {step : ℕ → Fin N → H → H}
    (hcont : ∀ k i, Continuous (step k i)) {x₀ : Ω → H} (hx₀ : StronglyMeasurable x₀)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    StronglyMeasurable (stochStepIter step x₀ idx k) := by
  induction k with
  | zero => exact hx₀
  | succ n ih =>
    have hsum : stochStepIter step x₀ idx (n + 1) =
        ∑ i : Fin N, ({ω' : Ω | idx n ω' = i}).indicator
          (fun ω' ↦ step n i (stochStepIter step x₀ idx n ω')) := by
      ext ω
      rw [stochStepIter_succ, Finset.sum_apply, Finset.sum_eq_single (idx n ω)]
      · simp
      · intro j _ hj
        exact Set.indicator_of_notMem (by simp [Ne.symm hj]) _
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    exact Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
      ((hcont n i).comp_stronglyMeasurable ih).indicator (hidx n (measurableSet_singleton i))

/-- Decoupled integral identity for any `X : Ω → H` independent of a uniform `I : Ω → Fin N`:
for any family `Φ : H → Fin N → ℝ` measurable in `x` with integrable slices `ω ↦ Φ (X ω) i`,
`ω ↦ Φ (X ω) (I ω)` is integrable and its `P`-integral equals `∫ ω, (N⁻¹ * ∑ i, Φ (X ω) i) ∂P`. -/
theorem integral_avg_of_indepFun_uniform {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω}
    {N : ℕ} {X : Ω → H} {I : Ω → Fin N} (hI : Measurable I)
    (hunif : ∀ i : Fin N, P {ω | I ω = i} = (N : ℝ≥0∞)⁻¹) (hindep : IndepFun X I P)
    {Φ : H → Fin N → ℝ} (hΦ_meas : ∀ i : Fin N, Measurable (fun x ↦ Φ x i))
    (hΦ_int : ∀ i : Fin N, Integrable (fun ω ↦ Φ (X ω) i) P) :
    Integrable (fun ω ↦ Φ (X ω) (I ω)) P ∧
      ∫ ω, Φ (X ω) (I ω) ∂P = ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Φ (X ω) i) ∂P := by
  have hdecomp : (fun ω ↦ Φ (X ω) (I ω)) =
      fun ω ↦ ∑ i : Fin N, Φ (X ω) i * ({ω' : Ω | I ω' = i}).indicator (1 : Ω → ℝ) ω := by
    ext ω
    rw [Finset.sum_eq_single (I ω)]
    · simp
    · intro j _ hj
      simp [Set.indicator_of_notMem (show ω ∉ {ω' : Ω | I ω' = j} by simp [Ne.symm hj])]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hterm_int : ∀ i : Fin N,
      Integrable (fun ω ↦ Φ (X ω) i * ({ω' : Ω | I ω' = i}).indicator (1 : Ω → ℝ) ω) P := by
    intro i
    have hset : MeasurableSet {ω' : Ω | I ω' = i} := hI (measurableSet_singleton i)
    have heq_ind : (fun ω ↦ Φ (X ω) i * ({ω' : Ω | I ω' = i}).indicator (1 : Ω → ℝ) ω) =
        ({ω' : Ω | I ω' = i}).indicator (fun ω ↦ Φ (X ω) i) := by
      ext ω
      by_cases hω : ω ∈ {ω' : Ω | I ω' = i} <;> simp [hω]
    rw [heq_ind]
    exact (hΦ_int i).indicator hset
  refine ⟨hdecomp ▸ integrable_finset_sum_real Finset.univ fun i _ ↦ hterm_int i, ?_⟩
  rw [hdecomp, integral_finset_sum_real Finset.univ fun i _ ↦ hterm_int i]
  have hterm_eq : ∀ i : Fin N,
      ∫ ω, Φ (X ω) i * ({ω' : Ω | I ω' = i}).indicator (1 : Ω → ℝ) ω ∂P =
        (N : ℝ)⁻¹ * ∫ ω, Φ (X ω) i ∂P := by
    intro i
    let ψ : Fin N → ℝ := ({i} : Set (Fin N)).indicator 1
    have hψ_meas : Measurable ψ := measurable_const.indicator (measurableSet_singleton i)
    have hind_eq : ∀ ω : Ω, ({ω' : Ω | I ω' = i}).indicator (1 : Ω → ℝ) ω = ψ (I ω) := fun ω ↦ by
      by_cases h : I ω = i <;> simp [ψ, h]
    have hind_i : IndepFun (fun ω ↦ Φ (X ω) i) (fun ω ↦ ψ (I ω)) P :=
      hindep.comp (hΦ_meas i) hψ_meas
    have hset : MeasurableSet {ω' : Ω | I ω' = i} := hI (measurableSet_singleton i)
    have hmul := hind_i.integral_mul_eq_mul_integral
      (hΦ_int i).aestronglyMeasurable
      (hψ_meas.comp hI).aestronglyMeasurable
    have hψ_int : ∫ ω, ψ (I ω) ∂P = (N : ℝ)⁻¹ := by
      have heq : (fun ω ↦ ψ (I ω)) = ({ω' : Ω | I ω' = i}).indicator (fun _ ↦ (1 : ℝ)) :=
        funext fun ω ↦ by rw [← hind_eq ω]; rfl
      rw [heq, integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one, measureReal_def,
        hunif i, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc ∫ ω, Φ (X ω) i * ({ω' : Ω | I ω' = i}).indicator (1 : Ω → ℝ) ω ∂P
        = ∫ ω, Φ (X ω) i * ψ (I ω) ∂P := by simp_rw [hind_eq]
      _ = (∫ ω, Φ (X ω) i ∂P) * (∫ ω, ψ (I ω) ∂P) := hmul
      _ = (N : ℝ)⁻¹ * ∫ ω, Φ (X ω) i ∂P := by rw [hψ_int, mul_comm]
  simp_rw [hterm_eq, ← Finset.mul_sum, ← integral_finset_sum_real Finset.univ fun i _ ↦ hΦ_int i,
    integral_const_mul]

/-- Step-wise expectation reduction along `stochStepIter` under `IsUniformIndexSampling`. -/
theorem integral_step_avg_of_isUniformIndexSampling {Ω H : Type*} [MeasurableSpace Ω]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {N : ℕ} {step : ℕ → Fin N → H → H}
    (hcont : ∀ k i, Continuous (step k i)) {x₀ : Ω → H}
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ)
    {Φ : H → Fin N → ℝ} (hΦ_meas : ∀ i : Fin N, Measurable (fun x ↦ Φ x i))
    (hΦ_int : ∀ i : Fin N, Integrable (fun ω ↦ Φ (stochStepIter step x₀ idx k ω) i) P) :
    Integrable (fun ω ↦ Φ (stochStepIter step x₀ idx k ω) (idx k ω)) P ∧
      ∫ ω, Φ (stochStepIter step x₀ idx k ω) (idx k ω) ∂P =
        ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Φ (stochStepIter step x₀ idx k ω) i) ∂P :=
  integral_avg_of_indepFun_uniform
    (hsamp.1 k) (hsamp.2.1 k) (indepFun_stochStepIter_idx hcont hsamp k) hΦ_meas hΦ_int

end UniformSamplingAndExpectation

section IntegrabilityPropagation

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Quadratic growth bound for any `L`-smooth function `f` around a reference point `xStar`:
`|f x| ≤ (|f xStar| + ‖g xStar‖ / 2) + (‖g xStar‖ / 2 + L / 2) * ‖x - xStar‖ ^ 2`. -/
theorem abs_apply_le_quad_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x xStar : H) :
    |f x| ≤ (|f xStar| + ‖g xStar‖ / 2) + (‖g xStar‖ / 2 + L / 2) * ‖x - xStar‖ ^ 2 := by
  have habs := hsmooth.abs_sub_sub_inner_le xStar x
  have hin : |⟪g xStar, x - xStar⟫| ≤ ‖g xStar‖ * ‖x - xStar‖ := abs_real_inner_le_norm _ _
  have htri : |f x| ≤ |f xStar| + |⟪g xStar, x - xStar⟫| +
      |f x - f xStar - ⟪g xStar, x - xStar⟫| := by
    have h1 : f x = f xStar + ⟪g xStar, x - xStar⟫ + (f x - f xStar - ⟪g xStar, x - xStar⟫) := by
      ring
    calc |f x|
        = |f xStar + ⟪g xStar, x - xStar⟫ + (f x - f xStar - ⟪g xStar, x - xStar⟫)| :=
            congrArg abs h1
      _ ≤ |f xStar + ⟪g xStar, x - xStar⟫| + |f x - f xStar - ⟪g xStar, x - xStar⟫| :=
            abs_add_le _ _
      _ ≤ |f xStar| + |⟪g xStar, x - xStar⟫| + |f x - f xStar - ⟪g xStar, x - xStar⟫| := by
            gcongr; exact abs_add_le _ _
  have hamgm : ‖x - xStar‖ ≤ (1 + ‖x - xStar‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖x - xStar‖ - 1)]
  have hmul : ‖g xStar‖ * ‖x - xStar‖ ≤ ‖g xStar‖ / 2 + (‖g xStar‖ / 2) * ‖x - xStar‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hamgm (norm_nonneg (g xStar))
    linarith
  linarith

/-- Any `L`-smooth function `f` is `P`-integrable along a `StronglyMeasurable` variable `X`
having finite second moment `Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P`. -/
theorem integrable_apply_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {X : Ω → H} (hX : StronglyMeasurable X)
    {xStar : H} (hX_sq : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P) :
    Integrable (fun ω ↦ f (X ω)) P := by
  let C₀ := |f xStar| + ‖g xStar‖ / 2
  let C₁ := ‖g xStar‖ / 2 + L / 2
  have hdom : Integrable (fun ω ↦ C₀ + C₁ * ‖X ω - xStar‖ ^ 2) P :=
    (integrable_const C₀).add (hX_sq.const_mul C₁)
  refine hdom.mono' (hsmooth.continuous.comp_stronglyMeasurable hX).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_apply_le_quad_of_hasLipschitzGrad hsmooth (X ω) xStar

/-- `⟪g (X ω), X ω - xStar⟫` is `P`-integrable whenever `g` is `L`-Lipschitz and
`‖X · - xStar‖ ^ 2` is `P`-integrable. -/
theorem integrable_inner_grad_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {X : Ω → H} (hX : StronglyMeasurable X)
    {xStar : H} (hX_sq : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P) :
    Integrable (fun ω ↦ ⟪g (X ω), X ω - xStar⟫) P := by
  let C₀ := ‖g xStar‖ / 2
  let C₁ := ‖g xStar‖ / 2 + L
  have hdom : Integrable (fun ω ↦ C₀ + C₁ * ‖X ω - xStar‖ ^ 2) P :=
    (integrable_const C₀).add (hX_sq.const_mul C₁)
  have hmeas : StronglyMeasurable (fun ω ↦ ⟪g (X ω), X ω - xStar⟫) :=
    (hsmooth.continuous_grad.comp_stronglyMeasurable hX).inner (hX.sub stronglyMeasurable_const)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hgn : ‖g (X ω)‖ ≤ ‖g xStar‖ + L * ‖X ω - xStar‖ := by
    calc ‖g (X ω)‖
        = ‖g xStar + (g (X ω) - g xStar)‖ := by congr 1; abel
      _ ≤ ‖g xStar‖ + ‖g (X ω) - g xStar‖ := norm_add_le _ _
      _ ≤ ‖g xStar‖ + L * ‖X ω - xStar‖ := by gcongr; exact hsmooth.lipschitz (X ω) xStar
  have hin : |⟪g (X ω), X ω - xStar⟫| ≤ (‖g xStar‖ + L * ‖X ω - xStar‖) * ‖X ω - xStar‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
  have hamgm : ‖X ω - xStar‖ ≤ (1 + ‖X ω - xStar‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖X ω - xStar‖ - 1)]
  have hmul : ‖g xStar‖ * ‖X ω - xStar‖ ≤ ‖g xStar‖ / 2 + (‖g xStar‖ / 2) * ‖X ω - xStar‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hamgm (norm_nonneg (g xStar))
    linarith
  dsimp only [C₀, C₁]
  nlinarith [sq (‖X ω - xStar‖)]

/-- Propagation of `Integrable (fun ω ↦ ‖stochStepIter step x₀ idx k ω - xStar‖ ^ 2) P` across
all iterations `k : ℕ` whenever each `step k i` satisfies a capped-step Lipschitz bound
`‖step k i x - x‖ ≤ C k * ‖g i x‖` with `L`-Lipschitz `g i`. -/
theorem integrable_norm_stochStepIter_sub_sq {N : ℕ} {L : ℝ} {f : Fin N → H → ℝ}
    {g : Fin N → H → H} (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    {step : ℕ → Fin N → H → H} (hcont : ∀ k i, Continuous (step k i))
    {cap : ℕ → ℝ}
    (hstep_le : ∀ k i x, ‖step k i x - x‖ ≤ cap k * ‖g i x‖)
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    {xStar : H} (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖stochStepIter step x₀ idx k ω - xStar‖ ^ 2) P := by
  induction k with
  | zero => exact hx₀_int
  | succ n ih =>
    have hXnext_meas : StronglyMeasurable (stochStepIter step x₀ idx (n + 1)) :=
      stronglyMeasurable_stochStepIter hcont hx₀_meas hidx (n + 1)
    let M : ℝ := ∑ i : Fin N, ‖g i xStar‖ ^ 2
    let Lplus : ℝ := max (0 : ℝ) L
    let A : ℝ := 2 + 4 * (cap n) ^ 2 * Lplus ^ 2
    let B : ℝ := 4 * (cap n) ^ 2 * M
    have hdom : Integrable (fun ω ↦ A * ‖stochStepIter step x₀ idx n ω - xStar‖ ^ 2 + B) P :=
      (ih.const_mul A).add (integrable_const B)
    refine hdom.mono'
      (((hXnext_meas.sub stronglyMeasurable_const).norm).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    set y := stochStepIter step x₀ idx n ω
    set i := idx n ω
    rw [Real.norm_of_nonneg (sq_nonneg _), stochStepIter_succ]
    change ‖step n i y - xStar‖ ^ 2 ≤ A * ‖y - xStar‖ ^ 2 + B
    have htri : ‖step n i y - xStar‖ ≤ ‖y - xStar‖ + ‖step n i y - y‖ := by
      calc ‖step n i y - xStar‖
          = ‖(y - xStar) + (step n i y - y)‖ := by congr 1; abel
        _ ≤ ‖y - xStar‖ + ‖step n i y - y‖ := norm_add_le _ _
    have hsq1 : ‖step n i y - xStar‖ ^ 2 ≤ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖step n i y - y‖ ^ 2 := by
      have h1 : ‖step n i y - xStar‖ ^ 2 ≤ (‖y - xStar‖ + ‖step n i y - y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖y - xStar‖ - ‖step n i y - y‖)]
    have hgi_le : ‖g i y‖ ≤ Lplus * ‖y - xStar‖ + ‖g i xStar‖ := by
      calc ‖g i y‖
          = ‖(g i y - g i xStar) + g i xStar‖ := by congr 1; abel
        _ ≤ ‖g i y - g i xStar‖ + ‖g i xStar‖ := norm_add_le _ _
        _ ≤ L * ‖y - xStar‖ + ‖g i xStar‖ := by gcongr; exact (hsmooth i).lipschitz y xStar
        _ ≤ Lplus * ‖y - xStar‖ + ‖g i xStar‖ := by
              gcongr; exact le_max_right (0 : ℝ) L
    have hgi_sq : ‖g i y‖ ^ 2 ≤ 2 * Lplus ^ 2 * ‖y - xStar‖ ^ 2 + 2 * M := by
      have h1 : ‖g i y‖ ^ 2 ≤ (Lplus * ‖y - xStar‖ + ‖g i xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgi_le 2
      have hM : ‖g i xStar‖ ^ 2 ≤ M :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖g j xStar‖) (Finset.mem_univ i)
      nlinarith [sq_nonneg (Lplus * ‖y - xStar‖ - ‖g i xStar‖)]
    have hstep_sq : ‖step n i y - y‖ ^ 2 ≤ (cap n) ^ 2 * ‖g i y‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hstep_le n i y) 2
      simpa only [mul_pow] using h
    have h2 : 2 * ‖step n i y - y‖ ^ 2 ≤
        4 * (cap n) ^ 2 * Lplus ^ 2 * ‖y - xStar‖ ^ 2 + 4 * (cap n) ^ 2 * M := by
      have := mul_le_mul_of_nonneg_left hgi_sq (sq_nonneg (cap n))
      linarith
    dsimp only [A, B]
    linarith

/-- Specialization of `integrable_norm_stochStepIter_sub_sq` to `stochNgnIter`. -/
theorem integrable_norm_stochNgnIter_sub_sq {N : ℕ} {L σ : ℝ} (hσ : 0 ≤ σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀) {xStar : H}
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2) P := by
  rw [stochNgnIter_def]
  refine integrable_norm_stochStepIter_sub_sq (cap := fun _ ↦ σ) hsmooth
    (fun _ i ↦ continuous_ngnStep hσ (hsmooth i) (hf_nonneg i))
    (fun _ i x ↦ ?_) hx₀_meas hx₀_int hidx k
  rw [ngnStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (ngnStepsize_nonneg hσ (hf_nonneg i x) (g i))]
  exact mul_le_mul_of_nonneg_right (ngnStepsize_le hσ (hf_nonneg i x) (g i)) (norm_nonneg _)

/-- Specialization of `integrable_norm_stochStepIter_sub_sq` to `stochNgnAnnealedIter`. -/
theorem integrable_norm_stochNgnAnnealedIter_sub_sq {N : ℕ} {L : ℝ} {σ : ℕ → ℝ}
    (hσ : ∀ k, 0 ≤ σ k) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀) {xStar : H}
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖stochNgnAnnealedIter σ f g x₀ idx k ω - xStar‖ ^ 2) P := by
  rw [stochNgnAnnealedIter_def]
  refine integrable_norm_stochStepIter_sub_sq (cap := σ) hsmooth
    (fun t i ↦ continuous_ngnStep (hσ t) (hsmooth i) (hf_nonneg i))
    (fun t i x ↦ ?_) hx₀_meas hx₀_int hidx k
  rw [ngnStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (ngnStepsize_nonneg (hσ t) (hf_nonneg i x) (g i))]
  exact mul_le_mul_of_nonneg_right (ngnStepsize_le (hσ t) (hf_nonneg i x) (g i)) (norm_nonneg _)

/-- Specialization of `integrable_norm_stochStepIter_sub_sq` to `stochSpsIter`. -/
theorem integrable_norm_stochSpsIter_sub_sq {N : ℕ} {L c γ_b : ℝ} (hc : 0 ≤ c) (hγb : 0 ≤ γ_b)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀) {xStar : H}
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖stochSpsIter c γ_b f g x₀ idx k ω - xStar‖ ^ 2) P := by
  have : Nonempty H := ⟨xStar⟩
  rw [stochSpsIter_def]
  refine integrable_norm_stochStepIter_sub_sq (cap := fun _ ↦ γ_b) hsmooth
    (fun _ i ↦ continuous_spsStep hc hγb (hsmooth i) (compInf_le (hbdd i)))
    (fun _ i x ↦ ?_) hx₀_meas hx₀_int hidx k
  rw [TauCeti.spsStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (TauCeti.spsStepsize_nonneg (g i x) hc hγb (compInf_le (hbdd i) x))]
  exact mul_le_mul_of_nonneg_right
    (TauCeti.spsStepsize_le_cap c (compInf f i) (f i) (g i x) x hγb) (norm_nonneg _)

end IntegrabilityPropagation

section ObjIntegrabilityPropagation

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω}

/-- For non-convex NGN, `Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P` alone propagates
`Integrable (fun ω ↦ TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx k ω)) P` for every `k : ℕ`
without requiring a second moment on `x₀`. -/
theorem integrable_finiteSumObj_stochNgnIter {N : ℕ} (hN : 1 ≤ N) {L σ : ℝ} (hσ : 0 ≤ σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    Integrable (fun ω ↦ TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx k ω)) P := by
  have hF_smooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hF_nn : ∀ y : H, 0 ≤ TauCeti.finiteSumObj f y := fun y ↦ by
    rw [TauCeti.finiteSumObj_def]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ ↦ hf_nonneg i y)
  have hL : 0 ≤ L := hF_smooth.nonneg
  induction k with
  | zero => exact hx₀_int
  | succ n ih =>
    have hXnext_meas : StronglyMeasurable (stochNgnIter σ f g x₀ idx (n + 1)) := by
      rw [stochNgnIter_def]
      exact stronglyMeasurable_stochStepIter
        (fun _ i ↦ continuous_ngnStep hσ (hsmooth i) (hf_nonneg i)) hx₀_meas hidx (n + 1)
    let C : ℝ := 1 + L * σ * (1 + (N : ℝ)) + L ^ 2 * σ ^ 2 * (N : ℝ)
    have hdom : Integrable
        (fun ω ↦ C * TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx n ω)) P :=
      ih.const_mul C
    refine hdom.mono'
      (hF_smooth.continuous.comp_stronglyMeasurable hXnext_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    set y := stochNgnIter σ f g x₀ idx n ω
    set i := idx n ω
    set γ := ngnStepsize σ (f i) (g i) y
    rw [Real.norm_of_nonneg (hF_nn _), stochNgnIter_succ]
    change TauCeti.finiteSumObj f (ngnStep σ (f i) (g i) y) ≤ C * TauCeti.finiteSumObj f y
    have hfi_le : f i y ≤ (N : ℝ) * TauCeti.finiteSumObj f y := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hsingle : f i y ≤ ∑ j : Fin N, f j y :=
        Finset.single_le_sum (fun j _ ↦ hf_nonneg j y) (Finset.mem_univ i)
      rw [TauCeti.finiteSumObj_def, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      exact hsingle
    have hgi_sq : ‖g i y‖ ^ 2 ≤ 2 * L * (N : ℝ) * TauCeti.finiteSumObj f y := by
      calc ‖g i y‖ ^ 2
          ≤ 2 * L * f i y := norm_grad_sq_le_two_mul_of_nonneg (hsmooth i) (hf_nonneg i) y
        _ ≤ 2 * L * ((N : ℝ) * TauCeti.finiteSumObj f y) :=
              mul_le_mul_of_nonneg_left hfi_le (by positivity)
        _ = 2 * L * (N : ℝ) * TauCeti.finiteSumObj f y := by ring
    have hgF_sq : ‖TauCeti.finiteSumGrad g y‖ ^ 2 ≤ 2 * L * TauCeti.finiteSumObj f y :=
      norm_grad_sq_le_two_mul_of_nonneg hF_smooth hF_nn y
    have hγ_nn : 0 ≤ γ := ngnStepsize_nonneg hσ (hf_nonneg i y) (g i)
    have hγ_le : γ ≤ σ := ngnStepsize_le hσ (hf_nonneg i y) (g i)
    have hquad := hF_smooth.apply_le_add_inner_add_div_norm_sq y (ngnStep σ (f i) (g i) y)
    have hstep_sub : ngnStep σ (f i) (g i) y - y = -(γ • g i y) := by
      rw [ngnStep_def, sub_sub_cancel_left]
    rw [hstep_sub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ_nn, mul_pow] at hquad
    have hin : -(γ * ⟪TauCeti.finiteSumGrad g y, g i y⟫) ≤
        (σ / 2) * (‖TauCeti.finiteSumGrad g y‖ ^ 2 + ‖g i y‖ ^ 2) := by
      have hcs : |⟪TauCeti.finiteSumGrad g y, g i y⟫| ≤
          ‖TauCeti.finiteSumGrad g y‖ * ‖g i y‖ := abs_real_inner_le_norm _ _
      have hneg_le : -(γ * ⟪TauCeti.finiteSumGrad g y, g i y⟫) ≤
          γ * |⟪TauCeti.finiteSumGrad g y, g i y⟫| := by
        have h := neg_le_abs ⟪TauCeti.finiteSumGrad g y, g i y⟫
        have hmul := mul_le_mul_of_nonneg_left h hγ_nn
        linarith
      have h1 : γ * |⟪TauCeti.finiteSumGrad g y, g i y⟫| ≤
          σ * (‖TauCeti.finiteSumGrad g y‖ * ‖g i y‖) :=
        mul_le_mul hγ_le hcs (abs_nonneg _) hσ
      have ham : ‖TauCeti.finiteSumGrad g y‖ * ‖g i y‖ ≤
          (‖TauCeti.finiteSumGrad g y‖ ^ 2 + ‖g i y‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖TauCeti.finiteSumGrad g y‖ - ‖g i y‖)]
      have h2 := mul_le_mul_of_nonneg_left ham hσ
      linarith
    have hsq_term : L / 2 * (γ ^ 2 * ‖g i y‖ ^ 2) ≤ L / 2 * σ ^ 2 * ‖g i y‖ ^ 2 := by
      have hγ2 : γ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hγ_nn hγ_le 2
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hγ2 (sq_nonneg ‖g i y‖)) (div_nonneg hL zero_le_two)
      linarith
    have hin_bound : (σ / 2) * (‖TauCeti.finiteSumGrad g y‖ ^ 2 + ‖g i y‖ ^ 2) ≤
        (L * σ * (1 + (N : ℝ))) * TauCeti.finiteSumObj f y := by
      have hsum_sq := add_le_add hgF_sq hgi_sq
      have hmul := mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hσ zero_le_two)
      linarith
    have hsq_bound : L / 2 * σ ^ 2 * ‖g i y‖ ^ 2 ≤
        (L ^ 2 * σ ^ 2 * (N : ℝ)) * TauCeti.finiteSumObj f y := by
      have hmul := mul_le_mul_of_nonneg_left hgi_sq
        (mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg σ))
      linarith
    dsimp only [C]
    linarith

end ObjIntegrabilityPropagation

end StochasticTrajectories

end Papers.arxiv_2407_04358

end
