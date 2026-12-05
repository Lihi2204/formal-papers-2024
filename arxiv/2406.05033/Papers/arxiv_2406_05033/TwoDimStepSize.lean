/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2406_05033.CitedAnalysis
public import Papers.arxiv_2406_05033.Errata
public import Papers.arxiv_2406_05033.Setup
public import Papers.arxiv_2406_05033.TwoDimPerturbed

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2406_05033.ToyDataset
import Papers.arxiv_2406_05033.TwoDimAxis
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-Dimensional Perturbed Objective, Minimizer, and Step-Size Regularity

Formalizes the two-direction perturbed objective `perturbedLoss2D`, strict convexity under
full-rank features, `C^1` regularity of the perturbed minimizer `perturbedMinimizer2D`, the
closed-form `2 × 2` largest Hermitian eigenvalue formula, and continuity/`C^1` regularity of the
perturbed step size `perturbedStepSize2D`.

## Main declarations

* `perturbedLoss2D`, `twoDimOffKink`: two-direction perturbed empirical loss and the repaired
  off-kink domain excluding both `ε = 0 ∧ ⟪p, w⟫_ℝ = 0` and `ε = 0 ∧ ⟪q, w⟫_ℝ = 0`.
* `classificationLoss_strictConvex_of_fullRank`, `perturbedLoss2D_strictConvex`: strict convexity
  and Hessian positive definiteness under full-rank features and binary labels.
* `continuous_perturbation_wstar_epsilon_2d`: global existence, uniqueness, continuity, and `C^1`
  smoothness of `wstarFn ε` on `ℝ` when `0 < ⟪p, wstar⟫_ℝ` and `0 < ⟪q, wstar⟫_ℝ`.
* `eigenvalues₀_zero_symm_fin2`, `perturbedStepSize2D`, `perturbed_stepsize_2d`,
  `perturbedStepSize2D_contDiffAt_zero_of_deriv3_decay`,
  `perturbedStepSize2D_contDiff_of_deriv3_decay`: closed-form `2 × 2` max eigenvalue and
  step-size regularity.

## Source correspondence & formalization notes

Read against `sections/appendix/app-2d-proofs.tex`
(`arXiv:2406.05033v3`): `\label{lemma:continuous-perturbation-wstar-epsilon-2d}`,
`\label{lemma:perturbed-stepsize-2d}`. See `Papers.arxiv_2406_05033.Errata` and
`Papers/arxiv_2406_05033/README.md` (`## Formalization Notes`) for the tilted normal
`p = (s, -1)ᵀ` and `|z|^(5/2) ℓ'''(z) → 0` tail decay at `ε = 0`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Two-Dimensional Perturbed Objective, Convexity, and Off-Kink Calculus -/

/-- Repaired off-kink domain excluding both `ε = 0 ∧ ⟪p, w⟫_ℝ = 0` and
`ε = 0 ∧ ⟪q, w⟫_ℝ = 0`. -/
def twoDimOffKink (p q : EuclideanSpace ℝ (Fin 2)) : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {r : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0)} ∩
    {r : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (r.1 = 0 ∧ ⟪q, r.2⟫_ℝ = 0)}

theorem twoDimOffKink_def (p q : EuclideanSpace ℝ (Fin 2)) :
    twoDimOffKink p q = {r : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0)} ∩
      {r : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (r.1 = 0 ∧ ⟪q, r.2⟫_ℝ = 0)} := by rfl

theorem mem_twoDimOffKink_iff (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ × EuclideanSpace ℝ (Fin 2)) :
    r ∈ twoDimOffKink p q ↔ ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0) ∧ ¬ (r.1 = 0 ∧ ⟪q, r.2⟫_ℝ = 0) := by
  exact Iff.rfl

private lemma isOpen_singleOffKink (p : EuclideanSpace ℝ (Fin 2)) :
    IsOpen {r : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0)} := by
  have heq : {r : ℝ × EuclideanSpace ℝ (Fin 2) | ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0)} =
      {r | r.1 ≠ 0} ∪ {r | ⟪p, r.2⟫_ℝ ≠ 0} := by ext r; by_cases h : r.1 = 0 <;> simp [h]
  rw [heq]; exact (isOpen_ne.preimage continuous_fst).union
    (isOpen_ne.preimage (continuous_const.inner continuous_snd))

theorem isOpen_twoDimOffKink (p q : EuclideanSpace ℝ (Fin 2)) : IsOpen (twoDimOffKink p q) :=
  (isOpen_singleOffKink p).inter (isOpen_singleOffKink q)

/-- Two-direction perturbed empirical classification objective in `ℝ^2`:
`L(w) + c₁ * ellEps2D ℓ p ε w + c₂ * ellEps2D ℓ q ε w`. -/
def perturbedLoss2D (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  classificationLoss ℓ x y w + c₁ * ellEps2D ℓ p ε w + c₂ * ellEps2D ℓ q ε w

theorem perturbedLoss2D_def (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedLoss2D ℓ x y p q c₁ c₂ ε w =
      classificationLoss ℓ x y w + c₁ * ellEps2D ℓ p ε w + c₂ * ellEps2D ℓ q ε w := by rfl

theorem perturbedLoss2D_apply (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedLoss2D ℓ x y p q c₁ c₂ ε w =
      classificationLoss ℓ x y w + c₁ * ellEps2D ℓ p ε w + c₂ * ellEps2D ℓ q ε w := by rfl

/-- Joint continuity of `(ε, w) ↦ perturbedLoss2D ℓ x y p q c₁ c₂ ε w` on `ℝ × ℝ^2`. -/
theorem perturbedLoss2D_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) :
    Continuous (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      perturbedLoss2D ℓ x y p q c₁ c₂ r.1 r.2) :=
  (((classificationLoss_contDiff_two hℓ.contDiff_two x y).continuous.comp continuous_snd).add
    (continuous_const.mul (ellEps2D_continuous hℓ p))).add
    (continuous_const.mul (ellEps2D_continuous hℓ q))

/-- Global convexity of `classificationLoss ℓ x y` for any `IndividualLossAssumption ℓ`. -/
theorem classificationLoss_convexOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (classificationLoss ℓ x y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [classificationLoss_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, ℓ (-y i * ⟪a • u + b • v, x i⟫_ℝ) ≤
      a * ∑ i : Fin n, ℓ (-y i * ⟪u, x i⟫_ℝ) + b * ∑ i : Fin n, ℓ (-y i * ⟪v, x i⟫_ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show -y i * ⟪a • u + b • v, x i⟫_ℝ = a * (-y i * ⟪u, x i⟫_ℝ) + b * (-y i * ⟪v, x i⟫_ℝ)
      by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring]
    simpa only [smul_eq_mul] using hℓ.strictConvex.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab
  simpa only [mul_add, mul_left_comm] using
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))

/-- Global convexity of `perturbedLoss2D ℓ x y p q c₁ c₂ ε` in `w` for `c₁, c₂ ≥ 0`. -/
theorem perturbedLoss2D_convexOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ε : ℝ) :
    ConvexOn ℝ Set.univ (perturbedLoss2D ℓ x y p q c₁ c₂ ε) := by
  rw [show perturbedLoss2D ℓ x y p q c₁ c₂ ε = (classificationLoss ℓ x y +
    fun w ↦ c₁ • ellEps2D ℓ p ε w) + fun w ↦ c₂ • ellEps2D ℓ q ε w from
    funext fun w ↦ by simp [Pi.add_apply, perturbedLoss2D_apply]]
  exact ((classificationLoss_convexOn hℓ x y).add
    ((ellEps2D_convexOn_w hℓ p ε).smul hc₁)).add ((ellEps2D_convexOn_w hℓ q ε).smul hc₂)

private lemma exists_inner_ne_zero_of_fullRank {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsFullRankFeatures x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : ∃ i : Fin n, ⟪v, x i⟫_ℝ ≠ 0 := by
  by_contra hnot; push Not at hnot
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤
      LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← (isFullRankFeatures_iff x).1 hx]
    exact Submodule.span_le.2 fun _ ⟨i, hi⟩ ↦ by subst hi; simp [LinearMap.mem_ker, hnot i]
  have hm := htop (Submodule.mem_top : v ∈ ⊤)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    inner_self_eq_zero] at hm; exact hv hm

private lemma classificationLoss_inner_hessian_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (symmHessianMatrix (classificationLoss ℓ x y) w).toEuclideanLin v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) * (y i * ⟪v, x i⟫_ℝ) ^ 2 := by
  have hlin : ∀ i : Fin n, y i * ⟪v, x i⟫_ℝ = ∑ j : Fin d, y i * (x i).ofLp j * v.ofLp j :=
    fun i ↦ by
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.inner_apply]; ring
  rw [PiLp.inner_apply]
  calc ∑ j : Fin d, ⟪v.ofLp j,
          ((symmHessianMatrix (classificationLoss ℓ x y) w).toEuclideanLin v).ofLp j⟫_ℝ
      = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) *
          ((y i * (x i).ofLp j * v.ofLp j) * (y i * (x i).ofLp k * v.ofLp k)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Real.inner_apply, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two hℓ.differentiable_deriv]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, (n : ℝ)⁻¹ * deriv (deriv ℓ) (-y i * ⟪w, x i⟫_ℝ) *
          (∑ j : Fin d, y i * (x i).ofLp j * v.ofLp j) ^ 2 := by
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = _ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hlin i, mul_assoc]

/-- Positive definiteness of the Hessian of `classificationLoss ℓ x y` under `0 < n`, binary
labels, and full-rank features. -/
theorem classificationLoss_hessian_posDef_of_fullRank {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    (w : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, (symmHessianMatrix (classificationLoss ℓ x y) w).toEuclideanLin v⟫_ℝ := by
  rw [classificationLoss_inner_hessian_eq hℓ x y w v]
  obtain ⟨i₀, hi₀⟩ := exists_inner_ne_zero_of_fullRank hx hv
  have hy₀ : y i₀ ≠ 0 := by rcases hy i₀ with h | h <;> simp [h]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) (Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hℓ.deriv2_pos _).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hℓ.deriv2_pos _) (sq_pos_of_ne_zero (mul_ne_zero hy₀ hi₀))⟩)

/-- Global strict convexity of `classificationLoss ℓ x y` and positive definiteness of its Hessian
under `0 < n`, binary labels, and full-rank features. -/
theorem classificationLoss_strictConvex_of_fullRank {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x) :
    StrictConvexOn ℝ Set.univ (classificationLoss ℓ x y) ∧
      ∀ (w v : EuclideanSpace ℝ (Fin d)), v ≠ 0 →
        0 < ⟪v, (symmHessianMatrix (classificationLoss ℓ x y) w).toEuclideanLin v⟫_ℝ := by
  refine ⟨⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩,
    fun w v hv ↦ classificationLoss_hessian_posDef_of_fullRank hℓ hn hy hx w hv⟩
  rw [classificationLoss_apply, classificationLoss_apply, classificationLoss_apply]
  obtain ⟨i₀, hi₀⟩ := exists_inner_ne_zero_of_fullRank hx (sub_ne_zero.2 huv)
  have hy₀ : y i₀ ≠ 0 := by rcases hy i₀ with h | h <;> simp [h]
  have hne : -y i₀ * ⟪u, x i₀⟫_ℝ ≠ -y i₀ * ⟪v, x i₀⟫_ℝ := fun heq ↦ hi₀ <| by
    rw [inner_sub_left]; exact (mul_eq_zero.1 (by linarith)).resolve_left (neg_ne_zero.2 hy₀)
  have hlin : ∀ i : Fin n, -y i * ⟪a • u + b • v, x i⟫_ℝ =
      a * (-y i * ⟪u, x i⟫_ℝ) + b * (-y i * ⟪v, x i⟫_ℝ) := fun i ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hlt : ℓ (-y i₀ * ⟪a • u + b • v, x i₀⟫_ℝ) <
      a * ℓ (-y i₀ * ⟪u, x i₀⟫_ℝ) + b * ℓ (-y i₀ * ⟪v, x i₀⟫_ℝ) := by
    rw [hlin i₀]
    simpa only [smul_eq_mul] using hℓ.strictConvex.2 (mem_univ _) (mem_univ _) hne ha hb hab
  have hsum : ∑ i : Fin n, ℓ (-y i * ⟪a • u + b • v, x i⟫_ℝ) <
      ∑ i : Fin n, (a * ℓ (-y i * ⟪u, x i⟫_ℝ) + b * ℓ (-y i * ⟪v, x i⟫_ℝ)) :=
    Finset.sum_lt_sum (fun i _ ↦ by
      rw [hlin i]; simpa only [smul_eq_mul] using
        hℓ.strictConvex.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab)
      ⟨i₀, Finset.mem_univ i₀, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [smul_eq_mul]; linarith [mul_lt_mul_of_pos_left hsum (inv_pos.2 (Nat.cast_pos.2 hn))]

/-- Global strict convexity of `perturbedLoss2D ℓ x y p q c₁ c₂ ε` for all `ε` when `0 < n`,
binary `y`, full-rank `x`, and `0 ≤ c₁, c₂`. -/
theorem perturbedLoss2D_strictConvex {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    (p q : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ε : ℝ) :
    StrictConvexOn ℝ Set.univ (perturbedLoss2D ℓ x y p q c₁ c₂ ε) := by
  rw [show perturbedLoss2D ℓ x y p q c₁ c₂ ε = (classificationLoss ℓ x y +
    fun w ↦ c₁ • ellEps2D ℓ p ε w) + fun w ↦ c₂ • ellEps2D ℓ q ε w from
    funext fun w ↦ by simp [Pi.add_apply, perturbedLoss2D_apply]]
  exact ((classificationLoss_strictConvex_of_fullRank hℓ hn hy hx).1.add_convexOn
    ((ellEps2D_convexOn_w hℓ p ε).smul hc₁)).add_convexOn ((ellEps2D_convexOn_w hℓ q ε).smul hc₂)

/-- `HasGradientAt` formula for `perturbedLoss2D` on `twoDimOffKink p q`. -/
theorem perturbedLoss2D_hasGradientAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hr : (ε, w) ∈ twoDimOffKink p q) :
    HasGradientAt (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (gradient (classificationLoss ℓ x y) w +
        c₁ • (ellEps2D_du ℓ p ε w • p) + c₂ • (ellEps2D_du ℓ q ε w • q)) w := by
  have hL := hasGradientAt_iff_hasFDerivAt.mp ((classificationLoss_contDiff_two hℓ.contDiff_two
    x y).differentiable (by norm_num) w).hasGradientAt
  have hp := (hasGradientAt_iff_hasFDerivAt.mp (ellEps2D_hasGradientAt hℓ p hr.1)).const_mul c₁
  have hq := (hasGradientAt_iff_hasFDerivAt.mp (ellEps2D_hasGradientAt hℓ q hr.2)).const_mul c₂
  refine hasGradientAt_iff_hasFDerivAt.mpr (((hL.fun_add hp).fun_add hq).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_add_left, real_inner_smul_left]

/-- Gradient formula for `perturbedLoss2D` on `twoDimOffKink p q`. -/
theorem perturbedLoss2D_gradient_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hr : (ε, w) ∈ twoDimOffKink p q) :
    gradient (perturbedLoss2D ℓ x y p q c₁ c₂ ε) w =
      gradient (classificationLoss ℓ x y) w +
        c₁ • (ellEps2D_du ℓ p ε w • p) + c₂ • (ellEps2D_du ℓ q ε w • q) :=
  (perturbedLoss2D_hasGradientAt hℓ x y p q c₁ c₂ hr).gradient

private lemma contDiffAt_two_ellEps2D_of_offKink {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hp : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) : ContDiffAt ℝ 2 (ellEps2D ℓ p ε) w := by
  by_cases hε : ε = 0
  · subst hε; rcases lt_or_gt_of_ne (fun h ↦ hp ⟨rfl, h⟩) with hlt | hgt
    · refine (innerSL ℝ p).contDiff.neg.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (innerSL ℝ p).continuous continuous_const).mem_nhds hlt] with x hx
      rw [ellEps2D_zero, innerSL_apply_apply, max_eq_left (neg_pos.2 (by simpa using hx)).le]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (innerSL ℝ p).continuous).mem_nhds hgt] with x hx
      rw [ellEps2D_zero, max_eq_right (neg_nonpos.2 (by simpa [innerSL_apply_apply] using hx.le))]
  · exact ((ellEps2D_contDiff_of_ne_zero hℓ p hε).of_le (by norm_num)).contDiffAt

/-- Spatial `C^2` regularity of `perturbedLoss2D` at every point of `twoDimOffKink p q`. -/
theorem perturbedLoss2D_contDiffAt_two {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hr : (ε, w) ∈ twoDimOffKink p q) :
    ContDiffAt ℝ 2 (perturbedLoss2D ℓ x y p q c₁ c₂ ε) w :=
  (((classificationLoss_contDiff_two hℓ.contDiff_two x y).contDiffAt).add
    (contDiffAt_const.mul (contDiffAt_two_ellEps2D_of_offKink hℓ p hr.1))).add
    (contDiffAt_const.mul (contDiffAt_two_ellEps2D_of_offKink hℓ q hr.2))

theorem classificationLoss_gradient_contDiff_two {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : ContDiff ℝ 2 (gradient (classificationLoss ℓ x y)) := by
  rw [show gradient (classificationLoss ℓ x y) = fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
      deriv ℓ (innerSL ℝ (-y i • x i) w) • (-y i • x i) from funext fun w ↦ by
    rw [(classificationLoss_hasGradientAt hℓ.differentiable x y w).gradient]
    simp only [innerSL_apply_apply, real_inner_comm, real_inner_smul_right, neg_smul, smul_neg,
      inner_neg_left, neg_mul]]
  exact (ContDiff.sum fun i _ ↦ (hℓ.contDiff_deriv_two.comp
    (innerSL ℝ (-y i • x i)).contDiff).smul contDiff_const).const_smul (n : ℝ)⁻¹

theorem symmHessianMatrix_toEuclideanCLM_eq_fderiv_gradient {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f w) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix f w) = fderiv ℝ (gradient f) w := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  ext v k
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext m; simp [Pi.single_apply]
  rw [Matrix.toEuclideanCLM_apply_apply]; conv_rhs => rw [hv, map_sum]
  rw [WithLp.ofLp_sum]; simp only [Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : symmHessianMatrix f w k j = symmHessianMatrix f w j k := by
    simpa [Matrix.conjTranspose_apply, star_trivial] using
      congr_fun (congr_fun (symmHessianMatrix_isHermitian f w).eq j) k
  rw [← Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k,
    ← symmHessianMatrix_eq_hessianMatrix hf, hsym, mul_comm]

private lemma ellEps2D_du_smul_hasFDerivAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hp : ¬ (ε = 0 ∧ ⟪p, w⟫_ℝ = 0)) :
    HasFDerivAt (fun u ↦ ellEps2D_du ℓ p ε u • p)
      (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ • (innerSL ℝ p).smulRight p) w :=
  (ellEps2D_hasFDerivAt_gradient hℓ p hp).congr_of_eventuallyEq (by
    filter_upwards [((isOpen_singleOffKink p).preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hp] with u hu
    exact (ellEps2D_gradient_eq hℓ p hu).symm)

theorem perturbedLoss2D_hasFDerivAt_gradient_rhs {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ)
    {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)} (hr : (ε, w) ∈ twoDimOffKink p q) :
    HasFDerivAt (fun u ↦ gradient (classificationLoss ℓ x y) u +
        c₁ • (ellEps2D_du ℓ p ε u • p) + c₂ • (ellEps2D_du ℓ q ε u • q))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w) +
        c₁ • (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ • (innerSL ℝ p).smulRight p) +
        c₂ • (ellEpsHessScale ℓ ε ⟪q, w⟫_ℝ • (innerSL ℝ q).smulRight q)) w := by
  have hL : HasFDerivAt (gradient (classificationLoss ℓ x y))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w)) w := by
    rw [symmHessianMatrix_toEuclideanCLM_eq_fderiv_gradient
      (classificationLoss_contDiff_two hℓ.contDiff_two x y).contDiffAt]
    exact ((classificationLoss_gradient_contDiff_two hℓ x y).differentiable
      (by norm_num) w).hasFDerivAt
  exact (hL.fun_add ((ellEps2D_du_smul_hasFDerivAt hℓ p hr.1).const_smul c₁)).fun_add
    ((ellEps2D_du_smul_hasFDerivAt hℓ q hr.2).const_smul c₂)

/-- Spatial Hessian entry formula for `perturbedLoss2D` on `twoDimOffKink p q`. -/
theorem perturbedLoss2D_symmHessianMatrix_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hr : (ε, w) ∈ twoDimOffKink p q) (j k : Fin 2) :
    symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε) w j k =
      symmHessianMatrix (classificationLoss ℓ x y) w j k +
        c₁ * (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ * p.ofLp j * p.ofLp k) +
        c₂ * (ellEpsHessScale ℓ ε ⟪q, w⟫_ℝ * q.ofLp j * q.ofLp k) := by
  have hcd := perturbedLoss2D_contDiffAt_two hℓ x y p q c₁ c₂ hr
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (perturbedLoss2D ℓ x y p q c₁ c₂ ε)) w :=
    (hcd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hfd := (perturbedLoss2D_hasFDerivAt_gradient_rhs hℓ x y p q c₁ c₂ hr).congr_of_eventuallyEq
    (by filter_upwards [((isOpen_twoDimOffKink p q).preimage
          (continuous_const.prodMk continuous_id)).mem_nhds hr] with u hu
        exact perturbedLoss2D_gradient_eq hℓ x y p q c₁ c₂ hu)
  rw [symmHessianMatrix_eq_hessianMatrix hcd,
    Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hfd.fderiv]
  simp only [add_apply, smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, Matrix.toEuclideanCLM_apply_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right, starRingEnd_apply,
    star_trivial]
  have hsym : symmHessianMatrix (classificationLoss ℓ x y) w k j =
      symmHessianMatrix (classificationLoss ℓ x y) w j k := by
    simpa [Matrix.conjTranspose_apply, star_trivial] using congr_fun
      (congr_fun (symmHessianMatrix_isHermitian (classificationLoss ℓ x y) w).eq j) k
  simp [hsym]; ring

/-! ### 2. Perturbed Minimizer Regularity in 2D -/

private lemma ellEpsHessScale_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (ε u : ℝ) :
    0 ≤ ellEpsHessScale ℓ ε u := by
  by_cases hε : ε = 0
  · subst hε; rw [ellEpsHessScale_zero]
  · rw [ellEpsHessScale_of_ne_zero ℓ hε u]; positivity [hℓ.deriv2_pos (-u / ε ^ 2)]

private lemma lt_of_isMinOn_of_ne {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hstrict : StrictConvexOn ℝ Set.univ f) {w₀ : E} (hw₀ : IsMinOn f Set.univ w₀)
    {w : E} (hne : w ≠ w₀) : f w₀ < f w :=
  lt_of_le_of_ne (hw₀ (mem_univ w)) fun heq ↦ hne (hstrict.eq_of_isMinOn
    (fun z hz ↦ by rw [← heq]; exact hw₀ hz) hw₀ (mem_univ w) (mem_univ w₀))

/-- Unique global minimizer `w*_ε` of `perturbedLoss2D ℓ x y p q c₁ c₂ ε`. -/
def perturbedMinimizer2D (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Classical.epsilon (fun w ↦ IsMinOn (perturbedLoss2D ℓ x y p q c₁ c₂ ε) Set.univ w)

theorem perturbedMinimizer2D_def (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ε : ℝ) :
    perturbedMinimizer2D ℓ x y p q c₁ c₂ ε =
      Classical.epsilon (fun w ↦ IsMinOn (perturbedLoss2D ℓ x y p q c₁ c₂ ε) Set.univ w) := by
  rfl

private lemma exists_isMinOn_ge_coercive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {f₀ f : E → ℝ} (hf₀_cont : Continuous f₀) (hf₀_strict : StrictConvexOn ℝ Set.univ f₀)
    {wstar : E} (hmin : IsMinOn f₀ Set.univ wstar)
    (hf_cont : Continuous f) (hle : ∀ w : E, f₀ w ≤ f w) : ∃ w₀ : E, IsMinOn f Set.univ w₀ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_sphere wstar 1).exists_isMinOn
    ⟨wstar + ‖e‖⁻¹ • e, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 he)]⟩
    hf₀_cont.continuousOn
  have hΔ : 0 < f₀ u - f₀ wstar := sub_pos.2 (lt_of_isMinOn_of_ne hf₀_strict hmin fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem)
  let R : ℝ := max 1 ((f wstar - f₀ wstar) / (f₀ u - f₀ wstar))
  have hK_comp : IsCompact {w : E | f w ≤ f wstar} :=
    (isCompact_closedBall wstar R).of_isClosed_subset
      (isClosed_le hf_cont continuous_const) fun w (hw : f w ≤ f wstar) ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]; rcases le_or_gt ‖w - wstar‖ 1 with h1 | h1
        · exact h1.trans (le_max_left _ _)
        · have hw_pos : 0 < ‖w - wstar‖ := zero_lt_one.trans h1
          let t : ℝ := ‖w - wstar‖⁻¹
          have hu_sph : (1 - t) • wstar + t • w ∈ Metric.sphere wstar 1 := by
            rw [Metric.mem_sphere, dist_eq_norm, show (1 - t) • wstar + t • w - wstar =
              t • (w - wstar) by rw [sub_smul, one_smul, smul_sub]; abel, norm_smul,
              Real.norm_of_nonneg (inv_pos.2 hw_pos).le, inv_mul_cancel₀ hw_pos.ne']
          have hconv := hf₀_strict.convexOn.2 (mem_univ wstar) (mem_univ w)
            (sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)) (inv_pos.2 hw_pos).le (sub_add_cancel 1 t)
          simp only [smul_eq_mul] at hconv
          have hmul := mul_le_mul_of_nonneg_left (show f₀ u - f₀ wstar ≤ t * (f₀ w - f₀ wstar) by
            linarith [(hu_min hu_sph).trans hconv]) hw_pos.le
          dsimp only [t] at hmul; rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul] at hmul
          exact ((le_div_iff₀ hΔ).2 (by linarith [hle w])).trans (le_max_right _ _)
  obtain ⟨w₀, _, hw₀⟩ := hK_comp.exists_isMinOn ⟨wstar, (le_rfl : f wstar ≤ f wstar)⟩
    hf_cont.continuousOn
  exact ⟨w₀, fun w _ ↦ if hwK : w ∈ {w : E | f w ≤ f wstar} then hw₀ hwK else
    (hw₀ (le_rfl : f wstar ≤ f wstar)).trans (lt_of_not_ge hwK).le⟩

/-- Existence and uniqueness of the global minimizer of `perturbedLoss2D ℓ x y p q c₁ c₂ ε`
for every `ε : ℝ` via compact-sphere coercivity. -/
theorem perturbedLoss2D_minimizer_existsUnique {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    (p q : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ε : ℝ) :
    ∃! w : EuclideanSpace ℝ (Fin 2), IsMinOn (perturbedLoss2D ℓ x y p q c₁ c₂ ε) Set.univ w := by
  obtain ⟨w₀, hw₀⟩ := exists_isMinOn_ge_coercive
    (classificationLoss_contDiff_two hℓ.contDiff_two x y).continuous
    (classificationLoss_strictConvex_of_fullRank hℓ hn hy hx).1 hmin
    ((perturbedLoss2D_continuous hℓ x y p q c₁ c₂).comp (continuous_const.prodMk continuous_id))
    fun w ↦ by dsimp only [Function.comp_def, id_eq]; rw [perturbedLoss2D_apply]; linarith
      [mul_nonneg hc₁ (ellEps2D_nonneg hℓ p ε w), mul_nonneg hc₂ (ellEps2D_nonneg hℓ q ε w)]
  exact ⟨w₀, hw₀, fun w hw ↦ (perturbedLoss2D_strictConvex hℓ hn hy hx p q hc₁ hc₂ ε).eq_of_isMinOn
    hw hw₀ (mem_univ w) (mem_univ w₀)⟩

theorem perturbedMinimizer2D_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    (p q : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ε : ℝ) :
    IsMinOn (perturbedLoss2D ℓ x y p q c₁ c₂ ε) Set.univ
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) :=
  Classical.epsilon_spec
    (perturbedLoss2D_minimizer_existsUnique hℓ hn hy hx hmin p q hc₁ hc₂ ε).exists

theorem perturbedMinimizer2D_eq_of_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    (p q : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : IsMinOn (perturbedLoss2D ℓ x y p q c₁ c₂ ε) Set.univ w) :
    perturbedMinimizer2D ℓ x y p q c₁ c₂ ε = w :=
  (perturbedLoss2D_strictConvex hℓ hn hy hx p q hc₁ hc₂ ε).eq_of_isMinOn
    (perturbedMinimizer2D_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂ ε) hw (mem_univ _) (mem_univ _)

theorem perturbedMinimizer2D_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    perturbedMinimizer2D ℓ x y p q c₁ c₂ 0 = wstar := by
  refine perturbedMinimizer2D_eq_of_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂ fun w _ ↦ ?_
  change perturbedLoss2D ℓ x y p q c₁ c₂ 0 wstar ≤ perturbedLoss2D ℓ x y p q c₁ c₂ 0 w
  rw [perturbedLoss2D_apply, perturbedLoss2D_apply, ellEps2D_zero, ellEps2D_zero,
    max_eq_right (neg_nonpos.2 hp.le), max_eq_right (neg_nonpos.2 hq.le), mul_zero, mul_zero,
    add_zero, add_zero]
  have hw_min : classificationLoss ℓ x y wstar ≤ classificationLoss ℓ x y w := hmin (mem_univ w)
  linarith [mul_nonneg hc₁ (ellEps2D_nonneg hℓ p 0 w), mul_nonneg hc₂ (ellEps2D_nonneg hℓ q 0 w)]

private lemma perturbedMinimizer2D_mem_twoDimOffKink {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ε : ℝ) :
    (ε, perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) ∈ twoDimOffKink p q := by
  by_cases hε : ε = 0
  · subst hε; rw [perturbedMinimizer2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂]
    exact ⟨fun h ↦ hp.ne' h.2, fun h ↦ hq.ne' h.2⟩
  · exact ⟨fun h ↦ hε h.1, fun h ↦ hε h.1⟩

private lemma continuous_argmin_of_strictConvex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : ℝ × E → ℝ} (hF_cont : Continuous F)
    (hconv : ∀ ε : ℝ, ConvexOn ℝ Set.univ (fun w ↦ F (ε, w)))
    (hstrict : ∀ ε : ℝ, StrictConvexOn ℝ Set.univ (fun w ↦ F (ε, w)))
    {wfn : ℝ → E} (hmin : ∀ ε : ℝ, IsMinOn (fun w ↦ F (ε, w)) Set.univ (wfn ε)) :
    Continuous wfn := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  rw [continuous_iff_continuousAt]; intro ε₀; rw [Metric.continuousAt_iff]; intro δ hδ
  let w₀ := wfn ε₀; let φ : ℝ × E → ℝ := fun r ↦ F (r.1, r.2) - F (r.1, w₀)
  have hφ_cont : Continuous φ := hF_cont.sub (hF_cont.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨u_min, hu_mem, hu_min⟩ := (isCompact_sphere w₀ δ).exists_isMinOn
    ⟨w₀ + δ • (‖e‖⁻¹ • e), by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 he), Real.norm_of_nonneg hδ.le]⟩
    (hφ_cont.comp ((continuous_const (y := ε₀)).prodMk continuous_id)).continuousOn
  have hu_ne : u_min ≠ w₀ := fun h0 ↦ hδ.ne
    (by rw [Metric.mem_sphere, h0, dist_self] at hu_mem; exact hu_mem)
  have hgap : 0 < φ (ε₀, u_min) := sub_pos.2 (lt_of_isMinOn_of_ne (hstrict ε₀) (hmin ε₀) hu_ne)
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_Icc (a := ε₀ - 1) (b := ε₀ + 1)).prod
      (isCompact_sphere w₀ δ)).uniformContinuousOn_of_continuous hφ_cont.continuousOn)
    (φ (ε₀, u_min) / 2) (half_pos hgap)
  refine ⟨min 1 r, lt_min zero_lt_one hr_pos, fun {ε} hε ↦ ?_⟩
  rw [Real.dist_eq] at hε; have hε_1 := abs_sub_lt_iff.1 (hε.trans_le (min_le_left 1 r))
  by_contra hnot; change wfn ε ∉ Metric.ball w₀ δ at hnot
  rw [Metric.mem_ball, dist_eq_norm] at hnot; push Not at hnot
  have hw_pos : 0 < ‖wfn ε - w₀‖ := lt_of_lt_of_le hδ hnot
  let t : ℝ := δ / ‖wfn ε - w₀‖; have ht_pos : 0 < t := div_pos hδ hw_pos
  have hu_sph : (1 - t) • w₀ + t • wfn ε ∈ Metric.sphere w₀ δ := by
    rw [Metric.mem_sphere, dist_eq_norm, show (1 - t) • w₀ + t • wfn ε - w₀ = t • (wfn ε - w₀)
      by rw [sub_smul, one_smul, smul_sub]; abel, norm_smul,
      Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ δ hw_pos.ne']
  have huc := hr_uc (ε, _) ⟨⟨by linarith, by linarith⟩, hu_sph⟩ (ε₀, _)
    ⟨⟨by linarith, by linarith⟩, hu_sph⟩
    (by rw [Prod.dist_eq, dist_self]; exact max_lt (lt_of_lt_of_le hε (min_le_right 1 r)) hr_pos)
  rw [Real.dist_eq, abs_sub_lt_iff] at huc
  have hconv' := (hconv ε).2 (mem_univ w₀) (mem_univ (wfn ε))
    (sub_nonneg.2 ((div_le_one hw_pos).2 hnot)) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv'
  have hum : φ (ε₀, u_min) ≤ φ (ε₀, (1 - t) • w₀ + t • wfn ε) := hu_min hu_sph
  have hmul_m : t * F (ε, wfn ε) ≤ t * F (ε, w₀) :=
    mul_le_mul_of_nonneg_left (hmin ε (mem_univ w₀)) ht_pos.le
  dsimp only [φ] at huc hum hgap; linarith

private lemma convexOn_isMinOn_of_hasGradientAt_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {w₀ : E} (hg : HasGradientAt f 0 w₀) :
    IsMinOn f Set.univ w₀ := fun y _ ↦ by
  change f w₀ ≤ f y; let h : ℝ → ℝ := fun t ↦ f (w₀ + t • (y - w₀))
  have hg0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E 0) (w₀ + (0 : ℝ) • (y - w₀)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hg
  have hd : HasDerivAt h 0 0 := (hg0.comp_hasDerivAt (0 : ℝ) (by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - w₀)).const_add
      w₀)).congr_deriv (by simp)
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (h (0 + t) - h 0) ≤ f y - f w₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv : f ((1 - t) • w₀ + t • y) ≤ (1 - t) * f w₀ + t * f y := by
      simpa only [smul_eq_mul] using
        hf.2 (mem_univ w₀) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hdiff : h t - h 0 ≤ t * (f y - f w₀) := by
      dsimp only [h]; rw [zero_smul, add_zero,
        show w₀ + t • (y - w₀) = (1 - t) • w₀ + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
      linarith
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi 0) fun t (ht : 0 < t) ↦ ht.ne')) hle_ev]

private lemma perturbedMinimizer2D_contDiff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ContDiff ℝ 1 (perturbedMinimizer2D ℓ x y p q c₁ c₂) := by
  let G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦
    gradient (classificationLoss ℓ x y) r.2 +
      c₁ • (ellEps2D_du ℓ p r.1 r.2 • p) + c₂ • (ellEps2D_du ℓ q r.1 r.2 • q)
  have hG_cd : ContDiffOn ℝ 1 G (twoDimOffKink p q) :=
    ((((classificationLoss_gradient_contDiff_two hℓ x y).of_le (by norm_num)).comp
      contDiff_snd).contDiffOn.add ((ellEps2D_du_smul_contDiffOn hℓ p).const_smul c₁ |>.mono
      inter_subset_left)).add ((ellEps2D_du_smul_contDiffOn hℓ q).const_smul c₂ |>.mono
      inter_subset_right)
  rw [contDiff_iff_contDiffAt]; intro ε₀; let w₀ := perturbedMinimizer2D ℓ x y p q c₁ c₂ ε₀
  have hr₀ := perturbedMinimizer2D_mem_twoDimOffKink hℓ hn hy hx hmin hp hq hc₁ hc₂ ε₀
  have hG0 : G (ε₀, w₀) = 0 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ((IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall fun z ↦
      perturbedMinimizer2D_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂ ε₀ (mem_univ z))
      (hasGradientAt_iff_hasFDerivAt.mp (perturbedLoss2D_hasGradientAt hℓ x y p q c₁ c₂ hr₀))).trans
      (map_zero _).symm)
  let A := fderiv ℝ G (ε₀, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  have hinr : HasFDerivAt (fun w ↦ (ε₀, w))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) w₀ := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const ε₀ w₀).prodMk (hasFDerivAt_id w₀)
  have hAB : A = Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w₀) +
      c₁ • (ellEpsHessScale ℓ ε₀ ⟪p, w₀⟫_ℝ • (innerSL ℝ p).smulRight p) +
      c₂ • (ellEpsHessScale ℓ ε₀ ⟪q, w₀⟫_ℝ • (innerSL ℝ q).smulRight q) :=
    (((hG_cd.contDiffAt ((isOpen_twoDimOffKink p q).mem_nhds hr₀)).differentiableAt
      one_ne_zero).hasFDerivAt.comp w₀ hinr).unique
      (perturbedLoss2D_hasFDerivAt_gradient_rhs hℓ x y p q c₁ c₂ hr₀)
  have hinj : Function.Injective A := fun u v huv ↦ by_contra fun hne ↦ by
    have hpos : 0 < ⟪u - v, A (u - v)⟫_ℝ := by
      rw [hAB]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_add_right, real_inner_smul_right, Matrix.toEuclideanCLM_apply]
      have h1 := classificationLoss_hessian_posDef_of_fullRank hℓ hn hy hx w₀ (sub_ne_zero.2 hne)
      rw [show ⟪u - v, p⟫_ℝ = ⟪p, u - v⟫_ℝ from real_inner_comm _ _,
        show ⟪u - v, q⟫_ℝ = ⟪q, u - v⟫_ℝ from real_inner_comm _ _]
      linarith [mul_nonneg hc₁ (mul_nonneg (ellEpsHessScale_nonneg hℓ ε₀ ⟪p, w₀⟫_ℝ)
        (mul_self_nonneg ⟪p, u - v⟫_ℝ)), mul_nonneg hc₂ (mul_nonneg
        (ellEpsHessScale_nonneg hℓ ε₀ ⟪q, w₀⟫_ℝ) (mul_self_nonneg ⟪q, u - v⟫_ℝ))]
    rw [map_sub, huv, sub_self, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  have hinv : A.IsInvertible := ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hinj, A.toLinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv, by ext v; rfl⟩
  obtain ⟨I, _, ω, hI_open, hε₀I, _, hω₀, hω_cd, hω_sol, _⟩ :=
    implicit_function_theorem_banach (isOpen_twoDimOffKink p q) hr₀ hG_cd hG0 hinv
  have hev_mem : ∀ᶠ ε in 𝓝 ε₀, ε ∈ I ∧ (ε, ω ε) ∈ twoDimOffKink p q := Filter.Eventually.and
    (hI_open.mem_nhds hε₀I) ((continuousAt_id.prodMk (hω_cd.continuousOn.continuousAt
      (hI_open.mem_nhds hε₀I))).preimage_mem_nhds
      ((isOpen_twoDimOffKink p q).mem_nhds (by simpa [hω₀] using hr₀)))
  have heq : ω =ᶠ[𝓝 ε₀] perturbedMinimizer2D ℓ x y p q c₁ c₂ := by
    filter_upwards [hev_mem] with ε ⟨hεI, hmem_ε⟩
    have hg := perturbedLoss2D_hasGradientAt hℓ x y p q c₁ c₂ hmem_ε
    have hGε : G (ε, ω ε) = 0 := (hω_sol ε hεI).2; dsimp only [G] at hGε; rw [hGε] at hg
    exact (perturbedMinimizer2D_eq_of_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂
      (convexOn_isMinOn_of_hasGradientAt_zero (perturbedLoss2D_convexOn hℓ x y p q hc₁ hc₂ ε)
        hg)).symm
  exact (hω_cd.contDiffAt (hI_open.mem_nhds hε₀I)).congr_of_eventuallyEq heq.symm

/-- Continuity and global `C^1` smoothness of the perturbed minimizer `w*_ε` in `ℝ^2`
(`lemma:continuous-perturbation-wstar-epsilon-2d`, `app-2d-proofs.tex:391–430`). -/
theorem continuous_perturbation_wstar_epsilon_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    Continuous (perturbedMinimizer2D ℓ x y p q c₁ c₂) ∧
      ContDiff ℝ 1 (perturbedMinimizer2D ℓ x y p q c₁ c₂) ∧
      perturbedMinimizer2D ℓ x y p q c₁ c₂ 0 = wstar ∧
      (∀ ε : ℝ, IsMinOn (perturbedLoss2D ℓ x y p q c₁ c₂ ε) Set.univ
        (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε)) :=
  ⟨continuous_argmin_of_strictConvex (perturbedLoss2D_continuous hℓ x y p q c₁ c₂)
    (perturbedLoss2D_convexOn hℓ x y p q hc₁ hc₂)
    (perturbedLoss2D_strictConvex hℓ hn hy hx p q hc₁ hc₂)
    (perturbedMinimizer2D_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂),
    perturbedMinimizer2D_contDiff hℓ hn hy hx hmin hp hq hc₁ hc₂,
    perturbedMinimizer2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂,
    perturbedMinimizer2D_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂⟩

/-! ### 3. Explicit `2 × 2` Max Eigenvalue and Perturbed Step-Size Regularity -/

/-- Closed-form largest eigenvalue of a `2 × 2` real Hermitian matrix
(`app-2d-proofs.tex:468–482`). -/
theorem eigenvalues₀_zero_symm_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (A 0 0 + A 1 1 + Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2)) / 2 := by
  set a := A 0 0; set b := A 1 1; set c := A 0 1
  have hc10 : A 1 0 = c := by
    simpa [Matrix.conjTranspose_apply, star_trivial, c] using (congr_fun (congr_fun hA.eq 1) 0).symm
  set D := (a - b) ^ 2 + 4 * c ^ 2; set S := Real.sqrt D; set R := (a + b + S) / 2
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg D; have hS_sq : S ^ 2 = D := Real.sq_sqrt (by positivity)
  have hdiff : S ^ 2 - (a - b) ^ 2 - 4 * c ^ 2 = 0 := by linarith [hS_sq]
  have hp_nn : 0 ≤ S + (a - b) := by
    have h1 : |a - b| ≤ S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    linarith [neg_le_abs (a - b)]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, A.toEuclideanLin u⟫_ℝ =
      a * u.ofLp 0 ^ 2 + 2 * c * u.ofLp 0 * u.ofLp 1 + b * u.ofLp 1 ^ 2 := fun u ↦ by
    have happ : ∀ j : Fin 2, (A.toEuclideanLin u).ofLp j = ∑ k : Fin 2, A j k * u.ofLp k :=
      fun j ↦ by rw [← Matrix.toEuclideanCLM_apply]; exact Matrix.toEuclideanCLM_apply_apply A u j
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply,
      happ 0, happ 1, Fin.sum_univ_two, Fin.sum_univ_two, hc10]; ring
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 :=
    fun u ↦ by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hle : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ R := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    set k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
    set e := hT.eigenvectorBasis finrank_euclideanSpace k₀
    have hup : ⟪e, A.toEuclideanLin e⟫_ℝ ≤ R * ‖e‖ ^ 2 := by
      rw [hquad e, hnorm_sq e]; rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
      · have hS_eq : S = b - a := by linarith
        have hc0 : c = 0 := by nlinarith [hdiff, show S ^ 2 - (a - b) ^ 2 = 0 by rw [hS_eq]; ring]
        rw [show R = b by dsimp only [R]; linarith, hc0]; nlinarith [sq_nonneg (e.ofLp 0), hS_nn]
      · have hid : (S + (a - b)) * (2 * (R * (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2) -
            (a * e.ofLp 0 ^ 2 + 2 * c * e.ofLp 0 * e.ofLp 1 + b * e.ofLp 1 ^ 2))) =
            (2 * c * e.ofLp 0 - (S + (a - b)) * e.ofLp 1) ^ 2 := by
          dsimp only [R]; linear_combination e.ofLp 0 ^ 2 * hdiff
        linarith [nonneg_of_mul_nonneg_right (hid ▸ sq_nonneg _) hp_pos]
    have he_eig := hT.apply_eigenvectorBasis finrank_euclideanSpace k₀
    change (A.toEuclideanLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) e =
      RCLike.ofReal (hT.eigenvalues finrank_euclideanSpace k₀) • e at he_eig
    rw [he_eig, show hT.eigenvalues finrank_euclideanSpace k₀ = hA.eigenvalues₀ k₀ from rfl,
      RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k₀, one_pow, mul_one,
      mul_one] at hup; exact hup
  have hattain : ∀ u₀ u₁ : ℝ, 0 < u₀ ^ 2 + u₁ ^ 2 →
      a * u₀ ^ 2 + 2 * c * u₀ * u₁ + b * u₁ ^ 2 = R * (u₀ ^ 2 + u₁ ^ 2) →
      R ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := fun u₀ u₁ hpos heq ↦ by
    have hray := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (vec2 u₀ u₁)
    rw [hquad, hnorm_sq] at hray; simp only [vec2_zero, vec2_one] at hray; rw [heq] at hray
    exact le_of_mul_le_mul_right hray hpos
  refine le_antisymm hle ?_; rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hD0 : D = 0 := by rw [← hS_sq, ← hS0]; norm_num
    exact hattain 1 0 (by norm_num) (by
      have hab : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg c]
      have hc0 : c = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg c]
      dsimp only [R]; rw [← hS0, hab, hc0]; ring)
  · rcases le_total b a with hba | hab
    · refine hattain (S + (a - b)) (2 * c) (by positivity [show 0 < S + (a - b) by linarith]) ?_
      dsimp only [R]; linear_combination -((S + a - b) / 2) * hdiff
    · refine hattain (2 * c) (S - (a - b)) (by positivity [show 0 < S - (a - b) by linarith]) ?_
      dsimp only [R]; linear_combination -((S - a + b) / 2) * hdiff

/-- Perturbed normalized step size `η_ε = γ / λ_max(∇² L_ε(w*_ε))` in `ℝ^2`. -/
def perturbedStepSize2D (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ) : ℝ :=
  γ / maxHessianEig zero_lt_two (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
    (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε)

theorem perturbedStepSize2D_def (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ) :
    perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε =
      γ / maxHessianEig zero_lt_two (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
        (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) := by rfl

@[simp] theorem perturbedStepSize2D_apply (ℓ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ) :
    perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε =
      γ / maxHessianEig zero_lt_two (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
        (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) := by rfl

theorem perturbedLoss2D_maxHessianEig_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    (p q : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)} (hr : (ε, w) ∈ twoDimOffKink p q) :
    0 < maxHessianEig zero_lt_two (perturbedLoss2D ℓ x y p q c₁ c₂ ε) w := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : e₀ ≠ 0 := ne_of_apply_ne (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) (by simp [e₀])
  have hinner : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ⟪e₀, M.toEuclideanLin e₀⟫_ℝ = M 0 0 := fun M ↦ by
    have happ : ∀ j : Fin 2, (M.toEuclideanLin e₀).ofLp j = M j 0 := fun j ↦ by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]; simp [e₀]
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, happ]
  have h1 := classificationLoss_hessian_posDef_of_fullRank hℓ hn hy hx w hne; rw [hinner] at h1
  have hray := (symmHessianMatrix_isHermitian (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
    w).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
  rw [(by simp [e₀] : ‖e₀‖ = 1), one_pow, mul_one, ← maxHessianEig_def zero_lt_two, hinner,
    perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂ hr 0 0] at hray
  have hnn : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)), 0 ≤ c →
      0 ≤ c * (ellEpsHessScale ℓ ε ⟪u, w⟫_ℝ * u.ofLp 0 * u.ofLp 0) := fun c u hc ↦ by
    rw [mul_assoc (ellEpsHessScale ℓ ε ⟪u, w⟫_ℝ)]
    exact mul_nonneg hc (mul_nonneg (ellEpsHessScale_nonneg hℓ ε ⟪u, w⟫_ℝ) (mul_self_nonneg _))
  linarith [hnn c₁ p hc₁, hnn c₂ q hc₂]

theorem perturbedStepSize2D_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (γ : ℝ) :
    perturbedStepSize2D ℓ x y p q c₁ c₂ γ 0 =
      γ / maxHessianEig zero_lt_two (classificationLoss ℓ x y) wstar := by
  rw [perturbedStepSize2D_apply, perturbedMinimizer2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂]
  have hH_eq : symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ 0) wstar =
      symmHessianMatrix (classificationLoss ℓ x y) wstar := by
    ext j k; rw [perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂
      ⟨fun h ↦ hp.ne' h.2, fun h ↦ hq.ne' h.2⟩ j k, ellEpsHessScale_zero, ellEpsHessScale_zero]
    ring
  rw [maxHessianEig_def, maxHessianEig_def, eigenvalues₀_congr hH_eq
    (symmHessianMatrix_isHermitian _ wstar) (symmHessianMatrix_isHermitian _ wstar)
    ⟨0, Fintype.card_pos⟩]

private lemma classificationLoss_hessian_entry_contDiff {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (j k : Fin d) :
    ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) ↦
      symmHessianMatrix (classificationLoss ℓ x y) w j k) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦
      symmHessianMatrix (classificationLoss ℓ x y) w j k) = fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        deriv (deriv ℓ) (innerSL ℝ (-y i • x i) w) * (y i * (x i).ofLp j) * (y i * (x i).ofLp k)
      from funext fun w ↦ by
        rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two hℓ.differentiable_deriv]
        simp only [innerSL_apply_apply, real_inner_comm, real_inner_smul_right, neg_mul]]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    ((hℓ.contDiff_deriv2.comp (innerSL ℝ (-y i • x i)).contDiff).mul contDiff_const).mul
      contDiff_const)

private lemma ellEpsHessScale_contDiffOn_ne_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiffOn ℝ 1 (fun ε : ℝ ↦ ellEpsHessScale ℓ ε (u ε)) {ε : ℝ | ε ≠ 0} := by
  refine ContDiffOn.congr ?_ fun ε (hε : ε ≠ 0) ↦ ellEpsHessScale_of_ne_zero ℓ hε (u ε)
  have hsq_ne : ∀ ε ∈ {ε : ℝ | ε ≠ 0}, ε ^ 2 ≠ 0 := fun ε hε ↦ pow_ne_zero 2 hε
  exact ((contDiffOn_id.pow 2).inv hsq_ne).mul
    (hℓ.contDiff_deriv2.comp_contDiffOn (hu.contDiffOn.neg.div (contDiffOn_id.pow 2) hsq_ne))

private lemma perturbedLoss2D_wfn_lam_eq {ℓ : ℝ → ℝ} {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ε : ℝ) :
    let H := fun j k ε ↦ symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) j k
    maxHessianEig zero_lt_two (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
        (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) =
      (H 0 0 ε + H 1 1 ε + Real.sqrt ((H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2)) / 2 :=
  eigenvalues₀_zero_symm_fin2 (symmHessianMatrix_isHermitian _ _)

private lemma perturbedLoss2D_wfn_disc_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hgap : symmHessianMatrix (classificationLoss ℓ x y) wstar 1 1 <
      symmHessianMatrix (classificationLoss ℓ x y) wstar 0 0) :
    let H := fun j k ε ↦ symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) j k
    0 < (H 0 0 0 - H 1 1 0) ^ 2 + 4 * H 0 1 0 ^ 2 := by
  have hw0 := perturbedMinimizer2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂
  have he : ∀ j k, symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ 0)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ 0) j k =
      symmHessianMatrix (classificationLoss ℓ x y) wstar j k := fun j k ↦ by
    rw [hw0, perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂
      ⟨fun h ↦ hp.ne' h.2, fun h ↦ hq.ne' h.2⟩, ellEpsHessScale_zero, ellEpsHessScale_zero]; ring
  dsimp only; rw [he 0 0, he 1 1]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 hgap.ne')) (by positivity)

private lemma perturbedLoss2D_wfn_entry_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (j k : Fin 2) :
    Continuous (fun ε : ℝ ↦ symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) j k) := by
  let wfn := perturbedMinimizer2D ℓ x y p q c₁ c₂
  have hw_cont := continuous_argmin_of_strictConvex (perturbedLoss2D_continuous hℓ x y p q c₁ c₂)
    (perturbedLoss2D_convexOn hℓ x y p q hc₁ hc₂)
    (perturbedLoss2D_strictConvex hℓ hn hy hx p q hc₁ hc₂)
    (perturbedMinimizer2D_isMinOn hℓ hn hy hx hmin p q hc₁ hc₂)
  have hw_mem := perturbedMinimizer2D_mem_twoDimOffKink hℓ hn hy hx hmin hp hq hc₁ hc₂
  change Continuous (fun ε : ℝ ↦ symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
    (wfn ε) j k)
  rw [show (fun ε : ℝ ↦ symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε) j k) =
      fun ε ↦ symmHessianMatrix (classificationLoss ℓ x y) (wfn ε) j k +
        c₁ * (ellEpsHessScale ℓ ε ⟪p, wfn ε⟫_ℝ * p.ofLp j * p.ofLp k) +
        c₂ * (ellEpsHessScale ℓ ε ⟪q, wfn ε⟫_ℝ * q.ofLp j * q.ofLp k) from
    funext fun ε ↦ perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂ (hw_mem ε) j k]
  have hp_c : Continuous (fun ε ↦ ellEpsHessScale ℓ ε ⟪p, wfn ε⟫_ℝ) := by
    simpa only [Function.comp_def, id_eq] using (ellEpsHessScale_continuousOn hℓ
      p).comp_continuous (continuous_id.prodMk hw_cont) fun ε ↦ (hw_mem ε).1
  have hq_c : Continuous (fun ε ↦ ellEpsHessScale ℓ ε ⟪q, wfn ε⟫_ℝ) := by
    simpa only [Function.comp_def, id_eq] using (ellEpsHessScale_continuousOn hℓ
      q).comp_continuous (continuous_id.prodMk hw_cont) fun ε ↦ (hw_mem ε).2
  exact (((classificationLoss_hessian_entry_contDiff hℓ x y j k).continuous.comp hw_cont).add
    (continuous_const.mul ((hp_c.mul continuous_const).mul continuous_const))).add
    (continuous_const.mul ((hq_c.mul continuous_const).mul continuous_const))

private lemma perturbedLoss2D_wfn_entry_contDiffOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (j k : Fin 2) :
    ContDiffOn ℝ 1 (fun ε : ℝ ↦ symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) j k) {ε : ℝ | ε ≠ 0} := by
  let wfn := perturbedMinimizer2D ℓ x y p q c₁ c₂
  have hw_cd := perturbedMinimizer2D_contDiff hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hw_mem := perturbedMinimizer2D_mem_twoDimOffKink hℓ hn hy hx hmin hp hq hc₁ hc₂
  exact ContDiffOn.congr ((((classificationLoss_hessian_entry_contDiff hℓ x y j k).comp
    hw_cd).contDiffOn.add (contDiffOn_const.mul ((ellEpsHessScale_contDiffOn_ne_zero hℓ
    ((innerSL ℝ p).contDiff.comp hw_cd)).mul contDiffOn_const |>.mul contDiffOn_const))).add
    (contDiffOn_const.mul ((ellEpsHessScale_contDiffOn_ne_zero hℓ
    ((innerSL ℝ q).contDiff.comp hw_cd)).mul contDiffOn_const |>.mul contDiffOn_const)))
    fun ε _ ↦ perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂ (hw_mem ε) j k

private lemma perturbedStepSize2D_contDiffOn_off_collision {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    {y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (γ : ℝ) :
    ContDiffOn ℝ 1 (perturbedStepSize2D ℓ x y p q c₁ c₂ γ)
      {ε : ℝ | ε ≠ 0 ∧
        (symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
            (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 0 0 -
          symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
            (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 1 1) ^ 2 +
          4 * symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
            (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 0 1 ^ 2 ≠ 0} := by
  let wfn := perturbedMinimizer2D ℓ x y p q c₁ c₂
  have hw_mem := perturbedMinimizer2D_mem_twoDimOffKink hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hlam_pos : ∀ ε : ℝ, 0 < maxHessianEig zero_lt_two
      (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε) := fun ε ↦
    perturbedLoss2D_maxHessianEig_pos hℓ hn hy hx p q hc₁ hc₂ (hw_mem ε)
  let H : Fin 2 → Fin 2 → ℝ → ℝ := fun j k ε ↦
    symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε) j k
  have hcd_entry : ∀ j k : Fin 2, ContDiffOn ℝ 1 (H j k) {ε : ℝ | ε ≠ 0} :=
    perturbedLoss2D_wfn_entry_contDiffOn hℓ hn hy hx hmin hp hq hc₁ hc₂
  let S : Set ℝ := {ε : ℝ | ε ≠ 0 ∧ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2 ≠ 0}
  have hsub : S ⊆ {ε : ℝ | ε ≠ 0} := fun _ h ↦ h.1
  have hrad : ContDiffOn ℝ 1 (fun ε ↦ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2) S :=
    ((((hcd_entry 0 0).mono hsub).sub ((hcd_entry 1 1).mono hsub)).pow 2).add
      ((contDiffOn_const (c := (4 : ℝ))).mul (((hcd_entry 0 1).mono hsub).pow 2))
  rw [show perturbedStepSize2D ℓ x y p q c₁ c₂ γ = fun ε ↦ γ / ((H 0 0 ε + H 1 1 ε +
      Real.sqrt ((H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2)) / 2) from
    funext fun ε ↦ by rw [perturbedStepSize2D_apply, perturbedLoss2D_wfn_lam_eq]]
  exact contDiffOn_const.div (((((hcd_entry 0 0).mono hsub).add
    ((hcd_entry 1 1).mono hsub)).add (hrad.sqrt fun _ hε ↦ hε.2)).div_const 2)
    fun ε _ ↦ by rw [← perturbedLoss2D_wfn_lam_eq]; exact (hlam_pos ε).ne'

/-- Regularity of the perturbed step size `η_ε` (`lemma:perturbed-stepsize-2d`,
`app-2d-proofs.tex:432–505`): global positivity of `λ_max(∇² L_ε(w*_ε))`, global positivity and
continuity of `ε ↦ η_ε` on `ℝ`, its `ε = 0` value, and `C^1` smoothness both on a punctured
neighborhood `ball 0 δ \ {0}` (when `H(w*)₁₁ < H(w*)₀₀`) and on the full off-collision locus
`{ε | ε ≠ 0 ∧ disc ε ≠ 0}`. -/
theorem perturbed_stepsize_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {γ : ℝ} (hγ : 0 < γ)
    (hgap : symmHessianMatrix (classificationLoss ℓ x y) wstar 1 1 <
      symmHessianMatrix (classificationLoss ℓ x y) wstar 0 0) :
    (∀ ε : ℝ, 0 < maxHessianEig zero_lt_two (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε)) ∧
      (∀ ε : ℝ, 0 < perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε) ∧
      Continuous (perturbedStepSize2D ℓ x y p q c₁ c₂ γ) ∧
      perturbedStepSize2D ℓ x y p q c₁ c₂ γ 0 =
        γ / maxHessianEig zero_lt_two (classificationLoss ℓ x y) wstar ∧
      (∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ 1 (perturbedStepSize2D ℓ x y p q c₁ c₂ γ) (Metric.ball 0 δ \ {0})) ∧
      ContDiffOn ℝ 1 (perturbedStepSize2D ℓ x y p q c₁ c₂ γ)
        {ε : ℝ | ε ≠ 0 ∧
          (symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
              (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 0 0 -
            symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
              (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 1 1) ^ 2 +
            4 * symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
              (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 0 1 ^ 2 ≠ 0} := by
  let wfn := perturbedMinimizer2D ℓ x y p q c₁ c₂
  have hw_mem := perturbedMinimizer2D_mem_twoDimOffKink hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hlam_pos : ∀ ε : ℝ, 0 < maxHessianEig zero_lt_two
      (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε) := fun ε ↦
    perturbedLoss2D_maxHessianEig_pos hℓ hn hy hx p q hc₁ hc₂ (hw_mem ε)
  have hη_pos : ∀ ε : ℝ, 0 < perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε := fun ε ↦ by
    rw [perturbedStepSize2D_apply]; exact div_pos hγ (hlam_pos ε)
  let H : Fin 2 → Fin 2 → ℝ → ℝ := fun j k ε ↦
    symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε) j k
  have hcont_entry : ∀ j k : Fin 2, Continuous (H j k) :=
    perturbedLoss2D_wfn_entry_continuous hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hdisc_cont : Continuous (fun ε ↦ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2) :=
    (((hcont_entry 0 0).sub (hcont_entry 1 1)).pow 2).add
      (continuous_const.mul ((hcont_entry 0 1).pow 2))
  have hlam_cont : Continuous (fun ε ↦ maxHessianEig zero_lt_two
      (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε)) := by
    rw [funext (perturbedLoss2D_wfn_lam_eq x y p q c₁ c₂)]
    exact (((hcont_entry 0 0).add (hcont_entry 1 1)).add hdisc_cont.sqrt).div_const 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hdisc_cont.continuousAt.eventually
    (Ioi_mem_nhds (perturbedLoss2D_wfn_disc_pos hℓ hn hy hx hmin hp hq hc₁ hc₂ hgap)))
  have hη_cont : Continuous (perturbedStepSize2D ℓ x y p q c₁ c₂ γ) := by
    rw [funext (perturbedStepSize2D_apply ℓ x y p q c₁ c₂ γ)]
    exact continuous_const.div hlam_cont fun ε ↦ (hlam_pos ε).ne'
  have hoff := perturbedStepSize2D_contDiffOn_off_collision hℓ hn hy hx hmin hp hq hc₁ hc₂ γ
  have hball_sub : Metric.ball 0 δ \ {(0 : ℝ)} ⊆
      {ε : ℝ | ε ≠ 0 ∧ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2 ≠ 0} :=
    fun _ hε ↦ ⟨hε.2, (hδ hε.1).ne'⟩
  exact ⟨hlam_pos, hη_pos, hη_cont,
    perturbedStepSize2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂ γ,
    ⟨δ, hδ_pos, hoff.mono hball_sub⟩, hoff⟩

private lemma ellEpsHessScale_contDiffAt_zero_of_deriv3_decay {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ)
    (hℓ_dec : Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0))
    {u : ℝ → ℝ} (hu_cd : ContDiff ℝ 1 u) (hu0 : 0 < u 0) :
    ContDiffAt ℝ 1 (fun ε : ℝ ↦ ellEpsHessScale ℓ ε (u ε)) 0 := by
  have hu_cont := hu_cd.continuous; have hu_diff := hu_cd.differentiable (by norm_num)
  have hdu_cont : Continuous (deriv u) := (contDiff_one_iff_deriv.1 hu_cd).2
  have hℓ3_cont : Continuous (deriv (deriv (deriv ℓ))) :=
    (contDiff_one_iff_deriv.1 hℓ.contDiff_deriv2).2
  let U : Set ℝ := {t : ℝ | u 0 / 2 < u t}
  have hU_open : IsOpen U := isOpen_lt continuous_const hu_cont
  have h0U : (0 : ℝ) ∈ U := by change u 0 / 2 < u 0; linarith
  have harg_bot : Tendsto (fun t : ℝ ↦ -u t / t ^ 2) (𝓝[≠] 0) atBot := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      (by simpa using (continuous_pow 2 : Continuous (fun t : ℝ ↦ t ^ 2)).tendsto 0 :
        Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    have hpos : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨h0, eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ ht ↦ sq_pos_of_ne_zero ht)⟩
    refine tendsto_atBot_mono' (𝓝[≠] 0) ?_ (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.2 (half_pos hu0)) (tendsto_inv_nhdsGT_zero.comp hpos))
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h0U)] with t (ht : u 0 / 2 < u t)
    dsimp only [Function.comp_def]; rw [neg_mul, ← div_eq_mul_inv, ← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg ht.le) (sq_nonneg t)
  have hdec2 : Tendsto (fun z : ℝ ↦ z ^ 2 * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ (by simpa using hℓ_dec.abs))
    filter_upwards [eventually_le_atBot (-1)] with z hz
    have h1 : (1 : ℝ) ≤ |z| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hpow : z ^ 2 ≤ |z| ^ (5 / 2 : ℝ) := by
      have h2 : |z| ^ (2 : ℝ) ≤ |z| ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      simpa [Real.rpow_natCast, sq_abs] using h2
    dsimp only [Function.comp_def]
    rw [abs_mul, abs_pow, sq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  let g : ℝ → ℝ := fun ε ↦ ellEpsHessScale ℓ ε (u ε)
  let g' : ℝ → ℝ := fun ε ↦ if ε = 0 then 0 else (-2 / ε ^ 3) * deriv (deriv ℓ) (-u ε / ε ^ 2) +
    (ε ^ 2)⁻¹ * deriv (deriv (deriv ℓ)) (-u ε / ε ^ 2) * (-deriv u ε / ε ^ 2 + 2 * u ε / ε ^ 3)
  have hg_hasDeriv : ∀ ε ∈ U, HasDerivAt g (g' ε) ε := fun ε _ ↦ by
    by_cases hε : ε = 0
    · subst hε; simp only [g', ite_true]; rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ ↦ (t / u t ^ 2) *
          ((-u t / t ^ 2) ^ 2 * deriv (deriv ℓ) (-u t / t ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuousAt_id.div (hu_cont.continuousAt.pow 2)
          (pow_ne_zero 2 hu0.ne')).continuousWithinAt.tendsto.mul
          ((sq_mul_deriv2_tendsto_atBot hℓ).comp harg_bot)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU_open.mem_nhds h0U)]
        with t (ht : t ≠ 0) (htU : u 0 / 2 < u t)
      have hut : u t ≠ 0 := (lt_trans (half_pos hu0) htU).ne'
      simp only [zero_add, smul_eq_mul, g, ellEpsHessScale_zero, sub_zero,
        ellEpsHessScale_of_ne_zero ℓ ht]; rw [neg_div]; field_simp [ht, hut]
    · simp only [g', hε, ite_false]
      have hu_arg : HasDerivAt (fun t : ℝ ↦ -u t / t ^ 2)
          (-deriv u ε / ε ^ 2 + 2 * u ε / ε ^ 3) ε := by
        refine (((hu_diff ε).hasDerivAt.neg).div (hasDerivAt_pow 2 ε)
          (pow_ne_zero 2 hε)).congr_deriv ?_; simp only [Pi.neg_apply]; field_simp [hε]; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ deriv (deriv ℓ) (-u t / t ^ 2))
          (deriv (deriv (deriv ℓ)) (-u ε / ε ^ 2) * (-deriv u ε / ε ^ 2 + 2 * u ε / ε ^ 3)) ε := by
        simpa only [Function.comp_def] using (hℓ.hasDerivAt_deriv2 (-u ε / ε ^ 2)).comp ε hu_arg
      refine (((hasDerivAt_pow 2 ε).inv (pow_ne_zero 2 hε)).mul hd2).congr_deriv ?_
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hε)
          fun t ht ↦ ellEpsHessScale_of_ne_zero ℓ ht (u t)); norm_num; field_simp [hε]
  have hg'_cont : ContinuousOn g' U := by
    rw [hU_open.continuousOn_iff]; intro ε _; by_cases hε : ε = 0
    · subst hε; rw [← continuousWithinAt_compl_self]
      change Tendsto g' (𝓝[≠] 0) (𝓝 (g' 0)); rw [show g' 0 = 0 by simp [g']]
      have h1 : Tendsto (fun t : ℝ ↦ (-2 * t / (u t) ^ 2) *
          ((-u t / t ^ 2) ^ 2 * deriv (deriv ℓ) (-u t / t ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (((continuousAt_const (y := (-2 : ℝ))).mul continuousAt_id).div
          (hu_cont.continuousAt.pow 2) (pow_ne_zero 2 hu0.ne')).continuousWithinAt.tendsto.mul
          ((sq_mul_deriv2_tendsto_atBot hℓ).comp harg_bot)
      have h2 : Tendsto (fun t : ℝ ↦ (-deriv u t / (u t) ^ 2) *
          ((-u t / t ^ 2) ^ 2 * deriv (deriv (deriv ℓ)) (-u t / t ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hdu_cont.continuousAt.neg.div (hu_cont.continuousAt.pow 2)
          (pow_ne_zero 2 hu0.ne')).continuousWithinAt.tendsto.mul (hdec2.comp harg_bot)
      have h3 : Tendsto (fun t : ℝ ↦ 2 * u t / t ^ 5 *
          deriv (deriv (deriv ℓ)) (-u t / t ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hc3 : ContinuousAt (fun t : ℝ ↦ 2 * u t / (u t) ^ (5 / 2 : ℝ)) 0 :=
          (continuousAt_const.mul hu_cont.continuousAt).div
            ((Real.continuousAt_rpow_const (u 0) (5 / 2 : ℝ) (Or.inl hu0.ne')).comp
              hu_cont.continuousAt) (Real.rpow_pos_of_pos hu0 _).ne'
        have hlim3 : Tendsto (fun t : ℝ ↦ |(2 * u t / (u t) ^ (5 / 2 : ℝ)) *
            (|-u t / t ^ 2| ^ (5 / 2 : ℝ) * deriv (deriv (deriv ℓ)) (-u t / t ^ 2))|)
            (𝓝[≠] 0) (𝓝 0) := by
          simpa using (hc3.continuousWithinAt.tendsto.mul (hℓ_dec.comp harg_bot)).abs
        refine (tendsto_zero_iff_abs_tendsto_zero _).2 (hlim3.congr' ?_)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU_open.mem_nhds h0U)]
          with t (ht : t ≠ 0) (htU : u 0 / 2 < u t)
        have hut : 0 < u t := lt_trans (half_pos hu0) htU
        have hrpow : |-u t / t ^ 2| ^ (5 / 2 : ℝ) = (u t) ^ (5 / 2 : ℝ) / |t| ^ 5 := by
          rw [abs_div, abs_neg, abs_of_pos hut, Real.div_rpow hut.le (abs_nonneg _), abs_pow,
            ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t),
            show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1ne : ((u t) ^ (5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hut _).ne'
        have h2ne : (|t| ^ 5 : ℝ) ≠ 0 := pow_ne_zero 5 (abs_ne_zero.2 ht)
        dsimp only [Function.comp_def]
        rw [abs_mul, abs_mul, hrpow, abs_of_pos (by positivity : 0 < 2 * u t / u t ^ (5 / 2 : ℝ)),
          abs_of_pos (div_pos (Real.rpow_pos_of_pos hut _) (pow_pos (abs_pos.2 ht) 5)),
          abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * u t), abs_pow]
        field_simp [h1ne, h2ne]
      have htot := (h1.add h2).add h3; rw [add_zero, add_zero] at htot; refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU_open.mem_nhds h0U)]
        with t (ht : t ≠ 0) (htU : u 0 / 2 < u t)
      have hut : u t ≠ 0 := (lt_trans (half_pos hu0) htU).ne'
      simp only [g', ht, ite_false]; field_simp [ht, hut]; ring
    · have harg : ContinuousOn (fun t : ℝ ↦ -u t / t ^ 2) {t : ℝ | t ≠ 0} :=
        hu_cont.continuousOn.neg.div (continuousOn_id.pow 2) fun _ h ↦ pow_ne_zero 2 h
      have hcont_nz : ContinuousOn (fun t : ℝ ↦ (-2 / t ^ 3) * deriv (deriv ℓ) (-u t / t ^ 2) +
          (t ^ 2)⁻¹ * deriv (deriv (deriv ℓ)) (-u t / t ^ 2) *
            (-deriv u t / t ^ 2 + 2 * u t / t ^ 3)) {t : ℝ | t ≠ 0} :=
        ((continuousOn_const.div (continuousOn_id.pow 3) fun _ h ↦ pow_ne_zero 3 h).mul
          (hℓ.continuous_deriv2.comp_continuousOn harg)).add
          ((((continuousOn_id.pow 2).inv₀ fun _ h ↦ pow_ne_zero 2 h).mul
            (hℓ3_cont.comp_continuousOn harg)).mul
            ((hdu_cont.continuousOn.neg.div (continuousOn_id.pow 2)
              fun _ h ↦ pow_ne_zero 2 h).add
              ((continuousOn_const.mul hu_cont.continuousOn).div (continuousOn_id.pow 3)
                fun _ h ↦ pow_ne_zero 3 h)))
      exact (hcont_nz.congr fun t (ht : t ≠ 0) ↦ by simp [g', ht]).continuousAt
        (isOpen_ne.mem_nhds hε)
  exact contDiffAt_one_iff.2 ⟨fun ε ↦ g' ε • ContinuousLinearMap.id ℝ ℝ, U, hU_open.mem_nhds h0U,
    hg'_cont.smul continuousOn_const, fun ε hεU ↦ (hg_hasDeriv ε hεU).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul, mul_comm])⟩

/-- Under the third-derivative tail decay `|z|^(5/2) ℓ'''(z) → 0` as `z → -∞`, `η_ε` is `C^1` at
`ε = 0` as well (`app-2d-proofs.tex:485–505`). -/
theorem perturbedStepSize2D_contDiffAt_zero_of_deriv3_decay {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ)
    (hℓ_dec : Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0))
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (γ : ℝ)
    (hgap : symmHessianMatrix (classificationLoss ℓ x y) wstar 1 1 <
      symmHessianMatrix (classificationLoss ℓ x y) wstar 0 0) :
    ContDiffAt ℝ 1 (perturbedStepSize2D ℓ x y p q c₁ c₂ γ) 0 := by
  let wfn := perturbedMinimizer2D ℓ x y p q c₁ c₂
  have hw_cd := perturbedMinimizer2D_contDiff hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hw0 := perturbedMinimizer2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hw_mem := perturbedMinimizer2D_mem_twoDimOffKink hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hp_cd := ellEpsHessScale_contDiffAt_zero_of_deriv3_decay hℓ hℓ_dec
    ((innerSL ℝ p).contDiff.comp hw_cd) (by simpa [hw0] using hp)
  have hq_cd := ellEpsHessScale_contDiffAt_zero_of_deriv3_decay hℓ hℓ_dec
    ((innerSL ℝ q).contDiff.comp hw_cd) (by simpa [hw0] using hq)
  let H : Fin 2 → Fin 2 → ℝ → ℝ := fun j k ε ↦
    symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (wfn ε) j k
  have hH_cd : ∀ j k : Fin 2, ContDiffAt ℝ 1 (H j k) 0 := fun j k ↦ by
    rw [show H j k = fun ε ↦ symmHessianMatrix (classificationLoss ℓ x y) (wfn ε) j k +
        c₁ * (ellEpsHessScale ℓ ε ((innerSL ℝ p ∘ wfn) ε) * p.ofLp j * p.ofLp k) +
        c₂ * (ellEpsHessScale ℓ ε ((innerSL ℝ q ∘ wfn) ε) * q.ofLp j * q.ofLp k) from
      funext fun ε ↦ perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂ (hw_mem ε) j k]
    exact ((((classificationLoss_hessian_entry_contDiff hℓ x y j k).comp hw_cd).contDiffAt).add
      (contDiffAt_const.mul ((hp_cd.mul contDiffAt_const).mul contDiffAt_const))).add
      (contDiffAt_const.mul ((hq_cd.mul contDiffAt_const).mul contDiffAt_const))
  have hsq := ((((hH_cd 0 0).sub (hH_cd 1 1)).pow 2).add ((contDiffAt_const (c := (4 : ℝ))).mul
    ((hH_cd 0 1).pow 2))).sqrt
    (perturbedLoss2D_wfn_disc_pos hℓ hn hy hx hmin hp hq hc₁ hc₂ hgap).ne'
  rw [funext (perturbedStepSize2D_apply ℓ x y p q c₁ c₂ γ)]
  refine contDiffAt_const.div ?_
    (perturbedLoss2D_maxHessianEig_pos hℓ hn hy hx p q hc₁ hc₂ (hw_mem 0)).ne'
  rw [funext (perturbedLoss2D_wfn_lam_eq x y p q c₁ c₂)]
  exact (((hH_cd 0 0).add (hH_cd 1 1)).add hsq).div_const 2

/-- Under the third-derivative tail decay `|z|^(5/2) ℓ'''(z) → 0` as `z → -∞` and global
diagonal Hessian separation `(H_ε)_{11}(w*_ε) < (H_ε)_{00}(w*_ε)` for all `ε : ℝ`, `ε ↦ η_ε` is
globally `C^1` on `ℝ` (`app-2d-proofs.tex:485–505`). -/
theorem perturbedStepSize2D_contDiff_of_deriv3_decay {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ)
    (hℓ_dec : Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0))
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (γ : ℝ)
    (hsep : ∀ ε : ℝ,
      symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
          (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 1 1 <
        symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
          (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) 0 0) :
    ContDiff ℝ 1 (perturbedStepSize2D ℓ x y p q c₁ c₂ γ) := by
  have hw0 := perturbedMinimizer2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂
  have he : ∀ j k : Fin 2, symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ 0)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ 0) j k =
      symmHessianMatrix (classificationLoss ℓ x y) wstar j k := fun j k ↦ by
    rw [hw0, perturbedLoss2D_symmHessianMatrix_eq hℓ x y p q c₁ c₂
      ⟨fun h ↦ hp.ne' h.2, fun h ↦ hq.ne' h.2⟩, ellEpsHessScale_zero, ellEpsHessScale_zero]; ring
  have hgap : symmHessianMatrix (classificationLoss ℓ x y) wstar 1 1 <
      symmHessianMatrix (classificationLoss ℓ x y) wstar 0 0 := by
    have h0 := hsep 0
    rw [he 1 1, he 0 0] at h0
    exact h0
  let H : Fin 2 → Fin 2 → ℝ → ℝ := fun j k ε ↦
    symmHessianMatrix (perturbedLoss2D ℓ x y p q c₁ c₂ ε)
      (perturbedMinimizer2D ℓ x y p q c₁ c₂ ε) j k
  let S : Set ℝ := {ε : ℝ | ε ≠ 0 ∧ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2 ≠ 0}
  have hcont_entry : ∀ j k : Fin 2, Continuous (H j k) :=
    perturbedLoss2D_wfn_entry_continuous hℓ hn hy hx hmin hp hq hc₁ hc₂
  have hdisc_cont : Continuous (fun ε ↦ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2) :=
    (((hcont_entry 0 0).sub (hcont_entry 1 1)).pow 2).add
      (continuous_const.mul ((hcont_entry 0 1).pow 2))
  have hS_open : IsOpen S := by
    change IsOpen ({ε : ℝ | ε ≠ 0} ∩
      ((fun ε ↦ (H 0 0 ε - H 1 1 ε) ^ 2 + 4 * H 0 1 ε ^ 2) ⁻¹' {y : ℝ | y ≠ 0}))
    exact (isOpen_ne (x := (0 : ℝ))).inter ((isOpen_ne (x := (0 : ℝ))).preimage hdisc_cont)
  have hoff : ContDiffOn ℝ 1 (perturbedStepSize2D ℓ x y p q c₁ c₂ γ) S :=
    perturbedStepSize2D_contDiffOn_off_collision hℓ hn hy hx hmin hp hq hc₁ hc₂ γ
  rw [contDiff_iff_contDiffAt]
  intro ε
  by_cases hε : ε = 0
  · subst hε
    exact perturbedStepSize2D_contDiffAt_zero_of_deriv3_decay hℓ hℓ_dec hn hy hx hmin hp hq
      hc₁ hc₂ γ hgap
  · have hεS : ε ∈ S := ⟨hε,
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 (hsep ε).ne'))
        (by positivity)).ne'⟩
    exact hoff.contDiffAt (hS_open.mem_nhds hεS)

end Papers.arxiv_2406_05033
