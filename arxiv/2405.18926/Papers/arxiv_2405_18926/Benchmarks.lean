module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.HolderBounds
public import Papers.arxiv_2405_18926.RegularizedStepsize
public import Papers.arxiv_2405_18926.RateLemma

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Section 7 Numerical Experiment Objectives and Smoothness Verification

Formalization of the three benchmark optimization problems in Section 7 of
`UN.tex` (`arXiv:2405.18926v2`, lines 714–765):
1. $\ell_2$-regularized binary logistic regression (`\label{eq:logistic}`, lines 720–726);
2. Power-penalized polytope feasibility (`\label{eq:polytope}`, lines 728–738);
3. The $d$-dimensional Rosenbrock function (`\label{eq:rosenbrock}`, lines 739–748).

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`), Section 7 (lines 714–765):
  `\label{eq:logistic}` (`logisticRegressionObj`), `\label{eq:polytope}`
  (`polytopeFeasibilityObj`), `\label{eq:rosenbrock}` (`rosenbrockObj`).

## Formalization notes

None.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Standard all-ones vector -/

/-- All-ones vector `[1, …, 1]^T ∈ EuclideanSpace ℝ (Fin d)` (`UN.tex`, lines 726, 737, 747). -/
noncomputable def allOnes (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

lemma allOnes_def (d : ℕ) :
    allOnes d = WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by unfold allOnes; rfl

@[simp] lemma allOnes_apply {d : ℕ} (i : Fin d) : (allOnes d).ofLp i = 1 := by rw [allOnes_def]

@[simp] theorem norm_allOnes_sq (d : ℕ) : ‖allOnes d‖ ^ 2 = (d : ℝ) := by
  rw [allOnes_def, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp

/-! ### One-dimensional logistic loss and fourth-order derivative bounds -/

/-- One-dimensional logistic loss `u ↦ log (1 + exp (-u))` (`UN.tex`, line 724). -/
noncomputable def logisticLoss1D (u : ℝ) : ℝ := Real.log (1 + Real.exp (-u))

lemma logisticLoss1D_def (u : ℝ) :
    logisticLoss1D u = Real.log (1 + Real.exp (-u)) := by unfold logisticLoss1D; rfl

/-- Complementary logistic sigmoid `u ↦ (1 + exp u)⁻¹`. -/
noncomputable def logisticSigmoid (u : ℝ) : ℝ := (1 + Real.exp u)⁻¹

lemma logisticSigmoid_def (u : ℝ) :
    logisticSigmoid u = (1 + Real.exp u)⁻¹ := by unfold logisticSigmoid; rfl

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by positivity

/-- Strict positivity `0 < logisticSigmoid u`. -/
theorem logisticSigmoid_pos (u : ℝ) : 0 < logisticSigmoid u := by
  rw [logisticSigmoid_def]; exact inv_pos.mpr (one_add_exp_pos u)

/-- Nonnegativity `0 ≤ logisticSigmoid u`. -/
theorem logisticSigmoid_nonneg (u : ℝ) : 0 ≤ logisticSigmoid u := (logisticSigmoid_pos u).le

/-- Strict upper bound `logisticSigmoid u < 1`. -/
theorem logisticSigmoid_lt_one (u : ℝ) : logisticSigmoid u < 1 := by
  rw [logisticSigmoid_def, inv_lt_one_iff₀]; right; linarith [Real.exp_pos u]

/-- Strict positivity `0 < 1 - logisticSigmoid u`. -/
theorem one_sub_logisticSigmoid_pos (u : ℝ) : 0 < 1 - logisticSigmoid u :=
  sub_pos.mpr (logisticSigmoid_lt_one u)

/-- Quadratic bound `logisticSigmoid u * (1 - logisticSigmoid u) ≤ 1 / 4`. -/
theorem logisticSigmoid_mul_one_sub_le (u : ℝ) :
    logisticSigmoid u * (1 - logisticSigmoid u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logisticSigmoid u - 1 / 2)]

/-- Strict positivity `0 < logisticLoss1D u` for every `u : ℝ`. -/
theorem logisticLoss1D_pos (u : ℝ) : 0 < logisticLoss1D u := by
  rw [logisticLoss1D_def]; exact Real.log_pos (by linarith [Real.exp_pos (-u)])

/-- Nonnegativity `0 ≤ logisticLoss1D u` for every `u : ℝ`. -/
theorem logisticLoss1D_nonneg (u : ℝ) : 0 ≤ logisticLoss1D u := (logisticLoss1D_pos u).le

/-- Smoothness `ContDiff ℝ ⊤ logisticLoss1D`. -/
theorem contDiff_logisticLoss1D : ContDiff ℝ ⊤ logisticLoss1D :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log fun u ↦ (one_add_exp_pos (-u)).ne'

private lemma hasDerivAt_logisticSigmoid (u : ℝ) :
    HasDerivAt logisticSigmoid (-logisticSigmoid u * (1 - logisticSigmoid u)) u := by
  have hinv := ((Real.hasDerivAt_exp u).const_add 1).inv (one_add_exp_pos u).ne'
  refine (hinv.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (logisticSigmoid_def t).symm)
  rw [logisticSigmoid_def]; have hp := (one_add_exp_pos u).ne'; field_simp [hp]; ring

/-- First derivative of `logisticLoss1D`: `(d/du) log(1 + exp(-u)) = -(1 + exp u)⁻¹`. -/
theorem hasDerivAt_logisticLoss1D (u : ℝ) : HasDerivAt logisticLoss1D (-logisticSigmoid u) u := by
  have hexp : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using ((hasDerivAt_neg u).exp).const_add 1
  refine ((hexp.log (one_add_exp_pos (-u)).ne').congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (logisticLoss1D_def t).symm)
  rw [logisticSigmoid_def]
  have h1 := (one_add_exp_pos (-u)).ne'; have h2 := (one_add_exp_pos u).ne'
  have hm : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [h1, h2]; linarith

/-- Pointwise first derivative formula for `logisticLoss1D`. -/
theorem deriv_logisticLoss1D (u : ℝ) : deriv logisticLoss1D u = -logisticSigmoid u :=
  (hasDerivAt_logisticLoss1D u).deriv

/-- Second derivative of `logisticLoss1D` in terms of `logisticSigmoid`. -/
theorem hasDerivAt_deriv_logisticLoss1D (u : ℝ) :
    HasDerivAt (deriv logisticLoss1D) (logisticSigmoid u * (1 - logisticSigmoid u)) u :=
  ((hasDerivAt_logisticSigmoid u).neg.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall deriv_logisticLoss1D)

/-- Pointwise second derivative formula `(deriv^[2] logisticLoss1D) u = σ(u) * (1 - σ(u))`. -/
theorem deriv2_logisticLoss1D (u : ℝ) :
    (deriv^[2] logisticLoss1D) u = logisticSigmoid u * (1 - logisticSigmoid u) := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_logisticLoss1D u).deriv

/-- Strict positivity `0 < (deriv^[2] logisticLoss1D) u`. -/
theorem deriv2_logisticLoss1D_pos (u : ℝ) : 0 < (deriv^[2] logisticLoss1D) u := by
  rw [deriv2_logisticLoss1D]; exact mul_pos (logisticSigmoid_pos u) (one_sub_logisticSigmoid_pos u)

/-- Uniform upper bound `(deriv^[2] logisticLoss1D) u ≤ 1 / 4`. -/
theorem deriv2_logisticLoss1D_le_quarter (u : ℝ) : (deriv^[2] logisticLoss1D) u ≤ 1 / 4 := by
  rw [deriv2_logisticLoss1D]; exact logisticSigmoid_mul_one_sub_le u

/-- Third derivative of `logisticLoss1D` via `HasDerivAt` on `deriv^[2] logisticLoss1D`. -/
theorem hasDerivAt_deriv2_logisticLoss1D (u : ℝ) :
    HasDerivAt (deriv^[2] logisticLoss1D)
      (-logisticSigmoid u * (1 - logisticSigmoid u) * (1 - 2 * logisticSigmoid u)) u := by
  have hs := hasDerivAt_logisticSigmoid u
  exact ((hs.mul (hs.const_sub 1)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall deriv2_logisticLoss1D)

/-- Pointwise third derivative formula for `logisticLoss1D`. -/
theorem deriv3_logisticLoss1D (u : ℝ) :
    (deriv^[3] logisticLoss1D) u =
      -logisticSigmoid u * (1 - logisticSigmoid u) * (1 - 2 * logisticSigmoid u) :=
  (hasDerivAt_deriv2_logisticLoss1D u).deriv

/-- Uniform bound `|(deriv^[3] logisticLoss1D) u| ≤ 1 / 4`. -/
theorem abs_deriv3_logisticLoss1D_le_quarter (u : ℝ) : |(deriv^[3] logisticLoss1D) u| ≤ 1 / 4 := by
  rw [deriv3_logisticLoss1D]
  have hp := mul_nonneg (logisticSigmoid_nonneg u) (one_sub_logisticSigmoid_pos u).le
  have hq := logisticSigmoid_mul_one_sub_le u
  have ha1 : -1 ≤ 1 - 2 * logisticSigmoid u := by linarith [logisticSigmoid_lt_one u]
  have ha2 : 1 - 2 * logisticSigmoid u ≤ 1 := by linarith [logisticSigmoid_pos u]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Fourth derivative of `logisticLoss1D` via `HasDerivAt` on `deriv^[3] logisticLoss1D`. -/
theorem hasDerivAt_deriv3_logisticLoss1D (u : ℝ) :
    HasDerivAt (deriv^[3] logisticLoss1D)
      (logisticSigmoid u * (1 - logisticSigmoid u) *
        (1 - 6 * logisticSigmoid u + 6 * logisticSigmoid u ^ 2)) u := by
  have hs := hasDerivAt_logisticSigmoid u
  have hpoly : HasDerivAt
      (fun t ↦ -logisticSigmoid t + 3 * logisticSigmoid t ^ 2 - 2 * logisticSigmoid t ^ 3)
      (logisticSigmoid u * (1 - logisticSigmoid u) *
        (1 - 6 * logisticSigmoid u + 6 * logisticSigmoid u ^ 2)) u :=
    ((hs.neg.add ((hs.pow 2).const_mul 3)).sub ((hs.pow 3).const_mul 2)).congr_deriv (by ring)
  exact hpoly.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by rw [deriv3_logisticLoss1D]; ring)

/-- Pointwise fourth derivative formula for `logisticLoss1D`. -/
theorem deriv4_logisticLoss1D (u : ℝ) :
    (deriv^[4] logisticLoss1D) u = logisticSigmoid u * (1 - logisticSigmoid u) *
      (1 - 6 * logisticSigmoid u + 6 * logisticSigmoid u ^ 2) :=
  (hasDerivAt_deriv3_logisticLoss1D u).deriv

/-- Uniform bound `|(deriv^[4] logisticLoss1D) u| ≤ 1 / 4`. -/
theorem abs_deriv4_logisticLoss1D_le_quarter (u : ℝ) : |(deriv^[4] logisticLoss1D) u| ≤ 1 / 4 := by
  rw [deriv4_logisticLoss1D]
  have hp := mul_nonneg (logisticSigmoid_nonneg u) (one_sub_logisticSigmoid_pos u).le
  have hq := logisticSigmoid_mul_one_sub_le u
  have ha1 : -1 ≤ 1 - 6 * logisticSigmoid u + 6 * logisticSigmoid u ^ 2 := by
    nlinarith [sq_nonneg (logisticSigmoid u - 1 / 2)]
  have ha2 : 1 - 6 * logisticSigmoid u + 6 * logisticSigmoid u ^ 2 ≤ 1 := by nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_deriv2_or_3_sub_le {m : ℕ} (hm : m = 2 ∨ m = 3) (s t : ℝ) :
    |(deriv^[m] logisticLoss1D) s - (deriv^[m] logisticLoss1D) t| ≤ (1 / 4 : ℝ) * |s - t| := by
  have hd : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt (deriv^[m] logisticLoss1D)
      ((deriv^[m + 1] logisticLoss1D) u) Set.univ u := fun u _ ↦ by
    rcases hm with rfl | rfl
    · rw [deriv3_logisticLoss1D]; exact (hasDerivAt_deriv2_logisticLoss1D u).hasDerivWithinAt
    · rw [deriv4_logisticLoss1D]; exact (hasDerivAt_deriv3_logisticLoss1D u).hasDerivWithinAt
  have hb : ∀ u ∈ (Set.univ : Set ℝ), ‖(deriv^[m + 1] logisticLoss1D) u‖ ≤ 1 / 4 := fun u _ ↦ by
    rcases hm with rfl | rfl
    · exact abs_deriv3_logisticLoss1D_le_quarter u
    · exact abs_deriv4_logisticLoss1D_le_quarter u
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ t) (mem_univ s)

/-! ### Regularized binary logistic regression -/

/-- $\ell_2$-regularized binary logistic regression objective on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, lines 720–726). -/
noncomputable def logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) + (μ / 2) * ‖x‖ ^ 2

lemma logisticRegressionObj_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : logisticRegressionObj a b μ x = (1 / (n : ℝ)) *
      ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) + (μ / 2) * ‖x‖ ^ 2 := by
  unfold logisticRegressionObj; rfl

/-- Representation of `logisticRegressionObj` via `logisticLoss1D` on `b i • a i`. -/
theorem logisticRegressionObj_eq_sum_logisticLoss1D {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : logisticRegressionObj a b μ x =
      (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss1D ⟪b i • a i, x⟫_ℝ + (μ / 2) * ‖x‖ ^ 2 := by
  rw [logisticRegressionObj_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [logisticLoss1D_def, real_inner_smul_left]; ring_nf

/-- Top Hessian eigenvalue bound `L_eig = μ + (1 / (4 * n)) * ∑ i, (b i * ‖a i‖) ^ 2`. -/
noncomputable def logisticEigMax {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (μ : ℝ) : ℝ := μ + (1 / (4 * (n : ℝ))) * ∑ i : Fin n, (b i * ‖a i‖) ^ 2

lemma logisticEigMax_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (μ : ℝ) :
    logisticEigMax a b μ = μ + (1 / (4 * (n : ℝ))) * ∑ i : Fin n, (b i * ‖a i‖) ^ 2 := by
  unfold logisticEigMax; rfl

/-- Third-moment feature constant `(1 / (4 * n)) * ∑ i, |b i * ‖a i‖| ^ 3`. -/
noncomputable def logisticMoment3 {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) : ℝ := (1 / (4 * (n : ℝ))) * ∑ i : Fin n, |b i * ‖a i‖| ^ 3

lemma logisticMoment3_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    logisticMoment3 a b = (1 / (4 * (n : ℝ))) * ∑ i : Fin n, |b i * ‖a i‖| ^ 3 := by
  unfold logisticMoment3; rfl

/-- Fourth-moment feature constant `(1 / (4 * n)) * ∑ i, (b i * ‖a i‖) ^ 4`. -/
noncomputable def logisticMoment4 {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) : ℝ := (1 / (4 * (n : ℝ))) * ∑ i : Fin n, (b i * ‖a i‖) ^ 4

lemma logisticMoment4_def {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    logisticMoment4 a b = (1 / (4 * (n : ℝ))) * ∑ i : Fin n, (b i * ‖a i‖) ^ 4 := by
  unfold logisticMoment4; rfl

/-- Lower bound `μ ≤ logisticEigMax a b μ`. -/
theorem mu_le_logisticEigMax {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (μ : ℝ) : μ ≤ logisticEigMax a b μ := by
  rw [logisticEigMax_def]; exact le_add_of_nonneg_right (by positivity)

/-- Positivity `0 < logisticEigMax a b μ` whenever `0 < μ`. -/
theorem logisticEigMax_pos {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) : 0 < logisticEigMax a b μ := hμ.trans_le (mu_le_logisticEigMax a b μ)

/-- Nonnegativity `0 ≤ logisticMoment3 a b`. -/
theorem logisticMoment3_nonneg {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    0 ≤ logisticMoment3 a b := by rw [logisticMoment3_def]; positivity

/-- Nonnegativity `0 ≤ logisticMoment4 a b`. -/
theorem logisticMoment4_nonneg {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    0 ≤ logisticMoment4 a b := by rw [logisticMoment4_def]; positivity

/-- Quadratic coercivity `(μ / 2) * ‖x‖ ^ 2 ≤ logisticRegressionObj a b μ x`. -/
theorem half_mu_mul_norm_sq_le_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (μ / 2) * ‖x‖ ^ 2 ≤ logisticRegressionObj a b μ x := by
  rw [logisticRegressionObj_eq_sum_logisticLoss1D]
  have hnn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss1D ⟪b i • a i, x⟫_ℝ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ logisticLoss1D_nonneg _)
  linarith

/-- Nonnegativity `0 ≤ logisticRegressionObj a b μ x` when `0 ≤ μ`. -/
theorem logisticRegressionObj_nonneg {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ logisticRegressionObj a b μ x :=
  (mul_nonneg (by linarith) (sq_nonneg ‖x‖)).trans
    (half_mu_mul_norm_sq_le_logisticRegressionObj a b μ x)

/-- Smoothness `ContDiff ℝ ⊤ (logisticRegressionObj a b μ)`. -/
theorem contDiff_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ) :
    ContDiff ℝ ⊤ (logisticRegressionObj a b μ) := by
  rw [show logisticRegressionObj a b μ = fun x ↦ (1 / (n : ℝ)) *
      ∑ i : Fin n, logisticLoss1D ((innerSL ℝ (b i • a i)) x) + (μ / 2) * ‖x‖ ^ 2 by
    ext x; rw [logisticRegressionObj_eq_sum_logisticLoss1D]; rfl]
  exact (contDiff_const.mul (ContDiff.sum fun i _ ↦
    contDiff_logisticLoss1D.comp (innerSL ℝ (b i • a i)).contDiff)).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- Closed-form Euclidean gradient of `logisticRegressionObj a b μ`. -/
theorem gradient_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (logisticRegressionObj a b μ) x =
      (1 / (n : ℝ)) • ∑ i : Fin n, (-logisticSigmoid ⟪b i • a i, x⟫_ℝ) • (b i • a i) + μ • x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z ↦ logisticLoss1D ⟪b i • a i, z⟫_ℝ)
        ((-logisticSigmoid ⟪b i • a i, x⟫_ℝ) • innerSL ℝ (b i • a i)) x := fun i _ ↦
    (hasDerivAt_logisticLoss1D _).comp_hasFDerivAt x (innerSL ℝ (b i • a i)).hasFDerivAt
  have hsum : HasFDerivAt (fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, logisticLoss1D ⟪b i • a i, z⟫_ℝ)
      ((1 / (n : ℝ)) • ∑ i : Fin n,
        (-logisticSigmoid ⟪b i • a i, x⟫_ℝ) • innerSL ℝ (b i • a i)) x :=
    ((HasFDerivAt.sum hterm).const_mul (1 / (n : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_apply])
  have hd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x :=
    (contDiff_const.mul (contDiff_norm_sq ℝ (n := 1))).differentiable one_ne_zero x
  have hf := hd.hasGradientAt
  rw [(gradHessian_half_norm_sq x).1, hasGradientAt_iff_hasFDerivAt] at hf
  have hreg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖z‖ ^ 2)
      (μ • innerSL ℝ x) x :=
    (hf.const_mul μ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by ring)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (((hsum.add hreg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      simpa using logisticRegressionObj_eq_sum_logisticLoss1D a b μ z)).congr_fderiv
    (by ext h; simp [add_apply, smul_apply, sum_apply, inner_smul_left]))).gradient

private noncomputable def rankOneCLM {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := (innerSL ℝ w).smulRight w

private lemma gradHessian_logisticRegressionObj_eq {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradHessian (logisticRegressionObj a b μ) x =
      (1 / (n : ℝ)) • ∑ i : Fin n,
          ((deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) • rankOneCLM (b i • a i) +
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z ↦ (-logisticSigmoid ⟪b i • a i, z⟫_ℝ) • (b i • a i))
        (((deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) • rankOneCLM (b i • a i)) x := fun i _ ↦ by
    have hd : HasDerivAt (fun t ↦ -logisticSigmoid t)
        ((deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) ⟪b i • a i, x⟫_ℝ := by
      rw [deriv2_logisticLoss1D]; exact ((hasDerivAt_logisticSigmoid _).neg).congr_deriv (by ring)
    exact ((hd.comp_hasFDerivAt x (innerSL ℝ (b i • a i)).hasFDerivAt).smul_const
      (b i • a i)).congr_fderiv (by ext h; simp [rankOneCLM, mul_smul])
  have hsum : HasFDerivAt
      (fun z ↦ (1 / (n : ℝ)) • ∑ i : Fin n, (-logisticSigmoid ⟪b i • a i, z⟫_ℝ) • (b i • a i))
      ((1 / (n : ℝ)) • ∑ i : Fin n,
        ((deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) • rankOneCLM (b i • a i)) x :=
    ((HasFDerivAt.sum hterm).const_smul (1 / (n : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_apply])
  exact gradHessian_eq_of_hasFDerivAt
    ((hsum.add ((hasFDerivAt_id x).const_smul μ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simpa using gradient_logisticRegressionObj a b μ z))

/-- Closed-form Hessian action of `logisticRegressionObj a b μ` on a direction `h`. -/
theorem gradHessian_logisticRegressionObj_apply {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x h : EuclideanSpace ℝ (Fin d)) : gradHessian (logisticRegressionObj a b μ) x h =
      (1 / (n : ℝ)) • ∑ i : Fin n,
        (((deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) * ⟪b i • a i, h⟫_ℝ) • (b i • a i) +
      μ • h := by
  rw [gradHessian_logisticRegressionObj_eq]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.id_apply, rankOneCLM,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_smul]

private lemma inner_gradHessian_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x h v : EuclideanSpace ℝ (Fin d)) : ⟪gradHessian (logisticRegressionObj a b μ) x h, v⟫_ℝ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ * ⟪b i • a i, h⟫_ℝ * ⟪b i • a i, v⟫_ℝ +
      μ * ⟪h, v⟫_ℝ := by
  rw [gradHessian_logisticRegressionObj_apply, inner_add_left, inner_smul_left, inner_smul_left,
    sum_inner]; simp only [RCLike.conj_to_real, inner_smul_left, mul_assoc]

/-- Closed-form third directional derivative `thirdDerivVec` of `logisticRegressionObj a b μ`. -/
theorem thirdDerivVec_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (μ : ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) : thirdDerivVec (logisticRegressionObj a b μ) x u v =
      (1 / (n : ℝ)) • ∑ i : Fin n, (((deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) *
        ⟪b i • a i, u⟫_ℝ * ⟪b i • a i, v⟫_ℝ) • (b i • a i) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z ↦ ((deriv^[2] logisticLoss1D) ⟪b i • a i, z⟫_ℝ) • rankOneCLM (b i • a i))
        (((((deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) • innerSL ℝ (b i • a i))).smulRight
          (rankOneCLM (b i • a i))) x := fun i _ ↦ by
    have hd : HasDerivAt (deriv^[2] logisticLoss1D) ((deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ)
        ⟪b i • a i, x⟫_ℝ := by rw [deriv3_logisticLoss1D]; exact hasDerivAt_deriv2_logisticLoss1D _
    exact (hd.comp_hasFDerivAt x (innerSL ℝ (b i • a i)).hasFDerivAt).smul_const _
  have hsum : HasFDerivAt (fun z ↦ (1 / (n : ℝ)) • ∑ i : Fin n,
        ((deriv^[2] logisticLoss1D) ⟪b i • a i, z⟫_ℝ) • rankOneCLM (b i • a i))
      ((1 / (n : ℝ)) • ∑ i : Fin n, ((((deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ) •
        innerSL ℝ (b i • a i))).smulRight (rankOneCLM (b i • a i))) x :=
    ((HasFDerivAt.sum hterm).const_smul (1 / (n : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_apply])
  have hH := (hsum.add_const (μ • ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      simpa using gradHessian_logisticRegressionObj_eq a b μ z)
  rw [thirdDerivVec_def, hH.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    rankOneCLM, smul_eq_mul, mul_smul]

private lemma abs_inner_smul_le {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : |⟪b • a, h⟫_ℝ| ≤ |b * ‖a‖| * ‖h‖ := by
  simpa [norm_smul, Real.norm_eq_abs, abs_mul] using abs_real_inner_le_norm (b • a) h

/-- Uniform lower and upper Hessian quadratic-form bounds for `logisticRegressionObj a b μ`
when `0 < μ`. -/
theorem eigenvalue_bounds_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 < logisticEigMax a b μ ∧ ∀ x h : EuclideanSpace ℝ (Fin d),
      μ * ‖h‖ ^ 2 ≤ ⟪gradHessian (logisticRegressionObj a b μ) x h, h⟫_ℝ ∧
        ⟪gradHessian (logisticRegressionObj a b μ) x h, h⟫_ℝ ≤ logisticEigMax a b μ * ‖h‖ ^ 2 := by
  refine ⟨logisticEigMax_pos a b hμ, fun x h ↦ ?_⟩
  rw [inner_gradHessian_logisticRegressionObj, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
      (deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ * ⟪b i • a i, h⟫_ℝ * ⟪b i • a i, h⟫_ℝ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      by nlinarith [(deriv2_logisticLoss1D_pos ⟪b i • a i, x⟫_ℝ).le, sq_nonneg ⟪b i • a i, h⟫_ℝ])
  refine ⟨by linarith, ?_⟩; rw [logisticEigMax_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ * ⟪b i • a i, h⟫_ℝ * ⟪b i • a i, h⟫_ℝ ≤
        (1 / 4 : ℝ) * ((b i * ‖a i‖) ^ 2 * ‖h‖ ^ 2) := fun i _ ↦ by
    have hd2 := deriv2_logisticLoss1D_le_quarter ⟪b i • a i, x⟫_ℝ
    have hsq : ⟪b i • a i, h⟫_ℝ ^ 2 ≤ (b i * ‖a i‖) ^ 2 * ‖h‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_inner_smul_le _ _ h) 2
    nlinarith [deriv2_logisticLoss1D_pos ⟪b i • a i, x⟫_ℝ, sq_nonneg ⟪b i • a i, h⟫_ℝ]
  have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hmul; exact (add_le_add hmul le_rfl).trans_eq (by ring)

/-- For `0 < μ`, `logisticRegressionObj a b μ` satisfies `HasPosDefHessian`. -/
theorem hasPosDefHessian_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasPosDefHessian (logisticRegressionObj a b μ) := by
  have hcd : ContDiff ℝ 2 (logisticRegressionObj a b μ) :=
    (contDiff_logisticRegressionObj a b μ).of_le le_top
  have hloss := (strictConvexOn_univ_of_deriv2_pos contDiff_logisticLoss1D.continuous
    deriv2_logisticLoss1D_pos).convexOn
  refine hasPosDefHessian_iff.mpr
    ⟨hcd, ⟨convex_univ, fun x _ y _ α β hα hβ hab ↦ ?_⟩, fun x ↦
      isPosDefCLM_iff.mpr ⟨isSymmetric_gradHessian hcd.contDiffAt le_rfl, fun v hv ↦
        (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
          ((eigenvalue_bounds_logisticRegressionObj a b hμ).2 x v).1⟩⟩
  simp only [logisticRegressionObj_eq_sum_logisticLoss1D, smul_eq_mul]
  have hsum_conv : ∑ i : Fin n, logisticLoss1D ⟪b i • a i, α • x + β • y⟫_ℝ ≤
      α * ∑ i : Fin n, logisticLoss1D ⟪b i • a i, x⟫_ℝ +
        β * ∑ i : Fin n, logisticLoss1D ⟪b i • a i, y⟫_ℝ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact hloss.2 (mem_univ _) (mem_univ _) hα hβ hab
  have h1 := mul_le_mul_of_nonneg_left hsum_conv (by positivity : 0 ≤ 1 / (n : ℝ))
  have h2 := mul_le_mul_of_nonneg_left
    (hasPosDefHessian_half_norm_sq.convexOn.2 (mem_univ x) (mem_univ y) hα hβ hab) hμ.le
  simp only [smul_eq_mul] at h2; linarith

/-- Existence and uniqueness of the global minimizer of `logisticRegressionObj a b μ`. -/
theorem exists_isMinOn_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃! x_star : EuclideanSpace ℝ (Fin d),
      IsMinOn (logisticRegressionObj a b μ) Set.univ x_star := by
  let f := logisticRegressionObj a b μ; have hf := hasPosDefHessian_logisticRegressionObj a b hμ
  have hf0 : 0 ≤ f 0 := logisticRegressionObj_nonneg a b hμ.le 0
  let R : ℝ := Real.sqrt (2 * f 0 / μ); have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨x_star, _, hmin_ball⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    R).exists_isMinOn ⟨0, Metric.mem_closedBall_self hR⟩ hf.contDiff.continuous.continuousOn
  have hx_min : IsMinOn f Set.univ x_star := fun x _ ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hmin_ball hx
    · have hlt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have hsq : R ^ 2 < ‖x‖ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR, abs_norm])
      rw [Real.sq_sqrt (div_nonneg (by linarith) hμ.le), div_lt_iff₀ hμ] at hsq
      have h0 : f x_star ≤ f 0 := hmin_ball (Metric.mem_closedBall_self hR)
      have hc := half_mu_mul_norm_sq_le_logisticRegressionObj a b μ x
      change f x_star ≤ f x; linarith
  refine ⟨x_star, hx_min, fun y hy ↦ ?_⟩; by_contra hne
  have hst := hf.strictConvexOn.2 (mem_univ y) (mem_univ x_star) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : f x_star ≤ f ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x_star) := hx_min (mem_univ _)
  have h2 : f y ≤ f x_star := hy (mem_univ x_star); simp only [smul_eq_mul] at hst; linarith

private lemma norm_le_inv_sqrt_mu {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ≤ localNorm (logisticRegressionObj a b μ) x u / Real.sqrt μ := by
  have hlo := ((eigenvalue_bounds_logisticRegressionObj a b hμ).2 x u).1
  rw [← (hasPosDefHessian_logisticRegressionObj a b hμ).localNorm_sq x u] at hlo
  have hsq := Real.sqrt_le_sqrt hlo
  rw [Real.sqrt_mul hμ.le, Real.sqrt_sq (norm_nonneg u),
    Real.sqrt_sq (localNorm_nonneg _ x u)] at hsq
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hμ)).mpr (by linarith)

/-- Every initial point `x₀` induces a bounded sublevel-set local-norm diameter on
`logisticRegressionObj a b μ` when `0 < μ`. -/
theorem hasBoundedLevelSet_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : HasBoundedLevelSet (logisticRegressionObj a b μ) x₀
      (2 * Real.sqrt (2 * logisticEigMax a b μ * logisticRegressionObj a b μ x₀ / μ)) := by
  let f := logisticRegressionObj a b μ; let L := logisticEigMax a b μ
  have hf := hasPosDefHessian_logisticRegressionObj a b hμ; have hL := logisticEigMax_pos a b hμ
  refine hasBoundedLevelSet_iff.mpr ⟨by positivity, fun x hx y hy ↦ ?_⟩
  have hnorm_le : ∀ z ∈ initialLevelSet f x₀, ‖z‖ ≤ Real.sqrt (2 * f x₀ / μ) := fun z hz ↦ by
    have hz_le := (half_mu_mul_norm_sq_le_logisticRegressionObj a b μ z).trans
      (mem_initialLevelSet_iff.mp hz)
    simpa [Real.sqrt_sq (norm_nonneg z)] using
      Real.sqrt_le_sqrt (show ‖z‖ ^ 2 ≤ 2 * f x₀ / μ from (le_div_iff₀ hμ).mpr (by linarith))
  have hxy : ‖x - y‖ ≤ 2 * Real.sqrt (2 * f x₀ / μ) :=
    (norm_sub_le x y).trans (by linarith [hnorm_le x hx, hnorm_le y hy])
  have hloc : localNorm f x (x - y) ≤ Real.sqrt L * ‖x - y‖ := by
    have hhi := ((eigenvalue_bounds_logisticRegressionObj a b hμ).2 x (x - y)).2
    rw [← hf.localNorm_sq x (x - y)] at hhi
    simpa [Real.sqrt_sq (localNorm_nonneg _ x _), Real.sqrt_mul hL.le,
      Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hhi
  exact (hloc.trans (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg L))).trans_eq
    (by rw [mul_left_comm, ← Real.sqrt_mul hL.le]; congr 2; ring)

/-- Every iterate sequence on `logisticRegressionObj a b μ` (`0 < μ`) satisfies
`HasBoundedHessianChange` with parameter `γ = μ / logisticEigMax a b μ` (`UN.tex`, line 494). -/
theorem hasBoundedHessianChange_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    HasBoundedHessianChange (logisticRegressionObj a b μ) x (μ / logisticEigMax a b μ) := by
  let f := logisticRegressionObj a b μ; let L := logisticEigMax a b μ
  have hf := hasPosDefHessian_logisticRegressionObj a b hμ; have hL := logisticEigMax_pos a b hμ
  refine hasBoundedHessianChange_iff.mpr ⟨div_pos hμ hL, fun k ↦ ?_⟩
  let g := gradient f (x (k + 1))
  have hup : localDualNorm f (x (k + 1)) g ^ 2 ≤ ‖g‖ ^ 2 / μ := by
    have hle : localDualNorm f (x (k + 1)) g ≤ ‖g‖ / Real.sqrt μ :=
      (hf.localDualNorm_le_iff_forall_inner_le _ (by positivity)).mpr fun v hv ↦
        (abs_real_inner_le_norm g v).trans (by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ((norm_le_inv_sqrt_mu a b hμ
            (x (k + 1)) v).trans (div_le_div_of_nonneg_right hv (Real.sqrt_nonneg μ)))
            (norm_nonneg g))
    simpa [div_pow, Real.sq_sqrt hμ.le] using pow_le_pow_left₀ (localDualNorm_nonneg f _ g) hle 2
  have hlo : ‖g‖ ^ 2 / L ≤ localDualNorm f (x k) g ^ 2 := by
    by_cases hg : g = 0
    · simp [hg]
    · have hpos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
      have hcs := hf.inner_le_localDualNorm_mul_localNorm (x k) g g
      rw [real_inner_self_eq_norm_sq] at hcs
      have hloc_sq : localNorm f (x k) g ^ 2 ≤ L * ‖g‖ ^ 2 := by
        rw [hf.localNorm_sq]; exact ((eigenvalue_bounds_logisticRegressionObj a b hμ).2 _ g).2
      have hprod : ‖g‖ ^ 2 * ‖g‖ ^ 2 ≤ (localDualNorm f (x k) g ^ 2 * L) * ‖g‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (sq_nonneg ‖g‖) hcs 2
        nlinarith [mul_le_mul_of_nonneg_left hloc_sq (sq_nonneg (localDualNorm f (x k) g))]
      exact (div_le_iff₀ hL).mpr (le_of_mul_le_mul_right hprod hpos)
  calc (μ / L) * localDualNorm f (x (k + 1)) g ^ 2 ≤ (μ / L) * (‖g‖ ^ 2 / μ) :=
        mul_le_mul_of_nonneg_left hup (div_nonneg hμ.le hL.le)
    _ = ‖g‖ ^ 2 / L := by field_simp [hμ.ne', hL.ne']
    _ ≤ localDualNorm f (x k) g ^ 2 := hlo

private lemma prod_two_localNorm_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x h₁ h₂ : EuclideanSpace ℝ (Fin d))
    (hh₂ : localNorm (logisticRegressionObj a b μ) x h₂ ≤ 1) :
    ‖h₁‖ * ‖h₂‖ ≤ localNorm (logisticRegressionObj a b μ) x h₁ / μ :=
  (mul_le_mul (norm_le_inv_sqrt_mu a b hμ x h₁) ((norm_le_inv_sqrt_mu a b hμ x h₂).trans
    (div_le_div_of_nonneg_right hh₂ (Real.sqrt_nonneg μ))) (norm_nonneg _)
    (div_nonneg (localNorm_nonneg _ _ _) (Real.sqrt_nonneg μ))).trans_eq
    (by rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hμ.le])

private lemma prod_three_localNorm_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (x h₁ h₂ h₃ : EuclideanSpace ℝ (Fin d))
    (hh₃ : localNorm (logisticRegressionObj a b μ) x h₃ ≤ 1) : ‖h₁‖ * ‖h₂‖ * ‖h₃‖ ≤
      localNorm (logisticRegressionObj a b μ) x h₁ *
        localNorm (logisticRegressionObj a b μ) x h₂ / μ ^ (3 / 2 : ℝ) := by
  have hsqrt3 : μ * Real.sqrt μ = μ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hμ.le (by norm_num)]; norm_num
  rw [mul_assoc]; exact (mul_le_mul (norm_le_inv_sqrt_mu a b hμ x h₁)
    (prod_two_localNorm_le a b hμ x h₂ h₃ hh₃) (by positivity)
    (div_nonneg (localNorm_nonneg _ _ _) (Real.sqrt_nonneg μ))).trans_eq (by rw [← hsqrt3]; ring)

private lemma prod_four_localNorm_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (x h₁ h₂ h₃ h₄ : EuclideanSpace ℝ (Fin d))
    (hh₄ : localNorm (logisticRegressionObj a b μ) x h₄ ≤ 1) : ‖h₁‖ * ‖h₂‖ * ‖h₃‖ * ‖h₄‖ ≤
      localNorm (logisticRegressionObj a b μ) x h₁ * localNorm (logisticRegressionObj a b μ) x h₂ *
        localNorm (logisticRegressionObj a b μ) x h₃ / μ ^ 2 := by
  have h12 := mul_le_mul (norm_le_inv_sqrt_mu a b hμ x h₁) (norm_le_inv_sqrt_mu a b hμ x h₂)
    (norm_nonneg h₂) (div_nonneg (localNorm_nonneg _ _ _) (Real.sqrt_nonneg μ))
  rw [show ‖h₁‖ * ‖h₂‖ * ‖h₃‖ * ‖h₄‖ = (‖h₁‖ * ‖h₂‖) * (‖h₃‖ * ‖h₄‖) by ring]
  refine (mul_le_mul h12 (prod_two_localNorm_le a b hμ x h₃ h₄ hh₄) (by positivity) (mul_nonneg
    (div_nonneg (localNorm_nonneg _ _ _) (Real.sqrt_nonneg μ))
    (div_nonneg (localNorm_nonneg _ _ _) (Real.sqrt_nonneg μ)))).trans_eq ?_
  have hs := (Real.sqrt_pos.mpr hμ).ne'; field_simp [hμ.ne', hs]; rw [Real.sq_sqrt hμ.le]; ring

private lemma abs_hess_or_td_sum_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (k : ℕ) (c dbound rhs : Fin n → ℝ) (hd : ∀ i, |c i| ≤ dbound i) (P : ℝ)
    (hprod : ∀ i, |rhs i| ≤ |b i * ‖a i‖| ^ k * P) : |(1 / (n : ℝ)) * ∑ i : Fin n, c i * rhs i| ≤
      ((1 / (n : ℝ)) * ∑ i : Fin n, dbound i * |b i * ‖a i‖| ^ k) * P := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |c i * rhs i| ≤ dbound i * |b i * ‖a i‖| ^ k * P := fun i _ ↦ by
    rw [abs_mul]; exact (mul_le_mul (hd i) (hprod i) (abs_nonneg _)
      ((abs_nonneg _).trans (hd i))).trans_eq (by ring)
  have hsum := mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hterm)) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [← Finset.sum_mul] at hsum; exact hsum.trans_eq (by ring)

private lemma abs_hess_sub_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (μ : ℝ) (x y h v : EuclideanSpace ℝ (Fin d)) (dbound : Fin n → ℝ)
    (hd : ∀ i, |(deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ -
      (deriv^[2] logisticLoss1D) ⟪b i • a i, y⟫_ℝ| ≤ dbound i) :
    |⟪gradHessian (logisticRegressionObj a b μ) x h -
        gradHessian (logisticRegressionObj a b μ) y h, v⟫_ℝ| ≤
      ((1 / (n : ℝ)) * ∑ i : Fin n, dbound i * |b i * ‖a i‖| ^ 2) * (‖h‖ * ‖v‖) := by
  have heq : ⟪gradHessian (logisticRegressionObj a b μ) x h -
        gradHessian (logisticRegressionObj a b μ) y h, v⟫_ℝ =
      (1 / (n : ℝ)) * ∑ i : Fin n, ((deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ -
        (deriv^[2] logisticLoss1D) ⟪b i • a i, y⟫_ℝ) * (⟪b i • a i, h⟫_ℝ * ⟪b i • a i, v⟫_ℝ) := by
    rw [inner_sub_left, inner_gradHessian_logisticRegressionObj,
      inner_gradHessian_logisticRegressionObj, add_sub_add_right_eq_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [heq]; refine abs_hess_or_td_sum_le a b 2 _ dbound _ hd (‖h‖ * ‖v‖) fun i ↦ ?_
  rw [abs_mul]; exact (mul_le_mul (abs_inner_smul_le _ _ _) (abs_inner_smul_le _ _ _)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_td_sub_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (μ : ℝ) (x y h₁ h₂ h₃ : EuclideanSpace ℝ (Fin d)) (dbound : Fin n → ℝ)
    (hd : ∀ i, |(deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ -
      (deriv^[3] logisticLoss1D) ⟪b i • a i, y⟫_ℝ| ≤ dbound i) :
    |⟪thirdDerivVec (logisticRegressionObj a b μ) x h₁ h₂ -
        thirdDerivVec (logisticRegressionObj a b μ) y h₁ h₂, h₃⟫_ℝ| ≤
      ((1 / (n : ℝ)) * ∑ i : Fin n, dbound i * |b i * ‖a i‖| ^ 3) * (‖h₁‖ * ‖h₂‖ * ‖h₃‖) := by
  have heq : ⟪thirdDerivVec (logisticRegressionObj a b μ) x h₁ h₂ -
        thirdDerivVec (logisticRegressionObj a b μ) y h₁ h₂, h₃⟫_ℝ =
      (1 / (n : ℝ)) * ∑ i : Fin n, ((deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ -
        (deriv^[3] logisticLoss1D) ⟪b i • a i, y⟫_ℝ) *
        (⟪b i • a i, h₁⟫_ℝ * ⟪b i • a i, h₂⟫_ℝ * ⟪b i • a i, h₃⟫_ℝ) := by
    rw [inner_sub_left, thirdDerivVec_logisticRegressionObj, thirdDerivVec_logisticRegressionObj,
      inner_smul_left, inner_smul_left, sum_inner, sum_inner, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.conj_to_real, inner_smul_left]; ring
  rw [heq]; refine abs_hess_or_td_sum_le a b 3 _ dbound _ hd (‖h₁‖ * ‖h₂‖ * ‖h₃‖) fun i ↦ ?_
  rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul (abs_inner_smul_le _ _ _)
    (abs_inner_smul_le _ _ _) (abs_nonneg _) (by positivity)) (abs_inner_smul_le _ _ _)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_deriv_sub_inner_le {m d : ℕ} (hm : m = 2 ∨ m = 3)
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |(deriv^[m] logisticLoss1D) ⟪b • a, x⟫_ℝ - (deriv^[m] logisticLoss1D) ⟪b • a, y⟫_ℝ| ≤
      (1 / 4 : ℝ) * |b * ‖a‖| * ‖x - y‖ :=
  (abs_deriv2_or_3_sub_le hm _ _).trans (by
    rw [← inner_sub_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_inner_smul_le a b (x - y)) (by norm_num))

private lemma localDualNorm_hess_sub_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (x y h : EuclideanSpace ℝ (Fin d)) (dbound : Fin n → ℝ)
    (hd : ∀ i, |(deriv^[2] logisticLoss1D) ⟪b i • a i, x⟫_ℝ -
      (deriv^[2] logisticLoss1D) ⟪b i • a i, y⟫_ℝ| ≤ dbound i) {S C : ℝ} (hC : 0 ≤ C)
    (hsum : (1 / (n : ℝ)) * ∑ i : Fin n, dbound i * |b i * ‖a i‖| ^ 2 = S)
    (hprod : ∀ v, localNorm (logisticRegressionObj a b μ) x v ≤ 1 → S * (‖h‖ * ‖v‖) ≤ C) :
    localDualNorm (logisticRegressionObj a b μ) x (gradHessian (logisticRegressionObj a b μ) x h -
      gradHessian (logisticRegressionObj a b μ) y h) ≤ C :=
  ((hasPosDefHessian_logisticRegressionObj a b hμ).localDualNorm_le_iff_forall_inner_le x hC).mpr
    fun v hv ↦ by
      have h1 := abs_hess_sub_le a b μ x y h v dbound hd; rw [hsum] at h1
      exact h1.trans (hprod v hv)

private lemma localDualNorm_td_sub_le {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (x y h₁ h₂ : EuclideanSpace ℝ (Fin d))
    (dbound : Fin n → ℝ) (hd : ∀ i, |(deriv^[3] logisticLoss1D) ⟪b i • a i, x⟫_ℝ -
      (deriv^[3] logisticLoss1D) ⟪b i • a i, y⟫_ℝ| ≤ dbound i) {S C : ℝ} (hC : 0 ≤ C)
    (hsum : (1 / (n : ℝ)) * ∑ i : Fin n, dbound i * |b i * ‖a i‖| ^ 3 = S)
    (hprod : ∀ h₃, localNorm (logisticRegressionObj a b μ) x h₃ ≤ 1 →
      S * (‖h₁‖ * ‖h₂‖ * ‖h₃‖) ≤ C) :
    localDualNorm (logisticRegressionObj a b μ) x
      (thirdDerivVec (logisticRegressionObj a b μ) x h₁ h₂ -
        thirdDerivVec (logisticRegressionObj a b μ) y h₁ h₂) ≤ C :=
  ((hasPosDefHessian_logisticRegressionObj a b hμ).localDualNorm_le_iff_forall_inner_le x hC).mpr
    fun h₃ hh₃ ↦ by
      have h1 := abs_td_sub_le a b μ x y h₁ h₂ h₃ dbound hd; rw [hsum] at h1
      exact h1.trans (hprod h₃ hh₃)

/-- Second-order local-norm Hölder smoothness at `ν = 0` (`p = 2, ν = 0`) for
`logisticRegressionObj a b μ` when `0 < μ`. -/
theorem isLocalHessianHolder_zero_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsLocalHessianHolder (logisticRegressionObj a b μ) 0 ((logisticEigMax a b μ - μ) / μ) := by
  let f := logisticRegressionObj a b μ; have hf := hasPosDefHessian_logisticRegressionObj a b hμ
  have hM : 0 ≤ (logisticEigMax a b μ - μ) / μ :=
    div_nonneg (sub_nonneg.mpr (mu_le_logisticEigMax a b μ)) hμ.le
  rw [isLocalHessianHolder_iff]; refine ⟨hf, ⟨le_rfl, zero_le_one⟩, hM, fun x y h ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  refine localDualNorm_hess_sub_le a b hμ x y h (fun _ ↦ 1 / 4) (fun i ↦ abs_le.mpr
    ⟨by linarith [(deriv2_logisticLoss1D_pos ⟪b i • a i, x⟫_ℝ).le,
        deriv2_logisticLoss1D_le_quarter ⟪b i • a i, y⟫_ℝ],
      by linarith [(deriv2_logisticLoss1D_pos ⟪b i • a i, y⟫_ℝ).le,
        deriv2_logisticLoss1D_le_quarter ⟪b i • a i, x⟫_ℝ]⟩)
    (mul_nonneg hM (localNorm_nonneg f x h))
    (by simp only [sq_abs, ← Finset.mul_sum, logisticEigMax_def]; ring) fun v hv ↦
      (mul_le_mul_of_nonneg_left (prod_two_localNorm_le a b hμ x h v hv)
        (sub_nonneg.mpr (mu_le_logisticEigMax a b μ))).trans_eq (by ring)

/-- Second-order local-norm Lipschitz smoothness (`p = 2, ν = 1`) for
`logisticRegressionObj a b μ` when `0 < μ`. -/
theorem isLocalHessianHolder_one_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsLocalHessianHolder (logisticRegressionObj a b μ) 1
      (logisticMoment3 a b / μ ^ (3 / 2 : ℝ)) := by
  let f := logisticRegressionObj a b μ; have hf := hasPosDefHessian_logisticRegressionObj a b hμ
  have hL : 0 ≤ logisticMoment3 a b / μ ^ (3 / 2 : ℝ) :=
    div_nonneg (logisticMoment3_nonneg a b) (by positivity)
  rw [isLocalHessianHolder_iff]; refine ⟨hf, ⟨zero_le_one, le_rfl⟩, hL, fun x y h ↦ ?_⟩
  rw [Real.rpow_one]
  refine localDualNorm_hess_sub_le a b hμ x y h (fun i ↦ (1 / 4 : ℝ) * |b i * ‖a i‖| * ‖x - y‖)
    (fun i ↦ abs_deriv_sub_inner_le (Or.inl rfl) (a i) (b i) x y)
    (mul_nonneg (mul_nonneg hL (localNorm_nonneg f x (x - y))) (localNorm_nonneg f x h))
    (S := logisticMoment3 a b * ‖x - y‖)
    (by simp only [logisticMoment3_def, show ∀ i : Fin n, (1 / 4 : ℝ) * |b i * ‖a i‖| * ‖x - y‖ *
      |b i * ‖a i‖| ^ 2 = (1 / 4 * ‖x - y‖) * |b i * ‖a i‖| ^ 3 by intro i; ring,
      ← Finset.mul_sum]; ring) fun v hv ↦ by
      rw [show logisticMoment3 a b * ‖x - y‖ * (‖h‖ * ‖v‖) =
        logisticMoment3 a b * (‖x - y‖ * ‖h‖ * ‖v‖) by ring]
      exact (mul_le_mul_of_nonneg_left (prod_three_localNorm_le a b hμ x (x - y) h v hv)
        (logisticMoment3_nonneg a b)).trans_eq (by ring)

/-- Second-order local-norm Hölder smoothness (`p = 2`) for `logisticRegressionObj a b μ` at
every exponent `ν ∈ [0, 1]` when `0 < μ`. -/
theorem isLocalHessianHolder_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : ν ∈ Icc 0 1) : IsLocalHessianHolder (logisticRegressionObj a b μ) ν
      (((logisticEigMax a b μ - μ) / μ) ^ (1 - ν) *
        (logisticMoment3 a b / μ ^ (3 / 2 : ℝ)) ^ ν) :=
  (isLocalHessianHolder_zero_logisticRegressionObj a b hμ).log_convex_zero_one
    (isLocalHessianHolder_one_logisticRegressionObj a b hμ) hν.1 hν.2

/-- Third-order local-norm Hölder smoothness at `ν = 0` (`p = 3, ν = 0`) for
`logisticRegressionObj a b μ` when `0 < μ`. -/
theorem isLocalThirdDerivHolder_zero_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsLocalThirdDerivHolder (logisticRegressionObj a b μ) 0
      (2 * logisticMoment3 a b / μ ^ (3 / 2 : ℝ)) := by
  let f := logisticRegressionObj a b μ; have hf := hasPosDefHessian_logisticRegressionObj a b hμ
  have hL : 0 ≤ 2 * logisticMoment3 a b / μ ^ (3 / 2 : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two (logisticMoment3_nonneg a b)) (by positivity)
  rw [isLocalThirdDerivHolder_iff]
  refine ⟨(contDiff_logisticRegressionObj a b μ).of_le le_top, hf, ⟨le_rfl, zero_le_one⟩, hL,
    fun x y h₁ h₂ ↦ ?_⟩; rw [Real.rpow_zero, mul_one]
  refine localDualNorm_td_sub_le a b hμ x y h₁ h₂ (fun _ ↦ 1 / 2) (fun i ↦ (abs_sub _ _).trans
    (by linarith [abs_deriv3_logisticLoss1D_le_quarter ⟪b i • a i, x⟫_ℝ,
      abs_deriv3_logisticLoss1D_le_quarter ⟪b i • a i, y⟫_ℝ]))
    (mul_nonneg (mul_nonneg hL (localNorm_nonneg f x h₁)) (localNorm_nonneg f x h₂))
    (by simp only [logisticMoment3_def, ← Finset.mul_sum]; ring) fun h₃ hh₃ ↦
      (mul_le_mul_of_nonneg_left (prod_three_localNorm_le a b hμ x h₁ h₂ h₃ hh₃)
        (mul_nonneg zero_le_two (logisticMoment3_nonneg a b))).trans_eq (by ring)

/-- Third-order local-norm Lipschitz smoothness (`p = 3, ν = 1`) for
`logisticRegressionObj a b μ` when `0 < μ`. -/
theorem isLocalThirdDerivHolder_one_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsLocalThirdDerivHolder (logisticRegressionObj a b μ) 1 (logisticMoment4 a b / μ ^ 2) := by
  let f := logisticRegressionObj a b μ; have hf := hasPosDefHessian_logisticRegressionObj a b hμ
  have hL : 0 ≤ logisticMoment4 a b / μ ^ 2 := div_nonneg (logisticMoment4_nonneg a b) (sq_nonneg μ)
  rw [isLocalThirdDerivHolder_iff]
  refine ⟨(contDiff_logisticRegressionObj a b μ).of_le le_top, hf, ⟨zero_le_one, le_rfl⟩, hL,
    fun x y h₁ h₂ ↦ ?_⟩; rw [Real.rpow_one]
  refine localDualNorm_td_sub_le a b hμ x y h₁ h₂ (fun i ↦ (1 / 4 : ℝ) * |b i * ‖a i‖| * ‖x - y‖)
    (fun i ↦ abs_deriv_sub_inner_le (Or.inr rfl) (a i) (b i) x y)
    (mul_nonneg (mul_nonneg (mul_nonneg hL (localNorm_nonneg f x (x - y)))
      (localNorm_nonneg f x h₁)) (localNorm_nonneg f x h₂))
    (S := logisticMoment4 a b * ‖x - y‖)
    (by
      have h4 : ∀ z : ℝ, |z| ^ 4 = z ^ 4 := fun z ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      simp only [logisticMoment4_def, show ∀ i : Fin n, (1 / 4 : ℝ) * |b i * ‖a i‖| * ‖x - y‖ *
        |b i * ‖a i‖| ^ 3 = (1 / 4 * ‖x - y‖) * (b i * ‖a i‖) ^ 4 by
        intro i; rw [← h4 (b i * ‖a i‖)]; ring, ← Finset.mul_sum]; ring) fun h₃ hh₃ ↦ by
      rw [show logisticMoment4 a b * ‖x - y‖ * (‖h₁‖ * ‖h₂‖ * ‖h₃‖) =
        logisticMoment4 a b * (‖x - y‖ * ‖h₁‖ * ‖h₂‖ * ‖h₃‖) by ring]
      exact (mul_le_mul_of_nonneg_left (prod_four_localNorm_le a b hμ x (x - y) h₁ h₂ h₃ hh₃)
        (logisticMoment4_nonneg a b)).trans_eq (by ring)

/-- Third-order local-norm Hölder smoothness (`p = 3`) for `logisticRegressionObj a b μ` at
every exponent `ν ∈ [0, 1]` when `0 < μ`. -/
theorem isLocalThirdDerivHolder_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : ν ∈ Icc 0 1) : IsLocalThirdDerivHolder (logisticRegressionObj a b μ) ν
      ((2 * logisticMoment3 a b / μ ^ (3 / 2 : ℝ)) ^ (1 - ν) *
        (logisticMoment4 a b / μ ^ 2) ^ ν) :=
  (isLocalThirdDerivHolder_zero_logisticRegressionObj a b hμ).log_convex_zero_one
    (isLocalThirdDerivHolder_one_logisticRegressionObj a b hμ) hν.1 hν.2

/-- Unified local-norm Hölder smoothness (`IsLocalHolderSmooth`) of `logisticRegressionObj a b μ`
for both `p = 2` and `p = 3` and every `ν ∈ [0, 1]` when `0 < μ`. -/
theorem isLocalHolderSmooth_logisticRegressionObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {p : ℕ} {μ ν : ℝ}
    (hp : p = 2 ∨ p = 3) (hμ : 0 < μ) (hν : ν ∈ Icc 0 1) :
    ∃ L : ℝ, IsLocalHolderSmooth (logisticRegressionObj a b μ) p ν L := by
  rcases hp with rfl | rfl
  · exact ⟨_, (isLocalHolderSmooth_two _ _ _).mpr
      (isLocalHessianHolder_logisticRegressionObj a b hμ hν)⟩
  · exact ⟨_, (isLocalHolderSmooth_three _ _ _).mpr
      (isLocalThirdDerivHolder_logisticRegressionObj a b hμ hν)⟩

/-- Feature vectors `a 0 = e₀`, `a 1 = e₁` for the concrete 2D logistic regression witness. -/
noncomputable def sampleLogisticData : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 1 1

/-- Binary labels `b 0 = 1`, `b 1 = -1` for the concrete logistic regression witness. -/
def sampleLogisticLabels : Fin 2 → ℝ | 0 => 1 | 1 => -1

/-- First feature vector `sampleLogisticData 0 = e₀`. -/
lemma sampleLogisticData_zero :
    sampleLogisticData 0 = EuclideanSpace.single 0 1 := by
  unfold sampleLogisticData; rfl

/-- Second feature vector `sampleLogisticData 1 = e₁`. -/
lemma sampleLogisticData_one :
    sampleLogisticData 1 = EuclideanSpace.single 1 1 := by
  unfold sampleLogisticData; rfl

/-- First binary label `sampleLogisticLabels 0 = 1`. -/
lemma sampleLogisticLabels_zero : sampleLogisticLabels 0 = 1 := by
  unfold sampleLogisticLabels; rfl

/-- Second binary label `sampleLogisticLabels 1 = -1`. -/
lemma sampleLogisticLabels_one : sampleLogisticLabels 1 = -1 := by
  unfold sampleLogisticLabels; rfl

/-- Concrete 2D regularized logistic regression objective with `μ = 10⁻³` (`UN.tex`, line 720). -/
noncomputable def sampleLogisticObj : EuclideanSpace ℝ (Fin 2) → ℝ :=
  logisticRegressionObj sampleLogisticData sampleLogisticLabels (1 / 1000)

lemma sampleLogisticObj_def : sampleLogisticObj =
    logisticRegressionObj sampleLogisticData sampleLogisticLabels (1 / 1000) := by
  unfold sampleLogisticObj; rfl

/-- `sampleLogisticObj` satisfies `HasPosDefHessian`. -/
theorem hasPosDefHessian_sampleLogisticObj : HasPosDefHessian sampleLogisticObj := by
  rw [sampleLogisticObj_def]; exact hasPosDefHessian_logisticRegressionObj _ _ (by norm_num)

/-- `sampleLogisticObj` has a nonzero third directional derivative (non-quadratic witness). -/
theorem exists_thirdDerivVec_sampleLogisticObj_ne_zero :
    ∃ x h : EuclideanSpace ℝ (Fin 2), thirdDerivVec sampleLogisticObj x h h ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1; refine ⟨e₀, e₀, ?_⟩
  rw [sampleLogisticObj_def, thirdDerivVec_logisticRegressionObj, Fin.sum_univ_two]
  have hw0 : sampleLogisticLabels 0 • sampleLogisticData 0 = e₀ := by
    simp [sampleLogisticLabels, sampleLogisticData, e₀]
  have hw1 : ⟪sampleLogisticLabels 1 • sampleLogisticData 1, e₀⟫_ℝ = 0 := by
    rw [sampleLogisticLabels, sampleLogisticData, neg_one_smul, inner_neg_left]
    simp [e₀, EuclideanSpace.inner_single_right]
  have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  rw [hw0, hw1, he00]; simp only [mul_zero, zero_mul, zero_smul, add_zero, mul_one, smul_smul]
  intro hzero; have he0_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrArg (fun v ↦ v.ofLp 0) h0
  have hd3 : (deriv^[3] logisticLoss1D) 1 = 0 := by
    have hsc : (1 / (2 : ℝ)) * (deriv^[3] logisticLoss1D) 1 = 0 :=
      (smul_eq_zero.mp (by simpa using hzero)).resolve_right he0_ne; linarith
  rw [deriv3_logisticLoss1D] at hd3
  have hs_lt : logisticSigmoid 1 < 1 / 2 := by
    rw [logisticSigmoid_def, inv_lt_iff_one_lt_mul₀ (one_add_exp_pos 1)]
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  exact (by nlinarith [mul_pos (logisticSigmoid_pos 1) (one_sub_logisticSigmoid_pos 1)] :
    -logisticSigmoid 1 * (1 - logisticSigmoid 1) * (1 - 2 * logisticSigmoid 1) < 0).ne hd3

/-- The Hessian of `sampleLogisticObj` is non-constant across `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_const_gradHessian_sampleLogisticObj :
    ¬ ∀ x y : EuclideanSpace ℝ (Fin 2),
      gradHessian sampleLogisticObj x = gradHessian sampleLogisticObj y := by
  intro hc; obtain ⟨x, h, hne⟩ := exists_thirdDerivVec_sampleLogisticObj_ne_zero; apply hne
  rw [thirdDerivVec_def, show gradHessian sampleLogisticObj = fun _ ↦
    gradHessian sampleLogisticObj 0 from funext fun z ↦ hc z 0, fderiv_const_apply]; simp

/-! ### Power-penalized polytope feasibility -/

/-- Polytope `{x ∈ ℝ^d | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` (`UN.tex`, line 729). -/
def polytopeSet {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i}

lemma polytopeSet_def {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    polytopeSet a b = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i} := by unfold polytopeSet; rfl

lemma mem_polytopeSet_iff {m d : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin d)}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ polytopeSet a b ↔ ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i := by rw [polytopeSet_def]; rfl

/-- Every `polytopeSet a b` is convex. -/
theorem convex_polytopeSet {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    Convex ℝ (polytopeSet a b) := fun x hx y hy α β hα hβ hab ↦ by
  rw [mem_polytopeSet_iff] at hx hy ⊢; intro i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc α * ⟪a i, x⟫_ℝ + β * ⟪a i, y⟫_ℝ ≤ α * b i + β * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hα) (mul_le_mul_of_nonneg_left (hy i) hβ)
    _ = b i := by linear_combination b i * hab

/-- Power-penalized polytope feasibility objective (`UN.tex`, line 731). -/
noncomputable def polytopeFeasibilityObj {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, max (⟪a i, x⟫_ℝ - b i) 0 ^ p

lemma polytopeFeasibilityObj_def {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polytopeFeasibilityObj a b p x = ∑ i : Fin m, max (⟪a i, x⟫_ℝ - b i) 0 ^ p := by
  unfold polytopeFeasibilityObj; rfl

/-- Nonnegativity `0 ≤ polytopeFeasibilityObj a b p x` for all `x`. -/
theorem polytopeFeasibilityObj_nonneg {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ polytopeFeasibilityObj a b p x := by
  rw [polytopeFeasibilityObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) p

/-- For `0 < p`, `polytopeFeasibilityObj a b p x = 0` if and only if `x ∈ polytopeSet a b`. -/
theorem polytopeFeasibilityObj_eq_zero_iff {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d)) :
    polytopeFeasibilityObj a b p x = 0 ↔ x ∈ polytopeSet a b := by
  rw [polytopeFeasibilityObj_def, mem_polytopeSet_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) p]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := (Real.rpow_eq_zero (le_max_right _ 0) hp.ne').mp (h i (Finset.mem_univ i))
    linarith [(le_max_left _ 0).trans_eq hi]
  · rw [max_eq_right (sub_nonpos.mpr (h i)), Real.zero_rpow hp.ne']

/-- Any feasible point `x_star ∈ polytopeSet a b` globally minimizes `polytopeFeasibilityObj`
when `0 < p`. -/
theorem isMinOn_polytopeFeasibilityObj_of_mem {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) {p : ℝ} (hp : 0 < p) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx : x_star ∈ polytopeSet a b) : IsMinOn (polytopeFeasibilityObj a b p) Set.univ x_star :=
  fun x _ ↦ by
    change polytopeFeasibilityObj a b p x_star ≤ polytopeFeasibilityObj a b p x
    rw [(polytopeFeasibilityObj_eq_zero_iff a b hp x_star).mpr hx]
    exact polytopeFeasibilityObj_nonneg a b p x

/-- Synthetic feasibility construction (`UN.tex`, line 735): `b i = ⟪a i, x_star⟫_ℝ` makes
`x_star` a global minimizer for `0 < p`. -/
theorem isMinOn_polytopeFeasibilityObj_synthetic {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    {p : ℝ} (hp : 0 < p) (x_star : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (polytopeFeasibilityObj a (fun i ↦ ⟪a i, x_star⟫_ℝ) p) Set.univ x_star :=
  isMinOn_polytopeFeasibilityObj_of_mem a _ hp (mem_polytopeSet_iff.mpr fun _ ↦ le_rfl)

/-- Global convexity `ConvexOn ℝ Set.univ (polytopeFeasibilityObj a b p)` for `1 ≤ p`. -/
theorem convexOn_polytopeFeasibilityObj {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (polytopeFeasibilityObj a b p) := by
  have hrpow := convexOn_rpow hp; refine ⟨convex_univ, fun x _ y _ α β hα hβ hab ↦ ?_⟩
  simp only [polytopeFeasibilityObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hhinge : max (⟪a i, α • x + β • y⟫_ℝ - b i) 0 ≤
      α * max (⟪a i, x⟫_ℝ - b i) 0 + β * max (⟪a i, y⟫_ℝ - b i) 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      show α * ⟪a i, x⟫_ℝ + β * ⟪a i, y⟫_ℝ - b i =
        α * (⟪a i, x⟫_ℝ - b i) + β * (⟪a i, y⟫_ℝ - b i) by linear_combination b i * hab]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) hβ))
      (add_nonneg (mul_nonneg hα (le_max_right _ 0)) (mul_nonneg hβ (le_max_right _ 0)))
  exact (Real.rpow_le_rpow (le_max_right _ 0) hhinge (zero_le_one.trans hp)).trans
    (hrpow.2 (mem_Ici.mpr (le_max_right _ 0)) (mem_Ici.mpr (le_max_right _ 0)) hα hβ hab)

/-! ### Rosenbrock function -/

/-- $d$-dimensional Rosenbrock function (`UN.tex`, lines 739–748). -/
noncomputable def rosenbrockObj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin (d - 1),
  (100 * (x.ofLp ⟨i.1 + 1, by omega⟩ - x.ofLp ⟨i.1, by omega⟩ ^ 2) ^ 2 +
    (1 - x.ofLp ⟨i.1, by omega⟩) ^ 2)

lemma rosenbrockObj_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rosenbrockObj x = ∑ i : Fin (d - 1),
      (100 * (x.ofLp ⟨i.1 + 1, by omega⟩ - x.ofLp ⟨i.1, by omega⟩ ^ 2) ^ 2 +
        (1 - x.ofLp ⟨i.1, by omega⟩) ^ 2) := by unfold rosenbrockObj; rfl

/-- Smoothness `ContDiff ℝ ⊤ rosenbrockObj`. -/
theorem contDiff_rosenbrockObj {d : ℕ} : ContDiff ℝ ⊤ (rosenbrockObj (d := d)) := by
  unfold rosenbrockObj; refine ContDiff.sum fun i _ ↦ ?_
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨i.1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin d)).contDiff
  have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨i.1 + 1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 1, by omega⟩ : Fin d)).contDiff
  exact (contDiff_const.mul ((hc1.sub (hc0.pow 2)).pow 2)).add ((contDiff_const.sub hc0).pow 2)

/-- Nonnegativity `0 ≤ rosenbrockObj x` for all `x`. -/
theorem rosenbrockObj_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rosenbrockObj x := by
  rw [rosenbrockObj_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `rosenbrockObj` vanishes at `allOnes d`. -/
@[simp] theorem rosenbrockObj_allOnes (d : ℕ) : rosenbrockObj (allOnes d) = 0 := by
  rw [rosenbrockObj_def]; simp

/-- `allOnes d` is a global minimizer of `rosenbrockObj` on `Set.univ`. -/
theorem isMinOn_rosenbrockObj_allOnes (d : ℕ) :
    IsMinOn rosenbrockObj Set.univ (allOnes d) := fun _ _ ↦ by
  change rosenbrockObj (allOnes d) ≤ rosenbrockObj _; rw [rosenbrockObj_allOnes]
  exact rosenbrockObj_nonneg _

/-- For `2 ≤ d`, `rosenbrockObj x = 0` if and only if `x = allOnes d` (`UN.tex`, line 747). -/
theorem rosenbrockObj_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    rosenbrockObj x = 0 ↔ x = allOnes d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [rosenbrockObj_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at h
  have hcoord : ∀ (k : ℕ) (hk : k < d - 1),
      x.ofLp ⟨k, by omega⟩ = 1 ∧ x.ofLp ⟨k + 1, by omega⟩ = x.ofLp ⟨k, by omega⟩ ^ 2 := by
    intro k hk
    have hi := h ⟨k, hk⟩ (Finset.mem_univ _)
    dsimp only at hi
    have hnn1 : 0 ≤ (x.ofLp ⟨k + 1, by omega⟩ - x.ofLp ⟨k, by omega⟩ ^ 2) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (1 - x.ofLp ⟨k, by omega⟩) ^ 2 := sq_nonneg _
    have h1 : (1 - x.ofLp ⟨k, by omega⟩) ^ 2 = 0 := by linarith
    have h2 : (x.ofLp ⟨k + 1, by omega⟩ - x.ofLp ⟨k, by omega⟩ ^ 2) ^ 2 = 0 := by linarith
    exact ⟨by linarith [sq_eq_zero_iff.mp h1], by linarith [sq_eq_zero_iff.mp h2]⟩
  ext j; rw [allOnes_apply]
  by_cases hj : j.1 < d - 1
  · exact (hcoord j.1 hj).1
  · have hlast : j = ⟨(d - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast, (hcoord (d - 2) (by omega)).2, (hcoord (d - 2) (by omega)).1, one_pow]

/-- Characterization of global minimizers of `rosenbrockObj` for `2 ≤ d`. -/
theorem isMinOn_rosenbrockObj_iff {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn rosenbrockObj Set.univ x ↔ x = allOnes d := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_rosenbrockObj_allOnes d⟩
  have hle : rosenbrockObj x ≤ 0 := by
    simpa using (hmin (mem_univ (allOnes d)) : rosenbrockObj x ≤ rosenbrockObj (allOnes d))
  exact (rosenbrockObj_eq_zero_iff hd x).mp (le_antisymm hle (rosenbrockObj_nonneg x))

/-- Existence and uniqueness of the global minimizer of `rosenbrockObj` for `2 ≤ d`. -/
theorem existsUnique_isMinOn_rosenbrockObj {d : ℕ} (hd : 2 ≤ d) :
    ∃! x : EuclideanSpace ℝ (Fin d), IsMinOn rosenbrockObj Set.univ x :=
  ⟨allOnes d, isMinOn_rosenbrockObj_allOnes d, fun x hx ↦ (isMinOn_rosenbrockObj_iff hd x).mp hx⟩

/-- Non-convexity of the Rosenbrock function for every `2 ≤ d` (`UN.tex`, line 745). -/
theorem not_convexOn_rosenbrockObj {d : ℕ} (hd : 2 ≤ d) :
    ¬ ConvexOn ℝ Set.univ (rosenbrockObj (d := d)) := by
  intro hconv
  let u : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then (-1 : ℝ) else 1)
  let v : EuclideanSpace ℝ (Fin d) := allOnes d
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  let i₀ : Fin (d - 1) := ⟨0, by omega⟩
  have hu : rosenbrockObj u = 4 := by
    rw [rosenbrockObj_def, Finset.sum_eq_single i₀]
    · simp [u, i₀]; norm_num
    · intro i _ hi_ne; have hi0 : i.1 ≠ 0 := fun h0 ↦ hi_ne (Fin.ext h0); simp [u, hi0]
    · exact fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim
  have hm : 101 ≤ rosenbrockObj m := by
    have hle := Finset.single_le_sum (f := fun i : Fin (d - 1) ↦
      100 * (m.ofLp ⟨i.1 + 1, by omega⟩ - m.ofLp ⟨i.1, by omega⟩ ^ 2) ^ 2 +
        (1 - m.ofLp ⟨i.1, by omega⟩) ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
    have hm0 : m.ofLp ⟨0, by omega⟩ = 0 := by simp [m, u, v]
    have hm1 : m.ofLp ⟨1, by omega⟩ = 1 := by simp [m, u, v]; ring
    rw [← rosenbrockObj_def] at hle
    have h101 : 100 * (m.ofLp ⟨i₀.1 + 1, by omega⟩ - m.ofLp ⟨i₀.1, by omega⟩ ^ 2) ^ 2 +
        (1 - m.ofLp ⟨i₀.1, by omega⟩) ^ 2 = 101 := by dsimp [i₀]; rw [hm0, hm1]; norm_num
    linarith
  have hineq := hconv.2 (mem_univ u) (mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change rosenbrockObj m ≤ (1 / 2 : ℝ) * rosenbrockObj u + (1 / 2 : ℝ) * rosenbrockObj v at hineq
  rw [hu, rosenbrockObj_allOnes] at hineq; linarith

/-- Consequently, `rosenbrockObj` fails `HasPosDefHessian` for every `2 ≤ d` (`UN.tex`,
line 745). -/
theorem not_hasPosDefHessian_rosenbrockObj {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasPosDefHessian (rosenbrockObj (d := d)) :=
  fun hf ↦ not_convexOn_rosenbrockObj hd hf.convexOn

end Papers.arxiv_2405_18926
