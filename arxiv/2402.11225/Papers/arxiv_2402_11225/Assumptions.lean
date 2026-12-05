module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Variants
   of Bernstein's theorem for variational integrals with linear and nearly linear growth",
   arXiv:2402.11225v1, https://arxiv.org/abs/2402.11225. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.ConvexityGrowth
public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE
public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.WeightedCaccioppoli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Structural Assumptions, Growth Bounds, and Model Densities

Definitions, structural convexity and Hessian growth assumptions, radial growth consequences,
model integrands, and splitting counterexamples for Bildhauer and Fuchs, *"Variants of Bernstein's
theorem for variational integrals with linear and nearly linear growth"* (`arXiv:2402.11225v1`).

## Main declarations

* `Papers.arxiv_2402_11225.partialDeriv`: coordinate partial derivative `∂_{i+1} u(x)`.
* `Papers.arxiv_2402_11225.IsStrictlyConvexHessian`: positive-definite Hessian condition
  `D²f(p)(q, q) > 0` for `q ≠ 0` (`\eqref{in 5}`).
* `Papers.arxiv_2402_11225.HasNearlyLinearHessianGrowth`: logarithmic-reciprocal upper bound on
  `D²f(p)(q, q)` (`\eqref{in 6}`).
* `Papers.arxiv_2402_11225.HasSubpowerSlopeBound`: sublinear directional slope condition
  `|∂_i u(x)| ≤ K (|∂_j u(x)|^m + 1)` with `0 ≤ m < 1` (`\eqref{in 7}` and `\eqref{in 8}`).
* `Papers.arxiv_2402_11225.HasLinearHessianDecay`: reciprocal operator-norm Hessian decay
  `‖D²f(p)‖ ≤ Λ / (1 + ‖p‖)` (`\eqref{in 9}`).
* `Papers.arxiv_2402_11225.HasLogLinearSlopeBound`: log-squared directional slope condition
  `|∂_i u(x)| log²(1 + |∂_i u(x)|) ≤ K (|∂_j u(x)| + 1)` (`\eqref{in 10}` and `\eqref{in 11}`).
* `Papers.arxiv_2402_11225.strictConvexOn_of_strictlyConvexHessian`,
  `Papers.arxiv_2402_11225.logLinearGrowth_of_nearlyLinearHessianGrowth`,
  `Papers.arxiv_2402_11225.linearGrowth_of_linearHessianDecay`: strict convexity and radial
  growth consequences (`\ref{rem 1 1}` and `\eqref{in 9}`).
* `Papers.arxiv_2402_11225.modelNearlyLinearDensity`,
  `Papers.arxiv_2402_11225.minimalSurfaceDensity`: verification that `‖p‖ log(1 + ‖p‖)`
  (`\eqref{in 4}`) and `√(1 + ‖p‖²)` are `C²(ℝ²)` and satisfy the structural assumptions
  (`\ref{rem 1 2}`).
* `Papers.arxiv_2402_11225.splittingDensity`, `Papers.arxiv_2402_11225.splittingProductFun`,
  `Papers.arxiv_2402_11225.splittingNearlyLinearDensity`: splitting variational solutions
  `u(x₁, x₂) = x₁ x₂` failing sublinear slope bounds (`\ref{rem 1 3}`).

## Source correspondence

Corresponds to Section 1 (`\eqref{in 3}`–`\eqref{in 11}`, `\ref{rem 1 1}`, `\ref{rem 1 2}`, and
`\ref{rem 1 3}`) of `bernsteinvariante.tex` (`arXiv:2402.11225v1`).

## Formalization Notes

None in Section 1.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2402_11225

/-! ### Part 1: Coordinate partial derivatives and structural assumptions -/

/-- Coordinate partial derivative `∂_{i+1} u(x) = Du(x)(eᵢ)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def partialDeriv (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Function-level unfolding identity for `partialDeriv`. -/
theorem partialDeriv_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2) :
    partialDeriv u i = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by
  ext x; rw [partialDeriv]

/-- Pointwise evaluation formula for `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [partialDeriv]

/-- Identification of `partialDeriv u i x` with the `i`-th coordinate of `∇ u x`. -/
theorem partialDeriv_eq_gradient (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv u i x = ∇ u x i := by
  rw [partialDeriv_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- Identification of `partialDeriv u i x` with `DirectionalCaccioppoli.directionalDerivative`
along `eᵢ`. -/
theorem partialDeriv_eq_directionalDerivative (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv u i x =
      DirectionalCaccioppoli.directionalDerivative u (EuclideanSpace.single i 1) x := by
  rw [partialDeriv_eq_gradient, DirectionalCaccioppoli.directionalDerivative_single]

/-- `C¹` regularity of `partialDeriv u i` for `C²` functions `u`. -/
theorem contDiff_partialDeriv {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin 2) :
    ContDiff ℝ 1 (partialDeriv u i) := by
  rw [partialDeriv_def]
  exact (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

/-- Positive-definite Hessian condition: `D²f(p)(q, q) > 0` for all `p, q ∈ ℝ²` with `q ≠ 0`. -/
def IsStrictlyConvexHessian (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ p q : EuclideanSpace ℝ (Fin 2), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q

/-- Definitional unfolding equality for `IsStrictlyConvexHessian`. -/
theorem isStrictlyConvexHessian_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsStrictlyConvexHessian f =
      (∀ p q : EuclideanSpace ℝ (Fin 2), q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q) := by
  rw [IsStrictlyConvexHessian]

/-- Positive semidefiniteness `0 ≤ D²f(p)(q, q)` for all `p, q ∈ ℝ²` from
`IsStrictlyConvexHessian`. -/
theorem hessian_nonneg_of_strictlyConvex {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpos : IsStrictlyConvexHessian f) (p q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fderiv ℝ (fderiv ℝ f) p q q := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (hpos p q hq).le

/-- Nearly linear Hessian growth condition: there exists `lam > 0` such that
`D²f(p)(q, q) ≤ lam * (log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖²` for all `p, q ∈ ℝ²`. -/
def HasNearlyLinearHessianGrowth (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧
    ∀ p q : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ f) p q q ≤ lam * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖ ^ 2

/-- Definitional unfolding equality for `HasNearlyLinearHessianGrowth`. -/
theorem hasNearlyLinearHessianGrowth_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasNearlyLinearHessianGrowth f =
      (∃ lam : ℝ, 0 < lam ∧
        ∀ p q : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ (fderiv ℝ f) p q q ≤
            lam * (Real.log (2 + ‖p‖) / (1 + ‖p‖)) * ‖q‖ ^ 2) := by
  rw [HasNearlyLinearHessianGrowth]

/-- Sublinear directional slope condition: there exist `0 ≤ m < 1` and `K > 0` such that
`|∂_{i+1} u(x)| ≤ K (|∂_{j+1} u(x)|^m + 1)` for all `x ∈ ℝ²`. -/
def HasSubpowerSlopeBound (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) : Prop :=
  ∃ m K : ℝ, 0 ≤ m ∧ m < 1 ∧ 0 < K ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), |partialDeriv u i x| ≤ K * (|partialDeriv u j x| ^ m + 1)

/-- Definitional unfolding equality for `HasSubpowerSlopeBound`. -/
theorem hasSubpowerSlopeBound_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) :
    HasSubpowerSlopeBound u i j =
      (∃ m K : ℝ, 0 ≤ m ∧ m < 1 ∧ 0 < K ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          |partialDeriv u i x| ≤ K * (|partialDeriv u j x| ^ m + 1)) := by
  rw [HasSubpowerSlopeBound]

/-- Linear Hessian decay condition: there exists `Λ > 0` such that
`‖D²f(p)‖ ≤ Λ / (1 + ‖p‖)` for all `p ∈ ℝ²`. -/
def HasLinearHessianDecay (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ Λ : ℝ, 0 < Λ ∧
    ∀ p : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ Λ / (1 + ‖p‖)

/-- Definitional unfolding equality for `HasLinearHessianDecay`. -/
theorem hasLinearHessianDecay_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasLinearHessianDecay f =
      (∃ Λ : ℝ, 0 < Λ ∧
        ∀ p : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ Λ / (1 + ‖p‖)) := by
  rw [HasLinearHessianDecay]

/-- Quadratic directional Hessian bound `D²f(p)(q, q) ≤ (Λ / (1 + ‖p‖)) * ‖q‖²` deduced from
`HasLinearHessianDecay`. -/
theorem hessian_apply_le_of_linearHessianDecay {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hdec : HasLinearHessianDecay f) :
    ∃ Λ : ℝ, 0 < Λ ∧
      ∀ p q : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fderiv ℝ f) p q q ≤ (Λ / (1 + ‖p‖)) * ‖q‖ ^ 2 := by
  obtain ⟨Λ, hΛ, hbound⟩ := hdec
  refine ⟨Λ, hΛ, fun p q ↦ ?_⟩
  have h1 : fderiv ℝ (fderiv ℝ f) p q q ≤ ‖fderiv ℝ (fderiv ℝ f) p q‖ * ‖q‖ :=
    (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ _)
  calc fderiv ℝ (fderiv ℝ f) p q q
      ≤ ‖fderiv ℝ (fderiv ℝ f) p q‖ * ‖q‖ := h1
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) p‖ * ‖q‖) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg q)
    _ = ‖fderiv ℝ (fderiv ℝ f) p‖ * ‖q‖ ^ 2 := by ring
    _ ≤ (Λ / (1 + ‖p‖)) * ‖q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hbound p) (sq_nonneg ‖q‖)

/-- Log-squared directional slope condition: there exists `K > 0` such that
`|∂_{i+1} u(x)| * log²(1 + |∂_{i+1} u(x)|) ≤ K * (|∂_{j+1} u(x)| + 1)` for all `x ∈ ℝ²`. -/
def HasLogLinearSlopeBound (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      |partialDeriv u i x| * (Real.log (1 + |partialDeriv u i x|)) ^ 2 ≤
        K * (|partialDeriv u j x| + 1)

/-- Definitional unfolding equality for `HasLogLinearSlopeBound`. -/
theorem hasLogLinearSlopeBound_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin 2) :
    HasLogLinearSlopeBound u i j =
      (∃ K : ℝ, 0 < K ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          |partialDeriv u i x| * (Real.log (1 + |partialDeriv u i x|)) ^ 2 ≤
            K * (|partialDeriv u j x| + 1)) := by
  rw [HasLogLinearSlopeBound]

/-! ### Part 2: Strict convexity and radial growth consequences -/

/-- A `C²` function on `ℝ²` with positive-definite Hessian is strictly convex on `ℝ²`. -/
theorem strictConvexOn_of_strictlyConvexHessian {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : IsStrictlyConvexHessian f) :
    StrictConvexOn ℝ Set.univ f :=
  DirectionalCaccioppoli.strictConvexOn_of_hessian_pos hf hpos

/-- A `C²` function on `ℝ²` with positive-definite Hessian and nearly linear Hessian growth
satisfies `|f p| ≤ c * (‖p‖ * log (1 + ‖p‖) + 1)` for some `c > 0` and all `p ∈ ℝ²`. -/
theorem logLinearGrowth_of_nearlyLinearHessianGrowth {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : IsStrictlyConvexHessian f)
    (hnl : HasNearlyLinearHessianGrowth f) :
    ∃ c : ℝ, 0 < c ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), |f p| ≤ c * (‖p‖ * Real.log (1 + ‖p‖) + 1) := by
  obtain ⟨lam, hlam, hupp⟩ := hnl
  exact DirectionalCaccioppoli.abs_le_log_of_hessian_pos_of_le_log_div hf hlam.le
    (hessian_nonneg_of_strictlyConvex hpos) hupp

/-- A `C²` function on `ℝ²` with positive-definite Hessian and linear Hessian decay satisfies
`|f p| ≤ c * (‖p‖ + 1)` for some `c > 0` and all `p ∈ ℝ²`. -/
theorem linearGrowth_of_linearHessianDecay {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : IsStrictlyConvexHessian f)
    (hdec : HasLinearHessianDecay f) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : EuclideanSpace ℝ (Fin 2), |f p| ≤ c * (‖p‖ + 1) := by
  obtain ⟨Λ, hΛ, hupp⟩ := hessian_apply_le_of_linearHessianDecay hdec
  exact DirectionalCaccioppoli.abs_le_of_hessian_le_inv hf hΛ.le
    (hessian_nonneg_of_strictlyConvex hpos) hupp

/-! ### Part 3: Model nearly linear and minimal surface integrands -/

/-- Model nearly linear energy density `f(p) = ‖p‖ * log (1 + ‖p‖)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def modelNearlyLinearDensity (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p‖ * Real.log (1 + ‖p‖)

/-- Function-level unfolding identity for `modelNearlyLinearDensity`. -/
theorem modelNearlyLinearDensity_def :
    modelNearlyLinearDensity =
      fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ * Real.log (1 + ‖p‖) := by
  ext p; rw [modelNearlyLinearDensity]

/-- Pointwise evaluation formula for `modelNearlyLinearDensity`. -/
@[simp, grind =]
theorem modelNearlyLinearDensity_apply (p : EuclideanSpace ℝ (Fin 2)) :
    modelNearlyLinearDensity p = ‖p‖ * Real.log (1 + ‖p‖) := by
  rw [modelNearlyLinearDensity]

private noncomputable def radialLogSlope (r : ℝ) : ℝ :=
  Real.log (1 + r) / r + (1 + r)⁻¹

private noncomputable def radialLogSlopeDeriv (r : ℝ) : ℝ :=
  (r * (1 + r)⁻¹ - Real.log (1 + r)) / r ^ 2 - (1 + r)⁻¹ ^ 2

private lemma radialLogSlope_pos {r : ℝ} (hr : 0 < r) : 0 < radialLogSlope r := by
  have h1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have h2 : 0 < (1 + r)⁻¹ := inv_pos.mpr (by linarith)
  dsimp [radialLogSlope]
  positivity

private lemma radialLogSlope_add_mul_deriv {r : ℝ} (hr : 0 < r) :
    radialLogSlope r + r * radialLogSlopeDeriv r = (2 + r) / (1 + r) ^ 2 := by
  dsimp [radialLogSlope, radialLogSlopeDeriv]
  field_simp [hr.ne', (by linarith : 1 + r ≠ 0)]
  ring

private lemma radialLogSlope_le {r : ℝ} (hr : 0 < r) :
    radialLogSlope r ≤ 4 * (Real.log (2 + r) / (1 + r)) := by
  dsimp [radialLogSlope]
  have h1r_pos : 0 < 1 + r := by linarith
  by_cases hr1 : r ≤ 1
  · have hlog1 : Real.log (1 + r) ≤ r :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
    have hdiv1 : Real.log (1 + r) / r ≤ 1 := (div_le_one hr).mpr hlog1
    have hlog12_le : Real.log (1 + r) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2r : Real.log 2 ≤ Real.log (2 + r) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [mul_div_assoc', le_div_iff₀ h1r_pos]
    have hmul : (Real.log (1 + r) / r + (1 + r)⁻¹) * (1 + r) =
        Real.log (1 + r) / r + Real.log (1 + r) + 1 := by
      field_simp [hr.ne', h1r_pos.ne']
    linarith
  · push Not at hr1
    have h1r_le : 1 + r ≤ 2 * r := by linarith
    have hlog12 : Real.log (1 + r) ≤ Real.log (2 + r) :=
      Real.log_le_log (by linarith) (by linarith)
    have hterm1 : Real.log (1 + r) / r ≤ 2 * Real.log (2 + r) / (1 + r) := by
      rw [div_le_div_iff₀ hr h1r_pos]
      have hlog_nn : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
      calc Real.log (1 + r) * (1 + r)
          ≤ Real.log (2 + r) * (1 + r) := mul_le_mul_of_nonneg_right hlog12 h1r_pos.le
        _ ≤ Real.log (2 + r) * (2 * r) := mul_le_mul_of_nonneg_left h1r_le hlog_nn
        _ = 2 * Real.log (2 + r) * r := by ring
    have hlog2r : 1 ≤ Real.log (2 + r) := by
      have hexp1 : Real.exp 1 < 2 + r := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
      exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hexp1.le)
    have hterm2 : (1 + r)⁻¹ ≤ Real.log (2 + r) / (1 + r) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hlog2r h1r_pos.le
    rw [mul_div_assoc] at hterm1
    have hlog2_nn : 0 ≤ Real.log (2 + r) / (1 + r) :=
      div_nonneg (Real.log_nonneg (by linarith)) h1r_pos.le
    linarith

private lemma secondDeriv_radial_le {r : ℝ} (hr : 0 < r) :
    (2 + r) / (1 + r) ^ 2 ≤ 4 * (Real.log (2 + r) / (1 + r)) := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hfrac : (2 + r) / (1 + r) ^ 2 ≤ 2 / (1 + r) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1r_pos) h1r_pos]
    nlinarith
  have hlog2 : 1 ≤ 2 * Real.log (2 + r) := by
    have hlt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hle : Real.log 2 ≤ Real.log (2 + r) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h2 : 2 / (1 + r) ≤ 4 * (Real.log (2 + r) / (1 + r)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
  exact hfrac.trans h2

private lemma abs_radialLogSlope_sub_two_le {r : ℝ} (hr : 0 < r) :
    |radialLogSlope r - 2| ≤ 2 * r := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hlog_ub : Real.log (1 + r) ≤ r :=
    (Real.log_le_sub_one_of_pos h1r_pos).trans_eq (by ring)
  have hlog_lb : r / (1 + r) ≤ Real.log (1 + r) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
    rw [Real.log_inv] at h
    have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by
      field_simp [h1r_pos.ne']; ring
    linarith
  have h1 : (1 + r)⁻¹ ≤ Real.log (1 + r) / r := by
    have hmul : r ≤ Real.log (1 + r) * (1 + r) := (div_le_iff₀ h1r_pos).mp hlog_lb
    rw [inv_eq_one_div, div_le_div_iff₀ h1r_pos hr]
    linarith
  have h2 : Real.log (1 + r) / r ≤ 1 := (div_le_one hr).mpr hlog_ub
  have hsub1 : |Real.log (1 + r) / r - 1| ≤ r := by
    rw [abs_le]
    have hdiff : 1 - (1 + r)⁻¹ = r / (1 + r) := by
      field_simp [h1r_pos.ne']; ring
    have hdiv : r / (1 + r) ≤ r := div_le_self hr.le (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hsub2 : |(1 + r)⁻¹ - 1| ≤ r := by
    have heq : (1 + r)⁻¹ - 1 = -(r / (1 + r)) := by
      field_simp [(by linarith : 1 + r ≠ 0)]; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hr.le (by linarith))]
    exact div_le_self hr.le (by linarith)
  have hsplit : radialLogSlope r - 2 = (Real.log (1 + r) / r - 1) + ((1 + r)⁻¹ - 1) := by
    dsimp [radialLogSlope]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_radialLogSlopeDeriv_le {r : ℝ} (hr : 0 < r) :
    |radialLogSlopeDeriv r| ≤ 2 := by
  have hlog_lb : r / (1 + r) ≤ Real.log (1 + r) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + r))
    rw [Real.log_inv] at h
    have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by
      field_simp [(by linarith : 1 + r ≠ 0)]; ring
    linarith
  have hnum_nn : 0 ≤ Real.log (1 + r) - r * (1 + r)⁻¹ := by
    rw [← div_eq_mul_inv]; linarith
  have hnum_le : Real.log (1 + r) - r * (1 + r)⁻¹ ≤ r ^ 2 := by
    have hlog_ub : Real.log (1 + r) ≤ r :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
    have heq : r - r * (1 + r)⁻¹ = r ^ 2 / (1 + r) := by
      field_simp [(by linarith : 1 + r ≠ 0)]; ring
    have hdiv : r ^ 2 / (1 + r) ≤ r ^ 2 := div_le_self (sq_nonneg r) (by linarith)
    linarith
  have hterm1 : |(r * (1 + r)⁻¹ - Real.log (1 + r)) / r ^ 2| ≤ 1 := by
    have heq : (r * (1 + r)⁻¹ - Real.log (1 + r)) / r ^ 2 =
        -((Real.log (1 + r) - r * (1 + r)⁻¹) / r ^ 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hnum_nn (sq_nonneg r)),
      div_le_one (sq_pos_of_pos hr)]
    exact hnum_le
  have hterm2 : |(1 + r)⁻¹ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hinv : (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 + r)]
  dsimp [radialLogSlopeDeriv]
  exact (abs_sub _ _).trans (by linarith)

private lemma hasDerivAt_radialLogSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt radialLogSlope (radialLogSlopeDeriv r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + r)⁻¹ r := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 r := (hasDerivAt_id r).const_add 1
    simpa using hadd.log (by linarith)
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) / t)
      (((1 + r)⁻¹ * r - Real.log (1 + r) * 1) / r ^ 2) r :=
    h1.div (hasDerivAt_id r) hr.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-(1 : ℝ) / (1 + r) ^ 2) r := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 r := (hasDerivAt_id r).const_add 1
    exact hadd.inv (by linarith)
  refine (hdiv.add h2).congr_deriv ?_
  dsimp [radialLogSlopeDeriv]
  field_simp [hr.ne', (by linarith : 1 + r ≠ 0)]
  ring

private noncomputable def innerBilin2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ

private lemma innerBilin2_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    innerBilin2 v w = ⟪v, w⟫_ℝ := rfl

private lemma hasFDerivAt_norm_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt norm ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have hi := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
    have hfun : (fun y : E ↦ ⟪id y, id y⟫_ℝ) = (fun y : E ↦ ‖y‖ ^ 2) := by
      ext y; rw [id_eq, real_inner_self_eq_norm_sq]
    rw [hfun] at hi
    refine hi.congr_fderiv ?_
    ext v
    simp [fderivInnerCLM, real_inner_comm]
    ring
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsqrt := hsq.sqrt hsq_pos.ne'
  have hnorm_eq : (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = norm := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [hnorm_eq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  rw [Real.sqrt_sq (norm_nonneg x), smul_smul]
  congr 1
  field_simp [hnorm_pos.ne']

private noncomputable def modelFirstFDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  if _ : p = 0 then 0 else radialLogSlope ‖p‖ • innerBilin2 p

private noncomputable def modelSecondFDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  if _ : p = 0 then (2 : ℝ) • innerBilin2
  else radialLogSlope ‖p‖ • innerBilin2 +
    ((radialLogSlopeDeriv ‖p‖ * ‖p‖⁻¹) • innerBilin2 p).smulRight (innerBilin2 p)

private lemma hasFDerivAt_modelNearlyLinearDensity (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt modelNearlyLinearDensity (modelFirstFDeriv p) p := by
  rw [modelNearlyLinearDensity_def]
  by_cases hp : p = 0
  · subst hp
    simp only [modelFirstFDeriv, ↓reduceDIte]
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun y hy_dist ↦ ?_⟩
    rw [dist_zero_right] at hy_dist
    by_cases hy0 : y = 0
    · simp [hy0, hε]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hlog_nn : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (1 + ‖y‖) ≤ ‖y‖ :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
      have hcalc : ‖y - 0‖⁻¹ * ‖‖y‖ * Real.log (1 + ‖y‖) -
          ‖(0 : EuclideanSpace ℝ (Fin 2))‖ * Real.log (1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖) -
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (y - 0)‖ = Real.log (1 + ‖y‖) := by
        simp only [sub_zero, norm_zero, zero_mul, zero_apply,
          Real.norm_eq_abs, abs_mul, abs_norm, abs_of_nonneg hlog_nn]
        field_simp [hy_pos.ne']
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity), hcalc]
      exact hlog_le.trans_lt (hy_dist.trans_le (min_le_right 1 ε))
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hnorm : HasFDerivAt norm ((‖p‖⁻¹ : ℝ) • innerBilin2 p) p :=
      hasFDerivAt_norm_of_ne hp
    have hlog1 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 + ‖p‖)⁻¹ ‖p‖ := by
      have hpos1p : 0 < 1 + ‖p‖ := by positivity
      simpa using ((hasDerivAt_id ‖p‖).const_add 1).log hpos1p.ne'
    have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖y‖))
        (((1 + ‖p‖)⁻¹ * ‖p‖⁻¹) • innerBilin2 p) p := by
      have hc := hlog1.comp_hasFDerivAt p hnorm
      rwa [smul_smul] at hc
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ * Real.log (1 + ‖y‖))
        (‖p‖ • (((1 + ‖p‖)⁻¹ * ‖p‖⁻¹) • innerBilin2 p) +
          Real.log (1 + ‖p‖) • ((‖p‖⁻¹ : ℝ) • innerBilin2 p)) p :=
      hnorm.mul hlog
    refine hmul.congr_fderiv ?_
    have hmodel : modelFirstFDeriv p = radialLogSlope ‖p‖ • innerBilin2 p := by
      simp [modelFirstFDeriv, hp]
    rw [hmodel, smul_smul, smul_smul, ← add_smul]
    congr 1
    dsimp [radialLogSlope]
    field_simp [hp_pos.ne', (by linarith : 1 + ‖p‖ ≠ 0)]
    ring

private lemma hasFDerivAt_modelFirstFDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt modelFirstFDeriv (modelSecondFDeriv p) p := by
  by_cases hp : p = 0
  · subst hp
    simp only [modelSecondFDeriv, ↓reduceDIte]
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy_dist ↦ ?_⟩
    rw [dist_zero_right] at hy_dist
    by_cases hy0 : y = 0
    · simp [hy0, hε]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hsub : modelFirstFDeriv y - modelFirstFDeriv 0 - ((2 : ℝ) • innerBilin2) (y - 0) =
          (radialLogSlope ‖y‖ - 2) • innerBilin2 y := by
        ext v
        simp [modelFirstFDeriv, hy0, sub_smul, smul_apply, smul_eq_mul]
      have hnorm_sub : ‖modelFirstFDeriv y - modelFirstFDeriv 0 -
          ((2 : ℝ) • innerBilin2) (y - 0)‖ ≤ 2 * ‖y‖ ^ 2 := by
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hib : ‖innerBilin2 y‖ ≤ ‖y‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun v ↦ ?_
          rw [innerBilin2_apply, Real.norm_eq_abs]
          exact abs_real_inner_le_norm y v
        calc |radialLogSlope ‖y‖ - 2| * ‖innerBilin2 y‖
            ≤ (2 * ‖y‖) * ‖y‖ :=
              mul_le_mul (abs_radialLogSlope_sub_two_le hy_pos) hib (norm_nonneg _) (by positivity)
          _ = 2 * ‖y‖ ^ 2 := by ring
      rw [sub_zero] at hnorm_sub
      have hdiv_le : ‖y - 0‖⁻¹ * ‖modelFirstFDeriv y - modelFirstFDeriv 0 -
          ((2 : ℝ) • innerBilin2) (y - 0)‖ ≤ 2 * ‖y‖ := by
        rw [sub_zero, ← div_eq_inv_mul, div_le_iff₀ hy_pos]
        linarith
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0} := isOpen_ne
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hnorm : HasFDerivAt norm ((‖p‖⁻¹ : ℝ) • innerBilin2 p) p :=
      hasFDerivAt_norm_of_ne hp
    have hslope : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialLogSlope ‖y‖)
        ((radialLogSlopeDeriv ‖p‖ * ‖p‖⁻¹) • innerBilin2 p) p := by
      have hc := (hasDerivAt_radialLogSlope hp_pos).comp_hasFDerivAt p hnorm
      rwa [smul_smul] at hc
    have hsmul := hslope.smul (innerBilin2.hasFDerivAt (x := p))
    have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialLogSlope ‖y‖ • innerBilin2 y) =ᶠ[𝓝 p]
        modelFirstFDeriv := by
      filter_upwards [hopen.mem_nhds hp] with y (hy : y ≠ 0)
      simp [modelFirstFDeriv, hy]
    refine (hsmul.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
    simp [modelSecondFDeriv, hp]

private lemma continuous_modelSecondFDeriv : Continuous modelSecondFDeriv := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := 2 * ‖innerBilin2‖ + 2
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun y hy_dist ↦ ?_⟩
    rw [dist_zero_right] at hy_dist
    by_cases hy0 : y = 0
    · simp [hy0, hε]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hsub : modelSecondFDeriv y - modelSecondFDeriv 0 =
          (radialLogSlope ‖y‖ - 2) • innerBilin2 +
            ((radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) • innerBilin2 y).smulRight (innerBilin2 y) := by
        ext v w
        simp only [modelSecondFDeriv, hy0, ↓reduceDIte, sub_apply, add_apply, smul_apply,
          smul_eq_mul, ContinuousLinearMap.smulRight_apply]
        ring
      have hterm1 : ‖(radialLogSlope ‖y‖ - 2) • innerBilin2‖ ≤ (2 * ‖innerBilin2‖) * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |radialLogSlope ‖y‖ - 2| * ‖innerBilin2‖
            ≤ (2 * ‖y‖) * ‖innerBilin2‖ :=
              mul_le_mul_of_nonneg_right (abs_radialLogSlope_sub_two_le hy_pos) (norm_nonneg _)
          _ = (2 * ‖innerBilin2‖) * ‖y‖ := by ring
      have hterm2 :
          ‖((radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) • innerBilin2 y).smulRight (innerBilin2 y)‖ ≤
            2 * ‖y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, innerBilin2_apply,
          Real.norm_eq_abs, abs_mul]
        have h1 : |radialLogSlopeDeriv ‖y‖| ≤ 2 := abs_radialLogSlopeDeriv_le hy_pos
        have h2 : |‖y‖⁻¹| = ‖y‖⁻¹ := abs_of_nonneg (inv_nonneg.mpr hy_pos.le)
        have h3 : |⟪y, v⟫_ℝ| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
        have h4 : |⟪y, w⟫_ℝ| ≤ ‖y‖ * ‖w‖ := abs_real_inner_le_norm y w
        calc |radialLogSlopeDeriv ‖y‖| * |‖y‖⁻¹| * |⟪y, v⟫_ℝ| * |⟪y, w⟫_ℝ|
            ≤ 2 * ‖y‖⁻¹ * (‖y‖ * ‖v‖) * (‖y‖ * ‖w‖) := by
              rw [h2]; gcongr
          _ = 2 * ‖y‖ * ‖v‖ * ‖w‖ := by field_simp [hy_pos.ne']
      rw [dist_eq_norm, hsub]
      calc ‖(radialLogSlope ‖y‖ - 2) • innerBilin2 +
            ((radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) • innerBilin2 y).smulRight (innerBilin2 y)‖
          ≤ ‖(radialLogSlope ‖y‖ - 2) • innerBilin2‖ +
              ‖((radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) • innerBilin2 y).smulRight (innerBilin2 y)‖ :=
            norm_add_le _ _
        _ ≤ (2 * ‖innerBilin2‖) * ‖y‖ + 2 * ‖y‖ := add_le_add hterm1 hterm2
        _ = C * ‖y‖ := by dsimp [C]; ring
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hy_dist hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0} := isOpen_ne
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let F : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y ↦
      radialLogSlope ‖y‖ • innerBilin2 +
        ((radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) • innerBilin2 y).smulRight (innerBilin2 y)
    have hcont_slope : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialLogSlope ‖y‖) p :=
      (hasDerivAt_radialLogSlope hp_pos).continuousAt.comp continuous_norm.continuousAt
    have hcont_deriv : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) p := by
      have h1 : ContinuousAt (fun r : ℝ ↦ radialLogSlopeDeriv r * r⁻¹) ‖p‖ := by
        dsimp [radialLogSlopeDeriv]
        fun_prop (disch := positivity)
      exact h1.comp continuous_norm.continuousAt
    have hcont_F : ContinuousAt F p := by
      refine (hcont_slope.smul continuousAt_const).add ?_
      have hleft : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (radialLogSlopeDeriv ‖y‖ * ‖y‖⁻¹) • innerBilin2 y) p :=
        hcont_deriv.smul innerBilin2.continuous.continuousAt
      exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).continuous₂.continuousAt.comp
        (hleft.prodMk innerBilin2.continuous.continuousAt)
    refine hcont_F.congr ?_
    filter_upwards [hopen.mem_nhds hp] with y (hy : y ≠ 0)
    simp [F, modelSecondFDeriv, hy]

private lemma fderiv_fderiv_modelNearlyLinearDensity :
    fderiv ℝ (fderiv ℝ modelNearlyLinearDensity) = modelSecondFDeriv := by
  have h1 : fderiv ℝ modelNearlyLinearDensity = modelFirstFDeriv :=
    funext fun p ↦ (hasFDerivAt_modelNearlyLinearDensity p).fderiv
  rw [h1]
  exact funext fun p ↦ (hasFDerivAt_modelFirstFDeriv p).fderiv

/-- The model nearly linear density `f(p) = ‖p‖ * log (1 + ‖p‖)` is `C²` on `ℝ²`. -/
theorem contDiff_modelNearlyLinearDensity : ContDiff ℝ 2 modelNearlyLinearDensity := by
  have hdiff1 : Differentiable ℝ modelNearlyLinearDensity :=
    fun p ↦ (hasFDerivAt_modelNearlyLinearDensity p).differentiableAt
  have hfd1 : fderiv ℝ modelNearlyLinearDensity = modelFirstFDeriv :=
    funext fun p ↦ (hasFDerivAt_modelNearlyLinearDensity p).fderiv
  have hdiff2 : Differentiable ℝ modelFirstFDeriv :=
    fun p ↦ (hasFDerivAt_modelFirstFDeriv p).differentiableAt
  have hfd2 : fderiv ℝ modelFirstFDeriv = modelSecondFDeriv :=
    funext fun p ↦ (hasFDerivAt_modelFirstFDeriv p).fderiv
  have h1 : ContDiff ℝ 1 modelFirstFDeriv := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨hdiff2, hfd2 ▸ continuous_modelSecondFDeriv⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨hdiff1, by simp, hfd1 ▸ h1⟩

private lemma modelSecondFDeriv_apply_self (p q : EuclideanSpace ℝ (Fin 2)) :
    modelSecondFDeriv p q q =
      if p = 0 then 2 * ‖q‖ ^ 2
      else radialLogSlope ‖p‖ * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) +
        ((2 + ‖p‖) / (1 + ‖p‖) ^ 2) * (⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) := by
  by_cases hp : p = 0
  · simp [modelSecondFDeriv, hp, innerBilin2_apply]
  · simp only [modelSecondFDeriv, hp, ↓reduceIte, ↓reduceDIte]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, innerBilin2_apply, real_inner_self_eq_norm_sq]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hid := radialLogSlope_add_mul_deriv hp_pos
    have hsplit : radialLogSlope ‖p‖ * ‖q‖ ^ 2 +
        radialLogSlopeDeriv ‖p‖ * ‖p‖⁻¹ * ⟪p, q⟫_ℝ * ⟪p, q⟫_ℝ =
        radialLogSlope ‖p‖ * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) +
          (radialLogSlope ‖p‖ + ‖p‖ * radialLogSlopeDeriv ‖p‖) * (⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) := by
      field_simp [hp_pos.ne']
      ring
    rw [hsplit, hid]

/-- The model nearly linear density `f(p) = ‖p‖ * log (1 + ‖p‖)` satisfies the positive-definite
Hessian condition on `ℝ²`. -/
theorem strictlyConvexHessian_modelNearlyLinearDensity :
    IsStrictlyConvexHessian modelNearlyLinearDensity := by
  intro p q hq
  rw [fderiv_fderiv_modelNearlyLinearDensity, modelSecondFDeriv_apply_self]
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]; positivity
  · simp only [hp, ↓reduceIte]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
      nlinarith [real_inner_mul_inner_self_le p q, real_inner_self_eq_norm_sq p,
        real_inner_self_eq_norm_sq q]
    have ha_nn : 0 ≤ ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hp_pos)]
      linarith
    have hb_nn : 0 ≤ ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by positivity
    have h1 : 0 < radialLogSlope ‖p‖ := radialLogSlope_pos hp_pos
    have h2 : 0 < (2 + ‖p‖) / (1 + ‖p‖) ^ 2 := by positivity
    by_cases hb0 : ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 = 0
    · have ha_pos : 0 < ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
        rw [hb0, sub_zero]; exact sq_pos_of_pos hq_pos
      nlinarith [mul_pos h1 ha_pos, mul_nonneg h2.le hb_nn]
    · have hb_pos : 0 < ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      nlinarith [mul_nonneg h1.le ha_nn, mul_pos h2 hb_pos]

/-- The model nearly linear density `f(p) = ‖p‖ * log (1 + ‖p‖)` satisfies the nearly linear
Hessian growth bound on `ℝ²`. -/
theorem nearlyLinearHessianGrowth_modelNearlyLinearDensity :
    HasNearlyLinearHessianGrowth modelNearlyLinearDensity := by
  refine ⟨4, by norm_num, fun p q ↦ ?_⟩
  rw [fderiv_fderiv_modelNearlyLinearDensity, modelSecondFDeriv_apply_self]
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte, norm_zero, add_zero, div_one]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [sq_nonneg ‖q‖]
  · simp only [hp, ↓reduceIte]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
      nlinarith [real_inner_mul_inner_self_le p q, real_inner_self_eq_norm_sq p,
        real_inner_self_eq_norm_sq q]
    have ha_nn : 0 ≤ ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hp_pos)]
      linarith
    have hb_nn : 0 ≤ ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by positivity
    set L : ℝ := Real.log (2 + ‖p‖) / (1 + ‖p‖)
    have hL_nn : 0 ≤ L := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have h1 : radialLogSlope ‖p‖ ≤ 4 * L := radialLogSlope_le hp_pos
    have h2 : (2 + ‖p‖) / (1 + ‖p‖) ^ 2 ≤ 4 * L := secondDeriv_radial_le hp_pos
    calc radialLogSlope ‖p‖ * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) +
          ((2 + ‖p‖) / (1 + ‖p‖) ^ 2) * (⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2)
        ≤ (4 * L) * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) + (4 * L) * (⟪p, q⟫_ℝ ^ 2 / ‖p‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 ha_nn) (mul_le_mul_of_nonneg_right h2 hb_nn)
      _ = 4 * L * ‖q‖ ^ 2 := by ring

/-- Non-parametric minimal surface integrand `f(p) = √(1 + ‖p‖²)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minimalSurfaceDensity (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2)

/-- Function-level unfolding identity for `minimalSurfaceDensity`. -/
theorem minimalSurfaceDensity_def :
    minimalSurfaceDensity = fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + ‖p‖ ^ 2) := by
  ext p; rw [minimalSurfaceDensity]

/-- Pointwise evaluation formula for `minimalSurfaceDensity`. -/
@[simp, grind =]
theorem minimalSurfaceDensity_apply (p : EuclideanSpace ℝ (Fin 2)) :
    minimalSurfaceDensity p = Real.sqrt (1 + ‖p‖ ^ 2) := by
  rw [minimalSurfaceDensity]

private lemma hasFDerivAt_minimalSurfaceDensity (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt minimalSurfaceDensity ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • innerBilin2 p) p := by
  rw [minimalSurfaceDensity_def]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerBilin2 p) p := by
    have hi := (HasFDerivAt.inner ℝ (hasFDerivAt_id p) (hasFDerivAt_id p)).const_add 1
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ⟪id y, id y⟫_ℝ) =
        (fun y ↦ 1 + ‖y‖ ^ 2) := by
      ext y; rw [id_eq, real_inner_self_eq_norm_sq]
    rw [hfun] at hi
    refine hi.congr_fderiv ?_
    ext v; simp [innerBilin2_apply, fderivInnerCLM, real_inner_comm]; ring
  have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hsqrt := hsq.sqrt hpos.ne'
  refine hsqrt.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  have hs_pos : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr hpos
  field_simp [hs_pos.ne']

/-- Smoothness of `minimalSurfaceDensity` on `ℝ²`. -/
theorem contDiff_minimalSurfaceDensity : ContDiff ℝ 2 minimalSurfaceDensity := by
  rw [minimalSurfaceDensity_def]
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun p ↦ by positivity).of_le le_top

private lemma fderiv_fderiv_minimalSurfaceDensity (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ minimalSurfaceDensity) p =
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • innerBilin2 -
        ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 • innerBilin2 p).smulRight (innerBilin2 p) := by
  have hfd : fderiv ℝ minimalSurfaceDensity =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • innerBilin2 y :=
    funext fun y ↦ (hasFDerivAt_minimalSurfaceDensity y).fderiv
  rw [hfd]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerBilin2 p) p := by
    have hi := (HasFDerivAt.inner ℝ (hasFDerivAt_id p) (hasFDerivAt_id p)).const_add 1
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ⟪id y, id y⟫_ℝ) =
        (fun y ↦ 1 + ‖y‖ ^ 2) := by
      ext y; rw [id_eq, real_inner_self_eq_norm_sq]
    rw [hfun] at hi
    refine hi.congr_fderiv ?_
    ext v; simp [innerBilin2_apply, fderivInnerCLM, real_inner_comm]; ring
  have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹)
      (-((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3) • innerBilin2 p) p := by
    have hi := (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt p (hsq.sqrt hpos.ne')
    refine hi.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hs_pos.ne']
  have hsmul := hinv.smul (innerBilin2.hasFDerivAt (x := p))
  have hsmul_fderiv :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • innerBilin2 y) p =
        (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • innerBilin2 +
          (-((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3) • innerBilin2 p).smulRight (innerBilin2 p) :=
    hsmul.fderiv
  rw [hsmul_fderiv]
  ext v w
  simp [sub_eq_add_neg, neg_smul, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- The minimal surface integrand `f(p) = √(1 + ‖p‖²)` satisfies the positive-definite Hessian
condition on `ℝ²`. -/
theorem strictlyConvexHessian_minimalSurfaceDensity :
    IsStrictlyConvexHessian minimalSurfaceDensity := by
  intro p q hq
  rw [fderiv_fderiv_minimalSurfaceDensity]
  simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    innerBilin2_apply, real_inner_self_eq_norm_sq]
  set s : ℝ := Real.sqrt (1 + ‖p‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    nlinarith [real_inner_mul_inner_self_le p q, real_inner_self_eq_norm_sq p,
      real_inner_self_eq_norm_sq q]
  have hnum_pos : 0 < (1 + ‖p‖ ^ 2) * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 := by
    have hq_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
    nlinarith
  have hid : s⁻¹ * ‖q‖ ^ 2 - s⁻¹ ^ 3 * ⟪p, q⟫_ℝ * ⟪p, q⟫_ℝ =
      ((1 + ‖p‖ ^ 2) * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2) / s ^ 3 := by
    field_simp [hs_pos.ne']
    rw [hs_sq]
    ring
  rw [hid]
  exact div_pos hnum_pos (pow_pos hs_pos 3)

/-- The minimal surface integrand `f(p) = √(1 + ‖p‖²)` satisfies linear Hessian decay
`‖D²f(p)‖ ≤ 4 / (1 + ‖p‖)` on `ℝ²`. -/
theorem linearHessianDecay_minimalSurfaceDensity :
    HasLinearHessianDecay minimalSurfaceDensity := by
  refine ⟨4, by norm_num, fun p ↦ ?_⟩
  rw [fderiv_fderiv_minimalSurfaceDensity]
  set s : ℝ := Real.sqrt (1 + ‖p‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hp_le_s : ‖p‖ ≤ s := by
    rw [← Real.sqrt_sq (norm_nonneg p)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖p‖])
  have h1p_le_2s : 1 + ‖p‖ ≤ 2 * s := by linarith
  have hinner_norm : ‖innerBilin2‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [innerBilin2_apply, Real.norm_eq_abs, one_mul]
    exact abs_real_inner_le_norm v w
  have hterm1 : ‖s⁻¹ • innerBilin2‖ ≤ s⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hs_pos.le) hinner_norm
  have hterm2 : ‖(s⁻¹ ^ 3 • innerBilin2 p).smulRight (innerBilin2 p)‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs_pos.le) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, innerBilin2_apply,
      Real.norm_eq_abs, abs_mul]
    have h1 : |s⁻¹ ^ 3| = s⁻¹ ^ 3 := abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) 3)
    have hp2_le : ‖p‖ ^ 2 ≤ s ^ 2 := by
      have hs_sq : s ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    calc |s⁻¹ ^ 3| * |⟪p, v⟫_ℝ| * |⟪p, w⟫_ℝ|
        ≤ s⁻¹ ^ 3 * (‖p‖ * ‖v‖) * (‖p‖ * ‖w‖) := by
          rw [h1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p v)
            (pow_nonneg (inv_nonneg.mpr hs_pos.le) 3))
            (abs_real_inner_le_norm p w) (abs_nonneg _) (by positivity)
      _ = s⁻¹ ^ 3 * ‖p‖ ^ 2 * (‖v‖ * ‖w‖) := by ring
      _ ≤ s⁻¹ ^ 3 * s ^ 2 * (‖v‖ * ‖w‖) := by gcongr
      _ = s⁻¹ * ‖v‖ * ‖w‖ := by field_simp [hs_pos.ne']
  have hnorm_op : ‖s⁻¹ • innerBilin2 - (s⁻¹ ^ 3 • innerBilin2 p).smulRight (innerBilin2 p)‖ ≤
      2 * s⁻¹ := by
    have htri := norm_sub_le (s⁻¹ • innerBilin2)
      ((s⁻¹ ^ 3 • innerBilin2 p).smulRight (innerBilin2 p))
    linarith
  have hdiv : 2 * s⁻¹ ≤ 4 / (1 + ‖p‖) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hs_pos (by positivity)]
    linarith
  exact hnorm_op.trans hdiv

/-! ### Part 4: Splitting densities and non-affine saddle solutions -/

/-- Separable (splitting) energy density `f(p₁, p₂) = f₁(p₁) + f₂(p₂)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def splittingDensity (f₁ f₂ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f₁ (p 0) + f₂ (p 1)

/-- Function-level unfolding identity for `splittingDensity`. -/
theorem splittingDensity_def (f₁ f₂ : ℝ → ℝ) :
    splittingDensity f₁ f₂ = fun p : EuclideanSpace ℝ (Fin 2) ↦ f₁ (p 0) + f₂ (p 1) := by
  ext p; rw [splittingDensity]

/-- Pointwise evaluation formula for `splittingDensity`. -/
@[simp, grind =]
theorem splittingDensity_apply (f₁ f₂ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    splittingDensity f₁ f₂ p = f₁ (p 0) + f₂ (p 1) := by
  rw [splittingDensity]

/-- Bilinear coordinate product function `u(x₁, x₂) = x₁ * x₂` on `EuclideanSpace ℝ (Fin 2)`. -/
def splittingProductFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * x 1

/-- Function-level unfolding identity for `splittingProductFun`. -/
theorem splittingProductFun_def :
    splittingProductFun = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1 := by
  ext x; rw [splittingProductFun]

/-- Pointwise evaluation formula for `splittingProductFun`. -/
@[simp, grind =]
theorem splittingProductFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    splittingProductFun x = x 0 * x 1 := by
  rw [splittingProductFun]

/-- Smoothness of `splittingDensity f₁ f₂` when `f₁` and `f₂` are `C²`. -/
theorem contDiff_splittingDensity {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) :
    ContDiff ℝ 2 (splittingDensity f₁ f₂) := by
  rw [splittingDensity_def]
  exact (hf₁.comp (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).add
    (hf₂.comp (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)

/-- Smoothness of `splittingProductFun` on `ℝ²`. -/
theorem contDiff_splittingProductFun : ContDiff ℝ 2 splittingProductFun := by
  rw [splittingProductFun_def]
  exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.mul
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma fderiv_splittingProductFun (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ splittingProductFun x =
      x 0 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        x 1 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  rw [splittingProductFun_def]
  exact (h0.mul h1).fderiv

private lemma partialDeriv_splittingProductFun (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv splittingProductFun 0 x = x 1 ∧
      partialDeriv splittingProductFun 1 x = x 0 := by
  simp only [partialDeriv_apply, fderiv_splittingProductFun, add_apply, smul_apply, smul_eq_mul]
  constructor <;> norm_num

private lemma hessian_splittingProductFun_diag (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fderiv ℝ (fderiv ℝ splittingProductFun) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  have hfd : fderiv ℝ splittingProductFun =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 0 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 1 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
    ext y v; simp [fderiv_splittingProductFun]
  rw [hfd]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y 0 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.smul_const _
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y 1 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.smul_const _
  rw [(h0.add h1).fderiv]
  fin_cases i <;>
    simp [ContinuousLinearMap.smulRight_apply]

private lemma hasFDerivAt_comp_proj (g : ℝ → ℝ) (i : Fin 2)
    (y : EuclideanSpace ℝ (Fin 2)) (hg : DifferentiableAt ℝ g (y i)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z i))
      (deriv g (y i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y :=
  hg.hasDerivAt.comp_hasFDerivAt y
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hessian_splittingDensity_offDiag {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (p : EuclideanSpace ℝ (Fin 2)) {i j : Fin 2} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (splittingDensity f₁ f₂)) p
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
  have hfd1 : fderiv ℝ (splittingDensity f₁ f₂) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        deriv f₁ (y 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        deriv f₂ (y 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
    ext y v
    have hd1 := hasFDerivAt_comp_proj f₁ 0 y (hf₁.differentiable two_ne_zero (y 0))
    have hd2 := hasFDerivAt_comp_proj f₂ 1 y (hf₂.differentiable two_ne_zero (y 1))
    have hsum : splittingDensity f₁ f₂ =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ f₁ (z 0)) +
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ f₂ (z 1)) := by
      ext z; simp [splittingDensity_apply]
    rw [hsum, (hd1.add hd2).fderiv]
    simp
  rw [hfd1]
  have hd2_1 := hasFDerivAt_comp_proj (deriv f₁) 0 p (hf₁.differentiable_deriv_two (p 0))
  have hd2_2 := hasFDerivAt_comp_proj (deriv f₂) 1 p (hf₂.differentiable_deriv_two (p 1))
  have h2 := (hd2_1.smul_const (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).add
    (hd2_2.smul_const (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
  rw [h2.fderiv]
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simp [ContinuousLinearMap.smulRight_apply]
  · simp [ContinuousLinearMap.smulRight_apply]
  · exact False.elim (hij rfl)

/-- For any `C²` splitting density `f(p₁, p₂) = f₁(p₁) + f₂(p₂)`, the product function
`u(x₁, x₂) = x₁ * x₂` solves `DirectionalCaccioppoli.variationalDivOp f u = 0` on `ℝ²`. -/
theorem variationalDivOp_splittingDensity_splittingProductFun {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (x : EuclideanSpace ℝ (Fin 2)) :
    DirectionalCaccioppoli.variationalDivOp (splittingDensity f₁ f₂)
      splittingProductFun x = 0 := by
  rw [DirectionalCaccioppoli.variationalDivOp_eq_sum_hessian (contDiff_splittingDensity hf₁ hf₂)
    contDiff_splittingProductFun x]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 := hessian_splittingDensity_offDiag hf₁ hf₂ (∇ splittingProductFun x)
    (by decide : (0 : Fin 2) ≠ 1)
  have h10 := hessian_splittingDensity_offDiag hf₁ hf₂ (∇ splittingProductFun x)
    (by decide : (1 : Fin 2) ≠ 0)
  change
    ((fderiv ℝ (fderiv ℝ (splittingDensity f₁ f₂)) (∇ splittingProductFun x)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        fderiv ℝ (fderiv ℝ splittingProductFun) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fderiv ℝ (splittingDensity f₁ f₂)) (∇ splittingProductFun x)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) *
        fderiv ℝ (fderiv ℝ splittingProductFun) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) +
    (fderiv ℝ (fderiv ℝ (splittingDensity f₁ f₂)) (∇ splittingProductFun x)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) *
        fderiv ℝ (fderiv ℝ splittingProductFun) x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fderiv ℝ (splittingDensity f₁ f₂)) (∇ splittingProductFun x)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) *
        fderiv ℝ (fderiv ℝ splittingProductFun) x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) = 0
  rw [hessian_splittingProductFun_diag x 0, hessian_splittingProductFun_diag x 1, h01, h10]
  ring

/-- The product function `u(x₁, x₂) = x₁ * x₂` is not affine on `ℝ²`. -/
theorem not_isAffinePlanarFun_splittingProductFun :
    ¬ DirectionalCaccioppoli.IsAffinePlanarFun splittingProductFun := by
  rw [DirectionalCaccioppoli.isAffinePlanarFun_iff]
  rintro ⟨a, b, c, h⟩
  have h00 := h 0
  have h10 := h (EuclideanSpace.single 0 1)
  have h01 := h (EuclideanSpace.single 1 1)
  have h11 := h (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  simp only [splittingProductFun_apply, PiLp.zero_apply, mul_zero, zero_add,
    PiLp.add_apply] at h00 h10 h01 h11
  norm_num at h00 h10 h01 h11
  linarith

/-- The product function `u(x₁, x₂) = x₁ * x₂` violates `HasSubpowerSlopeBound u i j` for all
distinct `i ≠ j` (including both `0 ≤ m < 1` conditions). -/
theorem not_hasSubpowerSlopeBound_splittingProductFun {i j : Fin 2} (hij : i ≠ j) :
    ¬ HasSubpowerSlopeBound splittingProductFun i j := by
  rintro ⟨m, K, hm0, _, hK, hbound⟩
  have hzero_rpow : (0 : ℝ) ^ m ≤ 1 := by
    rcases eq_or_lt_of_le hm0 with rfl | hm_pos
    · simp
    · rw [Real.zero_rpow hm_pos.ne']; exact zero_le_one
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · let x : EuclideanSpace ℝ (Fin 2) := (2 * K + 1) • EuclideanSpace.single 1 1
    have hx_bound := hbound x
    have hp := partialDeriv_splittingProductFun x
    have hx0 : x 0 = 0 := by simp [x]
    have hx1 : x 1 = 2 * K + 1 := by simp [x]
    change |partialDeriv splittingProductFun 0 x| ≤
      K * (|partialDeriv splittingProductFun 1 x| ^ m + 1) at hx_bound
    rw [hp.1, hp.2, hx0, hx1, abs_zero, abs_of_pos (by linarith)] at hx_bound
    nlinarith
  · let x : EuclideanSpace ℝ (Fin 2) := (2 * K + 1) • EuclideanSpace.single 0 1
    have hx_bound := hbound x
    have hp := partialDeriv_splittingProductFun x
    have hx0 : x 0 = 2 * K + 1 := by simp [x]
    have hx1 : x 1 = 0 := by simp [x]
    change |partialDeriv splittingProductFun 1 x| ≤
      K * (|partialDeriv splittingProductFun 0 x| ^ m + 1) at hx_bound
    rw [hp.2, hp.1, hx0, hx1, abs_zero, abs_of_pos (by linarith)] at hx_bound
    nlinarith
  · exact False.elim (hij rfl)

/-- Smooth strictly convex 1D nearly linear building block `√(1 + t²) * log (1 + √(1 + t²))`. -/
noncomputable def regNearlyLinear1D (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) * Real.log (1 + Real.sqrt (1 + t ^ 2))

/-- Function-level unfolding identity for `regNearlyLinear1D`. -/
theorem regNearlyLinear1D_def :
    regNearlyLinear1D =
      fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) * Real.log (1 + Real.sqrt (1 + t ^ 2)) := by
  ext t; rw [regNearlyLinear1D]

/-- Pointwise evaluation formula for `regNearlyLinear1D`. -/
@[simp, grind =]
theorem regNearlyLinear1D_apply (t : ℝ) :
    regNearlyLinear1D t = Real.sqrt (1 + t ^ 2) * Real.log (1 + Real.sqrt (1 + t ^ 2)) := by
  rw [regNearlyLinear1D]

/-- Strictly convex nearly linear splitting density on `ℝ²` admitting `u(x₁, x₂) = x₁ * x₂` as
a non-affine entire variational solution. -/
noncomputable def splittingNearlyLinearDensity (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  splittingDensity regNearlyLinear1D regNearlyLinear1D p

/-- Function-level unfolding identity for `splittingNearlyLinearDensity`. -/
theorem splittingNearlyLinearDensity_def :
    splittingNearlyLinearDensity =
      fun p : EuclideanSpace ℝ (Fin 2) ↦
        splittingDensity regNearlyLinear1D regNearlyLinear1D p := by
  ext p; rw [splittingNearlyLinearDensity]

/-- Pointwise evaluation formula for `splittingNearlyLinearDensity`. -/
@[simp, grind =]
theorem splittingNearlyLinearDensity_apply (p : EuclideanSpace ℝ (Fin 2)) :
    splittingNearlyLinearDensity p = splittingDensity regNearlyLinear1D regNearlyLinear1D p := by
  rw [splittingNearlyLinearDensity]

private lemma hasDerivAt_regNearlyLinear1D (t : ℝ) :
    HasDerivAt regNearlyLinear1D
      (radialLogSlope (Real.sqrt (1 + t ^ 2)) * t) t := by
  unfold regNearlyLinear1D
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2))
      (t / Real.sqrt (1 + t ^ 2)) t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    field_simp [hs_pos.ne']
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + Real.sqrt (1 + y ^ 2)))
      ((1 + Real.sqrt (1 + t ^ 2))⁻¹ * (t / Real.sqrt (1 + t ^ 2))) t :=
    ((hs.const_add 1).log (by linarith)).congr_deriv (by ring)
  refine (hs.mul hlog).congr_deriv ?_
  dsimp [radialLogSlope]
  field_simp [hs_pos.ne', (by linarith : 1 + Real.sqrt (1 + t ^ 2) ≠ 0)]

private lemma hasDerivAt_deriv_regNearlyLinear1D (t : ℝ) :
    HasDerivAt (deriv regNearlyLinear1D)
      ((radialLogSlope (Real.sqrt (1 + t ^ 2)) +
        Real.sqrt (1 + t ^ 2) * radialLogSlopeDeriv (Real.sqrt (1 + t ^ 2))) *
        (t ^ 2 / (1 + t ^ 2)) +
        radialLogSlope (Real.sqrt (1 + t ^ 2)) * (1 / (1 + t ^ 2))) t := by
  have hd_eq : deriv regNearlyLinear1D = fun y : ℝ ↦ radialLogSlope (Real.sqrt (1 + y ^ 2)) * y :=
    funext fun y ↦ (hasDerivAt_regNearlyLinear1D y).deriv
  rw [hd_eq]
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2))
      (t / Real.sqrt (1 + t ^ 2)) t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    field_simp [hs_pos.ne']
  have hslope : HasDerivAt (radialLogSlope ∘ fun y : ℝ ↦ Real.sqrt (1 + y ^ 2))
      (radialLogSlopeDeriv (Real.sqrt (1 + t ^ 2)) * (t / Real.sqrt (1 + t ^ 2))) t :=
    (hasDerivAt_radialLogSlope hs_pos).comp t hs
  refine (hslope.mul (hasDerivAt_id t)).congr_deriv ?_
  rw [id_eq]
  set s : ℝ := Real.sqrt (1 + t ^ 2)
  have hs_sq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  calc radialLogSlopeDeriv s * (t / s) * t + radialLogSlope s * 1
      = (radialLogSlopeDeriv s * s * t ^ 2 + radialLogSlope s * s ^ 2) / s ^ 2 := by
        field_simp [hs_pos.ne']
    _ = ((radialLogSlope s + s * radialLogSlopeDeriv s) * t ^ 2 +
          radialLogSlope s * 1) / (1 + t ^ 2) := by
        rw [hs_sq]
        ring
    _ = (radialLogSlope s + s * radialLogSlopeDeriv s) * (t ^ 2 / (1 + t ^ 2)) +
          radialLogSlope s * (1 / (1 + t ^ 2)) := by
        ring

/-- Smoothness of `regNearlyLinear1D` on `ℝ`. -/
theorem contDiff_regNearlyLinear1D : ContDiff ℝ 2 regNearlyLinear1D := by
  unfold regNearlyLinear1D
  have hs : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity).of_le le_top
  exact hs.mul ((contDiff_const.add hs).log fun t ↦ by positivity)

/-- Smoothness of `splittingNearlyLinearDensity` on `ℝ²`. -/
theorem contDiff_splittingNearlyLinearDensity : ContDiff ℝ 2 splittingNearlyLinearDensity :=
  contDiff_splittingDensity contDiff_regNearlyLinear1D contDiff_regNearlyLinear1D

private lemma fderiv_fderiv_splittingNearlyLinearDensity (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ splittingNearlyLinearDensity) p =
      (deriv (deriv regNearlyLinear1D) (p 0) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (deriv (deriv regNearlyLinear1D) (p 1) •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  have hfd1 : fderiv ℝ splittingNearlyLinearDensity =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        deriv regNearlyLinear1D (y 0) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        deriv regNearlyLinear1D (y 1) •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
    ext y v
    have hd1 := hasFDerivAt_comp_proj regNearlyLinear1D 0 y
      (contDiff_regNearlyLinear1D.differentiable two_ne_zero (y 0))
    have hd2 := hasFDerivAt_comp_proj regNearlyLinear1D 1 y
      (contDiff_regNearlyLinear1D.differentiable two_ne_zero (y 1))
    have hsum : splittingNearlyLinearDensity =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ regNearlyLinear1D (z 0)) +
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ regNearlyLinear1D (z 1)) := by
      ext z; simp [splittingNearlyLinearDensity]
    rw [hsum, (hd1.add hd2).fderiv]
    simp
  have hd2_1 := hasFDerivAt_comp_proj (deriv regNearlyLinear1D) 0 p
    (contDiff_regNearlyLinear1D.differentiable_deriv_two (p 0))
  have hd2_2 := hasFDerivAt_comp_proj (deriv regNearlyLinear1D) 1 p
    (contDiff_regNearlyLinear1D.differentiable_deriv_two (p 1))
  have h2 := (hd2_1.smul_const (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).add
    (hd2_2.smul_const (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
  rw [hfd1, h2.fderiv]

/-- Positive-definite Hessian property of `splittingNearlyLinearDensity`. -/
theorem strictlyConvexHessian_splittingNearlyLinearDensity :
    IsStrictlyConvexHessian splittingNearlyLinearDensity := by
  intro p q hq
  have h1D_pos : ∀ t : ℝ, 0 < deriv (deriv regNearlyLinear1D) t := fun t ↦ by
    rw [(hasDerivAt_deriv_regNearlyLinear1D t).deriv]
    set s : ℝ := Real.sqrt (1 + t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    rw [radialLogSlope_add_mul_deriv hs_pos]
    have h1 : 0 < (2 + s) / (1 + s) ^ 2 := by positivity
    have h2 : 0 < radialLogSlope s := radialLogSlope_pos hs_pos
    have h3 : 0 ≤ t ^ 2 / (1 + t ^ 2) := by positivity
    have h4 : 0 < 1 / (1 + t ^ 2) := by positivity
    nlinarith
  rw [fderiv_fderiv_splittingNearlyLinearDensity p]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  change 0 < deriv (deriv regNearlyLinear1D) (p 0) * q 0 * q 0 +
    deriv (deriv regNearlyLinear1D) (p 1) * q 1 * q 1
  have hq_ne : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hq
    ext i; fin_cases i <;> simp [hboth.1, hboth.2]
  have ha := h1D_pos (p 0)
  have hb := h1D_pos (p 1)
  have h0_sq : deriv (deriv regNearlyLinear1D) (p 0) * q 0 * q 0 =
      deriv (deriv regNearlyLinear1D) (p 0) * (q 0 * q 0) := by ring
  have h1_sq : deriv (deriv regNearlyLinear1D) (p 1) * q 1 * q 1 =
      deriv (deriv regNearlyLinear1D) (p 1) * (q 1 * q 1) := by ring
  rw [h0_sq, h1_sq]
  rcases hq_ne with h0 | h1
  · have hq0 : 0 < q 0 * q 0 := mul_self_pos.mpr h0
    nlinarith [mul_self_nonneg (q 1)]
  · have hq1 : 0 < q 1 * q 1 := mul_self_pos.mpr h1
    nlinarith [mul_self_nonneg (q 0)]

/-- One-dimensional nearly linear Hessian bounds for `regNearlyLinear1D`:
`0 < f₁''(t) ≤ 8 * log (2 + |t|) / (1 + |t|)` for all `t ∈ ℝ`. -/
theorem deriv_deriv_regNearlyLinear1D_bounds (t : ℝ) :
    0 < deriv (deriv regNearlyLinear1D) t ∧
      deriv (deriv regNearlyLinear1D) t ≤ 8 * (Real.log (2 + |t|) / (1 + |t|)) := by
  rw [(hasDerivAt_deriv_regNearlyLinear1D t).deriv]
  set s : ℝ := Real.sqrt (1 + t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [radialLogSlope_add_mul_deriv hs_pos]
  have h1_pos : 0 < (2 + s) / (1 + s) ^ 2 := by positivity
  have h2_pos : 0 < radialLogSlope s := radialLogSlope_pos hs_pos
  have ht2_nn : 0 ≤ t ^ 2 / (1 + t ^ 2) := by positivity
  have h1t_pos : 0 < 1 / (1 + t ^ 2) := by positivity
  refine ⟨by nlinarith, ?_⟩
  have ht_le_s : |t| ≤ s := by
    rw [← Real.sqrt_sq (abs_nonneg t), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_le_one_add : s ≤ 1 + |t| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |t|)]
    exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg t, sq_abs t])
  have h2s_le_sq : 2 + s ≤ (2 + |t|) ^ 2 := by
    nlinarith [abs_nonneg t]
  have hL_le : Real.log (2 + s) / (1 + s) ≤ 2 * (Real.log (2 + |t|) / (1 + |t|)) := by
    have hlog_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hlog_le : Real.log (2 + s) ≤ 2 * Real.log (2 + |t|) := by
      have h1 := Real.log_le_log (by positivity) h2s_le_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) hlog_le (by positivity) (by linarith)
  have ha_le : (2 + s) / (1 + s) ^ 2 ≤ 8 * (Real.log (2 + |t|) / (1 + |t|)) :=
    (secondDeriv_radial_le hs_pos).trans (by linarith)
  have hb_le : radialLogSlope s ≤ 8 * (Real.log (2 + |t|) / (1 + |t|)) :=
    (radialLogSlope_le hs_pos).trans (by linarith)
  have hsum_coeff : t ^ 2 / (1 + t ^ 2) + 1 / (1 + t ^ 2) = 1 := by
    field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]; ring
  calc ((2 + s) / (1 + s) ^ 2) * (t ^ 2 / (1 + t ^ 2)) + radialLogSlope s * (1 / (1 + t ^ 2))
      ≤ (8 * (Real.log (2 + |t|) / (1 + |t|))) * (t ^ 2 / (1 + t ^ 2)) +
          (8 * (Real.log (2 + |t|) / (1 + |t|))) * (1 / (1 + t ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right ha_le ht2_nn)
          (mul_le_mul_of_nonneg_right hb_le h1t_pos.le)
    _ = 8 * (Real.log (2 + |t|) / (1 + |t|)) * (t ^ 2 / (1 + t ^ 2) + 1 / (1 + t ^ 2)) := by ring
    _ = 8 * (Real.log (2 + |t|) / (1 + |t|)) := by rw [hsum_coeff, mul_one]

/-- Coordinate-wise nearly linear Hessian growth bound for `splittingNearlyLinearDensity`:
`D²f(p)(q, q) ≤ 8 * ((log(2 + |p₁|) / (1 + |p₁|)) * q₁² + (log(2 + |p₂|) / (1 + |p₂|)) * q₂²)`.
-/
theorem splittingNearlyLinearDensity_hessian_le (p q : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ splittingNearlyLinearDensity) p q q ≤
      8 * ((Real.log (2 + |p 0|) / (1 + |p 0|)) * q 0 ^ 2 +
        (Real.log (2 + |p 1|) / (1 + |p 1|)) * q 1 ^ 2) := by
  rw [fderiv_fderiv_splittingNearlyLinearDensity p]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  change deriv (deriv regNearlyLinear1D) (p 0) * q 0 * q 0 +
      deriv (deriv regNearlyLinear1D) (p 1) * q 1 * q 1 ≤
    8 * ((Real.log (2 + |p 0|) / (1 + |p 0|)) * q 0 ^ 2 +
      (Real.log (2 + |p 1|) / (1 + |p 1|)) * q 1 ^ 2)
  have h0 := (deriv_deriv_regNearlyLinear1D_bounds (p 0)).2
  have h1 := (deriv_deriv_regNearlyLinear1D_bounds (p 1)).2
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- `splittingNearlyLinearDensity` satisfies the coordinate-wise nearly linear growth bound above,
but fails the isotropic Hessian bound `HasNearlyLinearHessianGrowth` along `(0, R)` as `R → ∞`
(which is consistent with admitting the non-affine solution `u(x₁, x₂) = x₁ * x₂`). -/
theorem not_hasNearlyLinearHessianGrowth_splittingNearlyLinearDensity :
    ¬ HasNearlyLinearHessianGrowth splittingNearlyLinearDensity := by
  rintro ⟨lam, hlam, hupp⟩
  let R : ℝ := max 2 (16 * lam ^ 2)
  have hR2 : 2 ≤ R := le_max_left 2 (16 * lam ^ 2)
  have hR_pos : 0 < R := by linarith
  have hR_sq : 16 * lam ^ 2 ≤ R := le_max_right 2 (16 * lam ^ 2)
  let p : EuclideanSpace ℝ (Fin 2) := R • EuclideanSpace.single 1 1
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp0 : p 0 = 0 := by simp [p]
  have hp_norm : ‖p‖ = R := by
    simp [p, norm_smul, Real.norm_of_nonneg hR_pos.le]
  have hq_norm : ‖q‖ = 1 := by simp [q]
  have hval : fderiv ℝ (fderiv ℝ splittingNearlyLinearDensity) p q q =
      Real.log 2 + 1 / 2 := by
    rw [fderiv_fderiv_splittingNearlyLinearDensity p]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    change deriv (deriv regNearlyLinear1D) (p 0) * q 0 * q 0 +
      deriv (deriv regNearlyLinear1D) (p 1) * q 1 * q 1 = Real.log 2 + 1 / 2
    have hq0 : q 0 = 1 := by simp [q]
    have hq1 : q 1 = 0 := by simp [q]
    rw [hp0, hq0, hq1, (hasDerivAt_deriv_regNearlyLinear1D 0).deriv]
    norm_num [radialLogSlope]
  have hbound := hupp p q
  rw [hval, hp_norm, hq_norm, one_pow, mul_one] at hbound
  have h2R_pos : 0 < 2 + R := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 + R) := Real.sqrt_pos.mpr h2R_pos
  have hlog_sqrt : Real.log (2 + R) ≤ 2 * Real.sqrt (2 + R) := by
    have h1 : Real.log (Real.sqrt (2 + R)) ≤ Real.sqrt (2 + R) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt h2R_pos.le] at h1
    linarith
  have h4lam_le : 4 * lam ≤ Real.sqrt (2 + R) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * lam)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hratio_le : lam * (Real.log (2 + R) / (1 + R)) ≤ 1 := by
    have h1 : Real.log (2 + R) / (1 + R) ≤ (2 * Real.sqrt (2 + R)) / ((2 + R) / 2) :=
      div_le_div₀ (by positivity) hlog_sqrt (by positivity) (by linarith)
    have h2 : (2 * Real.sqrt (2 + R)) / ((2 + R) / 2) = 4 / Real.sqrt (2 + R) := by
      have hsq : Real.sqrt (2 + R) ^ 2 = 2 + R := Real.sq_sqrt h2R_pos.le
      field_simp [hsqrt_pos.ne']
      linarith
    have h3 : lam * (Real.log (2 + R) / (1 + R)) ≤ 4 * lam / Real.sqrt (2 + R) := by
      have h12 : Real.log (2 + R) / (1 + R) ≤ 4 / Real.sqrt (2 + R) := h1.trans_eq h2
      calc lam * (Real.log (2 + R) / (1 + R))
          ≤ lam * (4 / Real.sqrt (2 + R)) := mul_le_mul_of_nonneg_left h12 hlam.le
        _ = 4 * lam / Real.sqrt (2 + R) := by ring
    have h4 : 4 * lam / Real.sqrt (2 + R) ≤ 1 := (div_le_one hsqrt_pos).mpr h4lam_le
    exact h3.trans h4
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- The non-affine saddle function `u(x₁, x₂) = x₁ * x₂` solves the Euler–Lagrange equation
`DirectionalCaccioppoli.variationalDivOp splittingNearlyLinearDensity u = 0` on `ℝ²`. -/
theorem variationalDivOp_splittingNearlyLinearDensity (x : EuclideanSpace ℝ (Fin 2)) :
    DirectionalCaccioppoli.variationalDivOp splittingNearlyLinearDensity
      splittingProductFun x = 0 :=
  variationalDivOp_splittingDensity_splittingProductFun
    contDiff_regNearlyLinear1D contDiff_regNearlyLinear1D x

/-- Joint intended-domain witness for the nearly linear variational assumptions:
`modelNearlyLinearDensity` is `C²`, strictly convex, and satisfies nearly linear Hessian growth,
while `u(x) = x₁` is an entire variational solution satisfying `HasSubpowerSlopeBound u 0 1`
and `HasSubpowerSlopeBound u 1 0`. -/
theorem jointWitness_nearlyLinear_assumptions :
    ContDiff ℝ 2 modelNearlyLinearDensity ∧
      IsStrictlyConvexHessian modelNearlyLinearDensity ∧
      HasNearlyLinearHessianGrowth modelNearlyLinearDensity ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        DirectionalCaccioppoli.variationalDivOp modelNearlyLinearDensity
          (fun y ↦ y 0) x = 0) ∧
      HasSubpowerSlopeBound (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 1 := by
  refine ⟨contDiff_modelNearlyLinearDensity, strictlyConvexHessian_modelNearlyLinearDensity,
    nearlyLinearHessianGrowth_modelNearlyLinearDensity, fun x ↦ ?_, ?_⟩
  · have hu_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    rw [DirectionalCaccioppoli.variationalDivOp_eq_sum_hessian
      contDiff_modelNearlyLinearDensity hu_cd x]
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
        fun _ ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      funext fun y ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hfd2 : ∀ a b, fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)) x a b = 0 := by
      intro a b
      rw [hfd]
      change (fderiv ℝ (Function.const _
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x a) b = 0
      rw [fderiv_const]
      simp
    simp [hfd2]
  · refine ⟨0, 1, le_rfl, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    have hfd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x =
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hp0 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 x = 1 := by
      rw [partialDeriv_apply, hfd0]
      rfl
    rw [hp0, abs_one, Real.rpow_zero]
    norm_num

/-- Joint intended-domain witness for the linear-growth minimal surface assumptions:
`minimalSurfaceDensity` is `C²`, strictly convex, and satisfies linear Hessian decay, while
`u(x) = x₁` is an entire variational solution satisfying `HasLogLinearSlopeBound u 0 1`. -/
theorem jointWitness_linear_assumptions :
    ContDiff ℝ 2 minimalSurfaceDensity ∧
      IsStrictlyConvexHessian minimalSurfaceDensity ∧
      HasLinearHessianDecay minimalSurfaceDensity ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        DirectionalCaccioppoli.variationalDivOp minimalSurfaceDensity (fun y ↦ y 0) x = 0) ∧
      HasLogLinearSlopeBound (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 1 := by
  refine ⟨contDiff_minimalSurfaceDensity, strictlyConvexHessian_minimalSurfaceDensity,
    linearHessianDecay_minimalSurfaceDensity, fun x ↦ ?_, ?_⟩
  · have hu_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    rw [DirectionalCaccioppoli.variationalDivOp_eq_sum_hessian
      contDiff_minimalSurfaceDensity hu_cd x]
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
        fun _ ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      funext fun y ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hfd2 : ∀ a b, fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)) x a b = 0 := by
      intro a b
      rw [hfd]
      change (fderiv ℝ (Function.const _
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x a) b = 0
      rw [fderiv_const]
      simp
    simp [hfd2]
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hfd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x =
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hp0 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 0 x = 1 := by
      rw [partialDeriv_apply, hfd0]
      rfl
    rw [hp0, abs_one, one_mul, one_mul]
    have hlog2 : Real.log (1 + 1) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1)
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + 1) := Real.log_nonneg (by norm_num)
    nlinarith [abs_nonneg (partialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 1 x)]

end Papers.arxiv_2402_11225
