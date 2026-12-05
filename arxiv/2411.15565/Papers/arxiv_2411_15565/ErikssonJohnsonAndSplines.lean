module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Maciej
   Paszyński, Eirik Valseth, "Stabilization of isogeometric finite element method with optimal
   test functions computed from $L_2$ norm residual minimization", arXiv:2411.15565 (v1),
   https://arxiv.org/abs/2411.15565. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Papers.arxiv_2411_15565.ModelProblems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Eriksson–Johnson Benchmark and B-Spline Discretization Knot Vectors

Formalizes the second advection–diffusion benchmark (the Eriksson–Johnson problem, Section 2.1.2)
and the Cox–de Boor B-spline recursion and knot vectors from Sections 2.3.1–2.3.2 of
`arXiv:2411.15565v1`:
1. The Eriksson–Johnson characteristic roots `erikssonJohnsonRootPlus`, `erikssonJohnsonRootMinus`,
   longitudinal profile `erikssonJohnsonProfile`, and exact solution `erikssonJohnsonExact`,
   verifying smoothness, the homogeneous PDE $(\partial_0 - \varepsilon \Delta) u = 0$, all four
   boundary conditions on $\partial [0, 1]^2$, strict interior positivity, strict longitudinal
   decay, and the $L^1$ lower bound $\int_0^1 \psi_{1/100}(t)\,dt > 1/2$.
2. The literally printed Cox–de Boor recursion `bsplinePrinted` (Eq. (13)) vs.
   `BSpline.basis`, together with partition-of-unity counterexamples at degrees `0` and `1`.
3. The adapted geometric knot vector `adapted26Knot` (Section 2.3.1) and the uniform quadratic
   knot vectors `uniform10Knot` and `uniform4Knot` (Section 2.3.2), bridged to
   `BSpline.clampedUniformKnot` and `BSpline.sum_clampedBasis_eq_one`.

## Main declarations

- `Papers.arxiv_2411_15565.erikssonJohnsonRootPlus`,
  `Papers.arxiv_2411_15565.erikssonJohnsonRootMinus`,
  `Papers.arxiv_2411_15565.erikssonJohnsonRootMinus_lt_rootPlus`,
  `Papers.arxiv_2411_15565.erikssonJohnson_characteristic_eq_plus`,
  `Papers.arxiv_2411_15565.erikssonJohnson_characteristic_eq_minus`,
  `Papers.arxiv_2411_15565.erikssonJohnsonProfile`,
  `Papers.arxiv_2411_15565.erikssonJohnsonExact`,
  `Papers.arxiv_2411_15565.contDiff_erikssonJohnsonExact`,
  `Papers.arxiv_2411_15565.advectionDiffusionOp_erikssonJohnsonExact`,
  `Papers.arxiv_2411_15565.erikssonJohnsonExact_frontier_x_zero`,
  `Papers.arxiv_2411_15565.erikssonJohnsonExact_frontier_x_one`,
  `Papers.arxiv_2411_15565.erikssonJohnsonExact_frontier_y_zero`,
  `Papers.arxiv_2411_15565.erikssonJohnsonExact_frontier_y_one`,
  `Papers.arxiv_2411_15565.erikssonJohnsonExact_pos_of_mem_unitSquareOpen`,
  `Papers.arxiv_2411_15565.erikssonJohnsonProfile_deriv_neg`,
  `Papers.arxiv_2411_15565.erikssonJohnsonProfile_int_gt_half_at_hundredth`
- `Papers.arxiv_2411_15565.bsplinePrinted`,
  `Papers.arxiv_2411_15565.bsplinePrinted_zero_not_partition`,
  `Papers.arxiv_2411_15565.bsplinePrinted_one_not_partition`,
  `Papers.arxiv_2411_15565.adapted26Knot`,
  `Papers.arxiv_2411_15565.monotone_adapted26Knot`,
  `Papers.arxiv_2411_15565.sum_clampedBasis_adapted26Knot_eq_one`,
  `Papers.arxiv_2411_15565.uniform10Knot`,
  `Papers.arxiv_2411_15565.uniform4Knot`,
  `Papers.arxiv_2411_15565.uniform10Knot_eq_clampedUniformKnot`,
  `Papers.arxiv_2411_15565.uniform4Knot_eq_clampedUniformKnot`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2411.15565v1`), Sections 2.1.2 and
2.3.1–2.3.2:
- `Second model problem` (Eriksson–Johnson): `erikssonJohnsonRootPlus`,
  `erikssonJohnsonRootMinus`, `erikssonJohnsonProfile`, `erikssonJohnsonExact`,
  `advectionDiffusionOp_erikssonJohnsonExact`, `erikssonJohnsonExact_frontier_x_zero`,
  `erikssonJohnsonExact_frontier_x_one`, `erikssonJohnsonExact_frontier_y_zero`,
  `erikssonJohnsonExact_frontier_y_one`, `erikssonJohnsonExact_pos_of_mem_unitSquareOpen`,
  `erikssonJohnsonProfile_deriv_neg`, `erikssonJohnsonProfile_int_gt_half_at_hundredth`.
- Eq. (13) and Sections 2.3.1–2.3.2 knot vectors: `bsplinePrinted`,
  `bsplinePrinted_zero_not_partition`, `bsplinePrinted_one_not_partition`, `adapted26Knot`,
  `monotone_adapted26Knot`, `sum_clampedBasis_adapted26Knot_eq_one`, `uniform10Knot`,
  `uniform4Knot`, `uniform10Knot_eq_clampedUniformKnot`, `uniform4Knot_eq_clampedUniformKnot`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_15565

open MeasureTheory Set
open scoped ContDiff Real

/-! ### 1. Second Model Problem: Eriksson–Johnson Benchmark -/

section ErikssonJohnson

/-- Characteristic root $r_1(\varepsilon) = \frac{1 + \sqrt{1 + 4\varepsilon^2\pi^2}}{2\varepsilon}$
of the Eriksson–Johnson benchmark. -/
def erikssonJohnsonRootPlus (ε : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) / (2 * ε)

/-- Characteristic root $r_2(\varepsilon) = \frac{1 - \sqrt{1 + 4\varepsilon^2\pi^2}}{2\varepsilon}$
of the Eriksson–Johnson benchmark. -/
def erikssonJohnsonRootMinus (ε : ℝ) : ℝ :=
  (1 - Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) / (2 * ε)

/-- Definitional expansion of `erikssonJohnsonRootPlus`. -/
theorem erikssonJohnsonRootPlus_def (ε : ℝ) :
    erikssonJohnsonRootPlus ε = (1 + Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) / (2 * ε) := rfl

/-- Definitional expansion of `erikssonJohnsonRootMinus`. -/
theorem erikssonJohnsonRootMinus_def (ε : ℝ) :
    erikssonJohnsonRootMinus ε = (1 - Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) / (2 * ε) := rfl

/-- Ordering `r₂(ε) < r₁(ε)` for `0 < ε`. -/
theorem erikssonJohnsonRootMinus_lt_rootPlus {ε : ℝ} (hε : 0 < ε) :
    erikssonJohnsonRootMinus ε < erikssonJohnsonRootPlus ε := by
  rw [erikssonJohnsonRootMinus_def, erikssonJohnsonRootPlus_def]
  have hsq : 0 < Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Characteristic quadratic equation $\varepsilon r_1^2 - r_1 - \varepsilon \pi^2 = 0$. -/
theorem erikssonJohnson_characteristic_eq_plus {ε : ℝ} (hε : ε ≠ 0) :
    ε * (erikssonJohnsonRootPlus ε) ^ 2 - erikssonJohnsonRootPlus ε - ε * π ^ 2 = 0 := by
  rw [erikssonJohnsonRootPlus_def]
  have hsq : Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2) ^ 2 = 1 + 4 * ε ^ 2 * π ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hmul : (1 + Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) ^ 2 -
      2 * (1 + Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) - 4 * ε ^ 2 * π ^ 2 = 0 := by
    linear_combination hsq
  field_simp [hε]
  have hcomm : 1 + ε ^ 2 * 4 * π ^ 2 = 1 + 4 * ε ^ 2 * π ^ 2 := by ring
  rw [hcomm]
  linear_combination hmul

/-- Characteristic quadratic equation $\varepsilon r_2^2 - r_2 - \varepsilon \pi^2 = 0$. -/
theorem erikssonJohnson_characteristic_eq_minus {ε : ℝ} (hε : ε ≠ 0) :
    ε * (erikssonJohnsonRootMinus ε) ^ 2 - erikssonJohnsonRootMinus ε - ε * π ^ 2 = 0 := by
  rw [erikssonJohnsonRootMinus_def]
  have hsq : Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2) ^ 2 = 1 + 4 * ε ^ 2 * π ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hmul : (1 - Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) ^ 2 -
      2 * (1 - Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2)) - 4 * ε ^ 2 * π ^ 2 = 0 := by
    linear_combination hsq
  field_simp [hε]
  have hcomm : 1 + ε ^ 2 * 4 * π ^ 2 = 1 + 4 * ε ^ 2 * π ^ 2 := by ring
  rw [hcomm]
  linear_combination hmul

/-- Longitudinal profile of the Eriksson–Johnson exact solution:
$\psi_\varepsilon(t) = \frac{\exp(r_1 (t - 1)) - \exp(r_2 (t - 1))}{\exp(-r_1) - \exp(-r_2)}$. -/
def erikssonJohnsonProfile (ε t : ℝ) : ℝ :=
  (Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
      Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
    (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε))

/-- Definitional expansion of `erikssonJohnsonProfile`. -/
theorem erikssonJohnsonProfile_def (ε t : ℝ) :
    erikssonJohnsonProfile ε t =
      (Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
        (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε)) := rfl

/-- Exact analytical solution of the Eriksson–Johnson model problem (`Section 2.1.2`):
$u(x_0, x_1) = \psi_\varepsilon(x_0) \sin(\pi x_1)$. -/
def erikssonJohnsonExact (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  erikssonJohnsonProfile ε (x 0) * Real.sin (π * x 1)

/-- Definitional expansion of `erikssonJohnsonExact`. -/
theorem erikssonJohnsonExact_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erikssonJohnsonExact ε x = erikssonJohnsonProfile ε (x 0) * Real.sin (π * x 1) := rfl

private theorem contDiff_erikssonJohnsonProfile (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (erikssonJohnsonProfile ε) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
    (Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
        Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
      (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε)))
  fun_prop

/-- Smoothness (`C^∞`) of `erikssonJohnsonExact ε` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_erikssonJohnsonExact (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (erikssonJohnsonExact ε) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.sin (π * y)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_erikssonJohnsonProfile ε).comp h0).mul (hsin.comp h1)

private theorem hasDerivAt_erikssonJohnsonProfile (ε t : ℝ) :
    HasDerivAt (erikssonJohnsonProfile ε)
      ((erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
        (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε))) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ Real.exp (erikssonJohnsonRootPlus ε * (s - 1)))
      (Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) * erikssonJohnsonRootPlus ε) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ erikssonJohnsonRootPlus ε * (s - 1))
        (erikssonJohnsonRootPlus ε) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (erikssonJohnsonRootPlus ε)
    exact hlin.exp
  have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (erikssonJohnsonRootMinus ε * (s - 1)))
      (Real.exp (erikssonJohnsonRootMinus ε * (t - 1)) * erikssonJohnsonRootMinus ε) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ erikssonJohnsonRootMinus ε * (s - 1))
        (erikssonJohnsonRootMinus ε) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (erikssonJohnsonRootMinus ε)
    exact hlin.exp
  have hq := (ha.sub hb).div_const
    (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε))
  refine hq.congr_deriv ?_
  ring

private theorem hasDerivAt_erikssonJohnsonProfile_deriv (ε t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (s - 1)) -
            erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (s - 1))) /
          (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε)))
      ((erikssonJohnsonRootPlus ε ^ 2 * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          erikssonJohnsonRootMinus ε ^ 2 * Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
        (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε))) t := by
  have ha : HasDerivAt
      (fun s : ℝ ↦ erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (s - 1)))
      (erikssonJohnsonRootPlus ε *
        (Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) * erikssonJohnsonRootPlus ε)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ erikssonJohnsonRootPlus ε * (s - 1))
        (erikssonJohnsonRootPlus ε) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (erikssonJohnsonRootPlus ε)
    exact hlin.exp.const_mul _
  have hb : HasDerivAt
      (fun s : ℝ ↦ erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (s - 1)))
      (erikssonJohnsonRootMinus ε *
        (Real.exp (erikssonJohnsonRootMinus ε * (t - 1)) * erikssonJohnsonRootMinus ε)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ erikssonJohnsonRootMinus ε * (s - 1))
        (erikssonJohnsonRootMinus ε) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (erikssonJohnsonRootMinus ε)
    exact hlin.exp.const_mul _
  have hq := (ha.sub hb).div_const
    (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε))
  refine hq.congr_deriv ?_
  ring

private theorem erikssonJohnsonProfile_ode {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    deriv (erikssonJohnsonProfile ε) t -
        ε * deriv (deriv (erikssonJohnsonProfile ε)) t =
      -(ε * π ^ 2) * erikssonJohnsonProfile ε t := by
  have hd_fun : deriv (erikssonJohnsonProfile ε) =
      fun s : ℝ ↦
        (erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (s - 1)) -
            erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (s - 1))) /
          (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε)) :=
    funext fun s ↦ (hasDerivAt_erikssonJohnsonProfile ε s).deriv
  have h1 : deriv (erikssonJohnsonProfile ε) t =
      (erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
        (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε)) :=
    congrFun hd_fun t
  have h2 : deriv (deriv (erikssonJohnsonProfile ε)) t =
      (erikssonJohnsonRootPlus ε ^ 2 * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          erikssonJohnsonRootMinus ε ^ 2 * Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) /
        (Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε)) := by
    rw [hd_fun]; exact (hasDerivAt_erikssonJohnsonProfile_deriv ε t).deriv
  rw [h1, h2, erikssonJohnsonProfile_def]
  have hc1 := erikssonJohnson_characteristic_eq_plus hε
  have hc2 := erikssonJohnson_characteristic_eq_minus hε
  have hnum :
      (erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) -
        ε * (erikssonJohnsonRootPlus ε ^ 2 * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          erikssonJohnsonRootMinus ε ^ 2 * Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) =
      -(ε * π ^ 2) *
        (Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
          Real.exp (erikssonJohnsonRootMinus ε * (t - 1))) := by
    linear_combination
      -(Real.exp (erikssonJohnsonRootPlus ε * (t - 1))) * hc1 +
        Real.exp (erikssonJohnsonRootMinus ε * (t - 1)) * hc2
  rw [show ∀ a b c : ℝ, a / c - ε * (b / c) = (a - ε * b) / c from fun _ _ _ ↦ by ring,
    hnum, mul_div_assoc]

private theorem sin_pi_mul_second_deriv (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.sin (π * s))) t = -(π ^ 2 * Real.sin (π * t)) := by
  have hd1 : deriv (fun s : ℝ ↦ Real.sin (π * s)) = fun s : ℝ ↦ π * Real.cos (π * s) := by
    ext s
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (π * y)) (Real.cos (π * s) * π) s := by
      simpa using ((hasDerivAt_id s).const_mul π).sin
    rw [hs.deriv]; ring
  rw [hd1]
  have hd2 : HasDerivAt (fun s : ℝ ↦ π * Real.cos (π * s)) (π * (-Real.sin (π * t) * π)) t := by
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cos (π * y)) (-Real.sin (π * t) * π) t := by
      simpa using ((hasDerivAt_id t).const_mul π).cos
    exact hc.const_mul π
  rw [hd2.deriv]
  ring

/-- **Eriksson–Johnson PDE theorem**: for every `ε ≠ 0` and every `x : EuclideanSpace ℝ (Fin 2)`,
`erikssonJohnsonExact ε` satisfies the homogeneous advection–diffusion equation
$(\partial_0 - \varepsilon \Delta) u(x) = 0$ with convection $\beta = (1, 0)$. -/
theorem advectionDiffusionOp_erikssonJohnsonExact {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    advectionDiffusionOp ε (WithLp.toLp 2 ![1, 0]) (erikssonJohnsonExact ε) x = 0 := by
  have hsin_cd : ContDiff ℝ 2 (fun s : ℝ ↦ Real.sin (π * s)) :=
    ((Real.contDiff_sin (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id)).of_le (by simp)
  have heq : erikssonJohnsonExact ε = fun y ↦ erikssonJohnsonProfile ε (y 0) * Real.sin (π * y 1) :=
    rfl
  rw [heq, advectionDiffusionOp_separable ((contDiff_erikssonJohnsonProfile ε).of_le (by simp))
    hsin_cd x]
  have hb0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
  have hb1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [hb0, hb1, one_mul, zero_mul, zero_sub, erikssonJohnsonProfile_ode hε,
    sin_pi_mul_second_deriv]
  ring

/-- Inflow boundary value of `erikssonJohnsonExact` at `x 0 = 0` for `ε > 0`:
`erikssonJohnsonExact ε x = Real.sin (π * x 1)`. -/
theorem erikssonJohnsonExact_frontier_x_zero {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    erikssonJohnsonExact ε x = Real.sin (π * x 1) := by
  have hlt : -erikssonJohnsonRootPlus ε < -erikssonJohnsonRootMinus ε :=
    neg_lt_neg (erikssonJohnsonRootMinus_lt_rootPlus hε)
  have hne : Real.exp (-erikssonJohnsonRootPlus ε) - Real.exp (-erikssonJohnsonRootMinus ε) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne
  rw [erikssonJohnsonExact_def, erikssonJohnsonProfile_def, hx]
  have h01 : erikssonJohnsonRootPlus ε * (0 - 1) = -erikssonJohnsonRootPlus ε := by ring
  have h02 : erikssonJohnsonRootMinus ε * (0 - 1) = -erikssonJohnsonRootMinus ε := by ring
  rw [h01, h02, div_self hne, one_mul]

/-- Outflow boundary value of `erikssonJohnsonExact` at `x 0 = 1`:
`erikssonJohnsonExact ε x = 0`. -/
@[simp, grind =]
theorem erikssonJohnsonExact_frontier_x_one (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 1) :
    erikssonJohnsonExact ε x = 0 := by
  simp [erikssonJohnsonExact_def, erikssonJohnsonProfile_def, hx]

/-- Bottom boundary value of `erikssonJohnsonExact` at `x 1 = 0`: `erikssonJohnsonExact ε x = 0`. -/
@[simp, grind =]
theorem erikssonJohnsonExact_frontier_y_zero (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    erikssonJohnsonExact ε x = 0 := by
  simp [erikssonJohnsonExact_def, hx]

/-- Top boundary value of `erikssonJohnsonExact` at `x 1 = 1`: `erikssonJohnsonExact ε x = 0`. -/
@[simp, grind =]
theorem erikssonJohnsonExact_frontier_y_one (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 1) :
    erikssonJohnsonExact ε x = 0 := by
  simp [erikssonJohnsonExact_def, hx]

/-- Strict positivity of `erikssonJohnsonExact ε` on the open unit square `(0, 1)^2` for `ε > 0`.
-/
theorem erikssonJohnsonExact_pos_of_mem_unitSquareOpen {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareOpen) :
    0 < erikssonJohnsonExact ε x := by
  rw [mem_unitSquareOpen_iff] at hx
  have hlt : erikssonJohnsonRootMinus ε < erikssonJohnsonRootPlus ε :=
    erikssonJohnsonRootMinus_lt_rootPlus hε
  have hden : Real.exp (-erikssonJohnsonRootPlus ε) -
      Real.exp (-erikssonJohnsonRootMinus ε) < 0 :=
    sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hlt))
  have hxm1 : x 0 - 1 < 0 := sub_neg.mpr hx.1.2
  have hnum : Real.exp (erikssonJohnsonRootPlus ε * (x 0 - 1)) -
      Real.exp (erikssonJohnsonRootMinus ε * (x 0 - 1)) < 0 :=
    sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hlt hxm1))
  have hprof : 0 < erikssonJohnsonProfile ε (x 0) := by
    rw [erikssonJohnsonProfile_def]
    exact div_pos_of_neg_of_neg hnum hden
  have hsin : 0 < Real.sin (π * x 1) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.2.1)
      (mul_lt_of_lt_one_right Real.pi_pos hx.2.2)
  rw [erikssonJohnsonExact_def]
  exact mul_pos hprof hsin

/-- Strict monotonicity (decreasing) of `erikssonJohnsonProfile ε` everywhere on `ℝ` for `ε > 0`:
`deriv (erikssonJohnsonProfile ε) t < 0`. -/
theorem erikssonJohnsonProfile_deriv_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (erikssonJohnsonProfile ε) t < 0 := by
  rw [(hasDerivAt_erikssonJohnsonProfile ε t).deriv]
  have hsq : 1 < Real.sqrt (1 + 4 * ε ^ 2 * π ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hpos : 0 < 4 * ε ^ 2 * π ^ 2 := by positivity
    linarith
  have hr1_pos : 0 < erikssonJohnsonRootPlus ε := by
    rw [erikssonJohnsonRootPlus_def]
    exact div_pos (by linarith) (by positivity)
  have hr2_neg : erikssonJohnsonRootMinus ε < 0 := by
    rw [erikssonJohnsonRootMinus_def]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hnum_pos : 0 < erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) -
      erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (t - 1)) := by
    have h1 : 0 < erikssonJohnsonRootPlus ε * Real.exp (erikssonJohnsonRootPlus ε * (t - 1)) :=
      mul_pos hr1_pos (Real.exp_pos _)
    have h2 : erikssonJohnsonRootMinus ε * Real.exp (erikssonJohnsonRootMinus ε * (t - 1)) < 0 :=
      mul_neg_of_neg_of_pos hr2_neg (Real.exp_pos _)
    linarith
  have hden_neg : Real.exp (-erikssonJohnsonRootPlus ε) -
      Real.exp (-erikssonJohnsonRootMinus ε) < 0 :=
    sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (erikssonJohnsonRootMinus_lt_rootPlus hε)))
  exact div_neg_of_pos_of_neg hnum_pos hden_neg

private lemma erikssonJohnsonRootPlus_hundredth_gt :
    (100 : ℝ) < erikssonJohnsonRootPlus (1 / 100) := by
  rw [erikssonJohnsonRootPlus_def]
  have hsq : 1 < Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hp : 0 < 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2 := by positivity
    linarith
  linarith [show (1 + Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2)) / (2 * (1 / 100 : ℝ)) =
    50 * (1 + Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2)) by ring]

private lemma erikssonJohnsonRootMinus_hundredth_gt :
    -(11 / 100 : ℝ) < erikssonJohnsonRootMinus (1 / 100) := by
  rw [erikssonJohnsonRootMinus_def]
  have hpi_lt : π < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hpi_sq : π ^ 2 < 10.24 := by nlinarith [Real.pi_pos]
  have hsq_lt : Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2) < 1 + 11 / 5000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  linarith [show (1 - Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2)) / (2 * (1 / 100 : ℝ)) =
    50 * (1 - Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2)) by ring]

private lemma erikssonJohnsonProfile_hundredth_nonneg {t : ℝ} (ht : t ≤ 1) :
    0 ≤ erikssonJohnsonProfile (1 / 100) t := by
  have hlt : erikssonJohnsonRootMinus (1 / 100) < erikssonJohnsonRootPlus (1 / 100) :=
    erikssonJohnsonRootMinus_lt_rootPlus (by norm_num)
  have hden : Real.exp (-erikssonJohnsonRootPlus (1 / 100)) -
      Real.exp (-erikssonJohnsonRootMinus (1 / 100)) < 0 :=
    sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hlt))
  have hnum : Real.exp (erikssonJohnsonRootPlus (1 / 100) * (t - 1)) -
      Real.exp (erikssonJohnsonRootMinus (1 / 100) * (t - 1)) ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlt.le (sub_nonpos.mpr ht)))
  rw [erikssonJohnsonProfile_def]
  exact div_nonneg_of_nonpos hnum hden.le

private lemma erikssonJohnsonProfile_hundredth_gt_nine_tenths {t : ℝ} (ht : t ∈ Set.Icc 0 (3 / 4)) :
    (9 / 10 : ℝ) < erikssonJohnsonProfile (1 / 100) t := by
  have hlt : erikssonJohnsonRootMinus (1 / 100) < erikssonJohnsonRootPlus (1 / 100) :=
    erikssonJohnsonRootMinus_lt_rootPlus (by norm_num)
  have hr1 := erikssonJohnsonRootPlus_hundredth_gt
  have hr2 := erikssonJohnsonRootMinus_hundredth_gt
  have hr2_neg : erikssonJohnsonRootMinus (1 / 100) < 0 := by
    rw [erikssonJohnsonRootMinus_def]
    have hsq : 1 < Real.sqrt (1 + 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      have hp : 0 < 4 * (1 / 100 : ℝ) ^ 2 * π ^ 2 := by positivity
      linarith
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have he_m25 : Real.exp (-25 : ℝ) < 1 / 1000 := by
    have h1 : Real.exp (-1 : ℝ) < 0.3678794412 := Real.exp_neg_one_lt_d9
    have h25 : Real.exp (-25 : ℝ) = (Real.exp (-1 : ℝ)) ^ 25 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp (-1 : ℝ)) ^ 25 < (1 / 2 : ℝ) ^ 25 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos _).le (by decide)
    linarith [show (1 / 2 : ℝ) ^ 25 < 1 / 1000 by norm_num]
  have hexp_r1_t : Real.exp (erikssonJohnsonRootPlus (1 / 100) * (t - 1)) < 1 / 1000 := by
    have hle : erikssonJohnsonRootPlus (1 / 100) * (t - 1) ≤ -25 := by
      nlinarith [ht.2]
    exact (Real.exp_le_exp.mpr hle).trans_lt he_m25
  have hden_neg : Real.exp (-erikssonJohnsonRootPlus (1 / 100)) -
      Real.exp (-erikssonJohnsonRootMinus (1 / 100)) < 0 :=
    sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hlt))
  have hratio_ge : (367 / 400 : ℝ) ≤
      Real.exp (erikssonJohnsonRootMinus (1 / 100) * (t - 1)) /
        Real.exp (-erikssonJohnsonRootMinus (1 / 100)) := by
    have h1 : (367 / 400 : ℝ) ≤ Real.exp (-33 / 400 : ℝ) := by
      have := Real.add_one_le_exp (-33 / 400 : ℝ)
      linarith
    have h2 : Real.exp (-33 / 400 : ℝ) ≤
        Real.exp (erikssonJohnsonRootMinus (1 / 100) * (t - 1) -
          (-erikssonJohnsonRootMinus (1 / 100))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : erikssonJohnsonRootMinus (1 / 100) * (t - 1) -
          (-erikssonJohnsonRootMinus (1 / 100)) = erikssonJohnsonRootMinus (1 / 100) * t := by ring
      rw [hmul]
      nlinarith [ht.1, ht.2]
    rw [← Real.exp_sub]
    exact h1.trans h2
  have hexp_r2_m1_ge : (1 : ℝ) ≤ Real.exp (-erikssonJohnsonRootMinus (1 / 100)) :=
    Real.one_le_exp (by linarith)
  have h1_pos : 0 < Real.exp (-erikssonJohnsonRootMinus (1 / 100)) := Real.exp_pos _
  have hmul_r2 : (367 / 400 : ℝ) * Real.exp (-erikssonJohnsonRootMinus (1 / 100)) ≤
      Real.exp (erikssonJohnsonRootMinus (1 / 100) * (t - 1)) := by
    exact (le_div_iff₀ h1_pos).mp hratio_ge
  have hexp_r1_pos : 0 < Real.exp (-erikssonJohnsonRootPlus (1 / 100)) := Real.exp_pos _
  have hnum_lt :
      Real.exp (erikssonJohnsonRootPlus (1 / 100) * (t - 1)) -
        Real.exp (erikssonJohnsonRootMinus (1 / 100) * (t - 1)) <
      (9 / 10 : ℝ) *
        (Real.exp (-erikssonJohnsonRootPlus (1 / 100)) -
          Real.exp (-erikssonJohnsonRootMinus (1 / 100))) := by
    linarith [hexp_r1_t, hmul_r2, hexp_r2_m1_ge, hexp_r1_pos]
  rw [erikssonJohnsonProfile_def]
  exact (lt_div_iff_of_neg hden_neg).mpr hnum_lt

/-- Integral lower bound `(1 / 2 : ℝ) < ∫ t in (0 : ℝ)..1, erikssonJohnsonProfile (1 / 100) t`
showing that the Eriksson–Johnson profile remains near `1` across the interior before its
outflow boundary layer at `x = 1`. -/
theorem erikssonJohnsonProfile_int_gt_half_at_hundredth :
    (1 / 2 : ℝ) < ∫ t in (0 : ℝ)..1, erikssonJohnsonProfile (1 / 100) t := by
  have hcont : Continuous (erikssonJohnsonProfile (1 / 100)) :=
    (contDiff_erikssonJohnsonProfile (1 / 100)).continuous
  have hint0a : IntervalIntegrable (erikssonJohnsonProfile (1 / 100)) volume 0 (3 / 4) :=
    hcont.intervalIntegrable 0 (3 / 4)
  have hinta1 : IntervalIntegrable (erikssonJohnsonProfile (1 / 100)) volume (3 / 4) 1 :=
    hcont.intervalIntegrable (3 / 4) 1
  have hsplit : (∫ t in (0 : ℝ)..(3 / 4), erikssonJohnsonProfile (1 / 100) t) +
      (∫ t in (3 / 4 : ℝ)..1, erikssonJohnsonProfile (1 / 100) t) =
      ∫ t in (0 : ℝ)..1, erikssonJohnsonProfile (1 / 100) t :=
    intervalIntegral.integral_add_adjacent_intervals hint0a hinta1
  have h1 : (27 / 40 : ℝ) ≤ ∫ t in (0 : ℝ)..(3 / 4), erikssonJohnsonProfile (1 / 100) t := by
    have hconst : (∫ _ in (0 : ℝ)..(3 / 4), (9 / 10 : ℝ)) = 27 / 40 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (continuousOn_const.intervalIntegrable) hint0a fun t ht ↦
      (erikssonJohnsonProfile_hundredth_gt_nine_tenths ht).le
  have h2 : (0 : ℝ) ≤ ∫ t in (3 / 4 : ℝ)..1, erikssonJohnsonProfile (1 / 100) t := by
    have h0 := intervalIntegral.integral_mono_on (a := (3 / 4 : ℝ)) (b := 1) (by norm_num)
      (continuousOn_const.intervalIntegrable) hinta1
      fun t ht ↦ erikssonJohnsonProfile_hundredth_nonneg ht.2
    simpa only [intervalIntegral.integral_zero] using h0
  linarith

end ErikssonJohnson

/-! ### 2. Printed Cox–de Boor Formula and Paper Knot Vectors -/

section BSplinesAndKnots

/-- Literally printed Cox–de Boor formula in Eq. (13) (Section 2.3.1), using the
closed interval `ξ i ≤ x ∧ x ≤ ξ (i + 1)` at degree `0` and `ξ (i + (p + 1) + 1) - ξ i`
(`ξ (i + p + 2) - ξ i`) in the second denominator at degree `p + 1` (guarded to `0` when a
denominator vanishes). -/
def bsplinePrinted (ξ : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if ξ i ≤ x ∧ x ≤ ξ (i + 1) then 1 else 0
  | p + 1, i, x =>
      (if ξ (i + p + 1) = ξ i then 0
        else ((x - ξ i) / (ξ (i + p + 1) - ξ i)) * bsplinePrinted ξ p i x) +
      (if ξ (i + p + 2) = ξ i then 0
        else ((ξ (i + p + 2) - x) / (ξ (i + p + 2) - ξ i)) * bsplinePrinted ξ p (i + 1) x)

/-- Definitional expansion of `bsplinePrinted`. -/
theorem bsplinePrinted_def (ξ : ℕ → ℝ) :
    bsplinePrinted ξ =
      Nat.rec (fun i x ↦ if ξ i ≤ x ∧ x ≤ ξ (i + 1) then 1 else 0)
        (fun p ih i x ↦
          (if ξ (i + p + 1) = ξ i then 0
            else ((x - ξ i) / (ξ (i + p + 1) - ξ i)) * ih i x) +
          (if ξ (i + p + 2) = ξ i then 0
            else ((ξ (i + p + 2) - x) / (ξ (i + p + 2) - ξ i)) * ih (i + 1) x)) := by
  funext p i x
  induction p generalizing i with
  | zero => rfl
  | succ p ih => simp only [bsplinePrinted, ih]

/-- Pointwise evaluation of `bsplinePrinted` at degree `0`. -/
@[simp, grind =]
theorem bsplinePrinted_zero_apply (ξ : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    bsplinePrinted ξ 0 i x = if ξ i ≤ x ∧ x ≤ ξ (i + 1) then 1 else 0 := rfl

/-- Pointwise evaluation of `bsplinePrinted` at degree `p + 1`. -/
theorem bsplinePrinted_succ_apply (ξ : ℕ → ℝ) (p i : ℕ) (x : ℝ) :
    bsplinePrinted ξ (p + 1) i x =
      (if ξ (i + p + 1) = ξ i then 0
        else ((x - ξ i) / (ξ (i + p + 1) - ξ i)) * bsplinePrinted ξ p i x) +
      (if ξ (i + p + 2) = ξ i then 0
        else ((ξ (i + p + 2) - x) / (ξ (i + p + 2) - ξ i)) * bsplinePrinted ξ p (i + 1) x) :=
  rfl

/-- Counterexample showing that the printed degree-`0` closed-interval condition `ξ i ≤ x ≤ ξ (i+1)`
fails the partition of unity at interior knots (`∑ i < 3, bsplinePrinted ξ 0 i 1 = 2 ≠ 1`). -/
theorem bsplinePrinted_zero_not_partition :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ∑ i ∈ Finset.range 3, bsplinePrinted ξ 0 i 1 = 2 := by
  intro ξ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bsplinePrinted_zero_apply, ξ]
  norm_num

/-- Counterexample showing that the printed degree-`1` Cox–de Boor formula `bsplinePrinted` fails
the partition of unity for every truncation `m + 2` at `x = 3 / 2` on `ξ j = j`. -/
theorem bsplinePrinted_one_not_partition (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), bsplinePrinted (fun j : ℕ ↦ (j : ℝ)) 1 i (3 / 2) = 3 / 4 := by
  let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
  have hterm : ∀ i : ℕ, 2 ≤ i → bsplinePrinted ξ 1 i (3 / 2) = 0 := fun i hi ↦ by
    rw [bsplinePrinted_succ_apply]
    have h0 : bsplinePrinted ξ 0 i (3 / 2) = 0 := by
      rw [bsplinePrinted_zero_apply, ite_eq_right_iff]
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      intro h; linarith [h.1]
    have h1 : bsplinePrinted ξ 0 (i + 1) (3 / 2) = 0 := by
      rw [bsplinePrinted_zero_apply, ite_eq_right_iff]
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      intro h; simp only [ξ, Nat.cast_add, Nat.cast_one] at h; linarith [h.1]
    simp [h0, h1]
  have hsplit : ∑ i ∈ Finset.range (m + 2), bsplinePrinted ξ 1 i (3 / 2) =
      ∑ i ∈ Finset.range 2, bsplinePrinted ξ 1 i (3 / 2) := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_range_succ, ih,
        hterm (k + 2) (by omega), add_zero]
  have hb0 : bsplinePrinted ξ 1 0 (3 / 2) = 1 / 4 := by
    rw [bsplinePrinted_succ_apply]
    have h00 : bsplinePrinted ξ 0 0 (3 / 2) = 0 := by
      rw [bsplinePrinted_zero_apply, ite_eq_right_iff]
      intro h; simp only [ξ] at h; linarith [h.2]
    have h01 : bsplinePrinted ξ 0 1 (3 / 2) = 1 := by
      rw [bsplinePrinted_zero_apply, ite_eq_left_iff]
      intro h; simp only [ξ] at h; exfalso; apply h; constructor <;> norm_num
    rw [h00, h01]
    simp only [ξ]
    norm_num [show (2 : ℝ) ≠ 0 by norm_num]
  have hb1 : bsplinePrinted ξ 1 1 (3 / 2) = 1 / 2 := by
    rw [bsplinePrinted_succ_apply]
    have h01 : bsplinePrinted ξ 0 1 (3 / 2) = 1 := by
      rw [bsplinePrinted_zero_apply, ite_eq_left_iff]
      intro h; simp only [ξ] at h; exfalso; apply h; constructor <;> norm_num
    have h02 : bsplinePrinted ξ 0 2 (3 / 2) = 0 := by
      rw [bsplinePrinted_zero_apply, ite_eq_right_iff]
      intro h; simp only [ξ] at h; linarith [h.1]
    rw [h01, h02]
    simp only [ξ]
    norm_num [show (2 : ℝ) ≠ 1 by norm_num]
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1]
  norm_num

/-- Manually adapted 26-element geometrically graded quadratic $C^1$ clamped knot vector on `[0, 1]`
(Section 2.3.1, `knot_x = [0 0 0 1 2 ... 25 26 26 26]`,
`points_x = [0, 1 - 2^{-1}, 1 - 2^{-2}, ..., 1 - 2^{-25}, 1]`). -/
def adapted26Knot (j : ℕ) : ℝ :=
  if j ≤ 2 then 0
  else if 28 ≤ j then 1
  else 1 - (1 / 2 : ℝ) ^ (j - 2)

/-- Definitional expansion of `adapted26Knot`. -/
theorem adapted26Knot_def (j : ℕ) :
    adapted26Knot j =
      if j ≤ 2 then 0
      else if 28 ≤ j then 1
      else 1 - (1 / 2 : ℝ) ^ (j - 2) := rfl

/-- Monotonicity of `adapted26Knot`. -/
theorem monotone_adapted26Knot : Monotone adapted26Knot := by
  intro i j hij
  simp only [adapted26Knot_def]
  split_ifs with hi1 hj1 hj2 hi2 hj2
  · exact le_rfl
  · exact zero_le_one
  · have hpow : (1 / 2 : ℝ) ^ (j - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · omega
  · exact le_rfl
  · omega
  · omega
  · have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i - 2) := by positivity
    linarith
  · have hpow : (1 / 2 : ℝ) ^ (j - 2) ≤ (1 / 2 : ℝ) ^ (i - 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hij 2)
    linarith

/-- Clamped partition of unity on `[0, 1]` for the 28 quadratic B-spline basis functions defined by
`adapted26Knot`. -/
theorem sum_clampedBasis_adapted26Knot_eq_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ Finset.range 28, BSpline.clampedBasis adapted26Knot 2 27 i x = 1 := by
  have hk2 : adapted26Knot 2 = 0 := by simp [adapted26Knot_def]
  have hk28 : adapted26Knot 28 = 1 := by simp [adapted26Knot_def]
  refine BSpline.sum_clampedBasis_eq_one monotone_adapted26Knot (by decide) ?_ ?_
  · rw [hk2, hk28]; exact zero_lt_one
  · rw [hk2, hk28]; exact hx

/-- Uniform 10-element quadratic $C^1$ clamped knot vector on `[0, 1]`
(`knot_x = [0 0 0 1 2 3 4 5 6 7 8 9 10 10 10]`, `points_x = [0, 0.1, ..., 1]`). -/
def uniform10Knot (j : ℕ) : ℝ :=
  if j ≤ 2 then 0
  else if 12 ≤ j then 1
  else ((j - 2 : ℕ) : ℝ) / 10

/-- Definitional expansion of `uniform10Knot`. -/
theorem uniform10Knot_def (j : ℕ) :
    uniform10Knot j =
      if j ≤ 2 then 0
      else if 12 ≤ j then 1
      else ((j - 2 : ℕ) : ℝ) / 10 := rfl

/-- `uniform10Knot` coincides with `BSpline.clampedUniformKnot 11 2 0 1`. -/
theorem uniform10Knot_eq_clampedUniformKnot :
    uniform10Knot = BSpline.clampedUniformKnot 11 2 0 1 := by
  ext j
  rw [uniform10Knot_def, BSpline.clampedUniformKnot_def]
  simp only [show 11 + 1 = 12 by decide, show 11 - 2 + 1 = 10 by decide, zero_add, sub_zero,
    mul_one, Nat.cast_ofNat]

/-- Uniform 4-element quadratic $C^1$ clamped knot vector on `[0, 1]`
(`knot_y = [0 0 0 1 2 3 4 4 4]`, `points_y = [0, 0.25, 0.5, 0.75, 1]`). -/
def uniform4Knot (j : ℕ) : ℝ :=
  if j ≤ 2 then 0
  else if 6 ≤ j then 1
  else ((j - 2 : ℕ) : ℝ) / 4

/-- Definitional expansion of `uniform4Knot`. -/
theorem uniform4Knot_def (j : ℕ) :
    uniform4Knot j =
      if j ≤ 2 then 0
      else if 6 ≤ j then 1
      else ((j - 2 : ℕ) : ℝ) / 4 := rfl

/-- `uniform4Knot` coincides with `BSpline.clampedUniformKnot 5 2 0 1`. -/
theorem uniform4Knot_eq_clampedUniformKnot :
    uniform4Knot = BSpline.clampedUniformKnot 5 2 0 1 := by
  ext j
  rw [uniform4Knot_def, BSpline.clampedUniformKnot_def]
  simp only [show 5 + 1 = 6 by decide, show 5 - 2 + 1 = 4 by decide, zero_add, sub_zero,
    mul_one, Nat.cast_ofNat]

end BSplinesAndKnots

end Papers.arxiv_2411_15565

end
