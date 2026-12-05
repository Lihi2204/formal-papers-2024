module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hyperbolic Heintze–Karcher Rigidity and Solution Classification for $p \ge -1$

Planar hyperbolic Heintze–Karcher inequality and geodesic-ball equality rigidity on smooth
uniformly $h$-convex domains (`Hyperboloid.IsPlanarHoroSupportFun` and
`Hyperboloid.planarHoroBody`), the integration-by-parts constancy theorem for the isotropic
$q$-weighted horospherical $p$-Minkowski ODE when $p \ge -1$, $q \le 1$ with
$(p, q) \ne (-1, 1)$, and the complete solution classification of the unweighted horospherical
$p$-Minkowski ODE for $p \ge -1$ (including concrete counterexamples and the repaired
geodesic-ball parameter formula at $p = -1$) for `arXiv:2405.04301v1` under standard Lean axioms.

## Main declarations

* `sqrt_lorentzForm_deriv_planarHoroCurveVec_eq`, `hk_arclength_integral_eq_geom`,
  `hk_geom_integral_eq_analytic`, `lemma_hk_geom`, `lemma_hk_analytic`, `lemma_hk`:
  Lorentzian arc-length density along the boundary curve, equivalence of geometric and analytic
  Heintze–Karcher integrals, nonnegativity, and closed geodesic-ball / support-profile rigidity.
* `hasDerivAt_planarHoroRadCosh`, `weighted_hk_ibp_identity`, `theorem_1_3_i`:
  radial-cosh derivative identity, periodic integration-by-parts identity for the weighted
  Heintze–Karcher functional, and constancy of solutions to the $q$-weighted horospherical
  $p$-Minkowski ODE for $p \ge -1$, $q \le 1$ with $-1 < p \lor q < 1$.
* `isHoroMinkowskiSol_eq_const_of_neg_one_lt`, `theorem_1_1_one`, `theorem_1_1_two`,
  `theorem_1_1_three`: unweighted constancy for $p > -1$ and exact solution-count classifications
  for $p > 1$, $p = 1$, and $-1 < p < 1$.
* `not_isHoroMinkowskiSol_eq_1_3_of_ne_zero`, `eq_1_3_counterexample_admissible_not_sol`,
  `eq_1_3_counterexample_neg_at_pi`, `isHoroMinkowskiSol_neg_one_iff`,
  `theorem_1_1_four_repaired`, `infinite_isHoroMinkowskiSol_neg_one`: statement discrepancy
  counterexamples for $p = -1$, sharp repaired classification of all $p = -1$ solutions, and
  infinitude of the $p = -1$ solution set.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`):
  - Lemma 6.1 (`\label{Lem-HK}`, Eqs. (6.2)–(6.3), lines 749–759): `lemma_hk_geom`,
    `lemma_hk_analytic`, `lemma_hk`.
  - Theorem 1.3(i) (`\label{Thm1.3}`, lines 278–288, proof in Section 6.1 lines 761–770):
    `hasDerivAt_planarHoroRadCosh`, `weighted_hk_ibp_identity`, `theorem_1_3_i`.
  - Theorem 1.1(1)–(4) (`\label{Thm1.1}`, Eqs. (1.2)–(1.3), lines 179–197):
    `theorem_1_1_one`, `theorem_1_1_two`, `theorem_1_1_three`,
    `not_isHoroMinkowskiSol_eq_1_3_of_ne_zero`, `eq_1_3_counterexample_admissible_not_sol`,
    `eq_1_3_counterexample_neg_at_pi`, `isHoroMinkowskiSol_neg_one_iff`,
    `theorem_1_1_four_repaired`, `infinite_isHoroMinkowskiSol_neg_one`.

## Formalization Notes

* **Statement discrepancy in Theorem 1.1(4), Equation (1.3)** (`main.tex` lines 191–195,
  `arXiv:2405.04301v1`): For $p = -1$ and $\gamma > 0$, the source states that solutions to
  Equation (1.1) are given by $\varphi(\theta) = \alpha \cos(\theta - \theta_0) + \beta$ with
  $\theta_0 \in \mathbb{R}$, $\alpha \in (-\sqrt{1 + 2\gamma}, \sqrt{1 + 2\gamma})$, and
  $\beta = \sqrt{1 + 2\gamma - \alpha^2}$. Since $\varphi(\theta) A[\varphi](\theta) =
  (\beta^2 - \alpha^2 - 1) / 2$ whenever $\varphi(\theta) \ne 0$, setting
  $\beta = \sqrt{1 + 2\gamma - \alpha^2}$ yields $\varphi(\theta) A[\varphi](\theta) =
  \gamma - \alpha^2 \ne \gamma$ for every $\alpha \ne 0$
  (`not_isHoroMinkowskiSol_eq_1_3_of_ne_zero`, with concrete admissible smooth uniformly
  $h$-convex witness $\gamma = 1, \alpha = 1/2, \beta = \sqrt{11/4}$ in
  `eq_1_3_counterexample_admissible_not_sol`), and even produces negative values of $\varphi$
  when $|\alpha|$ is close to $\sqrt{1 + 2\gamma}$ (e.g. $\gamma = 12, \alpha = 4$ in
  `eq_1_3_counterexample_neg_at_pi`). The repaired parameter relation is
  $\beta = \sqrt{1 + 2\gamma + \alpha^2}$ with unrestricted $\alpha, \theta_0 \in \mathbb{R}$
  (`isHoroMinkowskiSol_neg_one_iff`, `theorem_1_1_four_repaired`), matching the closed hyperbolic
  geodesic-ball support characterization in Lemma 6.1.
-/

@[expose] public section

open Hyperboloid MeasureTheory intervalIntegral Set
open scoped Topology ContDiff

namespace TauCeti
export PaperLib.Geometry.Hyperbolic (HyperboloidSpace)
namespace HyperboloidSpace
export PaperLib.Geometry.Hyperbolic.HyperboloidSpace (ofHyperboloid)
end HyperboloidSpace
end TauCeti

namespace Papers.arxiv_2405_04301

/-! ### Part 1: Planar Hyperbolic Heintze–Karcher Inequality and Geodesic-Ball Rigidity -/

/-- Along an admissible planar horospherical boundary curve, the ambient Lorentzian speed
$\sqrt{\langle X_\varphi'(\theta), X_\varphi'(\theta) \rangle_L}$ equals the horospherical
curvature operator `planarHoroCurvOp φ θ`. -/
theorem sqrt_lorentzForm_deriv_planarHoroCurveVec_eq {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) (θ : ℝ) :
    Real.sqrt (TauCeti.lorentzForm (deriv (planarHoroCurveVec φ) θ)
      (deriv (planarHoroCurveVec φ) θ)) = planarHoroCurvOp φ θ := by
  rw [lorentzForm_deriv_planarHoroCurveVec_self hφ.contDiff (hφ.pos θ).ne',
    Real.sqrt_sq (hφ.curv_pos θ).le]

/-- Equivalence between the Lorentzian arc-length boundary integral and the curvature-weighted
geometric integral for an admissible planar horospherical support function. -/
theorem hk_arclength_integral_eq_geom {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
          planarHypSupport φ θ) *
        Real.sqrt (TauCeti.lorentzForm (deriv (planarHoroCurveVec φ) θ)
          (deriv (planarHoroCurveVec φ) θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
          planarHypSupport φ θ) * planarHoroCurvOp φ θ := by
  congr 1; ext θ
  rw [sqrt_lorentzForm_deriv_planarHoroCurveVec_eq hφ θ]

/-- Equivalence between the geometric curvature integral and the analytic support-function
integral in the planar hyperbolic Heintze–Karcher inequality. -/
theorem hk_geom_integral_eq_analytic {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
          planarHypSupport φ θ) * planarHoroCurvOp φ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ := by
  congr 1; ext θ
  exact planar_heintze_karcher_integrand_eq (hφ.pos θ).ne' (hφ.curv_pos θ).ne'

/-- Geometric curvature form of the planar hyperbolic Heintze–Karcher inequality for an
admissible horospherical support function. -/
theorem lemma_hk_geom {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
        planarHypSupport φ θ) * planarHoroCurvOp φ θ :=
  planar_hyperbolic_heintze_karcher_geom hφ

/-- Analytic support-function form of the planar hyperbolic Heintze–Karcher inequality for an
admissible horospherical support function. -/
theorem lemma_hk_analytic {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ :=
  planar_hyperbolic_heintze_karcher hφ

private lemma closedBall_iff_eq_planarGeodesicBallSupport {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) :
    (∃ (c : TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) (R : ℝ),
      0 < R ∧
      planarHoroBody φ = TauCeti.HyperboloidSpace.ofHyperboloid ⁻¹' Metric.closedBall c R) ↔
    ∃ α θ₀ β : ℝ, Real.sqrt (1 + α ^ 2) < β ∧ φ = planarGeodesicBallSupport α θ₀ β := by
  rw [planarHoroBody_eq_closedBall_iff hφ]
  constructor
  · rintro ⟨α, θ₀, β, hβ, hEq⟩
    exact ⟨α, θ₀, β, hβ, funext hEq⟩
  · rintro ⟨α, θ₀, β, hβ, rfl⟩
    exact ⟨α, θ₀, β, hβ, fun _ ↦ rfl⟩

/-- Complete planar hyperbolic Heintze–Karcher inequality and equality characterization on
`planarHoroBody φ`: geometric-analytic integral equivalence, nonnegativity, and equality if and
only if the reconstructed $h$-convex body in the hyperbolic plane is a positive-radius closed
geodesic ball, equivalently
$\varphi = \mathrm{planarGeodesicBallSupport}(\alpha, \theta_0, \beta)$ with
$\sqrt{1 + \alpha^2} < \beta$. -/
theorem lemma_hk {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    TauCeti.Hyperboloid.IsHConvexBody (planarHoroBody φ) ∧
      (∀ θ, TauCeti.Hyperboloid.horoExpSupport (planarHoroBody φ)
        (ConvexBody.planarUnitVec θ) = φ θ) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
            planarHypSupport φ θ) * planarHoroCurvOp φ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ) ∧
      (0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ = 0 ↔
        ∃ (c : TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) (R : ℝ),
          0 < R ∧
          planarHoroBody φ = TauCeti.HyperboloidSpace.ofHyperboloid ⁻¹' Metric.closedBall c R) ∧
      ((∃ (c : TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) (R : ℝ),
          0 < R ∧
          planarHoroBody φ = TauCeti.HyperboloidSpace.ofHyperboloid ⁻¹' Metric.closedBall c R) ↔
        ∃ α θ₀ β : ℝ, Real.sqrt (1 + α ^ 2) < β ∧ φ = planarGeodesicBallSupport α θ₀ β) :=
  ⟨isHConvexBody_planarHoroBody hφ,
   horoExpSupport_planarHoroBody hφ,
   hk_geom_integral_eq_analytic hφ,
   lemma_hk_analytic hφ,
   planar_hyperbolic_heintze_karcher_eq_zero_iff_closedBall hφ,
   closedBall_iff_eq_planarGeodesicBallSupport hφ⟩

/-! ### Part 2: Weighted Integration-by-Parts Rigidity for $p \ge -1, q \le 1$ -/

private lemma contDiff_one_deriv_of_c2 {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (deriv φ) := by
  have hsucc : ContDiff ℝ ((1 : ℕ∞ω) + 1) φ := hc2
  exact (contDiff_succ_iff_deriv.mp hsucc).2.2

private lemma hasDerivAt_deriv_of_c2 {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) (θ : ℝ) :
    HasDerivAt (deriv φ) (deriv (deriv φ) θ) θ :=
  ((contDiff_one_deriv_of_c2 hc2).differentiable one_ne_zero θ).hasDerivAt

private lemma periodic_deriv_two_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  have hshift : deriv (fun t ↦ f (t + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) := by
    simpa using deriv_comp_add_const f (2 * Real.pi) x
  rw [← hshift, show (fun t ↦ f (t + 2 * Real.pi)) = f from funext hf]

/-- Chain-rule derivative of the hyperbolic radial cosine `planarHoroRadCosh φ` for a $C^2$
profile $\varphi$ at any angle $\theta$ where $\varphi(\theta) \ne 0$. -/
theorem hasDerivAt_planarHoroRadCosh {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ}
    (hφ : φ θ ≠ 0) :
    HasDerivAt (planarHoroRadCosh φ) (deriv φ θ / φ θ * planarHoroCurvOp φ θ) θ := by
  have h1 := (hc2.differentiable (by norm_num) θ).hasDerivAt
  have h2 := hasDerivAt_deriv_of_c2 hc2 θ
  have hterm1 : HasDerivAt (fun t ↦ (deriv φ t) ^ 2 / (2 * φ t))
      ((2 * deriv φ θ * deriv (deriv φ) θ * (2 * φ θ) -
        (deriv φ θ) ^ 2 * (2 * deriv φ θ)) / (2 * φ θ) ^ 2) θ := by
    convert (h2.pow 2).div (h1.const_mul 2) (mul_ne_zero two_ne_zero hφ) using 1
    simp
  rw [funext (planarHoroRadCosh_def φ)]
  refine (hterm1.add ((h1.add (h1.inv hφ)).div_const 2)).congr_deriv ?_
  rw [planarHoroCurvOp_def]; field_simp [hφ]; ring

private lemma hasDerivAt_deriv_div_self {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ}
    (hφ : φ θ ≠ 0) :
    HasDerivAt (fun t ↦ deriv φ t / φ t)
      ((deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) / φ θ) θ := by
  have h1 := (hc2.differentiable (by norm_num) θ).hasDerivAt
  have h2 := hasDerivAt_deriv_of_c2 hc2 θ
  refine (h2.div h1 hφ).congr_deriv ?_
  field_simp [hφ]

private lemma continuous_planarHoroCurvOp {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ)
    (hpos : ∀ θ, 0 < φ θ) : Continuous (planarHoroCurvOp φ) := by
  have hc1_d := contDiff_one_deriv_of_c2 hc2
  rw [funext (planarHoroCurvOp_def φ)]
  exact ((hc1_d.continuous_deriv le_rfl).sub
    ((hc1_d.continuous.pow 2).div (continuous_const.mul hc2.continuous)
      fun t ↦ mul_ne_zero two_ne_zero (hpos t).ne')).add
    ((hc2.continuous.sub (hc2.continuous.inv₀ fun t ↦ (hpos t).ne')).div_const 2)

private lemma continuous_planarHoroRadCosh {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ)
    (hpos : ∀ θ, 0 < φ θ) : Continuous (planarHoroRadCosh φ) := by
  have hc1_d := contDiff_one_deriv_of_c2 hc2
  rw [funext (planarHoroRadCosh_def φ)]
  exact ((hc1_d.continuous.pow 2).div (continuous_const.mul hc2.continuous)
    fun t ↦ mul_ne_zero two_ne_zero (hpos t).ne').add
    ((hc2.continuous.add (hc2.continuous.inv₀ fun t ↦ (hpos t).ne')).div_const 2)

private lemma periodic_planarHoroRadCosh {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi)) :
    Function.Periodic (planarHoroRadCosh φ) (2 * Real.pi) := fun θ ↦ by
  rw [planarHoroRadCosh_def, planarHoroRadCosh_def, hper θ, periodic_deriv_two_pi hper θ]

private lemma continuous_ibp_base {p : ℝ} {φ : ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 φ) (hpos : ∀ θ, 0 < φ θ) :
    Continuous (fun θ ↦ (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1)) :=
  ((contDiff_one_deriv_of_c2 hc2).continuous.pow 2).mul
    (hc2.continuous.rpow_const fun θ ↦ Or.inl (hpos θ).ne')

/-- Periodic integration-by-parts identity for a $2\pi$-periodic $C^2$ strictly positive profile
$\varphi$: integrating $(\varphi' / \varphi)' \varphi^{1+p} (\cosh r)^{1-q}$ over $[0, 2\pi]$
yields two signed quadratic integrals in $\varphi'$. -/
theorem weighted_hk_ibp_identity {p q : ℝ} {φ : ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 φ) (hper : Function.Periodic φ (2 * Real.pi)) (hpos : ∀ θ, 0 < φ θ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t ↦ deriv φ t / φ t) θ *
          ((φ θ) ^ (1 + p) * (planarHoroRadCosh φ θ) ^ (1 - q)) =
      -(1 + p) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (1 - q)) -
        (1 - q) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (-q) *
            planarHoroCurvOp φ θ := by
  have hc1_d := contDiff_one_deriv_of_c2 hc2
  have hw_cont := continuous_planarHoroRadCosh hc2 hpos
  have hA_cont := continuous_planarHoroCurvOp hc2 hpos
  have hw_pos : ∀ θ, 0 < planarHoroRadCosh φ θ := fun θ ↦ planarHoroRadCosh_pos (hpos θ)
  let u : ℝ → ℝ := fun θ ↦ deriv φ θ / φ θ
  let u' : ℝ → ℝ := fun θ ↦ (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) / φ θ
  let v : ℝ → ℝ := fun θ ↦ (φ θ) ^ (1 + p) * (planarHoroRadCosh φ θ) ^ (1 - q)
  let g₁ : ℝ → ℝ := fun θ ↦ (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (1 - q)
  let g₂ : ℝ → ℝ := fun θ ↦
    (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (-q) * planarHoroCurvOp φ θ
  let v' : ℝ → ℝ := fun θ ↦
    (1 + p) * (φ θ) ^ p * deriv φ θ * (planarHoroRadCosh φ θ) ^ (1 - q) +
      (φ θ) ^ (1 + p) * ((1 - q) * (planarHoroRadCosh φ θ) ^ (-q) *
        (deriv φ θ / φ θ * planarHoroCurvOp φ θ))
  have hu_deriv : ∀ θ, HasDerivAt u (u' θ) θ :=
    fun θ ↦ hasDerivAt_deriv_div_self hc2 (hpos θ).ne'
  have hv_deriv : ∀ θ, HasDerivAt v (v' θ) θ := fun θ ↦ by
    have hp1 := ((hc2.differentiable (by norm_num) θ).hasDerivAt).rpow_const
      (p := 1 + p) (Or.inl (hpos θ).ne')
    have hq1 := (hasDerivAt_planarHoroRadCosh hc2 (hpos θ).ne').rpow_const
      (p := 1 - q) (Or.inl (hw_pos θ).ne')
    refine (hp1.mul hq1).congr_deriv ?_
    rw [show 1 + p - 1 = p by ring, show 1 - q - 1 = -q by ring]; dsimp [v']; ring
  have hu'_cont : Continuous u' :=
    ((hc1_d.continuous_deriv le_rfl).sub
      ((hc1_d.continuous.pow 2).div hc2.continuous fun θ ↦ (hpos θ).ne')).div
      hc2.continuous fun θ ↦ (hpos θ).ne'
  have hv'_cont : Continuous v' :=
    (((continuous_const.mul (hc2.continuous.rpow_const fun θ ↦ Or.inl (hpos θ).ne')).mul
      hc1_d.continuous).mul (hw_cont.rpow_const fun θ ↦ Or.inl (hw_pos θ).ne')).add
      ((hc2.continuous.rpow_const fun θ ↦ Or.inl (hpos θ).ne').mul
        ((continuous_const.mul (hw_cont.rpow_const fun θ ↦ Or.inl (hw_pos θ).ne')).mul
          ((hc1_d.continuous.div hc2.continuous fun θ ↦ (hpos θ).ne').mul hA_cont)))
  have hibp := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (fun θ _ ↦ hv_deriv θ) (fun θ _ ↦ hu_deriv θ)
    (hv'_cont.intervalIntegrable _ _) (hu'_cont.intervalIntegrable _ _)
  have hbnd : v (2 * Real.pi) * u (2 * Real.pi) - v 0 * u 0 = 0 := by
    have hp0 := hper 0; have hd0 := periodic_deriv_two_pi hper 0
    have hw0 := periodic_planarHoroRadCosh hper 0
    rw [zero_add] at hp0 hd0 hw0; dsimp [u, v]; rw [hp0, hd0, hw0, sub_self]
  rw [hbnd, zero_sub] at hibp
  have hcongr_lhs : (fun θ ↦ deriv u θ * v θ) = fun θ ↦ v θ * u' θ :=
    funext fun θ ↦ by rw [(hu_deriv θ).deriv, mul_comm]
  have hcongr_rhs : (fun θ ↦ v' θ * u θ) = fun θ ↦ (1 + p) * g₁ θ + (1 - q) * g₂ θ :=
    funext fun θ ↦ by
      dsimp [u, v', g₁, g₂]
      have hφ_ne : φ θ ≠ 0 := (hpos θ).ne'
      have hpow1 : (φ θ) ^ (p - 1) * φ θ = (φ θ) ^ p := by
        rw [← Real.rpow_add_one hφ_ne]; congr 1; ring
      have hpow2 : (φ θ) ^ p * φ θ = (φ θ) ^ (1 + p) := by
        rw [← Real.rpow_add_one hφ_ne]; congr 1; ring
      rw [← hpow2, ← hpow1]; field_simp [hφ_ne]
  have hg₁_cont : Continuous g₁ :=
    (continuous_ibp_base hc2 hpos).mul (hw_cont.rpow_const fun θ ↦ Or.inl (hw_pos θ).ne')
  have hg₂_cont : Continuous g₂ :=
    ((continuous_ibp_base hc2 hpos).mul
      (hw_cont.rpow_const fun θ ↦ Or.inl (hw_pos θ).ne')).mul hA_cont
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv u θ * v θ =
    -(1 + p) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ) -
      (1 - q) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ)
  rw [hcongr_lhs, hibp, hcongr_rhs,
    integral_add ((hg₁_cont.const_mul _).intervalIntegrable _ _)
      ((hg₂_cont.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma eq_zero_of_periodic_nonneg_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_nn : ∀ θ, 0 ≤ f θ) (hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0) :
    ∀ θ, f θ = 0 := by
  intro θ₀; by_contra hne
  set k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  set s₀ : ℝ := θ₀ - k * (2 * Real.pi)
  have hs₀_lo : 0 ≤ s₀ := by
    dsimp [s₀, k]; linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ₀ / (2 * Real.pi)))]
  have hs₀_hi : s₀ < 2 * Real.pi := by
    dsimp [s₀, k]
    linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))]
  have hfs₀_eq : f s₀ = f θ₀ := by
    have hshift := hf_per.int_mul k s₀
    rw [show s₀ + k * (2 * Real.pi) = θ₀ by dsimp [s₀]; ring] at hshift
    exact hshift.symm
  have hpos : 0 < f s₀ := lt_of_le_of_ne (hf_nn s₀) (Ne.symm fun h0 ↦ hne (hfs₀_eq ▸ h0))
  obtain ⟨ε, hε, hball⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (f s₀ / 2) (half_pos hpos)
  set δ : ℝ := min (ε / 2) ((2 * Real.pi - s₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hsδ_le : s₀ + δ ≤ 2 * Real.pi := by
    linarith [min_le_right (ε / 2) ((2 * Real.pi - s₀) / 2)]
  have hlow_on : ∀ t ∈ Icc s₀ (s₀ + δ), f s₀ / 2 ≤ f t := fun t ht ↦ by
    have ht_lt : dist t s₀ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      exact (show t - s₀ ≤ ε / 2 by
        linarith [ht.2, min_le_left (ε / 2) ((2 * Real.pi - s₀) / 2)]).trans_lt (half_lt_self hε)
    have hbd := hball ht_lt; rw [Real.dist_eq] at hbd; linarith [(abs_lt.mp hbd).1]
  have hsplit1 := integral_add_adjacent_intervals (a := 0) (b := s₀) (c := 2 * Real.pi)
    (hf_cont.intervalIntegrable (μ := volume) _ _) (hf_cont.intervalIntegrable (μ := volume) _ _)
  have hsplit2 := integral_add_adjacent_intervals (a := s₀) (b := s₀ + δ) (c := 2 * Real.pi)
    (hf_cont.intervalIntegrable (μ := volume) _ _) (hf_cont.intervalIntegrable (μ := volume) _ _)
  have hI1_nn : 0 ≤ ∫ t in (0 : ℝ)..s₀, f t := integral_nonneg hs₀_lo fun t _ ↦ hf_nn t
  have hI3_nn : 0 ≤ ∫ t in (s₀ + δ)..(2 * Real.pi), f t :=
    integral_nonneg hsδ_le fun t _ ↦ hf_nn t
  have hI2_lo : δ * (f s₀ / 2) ≤ ∫ t in s₀..(s₀ + δ), f t := by
    have hmono := integral_mono_on (by linarith : s₀ ≤ s₀ + δ)
      (continuous_const.intervalIntegrable (μ := volume) _ _)
      (hf_cont.intervalIntegrable (μ := volume) _ _) hlow_on
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
    exact hmono
  have hpos_prod : 0 < δ * (f s₀ / 2) := mul_pos hδ_pos (half_pos hpos)
  rw [← hsplit1, ← hsplit2] at hint; linarith

/-- Constancy of positive smooth $2\pi$-periodic solutions to the $q$-weighted horospherical
$p$-Minkowski ODE $\varphi^{-p} (\cosh r)^{q-1} A[\varphi] = \gamma$ for $\gamma > 0$,
$p \ge -1$, and $q \le 1$ when at least one of $p > -1$ or $q < 1$ holds: every solution is a
positive constant $c$ satisfying $c^{-p} ((c + c^{-1})/2)^{q-1} ((c - c^{-1})/2) = \gamma$. -/
theorem theorem_1_3_i {p q γ : ℝ} {φ : ℝ → ℝ}
    (hp : -1 ≤ p) (hq : q ≤ 1) (hstrict : -1 < p ∨ q < 1) (hγ : 0 < γ)
    (hsol : IsWeightedHoroMinkowskiSol p q γ φ) :
    ∃ c > 0, (∀ θ, φ θ = c) ∧
      c ^ (-p) * ((c + c⁻¹) / 2) ^ (q - 1) * ((c - c⁻¹) / 2) = γ := by
  have hadm : IsPlanarHoroSupportFun φ := hsol.isPlanarHoroSupportFun hγ
  have hc2 := hadm.contDiff; have hper := hadm.periodic
  have hpos := hadm.pos; have hA_pos := hadm.curv_pos
  have hw_pos : ∀ θ, 0 < planarHoroRadCosh φ θ := fun θ ↦ planarHoroRadCosh_pos (hpos θ)
  have hcurv_eq : ∀ θ,
      planarHoroCurvOp φ θ = γ * (φ θ) ^ p * (planarHoroRadCosh φ θ) ^ (1 - q) := fun θ ↦ by
    apply mul_left_cancel₀
      (mul_pos (Real.rpow_pos_of_pos (hpos θ) (-p)) (Real.rpow_pos_of_pos (hw_pos θ) (q - 1))).ne'
    calc (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ :=
          hsol.2.2.2 θ
      _ = γ * ((φ θ) ^ (-p) * (φ θ) ^ p) *
            ((planarHoroRadCosh φ θ) ^ (q - 1) * (planarHoroRadCosh φ θ) ^ (1 - q)) := by
          rw [← Real.rpow_add (hpos θ), ← Real.rpow_add (hw_pos θ), neg_add_cancel,
            sub_add_sub_cancel, sub_self, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      _ = (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) *
            (γ * (φ θ) ^ p * (planarHoroRadCosh φ θ) ^ (1 - q)) := by ring
  have hhk_rw : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ =
      γ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t ↦ deriv φ t / φ t) θ *
          ((φ θ) ^ (1 + p) * (planarHoroRadCosh φ θ) ^ (1 - q)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
    have hu_d := (hasDerivAt_deriv_div_self hc2 (hpos θ).ne').deriv
    have hpow : (φ θ) ^ (1 + p) = φ θ * (φ θ) ^ p := by
      rw [show 1 + p = p + 1 by ring, Real.rpow_add_one (hpos θ).ne', mul_comm]
    rw [hcurv_eq θ, hu_d, hpow]; field_simp [(hpos θ).ne']
  have hhk_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t ↦ deriv φ t / φ t) θ *
        ((φ θ) ^ (1 + p) * (planarHoroRadCosh φ θ) ^ (1 - q)) := by
    have h := lemma_hk_analytic hadm; rw [hhk_rw] at h; exact nonneg_of_mul_nonneg_right h hγ
  rw [weighted_hk_ibp_identity hc2 hper hpos] at hhk_nn
  let g₁ : ℝ → ℝ := fun θ ↦
    (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (1 - q)
  let g₂ : ℝ → ℝ := fun θ ↦
    (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (-q) * planarHoroCurvOp φ θ
  have hw_cont := continuous_planarHoroRadCosh hc2 hpos
  have hg₁_cont : Continuous g₁ :=
    (continuous_ibp_base hc2 hpos).mul (hw_cont.rpow_const fun θ ↦ Or.inl (hw_pos θ).ne')
  have hg₂_cont : Continuous g₂ :=
    ((continuous_ibp_base hc2 hpos).mul
      (hw_cont.rpow_const fun θ ↦ Or.inl (hw_pos θ).ne')).mul
      (continuous_planarHoroCurvOp hc2 hpos)
  have hg₁_nn : ∀ θ, 0 ≤ g₁ θ := fun θ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos θ).le _))
      (Real.rpow_nonneg (hw_pos θ).le _)
  have hg₂_nn : ∀ θ, 0 ≤ g₂ θ := fun θ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos θ).le _))
      (Real.rpow_nonneg (hw_pos θ).le _)) (hA_pos θ).le
  have hI₁_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ :=
    integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hg₁_nn θ
  have hI₂_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ :=
    integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hg₂_nn θ
  have hd_zero : ∀ θ, deriv φ θ = 0 := by
    rcases hstrict with hp_gt | hq_lt
    · have hI₁_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ = 0 := by
        have hterm2_nn : 0 ≤ (1 - q) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ :=
          mul_nonneg (by linarith) hI₂_nn
        have hle : (1 + p) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ ≤ 0 := by
          change 0 ≤ -(1 + p) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ) -
            (1 - q) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ) at hhk_nn
          linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right hle (by linarith)) hI₁_nn
      have hg₁_per : Function.Periodic g₁ (2 * Real.pi) := fun θ ↦ by
        dsimp [g₁]; rw [hper θ, periodic_deriv_two_pi hper θ, periodic_planarHoroRadCosh hper θ]
      have hg₁_eq0 :=
        eq_zero_of_periodic_nonneg_integral_eq_zero hg₁_cont hg₁_per hg₁_nn hI₁_zero
      intro θ; have h0 := hg₁_eq0 θ
      have hfac_pos : 0 < (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (1 - q) :=
        mul_pos (Real.rpow_pos_of_pos (hpos θ) _) (Real.rpow_pos_of_pos (hw_pos θ) _)
      dsimp [g₁] at h0; rw [mul_assoc] at h0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hfac_pos.ne')
    · have hI₂_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ = 0 := by
        have hterm1_nn : 0 ≤ (1 + p) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ :=
          mul_nonneg (by linarith) hI₁_nn
        have hle : (1 - q) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ ≤ 0 := by
          change 0 ≤ -(1 + p) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ) -
            (1 - q) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ) at hhk_nn
          linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right hle (by linarith)) hI₂_nn
      have hg₂_per : Function.Periodic g₂ (2 * Real.pi) := fun θ ↦ by
        have hd1 := periodic_deriv_two_pi hper; have hd2 := periodic_deriv_two_pi hd1
        have hA_per : planarHoroCurvOp φ (θ + 2 * Real.pi) = planarHoroCurvOp φ θ := by
          rw [planarHoroCurvOp_def, planarHoroCurvOp_def, hper θ, hd1 θ, hd2 θ]
        dsimp [g₂]; rw [hper θ, hd1 θ, periodic_planarHoroRadCosh hper θ, hA_per]
      have hg₂_eq0 :=
        eq_zero_of_periodic_nonneg_integral_eq_zero hg₂_cont hg₂_per hg₂_nn hI₂_zero
      intro θ; have h0 := hg₂_eq0 θ
      have hfac_pos :
          0 < (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (-q) * planarHoroCurvOp φ θ :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos (hpos θ) _) (Real.rpow_pos_of_pos (hw_pos θ) _))
          (hA_pos θ)
      dsimp [g₂] at h0
      rw [show (deriv φ θ) ^ 2 * (φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (-q) *
          planarHoroCurvOp φ θ =
        (deriv φ θ) ^ 2 * ((φ θ) ^ (p - 1) * (planarHoroRadCosh φ θ) ^ (-q) *
          planarHoroCurvOp φ θ) by ring] at h0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hfac_pos.ne')
  have hconst : ∀ θ, φ θ = φ 0 := fun θ ↦
    is_const_of_deriv_eq_zero hsol.differentiable hd_zero θ 0
  have hfun : φ = fun _ ↦ φ 0 := funext hconst
  refine ⟨φ 0, hpos 0, hconst, ?_⟩
  exact (isWeightedHoroMinkowskiSol_const_iff (hpos 0)).mp (hfun ▸ hsol)

/-! ### Part 3: Unweighted Classification for $p > -1$ and Discrepancy / Repair at $p = -1$ -/

/-- For $p > -1$ and $\gamma > 0$, every solution $\varphi$ of the unweighted horospherical
$p$-Minkowski ODE is a positive constant $c$ satisfying $c^{1 - p} - c^{-1 - p} = 2\gamma$. -/
theorem isHoroMinkowskiSol_eq_const_of_neg_one_lt {p γ : ℝ} {φ : ℝ → ℝ}
    (hp : -1 < p) (hγ : 0 < γ) (hsol : IsHoroMinkowskiSol p γ φ) :
    ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ := by
  obtain ⟨c, hc_pos, hc_eq, _⟩ :=
    theorem_1_3_i hp.le le_rfl (Or.inl hp) hγ (isWeightedHoroMinkowskiSol_one_iff.mpr hsol)
  have hfun : φ = fun _ ↦ c := funext hc_eq
  exact ⟨c, hc_pos, hc_eq, (isHoroMinkowskiSol_const_iff hc_pos).mp (hfun ▸ hsol)⟩

private lemma existsUnique_isHoroMinkowskiSol_of_const {p γ : ℝ}
    (hconst : ∀ φ, IsHoroMinkowskiSol p γ φ →
      ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ)
    (hroot : ∃! c : ℝ, 0 < c ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) :
    ∃! φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ := by
  obtain ⟨c₀, ⟨hc₀_pos, hc₀_eq⟩, hc₀_uniq⟩ := hroot
  refine ⟨fun _ ↦ c₀, (isHoroMinkowskiSol_const_iff hc₀_pos).mpr hc₀_eq, fun φ hφ ↦ ?_⟩
  obtain ⟨c, hc_pos, hφ_eq, hc_eq⟩ := hconst φ hφ
  have hc_c₀ : c = c₀ := hc₀_uniq c ⟨hc_pos, hc_eq⟩
  exact funext fun θ ↦ (hφ_eq θ).trans hc_c₀

/-- Classification of solutions to `IsHoroMinkowskiSol p γ` when $p > 1$ and $\gamma > 0$: every
solution is a positive constant solving $c^{1 - p} - c^{-1 - p} = 2\gamma$, with exactly two
constant solutions when $\gamma < \gamma_0(p)$, a unique solution when $\gamma = \gamma_0(p)$, and
no solution when $\gamma > \gamma_0(p)$. -/
theorem theorem_1_1_one {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    (∀ φ, IsHoroMinkowskiSol p γ φ →
        ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
      (γ < gammaZero p →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
          c₁ ^ (1 - p) - c₁ ^ (-1 - p) = 2 * γ ∧
          c₂ ^ (1 - p) - c₂ ^ (-1 - p) = 2 * γ ∧
          (∀ c > 0, c ^ (1 - p) - c ^ (-1 - p) = 2 * γ ↔ c = c₁ ∨ c = c₂) ∧
          ∀ φ, IsHoroMinkowskiSol p γ φ ↔ φ = (fun _ ↦ c₁) ∨ φ = (fun _ ↦ c₂)) ∧
      (γ = gammaZero p →
        (∃! c : ℝ, 0 < c ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
          ∃! φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ) ∧
      (gammaZero p < γ →
        (¬ ∃ c > 0, c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
          ¬ ∃ φ, IsHoroMinkowskiSol p γ φ) := by
  have hp_gt : -1 < p := by linarith
  have hconst : ∀ φ, IsHoroMinkowskiSol p γ φ →
      ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ :=
    fun _ hsol ↦ isHoroMinkowskiSol_eq_const_of_neg_one_lt hp_gt hγ hsol
  refine ⟨hconst, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hc₁_eq, hc₂_eq, hroots⟩ :=
      exists_two_pos_roots_const_ode_of_one_lt_of_lt_gammaZero hp hγ hlt
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁₂
    refine ⟨c₁, c₂, hc₁_pos, hc₁₂, hc₁_eq, hc₂_eq, hroots, fun φ ↦ ⟨fun hφ ↦ ?_, ?_⟩⟩
    · obtain ⟨c, hc_pos, hφ_eq, hc_eq⟩ := hconst φ hφ
      rcases (hroots c hc_pos).mp hc_eq with rfl | rfl
      · exact Or.inl (funext hφ_eq)
      · exact Or.inr (funext hφ_eq)
    · rintro (rfl | rfl)
      · exact (isHoroMinkowskiSol_const_iff hc₁_pos).mpr hc₁_eq
      · exact (isHoroMinkowskiSol_const_iff hc₂_pos).mpr hc₂_eq
  · subst heq
    have hroot := existsUnique_pos_root_const_ode_of_one_lt_of_eq_gammaZero hp
    exact ⟨hroot, existsUnique_isHoroMinkowskiSol_of_const hconst hroot⟩
  · have hnroot := not_exists_pos_root_const_ode_of_one_lt_of_gammaZero_lt hp hgt
    refine ⟨hnroot, fun ⟨φ, hφ⟩ ↦ ?_⟩
    obtain ⟨c, hc_pos, _, hc_eq⟩ := hconst φ hφ
    exact hnroot ⟨c, hc_pos, hc_eq⟩

/-- Classification of solutions to `IsHoroMinkowskiSol 1 γ` for $\gamma > 0$: every solution is a
positive constant solving $c^0 - c^{-2} = 2\gamma$, with a unique solution when $\gamma < 1 / 2$
and no solution when $\gamma \ge 1 / 2$. -/
theorem theorem_1_1_two {γ : ℝ} (hγ : 0 < γ) :
    (∀ φ, IsHoroMinkowskiSol 1 γ φ →
        ∃ c > 0, (∀ θ, φ θ = c) ∧
          c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 2 * γ) ∧
      (γ < 1 / 2 →
        (∃! c : ℝ, 0 < c ∧ c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 2 * γ) ∧
          ∃! φ : ℝ → ℝ, IsHoroMinkowskiSol 1 γ φ) ∧
      (1 / 2 ≤ γ →
        (¬ ∃ c > 0, c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 2 * γ) ∧
          ¬ ∃ φ, IsHoroMinkowskiSol 1 γ φ) := by
  have hconst : ∀ φ, IsHoroMinkowskiSol 1 γ φ →
      ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - (1 : ℝ)) - c ^ (-1 - (1 : ℝ)) = 2 * γ :=
    fun _ hsol ↦ isHoroMinkowskiSol_eq_const_of_neg_one_lt (by norm_num) hγ hsol
  refine ⟨hconst, fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hroot := existsUnique_pos_root_const_ode_one_of_lt_half hγ hlt
    exact ⟨hroot, existsUnique_isHoroMinkowskiSol_of_const hconst hroot⟩
  · have hnroot := not_exists_pos_root_const_ode_one_of_half_le hge
    refine ⟨hnroot, fun ⟨φ, hφ⟩ ↦ ?_⟩
    obtain ⟨c, hc_pos, _, hc_eq⟩ := hconst φ hφ
    exact hnroot ⟨c, hc_pos, hc_eq⟩

/-- Classification of solutions to `IsHoroMinkowskiSol p γ` when $-1 < p < 1$ and $\gamma > 0$:
every solution is a positive constant solving $c^{1 - p} - c^{-1 - p} = 2\gamma$, and a unique
solution exists for every $\gamma > 0$. -/
theorem theorem_1_1_three {p γ : ℝ} (hp_lo : -1 < p) (hp_hi : p < 1) (hγ : 0 < γ) :
    (∀ φ, IsHoroMinkowskiSol p γ φ →
        ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
      (∃! c : ℝ, 0 < c ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ) ∧
      ∃! φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ := by
  have hconst : ∀ φ, IsHoroMinkowskiSol p γ φ →
      ∃ c > 0, (∀ θ, φ θ = c) ∧ c ^ (1 - p) - c ^ (-1 - p) = 2 * γ :=
    fun _ hsol ↦ isHoroMinkowskiSol_eq_const_of_neg_one_lt hp_lo hγ hsol
  have hroot := existsUnique_pos_root_const_ode_of_lt_one hp_hi hγ
  exact ⟨hconst, hroot, existsUnique_isHoroMinkowskiSol_of_const hconst hroot⟩

/-- For $\gamma > 0$, $\theta_0 \in \mathbb{R}$, and any nonzero
$\alpha \in (-\sqrt{1 + 2\gamma}, \sqrt{1 + 2\gamma})$, the profile
$\alpha \cos(\theta - \theta_0) + \sqrt{1 + 2\gamma - \alpha^2}$ is never a solution of
`IsHoroMinkowskiSol (-1) γ`. -/
theorem not_isHoroMinkowskiSol_eq_1_3_of_ne_zero {γ α θ₀ : ℝ}
    (hγ : 0 < γ) (hα : α ∈ Ioo (-Real.sqrt (1 + 2 * γ)) (Real.sqrt (1 + 2 * γ)))
    (hα_ne : α ≠ 0) :
    ¬ IsHoroMinkowskiSol (-1) γ
      (planarGeodesicBallSupport α θ₀ (Real.sqrt (1 + 2 * γ - α ^ 2))) := by
  intro hsol
  set β : ℝ := Real.sqrt (1 + 2 * γ - α ^ 2)
  have h12γ : 0 ≤ 1 + 2 * γ := by linarith
  have habs : |α| < Real.sqrt (1 + 2 * γ) := abs_lt.mpr hα
  have hα_sq : α ^ 2 < 1 + 2 * γ := by
    have hlt := pow_lt_pow_left₀ habs (abs_nonneg α) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt h12γ] at hlt
  have hβ_sq : β ^ 2 = 1 + 2 * γ - α ^ 2 := Real.sq_sqrt (by linarith)
  have hpos0 : 0 < planarGeodesicBallSupport α θ₀ β 0 := hsol.2.2.1 0
  have hode0 := hsol.2.2.2 0
  rw [neg_neg, Real.rpow_one, planarGeodesicBallSupport_mul_planarHoroCurvOp hpos0.ne',
    hβ_sq] at hode0
  have hα_sq_zero : α ^ 2 = 0 := by linarith
  exact pow_ne_zero 2 hα_ne hα_sq_zero

/-- Concrete smooth uniformly $h$-convex admissible counterexample at $\gamma = 1$,
$\theta_0 = 0$, $\alpha = 1 / 2 \in (-\sqrt{3}, \sqrt{3})$, and $\beta = \sqrt{11 / 4}$: the
profile $\varphi(\theta) = \frac{1}{2} \cos \theta + \sqrt{11 / 4}$ satisfies
`IsPlanarHoroSupportFun φ`, yet $\varphi(\theta) A[\varphi](\theta) = 3 / 4 \ne 1$ identically. -/
theorem eq_1_3_counterexample_admissible_not_sol :
    let φ := planarGeodesicBallSupport (1 / 2) 0 (Real.sqrt (11 / 4))
    (0 : ℝ) < 1 ∧
      (1 / 2 : ℝ) ∈ Ioo (-Real.sqrt (1 + 2 * 1)) (Real.sqrt (1 + 2 * 1)) ∧
      Real.sqrt (11 / 4) = Real.sqrt (1 + 2 * 1 - (1 / 2) ^ 2) ∧
      ContDiff ℝ ∞ φ ∧
      IsPlanarHoroSupportFun φ ∧
      (∀ θ, (φ θ) ^ (-(-1 : ℝ)) * planarHoroCurvOp φ θ = 3 / 4) ∧
      ¬ IsHoroMinkowskiSol (-1) 1 φ := by
  intro φ
  have hmem : (1 / 2 : ℝ) ∈ Ioo (-Real.sqrt (1 + 2 * 1)) (Real.sqrt (1 + 2 * 1)) :=
    ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans_lt (by norm_num),
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩
  have hsqrt_eq : Real.sqrt (11 / 4) = Real.sqrt (1 + 2 * 1 - (1 / 2) ^ 2) := by
    congr 1; norm_num
  have hsmooth : ContDiff ℝ ∞ φ := by
    rw [show φ = fun t ↦ (1 / 2 : ℝ) * Real.cos (t - 0) + Real.sqrt (11 / 4) from
      funext (planarGeodesicBallSupport_def _ _ _)]
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))).add
      contDiff_const
  have hadm : IsPlanarHoroSupportFun φ :=
    (isPlanarHoroSupportFun_planarGeodesicBallSupport_iff (1 / 2) 0 (Real.sqrt (11 / 4))).mpr
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hval : ∀ θ, (φ θ) ^ (-(-1 : ℝ)) * planarHoroCurvOp φ θ = 3 / 4 := fun θ ↦ by
    rw [neg_neg, Real.rpow_one, planarGeodesicBallSupport_mul_planarHoroCurvOp (hadm.pos θ).ne',
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨zero_lt_one, hmem, hsqrt_eq, hsmooth, hadm, hval, fun hsol ↦ ?_⟩
  have h0 : (φ 0) ^ (-(-1 : ℝ)) * planarHoroCurvOp φ 0 = 1 := hsol.2.2.2 0
  rw [hval 0] at h0; norm_num at h0

/-- Concrete sign-failure counterexample at $\gamma = 12$, $\theta_0 = 0$, and
$\alpha = 4 \in (-\sqrt{25}, \sqrt{25})$: the profile
$4 \cos \theta + \sqrt{1 + 2 \cdot 12 - 4^2}$ evaluates to $-1 < 0$ at $\theta = \pi$. -/
theorem eq_1_3_counterexample_neg_at_pi :
    (0 : ℝ) < 12 ∧
      (4 : ℝ) ∈ Ioo (-Real.sqrt (1 + 2 * 12)) (Real.sqrt (1 + 2 * 12)) ∧
      planarGeodesicBallSupport 4 0 (Real.sqrt (1 + 2 * 12 - 4 ^ 2)) Real.pi = -1 ∧
      ¬ IsHoroMinkowskiSol (-1) 12
        (planarGeodesicBallSupport 4 0 (Real.sqrt (1 + 2 * 12 - 4 ^ 2))) := by
  have hmem : (4 : ℝ) ∈ Ioo (-Real.sqrt (1 + 2 * 12)) (Real.sqrt (1 + 2 * 12)) :=
    ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans_lt (by norm_num),
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩
  have hval : planarGeodesicBallSupport 4 0 (Real.sqrt (1 + 2 * 12 - 4 ^ 2)) Real.pi = -1 := by
    rw [planarGeodesicBallSupport_def, sub_zero, Real.cos_pi,
      show (1 + 2 * 12 - 4 ^ 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨by norm_num, hmem, hval, fun hsol ↦ ?_⟩
  have hpos_pi := hsol.2.2.1 Real.pi; rw [hval] at hpos_pi; norm_num at hpos_pi

/-- Exact classification of all solutions to `IsHoroMinkowskiSol (-1) γ` for $\gamma > 0$: a
function $\varphi \colon \mathbb{R} \to \mathbb{R}$ solves `IsHoroMinkowskiSol (-1) γ φ` if and
only if $\varphi(\theta) = \alpha \cos(\theta - \theta_0) + \sqrt{1 + 2\gamma + \alpha^2}$ for
some $\alpha, \theta_0 \in \mathbb{R}$. -/
theorem isHoroMinkowskiSol_neg_one_iff {γ : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ) :
    IsHoroMinkowskiSol (-1) γ φ ↔
      ∃ α θ₀ : ℝ, φ = planarGeodesicBallSupport α θ₀ (Real.sqrt (1 + 2 * γ + α ^ 2)) := by
  refine ⟨fun hsol ↦ ?_, fun ⟨α, θ₀, hφ_eq⟩ ↦ ?_⟩
  · have hadm : IsPlanarHoroSupportFun φ := hsol.isPlanarHoroSupportFun hγ
    have hc2 := hadm.contDiff; have hper := hadm.periodic; have hpos := hadm.pos
    have hprod : ∀ θ, φ θ * planarHoroCurvOp φ θ = γ := fun θ ↦ by
      have h := hsol.2.2.2 θ; rwa [neg_neg, Real.rpow_one] at h
    let F : ℝ → ℝ := fun t ↦ γ * (deriv φ t / φ t)
    have hF_deriv : ∀ θ, HasDerivAt F
        ((deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ) θ := fun θ ↦ by
      refine ((hasDerivAt_deriv_div_self hc2 (hpos θ).ne').const_mul γ).congr_deriv ?_
      rw [← hprod θ]; field_simp [(hpos θ).ne']
    have hc1_d := contDiff_one_deriv_of_c2 hc2
    have hint_cont : Continuous (fun θ ↦
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ) :=
      ((hc1_d.continuous_deriv le_rfl).sub
        ((hc1_d.continuous.pow 2).div hc2.continuous fun θ ↦ (hpos θ).ne')).mul
        (continuous_planarHoroCurvOp hc2 hpos)
    have hhk_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF_deriv θ)
        (hint_cont.intervalIntegrable _ _)]
      have hp0 := hper 0; have hd0 := periodic_deriv_two_pi hper 0
      rw [zero_add] at hp0 hd0; dsimp [F]; rw [hp0, hd0, sub_self]
    obtain ⟨α, θ₀, β, hβ, hEq⟩ :=
      (planar_hyperbolic_heintze_karcher_eq_zero_iff hadm).mp hhk_zero
    have hfun : φ = planarGeodesicBallSupport α θ₀ β := funext hEq
    have hβ_pos : 0 < β := (Real.sqrt_pos.mpr (by positivity)).trans hβ
    have h0_eq : (β ^ 2 - α ^ 2 - 1) / 2 = γ := by
      have hp0 : planarGeodesicBallSupport α θ₀ β 0 ≠ 0 := hfun ▸ (hpos 0).ne'
      have h := hprod 0; rwa [hfun, planarGeodesicBallSupport_mul_planarHoroCurvOp hp0] at h
    have hβ_val : β = Real.sqrt (1 + 2 * γ + α ^ 2) := by
      rw [← show β ^ 2 = 1 + 2 * γ + α ^ 2 by linarith, Real.sqrt_sq hβ_pos.le]
    exact ⟨α, θ₀, hfun.trans (by rw [hβ_val])⟩
  · subst hφ_eq
    set β : ℝ := Real.sqrt (1 + 2 * γ + α ^ 2)
    have hadm : IsPlanarHoroSupportFun (planarGeodesicBallSupport α θ₀ β) :=
      (isPlanarHoroSupportFun_planarGeodesicBallSupport_iff α θ₀ β).mpr
        (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    rw [isHoroMinkowskiSol_iff_c2]
    refine ⟨hadm.contDiff, hadm.periodic, hadm.pos, fun θ ↦ ?_⟩
    rw [neg_neg, Real.rpow_one,
      planarGeodesicBallSupport_mul_planarHoroCurvOp (hadm.pos θ).ne',
      Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * γ + α ^ 2)]
    ring

/-- Repaired classification and geodesic-ball geometry for `IsHoroMinkowskiSol (-1) γ`
($\gamma > 0$): solutions are precisely $\varphi = \mathrm{planarGeodesicBallSupport}(\alpha,
\theta_0, \sqrt{1 + 2\gamma + \alpha^2})$ for unrestricted $\alpha, \theta_0 \in \mathbb{R}$, and
every solution reconstructs a positive-radius closed geodesic ball `planarHoroBody φ`. -/
theorem theorem_1_1_four_repaired {γ : ℝ} (hγ : 0 < γ) :
    (∀ φ, IsHoroMinkowskiSol (-1) γ φ ↔
        ∃ α θ₀ : ℝ, φ = planarGeodesicBallSupport α θ₀ (Real.sqrt (1 + 2 * γ + α ^ 2))) ∧
      ∀ φ, IsHoroMinkowskiSol (-1) γ φ →
        ∃ (c : TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) (R : ℝ),
          0 < R ∧ planarHoroBody φ =
            TauCeti.HyperboloidSpace.ofHyperboloid ⁻¹' Metric.closedBall c R := by
  refine ⟨fun _ ↦ isHoroMinkowskiSol_neg_one_iff hγ, fun φ hsol ↦ ?_⟩
  obtain ⟨α, θ₀, rfl⟩ := (isHoroMinkowskiSol_neg_one_iff hγ).mp hsol
  have hβ : Real.sqrt (1 + α ^ 2) < Real.sqrt (1 + 2 * γ + α ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact (closedBall_iff_eq_planarGeodesicBallSupport (hsol.isPlanarHoroSupportFun hγ)).mpr
    ⟨α, θ₀, Real.sqrt (1 + 2 * γ + α ^ 2), hβ, rfl⟩

/-- For every $\gamma > 0$, the solution set `{φ | IsHoroMinkowskiSol (-1) γ φ}` is infinite. -/
theorem infinite_isHoroMinkowskiSol_neg_one {γ : ℝ} (hγ : 0 < γ) :
    Set.Infinite {φ | IsHoroMinkowskiSol (-1) γ φ} := by
  let F : ℝ → (ℝ → ℝ) :=
    fun α ↦ planarGeodesicBallSupport α 0 (Real.sqrt (1 + 2 * γ + α ^ 2))
  have hinj : Function.Injective F := fun α₁ α₂ hEq ↦ by
    have h0 := congrFun hEq 0; have hπ := congrFun hEq Real.pi; dsimp [F] at h0 hπ
    rw [planarGeodesicBallSupport_def, planarGeodesicBallSupport_def,
      sub_zero, Real.cos_zero] at h0
    rw [planarGeodesicBallSupport_def, planarGeodesicBallSupport_def, sub_zero, Real.cos_pi] at hπ
    linarith
  have hsub : Set.range (fun n : ℕ ↦ F (n : ℝ)) ⊆ {φ | IsHoroMinkowskiSol (-1) γ φ} := by
    rintro _ ⟨n, rfl⟩; exact (isHoroMinkowskiSol_neg_one_iff hγ).mpr ⟨(n : ℝ), 0, rfl⟩
  exact (Set.infinite_range_of_injective (hinj.comp Nat.cast_injective)).mono hsub

end Papers.arxiv_2405_04301
