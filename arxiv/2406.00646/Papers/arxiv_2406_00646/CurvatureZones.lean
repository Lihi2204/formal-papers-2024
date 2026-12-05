module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2406_00646.Model

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Maximal-Curvature Switching Zone of the Smooth Adjusted Welander Model

This module formalizes the geometric definition of the switching zone and deep-(de)coupling zones
for the smooth adjusted two-box Welander model (`arXiv:2406.00646`, Section 4):

1. **Signed curvature of the convective exchange graph**: `graphCurvature` with vanishing at the
   density threshold `η`, odd-reflection antisymmetry around `η`, and strict sign on either side
   of `η`.
2. **Derivative of curvature and repaired numerator**: `curvatureRootFun`, the printed numerator
   `printedCurvatureRootFun`, the exact difference `curvatureRootFun_sub_printed`, and the exact
   derivative formula `hasDerivAt_graphCurvature`.
3. **Existence, uniqueness, symmetry, and global extremum property**: `lowerCurvatureRho` (`ρ⁻`),
   `upperCurvatureRho` (`ρ⁺`), `lowerCurvatureLevel` (`L⁻`), and `upperCurvatureLevel` (`L⁺`),
   characterized as the unique zeros of `curvatureRootFun` (`curvatureRootFun_eq_zero_iff`) via
   strict concavity of the underlying cubic polynomial in `cosh ((ρ - η) / ε) ^ 2` on `[1, ∞)`,
   together with symmetry around `η`, level bounds between `κ₁`, `(κ₁ + κ₂) / 2`, and `κ₂`, and
   strict global maximality (`graphCurvature_lt_at_lowerCurvatureRho`) and strict global minimality
   (`at_upperCurvatureRho_lt_graphCurvature`) of the signed curvature.
4. **Singular asymptotics as `ε → 0⁺`**: convergence of both `ρ⁻(ε)` and `ρ⁺(ε)` to `η`, and of
   `L⁻(ε)` and `L⁺(ε)` to `κ₁` and `κ₂`, respectively.
5. **Phase-space partition**: the deep-decoupling zone `zoneR1` (`R₁`), switching zone `zoneS`
   (`S`), deep-coupling zone `zoneR2` (`R₂`), and switching boundaries `switchingBoundaryLower`
   (`Σ⁻`) and `switchingBoundaryUpper` (`Σ⁺`), with density characterizations, openness, pairwise
   disjointness, and partition of `Set.univ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `graphCurvature`, `graphCurvature_at_eta`, `graphCurvature_antisymmetry`,
  `graphCurvature_pos_of_lt`, `graphCurvature_neg_of_gt`.
* `curvatureRootFun`, `printedCurvatureRootFun`, `curvatureRootFun_sub_printed`,
  `hasDerivAt_graphCurvature`, `deriv_graphCurvature`.
* `lowerCurvatureRho`, `upperCurvatureRho`, `lowerCurvatureLevel`, `upperCurvatureLevel`,
  `curvatureRootFun_eq_zero_iff`, `lowerCurvatureRho_lt_eta`, `eta_lt_upperCurvatureRho`,
  `lowerCurvatureRho_lt_upperCurvatureRho`, `upperCurvatureRho_add_lowerCurvatureRho`,
  `canonicalKappa1_lt_lowerCurvatureLevel`, `lowerCurvatureLevel_lt_midpoint`,
  `midpoint_lt_upperCurvatureLevel`, `upperCurvatureLevel_lt_canonicalKappa2`,
  `lowerCurvatureLevel_lt_upperCurvatureLevel`, `lowerCurvatureLevel_add_upperCurvatureLevel`.
* `graphCurvature_lt_at_lowerCurvatureRho`, `at_upperCurvatureRho_lt_graphCurvature`.
* `tendsto_lowerCurvatureRho_zero`, `tendsto_upperCurvatureRho_zero`,
  `tendsto_lowerCurvatureLevel_zero`, `tendsto_upperCurvatureLevel_zero`.
* `zoneR1`, `zoneS`, `zoneR2`, `switchingBoundaryLower`, `switchingBoundaryUpper`,
  `mem_zoneR1_iff_density_lt`, `mem_zoneS_iff_density_mem_Ioo`, `mem_zoneR2_iff_density_gt`,
  `isOpen_zoneR1`, `isOpen_zoneS`, `isOpen_zoneR2`, `phaseSpace_partition_eq_univ`.

## Source correspondence

* Section 4 (`\label{sec:zones}`), Eq. (6) (`\label{eq:max_curve_root}`), and Eqs. (7)–(9)
  (`\label{eq:regions_slowR1}`, `\label{eq:regions_fastS}`, `\label{eq:regions_slowR2}`) of
  `BDK_AMOC_ARVIX.tex`.

In Eq. (6) of the compiled source, the constant term in the curvature-derivative numerator `G(ρ)`
is printed as `8ε² - 4(κ₁ - κ₂)` without the square on `κ₁ - κ₂`. Differentiating the signed
curvature shows that the exact numerator is `curvatureRootFun`, whose constant term is
`8ε² - 4(κ₁ - κ₂)²`, differing from `printedCurvatureRootFun` by `4(κ₂ - κ₁)(1 + κ₂ - κ₁)`
(`curvatureRootFun_sub_printed`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Signed Curvature of the Convective Exchange Graph -/

section SignedCurvature

/-- Signed curvature of the graph of the non-dimensional convective exchange function
`convExchange κ₁ κ₂ eps η` with respect to density `ρ`. -/
def graphCurvature (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  convExchangeDeriv2 κ₁ κ₂ eps η ρ /
    (1 + convExchangeDeriv1 κ₁ κ₂ eps η ρ ^ 2) ^ (3 / 2 : ℝ)

/-- Defining equation for `graphCurvature`. -/
theorem graphCurvature_def (κ₁ κ₂ eps η ρ : ℝ) :
    graphCurvature κ₁ κ₂ eps η ρ =
      convExchangeDeriv2 κ₁ κ₂ eps η ρ /
        (1 + convExchangeDeriv1 κ₁ κ₂ eps η ρ ^ 2) ^ (3 / 2 : ℝ) := rfl

/-- Signed curvature of the convective exchange graph vanishes at the threshold `ρ = η`. -/
@[simp]
theorem graphCurvature_at_eta (κ₁ κ₂ eps η : ℝ) :
    graphCurvature κ₁ κ₂ eps η η = 0 := by
  simp [graphCurvature_def]

/-- Odd-reflection symmetry of `graphCurvature` around the density threshold `ρ = η`. -/
theorem graphCurvature_antisymmetry (κ₁ κ₂ eps η δ : ℝ) :
    graphCurvature κ₁ κ₂ eps η (η - δ) = -graphCurvature κ₁ κ₂ eps η (η + δ) := by
  rw [graphCurvature_def, graphCurvature_def,
    convExchangeDeriv1_def, convExchangeDeriv1_def,
    convExchangeDeriv2_def, convExchangeDeriv2_def]
  have hsub : (η - δ - η) / eps = -(δ / eps) := by ring
  have hadd : (η + δ - η) / eps = δ / eps := by ring
  rw [hsub, hadd, Real.sinh_neg, Real.cosh_neg]
  ring

/-- Strict positivity of `graphCurvature` below the threshold `ρ < η` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem graphCurvature_pos_of_lt {κ₁ κ₂ eps η ρ : ℝ}
    (hκ : κ₁ < κ₂) (heps : 0 < eps) (hρ : ρ < η) :
    0 < graphCurvature κ₁ κ₂ eps η ρ := by
  rw [graphCurvature_def, convExchangeDeriv2_def]
  have harg : (ρ - η) / eps < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hρ) heps
  have hsinh : Real.sinh ((ρ - η) / eps) < 0 := Real.sinh_neg_iff.mpr harg
  have hnum : 0 < -((κ₂ - κ₁) * Real.sinh ((ρ - η) / eps)) := by
    nlinarith [sub_pos.mpr hκ]
  have hden1 : 0 < eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3 :=
    mul_pos (sq_pos_of_pos heps) (pow_pos (Real.cosh_pos _) 3)
  have hK2 : 0 < -((κ₂ - κ₁) * Real.sinh ((ρ - η) / eps)) /
      (eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3) := div_pos hnum hden1
  have hden2 : 0 < (1 + convExchangeDeriv1 κ₁ κ₂ eps η ρ ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact div_pos hK2 hden2

/-- Strict negativity of `graphCurvature` above the threshold `η < ρ` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem graphCurvature_neg_of_gt {κ₁ κ₂ eps η ρ : ℝ}
    (hκ : κ₁ < κ₂) (heps : 0 < eps) (hρ : η < ρ) :
    graphCurvature κ₁ κ₂ eps η ρ < 0 := by
  have h1 : ρ = η + (ρ - η) := by ring
  have h2 : η - (ρ - η) < η := by linarith
  rw [h1]
  linarith [graphCurvature_antisymmetry κ₁ κ₂ eps η (ρ - η),
    graphCurvature_pos_of_lt hκ heps h2]

end SignedCurvature

/-! ## 2. Curvature Derivative and Repaired Numerator -/

section CurvatureDerivative

private lemma cosh_two_mul_eq (u : ℝ) : Real.cosh (2 * u) = 2 * Real.cosh u ^ 2 - 1 := by
  have h1 : Real.cosh (u + u) = Real.cosh u * Real.cosh u + Real.sinh u * Real.sinh u :=
    Real.cosh_add u u
  have h2 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  rw [two_mul, h1, ← sq, ← sq]
  linear_combination -h2

private lemma cosh_six_mul_eq (u : ℝ) :
    Real.cosh (6 * u) = 32 * Real.cosh u ^ 6 - 48 * Real.cosh u ^ 4 + 18 * Real.cosh u ^ 2 - 1 := by
  have h3 : ∀ x : ℝ, Real.cosh (3 * x) = 4 * Real.cosh x ^ 3 - 3 * Real.cosh x := fun x ↦ by
    have ha : Real.cosh (2 * x + x) =
        Real.cosh (2 * x) * Real.cosh x + Real.sinh (2 * x) * Real.sinh x :=
      Real.cosh_add (2 * x) x
    have hs : Real.sinh (x + x) = Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x :=
      Real.sinh_add x x
    have h2c : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := cosh_two_mul_eq x
    have h2s : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := by
      rw [two_mul, hs]; ring
    have hid : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [show 3 * x = 2 * x + x by ring, ha, h2c, h2s]
    calc
      (2 * Real.cosh x ^ 2 - 1) * Real.cosh x + 2 * Real.sinh x * Real.cosh x * Real.sinh x
        = 2 * Real.cosh x ^ 3 - Real.cosh x + 2 * Real.cosh x * Real.sinh x ^ 2 := by ring
      _ = 2 * Real.cosh x ^ 3 - Real.cosh x + 2 * Real.cosh x * (Real.cosh x ^ 2 - 1) := by
        rw [hid]
      _ = 4 * Real.cosh x ^ 3 - 3 * Real.cosh x := by ring
  rw [show 6 * u = 3 * (2 * u) by ring, h3 (2 * u), cosh_two_mul_eq u]
  ring

/-- Repaired numerator function whose roots determine the maximal-curvature points of the
convective exchange graph. -/
def curvatureRootFun (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  (8 * eps ^ 2 - 4 * (κ₁ - κ₂) ^ 2) +
    (9 * eps ^ 2 + 8 * (κ₁ - κ₂) ^ 2) * Real.cosh (2 * (ρ - η) / eps) -
    eps ^ 2 * Real.cosh (6 * (ρ - η) / eps)

/-- Defining equation for `curvatureRootFun`. -/
theorem curvatureRootFun_def (κ₁ κ₂ eps η ρ : ℝ) :
    curvatureRootFun κ₁ κ₂ eps η ρ =
      (8 * eps ^ 2 - 4 * (κ₁ - κ₂) ^ 2) +
        (9 * eps ^ 2 + 8 * (κ₁ - κ₂) ^ 2) * Real.cosh (2 * (ρ - η) / eps) -
        eps ^ 2 * Real.cosh (6 * (ρ - η) / eps) := rfl

/-- Printed numerator expression from the source paper, omitting the square on the first
`κ₁ - κ₂` term. -/
def printedCurvatureRootFun (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  (8 * eps ^ 2 - 4 * (κ₁ - κ₂)) +
    (9 * eps ^ 2 + 8 * (κ₁ - κ₂) ^ 2) * Real.cosh (2 * (ρ - η) / eps) -
    eps ^ 2 * Real.cosh (6 * (ρ - η) / eps)

/-- Defining equation for `printedCurvatureRootFun`. -/
theorem printedCurvatureRootFun_def (κ₁ κ₂ eps η ρ : ℝ) :
    printedCurvatureRootFun κ₁ κ₂ eps η ρ =
      (8 * eps ^ 2 - 4 * (κ₁ - κ₂)) +
        (9 * eps ^ 2 + 8 * (κ₁ - κ₂) ^ 2) * Real.cosh (2 * (ρ - η) / eps) -
        eps ^ 2 * Real.cosh (6 * (ρ - η) / eps) := rfl

/-- Exact algebraic difference between `printedCurvatureRootFun` and `curvatureRootFun`. -/
theorem curvatureRootFun_sub_printed (κ₁ κ₂ eps η ρ : ℝ) :
    printedCurvatureRootFun κ₁ κ₂ eps η ρ - curvatureRootFun κ₁ κ₂ eps η ρ =
      4 * (κ₂ - κ₁) * (1 + (κ₂ - κ₁)) := by
  rw [printedCurvatureRootFun_def, curvatureRootFun_def]
  ring

private def curvatureRootPoly (κ₁ κ₂ eps w : ℝ) : ℝ :=
  -32 * eps ^ 2 * w ^ 3 + 48 * eps ^ 2 * w ^ 2 +
    16 * (κ₁ - κ₂) ^ 2 * w - 12 * (κ₁ - κ₂) ^ 2

private lemma curvatureRootFun_eq_poly (κ₁ κ₂ eps η ρ : ℝ) :
    curvatureRootFun κ₁ κ₂ eps η ρ =
      curvatureRootPoly κ₁ κ₂ eps (Real.cosh ((ρ - η) / eps) ^ 2) := by
  rw [curvatureRootFun_def, curvatureRootPoly]
  have h2 : 2 * (ρ - η) / eps = 2 * ((ρ - η) / eps) := by ring
  have h6 : 6 * (ρ - η) / eps = 6 * ((ρ - η) / eps) := by ring
  rw [h2, h6, cosh_two_mul_eq, cosh_six_mul_eq]
  ring

/-- Exact derivative `HasDerivAt` of `graphCurvature κ₁ κ₂ eps η` with respect to density `ρ` for
`eps ≠ 0`. -/
theorem hasDerivAt_graphCurvature (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (graphCurvature κ₁ κ₂ eps η)
      ((κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((ρ - η) / eps) ^ 8 *
        (1 + convExchangeDeriv1 κ₁ κ₂ eps η ρ ^ 2) ^ (5 / 2 : ℝ)) *
        curvatureRootFun κ₁ κ₂ eps η ρ) ρ := by
  let K₁ : ℝ → ℝ := convExchangeDeriv1 κ₁ κ₂ eps η
  let K₂ : ℝ → ℝ := convExchangeDeriv2 κ₁ κ₂ eps η
  let K₃ : ℝ → ℝ := convExchangeDeriv3 κ₁ κ₂ eps η
  let D : ℝ → ℝ := fun r ↦ 1 + K₁ r ^ 2
  have hK1 : HasDerivAt K₁ (K₂ ρ) ρ := hasDerivAt_convExchangeDeriv1 κ₁ κ₂ eps η ρ heps
  have hK2 : HasDerivAt K₂ (K₃ ρ) ρ := hasDerivAt_convExchangeDeriv2 κ₁ κ₂ eps η ρ heps
  have hD : HasDerivAt D (2 * K₁ ρ * K₂ ρ) ρ := by
    simpa [D, mul_assoc] using (hK1.pow 2).const_add 1
  have hD_pos : 0 < D ρ := by positivity
  have hpow : HasDerivAt (fun r ↦ D r ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * D ρ ^ (-(3 / 2 : ℝ) - 1) * (2 * K₁ ρ * K₂ ρ)) ρ :=
    (Real.hasDerivAt_rpow_const (Or.inl hD_pos.ne')).comp ρ hD
  have hprod := hK2.mul hpow
  have hfun : (K₂ * fun r ↦ D r ^ (-(3 / 2 : ℝ))) = graphCurvature κ₁ κ₂ eps η := by
    ext r
    have hDr : 0 ≤ D r := by positivity
    simp only [Pi.mul_apply]
    rw [graphCurvature_def, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_neg hDr]
  rw [hfun] at hprod
  let P : ℝ := D ρ ^ (5 / 2 : ℝ)
  have hP : P ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  have hrpow1 : D ρ ^ (-(3 / 2 : ℝ) - 1) = P⁻¹ := by
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hD_pos.le]
  have hrpow2 : D ρ ^ (-(3 / 2 : ℝ)) = D ρ * P⁻¹ := by
    rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num,
      Real.rpow_add hD_pos 1 (-(5 / 2 : ℝ)), Real.rpow_one, Real.rpow_neg hD_pos.le]
  have hc : Real.cosh ((ρ - η) / eps) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_sq : Real.sinh ((ρ - η) / eps) ^ 2 = Real.cosh ((ρ - η) / eps) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq ((ρ - η) / eps)]
  have hval : K₃ ρ * D ρ ^ (-(3 / 2 : ℝ)) +
      K₂ ρ * ((-(3 / 2 : ℝ)) * D ρ ^ (-(3 / 2 : ℝ) - 1) * (2 * K₁ ρ * K₂ ρ)) =
      (κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((ρ - η) / eps) ^ 8 *
        (1 + convExchangeDeriv1 κ₁ κ₂ eps η ρ ^ 2) ^ (5 / 2 : ℝ)) *
        curvatureRootFun κ₁ κ₂ eps η ρ := by
    rw [hrpow1, hrpow2, curvatureRootFun_eq_poly, curvatureRootPoly]
    change K₃ ρ * (D ρ * P⁻¹) + K₂ ρ * (-(3 / 2 : ℝ) * P⁻¹ * (2 * K₁ ρ * K₂ ρ)) =
      (κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((ρ - η) / eps) ^ 8 * P) *
        (-32 * eps ^ 2 * (Real.cosh ((ρ - η) / eps) ^ 2) ^ 3 +
          48 * eps ^ 2 * (Real.cosh ((ρ - η) / eps) ^ 2) ^ 2 +
          16 * (κ₁ - κ₂) ^ 2 * Real.cosh ((ρ - η) / eps) ^ 2 - 12 * (κ₁ - κ₂) ^ 2)
    dsimp [D, K₁, K₂, K₃]
    rw [convExchangeDeriv1_def, convExchangeDeriv2_def, convExchangeDeriv3_def]
    field_simp
    rw [hsinh_sq]
    ring
  rwa [hval] at hprod

/-- Pointwise `deriv` of `graphCurvature κ₁ κ₂ eps η` for `eps ≠ 0`. -/
theorem deriv_graphCurvature (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    deriv (graphCurvature κ₁ κ₂ eps η) ρ =
      (κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((ρ - η) / eps) ^ 8 *
        (1 + convExchangeDeriv1 κ₁ κ₂ eps η ρ ^ 2) ^ (5 / 2 : ℝ)) *
        curvatureRootFun κ₁ κ₂ eps η ρ :=
  (hasDerivAt_graphCurvature κ₁ κ₂ eps η ρ heps).deriv

end CurvatureDerivative

/-! ## 3. Maximal Curvature Points, Switching Levels, and Global Extrema -/

section MaximalCurvature

private def curvatureRootPolyDeriv (κ₁ κ₂ eps w : ℝ) : ℝ :=
  -96 * eps ^ 2 * w ^ 2 + 96 * eps ^ 2 * w + 16 * (κ₁ - κ₂) ^ 2

private lemma hasDerivAt_curvatureRootPoly (κ₁ κ₂ eps w : ℝ) :
    HasDerivAt (curvatureRootPoly κ₁ κ₂ eps) (curvatureRootPolyDeriv κ₁ κ₂ eps w) w := by
  have h3 : HasDerivAt (fun x : ℝ ↦ (-32 * eps ^ 2) * x ^ 3)
      ((-32 * eps ^ 2) * (3 * w ^ 2)) w :=
    (hasDerivAt_pow 3 w).const_mul (-32 * eps ^ 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ 48 * eps ^ 2 * x ^ 2)
      (48 * eps ^ 2 * (2 * w ^ 1)) w := by
    simpa using (hasDerivAt_pow 2 w).const_mul (48 * eps ^ 2)
  have h1 : HasDerivAt (fun x : ℝ ↦ 16 * (κ₁ - κ₂) ^ 2 * x)
      (16 * (κ₁ - κ₂) ^ 2) w := by
    simpa using (hasDerivAt_id' w).const_mul (16 * (κ₁ - κ₂) ^ 2)
  have hfull := ((h3.add h2).add h1).sub_const (12 * (κ₁ - κ₂) ^ 2)
  have hval : -32 * eps ^ 2 * (3 * w ^ 2) + 48 * eps ^ 2 * (2 * w ^ 1) +
      16 * (κ₁ - κ₂) ^ 2 = curvatureRootPolyDeriv κ₁ κ₂ eps w := by
    rw [curvatureRootPolyDeriv]
    ring
  rwa [hval] at hfull

private lemma curvatureRootPoly_at_one (κ₁ κ₂ eps : ℝ) :
    curvatureRootPoly κ₁ κ₂ eps 1 = 16 * eps ^ 2 + 4 * (κ₁ - κ₂) ^ 2 := by
  rw [curvatureRootPoly]
  ring

private lemma curvatureRootPoly_at_upper (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    curvatureRootPoly κ₁ κ₂ eps (2 + |κ₁ - κ₂| / |eps|) ≤ -64 * eps ^ 2 := by
  let Δ : ℝ := |κ₁ - κ₂|
  let e : ℝ := |eps|
  have hΔ : 0 ≤ Δ := abs_nonneg _
  have he : 0 < e := abs_pos.mpr heps
  have heq : curvatureRootPoly κ₁ κ₂ eps (2 + Δ / e) =
      -64 * e ^ 2 - 192 * Δ * e - 124 * Δ ^ 2 - 16 * Δ ^ 3 / e := by
    rw [curvatureRootPoly, ← sq_abs eps, ← sq_abs (κ₁ - κ₂)]
    change -32 * e ^ 2 * (2 + Δ / e) ^ 3 + 48 * e ^ 2 * (2 + Δ / e) ^ 2 +
        16 * Δ ^ 2 * (2 + Δ / e) - 12 * Δ ^ 2 =
      -64 * e ^ 2 - 192 * Δ * e - 124 * Δ ^ 2 - 16 * Δ ^ 3 / e
    field_simp [he.ne']
    ring
  have h1 : 0 ≤ 192 * Δ * e := by positivity
  have h2 : 0 ≤ 124 * Δ ^ 2 := by positivity
  have h3 : 0 ≤ 16 * Δ ^ 3 / e := by positivity
  have he2 : e ^ 2 = eps ^ 2 := sq_abs eps
  linarith

private lemma strictAntiOn_curvatureRootPolyDeriv (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    StrictAntiOn (curvatureRootPolyDeriv κ₁ κ₂ eps) (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [curvatureRootPolyDeriv, curvatureRootPolyDeriv]
  have heps2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  have hdiff :
      (-96 * eps ^ 2 * x ^ 2 + 96 * eps ^ 2 * x + 16 * (κ₁ - κ₂) ^ 2) -
        (-96 * eps ^ 2 * y ^ 2 + 96 * eps ^ 2 * y + 16 * (κ₁ - κ₂) ^ 2) =
      96 * eps ^ 2 * (y - x) * (x + y - 1) := by ring
  have hpos : 0 < 96 * eps ^ 2 * (y - x) * (x + y - 1) := by
    have h1 : 0 < y - x := sub_pos.mpr hxy
    have h2 : 0 < x + y - 1 := by linarith
    positivity
  linarith

private lemma strictConcaveOn_curvatureRootPoly (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) (curvatureRootPoly κ₁ κ₂ eps) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 1) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_curvatureRootPoly κ₁ κ₂ eps w).differentiableAt.continuousAt).continuousOn
  · have hderiv : deriv (curvatureRootPoly κ₁ κ₂ eps) = curvatureRootPolyDeriv κ₁ κ₂ eps :=
      funext fun w ↦ (hasDerivAt_curvatureRootPoly κ₁ κ₂ eps w).deriv
    rw [hderiv]
    exact (strictAntiOn_curvatureRootPolyDeriv κ₁ κ₂ heps).mono interior_subset

private lemma exists_root_curvatureRootPoly (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    ∃ w : ℝ, 1 < w ∧ curvatureRootPoly κ₁ κ₂ eps w = 0 := by
  let b : ℝ := 2 + |κ₁ - κ₂| / |eps|
  have hb_gt : 1 < b := by
    have hnonneg : 0 ≤ |κ₁ - κ₂| / |eps| := by positivity
    dsimp [b]
    linarith
  have hcont : ContinuousOn (curvatureRootPoly κ₁ κ₂ eps) (Set.Icc 1 b) :=
    (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_curvatureRootPoly κ₁ κ₂ eps w).differentiableAt.continuousAt).continuousOn
  have hP1 : 0 < curvatureRootPoly κ₁ κ₂ eps 1 := by
    rw [curvatureRootPoly_at_one]
    have he2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    positivity
  have hPb : curvatureRootPoly κ₁ κ₂ eps b < 0 := by
    have hle := curvatureRootPoly_at_upper κ₁ κ₂ heps
    have he2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    linarith
  obtain ⟨w, hw_mem, hw_root⟩ :=
    intermediate_value_Icc' hb_gt.le hcont ⟨hPb.le, hP1.le⟩
  rcases eq_or_lt_of_le hw_mem.1 with rfl | hw_lt
  · linarith
  · exact ⟨w, hw_lt, hw_root⟩

/-- Existence of a root `w > 1` for the cubic curvature-derivative polynomial in
`cosh²((ρ - η)/ε)` when `ε ≠ 0`. -/
theorem exists_curvatureRootCoshSq (κ₁ κ₂ eps : ℝ) :
    ∃ w : ℝ, (eps = 0 → w = 1) ∧
      (eps ≠ 0 → 1 < w ∧
        -32 * eps ^ 2 * w ^ 3 + 48 * eps ^ 2 * w ^ 2 +
          16 * (κ₁ - κ₂) ^ 2 * w - 12 * (κ₁ - κ₂) ^ 2 = 0) := by
  by_cases heps : eps = 0
  · exact ⟨1, fun _ ↦ rfl, fun h ↦ absurd heps h⟩
  · obtain ⟨w, hw1, hroot⟩ := exists_root_curvatureRootPoly κ₁ κ₂ heps
    exact ⟨w, fun h ↦ absurd h heps, fun _ ↦ ⟨hw1, hroot⟩⟩

/-- Canonical root `w > 1` of the cubic curvature-derivative polynomial in `cosh²((ρ - η)/ε)`. -/
def curvatureRootCoshSq (κ₁ κ₂ eps : ℝ) : ℝ :=
  Classical.choose (exists_curvatureRootCoshSq κ₁ κ₂ eps)

/-- Defining equation for `curvatureRootCoshSq`. -/
theorem curvatureRootCoshSq_def (κ₁ κ₂ eps : ℝ) :
    curvatureRootCoshSq κ₁ κ₂ eps = Classical.choose (exists_curvatureRootCoshSq κ₁ κ₂ eps) := rfl

/-- Lower maximal-curvature density `ρ⁻ < η` of the smooth convective exchange function. -/
def lowerCurvatureRho (κ₁ κ₂ eps η : ℝ) : ℝ :=
  η - eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)

/-- Upper maximal-curvature density `η < ρ⁺` of the smooth convective exchange function. -/
def upperCurvatureRho (κ₁ κ₂ eps η : ℝ) : ℝ :=
  η + eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)

/-- Lower switching boundary exchange level `L⁻ = K_ε(ρ⁻)`. -/
def lowerCurvatureLevel (κ₁ κ₂ eps η : ℝ) : ℝ :=
  convExchange κ₁ κ₂ eps η (lowerCurvatureRho κ₁ κ₂ eps η)

/-- Defining equation for `lowerCurvatureLevel`. -/
theorem lowerCurvatureLevel_def (κ₁ κ₂ eps η : ℝ) :
    lowerCurvatureLevel κ₁ κ₂ eps η =
      convExchange κ₁ κ₂ eps η (lowerCurvatureRho κ₁ κ₂ eps η) := rfl

/-- Upper switching boundary exchange level `L⁺ = K_ε(ρ⁺)`. -/
def upperCurvatureLevel (κ₁ κ₂ eps η : ℝ) : ℝ :=
  convExchange κ₁ κ₂ eps η (upperCurvatureRho κ₁ κ₂ eps η)

/-- Defining equation for `upperCurvatureLevel`. -/
theorem upperCurvatureLevel_def (κ₁ κ₂ eps η : ℝ) :
    upperCurvatureLevel κ₁ κ₂ eps η =
      convExchange κ₁ κ₂ eps η (upperCurvatureRho κ₁ κ₂ eps η) := rfl

private lemma lowerCurvatureRho_eq (κ₁ κ₂ eps η : ℝ) :
    lowerCurvatureRho κ₁ κ₂ eps η = η - eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := rfl

private lemma upperCurvatureRho_eq (κ₁ κ₂ eps η : ℝ) :
    upperCurvatureRho κ₁ κ₂ eps η = η + eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := rfl

private lemma one_lt_rootW (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    1 < curvatureRootCoshSq κ₁ κ₂ eps := by
  rw [curvatureRootCoshSq_def]
  exact ((Classical.choose_spec (exists_curvatureRootCoshSq κ₁ κ₂ eps)).2 heps).1

private lemma curvatureRootPoly_rootW (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    curvatureRootPoly κ₁ κ₂ eps (curvatureRootCoshSq κ₁ κ₂ eps) = 0 := by
  rw [curvatureRootCoshSq_def]
  exact ((Classical.choose_spec (exists_curvatureRootCoshSq κ₁ κ₂ eps)).2 heps).2

private lemma curvatureRootPoly_pos_of_mem_Ico {κ₁ κ₂ eps w : ℝ} (heps : eps ≠ 0)
    (hw1 : 1 ≤ w) (hww : w < curvatureRootCoshSq κ₁ κ₂ eps) :
    0 < curvatureRootPoly κ₁ κ₂ eps w := by
  have hwStar1 : 1 < curvatureRootCoshSq κ₁ κ₂ eps := one_lt_rootW κ₁ κ₂ heps
  have hroot : curvatureRootPoly κ₁ κ₂ eps (curvatureRootCoshSq κ₁ κ₂ eps) = 0 :=
    curvatureRootPoly_rootW κ₁ κ₂ heps
  rcases eq_or_lt_of_le hw1 with rfl | hw_gt
  · rw [curvatureRootPoly_at_one]
    have he2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    positivity
  · have hconc := strictConcaveOn_curvatureRootPoly κ₁ κ₂ heps
    set a : ℝ := (curvatureRootCoshSq κ₁ κ₂ eps - w) / (curvatureRootCoshSq κ₁ κ₂ eps - 1)
    set b : ℝ := (w - 1) / (curvatureRootCoshSq κ₁ κ₂ eps - 1)
    have ha : 0 < a := div_pos (sub_pos.mpr hww) (sub_pos.mpr hwStar1)
    have hb : 0 < b := div_pos (sub_pos.mpr hw_gt) (sub_pos.mpr hwStar1)
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [(sub_pos.mpr hwStar1).ne']
      ring
    have hcomb : a • (1 : ℝ) + b • curvatureRootCoshSq κ₁ κ₂ eps = w := by
      change a * 1 + b * curvatureRootCoshSq κ₁ κ₂ eps = w
      dsimp [a, b]
      field_simp [(sub_pos.mpr hwStar1).ne']
      ring
    have h1mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := le_rfl
    have hwmem : curvatureRootCoshSq κ₁ κ₂ eps ∈ Set.Ici (1 : ℝ) := hwStar1.le
    have hineq := hconc.2 h1mem hwmem hwStar1.ne ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul, hroot, mul_zero, add_zero] at hineq
    have hP1 : 0 < curvatureRootPoly κ₁ κ₂ eps 1 := by
      rw [curvatureRootPoly_at_one]
      have he2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
      positivity
    exact (mul_pos ha hP1).trans hineq

private lemma curvatureRootPoly_neg_of_gt {κ₁ κ₂ eps w : ℝ} (heps : eps ≠ 0)
    (hww : curvatureRootCoshSq κ₁ κ₂ eps < w) :
    curvatureRootPoly κ₁ κ₂ eps w < 0 := by
  have hwStar1 : 1 < curvatureRootCoshSq κ₁ κ₂ eps := one_lt_rootW κ₁ κ₂ heps
  have hroot : curvatureRootPoly κ₁ κ₂ eps (curvatureRootCoshSq κ₁ κ₂ eps) = 0 :=
    curvatureRootPoly_rootW κ₁ κ₂ heps
  have hconc := strictConcaveOn_curvatureRootPoly κ₁ κ₂ heps
  have hw1 : 1 < w := hwStar1.trans hww
  set a : ℝ := (w - curvatureRootCoshSq κ₁ κ₂ eps) / (w - 1)
  set b : ℝ := (curvatureRootCoshSq κ₁ κ₂ eps - 1) / (w - 1)
  have ha : 0 < a := div_pos (sub_pos.mpr hww) (sub_pos.mpr hw1)
  have hb : 0 < b := div_pos (sub_pos.mpr hwStar1) (sub_pos.mpr hw1)
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [(sub_pos.mpr hw1).ne']
    ring
  have hcomb : a • (1 : ℝ) + b • w = curvatureRootCoshSq κ₁ κ₂ eps := by
    change a * 1 + b * w = curvatureRootCoshSq κ₁ κ₂ eps
    dsimp [a, b]
    field_simp [(sub_pos.mpr hw1).ne']
    ring
  have h1mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := le_rfl
  have hwmem : w ∈ Set.Ici (1 : ℝ) := hw1.le
  have hineq := hconc.2 h1mem hwmem hw1.ne ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, hroot] at hineq
  have hP1 : 0 < curvatureRootPoly κ₁ κ₂ eps 1 := by
    rw [curvatureRootPoly_at_one]
    have he2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    positivity
  have haP1 : 0 < a * curvatureRootPoly κ₁ κ₂ eps 1 := mul_pos ha hP1
  have hbPw : b * curvatureRootPoly κ₁ κ₂ eps w < 0 := by linarith
  exact neg_of_mul_neg_right hbPw hb.le

private lemma curvatureRootPoly_eq_zero_iff {κ₁ κ₂ eps w : ℝ} (heps : eps ≠ 0) (hw1 : 1 ≤ w) :
    curvatureRootPoly κ₁ κ₂ eps w = 0 ↔ w = curvatureRootCoshSq κ₁ κ₂ eps := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, curvatureRootPoly_rootW κ₁ κ₂ heps]⟩
  rcases lt_trichotomy w (curvatureRootCoshSq κ₁ κ₂ eps) with hlt | heq | hgt
  · linarith [curvatureRootPoly_pos_of_mem_Ico heps hw1 hlt]
  · exact heq
  · linarith [curvatureRootPoly_neg_of_gt heps hgt]

private lemma curvatureRootPoly_pos_iff {κ₁ κ₂ eps w : ℝ} (heps : eps ≠ 0) (hw1 : 1 ≤ w) :
    0 < curvatureRootPoly κ₁ κ₂ eps w ↔ w < curvatureRootCoshSq κ₁ κ₂ eps := by
  refine ⟨fun h ↦ ?_, curvatureRootPoly_pos_of_mem_Ico heps hw1⟩
  rcases lt_trichotomy w (curvatureRootCoshSq κ₁ κ₂ eps) with hlt | heq | hgt
  · exact hlt
  · rw [heq, curvatureRootPoly_rootW κ₁ κ₂ heps] at h
    exact absurd h (lt_irrefl 0)
  · linarith [curvatureRootPoly_neg_of_gt heps hgt]

private lemma curvatureRootPoly_neg_iff {κ₁ κ₂ eps w : ℝ} (heps : eps ≠ 0) (hw1 : 1 ≤ w) :
    curvatureRootPoly κ₁ κ₂ eps w < 0 ↔ curvatureRootCoshSq κ₁ κ₂ eps < w := by
  refine ⟨fun h ↦ ?_, curvatureRootPoly_neg_of_gt heps⟩
  rcases lt_trichotomy w (curvatureRootCoshSq κ₁ κ₂ eps) with hlt | heq | hgt
  · linarith [curvatureRootPoly_pos_of_mem_Ico heps hw1 hlt]
  · rw [heq, curvatureRootPoly_rootW κ₁ κ₂ heps] at h
    exact absurd h (lt_irrefl 0)
  · exact hgt

private lemma cosh_arcosh_rootW_sq (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    Real.cosh (Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)) ^ 2 =
      curvatureRootCoshSq κ₁ κ₂ eps := by
  have hw1 : 1 < curvatureRootCoshSq κ₁ κ₂ eps := one_lt_rootW κ₁ κ₂ heps
  have hsqrt1 : 1 ≤ √(curvatureRootCoshSq κ₁ κ₂ eps) := Real.one_le_sqrt.mpr hw1.le
  rw [Real.cosh_arcosh hsqrt1, Real.sq_sqrt (by positivity)]

private lemma arcosh_rootW_pos (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    0 < Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
  have hw1 : 1 < curvatureRootCoshSq κ₁ κ₂ eps := one_lt_rootW κ₁ κ₂ heps
  have hsqrt1 : 1 < √(curvatureRootCoshSq κ₁ κ₂ eps) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hw1
  exact Real.arcosh_pos hsqrt1

private lemma cosh_sq_lt_rootW_iff (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) (u : ℝ) :
    Real.cosh u ^ 2 < curvatureRootCoshSq κ₁ κ₂ eps ↔
      -Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) < u ∧
        u < Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
  set uStar : ℝ := Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)
  have huStar : 0 < uStar := arcosh_rootW_pos κ₁ κ₂ heps
  have hsq : Real.cosh uStar ^ 2 = curvatureRootCoshSq κ₁ κ₂ eps := cosh_arcosh_rootW_sq κ₁ κ₂ heps
  nth_rw 1 [← hsq]
  rw [sq_lt_sq, abs_of_pos (Real.cosh_pos u), abs_of_pos (Real.cosh_pos uStar), ← Real.cosh_abs u]
  have habs_cosh : Real.cosh |u| < Real.cosh uStar ↔ |u| < uStar := by
    rw [← Real.arcosh_lt_arcosh (Real.cosh_pos |u|) (Real.cosh_pos uStar),
      Real.arcosh_cosh (abs_nonneg u), Real.arcosh_cosh huStar.le]
  rw [habs_cosh, abs_lt]

private lemma cosh_sq_eq_rootW_iff (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) (u : ℝ) :
    Real.cosh u ^ 2 = curvatureRootCoshSq κ₁ κ₂ eps ↔
      u = -Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) ∨
        u = Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
  set uStar : ℝ := Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)
  have huStar : 0 < uStar := arcosh_rootW_pos κ₁ κ₂ heps
  have hsq : Real.cosh uStar ^ 2 = curvatureRootCoshSq κ₁ κ₂ eps := cosh_arcosh_rootW_sq κ₁ κ₂ heps
  nth_rw 1 [← hsq]
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_pos (Real.cosh_pos u),
    abs_of_pos (Real.cosh_pos uStar), ← Real.cosh_abs u]
  have habs_cosh : Real.cosh |u| = Real.cosh uStar ↔ |u| = uStar := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have har := congrArg Real.arcosh h
    rwa [Real.arcosh_cosh (abs_nonneg u), Real.arcosh_cosh huStar.le] at har
  rw [habs_cosh, abs_eq huStar.le, eq_comm (a := u), or_comm]

private lemma rootW_lt_cosh_sq_iff (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) (u : ℝ) :
    curvatureRootCoshSq κ₁ κ₂ eps < Real.cosh u ^ 2 ↔
      u < -Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) ∨
        Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) < u := by
  set uStar : ℝ := Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)
  have huStar : 0 < uStar := arcosh_rootW_pos κ₁ κ₂ heps
  have hsq : Real.cosh uStar ^ 2 = curvatureRootCoshSq κ₁ κ₂ eps := cosh_arcosh_rootW_sq κ₁ κ₂ heps
  nth_rw 1 [← hsq]
  rw [sq_lt_sq, abs_of_pos (Real.cosh_pos uStar), abs_of_pos (Real.cosh_pos u), ← Real.cosh_abs u]
  have habs_cosh : Real.cosh uStar < Real.cosh |u| ↔ uStar < |u| := by
    rw [← Real.arcosh_lt_arcosh (Real.cosh_pos uStar) (Real.cosh_pos |u|),
      Real.arcosh_cosh huStar.le, Real.arcosh_cosh (abs_nonneg u)]
  rw [habs_cosh, lt_abs, lt_neg, or_comm]

/-- Complete characterization of the roots of `curvatureRootFun` for `eps ≠ 0` as
`lowerCurvatureRho` (`ρ⁻`) and `upperCurvatureRho` (`ρ⁺`). -/
theorem curvatureRootFun_eq_zero_iff (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    curvatureRootFun κ₁ κ₂ eps η ρ = 0 ↔
      ρ = lowerCurvatureRho κ₁ κ₂ eps η ∨ ρ = upperCurvatureRho κ₁ κ₂ eps η := by
  have h1 : 1 ≤ Real.cosh ((ρ - η) / eps) ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh ((ρ - η) / eps)) 2
  rw [curvatureRootFun_eq_poly, curvatureRootPoly_eq_zero_iff heps h1,
    cosh_sq_eq_rootW_iff κ₁ κ₂ heps ((ρ - η) / eps),
    lowerCurvatureRho_eq, upperCurvatureRho_eq]
  have hlo : (ρ - η) / eps = -Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) ↔
      ρ = η - eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
    rw [div_eq_iff heps]
    constructor <;> intro h <;> linarith
  have hhi : (ρ - η) / eps = Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) ↔
      ρ = η + eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
    rw [div_eq_iff heps]
    constructor <;> intro h <;> linarith
  rw [hlo, hhi]

private lemma curvatureRootFun_pos_iff {κ₁ κ₂ eps : ℝ} (heps : 0 < eps) (η ρ : ℝ) :
    0 < curvatureRootFun κ₁ κ₂ eps η ρ ↔
      lowerCurvatureRho κ₁ κ₂ eps η < ρ ∧ ρ < upperCurvatureRho κ₁ κ₂ eps η := by
  have h1 : 1 ≤ Real.cosh ((ρ - η) / eps) ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh ((ρ - η) / eps)) 2
  rw [curvatureRootFun_eq_poly, curvatureRootPoly_pos_iff heps.ne' h1,
    cosh_sq_lt_rootW_iff κ₁ κ₂ heps.ne' ((ρ - η) / eps),
    lowerCurvatureRho_eq, upperCurvatureRho_eq, lt_div_iff₀ heps, div_lt_iff₀ heps]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma curvatureRootFun_neg_iff {κ₁ κ₂ eps : ℝ} (heps : 0 < eps) (η ρ : ℝ) :
    curvatureRootFun κ₁ κ₂ eps η ρ < 0 ↔
      ρ < lowerCurvatureRho κ₁ κ₂ eps η ∨ upperCurvatureRho κ₁ κ₂ eps η < ρ := by
  have h1 : 1 ≤ Real.cosh ((ρ - η) / eps) ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh ((ρ - η) / eps)) 2
  rw [curvatureRootFun_eq_poly, curvatureRootPoly_neg_iff heps.ne' h1,
    rootW_lt_cosh_sq_iff κ₁ κ₂ heps.ne' ((ρ - η) / eps),
    lowerCurvatureRho_eq, upperCurvatureRho_eq, div_lt_iff₀ heps, lt_div_iff₀ heps]
  constructor <;> rintro (h | h)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by nlinarith)

/-- Strict inequality `lowerCurvatureRho κ₁ κ₂ eps η < η` (`ρ⁻ < η`) for `0 < eps`. -/
theorem lowerCurvatureRho_lt_eta (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : 0 < eps) (η : ℝ) :
    lowerCurvatureRho κ₁ κ₂ eps η < η := by
  rw [lowerCurvatureRho_eq]
  linarith [mul_pos heps (arcosh_rootW_pos κ₁ κ₂ heps.ne')]

/-- Strict inequality `η < upperCurvatureRho κ₁ κ₂ eps η` (`η < ρ⁺`) for `0 < eps`. -/
theorem eta_lt_upperCurvatureRho (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : 0 < eps) (η : ℝ) :
    η < upperCurvatureRho κ₁ κ₂ eps η := by
  rw [upperCurvatureRho_eq]
  linarith [mul_pos heps (arcosh_rootW_pos κ₁ κ₂ heps.ne')]

/-- Strict ordering `lowerCurvatureRho κ₁ κ₂ eps η < upperCurvatureRho κ₁ κ₂ eps η` (`ρ⁻ < ρ⁺`)
for `0 < eps`. -/
theorem lowerCurvatureRho_lt_upperCurvatureRho (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : 0 < eps) (η : ℝ) :
    lowerCurvatureRho κ₁ κ₂ eps η < upperCurvatureRho κ₁ κ₂ eps η :=
  (lowerCurvatureRho_lt_eta κ₁ κ₂ heps η).trans (eta_lt_upperCurvatureRho κ₁ κ₂ heps η)

/-- Reflection symmetry `ρ⁻ + ρ⁺ = 2 * η` of the maximal-curvature densities around `η`. -/
theorem upperCurvatureRho_add_lowerCurvatureRho (κ₁ κ₂ eps η : ℝ) :
    lowerCurvatureRho κ₁ κ₂ eps η + upperCurvatureRho κ₁ κ₂ eps η = 2 * η := by
  rw [lowerCurvatureRho_eq, upperCurvatureRho_eq]
  ring

/-- Strict lower bound `κ₁ < lowerCurvatureLevel κ₁ κ₂ eps η` (`κ₁ < L⁻`) when `κ₁ < κ₂` and
`0 < eps`. -/
theorem canonicalKappa1_lt_lowerCurvatureLevel
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    κ₁ < lowerCurvatureLevel κ₁ κ₂ eps η :=
  convExchange_gt_left hκ heps η (lowerCurvatureRho κ₁ κ₂ eps η)

/-- Strict midpoint bound `lowerCurvatureLevel κ₁ κ₂ eps η < (κ₁ + κ₂) / 2` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem lowerCurvatureLevel_lt_midpoint
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    lowerCurvatureLevel κ₁ κ₂ eps η < (κ₁ + κ₂) / 2 := by
  rw [lowerCurvatureLevel_def, ← convExchange_at_eta κ₁ κ₂ eps η]
  exact strictMono_convExchange hκ heps η (lowerCurvatureRho_lt_eta κ₁ κ₂ heps η)

/-- Strict midpoint bound `(κ₁ + κ₂) / 2 < upperCurvatureLevel κ₁ κ₂ eps η` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem midpoint_lt_upperCurvatureLevel
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    (κ₁ + κ₂) / 2 < upperCurvatureLevel κ₁ κ₂ eps η := by
  rw [upperCurvatureLevel_def, ← convExchange_at_eta κ₁ κ₂ eps η]
  exact strictMono_convExchange hκ heps η (eta_lt_upperCurvatureRho κ₁ κ₂ heps η)

/-- Strict upper bound `upperCurvatureLevel κ₁ κ₂ eps η < κ₂` (`L⁺ < κ₂`) when `κ₁ < κ₂` and
`0 < eps`. -/
theorem upperCurvatureLevel_lt_canonicalKappa2
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    upperCurvatureLevel κ₁ κ₂ eps η < κ₂ :=
  convExchange_lt_right hκ heps η (upperCurvatureRho κ₁ κ₂ eps η)

/-- Strict ordering `lowerCurvatureLevel κ₁ κ₂ eps η < upperCurvatureLevel κ₁ κ₂ eps η`
(`L⁻ < L⁺`) when `κ₁ < κ₂` and `0 < eps`. -/
theorem lowerCurvatureLevel_lt_upperCurvatureLevel
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    lowerCurvatureLevel κ₁ κ₂ eps η < upperCurvatureLevel κ₁ κ₂ eps η :=
  (lowerCurvatureLevel_lt_midpoint hκ heps η).trans (midpoint_lt_upperCurvatureLevel hκ heps η)

/-- Odd-reflection level symmetry `L⁻ + L⁺ = κ₁ + κ₂` of the switching boundary levels. -/
theorem lowerCurvatureLevel_add_upperCurvatureLevel (κ₁ κ₂ eps η : ℝ) :
    lowerCurvatureLevel κ₁ κ₂ eps η + upperCurvatureLevel κ₁ κ₂ eps η = κ₁ + κ₂ := by
  rw [lowerCurvatureLevel_def, upperCurvatureLevel_def,
    lowerCurvatureRho_eq, upperCurvatureRho_eq, add_comm]
  exact convExchange_symmetry κ₁ κ₂ eps η
    (eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps))

private lemma graphCurvature_deriv_prefactor_neg
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η r : ℝ) :
    (κ₁ - κ₂) / (16 * eps ^ 5 * Real.cosh ((r - η) / eps) ^ 8 *
      (1 + convExchangeDeriv1 κ₁ κ₂ eps η r ^ 2) ^ (5 / 2 : ℝ)) < 0 := by
  have hnum : κ₁ - κ₂ < 0 := sub_neg.mpr hκ
  have hcosh : 0 < Real.cosh ((r - η) / eps) ^ 8 := pow_pos (Real.cosh_pos _) 8
  have hrpow : 0 < (1 + convExchangeDeriv1 κ₁ κ₂ eps η r ^ 2) ^ (5 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 16 * eps ^ 5 * Real.cosh ((r - η) / eps) ^ 8 *
      (1 + convExchangeDeriv1 κ₁ κ₂ eps η r ^ 2) ^ (5 / 2 : ℝ) := by
    positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- **Strict global maximum of signed curvature**: for `κ₁ < κ₂` and `0 < eps`, `graphCurvature`
attains its unique strict global maximum over `ℝ` at `ρ = lowerCurvatureRho κ₁ κ₂ eps η`. -/
theorem graphCurvature_lt_at_lowerCurvatureRho
    {κ₁ κ₂ eps η ρ : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    (hρ : ρ ≠ lowerCurvatureRho κ₁ κ₂ eps η) :
    graphCurvature κ₁ κ₂ eps η ρ <
      graphCurvature κ₁ κ₂ eps η (lowerCurvatureRho κ₁ κ₂ eps η) := by
  let g : ℝ → ℝ := graphCurvature κ₁ κ₂ eps η
  let ρm : ℝ := lowerCurvatureRho κ₁ κ₂ eps η
  let ρp : ℝ := upperCurvatureRho κ₁ κ₂ eps η
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_graphCurvature κ₁ κ₂ eps η r heps.ne').differentiableAt.continuousAt
  rcases lt_or_gt_of_ne hρ with hlt | hgt
  · have hmono : StrictMonoOn g (Set.Iic ρm) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic ρm) hcont.continuousOn fun x hx ↦ ?_
      rw [interior_Iic, Set.mem_Iio] at hx
      rw [deriv_graphCurvature κ₁ κ₂ eps η x heps.ne']
      have hpre := graphCurvature_deriv_prefactor_neg hκ heps η x
      have hroot : curvatureRootFun κ₁ κ₂ eps η x < 0 :=
        (curvatureRootFun_neg_iff heps η x).mpr (Or.inl hx)
      exact mul_pos_of_neg_of_neg hpre hroot
    exact hmono (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
  · rcases le_or_gt ρ ρp with hle | hgt_p
    · have hpm : ρm ≤ ρp := (lowerCurvatureRho_lt_upperCurvatureRho κ₁ κ₂ heps η).le
      have hanti : StrictAntiOn g (Set.Icc ρm ρp) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc ρm ρp) hcont.continuousOn fun x hx ↦ ?_
        rw [interior_Icc, Set.mem_Ioo] at hx
        rw [deriv_graphCurvature κ₁ κ₂ eps η x heps.ne']
        have hpre := graphCurvature_deriv_prefactor_neg hκ heps η x
        have hroot : 0 < curvatureRootFun κ₁ κ₂ eps η x :=
          (curvatureRootFun_pos_iff heps η x).mpr hx
        exact mul_neg_of_neg_of_pos hpre hroot
      exact hanti ⟨le_rfl, hpm⟩ ⟨hgt.le, hle⟩ hgt
    · have hη_p : η < ρ := (eta_lt_upperCurvatureRho κ₁ κ₂ heps η).trans hgt_p
      have hρ_neg : g ρ < 0 := graphCurvature_neg_of_gt hκ heps hη_p
      have hρm_pos : 0 < g ρm :=
        graphCurvature_pos_of_lt hκ heps (lowerCurvatureRho_lt_eta κ₁ κ₂ heps η)
      exact hρ_neg.trans hρm_pos

/-- **Strict global minimum of signed curvature**: for `κ₁ < κ₂` and `0 < eps`, `graphCurvature`
attains its unique strict global minimum over `ℝ` at `ρ = upperCurvatureRho κ₁ κ₂ eps η`. -/
theorem at_upperCurvatureRho_lt_graphCurvature
    {κ₁ κ₂ eps η ρ : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    (hρ : ρ ≠ upperCurvatureRho κ₁ κ₂ eps η) :
    graphCurvature κ₁ κ₂ eps η (upperCurvatureRho κ₁ κ₂ eps η) <
      graphCurvature κ₁ κ₂ eps η ρ := by
  let δ : ℝ := ρ - η
  let δStar : ℝ := upperCurvatureRho κ₁ κ₂ eps η - η
  have hsum : lowerCurvatureRho κ₁ κ₂ eps η + upperCurvatureRho κ₁ κ₂ eps η = 2 * η :=
    upperCurvatureRho_add_lowerCurvatureRho κ₁ κ₂ eps η
  have hη_sub : η - δStar = lowerCurvatureRho κ₁ κ₂ eps η := by
    dsimp [δStar]
    linarith
  have hne : η - δ ≠ lowerCurvatureRho κ₁ κ₂ eps η := by
    rw [← hη_sub]
    intro heq
    apply hρ
    dsimp [δ, δStar] at heq
    linarith
  have hlt := graphCurvature_lt_at_lowerCurvatureRho hκ heps hne
  rw [← hη_sub, graphCurvature_antisymmetry, graphCurvature_antisymmetry] at hlt
  have h1 : η + δ = ρ := by dsimp [δ]; ring
  have h2 : η + δStar = upperCurvatureRho κ₁ κ₂ eps η := by dsimp [δStar]; ring
  rw [h1, h2] at hlt
  linarith

end MaximalCurvature

/-! ## 4. Singular Asymptotics as `ε → 0⁺` -/

section Asymptotics

private lemma curvatureRootCoshSq_lt_upper (κ₁ κ₂ : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    curvatureRootCoshSq κ₁ κ₂ eps < 2 + |κ₁ - κ₂| / |eps| := by
  let b : ℝ := 2 + |κ₁ - κ₂| / |eps|
  have hPb : curvatureRootPoly κ₁ κ₂ eps b < 0 := by
    have hle := curvatureRootPoly_at_upper κ₁ κ₂ heps
    have he2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
    linarith
  rcases lt_trichotomy (curvatureRootCoshSq κ₁ κ₂ eps) b with hlt | heq | hgt
  · exact hlt
  · rw [← heq, curvatureRootPoly_rootW κ₁ κ₂ heps] at hPb
    exact absurd hPb (lt_irrefl 0)
  · have h1 : 1 ≤ b := by
      have hnonneg : 0 ≤ |κ₁ - κ₂| / |eps| := by positivity
      dsimp [b]
      linarith
    linarith [curvatureRootPoly_pos_of_mem_Ico heps h1 hgt]

private lemma lower_lt_curvatureRootCoshSq {κ₁ κ₂ : ℝ} (hκ : κ₁ ≠ κ₂) {eps : ℝ}
    (heps : 0 < eps) (heps_lt : eps < |κ₁ - κ₂| / 2) :
    |κ₁ - κ₂| / (2 * eps) < curvatureRootCoshSq κ₁ κ₂ eps := by
  let Δ : ℝ := |κ₁ - κ₂|
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hκ)
  let a : ℝ := Δ / (2 * eps)
  have ha1 : 1 < a := by
    dsimp [a, Δ]
    rw [one_lt_div (mul_pos two_pos heps)]
    linarith
  have hPa : 0 < curvatureRootPoly κ₁ κ₂ eps a := by
    have heq : curvatureRootPoly κ₁ κ₂ eps a = 4 * Δ ^ 3 / eps := by
      dsimp [a, Δ]
      rw [curvatureRootPoly, ← sq_abs (κ₁ - κ₂)]
      change -32 * eps ^ 2 * (|κ₁ - κ₂| / (2 * eps)) ^ 3 +
          48 * eps ^ 2 * (|κ₁ - κ₂| / (2 * eps)) ^ 2 +
          16 * |κ₁ - κ₂| ^ 2 * (|κ₁ - κ₂| / (2 * eps)) - 12 * |κ₁ - κ₂| ^ 2 =
        4 * |κ₁ - κ₂| ^ 3 / eps
      field_simp [heps.ne']
      ring
    rw [heq]
    positivity
  rcases lt_trichotomy a (curvatureRootCoshSq κ₁ κ₂ eps) with hlt | heq | hgt
  · exact hlt
  · rw [heq, curvatureRootPoly_rootW κ₁ κ₂ heps.ne'] at hPa
    exact absurd hPa (lt_irrefl 0)
  · linarith [curvatureRootPoly_neg_of_gt heps.ne' hgt]

private lemma tendsto_eps_mul_arcosh_curvatureRootCoshSq_zero (κ₁ κ₂ : ℝ) :
    Tendsto (fun eps ↦ eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)) (𝓝[>] 0) (𝓝 0) := by
  let Δ : ℝ := |κ₁ - κ₂|
  have hΔ : 0 ≤ Δ := abs_nonneg _
  have h_ev : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      0 ≤ eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) ∧
      eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) ≤ 2 * √(2 + Δ) * √eps := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with eps heps
    rcases heps with ⟨heps0, heps1⟩
    have hw1 : 1 < curvatureRootCoshSq κ₁ κ₂ eps := one_lt_rootW κ₁ κ₂ heps0.ne'
    have hx1 : 1 ≤ √(curvatureRootCoshSq κ₁ κ₂ eps) := Real.one_le_sqrt.mpr hw1.le
    have harcosh_nonneg : 0 ≤ Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) :=
      Real.arcosh_nonneg hx1
    refine ⟨mul_nonneg heps0.le harcosh_nonneg, ?_⟩
    have hw_upp : curvatureRootCoshSq κ₁ κ₂ eps ≤ (2 + Δ) / eps := by
      have h1 : curvatureRootCoshSq κ₁ κ₂ eps < 2 + Δ / |eps| :=
        curvatureRootCoshSq_lt_upper κ₁ κ₂ heps0.ne'
      rw [abs_of_pos heps0] at h1
      have h2 : 2 ≤ 2 / eps := (le_div_iff₀ heps0).mpr (by linarith)
      have h3 : 2 + Δ / eps ≤ (2 + Δ) / eps := by
        rw [add_div]
        linarith
      exact h1.le.trans h3
    let x : ℝ := √(curvatureRootCoshSq κ₁ κ₂ eps)
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have harcosh_le : Real.arcosh x ≤ 2 * x := by
      rw [Real.arcosh]
      have hsqrt_le : √(x ^ 2 - 1) ≤ x := by
        have h1 : x ^ 2 - 1 ≤ x ^ 2 := by linarith
        simpa [Real.sqrt_sq hx_pos.le] using Real.sqrt_le_sqrt h1
      have hlog1 : Real.log (x + √(x ^ 2 - 1)) ≤ Real.log (2 * x) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog2 : Real.log (2 * x) ≤ 2 * x - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have hx_le : x ≤ √(2 + Δ) / √eps := by
      dsimp [x]
      rw [← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt hw_upp
    have hsqrt_eps_pos : 0 < √eps := Real.sqrt_pos.mpr heps0
    have hmul_le : eps * Real.arcosh x ≤ eps * (2 * (√(2 + Δ) / √eps)) :=
      mul_le_mul_of_nonneg_left (harcosh_le.trans (by linarith)) heps0.le
    have hsimp : eps * (2 * (√(2 + Δ) / √eps)) = 2 * √(2 + Δ) * √eps := by
      field_simp [hsqrt_eps_pos.ne']
      rw [Real.sq_sqrt heps0.le]
    exact hmul_le.trans_eq hsimp
  have h_lim : Tendsto (fun eps : ℝ ↦ 2 * √(2 + Δ) * √eps) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa using hsqrt.const_mul (2 * √(2 + Δ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- Convergence `ρ⁻(ε) → η` as `ε → 0⁺`. -/
theorem tendsto_lowerCurvatureRho_zero (κ₁ κ₂ η : ℝ) :
    Tendsto (fun eps ↦ lowerCurvatureRho κ₁ κ₂ eps η) (𝓝[>] 0) (𝓝 η) := by
  have heq : (fun eps ↦ lowerCurvatureRho κ₁ κ₂ eps η) =
      fun eps ↦ η - eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) :=
    funext (lowerCurvatureRho_eq κ₁ κ₂ · η)
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_eps_mul_arcosh_curvatureRootCoshSq_zero κ₁ κ₂)

/-- Convergence `ρ⁺(ε) → η` as `ε → 0⁺`. -/
theorem tendsto_upperCurvatureRho_zero (κ₁ κ₂ η : ℝ) :
    Tendsto (fun eps ↦ upperCurvatureRho κ₁ κ₂ eps η) (𝓝[>] 0) (𝓝 η) := by
  have heq : (fun eps ↦ upperCurvatureRho κ₁ κ₂ eps η) =
      fun eps ↦ η + eps * Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) :=
    funext (upperCurvatureRho_eq κ₁ κ₂ · η)
  rw [heq]
  simpa using tendsto_const_nhds.add (tendsto_eps_mul_arcosh_curvatureRootCoshSq_zero κ₁ κ₂)

private lemma tendsto_arcosh_curvatureRootCoshSq_atTop {κ₁ κ₂ : ℝ} (hκ : κ₁ ≠ κ₂) :
    Tendsto (fun eps ↦ Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps)) (𝓝[>] 0) atTop := by
  let Δ : ℝ := |κ₁ - κ₂|
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hκ)
  have h_ev_w : ∀ᶠ eps : ℝ in 𝓝[>] 0, Δ / (2 * eps) ≤ curvatureRootCoshSq κ₁ κ₂ eps := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hΔ)] with eps heps
    exact (lower_lt_curvatureRootCoshSq hκ heps.1 heps.2).le
  have h_lim_div : Tendsto (fun eps : ℝ ↦ Δ / (2 * eps)) (𝓝[>] 0) atTop := by
    have heq : (fun eps : ℝ ↦ Δ / (2 * eps)) = fun eps : ℝ ↦ (Δ / 2) * eps⁻¹ := by
      ext eps; ring
    rw [heq]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hΔ)
  have h_curvatureRootCoshSq :
      Tendsto (fun eps ↦ curvatureRootCoshSq κ₁ κ₂ eps) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) h_ev_w h_lim_div
  have h_sqrt : Tendsto (fun eps ↦ √(curvatureRootCoshSq κ₁ κ₂ eps)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp h_curvatureRootCoshSq
  have h_log : Tendsto (fun eps ↦ Real.log √(curvatureRootCoshSq κ₁ κ₂ eps)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp h_sqrt
  have h_ev_le : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      Real.log √(curvatureRootCoshSq κ₁ κ₂ eps) ≤
        Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    have hw1 : 1 < curvatureRootCoshSq κ₁ κ₂ eps := one_lt_rootW κ₁ κ₂ heps.ne'
    have hx1 : 1 ≤ √(curvatureRootCoshSq κ₁ κ₂ eps) := Real.one_le_sqrt.mpr hw1.le
    have hx_pos : 0 < √(curvatureRootCoshSq κ₁ κ₂ eps) := lt_of_lt_of_le zero_lt_one hx1
    rw [Real.arcosh]
    exact Real.log_le_log hx_pos
      (by linarith [Real.sqrt_nonneg (√(curvatureRootCoshSq κ₁ κ₂ eps) ^ 2 - 1)])
  exact tendsto_atTop_mono' (𝓝[>] 0) h_ev_le h_log

/-- Singular limit `L⁻(ε) → κ₁` as `ε → 0⁺`. -/
theorem tendsto_lowerCurvatureLevel_zero (κ₁ κ₂ η : ℝ) :
    Tendsto (fun eps ↦ lowerCurvatureLevel κ₁ κ₂ eps η) (𝓝[>] 0) (𝓝 κ₁) := by
  by_cases hκ : κ₁ = κ₂
  · subst hκ
    have heq : (fun eps ↦ lowerCurvatureLevel κ₁ κ₁ eps η) = fun _ ↦ κ₁ :=
      funext fun eps ↦ convExchange_self κ₁ eps η (lowerCurvatureRho κ₁ κ₁ eps η)
    rw [heq]
    exact tendsto_const_nhds
  · have harg_eq : (fun eps ↦ (lowerCurvatureRho κ₁ κ₂ eps η - η) / eps) =ᶠ[𝓝[>] 0]
        fun eps ↦ -Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
      filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      rw [lowerCurvatureRho_eq]
      field_simp [heps.ne']
      ring
    have harg : Tendsto (fun eps ↦ (lowerCurvatureRho κ₁ κ₂ eps η - η) / eps)
        (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp
        (tendsto_arcosh_curvatureRootCoshSq_atTop hκ)).congr' harg_eq.symm
    have htanh : Tendsto
        (fun eps ↦ Real.tanh ((lowerCurvatureRho κ₁ κ₂ eps η - η) / eps)) (𝓝[>] 0) (𝓝 (-1)) :=
      Real.tendsto_tanh_atBot.comp harg
    have hlim : Tendsto
        (fun eps ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) *
          (1 + Real.tanh ((lowerCurvatureRho κ₁ κ₂ eps η - η) / eps)))
        (𝓝[>] 0) (𝓝 (κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + (-1)))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add htanh))
    simpa [lowerCurvatureLevel_def, convExchange_def] using hlim

/-- Singular limit `L⁺(ε) → κ₂` as `ε → 0⁺`. -/
theorem tendsto_upperCurvatureLevel_zero (κ₁ κ₂ η : ℝ) :
    Tendsto (fun eps ↦ upperCurvatureLevel κ₁ κ₂ eps η) (𝓝[>] 0) (𝓝 κ₂) := by
  by_cases hκ : κ₁ = κ₂
  · subst hκ
    have heq : (fun eps ↦ upperCurvatureLevel κ₁ κ₁ eps η) = fun _ ↦ κ₁ :=
      funext fun eps ↦ convExchange_self κ₁ eps η (upperCurvatureRho κ₁ κ₁ eps η)
    rw [heq]
    exact tendsto_const_nhds
  · have harg_eq : (fun eps ↦ (upperCurvatureRho κ₁ κ₂ eps η - η) / eps) =ᶠ[𝓝[>] 0]
        fun eps ↦ Real.arcosh √(curvatureRootCoshSq κ₁ κ₂ eps) := by
      filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      rw [upperCurvatureRho_eq]
      field_simp [heps.ne']
      ring
    have harg : Tendsto (fun eps ↦ (upperCurvatureRho κ₁ κ₂ eps η - η) / eps)
        (𝓝[>] 0) atTop :=
      (tendsto_arcosh_curvatureRootCoshSq_atTop hκ).congr' harg_eq.symm
    have htanh : Tendsto
        (fun eps ↦ Real.tanh ((upperCurvatureRho κ₁ κ₂ eps η - η) / eps)) (𝓝[>] 0) (𝓝 1) :=
      Real.tendsto_tanh_atTop.comp harg
    have hlim : Tendsto
        (fun eps ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) *
          (1 + Real.tanh ((upperCurvatureRho κ₁ κ₂ eps η - η) / eps)))
        (𝓝[>] 0) (𝓝 (κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + 1))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add htanh))
    have heq : (fun eps ↦ upperCurvatureLevel κ₁ κ₂ eps η) =
        fun eps ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) *
          (1 + Real.tanh ((upperCurvatureRho κ₁ κ₂ eps η - η) / eps)) := by
      ext eps
      rw [upperCurvatureLevel_def, convExchange_def]
    rw [heq]
    convert hlim using 2
    ring

end Asymptotics

/-! ## 5. Phase-Space Partition into Deep-(De)coupling and Switching Zones -/

section PhaseSpaceZones

/-- Deep-decoupling zone `R₁ = {z ∈ ℝ² | K_ε(z) < L⁻}` of the planar phase space. -/
def zoneR1 (κ₁ κ₂ eps η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | convExchange2D κ₁ κ₂ eps η z < lowerCurvatureLevel κ₁ κ₂ eps η}

/-- Defining equation for `zoneR1`. -/
theorem zoneR1_def (κ₁ κ₂ eps η : ℝ) :
    zoneR1 κ₁ κ₂ eps η =
      {z | convExchange2D κ₁ κ₂ eps η z < lowerCurvatureLevel κ₁ κ₂ eps η} := rfl

/-- Membership characterization for `zoneR1`. -/
@[simp, grind =]
theorem mem_zoneR1_iff {κ₁ κ₂ eps η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ zoneR1 κ₁ κ₂ eps η ↔
      convExchange2D κ₁ κ₂ eps η z < lowerCurvatureLevel κ₁ κ₂ eps η := Iff.rfl

/-- Switching zone `S = {z ∈ ℝ² | L⁻ < K_ε(z) < L⁺}` of the planar phase space. -/
def zoneS (κ₁ κ₂ eps η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | lowerCurvatureLevel κ₁ κ₂ eps η < convExchange2D κ₁ κ₂ eps η z ∧
    convExchange2D κ₁ κ₂ eps η z < upperCurvatureLevel κ₁ κ₂ eps η}

/-- Defining equation for `zoneS`. -/
theorem zoneS_def (κ₁ κ₂ eps η : ℝ) :
    zoneS κ₁ κ₂ eps η =
      {z | lowerCurvatureLevel κ₁ κ₂ eps η < convExchange2D κ₁ κ₂ eps η z ∧
        convExchange2D κ₁ κ₂ eps η z < upperCurvatureLevel κ₁ κ₂ eps η} := rfl

/-- Membership characterization for `zoneS`. -/
@[simp, grind =]
theorem mem_zoneS_iff {κ₁ κ₂ eps η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ zoneS κ₁ κ₂ eps η ↔
      lowerCurvatureLevel κ₁ κ₂ eps η < convExchange2D κ₁ κ₂ eps η z ∧
      convExchange2D κ₁ κ₂ eps η z < upperCurvatureLevel κ₁ κ₂ eps η := Iff.rfl

/-- Deep-coupling zone `R₂ = {z ∈ ℝ² | L⁺ < K_ε(z)}` of the planar phase space. -/
def zoneR2 (κ₁ κ₂ eps η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | upperCurvatureLevel κ₁ κ₂ eps η < convExchange2D κ₁ κ₂ eps η z}

/-- Defining equation for `zoneR2`. -/
theorem zoneR2_def (κ₁ κ₂ eps η : ℝ) :
    zoneR2 κ₁ κ₂ eps η =
      {z | upperCurvatureLevel κ₁ κ₂ eps η < convExchange2D κ₁ κ₂ eps η z} := rfl

/-- Membership characterization for `zoneR2`. -/
@[simp, grind =]
theorem mem_zoneR2_iff {κ₁ κ₂ eps η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ zoneR2 κ₁ κ₂ eps η ↔
      upperCurvatureLevel κ₁ κ₂ eps η < convExchange2D κ₁ κ₂ eps η z := Iff.rfl

/-- Lower switching boundary line `Σ⁻ = {z ∈ ℝ² | K_ε(z) = L⁻}` separating `R₁` and `S`. -/
def switchingBoundaryLower (κ₁ κ₂ eps η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | convExchange2D κ₁ κ₂ eps η z = lowerCurvatureLevel κ₁ κ₂ eps η}

/-- Defining equation for `switchingBoundaryLower`. -/
theorem switchingBoundaryLower_def (κ₁ κ₂ eps η : ℝ) :
    switchingBoundaryLower κ₁ κ₂ eps η =
      {z | convExchange2D κ₁ κ₂ eps η z = lowerCurvatureLevel κ₁ κ₂ eps η} := rfl

/-- Membership characterization for `switchingBoundaryLower`. -/
@[simp, grind =]
theorem mem_switchingBoundaryLower_iff {κ₁ κ₂ eps η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingBoundaryLower κ₁ κ₂ eps η ↔
      convExchange2D κ₁ κ₂ eps η z = lowerCurvatureLevel κ₁ κ₂ eps η := Iff.rfl

/-- Upper switching boundary line `Σ⁺ = {z ∈ ℝ² | K_ε(z) = L⁺}` separating `S` and `R₂`. -/
def switchingBoundaryUpper (κ₁ κ₂ eps η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | convExchange2D κ₁ κ₂ eps η z = upperCurvatureLevel κ₁ κ₂ eps η}

/-- Defining equation for `switchingBoundaryUpper`. -/
theorem switchingBoundaryUpper_def (κ₁ κ₂ eps η : ℝ) :
    switchingBoundaryUpper κ₁ κ₂ eps η =
      {z | convExchange2D κ₁ κ₂ eps η z = upperCurvatureLevel κ₁ κ₂ eps η} := rfl

/-- Membership characterization for `switchingBoundaryUpper`. -/
@[simp, grind =]
theorem mem_switchingBoundaryUpper_iff {κ₁ κ₂ eps η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingBoundaryUpper κ₁ κ₂ eps η ↔
      convExchange2D κ₁ κ₂ eps η z = upperCurvatureLevel κ₁ κ₂ eps η := Iff.rfl

/-- Density characterization `z ∈ zoneR1 κ₁ κ₂ eps η ↔ density z < ρ⁻` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem mem_zoneR1_iff_density_lt {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ zoneR1 κ₁ κ₂ eps η ↔ density z < lowerCurvatureRho κ₁ κ₂ eps η := by
  rw [mem_zoneR1_iff, convExchange2D_def, lowerCurvatureLevel_def]
  exact (strictMono_convExchange hκ heps η).lt_iff_lt

/-- Density characterization `z ∈ zoneS κ₁ κ₂ eps η ↔ density z ∈ Ioo ρ⁻ ρ⁺` when `κ₁ < κ₂`
and `0 < eps`. -/
theorem mem_zoneS_iff_density_mem_Ioo {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ zoneS κ₁ κ₂ eps η ↔
      density z ∈ Set.Ioo (lowerCurvatureRho κ₁ κ₂ eps η) (upperCurvatureRho κ₁ κ₂ eps η) := by
  rw [mem_zoneS_iff, convExchange2D_def, lowerCurvatureLevel_def, upperCurvatureLevel_def,
    Set.mem_Ioo]
  have hmono := strictMono_convExchange hκ heps η
  rw [hmono.lt_iff_lt, hmono.lt_iff_lt]

/-- Density characterization `z ∈ zoneR2 κ₁ κ₂ eps η ↔ ρ⁺ < density z` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem mem_zoneR2_iff_density_gt {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ zoneR2 κ₁ κ₂ eps η ↔ upperCurvatureRho κ₁ κ₂ eps η < density z := by
  rw [mem_zoneR2_iff, convExchange2D_def, upperCurvatureLevel_def]
  exact (strictMono_convExchange hκ heps η).lt_iff_lt

/-- Density characterization `z ∈ switchingBoundaryLower κ₁ κ₂ eps η ↔ density z = ρ⁻` when
`κ₁ < κ₂` and `0 < eps`. -/
theorem mem_switchingBoundaryLower_iff_density_eq
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingBoundaryLower κ₁ κ₂ eps η ↔ density z = lowerCurvatureRho κ₁ κ₂ eps η := by
  rw [mem_switchingBoundaryLower_iff, convExchange2D_def, lowerCurvatureLevel_def]
  exact (strictMono_convExchange hκ heps η).injective.eq_iff

/-- Density characterization `z ∈ switchingBoundaryUpper κ₁ κ₂ eps η ↔ density z = ρ⁺` when
`κ₁ < κ₂` and `0 < eps`. -/
theorem mem_switchingBoundaryUpper_iff_density_eq
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ switchingBoundaryUpper κ₁ κ₂ eps η ↔ density z = upperCurvatureRho κ₁ κ₂ eps η := by
  rw [mem_switchingBoundaryUpper_iff, convExchange2D_def, upperCurvatureLevel_def]
  exact (strictMono_convExchange hκ heps η).injective.eq_iff

/-- Continuity of `convExchange κ₁ κ₂ eps η` on `ℝ`. -/
theorem continuous_convExchange (κ₁ κ₂ eps η : ℝ) :
    Continuous (convExchange κ₁ κ₂ eps η) := by
  have heq : convExchange κ₁ κ₂ eps η =
      fun ρ ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((ρ - η) / eps)) :=
    funext (convExchange_def κ₁ κ₂ eps η)
  rw [heq]
  fun_prop

/-- Continuity of `convExchange2D κ₁ κ₂ eps η` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_convExchange2D (κ₁ κ₂ eps η : ℝ) :
    Continuous (convExchange2D κ₁ κ₂ eps η) := by
  have heq : convExchange2D κ₁ κ₂ eps η =
      fun z ↦ convExchange κ₁ κ₂ eps η (density z) :=
    funext (convExchange2D_def κ₁ κ₂ eps η)
  rw [heq]
  exact (continuous_convExchange κ₁ κ₂ eps η).comp contDiff_density.continuous

/-- Openness of the deep-decoupling zone `zoneR1 κ₁ κ₂ eps η`. -/
theorem isOpen_zoneR1 (κ₁ κ₂ eps η : ℝ) : IsOpen (zoneR1 κ₁ κ₂ eps η) :=
  isOpen_Iio.preimage (continuous_convExchange2D κ₁ κ₂ eps η)

/-- Openness of the switching zone `zoneS κ₁ κ₂ eps η`. -/
theorem isOpen_zoneS (κ₁ κ₂ eps η : ℝ) : IsOpen (zoneS κ₁ κ₂ eps η) :=
  isOpen_Ioo.preimage (continuous_convExchange2D κ₁ κ₂ eps η)

/-- Openness of the deep-coupling zone `zoneR2 κ₁ κ₂ eps η`. -/
theorem isOpen_zoneR2 (κ₁ κ₂ eps η : ℝ) : IsOpen (zoneR2 κ₁ κ₂ eps η) :=
  isOpen_Ioi.preimage (continuous_convExchange2D κ₁ κ₂ eps η)

/-- Pairwise disjointness of `zoneR1` and `zoneS` when `κ₁ < κ₂` and `0 < eps`. -/
theorem disjoint_zoneR1_zoneS {κ₁ κ₂ eps : ℝ} (_hκ : κ₁ < κ₂) (_heps : 0 < eps) (η : ℝ) :
    Disjoint (zoneR1 κ₁ κ₂ eps η) (zoneS κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_zoneR1_iff] at hz1
    rw [mem_zoneS_iff] at hz2
    linarith

/-- Pairwise disjointness of `zoneR1` and `zoneR2` when `κ₁ < κ₂` and `0 < eps`. -/
theorem disjoint_zoneR1_zoneR2 {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    Disjoint (zoneR1 κ₁ κ₂ eps η) (zoneR2 κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_zoneR1_iff] at hz1
    rw [mem_zoneR2_iff] at hz2
    linarith [lowerCurvatureLevel_lt_upperCurvatureLevel hκ heps η]

/-- Pairwise disjointness of `zoneS` and `zoneR2` when `κ₁ < κ₂` and `0 < eps`. -/
theorem disjoint_zoneS_zoneR2 {κ₁ κ₂ eps : ℝ} (_hκ : κ₁ < κ₂) (_heps : 0 < eps) (η : ℝ) :
    Disjoint (zoneS κ₁ κ₂ eps η) (zoneR2 κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_zoneS_iff] at hz1
    rw [mem_zoneR2_iff] at hz2
    linarith

/-- Disjointness of `zoneR1` and `switchingBoundaryLower`. -/
theorem disjoint_zoneR1_switchingBoundaryLower (κ₁ κ₂ eps η : ℝ) :
    Disjoint (zoneR1 κ₁ κ₂ eps η) (switchingBoundaryLower κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_zoneR1_iff] at hz1
    rw [mem_switchingBoundaryLower_iff] at hz2
    linarith

/-- Disjointness of `zoneR1` and `switchingBoundaryUpper` when `κ₁ < κ₂` and `0 < eps`. -/
theorem disjoint_zoneR1_switchingBoundaryUpper
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    Disjoint (zoneR1 κ₁ κ₂ eps η) (switchingBoundaryUpper κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_zoneR1_iff] at hz1
    rw [mem_switchingBoundaryUpper_iff] at hz2
    linarith [lowerCurvatureLevel_lt_upperCurvatureLevel hκ heps η]

/-- Disjointness of `switchingBoundaryLower` and `zoneS`. -/
theorem disjoint_switchingBoundaryLower_zoneS (κ₁ κ₂ eps η : ℝ) :
    Disjoint (switchingBoundaryLower κ₁ κ₂ eps η) (zoneS κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_switchingBoundaryLower_iff] at hz1
    rw [mem_zoneS_iff] at hz2
    linarith

/-- Disjointness of `switchingBoundaryLower` and `switchingBoundaryUpper` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem disjoint_switchingBoundaryLower_switchingBoundaryUpper
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    Disjoint (switchingBoundaryLower κ₁ κ₂ eps η) (switchingBoundaryUpper κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_switchingBoundaryLower_iff] at hz1
    rw [mem_switchingBoundaryUpper_iff] at hz2
    linarith [lowerCurvatureLevel_lt_upperCurvatureLevel hκ heps η]

/-- Disjointness of `switchingBoundaryLower` and `zoneR2` when `κ₁ < κ₂` and `0 < eps`. -/
theorem disjoint_switchingBoundaryLower_zoneR2
    {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    Disjoint (switchingBoundaryLower κ₁ κ₂ eps η) (zoneR2 κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_switchingBoundaryLower_iff] at hz1
    rw [mem_zoneR2_iff] at hz2
    linarith [lowerCurvatureLevel_lt_upperCurvatureLevel hκ heps η]

/-- Disjointness of `zoneS` and `switchingBoundaryUpper`. -/
theorem disjoint_zoneS_switchingBoundaryUpper (κ₁ κ₂ eps η : ℝ) :
    Disjoint (zoneS κ₁ κ₂ eps η) (switchingBoundaryUpper κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_zoneS_iff] at hz1
    rw [mem_switchingBoundaryUpper_iff] at hz2
    linarith

/-- Disjointness of `switchingBoundaryUpper` and `zoneR2`. -/
theorem disjoint_switchingBoundaryUpper_zoneR2 (κ₁ κ₂ eps η : ℝ) :
    Disjoint (switchingBoundaryUpper κ₁ κ₂ eps η) (zoneR2 κ₁ κ₂ eps η) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rw [mem_switchingBoundaryUpper_iff] at hz1
    rw [mem_zoneR2_iff] at hz2
    linarith

/-- Pointwise five-way partition of `EuclideanSpace ℝ (Fin 2)` into `zoneR1`,
`switchingBoundaryLower`, `zoneS`, `switchingBoundaryUpper`, and `zoneR2` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem mem_phaseSpace_partition {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ zoneR1 κ₁ κ₂ eps η ∨
      z ∈ switchingBoundaryLower κ₁ κ₂ eps η ∨
      z ∈ zoneS κ₁ κ₂ eps η ∨
      z ∈ switchingBoundaryUpper κ₁ κ₂ eps η ∨
      z ∈ zoneR2 κ₁ κ₂ eps η := by
  have hL : lowerCurvatureLevel κ₁ κ₂ eps η < upperCurvatureLevel κ₁ κ₂ eps η :=
    lowerCurvatureLevel_lt_upperCurvatureLevel hκ heps η
  rcases lt_trichotomy (convExchange2D κ₁ κ₂ eps η z) (lowerCurvatureLevel κ₁ κ₂ eps η) with
    h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_trichotomy (convExchange2D κ₁ κ₂ eps η z) (upperCurvatureLevel κ₁ κ₂ eps η) with
      h2 | h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

/-- Set-theoretic partition of `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` into `zoneR1`,
`switchingBoundaryLower`, `zoneS`, `switchingBoundaryUpper`, and `zoneR2` when `κ₁ < κ₂` and
`0 < eps`. -/
theorem phaseSpace_partition_eq_univ {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    zoneR1 κ₁ κ₂ eps η ∪
      switchingBoundaryLower κ₁ κ₂ eps η ∪
      zoneS κ₁ κ₂ eps η ∪
      switchingBoundaryUpper κ₁ κ₂ eps η ∪
      zoneR2 κ₁ κ₂ eps η = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_phaseSpace_partition hκ heps η z with h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end PhaseSpaceZones

end Papers.arxiv_2406_00646
