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

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Conceptual Two-Box Welander Model with Smooth Convective Switching

This module formalizes the conceptual two-box ocean vertical-mixing model studied by Bailie,
Dijkstra, and Krauskopf (arXiv:2406.00646), both in dimensional temperature–salinity coordinates
`(T, S)` and in non-dimensional coordinates `(x, y)` on `EuclideanSpace ℝ (Fin 2)`:

1. **Planar phase space**: `vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2)` with `@[simp]` coordinate
   evaluation, eta expansion, `HasDerivAt`, `HasDerivWithinAt`, and `ContDiff` APIs.
2. **Dimensional Welander model**: the smooth convective exchange rate `dimExchange`, the linear
   equation of state `dimDensity`, the dimensional vector field `dimWelanderField`, its exact
   derivative `hasDerivAt_dimExchange`, and its threshold slope `deriv_dimExchange_at_threshold`.
3. **Non-dimensional adjusted Welander model**: `convExchange`, `density`, `convExchange2D`,
   `welanderField`, canonical vertical mixing coefficients `canonicalKappa1` and `canonicalKappa2`,
   and the exact time-and-state reduction equivalence `dimWelander_iff_nondimWelander` (and
   solution bijection `dimWelanderSolEquiv`).
4. **Analytical properties of the convective exchange function**: smoothness (`ContDiff ℝ ⊤`),
   strict monotonicity, asymptotic bounds, midpoint value and odd symmetry around the threshold
   `η`, singular limits as `ε → 0⁺` on either side of `η`, and exact first, second, and third
   derivatives (`convExchangeDeriv1`, `convExchangeDeriv2`, `convExchangeDeriv3`).
5. **Global well-posedness and absorbing box**: smoothness and local Lipschitz continuity of
   `welanderField`, global forward existence and uniqueness via Lyapunov sublevel trapping
   (`existsUnique_globalForwardODESol_welanderField`), positive invariance of `absorbingBox`, and
   a priori confinement of every periodic orbit to `absorbingBox` (`periodic_mem_absorbingBox`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `vec2`, `hasDerivAt_vec2`, `contDiff_vec2`.
* `dimExchange`, `dimDensity`, `dimWelanderField`, `hasDerivAt_dimExchange`,
  `deriv_dimExchange_at_threshold`.
* `convExchange`, `density`, `convExchange2D`, `welanderField`, `canonicalKappa1`,
  `canonicalKappa2`, `dimWelander_iff_nondimWelander`, `dimWelanderSolEquiv`.
* `contDiff_convExchange`, `strictMono_convExchange`, `convExchange_gt_left`,
  `convExchange_lt_right`, `convExchange_at_eta`, `convExchange_symmetry`,
  `tendsto_convExchange_zero_lt`, `tendsto_convExchange_zero_gt`.
* `convExchangeDeriv1`, `hasDerivAt_convExchange`, `convExchangeDeriv1_pos`,
  `convExchangeDeriv1_le`, `convExchangeDeriv2`, `hasDerivAt_convExchangeDeriv1`,
  `convExchangeDeriv3`, `hasDerivAt_convExchangeDeriv2`.
* `contDiff_welanderField`, `locallyLipschitz_welanderField`,
  `existsUnique_globalForwardODESol_welanderField`, `absorbingBox`,
  `absorbingBox_positivelyInvariant`, `periodic_mem_absorbingBox`.

In the compiled source, the prose remark immediately following Eq. (2) states that the slope of
the dimensional convective exchange function `K_ε(ρ)` at the threshold `ρ - ρ₀ = g*` is `1 / ε`;
differentiating the hyperbolic tangent gives `(k₂ - k₁) / (2 * ε)`, proved in
`deriv_dimExchange_at_threshold`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Planar Phase Space Helpers -/

section PhaseSpace

/-- Construct a point in `EuclideanSpace ℝ (Fin 2)` from planar coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Defining equation for `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := rfl

/-- First coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl

/-- Coordinate reconstruction (`η`-expansion) on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem vec2_eta (z : EuclideanSpace ℝ (Fin 2)) : vec2 (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise equality characterization for `vec2`. -/
@[simp]
theorem vec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h

private lemma smul_vec2_basis (x y : ℝ) : x • vec2 1 0 + y • vec2 0 1 = vec2 x y := by
  ext i
  fin_cases i <;> simp

private def coord0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (vec2 1 0)

private def coord1CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (vec2 0 1)

private lemma coord0CLM_apply (z : EuclideanSpace ℝ (Fin 2)) : coord0CLM z = z 0 := by
  simp [coord0CLM, PiLp.inner_apply, Fin.sum_univ_two]

private lemma coord1CLM_apply (z : EuclideanSpace ℝ (Fin 2)) : coord1CLM z = z 1 := by
  simp [coord1CLM, PiLp.inner_apply, Fin.sum_univ_two]

/-- Componentwise derivative rule into `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t :=
  (((hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (smul_vec2_basis (f s) (g s)).symm)).congr_deriv
    (smul_vec2_basis f' g')

/-- Componentwise within-set derivative rule into `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivWithinAt_vec2 {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ vec2 (f u) (g u)) (vec2 f' g') s t :=
  (((hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ (smul_vec2_basis (f u) (g u)).symm)
    (smul_vec2_basis (f t) (g t)).symm).congr_deriv (smul_vec2_basis f' g')

/-- Equivalence between `HasDerivAt` in `EuclideanSpace ℝ (Fin 2)` and its two coordinate
derivatives. -/
theorem hasDerivAt_euclideanSpace_fin2_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt γ v t ↔
      HasDerivAt (fun s ↦ γ s 0) (v 0) t ∧ HasDerivAt (fun s ↦ γ s 1) (v 1) t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, coord0CLM_apply] using coord0CLM.hasFDerivAt.comp_hasDerivAt t h
  · simpa only [Function.comp_def, coord1CLM_apply] using coord1CLM.hasFDerivAt.comp_hasDerivAt t h
  · simpa only [vec2_eta] using hasDerivAt_vec2 h0 h1

/-- Equivalence between `HasDerivWithinAt` in `EuclideanSpace ℝ (Fin 2)` and its two coordinate
derivatives. -/
theorem hasDerivWithinAt_euclideanSpace_fin2_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt γ v s t ↔
      HasDerivWithinAt (fun u ↦ γ u 0) (v 0) s t ∧
      HasDerivWithinAt (fun u ↦ γ u 1) (v 1) s t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, coord0CLM_apply] using
      coord0CLM.hasFDerivAt.comp_hasDerivWithinAt t h
  · simpa only [Function.comp_def, coord1CLM_apply] using
      coord1CLM.hasFDerivAt.comp_hasDerivWithinAt t h
  · simpa only [vec2_eta] using hasDerivWithinAt_vec2 h0 h1

/-- Componentwise `ContDiff` regularity into `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun z ↦ vec2 (f z) (g z) := by
  have heq : (fun z ↦ vec2 (f z) (g z)) = (fun z ↦ f z • vec2 1 0 + g z • vec2 0 1) :=
    funext fun z ↦ (smul_vec2_basis (f z) (g z)).symm
  rw [heq]
  exact (hf.smul (contDiff_const (c := vec2 1 0))).add (hg.smul (contDiff_const (c := vec2 0 1)))

end PhaseSpace

/-! ## 2. Dimensional and Non-Dimensional Welander Models -/

section Models

/-- Dimensional convective exchange function `K_ε(ρ)` transitioning smoothly between diffusive
mixing `k₁` and convective mixing `k₂` around density difference `ρ - ρ₀ = g*` with timescale
parameter `eps`. -/
def dimExchange (k₁ k₂ eps ρ₀ gStar ρ : ℝ) : ℝ :=
  k₁ + (1 / 2 : ℝ) * (k₂ - k₁) * (1 + Real.tanh ((ρ - ρ₀ - gStar) / eps))

/-- Defining equation for `dimExchange`. -/
theorem dimExchange_def (k₁ k₂ eps ρ₀ gStar ρ : ℝ) :
    dimExchange k₁ k₂ eps ρ₀ gStar ρ =
      k₁ + (1 / 2 : ℝ) * (k₂ - k₁) * (1 + Real.tanh ((ρ - ρ₀ - gStar) / eps)) := rfl

/-- Linear equation of state for surface box density `ρ` in terms of temperature `T` and salinity
`S` relative to the deep box `(ρ₀, T₀, S₀)`. -/
def dimDensity (ρ₀ αS αT T₀ S₀ T S : ℝ) : ℝ :=
  ρ₀ * (1 + αS * (S - S₀) - αT * (T - T₀))

/-- Defining equation for `dimDensity`. -/
theorem dimDensity_def (ρ₀ αS αT T₀ S₀ T S : ℝ) :
    dimDensity ρ₀ αS αT T₀ S₀ T S = ρ₀ * (1 + αS * (S - S₀) - αT * (T - T₀)) := rfl

/-- Vector field of the dimensional two-box Welander model in state `(T, S)`. -/
def dimWelanderField (γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ρ := dimDensity ρ₀ αS αT T₀ S₀ (z 0) (z 1)
  let K := dimExchange k₁ k₂ eps ρ₀ gStar ρ
  vec2 (-γ * (z 0 - Ta) - (z 0 - T₀) * K) (F₀ * S₀ / H - (z 1 - S₀) * K)

/-- Defining equation for `dimWelanderField`. -/
theorem dimWelanderField_def (γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT z =
      vec2
        (-γ * (z 0 - Ta) - (z 0 - T₀) *
          dimExchange k₁ k₂ eps ρ₀ gStar (dimDensity ρ₀ αS αT T₀ S₀ (z 0) (z 1)))
        (F₀ * S₀ / H - (z 1 - S₀) *
          dimExchange k₁ k₂ eps ρ₀ gStar (dimDensity ρ₀ αS αT T₀ S₀ (z 0) (z 1))) := rfl

/-- First component (`dT/dt`) of `dimWelanderField`. -/
@[simp]
theorem dimWelanderField_apply_zero (γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT z 0 =
      -γ * (z 0 - Ta) - (z 0 - T₀) *
        dimExchange k₁ k₂ eps ρ₀ gStar (dimDensity ρ₀ αS αT T₀ S₀ (z 0) (z 1)) := rfl

/-- Second component (`dS/dt`) of `dimWelanderField`. -/
@[simp]
theorem dimWelanderField_apply_one (γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT z 1 =
      F₀ * S₀ / H - (z 1 - S₀) *
        dimExchange k₁ k₂ eps ρ₀ gStar (dimDensity ρ₀ αS αT T₀ S₀ (z 0) (z 1)) := rfl

/-- Non-dimensional convective exchange function `K_ε(ρ)` with vertical mixing coefficients
`κ₁, κ₂`, switching timescale `eps`, and density threshold `η`. -/
def convExchange (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((ρ - η) / eps))

/-- Defining equation for `convExchange`. -/
theorem convExchange_def (κ₁ κ₂ eps η ρ : ℝ) :
    convExchange κ₁ κ₂ eps η ρ =
      κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((ρ - η) / eps)) := rfl

/-- Non-dimensional surface density `ρ = y - x` on `EuclideanSpace ℝ (Fin 2)`. -/
def density (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 1 - z 0

/-- Defining equation for `density`. -/
theorem density_def (z : EuclideanSpace ℝ (Fin 2)) : density z = z 1 - z 0 := rfl

/-- Non-dimensional density on `vec2 x y`. -/
@[simp]
theorem density_vec2 (x y : ℝ) : density (vec2 x y) = y - x := rfl

/-- Non-dimensional convective exchange function evaluated on the planar phase space. -/
def convExchange2D (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  convExchange κ₁ κ₂ eps η (density z)

/-- Defining equation for `convExchange2D`. -/
theorem convExchange2D_def (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    convExchange2D κ₁ κ₂ eps η z = convExchange κ₁ κ₂ eps η (density z) := rfl

/-- Non-dimensional convective exchange function on `vec2 x y`. -/
@[simp]
theorem convExchange2D_vec2 (κ₁ κ₂ eps η x y : ℝ) :
    convExchange2D κ₁ κ₂ eps η (vec2 x y) = convExchange κ₁ κ₂ eps η (y - x) := rfl

/-- Vector field of the non-dimensional adjusted Welander model in state `(x, y)` with virtual
salinity flux `μ` and density threshold `η`. -/
def welanderField (κ₁ κ₂ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0)
    (μ - convExchange2D κ₁ κ₂ eps η z * z 1)

/-- Defining equation for `welanderField`. -/
theorem welanderField_def (κ₁ κ₂ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderField κ₁ κ₂ eps μ η z =
      vec2 (1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0)
        (μ - convExchange2D κ₁ κ₂ eps η z * z 1) := rfl

/-- First component (`dx/dt`) of `welanderField`. -/
@[simp]
theorem welanderField_apply_zero (κ₁ κ₂ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderField κ₁ κ₂ eps μ η z 0 = 1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0 := rfl

/-- Second component (`dy/dt`) of `welanderField`. -/
@[simp]
theorem welanderField_apply_one (κ₁ κ₂ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderField κ₁ κ₂ eps μ η z 1 = μ - convExchange2D κ₁ κ₂ eps η z * z 1 := rfl

/-- Canonical non-dimensional diffusive vertical mixing coefficient `κ₁ = 0.1`. -/
def canonicalKappa1 : ℝ := 1 / 10

/-- Defining equation for `canonicalKappa1`. -/
theorem canonicalKappa1_def : canonicalKappa1 = 1 / 10 := rfl

/-- Canonical non-dimensional convective vertical mixing coefficient `κ₂ = 1.0`. -/
def canonicalKappa2 : ℝ := 1

/-- Defining equation for `canonicalKappa2`. -/
theorem canonicalKappa2_def : canonicalKappa2 = 1 := rfl

/-- Positivity of `canonicalKappa1`. -/
theorem canonicalKappa1_pos : 0 < canonicalKappa1 := by rw [canonicalKappa1_def]; norm_num

/-- Positivity of `canonicalKappa2`. -/
theorem canonicalKappa2_pos : 0 < canonicalKappa2 := by rw [canonicalKappa2_def]; norm_num

/-- Ordering `canonicalKappa1 < canonicalKappa2`. -/
theorem canonicalKappa1_lt_canonicalKappa2 : canonicalKappa1 < canonicalKappa2 := by
  rw [canonicalKappa1_def, canonicalKappa2_def]; norm_num

end Models

/-! ## 3. Analytical Properties and Higher Derivatives of `convExchange` -/

section ExchangeCalculus

/-- Express `dimExchange` as `convExchange` shifted to threshold `ρ₀ + gStar`. -/
theorem dimExchange_eq_convExchange (k₁ k₂ eps ρ₀ gStar ρ : ℝ) :
    dimExchange k₁ k₂ eps ρ₀ gStar ρ = convExchange k₁ k₂ eps (ρ₀ + gStar) ρ := by
  rw [dimExchange_def, convExchange_def, sub_sub]

/-- Value of `convExchange` at the threshold `ρ = η` is the midpoint `(κ₁ + κ₂) / 2`. -/
@[simp]
theorem convExchange_at_eta (κ₁ κ₂ eps η : ℝ) :
    convExchange κ₁ κ₂ eps η η = (κ₁ + κ₂) / 2 := by
  rw [convExchange_def, sub_self, zero_div, Real.tanh_zero]
  ring

/-- When `κ₂ = κ₁`, `convExchange` reduces identically to the constant `κ₁`. -/
@[simp]
theorem convExchange_self (κ eps η ρ : ℝ) :
    convExchange κ κ eps η ρ = κ := by
  rw [convExchange_def, sub_self, mul_zero, zero_mul, add_zero]

/-- Odd-reflection symmetry of `convExchange` around `(η, (κ₁ + κ₂) / 2)`. -/
theorem convExchange_symmetry (κ₁ κ₂ eps η δ : ℝ) :
    convExchange κ₁ κ₂ eps η (η + δ) + convExchange κ₁ κ₂ eps η (η - δ) = κ₁ + κ₂ := by
  rw [convExchange_def, convExchange_def]
  have h1 : (η + δ - η) / eps = δ / eps := by ring
  have h2 : (η - δ - η) / eps = -(δ / eps) := by ring
  rw [h1, h2, Real.tanh_neg]
  ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `convExchange κ₁ κ₂ eps η` for `eps ≠ 0`. -/
theorem contDiff_convExchange (κ₁ κ₂ eps η : ℝ) (_heps : eps ≠ 0) :
    ContDiff ℝ ⊤ (convExchange κ₁ κ₂ eps η) := by
  unfold convExchange
  exact contDiff_const.add
    (contDiff_const.mul (contDiff_const.add
      (Real.contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const eps))))

/-- Strict monotonicity of `convExchange κ₁ κ₂ eps η` when `κ₁ < κ₂` and `0 < eps`. -/
theorem strictMono_convExchange {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η : ℝ) :
    StrictMono (convExchange κ₁ κ₂ eps η) := by
  intro ρ₁ ρ₂ hρ
  rw [convExchange_def, convExchange_def]
  have harg : (ρ₁ - η) / eps < (ρ₂ - η) / eps :=
    div_lt_div_of_pos_right (sub_lt_sub_right hρ η) heps
  have htanh : Real.tanh ((ρ₁ - η) / eps) < Real.tanh ((ρ₂ - η) / eps) :=
    Real.tanh_strictMono harg
  have hhalf : 0 < (1 / 2 : ℝ) * (κ₂ - κ₁) := mul_pos (by norm_num) (sub_pos.mpr hκ)
  linarith [mul_lt_mul_of_pos_left (add_lt_add_left htanh 1) hhalf]

/-- Strict lower bound `κ₁ < convExchange κ₁ κ₂ eps η ρ` when `κ₁ < κ₂` and `0 < eps`. -/
theorem convExchange_gt_left {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (_heps : 0 < eps) (η ρ : ℝ) :
    κ₁ < convExchange κ₁ κ₂ eps η ρ := by
  rw [convExchange_def]
  have ht : 0 < 1 + Real.tanh ((ρ - η) / eps) := by linarith [Real.neg_one_lt_tanh ((ρ - η) / eps)]
  have hhalf : 0 < (1 / 2 : ℝ) * (κ₂ - κ₁) := mul_pos (by norm_num) (sub_pos.mpr hκ)
  linarith [mul_pos hhalf ht]

/-- Strict upper bound `convExchange κ₁ κ₂ eps η ρ < κ₂` when `κ₁ < κ₂` and `0 < eps`. -/
theorem convExchange_lt_right {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (_heps : 0 < eps) (η ρ : ℝ) :
    convExchange κ₁ κ₂ eps η ρ < κ₂ := by
  rw [convExchange_def]
  have ht : 1 + Real.tanh ((ρ - η) / eps) < 2 := by linarith [Real.tanh_lt_one ((ρ - η) / eps)]
  have hhalf : 0 < (1 / 2 : ℝ) * (κ₂ - κ₁) := mul_pos (by norm_num) (sub_pos.mpr hκ)
  linarith [mul_lt_mul_of_pos_left ht hhalf]

/-- Nonstrict lower bound `κ₁ ≤ convExchange κ₁ κ₂ eps η ρ` when `κ₁ ≤ κ₂`. -/
theorem convExchange_ge_left {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (eps η ρ : ℝ) :
    κ₁ ≤ convExchange κ₁ κ₂ eps η ρ := by
  rw [convExchange_def]
  have ht : 0 ≤ 1 + Real.tanh ((ρ - η) / eps) := by
    linarith [(Real.neg_one_lt_tanh ((ρ - η) / eps)).le]
  have hhalf : 0 ≤ (1 / 2 : ℝ) * (κ₂ - κ₁) := mul_nonneg (by norm_num) (sub_nonneg.mpr hκ)
  linarith [mul_nonneg hhalf ht]

/-- Nonstrict upper bound `convExchange κ₁ κ₂ eps η ρ ≤ κ₂` when `κ₁ ≤ κ₂`. -/
theorem convExchange_le_right {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (eps η ρ : ℝ) :
    convExchange κ₁ κ₂ eps η ρ ≤ κ₂ := by
  rw [convExchange_def]
  have ht : 1 + Real.tanh ((ρ - η) / eps) ≤ 2 := by
    linarith [(Real.tanh_lt_one ((ρ - η) / eps)).le]
  have hhalf : 0 ≤ (1 / 2 : ℝ) * (κ₂ - κ₁) := mul_nonneg (by norm_num) (sub_nonneg.mpr hκ)
  linarith [mul_le_mul_of_nonneg_left ht hhalf]

/-- Universal lower bound `min κ₁ κ₂ ≤ convExchange κ₁ κ₂ eps η ρ` regardless of ordering. -/
theorem min_le_convExchange (κ₁ κ₂ eps η ρ : ℝ) :
    min κ₁ κ₂ ≤ convExchange κ₁ κ₂ eps η ρ := by
  rcases le_total κ₁ κ₂ with h | h
  · simpa [min_eq_left h] using convExchange_ge_left h eps η ρ
  · rw [convExchange_def]
    have ht : 1 + Real.tanh ((ρ - η) / eps) ≤ 2 := by
      linarith [(Real.tanh_lt_one ((ρ - η) / eps)).le]
    have hhalf : (1 / 2 : ℝ) * (κ₂ - κ₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr h)
    have hmul : 2 * ((1 / 2 : ℝ) * (κ₂ - κ₁)) ≤
        (1 + Real.tanh ((ρ - η) / eps)) * ((1 / 2 : ℝ) * (κ₂ - κ₁)) :=
      mul_le_mul_of_nonpos_right ht hhalf
    rw [min_eq_right h]
    linarith

/-- Singular limit `convExchange κ₁ κ₂ eps η ρ → κ₁` as `eps → 0⁺` for `ρ < η`. -/
theorem tendsto_convExchange_zero_lt {κ₁ κ₂ η ρ : ℝ} (hρ : ρ < η) :
    Tendsto (fun eps ↦ convExchange κ₁ κ₂ eps η ρ) (𝓝[>] 0) (𝓝 κ₁) := by
  have harg : Tendsto (fun eps : ℝ ↦ (ρ - η) / eps) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hρ)
  have htanh : Tendsto (fun eps : ℝ ↦ Real.tanh ((ρ - η) / eps)) (𝓝[>] 0) (𝓝 (-1)) :=
    Real.tendsto_tanh_atBot.comp harg
  have hlim :
      Tendsto (fun eps : ℝ ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((ρ - η) / eps)))
        (𝓝[>] 0) (𝓝 (κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + (-1)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add htanh))
  simpa [convExchange_def] using hlim

/-- Singular limit `convExchange κ₁ κ₂ eps η ρ → κ₂` as `eps → 0⁺` for `η < ρ`. -/
theorem tendsto_convExchange_zero_gt {κ₁ κ₂ η ρ : ℝ} (hρ : η < ρ) :
    Tendsto (fun eps ↦ convExchange κ₁ κ₂ eps η ρ) (𝓝[>] 0) (𝓝 κ₂) := by
  have harg : Tendsto (fun eps : ℝ ↦ (ρ - η) / eps) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hρ)
  have htanh : Tendsto (fun eps : ℝ ↦ Real.tanh ((ρ - η) / eps)) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp harg
  have heq : (fun eps ↦ convExchange κ₁ κ₂ eps η ρ) =
      fun eps ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((ρ - η) / eps)) := rfl
  have hlim :
      Tendsto (fun eps ↦ κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + Real.tanh ((ρ - η) / eps)))
        (𝓝[>] 0) (𝓝 (κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + 1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add htanh))
  have hκ₂ : κ₁ + (1 / 2 : ℝ) * (κ₂ - κ₁) * (1 + 1) = κ₂ := by ring
  rw [heq]
  nth_rw 2 [← hκ₂]
  exact hlim

/-- First derivative of `convExchange κ₁ κ₂ eps η` with respect to density `ρ`. -/
def convExchangeDeriv1 (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  (κ₂ - κ₁) / (2 * eps * Real.cosh ((ρ - η) / eps) ^ 2)

/-- Defining equation for `convExchangeDeriv1`. -/
theorem convExchangeDeriv1_def (κ₁ κ₂ eps η ρ : ℝ) :
    convExchangeDeriv1 κ₁ κ₂ eps η ρ =
      (κ₂ - κ₁) / (2 * eps * Real.cosh ((ρ - η) / eps) ^ 2) := rfl

/-- Value of `convExchangeDeriv1` at the threshold `ρ = η`. -/
@[simp]
theorem convExchangeDeriv1_at_eta (κ₁ κ₂ eps η : ℝ) :
    convExchangeDeriv1 κ₁ κ₂ eps η η = (κ₂ - κ₁) / (2 * eps) := by
  simp [convExchangeDeriv1_def]

/-- Exact first derivative `HasDerivAt` of `convExchange κ₁ κ₂ eps η` for `eps ≠ 0`. -/
theorem hasDerivAt_convExchange (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (convExchange κ₁ κ₂ eps η) (convExchangeDeriv1 κ₁ κ₂ eps η ρ) ρ := by
  have hu : HasDerivAt (fun r : ℝ ↦ (r - η) / eps) (1 / eps) ρ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' ρ).sub_const η).div_const eps
  have ht : HasDerivAt (fun r : ℝ ↦ Real.tanh ((r - η) / eps))
      ((1 / Real.cosh ((ρ - η) / eps) ^ 2) * (1 / eps)) ρ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tanh ((ρ - η) / eps)).comp ρ hu
  have hfull : HasDerivAt (convExchange κ₁ κ₂ eps η)
      ((1 / 2 : ℝ) * (κ₂ - κ₁) * ((1 / Real.cosh ((ρ - η) / eps) ^ 2) * (1 / eps))) ρ :=
    ((ht.const_add 1).const_mul ((1 / 2 : ℝ) * (κ₂ - κ₁))).const_add κ₁
  have hcosh : Real.cosh ((ρ - η) / eps) ≠ 0 := (Real.cosh_pos _).ne'
  have hval : (1 / 2 : ℝ) * (κ₂ - κ₁) * ((1 / Real.cosh ((ρ - η) / eps) ^ 2) * (1 / eps)) =
      convExchangeDeriv1 κ₁ κ₂ eps η ρ := by
    rw [convExchangeDeriv1_def]
    field_simp
  rwa [hval] at hfull

/-- Strict positivity of `convExchangeDeriv1` when `κ₁ < κ₂` and `0 < eps`. -/
theorem convExchangeDeriv1_pos {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (η ρ : ℝ) :
    0 < convExchangeDeriv1 κ₁ κ₂ eps η ρ := by
  rw [convExchangeDeriv1_def]
  exact div_pos (sub_pos.mpr hκ) (mul_pos (mul_pos two_pos heps) (sq_pos_of_pos (Real.cosh_pos _)))

/-- Global upper bound `convExchangeDeriv1 κ₁ κ₂ eps η ρ ≤ (κ₂ - κ₁) / (2 * eps)` when `κ₁ ≤ κ₂`
and `0 < eps`. -/
theorem convExchangeDeriv1_le {κ₁ κ₂ eps : ℝ} (hκ : κ₁ ≤ κ₂) (heps : 0 < eps) (η ρ : ℝ) :
    convExchangeDeriv1 κ₁ κ₂ eps η ρ ≤ (κ₂ - κ₁) / (2 * eps) := by
  rw [convExchangeDeriv1_def]
  have h1 : 1 ≤ Real.cosh ((ρ - η) / eps) ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh ((ρ - η) / eps)) 2
  have h2 : 2 * eps ≤ 2 * eps * Real.cosh ((ρ - η) / eps) ^ 2 :=
    le_mul_of_one_le_right (mul_pos two_pos heps).le h1
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hκ) (mul_pos two_pos heps) h2

/-- Exact first derivative `HasDerivAt` of the dimensional exchange function `dimExchange` for
`eps ≠ 0`. -/
theorem hasDerivAt_dimExchange (k₁ k₂ eps ρ₀ gStar ρ : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (dimExchange k₁ k₂ eps ρ₀ gStar)
      ((k₂ - k₁) / (2 * eps * Real.cosh ((ρ - ρ₀ - gStar) / eps) ^ 2)) ρ := by
  have heq : dimExchange k₁ k₂ eps ρ₀ gStar = convExchange k₁ k₂ eps (ρ₀ + gStar) :=
    funext (dimExchange_eq_convExchange k₁ k₂ eps ρ₀ gStar)
  rw [heq]
  simpa [convExchangeDeriv1_def, sub_sub] using
    hasDerivAt_convExchange k₁ k₂ eps (ρ₀ + gStar) ρ heps

/-- Slope of the dimensional exchange function `dimExchange` at the density threshold
`ρ = ρ₀ + gStar`. -/
theorem deriv_dimExchange_at_threshold (k₁ k₂ eps ρ₀ gStar : ℝ) (heps : eps ≠ 0) :
    deriv (dimExchange k₁ k₂ eps ρ₀ gStar) (ρ₀ + gStar) = (k₂ - k₁) / (2 * eps) := by
  rw [(hasDerivAt_dimExchange k₁ k₂ eps ρ₀ gStar (ρ₀ + gStar) heps).deriv]
  simp [sub_self]

/-- Second derivative of `convExchange κ₁ κ₂ eps η` with respect to density `ρ`. -/
def convExchangeDeriv2 (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  -((κ₂ - κ₁) * Real.sinh ((ρ - η) / eps)) / (eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3)

/-- Defining equation for `convExchangeDeriv2`. -/
theorem convExchangeDeriv2_def (κ₁ κ₂ eps η ρ : ℝ) :
    convExchangeDeriv2 κ₁ κ₂ eps η ρ =
      -((κ₂ - κ₁) * Real.sinh ((ρ - η) / eps)) / (eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3) := rfl

/-- Value of `convExchangeDeriv2` at the inflection point `ρ = η`. -/
@[simp]
theorem convExchangeDeriv2_at_eta (κ₁ κ₂ eps η : ℝ) :
    convExchangeDeriv2 κ₁ κ₂ eps η η = 0 := by
  simp [convExchangeDeriv2_def]

/-- Exact second derivative `HasDerivAt` of `convExchange κ₁ κ₂ eps η` (derivative of
`convExchangeDeriv1`) for `eps ≠ 0`. -/
theorem hasDerivAt_convExchangeDeriv1 (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (convExchangeDeriv1 κ₁ κ₂ eps η) (convExchangeDeriv2 κ₁ κ₂ eps η ρ) ρ := by
  have hu : HasDerivAt (fun r : ℝ ↦ (r - η) / eps) (1 / eps) ρ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' ρ).sub_const η).div_const eps
  have hcosh_d : HasDerivAt (fun r : ℝ ↦ Real.cosh ((r - η) / eps))
      (Real.sinh ((ρ - η) / eps) * (1 / eps)) ρ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cosh ((ρ - η) / eps)).comp ρ hu
  have hden : HasDerivAt (fun r : ℝ ↦ 2 * eps * Real.cosh ((r - η) / eps) ^ 2)
      (2 * eps * (2 * Real.cosh ((ρ - η) / eps) ^ 1 * (Real.sinh ((ρ - η) / eps) * (1 / eps)))) ρ :=
    (hcosh_d.pow 2).const_mul (2 * eps)
  have hcosh : Real.cosh ((ρ - η) / eps) ≠ 0 := (Real.cosh_pos _).ne'
  have hden_ne : 2 * eps * Real.cosh ((ρ - η) / eps) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero heps) (pow_ne_zero 2 hcosh)
  have hdiv := (hden.inv hden_ne).const_mul (κ₂ - κ₁)
  have hval : (κ₂ - κ₁) *
      (-(2 * eps * (2 * Real.cosh ((ρ - η) / eps) ^ 1 * (Real.sinh ((ρ - η) / eps) * (1 / eps)))) /
        (2 * eps * Real.cosh ((ρ - η) / eps) ^ 2) ^ 2) =
      convExchangeDeriv2 κ₁ κ₂ eps η ρ := by
    rw [convExchangeDeriv2_def]
    field_simp
  rwa [hval] at hdiv

/-- Third derivative of `convExchange κ₁ κ₂ eps η` with respect to density `ρ`. -/
def convExchangeDeriv3 (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  (κ₂ - κ₁) * (2 * Real.sinh ((ρ - η) / eps) ^ 2 - 1) /
    (eps ^ 3 * Real.cosh ((ρ - η) / eps) ^ 4)

/-- Defining equation for `convExchangeDeriv3`. -/
theorem convExchangeDeriv3_def (κ₁ κ₂ eps η ρ : ℝ) :
    convExchangeDeriv3 κ₁ κ₂ eps η ρ =
      (κ₂ - κ₁) * (2 * Real.sinh ((ρ - η) / eps) ^ 2 - 1) /
        (eps ^ 3 * Real.cosh ((ρ - η) / eps) ^ 4) := rfl

/-- Value of `convExchangeDeriv3` at the threshold `ρ = η`. -/
@[simp]
theorem convExchangeDeriv3_at_eta (κ₁ κ₂ eps η : ℝ) :
    convExchangeDeriv3 κ₁ κ₂ eps η η = -(κ₂ - κ₁) / eps ^ 3 := by
  simp [convExchangeDeriv3_def]

/-- Exact third derivative `HasDerivAt` of `convExchange κ₁ κ₂ eps η` (derivative of
`convExchangeDeriv2`) for `eps ≠ 0`. -/
theorem hasDerivAt_convExchangeDeriv2 (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    HasDerivAt (convExchangeDeriv2 κ₁ κ₂ eps η) (convExchangeDeriv3 κ₁ κ₂ eps η ρ) ρ := by
  have hu : HasDerivAt (fun r : ℝ ↦ (r - η) / eps) (1 / eps) ρ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' ρ).sub_const η).div_const eps
  have hsinh_d : HasDerivAt (fun r : ℝ ↦ Real.sinh ((r - η) / eps))
      (Real.cosh ((ρ - η) / eps) * (1 / eps)) ρ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sinh ((ρ - η) / eps)).comp ρ hu
  have hcosh_d : HasDerivAt (fun r : ℝ ↦ Real.cosh ((r - η) / eps))
      (Real.sinh ((ρ - η) / eps) * (1 / eps)) ρ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cosh ((ρ - η) / eps)).comp ρ hu
  have hnum : HasDerivAt (fun r : ℝ ↦ -((κ₂ - κ₁) * Real.sinh ((r - η) / eps)))
      (-((κ₂ - κ₁) * (Real.cosh ((ρ - η) / eps) * (1 / eps)))) ρ :=
    (hsinh_d.const_mul (κ₂ - κ₁)).neg
  have hden : HasDerivAt (fun r : ℝ ↦ eps ^ 2 * Real.cosh ((r - η) / eps) ^ 3)
      (eps ^ 2 * (3 * Real.cosh ((ρ - η) / eps) ^ 2 * (Real.sinh ((ρ - η) / eps) * (1 / eps)))) ρ :=
    (hcosh_d.pow 3).const_mul (eps ^ 2)
  have hcosh : Real.cosh ((ρ - η) / eps) ≠ 0 := (Real.cosh_pos _).ne'
  have hden_ne : eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 heps) (pow_ne_zero 3 hcosh)
  have hdiv := hnum.div hden hden_ne
  have hval : (-((κ₂ - κ₁) * (Real.cosh ((ρ - η) / eps) * (1 / eps))) *
        (eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3) -
      -((κ₂ - κ₁) * Real.sinh ((ρ - η) / eps)) *
        (eps ^ 2 * (3 * Real.cosh ((ρ - η) / eps) ^ 2 *
          (Real.sinh ((ρ - η) / eps) * (1 / eps))))) /
      (eps ^ 2 * Real.cosh ((ρ - η) / eps) ^ 3) ^ 2 =
      convExchangeDeriv3 κ₁ κ₂ eps η ρ := by
    rw [convExchangeDeriv3_def]
    have hid : Real.cosh ((ρ - η) / eps) ^ 2 = Real.sinh ((ρ - η) / eps) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq ((ρ - η) / eps)]
    field_simp
    rw [hid]
    ring
  rwa [hval] at hdiv

/-- Pointwise `deriv` of `convExchange κ₁ κ₂ eps η` for `eps ≠ 0`. -/
theorem deriv_convExchange (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    deriv (convExchange κ₁ κ₂ eps η) ρ = convExchangeDeriv1 κ₁ κ₂ eps η ρ :=
  (hasDerivAt_convExchange κ₁ κ₂ eps η ρ heps).deriv

/-- Pointwise `deriv` of `convExchangeDeriv1 κ₁ κ₂ eps η` for `eps ≠ 0`. -/
theorem deriv_convExchangeDeriv1 (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    deriv (convExchangeDeriv1 κ₁ κ₂ eps η) ρ = convExchangeDeriv2 κ₁ κ₂ eps η ρ :=
  (hasDerivAt_convExchangeDeriv1 κ₁ κ₂ eps η ρ heps).deriv

/-- Pointwise `deriv` of `convExchangeDeriv2 κ₁ κ₂ eps η` for `eps ≠ 0`. -/
theorem deriv_convExchangeDeriv2 (κ₁ κ₂ eps η ρ : ℝ) (heps : eps ≠ 0) :
    deriv (convExchangeDeriv2 κ₁ κ₂ eps η) ρ = convExchangeDeriv3 κ₁ κ₂ eps η ρ :=
  (hasDerivAt_convExchangeDeriv2 κ₁ κ₂ eps η ρ heps).deriv

end ExchangeCalculus

/-! ## 4. Dimensional-to-Non-Dimensional Reduction -/

section Reduction

/-- Map dimensional temperature–salinity state `(T, S)` to non-dimensional state `(x, y)`. -/
def nondimState (Ta T₀ S₀ αS αT : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 ((z 0 - T₀) / (Ta - T₀)) (αS * (z 1 - S₀) / (αT * (Ta - T₀)))

/-- Defining equation for `nondimState`. -/
theorem nondimState_def (Ta T₀ S₀ αS αT : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    nondimState Ta T₀ S₀ αS αT z =
      vec2 ((z 0 - T₀) / (Ta - T₀)) (αS * (z 1 - S₀) / (αT * (Ta - T₀))) := rfl

/-- Map non-dimensional state `(x, y)` back to dimensional temperature–salinity state `(T, S)`. -/
def dimState (Ta T₀ S₀ αS αT : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (T₀ + (Ta - T₀) * w 0) (S₀ + (αT * (Ta - T₀) / αS) * w 1)

/-- Defining equation for `dimState`. -/
theorem dimState_def (Ta T₀ S₀ αS αT : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    dimState Ta T₀ S₀ αS αT w =
      vec2 (T₀ + (Ta - T₀) * w 0) (S₀ + (αT * (Ta - T₀) / αS) * w 1) := rfl

/-- Left inverse property `nondimState (dimState w) = w` under positive temperature difference and
positive expansion coefficients. -/
theorem nondimState_dimState {Ta T₀ S₀ αS αT : ℝ}
    (hT : T₀ < Ta) (hαS : 0 < αS) (hαT : 0 < αT) (w : EuclideanSpace ℝ (Fin 2)) :
    nondimState Ta T₀ S₀ αS αT (dimState Ta T₀ S₀ αS αT w) = w := by
  have hTd : Ta - T₀ ≠ 0 := (sub_pos.mpr hT).ne'
  ext i
  fin_cases i
  · simp [nondimState, dimState]; field_simp
  · simp [nondimState, dimState]; field_simp [hαS.ne', hαT.ne', hTd]

/-- Right inverse property `dimState (nondimState z) = z` under positive temperature difference and
positive expansion coefficients. -/
theorem dimState_nondimState {Ta T₀ S₀ αS αT : ℝ}
    (hT : T₀ < Ta) (hαS : 0 < αS) (hαT : 0 < αT) (z : EuclideanSpace ℝ (Fin 2)) :
    dimState Ta T₀ S₀ αS αT (nondimState Ta T₀ S₀ αS αT z) = z := by
  have hTd : Ta - T₀ ≠ 0 := (sub_pos.mpr hT).ne'
  ext i
  fin_cases i
  · simp [nondimState, dimState]; field_simp; ring
  · simp [nondimState, dimState]; field_simp [hαS.ne', hαT.ne', hTd]; ring

private lemma nondim_exchange_eq (γ Ta T₀ S₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ)
    (hγ : 0 < γ) (hT : T₀ < Ta) (hρ : 0 < ρ₀) (hαT : 0 < αT) (heps : eps ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    convExchange2D (k₁ / γ) (k₂ / γ) (eps / (ρ₀ * αT * (Ta - T₀)))
        (gStar / (ρ₀ * αT * (Ta - T₀))) (nondimState Ta T₀ S₀ αS αT u) =
      dimExchange k₁ k₂ eps ρ₀ gStar (dimDensity ρ₀ αS αT T₀ S₀ (u 0) (u 1)) / γ := by
  have hTd : Ta - T₀ ≠ 0 := (sub_pos.mpr hT).ne'
  rw [convExchange2D_def, convExchange_def, dimExchange_def, density_def, dimDensity_def]
  simp only [nondimState, vec2_apply_zero, vec2_apply_one]
  have harg :
      ((αS * (u 1 - S₀) / (αT * (Ta - T₀)) - (u 0 - T₀) / (Ta - T₀)) -
          gStar / (ρ₀ * αT * (Ta - T₀))) / (eps / (ρ₀ * αT * (Ta - T₀))) =
        (ρ₀ * (1 + αS * (u 1 - S₀) - αT * (u 0 - T₀)) - ρ₀ - gStar) / eps := by
    field_simp [hρ.ne', hαT.ne', hTd, heps]
    ring
  rw [harg]
  field_simp [hγ.ne']

private lemma welanderField_nondimState (γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ)
    (hγ : 0 < γ) (hT : T₀ < Ta) (hρ : 0 < ρ₀) (hαT : 0 < αT)
    (hH : H ≠ 0) (heps : eps ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    welanderField (k₁ / γ) (k₂ / γ) (eps / (ρ₀ * αT * (Ta - T₀)))
        (αS * F₀ * S₀ / (γ * αT * (Ta - T₀) * H)) (gStar / (ρ₀ * αT * (Ta - T₀)))
        (nondimState Ta T₀ S₀ αS αT u) =
      vec2
        (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT u 0 / (γ * (Ta - T₀)))
        (αS * dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT u 1 /
          (γ * αT * (Ta - T₀))) := by
  have hTd : Ta - T₀ ≠ 0 := (sub_pos.mpr hT).ne'
  have hK := nondim_exchange_eq γ Ta T₀ S₀ k₁ k₂ ρ₀ gStar eps αS αT hγ hT hρ hαT heps u
  rw [← vec2_eta (welanderField _ _ _ _ _ _), vec2_eq_iff]
  constructor
  · simp only [welanderField_apply_zero, dimWelanderField_apply_zero]
    rw [hK]
    simp only [nondimState, vec2_apply_zero]
    field_simp [hγ.ne', hTd]
    ring
  · simp only [welanderField_apply_one, dimWelanderField_apply_one]
    rw [hK]
    simp only [nondimState, vec2_apply_one]
    field_simp [hγ.ne', hαT.ne', hTd, hH]

/-- **Dimensional-to-nondimensional reduction theorem**: under positive relaxation rate `γ`,
temperature difference `Ta - T₀`, reference density `ρ₀`, expansion coefficients `αS, αT`, and
nonzero depth `H` and switching timescale `eps`, rescaling time by `τ = γ t` and state by
`nondimState` maps `HasDerivAt` trajectories of `dimWelanderField` bijectively (`iff`) to
`HasDerivAt` trajectories of `welanderField`. -/
theorem dimWelander_iff_nondimWelander
    {γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ}
    (hγ : 0 < γ) (hT : T₀ < Ta) (hρ : 0 < ρ₀) (hαS : 0 < αS) (hαT : 0 < αT)
    (hH : H ≠ 0) (heps : eps ≠ 0) (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (∀ t : ℝ, HasDerivAt z
      (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t)) t) ↔
    (∀ τ : ℝ, HasDerivAt (fun s ↦ nondimState Ta T₀ S₀ αS αT (z (s / γ)))
      (welanderField (k₁ / γ) (k₂ / γ) (eps / (ρ₀ * αT * (Ta - T₀)))
        (αS * F₀ * S₀ / (γ * αT * (Ta - T₀) * H)) (gStar / (ρ₀ * αT * (Ta - T₀)))
        (nondimState Ta T₀ S₀ αS αT (z (τ / γ)))) τ) := by
  have hTd : Ta - T₀ ≠ 0 := (sub_pos.mpr hT).ne'
  constructor
  · intro hz τ
    rw [welanderField_nondimState γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT
      hγ hT hρ hαT hH heps (z (τ / γ))]
    obtain ⟨hz0, hz1⟩ := hasDerivAt_euclideanSpace_fin2_iff.mp (hz (τ / γ))
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / γ) (1 / γ) τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' τ).div_const γ
    have hw0 : HasDerivAt (fun s ↦ (z (s / γ) 0 - T₀) / (Ta - T₀))
        (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z (τ / γ)) 0 /
          (γ * (Ta - T₀))) τ := by
      have hd := ((hz0.comp τ hdiv).sub_const T₀).div_const (Ta - T₀)
      have hval : dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z (τ / γ)) 0 *
          (1 / γ) / (Ta - T₀) =
          dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z (τ / γ)) 0 /
            (γ * (Ta - T₀)) := by
        field_simp [hγ.ne', hTd]
      simpa only [Function.comp_def, hval] using hd
    have hw1 : HasDerivAt (fun s ↦ αS * (z (s / γ) 1 - S₀) / (αT * (Ta - T₀)))
        (αS * dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z (τ / γ)) 1 /
          (γ * αT * (Ta - T₀))) τ := by
      have hd := (((hz1.comp τ hdiv).sub_const S₀).const_mul αS).div_const (αT * (Ta - T₀))
      have hval : αS *
          (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z (τ / γ)) 1 * (1 / γ)) /
          (αT * (Ta - T₀)) =
          αS * dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z (τ / γ)) 1 /
            (γ * αT * (Ta - T₀)) := by
        field_simp [hγ.ne', hαT.ne', hTd]
      simpa only [Function.comp_def, hval] using hd
    exact hasDerivAt_vec2 hw0 hw1
  · intro hw t
    have hz_eq : z = fun s ↦
        dimState Ta T₀ S₀ αS αT (nondimState Ta T₀ S₀ αS αT (z ((γ * s) / γ))) := by
      ext s i
      have hs : (γ * s) / γ = s := mul_div_cancel_left₀ s hγ.ne'
      rw [hs, dimState_nondimState hT hαS hαT]
    have hgt : (γ * t) / γ = t := mul_div_cancel_left₀ t hγ.ne'
    obtain ⟨hw0, hw1⟩ := hasDerivAt_euclideanSpace_fin2_iff.mp (hw (γ * t))
    rw [hgt] at hw0 hw1
    have hvf := welanderField_nondimState γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT
      hγ hT hρ hαT hH heps (z t)
    rw [hvf] at hw0 hw1
    simp only [vec2_apply_zero] at hw0
    simp only [vec2_apply_one] at hw1
    have hmul : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
      simpa using (hasDerivAt_id' t).const_mul γ
    have hz0 : HasDerivAt
        (fun s ↦ T₀ + (Ta - T₀) * ((z ((γ * s) / γ) 0 - T₀) / (Ta - T₀)))
        (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t) 0) t := by
      have hd := ((hw0.comp t hmul).const_mul (Ta - T₀)).const_add T₀
      have hval : (Ta - T₀) *
          (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t) 0 /
            (γ * (Ta - T₀)) * γ) =
          dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t) 0 := by
        field_simp [hγ.ne', hTd]
      simpa only [Function.comp_def, nondimState, vec2_apply_zero, hval] using hd
    have hz1 : HasDerivAt
        (fun s ↦ S₀ + (αT * (Ta - T₀) / αS) *
          (αS * (z ((γ * s) / γ) 1 - S₀) / (αT * (Ta - T₀))))
        (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t) 1) t := by
      have hd := ((hw1.comp t hmul).const_mul (αT * (Ta - T₀) / αS)).const_add S₀
      have hval : (αT * (Ta - T₀) / αS) *
          (αS * dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t) 1 /
            (γ * αT * (Ta - T₀)) * γ) =
          dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t) 1 := by
        field_simp [hγ.ne', hαS.ne', hαT.ne', hTd]
      simpa only [Function.comp_def, nondimState, vec2_apply_one, hval] using hd
    have hrec := hasDerivAt_vec2 hz0 hz1
    have hfun : (fun s ↦ vec2
        (T₀ + (Ta - T₀) * ((z ((γ * s) / γ) 0 - T₀) / (Ta - T₀)))
        (S₀ + (αT * (Ta - T₀) / αS) *
          (αS * (z ((γ * s) / γ) 1 - S₀) / (αT * (Ta - T₀))))) = z := by
      simpa [dimState, nondimState] using hz_eq.symm
    rwa [hfun] at hrec

/-- Explicit equivalence (`Equiv`) between global `HasDerivAt` solutions of the dimensional and
non-dimensional Welander models. -/
def dimWelanderSolEquiv
    {γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT : ℝ}
    (hγ : 0 < γ) (hT : T₀ < Ta) (hρ : 0 < ρ₀) (hαS : 0 < αS) (hαT : 0 < αT)
    (hH : H ≠ 0) (heps : eps ≠ 0) :
    {z : ℝ → EuclideanSpace ℝ (Fin 2) //
      ∀ t : ℝ, HasDerivAt z
        (dimWelanderField γ Ta T₀ S₀ H F₀ k₁ k₂ ρ₀ gStar eps αS αT (z t)) t} ≃
    {w : ℝ → EuclideanSpace ℝ (Fin 2) //
      ∀ τ : ℝ, HasDerivAt w
        (welanderField (k₁ / γ) (k₂ / γ) (eps / (ρ₀ * αT * (Ta - T₀)))
          (αS * F₀ * S₀ / (γ * αT * (Ta - T₀) * H)) (gStar / (ρ₀ * αT * (Ta - T₀)))
          (w τ)) τ} where
  toFun z := ⟨fun τ ↦ nondimState Ta T₀ S₀ αS αT (z.1 (τ / γ)),
    (dimWelander_iff_nondimWelander hγ hT hρ hαS hαT hH heps z.1).mp z.2⟩
  invFun w := ⟨fun t ↦ dimState Ta T₀ S₀ αS αT (w.1 (γ * t)), by
    refine (dimWelander_iff_nondimWelander hγ hT hρ hαS hαT hH heps
      (fun t ↦ dimState Ta T₀ S₀ αS αT (w.1 (γ * t)))).mpr ?_
    intro τ
    have h1 : (fun s ↦ nondimState Ta T₀ S₀ αS αT
        (dimState Ta T₀ S₀ αS αT (w.1 (γ * (s / γ))))) = w.1 := funext fun s ↦ by
      rw [mul_div_cancel₀ s hγ.ne', nondimState_dimState hT hαS hαT]
    have h2 : nondimState Ta T₀ S₀ αS αT
        (dimState Ta T₀ S₀ αS αT (w.1 (γ * (τ / γ)))) = w.1 τ := congrFun h1 τ
    rw [h1, h2]
    exact w.2 τ⟩
  left_inv z := Subtype.ext <| funext fun t ↦ by
    simp only [mul_div_cancel_left₀ t hγ.ne', dimState_nondimState hT hαS hαT]
  right_inv w := Subtype.ext <| funext fun τ ↦ by
    simp only [mul_div_cancel₀ τ hγ.ne', nondimState_dimState hT hαS hαT]

end Reduction

/-! ## 5. Global Well-Posedness and Absorbing Box for `welanderField` -/

section GlobalODE

/-- Smoothness (`ContDiff ℝ ⊤`) of `density`. -/
theorem contDiff_density : ContDiff ℝ ⊤ density := by
  have heq : density = fun z : EuclideanSpace ℝ (Fin 2) ↦ coord1CLM z - coord0CLM z := by
    ext z
    simp [coord0CLM_apply, coord1CLM_apply, density]
  rw [heq]
  exact coord1CLM.contDiff.sub coord0CLM.contDiff

/-- Smoothness (`ContDiff ℝ ⊤`) of `convExchange2D` for `eps ≠ 0`. -/
theorem contDiff_convExchange2D (κ₁ κ₂ eps η : ℝ) (heps : eps ≠ 0) :
    ContDiff ℝ ⊤ (convExchange2D κ₁ κ₂ eps η) :=
  (contDiff_convExchange κ₁ κ₂ eps η heps).comp contDiff_density

/-- Smoothness (`ContDiff ℝ ⊤`) of `welanderField` for `eps ≠ 0`. -/
theorem contDiff_welanderField (κ₁ κ₂ eps μ η : ℝ) (heps : eps ≠ 0) :
    ContDiff ℝ ⊤ (welanderField κ₁ κ₂ eps μ η) := by
  have hK : ContDiff ℝ ⊤ (convExchange2D κ₁ κ₂ eps η) :=
    contDiff_convExchange2D κ₁ κ₂ eps η heps
  have hx0 : ContDiff ℝ ⊤ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = coord0CLM :=
      funext fun z ↦ (coord0CLM_apply z).symm
    rw [heq]
    exact coord0CLM.contDiff
  have hx1 : ContDiff ℝ ⊤ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) = coord1CLM :=
      funext fun z ↦ (coord1CLM_apply z).symm
    rw [heq]
    exact coord1CLM.contDiff
  have h0 : ContDiff ℝ ⊤ fun z ↦ 1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0 :=
    (contDiff_const.sub hx0).sub (hK.mul hx0)
  have h1 : ContDiff ℝ ⊤ fun z ↦ μ - convExchange2D κ₁ κ₂ eps η z * z 1 :=
    contDiff_const.sub (hK.mul hx1)
  exact contDiff_vec2 h0 h1

/-- Local Lipschitz continuity of `welanderField` for `eps ≠ 0`. -/
theorem locallyLipschitz_welanderField (κ₁ κ₂ eps μ η : ℝ) (heps : eps ≠ 0) :
    LocallyLipschitz (welanderField κ₁ κ₂ eps μ η) :=
  ((contDiff_welanderField κ₁ κ₂ eps μ η heps).of_le le_top).locallyLipschitz

private def hingeSq (s : ℝ) : ℝ := (max s 0) ^ 2

private lemma hasDerivAt_hingeSq (s : ℝ) : HasDerivAt hingeSq (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : hingeSq =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hs) fun u hu ↦ by simp [hingeSq, le_of_lt hu]
    simpa [max_eq_right hs.le] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlow : ∀ t : ℝ, (0 : ℝ) ≤ t⁻¹ • (hingeSq (0 + t) - hingeSq 0) := fun t ↦ by
      simp only [zero_add, hingeSq, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_eq_mul]
      rcases le_total 0 t with ht | ht
      · positivity
      · simp [max_eq_right ht]
    have hupp : ∀ t : ℝ, t⁻¹ • (hingeSq (0 + t) - hingeSq 0) ≤ |t| := fun t ↦ by
      simp only [zero_add, hingeSq, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_eq_mul]
      rcases le_total t 0 with ht | ht
      · simp [max_eq_right ht, abs_nonneg t]
      · rw [max_eq_left ht, abs_of_nonneg ht]
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp
        · rw [inv_mul_eq_div, div_le_iff₀ ht_pos]
          nlinarith
    have habs : Tendsto (abs : ℝ → ℝ) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs hlow hupp
  · have heq : hingeSq =ᶠ[𝓝 s] fun u : ℝ ↦ u ^ 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds hs) fun u hu ↦ by simp [hingeSq, le_of_lt hu]
    simpa [max_eq_left hs.le] using ((hasDerivAt_id' s).pow 2).congr_of_eventuallyEq heq

/-- Global forward existence and uniqueness for `welanderField` on `[0, ∞)` when `0 < κ₁`,
`0 < κ₂`, and `eps ≠ 0`, proved via Lyapunov sublevel trapping and
`ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt`. -/
theorem existsUnique_globalForwardODESol_welanderField
    {κ₁ κ₂ eps : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (heps : eps ≠ 0)
    (μ η : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol (welanderField κ₁ κ₂ eps μ η) Set.univ z₀ z ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol (welanderField κ₁ κ₂ eps μ η) Set.univ z₀ w →
        Set.EqOn w z (Set.Ici 0) := by
  let κm : ℝ := min κ₁ κ₂
  have hκm : 0 < κm := lt_min hκ₁ hκ₂
  let c : ℝ := min 1 κm
  have hc : 0 < c := lt_min zero_lt_one hκm
  have hc1 : c ≤ 1 := min_le_left 1 κm
  have hck : c ≤ κm := min_le_right 1 κm
  let C : ℝ := (1 / 2 : ℝ) + μ ^ 2 / (2 * κm)
  let R₀ : ℝ := C / c
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * (coord0CLM z ^ 2 + coord1CLM z ^ 2)
  let W' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun z ↦ z 0 • coord0CLM + z 1 • coord1CLM
  have hW' : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt W (W' z) z := fun z ↦ by
    refine ((coord0CLM.hasFDerivAt.pow 2).add
      (coord1CLM.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ) |>.congr_fderiv ?_
    ext h
    simp [W', coord0CLM_apply, coord1CLM_apply]
    ring
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ hingeSq (W z - R₀)
  let V' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun z ↦ (2 * max (W z - R₀) 0) • W' z
  have hV' : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), HasFDerivAt V (V' z) z :=
    fun z _ ↦ by
      have hd := (hasDerivAt_hingeSq (W z - R₀)).comp_hasFDerivAt z ((hW' z).sub_const R₀)
      simpa only [Function.comp_def] using hd
  have hdiss : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      V' z (welanderField κ₁ κ₂ eps μ η z) ≤ 0 := fun z _ ↦ by
    rcases le_total (W z) R₀ with hle | hgt
    · have hmax : max (W z - R₀) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      simp [V', hmax]
    · have hmax : 0 ≤ 2 * max (W z - R₀) 0 := by positivity
      let K : ℝ := convExchange2D κ₁ κ₂ eps η z
      have hK : κm ≤ K := min_le_convExchange κ₁ κ₂ eps η (density z)
      have hx_le : z 0 * (1 - z 0 - K * z 0) ≤ (1 / 2 : ℝ) - (1 / 2 : ℝ) * z 0 ^ 2 := by
        nlinarith [sq_nonneg (z 0 - 1), mul_nonneg (hκm.le.trans hK) (sq_nonneg (z 0))]
      have hy_le : z 1 * (μ - K * z 1) ≤ μ ^ 2 / (2 * κm) - (κm / 2) * z 1 ^ 2 := by
        have hmul : 0 ≤ κm * ((μ ^ 2 / (2 * κm) - (κm / 2) * z 1 ^ 2) -
            z 1 * (μ - K * z 1)) := by
          have heq : κm * ((μ ^ 2 / (2 * κm) - (κm / 2) * z 1 ^ 2) - z 1 * (μ - K * z 1)) =
              (1 / 2 : ℝ) * (κm * z 1 - μ) ^ 2 + κm * (K - κm) * z 1 ^ 2 := by
            field_simp
            ring
          rw [heq]
          have hsub : 0 ≤ K - κm := sub_nonneg.mpr hK
          positivity
        linarith [nonneg_of_mul_nonneg_right hmul hκm]
      have hW_dot : W' z (welanderField κ₁ κ₂ eps μ η z) ≤ C - c * W z := by
        have happly : W' z (welanderField κ₁ κ₂ eps μ η z) =
            z 0 * (1 - z 0 - K * z 0) + z 1 * (μ - K * z 1) := by
          simp [W', coord0CLM_apply, coord1CLM_apply, K]
        have hcW : c * W z ≤ (1 / 2 : ℝ) * z 0 ^ 2 + (κm / 2) * z 1 ^ 2 := by
          have h0 : c * ((1 / 2 : ℝ) * z 0 ^ 2) ≤ (1 / 2 : ℝ) * z 0 ^ 2 := by
            nlinarith [sq_nonneg (z 0)]
          have h1 : c * ((1 / 2 : ℝ) * z 1 ^ 2) ≤ (κm / 2) * z 1 ^ 2 := by
            nlinarith [sq_nonneg (z 1)]
          simp only [W, coord0CLM_apply, coord1CLM_apply]
          linarith
        dsimp [C]
        linarith
      have hW_neg : W' z (welanderField κ₁ κ₂ eps μ η z) ≤ 0 := by
        have hcR : C = c * R₀ := (mul_div_cancel₀ C hc.ne').symm
        nlinarith
      simpa [V', smul_apply, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos hmax hW_neg
  let M : ℝ := max (R₀ + √(V z₀)) 0
  let R : ℝ := √(2 * M)
  have hsub : {z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) | V z ≤ V z₀} ⊆
      Metric.closedBall 0 R := fun z hz ↦ by
    have hsq : (max (W z - R₀) 0) ^ 2 ≤ V z₀ := hz.2
    have hle1 : max (W z - R₀) 0 ≤ √(V z₀) := Real.le_sqrt_of_sq_le hsq
    have hW_le : W z ≤ M := (by linarith [le_max_left (W z - R₀) 0] : W z ≤ R₀ + √(V z₀)).trans
      (le_max_left _ _)
    have hnorm_sq : ‖z‖ ^ 2 = 2 * W z := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [W, coord0CLM_apply, coord1CLM_apply]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨z, hz, _, _, huniq⟩ :=
    ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_univ
      (locallyLipschitz_welanderField κ₁ κ₂ eps μ η heps).locallyLipschitzOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
      (Set.subset_univ _) (Set.mem_univ z₀) hsub hV' hdiss
  exact ⟨z, hz, huniq⟩

/-- Positively invariant rectangular absorbing box `[0, 1] × [0, μ / κ₁]` for the
non-dimensional adjusted Welander model. -/
def absorbingBox (κ₁ μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ μ / κ₁}

/-- Defining equation for `absorbingBox`. -/
theorem absorbingBox_def (κ₁ μ : ℝ) :
    absorbingBox κ₁ μ = {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ μ / κ₁} := rfl

/-- Membership characterization for `absorbingBox`. -/
@[simp, grind =]
theorem mem_absorbingBox_iff {κ₁ μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ absorbingBox κ₁ μ ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ μ / κ₁ := Iff.rfl

/-- Any point in `absorbingBox κ₁ μ` satisfies `-1 ≤ density z`. -/
theorem density_ge_neg_one_of_mem_absorbingBox {κ₁ μ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ absorbingBox κ₁ μ) : -1 ≤ density z := by
  rw [mem_absorbingBox_iff] at hz
  rw [density_def]
  linarith

/-- Positive forward invariance of `absorbingBox κ₁ μ` under `welanderField` when `0 < κ₁`,
`κ₁ ≤ κ₂`, and `0 ≤ μ`. -/
theorem absorbingBox_positivelyInvariant
    {κ₁ κ₂ eps μ η : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hμ : 0 ≤ μ)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz0 : z 0 ∈ absorbingBox κ₁ μ)
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (welanderField κ₁ κ₂ eps μ η (z t)) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ absorbingBox κ₁ μ := by
  have hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ z s 0)
        (1 - z t 0 - convExchange2D κ₁ κ₂ eps η (z t) * z t 0) (Set.Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hz t ht)).1
  have hy : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ z s 1)
        (μ - convExchange2D κ₁ κ₂ eps η (z t) * z t 1) (Set.Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_euclideanSpace_fin2_iff.mp (hz t ht)).2
  have hx_cont : ContinuousOn (fun s ↦ z s 0) (Set.Ici 0) :=
    fun t ht ↦ (hx t ht).continuousWithinAt
  have hy_cont : ContinuousOn (fun s ↦ z s 1) (Set.Ici 0) :=
    fun t ht ↦ (hy t ht).continuousWithinAt
  have hK : ∀ t : ℝ, κ₁ ≤ convExchange2D κ₁ κ₂ eps η (z t) := fun t ↦
    convExchange_ge_left hκ eps η (density (z t))
  rw [mem_absorbingBox_iff] at hz0
  have hx_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ z t 0 := fun t ht ↦ by
    have h := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hx_cont.neg
      (fun s hs ↦ ((hx s hs).mono (Set.Ici_subset_Ici.mpr hs)).neg)
      (by linarith [hz0.1] : -z 0 0 ≤ 0)
      (fun s _ hgt ↦ by
        have hxs : z s 0 < 0 := by dsimp at hgt; linarith
        nlinarith [hK s])
      t ht
    dsimp at h
    linarith
  have hx_le_one : ∀ t ∈ Set.Ici (0 : ℝ), z t 0 ≤ 1 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hx_cont
      (fun s hs ↦ (hx s hs).mono (Set.Ici_subset_Ici.mpr hs))
      hz0.2.1
      (fun s _ hgt ↦ by nlinarith [hK s])
  have hy_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ z t 1 := fun t ht ↦ by
    have h := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy_cont.neg
      (fun s hs ↦ ((hy s hs).mono (Set.Ici_subset_Ici.mpr hs)).neg)
      (by linarith [hz0.2.2.1] : -z 0 1 ≤ 0)
      (fun s _ hgt ↦ by
        have hys : z s 1 < 0 := by dsimp at hgt; linarith
        nlinarith [hK s])
      t ht
    dsimp at h
    linarith
  have hy_le : ∀ t ∈ Set.Ici (0 : ℝ), z t 1 ≤ μ / κ₁ :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy_cont
      (fun s hs ↦ (hy s hs).mono (Set.Ici_subset_Ici.mpr hs))
      hz0.2.2.2
      (fun s _ hgt ↦ by
        have hbox : 0 ≤ μ / κ₁ := div_nonneg hμ hκ₁.le
        have hys_pos : 0 < z s 1 := hbox.trans_lt hgt
        have h1 : μ = κ₁ * (μ / κ₁) := (mul_div_cancel₀ μ hκ₁.ne').symm
        have h2 : κ₁ * (μ / κ₁) < κ₁ * z s 1 := mul_lt_mul_of_pos_left hgt hκ₁
        have h3 : κ₁ * z s 1 ≤ convExchange2D κ₁ κ₂ eps η (z s) * z s 1 :=
          mul_le_mul_of_nonneg_right (hK s) hys_pos.le
        linarith)
  intro t ht
  exact ⟨hx_nonneg t ht, hx_le_one t ht, hy_nonneg t ht, hy_le t ht⟩

/-- Forward invariance of `absorbingBox κ₁ μ` along any `ODE.IsGlobalForwardODESol` of
`welanderField`. -/
theorem mem_absorbingBox_of_isGlobalForwardODESol
    {κ₁ κ₂ eps μ η : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hμ : 0 ≤ μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ absorbingBox κ₁ μ)
    (hz : ODE.IsGlobalForwardODESol (welanderField κ₁ κ₂ eps μ η) Set.univ z₀ z) :
    ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ absorbingBox κ₁ μ :=
  absorbingBox_positivelyInvariant hκ₁ hκ hμ (hz.apply_zero ▸ hz₀)
    (fun _ ht ↦ hz.hasDerivWithinAt ht)

private lemma exists_isLocalMin_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf : Continuous f) (hT : 0 < T) (hper : ∀ t : ℝ, f (t + T) = f t) :
    ∃ t₀ : ℝ, IsLocalMin f t₀ ∧ ∀ t : ℝ, f t₀ ≤ f t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hf.continuousOn
  have hshift : ∀ n : ℤ, ∀ t : ℝ, f (t + (n : ℝ) * T) = f t := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
        intro t
        have heq : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by
          push_cast
          ring
        rw [heq, hper, ih]
    | pred n ih =>
        intro t
        have heq : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T =
            (t - T) + ((-(n : ℤ) : ℤ) : ℝ) * T := by
          push_cast
          ring
        rw [heq, ih (t - T), ← hper (t - T), sub_add_cancel]
  have hglob : ∀ t : ℝ, f t₀ ≤ f t := fun t ↦ by
    let k : ℤ := ⌊t / T⌋
    let r : ℝ := t - (k : ℝ) * T
    have hr0 : 0 ≤ r := by
      have hk : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
      have hmul : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp hk
      dsimp [r]
      linarith
    have hrT : r ≤ T := by
      have hk : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have hmul : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hk
      dsimp [r]
      linarith
    have hfr : f r = f t := by
      have heq : r = t + ((-k : ℤ) : ℝ) * T := by dsimp [r]; push_cast; ring
      rw [heq, hshift (-k) t]
    simpa [hfr] using ht₀ ⟨hr0, hrT⟩
  exact ⟨t₀, Filter.Eventually.of_forall hglob, hglob⟩

private lemma exists_isLocalMax_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf : Continuous f) (hT : 0 < T) (hper : ∀ t : ℝ, f (t + T) = f t) :
    ∃ t₁ : ℝ, IsLocalMax f t₁ ∧ ∀ t : ℝ, f t ≤ f t₁ := by
  obtain ⟨t₁, _, hle⟩ := exists_isLocalMin_of_periodic hf.neg hT fun t ↦ by simp [hper t]
  have hge : ∀ t : ℝ, f t ≤ f t₁ := fun t ↦ neg_le_neg_iff.mp (hle t)
  exact ⟨t₁, Filter.Eventually.of_forall hge, hge⟩

/-- Every periodic solution of `welanderField` (for `0 < κ₁`, `κ₁ ≤ κ₂`, `0 ≤ μ`, and period
`0 < T`) lies inside `absorbingBox κ₁ μ` for all time `t : ℝ`. -/
theorem periodic_mem_absorbingBox
    {κ₁ κ₂ eps μ η T : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hμ : 0 ≤ μ) (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t : ℝ, HasDerivAt z (welanderField κ₁ κ₂ eps μ η (z t)) t)
    (hper : ∀ t : ℝ, z (t + T) = z t) :
    ∀ t : ℝ, z t ∈ absorbingBox κ₁ μ := by
  let x : ℝ → ℝ := fun t ↦ z t 0
  let y : ℝ → ℝ := fun t ↦ z t 1
  have hx' : ∀ t : ℝ,
      HasDerivAt x (1 - x t - convExchange2D κ₁ κ₂ eps η (z t) * x t) t := fun t ↦
    (hasDerivAt_euclideanSpace_fin2_iff.mp (hz t)).1
  have hy' : ∀ t : ℝ,
      HasDerivAt y (μ - convExchange2D κ₁ κ₂ eps η (z t) * y t) t := fun t ↦
    (hasDerivAt_euclideanSpace_fin2_iff.mp (hz t)).2
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx' t).continuousAt
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy' t).continuousAt
  have hx_per : ∀ t : ℝ, x (t + T) = x t := fun t ↦ by simp [x, hper t]
  have hy_per : ∀ t : ℝ, y (t + T) = y t := fun t ↦ by simp [y, hper t]
  have hK : ∀ t : ℝ, κ₁ ≤ convExchange2D κ₁ κ₂ eps η (z t) := fun t ↦
    convExchange_ge_left hκ eps η (density (z t))
  obtain ⟨t₀, hxmin, hxle⟩ := exists_isLocalMin_of_periodic hx_cont hT hx_per
  have hx0 : 0 ≤ x t₀ := by
    have hd := hxmin.hasDerivAt_eq_zero (hx' t₀)
    nlinarith [hK t₀]
  obtain ⟨t₁, hxmax, hxge⟩ := exists_isLocalMax_of_periodic hx_cont hT hx_per
  have hx1 : x t₁ ≤ 1 := by
    have hd := hxmax.hasDerivAt_eq_zero (hx' t₁)
    nlinarith [hK t₁]
  obtain ⟨s₀, hymin, hyle⟩ := exists_isLocalMin_of_periodic hy_cont hT hy_per
  have hy0 : 0 ≤ y s₀ := by
    have hd := hymin.hasDerivAt_eq_zero (hy' s₀)
    nlinarith [hK s₀]
  obtain ⟨s₁, hymax, hyge⟩ := exists_isLocalMax_of_periodic hy_cont hT hy_per
  have hy1 : y s₁ ≤ μ / κ₁ := by
    have hd := hymax.hasDerivAt_eq_zero (hy' s₁)
    have hKs₁_pos : 0 < convExchange2D κ₁ κ₂ eps η (z s₁) := hκ₁.trans_le (hK s₁)
    have hys₁ : y s₁ = μ / convExchange2D κ₁ κ₂ eps η (z s₁) := by
      field_simp [hKs₁_pos.ne']
      linarith
    rw [hys₁]
    exact div_le_div_of_nonneg_left hμ hκ₁ (hK s₁)
  intro t
  exact ⟨hx0.trans (hxle t), (hxge t).trans hx1, hy0.trans (hyle t), (hyge t).trans hy1⟩

/-- Every periodic solution of `welanderField` (for `0 < κ₁`, `κ₁ ≤ κ₂`, `0 ≤ μ`, and `0 < T`)
satisfies `0 ≤ z t 0 ≤ 1`, `0 ≤ z t 1 ≤ μ / κ₁`, and `-1 ≤ density (z t)` for all `t : ℝ`. -/
theorem periodic_bounds_of_welanderField
    {κ₁ κ₂ eps μ η T : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hμ : 0 ≤ μ) (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t : ℝ, HasDerivAt z (welanderField κ₁ κ₂ eps μ η (z t)) t)
    (hper : ∀ t : ℝ, z (t + T) = z t) (t : ℝ) :
    0 ≤ z t 0 ∧ z t 0 ≤ 1 ∧ 0 ≤ z t 1 ∧ z t 1 ≤ μ / κ₁ ∧ -1 ≤ density (z t) := by
  have hbox := periodic_mem_absorbingBox hκ₁ hκ hμ hT hz hper t
  exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2,
    density_ge_neg_one_of_mem_absorbingBox hbox⟩

end GlobalODE

end Papers.arxiv_2406_00646
