module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen, "Formalization of
Complexity Analysis of the First-order Algorithms for Convex Optimization", arXiv:2403.11437,
https://arxiv.org/abs/2403.11437v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2403_11437/README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Subgradients and Proximal Operators on Hilbert Spaces

This module formalizes the foundational smooth and nonsmooth convex-analytic primitives for
first-order optimization on real normed and Hilbert spaces from `arXiv:2403.11437v1`:

1. **Fréchet derivative and Hilbert gradient limit-quotient characterizations**: equivalence of
   `HasFDerivAt`, `HasFDerivWithinAt` on open sets, `HasGradientAt`, and `HasGradientWithinAt` on
   open sets with both unpunctured (`𝓝 0`) and punctured (`𝓝[≠] 0`) norm-quotient limits, together
   with the Riesz representation characterization of Hilbert-space gradients.
2. **Subgradients and subdifferentials**: `HasSubgradientWithinAt`, `HasSubgradientAt`,
   `subderivWithinAt`, and `subderivAt` on real inner product spaces; optimality of `0 ∈ ∂f(x)`,
   positive scalar homogeneity, Lipschitz norm bounds, interior nonemptiness via geometric
   Hahn–Banach separation, reduction to `{∇f(x)}` at differentiable points, and the
   Moreau–Rockafellar sum rule `∂f₁(x) + ∂f₂(x) = ∂(f₁ + f₂)(x)`.
3. **Proximal operators**: `proxProp`, `proxSet`, and `proxPoint`; nonemptiness and compactness of
   the proximal set for lower semicontinuous bounded-below objectives on proper spaces and for
   continuous convex objectives on arbitrary (possibly infinite-dimensional) Hilbert spaces;
   uniqueness of proximal points for convex functions; and the proximal–subgradient optimality
   characterization `u ∈ \mathrm{prox}_f(x) ↔ x - u ∈ ∂f(u)` along with its scaled variant and
   Euclidean norm benchmarks.

## Main declarations

* `Papers.arxiv_2403_11437.hasFDerivAt_iff_tendsto_div_norm`,
  `Papers.arxiv_2403_11437.hasFDerivAt_iff_tendsto_nhdsNE_div_norm`,
  `Papers.arxiv_2403_11437.hasFDerivWithinAt_isOpen_iff_tendsto_div_norm`,
  `Papers.arxiv_2403_11437.hasFDerivWithinAt_isOpen_iff_tendsto_nhdsNE_div_norm`: Fréchet
  derivative limit-quotient equivalences globally and on open subsets.
* `Papers.arxiv_2403_11437.hasGradientAt_iff_riesz`,
  `Papers.arxiv_2403_11437.hasGradientAt_iff_tendsto_abs_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientAt_iff_tendsto_nhdsNE_abs_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientAt_iff_tendsto_nhdsNE_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientWithinAt_isOpen_iff_tendsto_abs_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientWithinAt_isOpen_iff_tendsto_nhdsNE_abs_div_norm`: Riesz
  bridge and limit-quotient characterizations of `HasGradientAt` and `HasGradientWithinAt`.
* `Papers.arxiv_2403_11437.HasSubgradientWithinAt`, `Papers.arxiv_2403_11437.HasSubgradientAt`,
  `Papers.arxiv_2403_11437.subderivWithinAt`, `Papers.arxiv_2403_11437.subderivAt`:
  subgradients and subdifferentials on real inner product spaces.
* `Papers.arxiv_2403_11437.zero_mem_subderivAt_iff_isMinOn`,
  `Papers.arxiv_2403_11437.subderivAt_smul`,
  `Papers.arxiv_2403_11437.norm_le_of_mem_subderivAt_of_lipschitzWith`: global minimum
  optimality, positive homogeneity, and Lipschitz subgradient bound.
* `Papers.arxiv_2403_11437.subderivWithinAt_nonempty`,
  `Papers.arxiv_2403_11437.subderivAt_nonempty`,
  `Papers.arxiv_2403_11437.subderivWithinAt_nonempty_of_finiteDimensional`: interior existence of
  subgradients on Hilbert and finite-dimensional inner product spaces.
* `Papers.arxiv_2403_11437.subderivWithinAt_eq_gradient`,
  `Papers.arxiv_2403_11437.subderivAt_eq_gradient`: singleton subdifferential at smooth points
  of convex functions.
* `Papers.arxiv_2403_11437.subderivAt_add`,
  `Papers.arxiv_2403_11437.subderivAt_add_of_finiteDimensional`: Moreau–Rockafellar
  subdifferential sum rule.
* `Papers.arxiv_2403_11437.proxProp`, `Papers.arxiv_2403_11437.proxSet`,
  `Papers.arxiv_2403_11437.proxPoint`: proximal minimization predicate, proximal set, and
  canonical choice of proximal point.
* `Papers.arxiv_2403_11437.proxSet_compact_of_lowersemi`,
  `Papers.arxiv_2403_11437.prox_unique_of_convex`,
  `Papers.arxiv_2403_11437.proxSet_compact_of_convex`,
  `Papers.arxiv_2403_11437.existsUnique_proxProp_of_convex`: well-posedness, compactness, and
  uniqueness of the proximal operator.
* `Papers.arxiv_2403_11437.prox_iff_subderiv`,
  `Papers.arxiv_2403_11437.prox_smul_iff_subderiv`: proximal–subgradient optimality equivalence
  and positive step-size scaling law.
* `Papers.arxiv_2403_11437.subderivAt_norm_zero`,
  `Papers.arxiv_2403_11437.subderivAt_norm_zero_euclidean2`,
  `Papers.arxiv_2403_11437.proxProp_norm_zero_iff`,
  `Papers.arxiv_2403_11437.proxProp_norm_zero_zero`: closed unit ball subdifferential and
  soft-thresholding benchmark at the origin for the Euclidean norm.

## Source correspondence

* Section 2.1 and Section 3.1: `Papers.arxiv_2403_11437.hasFDerivAt_iff_tendsto_div_norm`,
  `Papers.arxiv_2403_11437.hasFDerivAt_iff_tendsto_nhdsNE_div_norm`,
  `Papers.arxiv_2403_11437.hasFDerivWithinAt_isOpen_iff_tendsto_div_norm`,
  `Papers.arxiv_2403_11437.hasFDerivWithinAt_isOpen_iff_tendsto_nhdsNE_div_norm`.
* Section 4.1: `Papers.arxiv_2403_11437.hasGradientAt_iff_riesz`,
  `Papers.arxiv_2403_11437.hasGradientAt_iff_tendsto_abs_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientAt_iff_tendsto_nhdsNE_abs_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientAt_iff_tendsto_nhdsNE_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientWithinAt_isOpen_iff_tendsto_abs_div_norm`,
  `Papers.arxiv_2403_11437.hasGradientWithinAt_isOpen_iff_tendsto_nhdsNE_abs_div_norm`.
* Section 2.1, Section 3.2, and Section 4.2:
  `Papers.arxiv_2403_11437.HasSubgradientWithinAt`, `Papers.arxiv_2403_11437.HasSubgradientAt`,
  `Papers.arxiv_2403_11437.subderivWithinAt`, `Papers.arxiv_2403_11437.subderivAt`,
  `Papers.arxiv_2403_11437.subderivWithinAt_nonempty`,
  `Papers.arxiv_2403_11437.subderivWithinAt_nonempty_of_finiteDimensional`,
  `Papers.arxiv_2403_11437.subderivWithinAt_eq_gradient`,
  `Papers.arxiv_2403_11437.subderivAt_add`.
* Section 2.1 and Section 7:
  `Papers.arxiv_2403_11437.proxProp`, `Papers.arxiv_2403_11437.proxSet`,
  `Papers.arxiv_2403_11437.proxPoint`, `Papers.arxiv_2403_11437.proxSet_compact_of_lowersemi`,
  `Papers.arxiv_2403_11437.proxSet_compact_of_convex`,
  `Papers.arxiv_2403_11437.prox_unique_of_convex`,
  `Papers.arxiv_2403_11437.prox_iff_subderiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11437

open Filter Set
open scoped InnerProductSpace Pointwise Topology

/-! ### Fréchet derivative and Hilbert gradient limit-quotient characterizations -/

section FDerivLimits

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma tendsto_nhds_zero_iff_nhdsNE_zero {φ : E → ℝ} (h₀ : φ 0 = 0) :
    Tendsto φ (𝓝 0) (𝓝 0) ↔ Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
  rw [← nhdsNE_sup_pure (0 : E), tendsto_sup]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h₀ ▸ tendsto_pure_nhds φ 0⟩⟩

/-- Characterization of `HasFDerivAt` by the norm-quotient limit as `h → 0` in `𝓝 0`. -/
theorem hasFDerivAt_iff_tendsto_div_norm {f : E → F} {A : E →L[𝕜] F} {x : E} :
    HasFDerivAt f A x ↔
      Tendsto (fun h ↦ ‖f (x + h) - f x - A h‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← Asymptotics.isLittleO_norm_left,
    ← Asymptotics.isLittleO_norm_right, Asymptotics.isLittleO_iff_tendsto]
  intro h hh
  rw [norm_eq_zero.mp hh, add_zero, sub_self, map_zero, sub_self, norm_zero]

/-- Characterization of `HasFDerivAt` by the punctured norm-quotient limit along `𝓝[≠] 0`,
where `‖h‖ ≠ 0` at every point of the domain filter. -/
theorem hasFDerivAt_iff_tendsto_nhdsNE_div_norm {f : E → F} {A : E →L[𝕜] F} {x : E} :
    HasFDerivAt f A x ↔
      Tendsto (fun h ↦ ‖f (x + h) - f x - A h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto_div_norm]
  refine tendsto_nhds_zero_iff_nhdsNE_zero ?_
  simp

/-- On an open subset `U` containing `x`, `HasFDerivWithinAt f A U x` is equivalent to the
norm-quotient limit along `𝓝 0`. -/
theorem hasFDerivWithinAt_isOpen_iff_tendsto_div_norm {f : E → F} {A : E →L[𝕜] F} {U : Set E}
    {x : E} (hU : IsOpen U) (hx : x ∈ U) :
    HasFDerivWithinAt f A U x ↔
      Tendsto (fun h ↦ ‖f (x + h) - f x - A h‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivWithinAt_of_isOpen hU hx, hasFDerivAt_iff_tendsto_div_norm]

/-- On an open subset `U` containing `x`, `HasFDerivWithinAt f A U x` is equivalent to the
punctured norm-quotient limit along `𝓝[≠] 0`. -/
theorem hasFDerivWithinAt_isOpen_iff_tendsto_nhdsNE_div_norm {f : E → F} {A : E →L[𝕜] F}
    {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U) :
    HasFDerivWithinAt f A U x ↔
      Tendsto (fun h ↦ ‖f (x + h) - f x - A h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivWithinAt_of_isOpen hU hx, hasFDerivAt_iff_tendsto_nhdsNE_div_norm]

end FDerivLimits

section GradientLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Riesz representation characterization of `HasGradientAt`: `g` is the gradient of `f` at `x`
if and only if `f` admits a Fréchet derivative `A` at `x` represented by inner product with `g`. -/
theorem hasGradientAt_iff_riesz {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔ ∃ A : E →L[ℝ] ℝ, HasFDerivAt f A x ∧ ∀ h : E, A h = ⟪g, h⟫_ℝ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  constructor
  · intro hg
    exact ⟨InnerProductSpace.toDual ℝ E g, hg, fun h ↦ rfl⟩
  · rintro ⟨A, hA, hAg⟩
    have hEq : A = InnerProductSpace.toDual ℝ E g := by
      ext h
      exact hAg h
    exact hEq ▸ hA

/-- Characterization of `HasGradientAt` on a real Hilbert space via the absolute-error quotient
limit along `𝓝 0`. -/
theorem hasGradientAt_iff_tendsto_abs_div_norm {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔
      Tendsto (fun h ↦ |f (x + h) - f x - ⟪g, h⟫_ℝ| / ‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto_div_norm]
  rfl

/-- Characterization of `HasGradientAt` on a real Hilbert space via the punctured absolute-error
quotient limit along `𝓝[≠] 0`, where `‖h‖ ≠ 0`. -/
theorem hasGradientAt_iff_tendsto_nhdsNE_abs_div_norm {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔
      Tendsto (fun h ↦ |f (x + h) - f x - ⟪g, h⟫_ℝ| / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto_nhdsNE_div_norm]
  rfl

/-- Characterization of `HasGradientAt` on a real Hilbert space via the signed quotient limit
`(f (x + h) - f x - ⟪g, h⟫_ℝ) / ‖h‖ → 0` along `𝓝[≠] 0`. -/
theorem hasGradientAt_iff_tendsto_nhdsNE_div_norm {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔
      Tendsto (fun h ↦ (f (x + h) - f x - ⟪g, h⟫_ℝ) / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasGradientAt_iff_tendsto_nhdsNE_abs_div_norm]
  refine (tendsto_zero_iff_norm_tendsto_zero.trans (tendsto_congr fun h ↦ ?_)).symm
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg h)]

/-- On an open subset `U` containing `x`, `HasGradientWithinAt f g U x` is equivalent to the
absolute-error quotient limit along `𝓝 0`. -/
theorem hasGradientWithinAt_isOpen_iff_tendsto_abs_div_norm {f : E → ℝ} {g : E} {U : Set E}
    {x : E} (hU : IsOpen U) (hx : x ∈ U) :
    HasGradientWithinAt f g U x ↔
      Tendsto (fun h ↦ |f (x + h) - f x - ⟪g, h⟫_ℝ| / ‖h‖) (𝓝 0) (𝓝 0) := by
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_isOpen_iff_tendsto_div_norm hU hx]
  rfl

/-- On an open subset `U` containing `x`, `HasGradientWithinAt f g U x` is equivalent to the
punctured absolute-error quotient limit along `𝓝[≠] 0`. -/
theorem hasGradientWithinAt_isOpen_iff_tendsto_nhdsNE_abs_div_norm {f : E → ℝ} {g : E}
    {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U) :
    HasGradientWithinAt f g U x ↔
      Tendsto (fun h ↦ |f (x + h) - f x - ⟪g, h⟫_ℝ| / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_isOpen_iff_tendsto_nhdsNE_div_norm hU hx]
  rfl

end GradientLimits

/-! ### Subgradients and subdifferentials on real inner product spaces -/

section Subgradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `g` is a subgradient of `f : E → ℝ` within `s` at `x` if the affine function
`y ↦ f x + ⟪g, y - x⟫_ℝ` minorizes `f` on `s`. -/
def HasSubgradientWithinAt (f : E → ℝ) (g : E) (s : Set E) (x : E) : Prop :=
  ∀ y ∈ s, f x + ⟪g, y - x⟫_ℝ ≤ f y

theorem hasSubgradientWithinAt_def (f : E → ℝ) (g : E) (s : Set E) (x : E) :
    HasSubgradientWithinAt f g s x = (∀ y ∈ s, f x + ⟪g, y - x⟫_ℝ ≤ f y) := rfl

@[simp, grind =]
theorem hasSubgradientWithinAt_iff {f : E → ℝ} {g : E} {s : Set E} {x : E} :
    HasSubgradientWithinAt f g s x ↔ ∀ y ∈ s, f x + ⟪g, y - x⟫_ℝ ≤ f y := Iff.rfl

/-- A vector `g` is a global subgradient of `f : E → ℝ` at `x` if `f x + ⟪g, y - x⟫_ℝ ≤ f y` for
every `y : E`. -/
def HasSubgradientAt (f : E → ℝ) (g : E) (x : E) : Prop :=
  ∀ y : E, f x + ⟪g, y - x⟫_ℝ ≤ f y

theorem hasSubgradientAt_def (f : E → ℝ) (g : E) (x : E) :
    HasSubgradientAt f g x = (∀ y : E, f x + ⟪g, y - x⟫_ℝ ≤ f y) := rfl

@[simp, grind =]
theorem hasSubgradientAt_iff {f : E → ℝ} {g x : E} :
    HasSubgradientAt f g x ↔ ∀ y : E, f x + ⟪g, y - x⟫_ℝ ≤ f y := Iff.rfl

/-- Restriction of the subgradient condition to `Set.univ` coincides with `HasSubgradientAt`. -/
@[grind =]
theorem hasSubgradientWithinAt_univ {f : E → ℝ} {g x : E} :
    HasSubgradientWithinAt f g Set.univ x ↔ HasSubgradientAt f g x := by simp

/-- The subdifferential of `f : E → ℝ` within `s` at `x`, consisting of all subgradients of `f`
within `s` at `x`. -/
def subderivWithinAt (f : E → ℝ) (s : Set E) (x : E) : Set E :=
  {g : E | HasSubgradientWithinAt f g s x}

theorem subderivWithinAt_def (f : E → ℝ) (s : Set E) (x : E) :
    subderivWithinAt f s x = {g : E | HasSubgradientWithinAt f g s x} := rfl

@[simp, grind =]
theorem mem_subderivWithinAt {f : E → ℝ} {s : Set E} {x g : E} :
    g ∈ subderivWithinAt f s x ↔ HasSubgradientWithinAt f g s x := Iff.rfl

/-- The global subdifferential `∂f(x)` of `f : E → ℝ` at `x`. -/
def subderivAt (f : E → ℝ) (x : E) : Set E :=
  {g : E | HasSubgradientAt f g x}

theorem subderivAt_def (f : E → ℝ) (x : E) :
    subderivAt f x = {g : E | HasSubgradientAt f g x} := rfl

@[simp, grind =]
theorem mem_subderivAt {f : E → ℝ} {x g : E} :
    g ∈ subderivAt f x ↔ HasSubgradientAt f g x := Iff.rfl

@[simp, grind =]
theorem subderivWithinAt_univ {f : E → ℝ} {x : E} :
    subderivWithinAt f Set.univ x = subderivAt f x := by ext; simp

/-- First-order global optimality condition: `0 ∈ ∂f(x)` if and only if `x` minimizes `f` over the
entire space. -/
theorem zero_mem_subderivAt_iff_isMinOn {f : E → ℝ} {x : E} :
    (0 : E) ∈ subderivAt f x ↔ IsMinOn f Set.univ x := by
  simp [isMinOn_iff]

/-- Positive scalar homogeneity of the global subdifferential: `∂(c • f)(x) = c • ∂f(x)` for
`0 < c`. -/
theorem subderivAt_smul {f : E → ℝ} {c : ℝ} (hc : 0 < c) (x : E) :
    subderivAt (c • f) x = c • subderivAt f x := by
  ext g
  simp only [mem_subderivAt, hasSubgradientAt_iff, Pi.smul_apply, smul_eq_mul, Set.mem_smul_set]
  constructor
  · intro hg
    refine ⟨c⁻¹ • g, fun y ↦ ?_, smul_inv_smul₀ hc.ne' g⟩
    have hy := hg y
    rw [real_inner_smul_left]
    have hmul : c * (f x + c⁻¹ * ⟪g, y - x⟫_ℝ) ≤ c * f y := by
      calc
        c * (f x + c⁻¹ * ⟪g, y - x⟫_ℝ) = c * f x + c * c⁻¹ * ⟪g, y - x⟫_ℝ := by ring
        _ = c * f x + ⟪g, y - x⟫_ℝ := by rw [mul_inv_cancel₀ hc.ne', one_mul]
        _ ≤ c * f y := hy
    exact le_of_mul_le_mul_left hmul hc
  · rintro ⟨v, hv, rfl⟩ y
    rw [real_inner_smul_left]
    have hy := mul_le_mul_of_nonneg_left (hv y) hc.le
    linarith

/-- Every subgradient `g ∈ ∂f(x)` of a `G`-Lipschitz function `f` satisfies `‖g‖ ≤ G`. -/
theorem norm_le_of_mem_subderivAt_of_lipschitzWith {f : E → ℝ} {g x : E} {G : NNReal}
    (hg : g ∈ subderivAt f x) (hf : LipschitzWith G f) : ‖g‖ ≤ G := by
  have hsub : f x + ⟪g, (x + g) - x⟫_ℝ ≤ f (x + g) := hg (x + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
  have hlip : dist (f (x + g)) (f x) ≤ G * dist (x + g) x := hf.dist_le_mul (x + g) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hlip
  have hsq : ‖g‖ * ‖g‖ ≤ (G : ℝ) * ‖g‖ := by
    calc
      ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
      _ ≤ f (x + g) - f x := by linarith
      _ ≤ |f (x + g) - f x| := le_abs_self _
      _ ≤ (G : ℝ) * ‖g‖ := hlip
  by_cases h0 : ‖g‖ = 0
  · rw [h0]
    exact G.coe_nonneg
  · exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0))

/-- Midpoint stability of the interior of a convex set: if `x ∈ interior s` and `y ∈ s` in a
convex set `s`, then the midpoint `(1 / 2) • x + (1 / 2) • y` lies in `interior s`. -/
private lemma midpoint_mem_interior_of_convex {s : Set E} (hs : Convex ℝ s) {x y : E}
    (hx : x ∈ interior s) (hy : y ∈ s) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx ⊢
  obtain ⟨ε, hε, hball⟩ := hx
  refine ⟨ε / 2, half_pos hε, fun u hu ↦ ?_⟩
  let w : E := (2 : ℝ) • u - y
  have hw_mem : w ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    have hdiff : w - x = (2 : ℝ) • (u - ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
      simp only [w]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hu_eq : u = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • y := by
    simp only [w]
    module
  rw [hu_eq]
  exact hs (hball hw_mem) hy (by positivity) (by positivity) (by norm_num)

/-- Existence of subgradients at interior points: if `f` is convex on `s` and continuous on
`interior s` in a Hilbert space `E`, then `subderivWithinAt f s x` is nonempty at every
`x ∈ interior s`. -/
theorem subderivWithinAt_nonempty [CompleteSpace E] {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    (hc : ContinuousOn f (interior s)) : ∀ x ∈ interior s, (subderivWithinAt f s x).Nonempty := by
  intro x hx
  let U : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ interior s ∧ f p.1 < p.2}
  have hU_conv : Convex ℝ U := by
    intro p hp q hq a b ha hb hab
    refine ⟨hf.1.interior hp.1 hq.1 ha hb hab, ?_⟩
    have hle : f (a • p.1 + b • q.1) ≤ a * f p.1 + b * f q.1 :=
      hf.2 (interior_subset hp.1) (interior_subset hq.1) ha hb hab
    have hlt : a * f p.1 + b * f q.1 < a * p.2 + b * q.2 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hq.2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
          (mul_le_mul_of_nonneg_left hq.2.le hb)
    exact hle.trans_lt hlt
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hf_at : ContinuousAt f p.1 :=
      (hc p.1 hp.1).continuousAt (isOpen_interior.mem_nhds hp.1)
    have h1 : {q : E × ℝ | q.1 ∈ interior s} ∈ 𝓝 p :=
      continuous_fst.continuousAt (isOpen_interior.mem_nhds hp.1)
    have h2 : {q : E × ℝ | 0 < q.2 - f q.1} ∈ 𝓝 p :=
      (continuous_snd.continuousAt.sub (hf_at.comp continuous_fst.continuousAt))
        (isOpen_Ioi.mem_nhds (sub_pos.mpr hp.2))
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq1, sub_pos.mp hq2⟩
  have hx_not_mem : (x, f x) ∉ U := fun h ↦ lt_irrefl (f x) h.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hU_conv hU_open hx_not_mem
  let L₁ : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c : ℝ := L (0, 1)
  have hL_decomp : ∀ (z : E) (r : ℝ), L (z, r) = L₁ z + r * c := fun z r ↦ by
    have hpair : ((z, r) : E × ℝ) = (z, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul]; rfl
  have hc_neg : c < 0 := by
    have hlt := hL (x, f x + 1) ⟨hx, by linarith⟩
    rw [hL_decomp, hL_decomp] at hlt; linarith
  have hneg_c_pos : 0 < -c := neg_pos.mpr hc_neg
  let g : E := (InnerProductSpace.toDual ℝ E).symm ((-c)⁻¹ • L₁)
  have hg_inner : ∀ v : E, ⟪g, v⟫_ℝ = (-c)⁻¹ * L₁ v := fun v ↦ by
    change InnerProductSpace.toDual ℝ E g v = (-c)⁻¹ * L₁ v; simp [g]
  have hg_int : ∀ z ∈ interior s, f x + ⟪g, z - x⟫_ℝ ≤ f z := by
    intro z hz
    have hle : L₁ z + f z * c ≤ L₁ x + f x * c := by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (L₁ z + f z * c - (L₁ x + f x * c)) / (-c)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) hneg_c_pos
      have hz_mem : (z, f z + ε) ∈ U := ⟨hz, by linarith⟩
      have hsep := hL (z, f z + ε) hz_mem
      rw [hL_decomp, hL_decomp] at hsep
      have hcalc : (f z + ε) * c = f z * c - (L₁ z + f z * c - (L₁ x + f x * c)) := by
        simp only [ε]
        field_simp [hc_neg.ne]
        ring
      linarith
    rw [hg_inner, map_sub]
    have hdiv : L₁ z - L₁ x ≤ (-c) * (f z - f x) := by linarith
    have hdiv' : (L₁ z - L₁ x) / (-c) ≤ f z - f x := (div_le_iff₀' hneg_c_pos).mpr hdiv
    rw [← inv_mul_eq_div] at hdiv'
    linarith
  refine ⟨g, fun y hy ↦ ?_⟩
  let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz_int : z ∈ interior s := midpoint_mem_interior_of_convex hf.1 hx hy
  have hz_sub : f x + ⟪g, z - x⟫_ℝ ≤ f z := hg_int z hz_int
  have hz_conv : f z ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y :=
    hf.2 (interior_subset hx) hy (by positivity) (by positivity) (by norm_num)
  have hz_diff : z - x = (1 / 2 : ℝ) • (y - x) := by
    simp only [z]
    module
  rw [hz_diff, inner_smul_right] at hz_sub
  linarith

/-- Every continuous convex function on a real Hilbert space admits a subgradient at every point. -/
theorem subderivAt_nonempty [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hc : ContinuousOn f Set.univ) (x : E) : (subderivAt f x).Nonempty := by
  rw [← subderivWithinAt_univ]
  exact subderivWithinAt_nonempty hf (by simpa using hc) x (by simp)

/-- On a finite-dimensional real inner product space, every function `f` convex on `s` is
automatically continuous on `interior s` and therefore has a nonempty subdifferential at every
interior point of `s`. -/
theorem subderivWithinAt_nonempty_of_finiteDimensional [FiniteDimensional ℝ E] {f : E → ℝ}
    {s : Set E} (hf : ConvexOn ℝ s f) :
    ∀ x ∈ interior s, (subderivWithinAt f s x).Nonempty :=
  subderivWithinAt_nonempty hf hf.continuousOn_interior

/-- At an interior point `x ∈ interior s` where a convex function `f` admits gradient `f'x`,
the subdifferential `subderivWithinAt f s x` reduces to the singleton `{f'x}`. -/
theorem subderivWithinAt_eq_gradient [CompleteSpace E] {f : E → ℝ} {s : Set E} {x f'x : E}
    (hx : x ∈ interior s) (hf : ConvexOn ℝ s f) (h : HasGradientAt f f'x x) :
    subderivWithinAt f s x = {f'x} := by
  ext g
  simp only [mem_subderivWithinAt, hasSubgradientWithinAt_iff, Set.mem_singleton_iff]
  constructor
  · intro hg
    have hmin : IsLocalMin (fun y ↦ f y - InnerProductSpace.toDual ℝ E g y) x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      change f x - ⟪g, x⟫_ℝ ≤ f y - ⟪g, y⟫_ℝ
      have hgy := hg y hy
      rw [inner_sub_right] at hgy
      linarith
    have hderiv :
        HasFDerivAt (fun y ↦ f y - InnerProductSpace.toDual ℝ E g y)
          (InnerProductSpace.toDual ℝ E f'x - InnerProductSpace.toDual ℝ E g) x :=
      h.hasFDerivAt.sub (InnerProductSpace.toDual ℝ E g).hasFDerivAt
    have hzero := sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero hderiv)
    exact ((InnerProductSpace.toDual ℝ E).injective hzero).symm
  · rintro rfl y hy
    by_contra hlt
    push Not at hlt
    have hyx_pos : 0 < ‖y - x‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hyeq ↦ ?_)
      subst hyeq
      simp at hlt
    let gap : ℝ := f x + ⟪g, y - x⟫_ℝ - f y
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    let δ : ℝ := gap / (2 * ‖y - x‖)
    have hδ_pos : 0 < δ := div_pos hgap_pos (by positivity)
    have ho := (hasGradientAt_iff_isLittleO_nhds_zero.mp h).bound hδ_pos
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ho
    let t : ℝ := min (1 / 2) (r / (2 * ‖y - x‖))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hr_pos (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_le_r : t ≤ r / (2 * ‖y - x‖) := min_le_right _ _
    have hdist : dist (t • (y - x)) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul : t * ‖y - x‖ ≤ (r / (2 * ‖y - x‖)) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right ht_le_r hyx_pos.le
      have hsimp : (r / (2 * ‖y - x‖)) * ‖y - x‖ = r / 2 := by
        field_simp [hyx_pos.ne']
      linarith
    have hbound : ‖f (x + t • (y - x)) - f x - ⟪g, t • (y - x)⟫_ℝ‖ ≤ δ * ‖t • (y - x)‖ :=
      hr hdist
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right] at hbound
    have hlow : -(δ * (t * ‖y - x‖)) ≤ f (x + t • (y - x)) - f x - t * ⟪g, y - x⟫_ℝ :=
      (neg_le_neg hbound).trans (neg_abs_le _)
    have hcombo : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv : f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y :=
      hf.2 (interior_subset hx) hy (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    rw [← hcombo] at hconv
    have hδ_calc : δ * (t * ‖y - x‖) = t * (gap / 2) := by
      simp only [δ]
      field_simp [hyx_pos.ne']
    have hineq : -(t * (gap / 2)) ≤ t * (-gap) := by
      simp only [gap] at hδ_calc ⊢
      linarith
    nlinarith

/-- Global smooth convex subdifferential characterization: if `f` is convex on `Set.univ` and has
gradient `f'x` at `x`, then `∂f(x) = {f'x}`. -/
theorem subderivAt_eq_gradient [CompleteSpace E] {f : E → ℝ} {x f'x : E}
    (hf : ConvexOn ℝ Set.univ f) (h : HasGradientAt f f'x x) :
    subderivAt f x = {f'x} := by
  rw [← subderivWithinAt_univ]
  exact subderivWithinAt_eq_gradient (by simp) hf h

/-- Moreau–Rockafellar subdifferential sum rule on a real Hilbert space: if `f₁` and `f₂` are
convex on `Set.univ` and `f₁` is continuous on `Set.univ`, then
`∂f₁(x) + ∂f₂(x) = ∂(f₁ + f₂)(x)` for every `x : E`. -/
theorem subderivAt_add [CompleteSpace E] {f₁ f₂ : E → ℝ} (h₁ : ConvexOn ℝ Set.univ f₁)
    (h₂ : ConvexOn ℝ Set.univ f₂) (hcon : ContinuousOn f₁ Set.univ) (x : E) :
    subderivAt f₁ x + subderivAt f₂ x = subderivAt (f₁ + f₂) x := by
  ext g
  constructor
  · rintro ⟨g₁, hg₁, g₂, hg₂, rfl⟩ y
    simp only [Pi.add_apply, inner_add_left]
    have hy₁ := hg₁ y
    have hy₂ := hg₂ y
    linarith
  · intro hg
    have hdom : ∀ d : E, ⟪g, d⟫_ℝ - (f₂ (x + d) - f₂ x) ≤ f₁ (x + d) - f₁ x := by
      intro d
      have hd := hg (x + d)
      simp only [Pi.add_apply, add_sub_cancel_left] at hd
      linarith
    let A : Set (E × ℝ) := {p : E × ℝ | f₁ (x + p.1) - f₁ x < p.2}
    let B : Set (E × ℝ) := {p : E × ℝ | p.2 ≤ ⟪g, p.1⟫_ℝ - (f₂ (x + p.1) - f₂ x)}
    have hshift : ∀ (d₁ d₂ : E) (a b : ℝ), a + b = 1 →
        x + (a • d₁ + b • d₂) = a • (x + d₁) + b • (x + d₂) := by
      intro d₁ d₂ a b hab
      calc
        x + (a • d₁ + b • d₂) = (a + b) • x + (a • d₁ + b • d₂) := by rw [hab, one_smul]
        _ = a • (x + d₁) + b • (x + d₂) := by module
    have hA_conv : Convex ℝ A := by
      intro p hp q hq a b ha hb hab
      change f₁ (x + (a • p.1 + b • q.1)) - f₁ x < a * p.2 + b * q.2
      have hc₁ : f₁ (x + (a • p.1 + b • q.1)) ≤ a * f₁ (x + p.1) + b * f₁ (x + q.1) := by
        rw [hshift p.1 q.1 a b hab]
        exact h₁.2 trivial trivial ha hb hab
      have hsub :
          f₁ (x + (a • p.1 + b • q.1)) - f₁ x ≤
            a * (f₁ (x + p.1) - f₁ x) + b * (f₁ (x + q.1) - f₁ x) := by
        have hfx : f₁ x = (a + b) * f₁ x := by rw [hab, one_mul]
        linarith
      have hlt : a * (f₁ (x + p.1) - f₁ x) + b * (f₁ (x + q.1) - f₁ x) < a * p.2 + b * q.2 := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab
          subst hab
          have hq' : f₁ (x + q.1) - f₁ x < q.2 := hq
          simpa using hq'
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha_pos)
            (mul_le_mul_of_nonneg_left hq.le hb)
      exact hsub.trans_lt hlt
    have hA_open : IsOpen A := by
      have hf₁_cont : Continuous f₁ := continuousOn_univ.mp hcon
      exact isOpen_lt
        ((hf₁_cont.comp (continuous_const.add continuous_fst)).sub continuous_const)
        continuous_snd
    have hB_conv : Convex ℝ B := by
      intro p hp q hq a b ha hb hab
      change a * p.2 + b * q.2 ≤
        ⟪g, a • p.1 + b • q.1⟫_ℝ - (f₂ (x + (a • p.1 + b • q.1)) - f₂ x)
      have hc₂ : f₂ (x + (a • p.1 + b • q.1)) ≤ a * f₂ (x + p.1) + b * f₂ (x + q.1) := by
        rw [hshift p.1 q.1 a b hab]
        exact h₂.2 trivial trivial ha hb hab
      have hfx : f₂ x = (a + b) * f₂ x := by rw [hab, one_mul]
      have hp' : a * p.2 ≤ a * (⟪g, p.1⟫_ℝ - (f₂ (x + p.1) - f₂ x)) :=
        mul_le_mul_of_nonneg_left hp ha
      have hq' : b * q.2 ≤ b * (⟪g, q.1⟫_ℝ - (f₂ (x + q.1) - f₂ x)) :=
        mul_le_mul_of_nonneg_left hq hb
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linarith
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro p hpA hpB
      exact not_lt_of_ge (hpB.trans (hdom p.1)) hpA
    obtain ⟨L, u, hLA, hLB⟩ := geometric_hahn_banach_open hA_conv hA_open hB_conv hAB_disj
    let L₁ : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let c : ℝ := L (0, 1)
    have hL_decomp : ∀ (d : E) (r : ℝ), L (d, r) = L₁ d + r * c := fun d r ↦ by
      have hpair : ((d, r) : E × ℝ) = (d, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
      rw [hpair, map_add, map_smul, smul_eq_mul]; rfl
    have hu_nonpos : u ≤ 0 := (hLB (0, 0) (by simp [B])).trans_eq (map_zero L)
    have hc_neg : c < 0 := by
      have hlt := hLA (0, 1) (by simp [A])
      rw [hL_decomp] at hlt; simp only [map_zero, zero_add, one_mul] at hlt
      exact hlt.trans_le hu_nonpos
    have hneg_c_pos : 0 < -c := neg_pos.mpr hc_neg
    have hu_zero : u = 0 := by
      refine le_antisymm hu_nonpos ?_
      by_contra hu_neg
      push Not at hu_neg
      let ε : ℝ := u / (2 * c)
      have hε_pos : 0 < ε := div_pos_of_neg_of_neg hu_neg (by linarith)
      have hlt := hLA (0, ε) (by simpa [A] using hε_pos)
      rw [hL_decomp] at hlt; simp only [map_zero, zero_add] at hlt
      have hcalc : ε * c = u / 2 := by simp only [ε]; field_simp [hc_neg.ne]
      linarith
    let g₁ : E := (InnerProductSpace.toDual ℝ E).symm ((-c)⁻¹ • L₁)
    have hg₁_inner : ∀ v : E, ⟪g₁, v⟫_ℝ = (-c)⁻¹ * L₁ v := fun v ↦ by
      change InnerProductSpace.toDual ℝ E g₁ v = (-c)⁻¹ * L₁ v; simp [g₁]
    have hg₁_mem : g₁ ∈ subderivAt f₁ x := by
      intro y
      let d : E := y - x
      have hxd : x + d = y := add_sub_cancel x y
      have hle : L₁ d + (f₁ (x + d) - f₁ x) * c ≤ 0 := by
        by_contra hpos
        push Not at hpos
        let ε : ℝ := (L₁ d + (f₁ (x + d) - f₁ x) * c) / (-c)
        have hε_pos : 0 < ε := div_pos hpos hneg_c_pos
        have hdA : (d, f₁ (x + d) - f₁ x + ε) ∈ A := by
          change f₁ (x + d) - f₁ x < f₁ (x + d) - f₁ x + ε
          linarith
        have hlt := hLA (d, f₁ (x + d) - f₁ x + ε) hdA
        rw [hL_decomp, hu_zero] at hlt
        have hcalc : (f₁ (x + d) - f₁ x + ε) * c =
            (f₁ (x + d) - f₁ x) * c - (L₁ d + (f₁ (x + d) - f₁ x) * c) := by
          simp only [ε]
          field_simp [hc_neg.ne]
          ring
        linarith
      have hdiv : L₁ d ≤ (-c) * (f₁ y - f₁ x) := by
        rw [hxd] at hle
        linarith
      have hdiv' : L₁ d / (-c) ≤ f₁ y - f₁ x := (div_le_iff₀' hneg_c_pos).mpr hdiv
      rw [← inv_mul_eq_div] at hdiv'
      rw [hg₁_inner]
      linarith
    have hg₂_mem : g - g₁ ∈ subderivAt f₂ x := by
      intro y
      let d : E := y - x
      have hxd : x + d = y := add_sub_cancel x y
      have hdB : (d, ⟪g, d⟫_ℝ - (f₂ (x + d) - f₂ x)) ∈ B := by
        change ⟪g, d⟫_ℝ - (f₂ (x + d) - f₂ x) ≤ ⟪g, d⟫_ℝ - (f₂ (x + d) - f₂ x)
        exact le_rfl
      have hge := hLB (d, ⟪g, d⟫_ℝ - (f₂ (x + d) - f₂ x)) hdB
      rw [hL_decomp, hu_zero, hxd] at hge
      have hdiv : (-c) * (⟪g, d⟫_ℝ - (f₂ y - f₂ x)) ≤ L₁ d := by linarith
      have hdiv'' : ⟪g, d⟫_ℝ - (f₂ y - f₂ x) ≤ (-c)⁻¹ * L₁ d := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀' hneg_c_pos).mpr hdiv
      rw [inner_sub_left, hg₁_inner]
      linarith
    exact ⟨g₁, hg₁_mem, g - g₁, hg₂_mem, add_sub_cancel g₁ g⟩

/-- Finite-dimensional Moreau–Rockafellar sum rule: for any two functions `f₁, f₂ : E → ℝ` convex on
`Set.univ` over a finite-dimensional real inner product space, `∂f₁(x) + ∂f₂(x) = ∂(f₁ + f₂)(x)`
without an explicit continuity assumption. -/
theorem subderivAt_add_of_finiteDimensional [FiniteDimensional ℝ E] {f₁ f₂ : E → ℝ}
    (h₁ : ConvexOn ℝ Set.univ f₁) (h₂ : ConvexOn ℝ Set.univ f₂) (x : E) :
    subderivAt f₁ x + subderivAt f₂ x = subderivAt (f₁ + f₂) x := by
  have hcon : ContinuousOn f₁ Set.univ := by simpa using h₁.continuousOn_interior
  exact subderivAt_add h₁ h₂ hcon x

end Subgradient

/-! ### Proximal operator on proper spaces and Hilbert spaces -/

section Proximal

variable {E : Type*} [NormedAddCommGroup E]

/-- A point `xm` satisfies the proximal minimization property for `f : E → ℝ` at `x` if `xm`
globally minimizes `u ↦ f u + ‖u - x‖ ^ 2 / 2`. -/
def proxProp (f : E → ℝ) (x xm : E) : Prop :=
  IsMinOn (fun u ↦ f u + ‖u - x‖ ^ 2 / 2) Set.univ xm

theorem proxProp_def (f : E → ℝ) (x xm : E) :
    proxProp f x xm = IsMinOn (fun u ↦ f u + ‖u - x‖ ^ 2 / 2) Set.univ xm := rfl

@[simp, grind =]
theorem proxProp_iff {f : E → ℝ} {x xm : E} :
    proxProp f x xm ↔ IsMinOn (fun u ↦ f u + ‖u - x‖ ^ 2 / 2) Set.univ xm := Iff.rfl

/-- The set of all proximal points `\mathrm{prox}_f(x)` minimizing `u ↦ f u + ‖u - x‖ ^ 2 / 2`. -/
def proxSet (f : E → ℝ) (x : E) : Set E :=
  {u | proxProp f x u}

theorem proxSet_def (f : E → ℝ) (x : E) : proxSet f x = {u | proxProp f x u} := rfl

@[simp, grind =]
theorem mem_proxSet {f : E → ℝ} {x u : E} : u ∈ proxSet f x ↔ proxProp f x u := Iff.rfl

/-- Canonical selection of a proximal point of `f` at `x` given nonemptiness of `proxSet f x`. -/
noncomputable def proxPoint (f : E → ℝ) (x : E) (h : ∃ y, y ∈ proxSet f x) : E :=
  Classical.choose h

theorem proxPoint_def (f : E → ℝ) (x : E) (h : ∃ y, y ∈ proxSet f x) :
    proxPoint f x h = Classical.choose h := rfl

/-- The selected proximal point belongs to `proxSet f x`. -/
theorem proxPoint_mem (f : E → ℝ) (x : E) (h : ∃ y, y ∈ proxSet f x) :
    proxPoint f x h ∈ proxSet f x := Classical.choose_spec h

/-- The selected proximal point satisfies `proxProp f x`. -/
theorem proxProp_proxPoint (f : E → ℝ) (x : E) (h : ∃ y, y ∈ proxSet f x) :
    proxProp f x (proxPoint f x h) := Classical.choose_spec h

/-- On a proper normed space, if `f : E → ℝ` is lower semicontinuous and bounded below on
`Set.univ`, then `proxSet f x` is nonempty and compact for every `x : E`. -/
theorem proxSet_compact_of_lowersemi [ProperSpace E] (f : E → ℝ) (hc : LowerSemicontinuous f)
    (lbdf : BddBelow (f '' Set.univ)) (x : E) :
    (proxSet f x).Nonempty ∧ IsCompact (proxSet f x) := by
  let φ : E → ℝ := fun u ↦ f u + ‖u - x‖ ^ 2 / 2
  have hquad_cont : Continuous (fun u : E ↦ ‖u - x‖ ^ 2 / 2) :=
    (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)
  have hφ_lsc : LowerSemicontinuous φ := hc.add hquad_cont.lowerSemicontinuous
  obtain ⟨B, hB⟩ := lbdf
  have hB_le : ∀ u : E, B ≤ f u := fun u ↦ hB ⟨u, trivial, rfl⟩
  let S : Set E := φ ⁻¹' Set.Iic (φ x)
  have hxS : x ∈ S := le_rfl
  have hS_closed : IsClosed S := hφ_lsc.isClosed_preimage (φ x)
  let R : ℝ := max 1 (2 * (f x - B))
  have hS_sub : S ⊆ Metric.closedBall x R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hφx : φ x = f x := by simp [φ]
    have hbu : B + ‖u - x‖ ^ 2 / 2 ≤ f x := by
      have h1 : B ≤ f u := hB_le u
      have h2 : f u + ‖u - x‖ ^ 2 / 2 ≤ f x := hφx ▸ hu
      linarith
    have hsq : ‖u - x‖ ^ 2 ≤ 2 * (f x - B) := by linarith
    by_contra hgt
    push Not at hgt
    have h1 : 1 < ‖u - x‖ := (le_max_left 1 (2 * (f x - B))).trans_lt hgt
    have h2 : 2 * (f x - B) < ‖u - x‖ := (le_max_right 1 (2 * (f x - B))).trans_lt hgt
    nlinarith
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x R) hS_closed hS_sub
  obtain ⟨xm, hxmS, hxm_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨x, hxS⟩ hS_compact (hφ_lsc.lowerSemicontinuousOn S)
  have hxm_prox : xm ∈ proxSet f x := by
    rw [mem_proxSet, proxProp_iff, isMinOn_iff]
    intro u _
    by_cases huS : u ∈ S
    · exact hxm_min huS
    · have hgt : φ x < φ u := not_le.mp huS
      exact (hxmS.trans hgt.le)
  have hprox_eq : proxSet f x = φ ⁻¹' Set.Iic (φ xm) := by
    ext u
    simp only [mem_proxSet, proxProp_iff, isMinOn_iff, Set.mem_univ, forall_const,
      Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro hu
      exact hu xm
    · intro huxm v
      have hmin : φ xm ≤ φ v := hxm_prox (mem_univ v)
      exact huxm.trans hmin
  have hprox_closed : IsClosed (proxSet f x) := by
    rw [hprox_eq]
    exact hφ_lsc.isClosed_preimage (φ xm)
  have hprox_sub : proxSet f x ⊆ S := by
    rw [hprox_eq]
    intro u hu
    exact Set.mem_Iic.mpr ((Set.mem_Iic.mp hu).trans hxmS)
  exact ⟨⟨xm, hxm_prox⟩, IsCompact.of_isClosed_subset hS_compact hprox_closed hprox_sub⟩

/-- Strong-convexity midpoint inequality for the proximal objective `u ↦ f u + ‖u - x‖ ^ 2 / 2`
on any real inner product space. -/
private lemma proxObj_midpoint_le [InnerProductSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x u v : E) :
    (f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
        ‖((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) - x‖ ^ 2 / 2) +
      ‖u - v‖ ^ 2 / 8 ≤
      (f u + ‖u - x‖ ^ 2 / 2) / 2 + (f v + ‖v - x‖ ^ 2 / 2) / 2 := by
  let m : E := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hfm : f m ≤ (1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * f v :=
    hf.2 trivial trivial (by positivity) (by positivity) (by norm_num)
  have hpar := parallelogram_law_with_norm ℝ (u - x) (v - x)
  have hsum : (u - x) + (v - x) = (2 : ℝ) • (m - x) := by
    simp only [m]
    module
  have hdiff : (u - x) - (v - x) = u - v := sub_sub_sub_cancel_right u v x
  rw [hsum, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hpar
  change (f m + ‖m - x‖ ^ 2 / 2) + ‖u - v‖ ^ 2 / 8 ≤
    (f u + ‖u - x‖ ^ 2 / 2) / 2 + (f v + ‖v - x‖ ^ 2 / 2) / 2
  linarith

/-- Uniqueness of proximal points for convex functions on a real inner product space. -/
theorem prox_unique_of_convex [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) {y₁ y₂ : E}
    (hfun : ConvexOn ℝ Set.univ f) (h₁ : proxProp f x y₁) (h₂ : proxProp f x y₂) : y₁ = y₂ := by
  let m : E := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
  have hm₁ : f y₁ + ‖y₁ - x‖ ^ 2 / 2 ≤ f m + ‖m - x‖ ^ 2 / 2 := h₁ (mem_univ m)
  have h12 : f y₁ + ‖y₁ - x‖ ^ 2 / 2 ≤ f y₂ + ‖y₂ - x‖ ^ 2 / 2 := h₁ (mem_univ y₂)
  have h21 : f y₂ + ‖y₂ - x‖ ^ 2 / 2 ≤ f y₁ + ‖y₁ - x‖ ^ 2 / 2 := h₂ (mem_univ y₁)
  have hmid := proxObj_midpoint_le hfun x y₁ y₂
  change (f m + ‖m - x‖ ^ 2 / 2) + ‖y₁ - y₂‖ ^ 2 / 8 ≤
    (f y₁ + ‖y₁ - x‖ ^ 2 / 2) / 2 + (f y₂ + ‖y₂ - x‖ ^ 2 / 2) / 2 at hmid
  have hsq_nonpos : ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero : ‖y₁ - y₂‖ ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- On any (possibly infinite-dimensional) real Hilbert space, if `f : E → ℝ` is continuous and
convex on `Set.univ`, then `proxSet f x` is nonempty and compact for every `x : E`. -/
theorem proxSet_compact_of_convex [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ)
    (hc : ContinuousOn f Set.univ) (hconv : ConvexOn ℝ Set.univ f) (x : E) :
    (proxSet f x).Nonempty ∧ IsCompact (proxSet f x) := by
  let φ : E → ℝ := fun u ↦ f u + ‖u - x‖ ^ 2 / 2
  obtain ⟨g, hg⟩ := subderivAt_nonempty hconv hc x
  have h_bdd : BddBelow (Set.range φ) := by
    refine ⟨f x - ‖g‖ ^ 2 / 2, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hsub : f x + ⟪g, u - x⟫_ℝ ≤ f u := hg u
    have hcs : -‖g‖ * ‖u - x‖ ≤ ⟪g, u - x⟫_ℝ := by
      have h := real_inner_le_norm (-g) (u - x)
      rw [inner_neg_left, norm_neg] at h
      linarith
    have hsq : 0 ≤ (‖u - x‖ - ‖g‖) ^ 2 := sq_nonneg _
    change f x - ‖g‖ ^ 2 / 2 ≤ f u + ‖u - x‖ ^ 2 / 2
    nlinarith
  let μ : ℝ := sInf (Set.range φ)
  have h_nonempty : (Set.range φ).Nonempty := ⟨φ x, x, rfl⟩
  have hμ_le : ∀ v : E, μ ≤ φ v := fun v ↦ csInf_le h_bdd ⟨v, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ u : E, φ u < μ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨u, rfl⟩, hy⟩ := exists_lt_of_csInf_lt h_nonempty (lt_add_of_pos_right μ hpos)
    exact ⟨u, hy⟩
  choose u hu using hex_seq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hmid := proxObj_midpoint_le hconv x (u n) (u m)
    have hμ_mid : μ ≤ φ ((1 / 2 : ℝ) • u n + (1 / 2 : ℝ) • u m) :=
      hμ_le ((1 / 2 : ℝ) • u n + (1 / 2 : ℝ) • u m)
    change φ ((1 / 2 : ℝ) • u n + (1 / 2 : ℝ) • u m) + ‖u n - u m‖ ^ 2 / 8 ≤
      φ (u n) / 2 + φ (u m) / 2 at hmid
    have hun := hu n
    have hum := hu m
    have hbound_nm :
        ‖u n - u m‖ ^ 2 < 4 * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by linarith
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h8_lt : 8 / ((N : ℝ) + 1) < ε ^ 2 := by
      have hlt : 8 / ε ^ 2 < (N : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt |>.trans_eq
        (mul_comm _ _))
    have h48 : 4 * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) = 8 / ((N : ℝ) + 1) := by ring
    have hdist_sq : dist (u n) (u m) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      linarith
    have hdist_nonneg : 0 ≤ dist (u n) (u m) := dist_nonneg
    nlinarith
  obtain ⟨u_star, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hφ_cont : Continuous φ :=
    (continuousOn_univ.mp hc).add (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)
  have hφ_lim₁ : Tendsto (φ ∘ u) atTop (𝓝 (φ u_star)) :=
    (hφ_cont.tendsto u_star).comp hu_lim
  have h_inv_lim : Tendsto (fun n : ℕ ↦ μ + 1 / ((n : ℝ) + 1)) atTop (𝓝 μ) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := μ)).add h0
  have hφ_lim₂ : Tendsto (φ ∘ u) atTop (𝓝 μ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_lim
      (fun n ↦ hμ_le (u n)) (fun n ↦ (hu n).le)
  have hφ_eq : φ u_star = μ := tendsto_nhds_unique hφ_lim₁ hφ_lim₂
  have hustar_prox : u_star ∈ proxSet f x := by
    rw [mem_proxSet, proxProp_iff, isMinOn_iff]
    intro v _
    exact hφ_eq.le.trans (hμ_le v)
  have h_singleton : proxSet f x = {u_star} := by
    ext v
    simp only [mem_proxSet, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ prox_unique_of_convex f x hconv hv hustar_prox, fun h ↦ h ▸ hustar_prox⟩
  exact ⟨⟨u_star, hustar_prox⟩, h_singleton ▸ isCompact_singleton⟩

/-- Every continuous convex function on a real Hilbert space admits a unique proximal point at
each `x : E`. -/
theorem existsUnique_proxProp_of_convex [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ)
    (hc : ContinuousOn f Set.univ) (hconv : ConvexOn ℝ Set.univ f) (x : E) :
    ∃! u, proxProp f x u := by
  obtain ⟨⟨u, hu⟩, _⟩ := proxSet_compact_of_convex f hc hconv x
  exact ⟨u, hu, fun y hy ↦ prox_unique_of_convex f x hconv hy hu⟩

/-- Proximal–subgradient optimality equivalence on a real inner product space: for a convex
function `f : E → ℝ`, `u` is a proximal point of `f` at `x` if and only if `x - u ∈ ∂f(u)`. -/
theorem prox_iff_subderiv [InnerProductSpace ℝ E] (f : E → ℝ) {x : E}
    (hfun : ConvexOn ℝ Set.univ f) (u : E) :
    proxProp f x u ↔ x - u ∈ subderivAt f u := by
  have hnorm_id : ∀ v : E,
      ‖v - x‖ ^ 2 / 2 = ‖u - x‖ ^ 2 / 2 - ⟪x - u, v - u⟫_ℝ + ‖v - u‖ ^ 2 / 2 := by
    intro v
    have hsplit : v - x = (v - u) + (u - x) := (sub_add_sub_cancel v u x).symm
    have hux : u - x = -(x - u) := (neg_sub x u).symm
    rw [hsplit, norm_add_sq_real, hux, inner_neg_right, real_inner_comm, norm_neg]
    ring
  rw [proxProp_iff, isMinOn_iff, mem_subderivAt, hasSubgradientAt_iff]
  constructor
  · intro hmin y
    by_contra hlt
    push Not at hlt
    let δ : ℝ := ⟪x - u, y - u⟫_ℝ - (f y - f u)
    have hδ_pos : 0 < δ := by simp only [δ]; linarith
    let t : ℝ := min (1 / 2) (δ / (‖y - u‖ ^ 2 + 1))
    have hdenom_pos : 0 < ‖y - u‖ ^ 2 + 1 := by positivity
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hδ_pos hdenom_pos)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let vt : E := (1 - t) • u + t • y
    have hf_vt : f vt ≤ (1 - t) * f u + t * f y :=
      hfun.2 trivial trivial (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    have hvt_diff : vt - u = t • (y - u) := by simp only [vt]; module
    have hmin_vt := hmin vt trivial
    rw [hnorm_id vt, hvt_diff, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at hmin_vt
    have ht_ineq : t * δ ≤ t ^ 2 * ‖y - u‖ ^ 2 / 2 := by simp only [δ]; linarith
    have hδ_le : δ ≤ t * (‖y - u‖ ^ 2 / 2) :=
      le_of_mul_le_mul_left (by linarith : t * δ ≤ t * (t * (‖y - u‖ ^ 2 / 2))) ht_pos
    have ht_le_div : t ≤ δ / (‖y - u‖ ^ 2 + 1) := min_le_right _ _
    have hprod_lt : (δ / (‖y - u‖ ^ 2 + 1)) * (‖y - u‖ ^ 2 / 2) < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
      have hsq_nonneg : 0 ≤ ‖y - u‖ ^ 2 := sq_nonneg _
      nlinarith
    have hstep_le : t * (‖y - u‖ ^ 2 / 2) ≤ (δ / (‖y - u‖ ^ 2 + 1)) * (‖y - u‖ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right ht_le_div (by positivity)
    linarith
  · intro hsub v _
    have hv := hsub v
    have hsq : 0 ≤ ‖v - u‖ ^ 2 / 2 := by positivity
    rw [hnorm_id v]; linarith

/-- Scaled proximal–subgradient optimality equivalence: for `0 < t` and convex `h : E → ℝ`,
`proxProp (t • h) x u ↔ (1 / t) • (x - u) ∈ subderivAt h u`. -/
theorem prox_smul_iff_subderiv [InnerProductSpace ℝ E] {h : E → ℝ} {t : ℝ} (ht : 0 < t)
    (hh : ConvexOn ℝ Set.univ h) (x u : E) :
    proxProp (t • h) x u ↔ (1 / t) • (x - u) ∈ subderivAt h u := by
  rw [prox_iff_subderiv (t • h) (hh.smul ht.le) u, subderivAt_smul ht u, Set.mem_smul_set]
  constructor
  · rintro ⟨g, hg, heq⟩
    have hinv : (1 / t) • (x - u) = g := by
      rw [← heq, smul_smul, one_div_mul_cancel ht.ne', one_smul]
    exact hinv ▸ hg
  · intro hg
    refine ⟨(1 / t) • (x - u), hg, ?_⟩
    rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]

end Proximal

/-! ### Non-degenerate Euclidean norm subdifferential and proximal benchmarks -/

section NormBenchmarks

/-- The subdifferential of the norm `x ↦ ‖x‖` at the origin of any real inner product space is
the closed unit ball `Metric.closedBall 0 1`. -/
theorem subderivAt_norm_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    subderivAt (norm : E → ℝ) 0 = Metric.closedBall 0 1 := by
  ext g
  simp only [mem_subderivAt, hasSubgradientAt_iff, norm_zero, zero_add, sub_zero,
    Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hg
    have hgg : ‖g‖ ^ 2 ≤ ‖g‖ := by
      simpa [real_inner_self_eq_norm_sq] using hg g
    by_contra hgt
    push Not at hgt
    nlinarith
  · intro hg y
    calc
      ⟪g, y⟫_ℝ ≤ ‖g‖ * ‖y‖ := real_inner_le_norm g y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg y)
      _ = ‖y‖ := one_mul ‖y‖

/-- Benchmark computation: on `EuclideanSpace ℝ (Fin 2)`, the subdifferential of `norm` at `0` is
`Metric.closedBall 0 1`. -/
theorem subderivAt_norm_zero_euclidean2 :
    subderivAt norm (0 : EuclideanSpace ℝ (Fin 2)) = Metric.closedBall 0 1 :=
  subderivAt_norm_zero

/-- Soft-thresholding threshold at the origin: for `x : EuclideanSpace ℝ (Fin 2)`, `0` is the
proximal point of `norm` at `x` if and only if `‖x‖ ≤ 1`. -/
theorem proxProp_norm_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    proxProp norm x 0 ↔ ‖x‖ ≤ 1 := by
  rw [prox_iff_subderiv norm convexOn_univ_norm 0, sub_zero, subderivAt_norm_zero_euclidean2,
    Metric.mem_closedBall, dist_zero_right]

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is the proximal point of `norm` at `0`. -/
theorem proxProp_norm_zero_zero :
    proxProp norm (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
  (proxProp_norm_zero_iff 0).mpr (by simp)

end NormBenchmarks

end Papers.arxiv_2403_11437
