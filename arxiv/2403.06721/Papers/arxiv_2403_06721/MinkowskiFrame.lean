module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space", arXiv:2403.06721,
   https://arxiv.org/abs/2403.06721, DOI: https://doi.org/10.7546/CRABS.2024.02.01. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass
public import TauCeti.Analysis.ODE.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod


/-!
# Minkowski 4-Space Geometric Frames, Coordinate Calculus, and 2D Linear PDEs

Foundational geometry and analysis for timelike surfaces in the four-dimensional Minkowski space
$\mathbb{R}^4_1 = (\mathbb{R}^4, \langle \cdot, \cdot \rangle)$ of signature $(+, +, +, -)$:

1. Ambient Minkowski inner product `minkowskiInner`, quadratic form `minkowskiQuad`, norm
   `minkowskiNorm`, and geometric pseudo-orthonormal frame predicate `IsMinkowskiGeomFrame`
   (`⟨x, x⟩ = ⟨y, y⟩ = 0`, `⟨x, y⟩ = -1`, `⟨n₁, n₁⟩ = ⟨n₂, n₂⟩ = 1`, all other pairings `0`),
   bridged directly to `PseudoEuclidean.IsPseudoOrthonormalFrame` together with coordinate
   expansion, normal-space positivity, and unit-normal uniqueness.
2. Two-dimensional coordinate partial derivatives `du`, `dv` on `ℝ × ℝ`, algebraic and chain
   rules, smoothness preservation, and Schwarz symmetry `du (dv g) p = dv (du g) p`.
3. Existence and uniqueness of smooth local solutions to compatible 2D linear matrix PDE systems
   `W_u = A W, W_v = B W` via `TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt`
   and `TauCeti.eventuallyEq_of_eventually_hasFDerivAt`, Gronwall preservation of the geometric
   frame Gram matrix along radial segments, and closed `1`-form integration `z_u = P, z_v = Q`.

## Main declarations

- `Papers.arxiv_2403_06721.R41`, `Papers.arxiv_2403_06721.minkowskiInner`,
  `Papers.arxiv_2403_06721.minkowskiQuad`, `Papers.arxiv_2403_06721.minkowskiNorm`,
  `Papers.arxiv_2403_06721.IsMinkowskiGeomFrame`,
  `Papers.arxiv_2403_06721.isMinkowskiGeomFrame_iff_isPseudoOrthonormalFrame`,
  `Papers.arxiv_2403_06721.eq_geomFrame_expansion`,
  `Papers.arxiv_2403_06721.normal_quad_eq`,
  `Papers.arxiv_2403_06721.unitNormal_eq_or_neg`.
- `Papers.arxiv_2403_06721.du`, `Papers.arxiv_2403_06721.dv`,
  `Papers.arxiv_2403_06721.du_dv_eq_dv_du`,
  `Papers.arxiv_2403_06721.eq_const_on_ball_of_du_dv_eq_zero`.
- `Papers.arxiv_2403_06721.Mat4`, `Papers.arxiv_2403_06721.Frame4`,
  `Papers.arxiv_2403_06721.frameAction`,
  `Papers.arxiv_2403_06721.IsMatrixPDECompatible`,
  `Papers.arxiv_2403_06721.IsGeomFrameGenerator`,
  `Papers.arxiv_2403_06721.exists_smooth_frame_pde`,
  `Papers.arxiv_2403_06721.frame_pde_unique_on_ball`,
  `Papers.arxiv_2403_06721.isMinkowskiGeomFrame_of_frame_pde`,
  `Papers.arxiv_2403_06721.exists_smooth_closed_one_form`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 2 (pseudo-orthonormal
  geometric frame `{x, y, n₁, n₂}`), Section 3 (integrability of `W_u = A W`, `W_v = B W`,
  Gram-matrix preservation, and `z_u = f x, z_v = f y`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Minkowski 4-Space `ℝ⁴₁` and Geometric Frames -/

section MinkowskiGeometry

/-- The four-dimensional Minkowski space `ℝ⁴₁` of signature `(+, +, +, -)`. -/
abbrev R41 : Type := Fin 4 → ℝ

/-- The standard flat Minkowski inner product `u₀ v₀ + u₁ v₁ + u₂ v₂ - u₃ v₃` on `ℝ⁴₁`. -/
def minkowskiInner (u v : R41) : ℝ := PseudoEuclidean.minkowski31Inner u v

/-- Definitional unfolding of `minkowskiInner`. -/
theorem minkowskiInner_def (u v : R41) :
    minkowskiInner u v = PseudoEuclidean.minkowski31Inner u v := rfl

/-- Explicit coordinate formula for `minkowskiInner`. -/
@[simp, grind =] theorem minkowskiInner_apply (u v : R41) :
    minkowskiInner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 :=
  PseudoEuclidean.minkowski31Inner_apply u v

/-- The Minkowski quadratic form `⟨u, u⟩ = u₀² + u₁² + u₂² - u₃²` on `ℝ⁴₁`. -/
def minkowskiQuad (u : R41) : ℝ := PseudoEuclidean.minkowski31Quad u

/-- Definitional unfolding of `minkowskiQuad`. -/
theorem minkowskiQuad_def (u : R41) :
    minkowskiQuad u = PseudoEuclidean.minkowski31Quad u := rfl

/-- Explicit coordinate formula for `minkowskiQuad`. -/
@[simp, grind =] theorem minkowskiQuad_apply (u : R41) :
    minkowskiQuad u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 3 ^ 2 :=
  PseudoEuclidean.minkowski31Quad_apply u

/-- The Minkowski norm `‖u‖ = √⟨u, u⟩` for spacelike vectors in `ℝ⁴₁`. -/
noncomputable def minkowskiNorm (u : R41) : ℝ := Real.sqrt (minkowskiQuad u)

/-- Definitional unfolding of `minkowskiNorm`. -/
theorem minkowskiNorm_def (u : R41) :
    minkowskiNorm u = Real.sqrt (minkowskiQuad u) := rfl

lemma minkowskiInner_comm (u v : R41) : minkowskiInner u v = minkowskiInner v u := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_zero_left (v : R41) : minkowskiInner 0 v = 0 := by simp

lemma minkowskiInner_zero_right (u : R41) : minkowskiInner u 0 = 0 := by simp

lemma minkowskiInner_add_left (u₁ u₂ v : R41) :
    minkowskiInner (u₁ + u₂) v = minkowskiInner u₁ v + minkowskiInner u₂ v := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_add_right (u v₁ v₂ : R41) :
    minkowskiInner u (v₁ + v₂) = minkowskiInner u v₁ + minkowskiInner u v₂ := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_sub_left (u₁ u₂ v : R41) :
    minkowskiInner (u₁ - u₂) v = minkowskiInner u₁ v - minkowskiInner u₂ v := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_sub_right (u v₁ v₂ : R41) :
    minkowskiInner u (v₁ - v₂) = minkowskiInner u v₁ - minkowskiInner u v₂ := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_neg_left (u v : R41) :
    minkowskiInner (-u) v = -minkowskiInner u v := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_neg_right (u v : R41) :
    minkowskiInner u (-v) = -minkowskiInner u v := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_smul_left (c : ℝ) (u v : R41) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_smul_right (c : ℝ) (u v : R41) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  simp [minkowskiInner_apply]; ring

lemma minkowskiInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → R41) (v : R41) :
    minkowskiInner (∑ i ∈ s, f i) v = ∑ i ∈ s, minkowskiInner (f i) v :=
  PseudoEuclidean.signedInner_sum_left PseudoEuclidean.minkowski31Sign s f v

lemma minkowskiInner_sum_right {ι : Type*} (u : R41) (s : Finset ι) (f : ι → R41) :
    minkowskiInner u (∑ i ∈ s, f i) = ∑ i ∈ s, minkowskiInner u (f i) :=
  PseudoEuclidean.signedInner_sum_right PseudoEuclidean.minkowski31Sign u s f

lemma minkowskiInner_self (u : R41) : minkowskiInner u u = minkowskiQuad u := by
  simp [minkowskiInner_apply, minkowskiQuad_apply]; ring

lemma minkowskiQuad_smul (c : ℝ) (u : R41) :
    minkowskiQuad (c • u) = c ^ 2 * minkowskiQuad u :=
  PseudoEuclidean.minkowski31Quad_smul u c

lemma eq_zero_of_forall_minkowskiInner {u : R41}
    (hu : ∀ v : R41, minkowskiInner u v = 0) : u = 0 :=
  PseudoEuclidean.eq_zero_of_forall_signedInner
    PseudoEuclidean.isCausalSignVec_minkowski31Sign hu

lemma minkowskiNorm_sq_of_nonneg {u : R41} (hu : 0 ≤ minkowskiQuad u) :
    minkowskiNorm u ^ 2 = minkowskiQuad u :=
  Real.sq_sqrt hu

lemma minkowskiNorm_pos_of_quad_pos {u : R41} (hu : 0 < minkowskiQuad u) :
    0 < minkowskiNorm u :=
  Real.sqrt_pos.mpr hu

/-- A tuple `(x, y, n₁, n₂)` in `ℝ⁴₁` is a geometric pseudo-orthonormal frame if `x, y` are null
with `⟨x, y⟩ = -1`, `n₁, n₂` are unit spacelike vectors orthogonal to each other and to `x, y`. -/
def IsMinkowskiGeomFrame (x y n₁ n₂ : R41) : Prop :=
  minkowskiInner x x = 0 ∧
  minkowskiInner x y = -1 ∧
  minkowskiInner y y = 0 ∧
  minkowskiInner n₁ n₁ = 1 ∧
  minkowskiInner n₂ n₂ = 1 ∧
  minkowskiInner n₁ n₂ = 0 ∧
  minkowskiInner x n₁ = 0 ∧
  minkowskiInner x n₂ = 0 ∧
  minkowskiInner y n₁ = 0 ∧
  minkowskiInner y n₂ = 0

/-- Definitional unfolding of `IsMinkowskiGeomFrame`. -/
theorem isMinkowskiGeomFrame_def (x y n₁ n₂ : R41) :
    IsMinkowskiGeomFrame x y n₁ n₂ =
      (minkowskiInner x x = 0 ∧ minkowskiInner x y = -1 ∧ minkowskiInner y y = 0 ∧
        minkowskiInner n₁ n₁ = 1 ∧ minkowskiInner n₂ n₂ = 1 ∧
        minkowskiInner n₁ n₂ = 0 ∧ minkowskiInner x n₁ = 0 ∧
        minkowskiInner x n₂ = 0 ∧ minkowskiInner y n₁ = 0 ∧
        minkowskiInner y n₂ = 0) :=
  rfl

/-- Equivalence unfolding `IsMinkowskiGeomFrame`. -/
@[simp, grind =] theorem isMinkowskiGeomFrame_iff {x y n₁ n₂ : R41} :
    IsMinkowskiGeomFrame x y n₁ n₂ ↔
      minkowskiInner x x = 0 ∧ minkowskiInner x y = -1 ∧ minkowskiInner y y = 0 ∧
      minkowskiInner n₁ n₁ = 1 ∧ minkowskiInner n₂ n₂ = 1 ∧
      minkowskiInner n₁ n₂ = 0 ∧ minkowskiInner x n₁ = 0 ∧
      minkowskiInner x n₂ = 0 ∧ minkowskiInner y n₁ = 0 ∧
      minkowskiInner y n₂ = 0 :=
  Iff.rfl

/-- Canonical orthonormal basis associated to a geometric null-normal frame `(x, y, n₁, n₂)`. -/
noncomputable def geomToOrthonormalFrame (x y n₁ n₂ : R41) : Fin 4 → R41 :=
  ![(Real.sqrt 2)⁻¹ • (x - y), n₁, n₂, (Real.sqrt 2)⁻¹ • (x + y)]

private lemma geomFrame_symm {x y n₁ n₂ : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂) :
    minkowskiInner y x = -1 ∧ minkowskiInner n₁ x = 0 ∧ minkowskiInner n₂ x = 0 ∧
    minkowskiInner n₁ y = 0 ∧ minkowskiInner n₂ y = 0 ∧ minkowskiInner n₂ n₁ = 0 :=
  ⟨(minkowskiInner_comm y x).trans hf.2.1,
   (minkowskiInner_comm n₁ x).trans hf.2.2.2.2.2.2.1,
   (minkowskiInner_comm n₂ x).trans hf.2.2.2.2.2.2.2.1,
   (minkowskiInner_comm n₁ y).trans hf.2.2.2.2.2.2.2.2.1,
   (minkowskiInner_comm n₂ y).trans hf.2.2.2.2.2.2.2.2.2,
   (minkowskiInner_comm n₂ n₁).trans hf.2.2.2.2.2.1⟩

/-- Equivalence between `IsMinkowskiGeomFrame` and `PseudoEuclidean.IsPseudoOrthonormalFrame`
for the associated orthonormal basis. -/
theorem isMinkowskiGeomFrame_iff_isPseudoOrthonormalFrame (x y n₁ n₂ : R41) :
    IsMinkowskiGeomFrame x y n₁ n₂ ↔
      PseudoEuclidean.IsPseudoOrthonormalFrame
        PseudoEuclidean.minkowski31Sign PseudoEuclidean.minkowski31Sign
        (geomToOrthonormalFrame x y n₁ n₂) := by
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [isMinkowskiGeomFrame_iff, PseudoEuclidean.isPseudoOrthonormalFrame_iff]
  refine ⟨fun h ↦ ⟨PseudoEuclidean.isCausalSignVec_minkowski31Sign, fun a b ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain ⟨hyx, hn1x, hn2x, hn1y, hn2y, hn21⟩ := geomFrame_symm h
    rcases h with ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩
    simp_rw [← PseudoEuclidean.minkowski31Inner_def, ← minkowskiInner_def]
    have hG : ∀ i : Fin 4, geomToOrthonormalFrame x y n₁ n₂ i = match i with
        | 0 => (Real.sqrt 2)⁻¹ • (x - y)
        | 1 => n₁
        | 2 => n₂
        | 3 => (Real.sqrt 2)⁻¹ • (x + y) := fun i ↦ by fin_cases i <;> rfl
    have hS : ∀ i : Fin 4, PseudoEuclidean.minkowski31Sign i = match i with
        | 0 => 1
        | 1 => 1
        | 2 => 1
        | 3 => -1 := fun i ↦ by fin_cases i <;> rfl
    fin_cases a <;> fin_cases b <;>
      simp_rw [hG, hS] <;>
      simp only [Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte,
        minkowskiInner_smul_left, minkowskiInner_smul_right,
        minkowskiInner_sub_left, minkowskiInner_sub_right,
        minkowskiInner_add_left, minkowskiInner_add_right,
        hxx, hxy, hyx, hyy, hn11, hn22, hn12, hn21,
        hxn1, hxn2, hyn1, hyn2, hn1x, hn2x, hn1y, hn2y] <;>
      norm_num <;>
      simp only [mul_add, mul_neg, hs2] <;>
      norm_num
  · simp_rw [← PseudoEuclidean.minkowski31Inner_def, ← minkowskiInner_def] at h
    have e00 : minkowskiInner ((Real.sqrt 2)⁻¹ • (x - y)) ((Real.sqrt 2)⁻¹ • (x - y)) = 1 := h 0 0
    have e01 : minkowskiInner ((Real.sqrt 2)⁻¹ • (x - y)) n₁ = 0 := h 0 1
    have e02 : minkowskiInner ((Real.sqrt 2)⁻¹ • (x - y)) n₂ = 0 := h 0 2
    have e03 : minkowskiInner ((Real.sqrt 2)⁻¹ • (x - y)) ((Real.sqrt 2)⁻¹ • (x + y)) = 0 := h 0 3
    have e11 : minkowskiInner n₁ n₁ = 1 := h 1 1
    have e12 : minkowskiInner n₁ n₂ = 0 := h 1 2
    have e13 : minkowskiInner n₁ ((Real.sqrt 2)⁻¹ • (x + y)) = 0 := h 1 3
    have e22 : minkowskiInner n₂ n₂ = 1 := h 2 2
    have e23 : minkowskiInner n₂ ((Real.sqrt 2)⁻¹ • (x + y)) = 0 := h 2 3
    have e33 : minkowskiInner ((Real.sqrt 2)⁻¹ • (x + y)) ((Real.sqrt 2)⁻¹ • (x + y)) = -1 := h 3 3
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_sub_left, minkowskiInner_sub_right] at e00 e01 e02
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_sub_left, minkowskiInner_add_left,
      minkowskiInner_add_right] at e03 e13 e23 e33
    have hs2ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hyx : minkowskiInner y x = minkowskiInner x y := minkowskiInner_comm y x
    have hn1x : minkowskiInner n₁ x = minkowskiInner x n₁ := minkowskiInner_comm n₁ x
    have hn2x : minkowskiInner n₂ x = minkowskiInner x n₂ := minkowskiInner_comm n₂ x
    have hn1y : minkowskiInner n₁ y = minkowskiInner y n₁ := minkowskiInner_comm n₁ y
    have hn2y : minkowskiInner n₂ y = minkowskiInner y n₂ := minkowskiInner_comm n₂ y
    have hsub1 : minkowskiInner x n₁ - minkowskiInner y n₁ = 0 :=
      (mul_eq_zero.mp e01).resolve_left hs2ne
    have hadd1 : minkowskiInner x n₁ + minkowskiInner y n₁ = 0 :=
      (mul_eq_zero.mp (by rw [← hn1x, ← hn1y]; exact e13)).resolve_left hs2ne
    have hsub2 : minkowskiInner x n₂ - minkowskiInner y n₂ = 0 :=
      (mul_eq_zero.mp e02).resolve_left hs2ne
    have hadd2 : minkowskiInner x n₂ + minkowskiInner y n₂ = 0 :=
      (mul_eq_zero.mp (by rw [← hn2x, ← hn2y]; exact e23)).resolve_left hs2ne
    rw [hyx] at e00 e03 e33
    have hq1' : minkowskiInner x x - 2 * minkowskiInner x y + minkowskiInner y y = 2 := by
      have : (1 / 2 : ℝ) *
          (minkowskiInner x x - 2 * minkowskiInner x y + minkowskiInner y y) = 1 := by
        linear_combination e00 - (minkowskiInner x x - 2 * minkowskiInner x y +
          minkowskiInner y y) * hs2
      linarith
    have hq2' : minkowskiInner x x - minkowskiInner y y = 0 := by
      have : (1 / 2 : ℝ) * (minkowskiInner x x - minkowskiInner y y) = 0 := by
        linear_combination e03 - (minkowskiInner x x - minkowskiInner y y) * hs2
      linarith
    have hq3' : minkowskiInner x x + 2 * minkowskiInner x y + minkowskiInner y y = -2 := by
      have : (1 / 2 : ℝ) *
          (minkowskiInner x x + 2 * minkowskiInner x y + minkowskiInner y y) = -1 := by
        linear_combination e33 - (minkowskiInner x x + 2 * minkowskiInner x y +
          minkowskiInner y y) * hs2
      linarith
    refine ⟨by linarith, by linarith, by linarith, e11, e22, e12,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate expansion of any vector `w : ℝ⁴₁` in a geometric frame `(x, y, n₁, n₂)`. -/
theorem eq_geomFrame_expansion {x y n₁ n₂ : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂)
    (w : R41) :
    w = (-minkowskiInner w y) • x + (-minkowskiInner w x) • y +
      (minkowskiInner w n₁) • n₁ + (minkowskiInner w n₂) • n₂ := by
  have hpo := (isMinkowskiGeomFrame_iff_isPseudoOrthonormalFrame x y n₁ n₂).mp hf
  have hli := PseudoEuclidean.linearIndependent_of_isPseudoOrthonormalFrame hpo
  have htop : Submodule.span ℝ (Set.range (geomToOrthonormalFrame x y n₁ n₂)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  set d : R41 := w - ((-minkowskiInner w y) • x + (-minkowskiInner w x) • y +
    (minkowskiInner w n₁) • n₁ + (minkowskiInner w n₂) • n₂)
  obtain ⟨hyx, hn1x, hn2x, hn1y, hn2y, hn21⟩ := geomFrame_symm hf
  rcases hf with ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩
  have hdx : minkowskiInner d x = 0 := by
    simp only [d, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      hxx, hyx, hn1x, hn2x]; ring
  have hdy : minkowskiInner d y = 0 := by
    simp only [d, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      hxy, hyy, hn1y, hn2y]; ring
  have hdn1 : minkowskiInner d n₁ = 0 := by
    simp only [d, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      hxn1, hyn1, hn11, hn21]; ring
  have hdn2 : minkowskiInner d n₂ = 0 := by
    simp only [d, minkowskiInner_sub_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      hxn2, hyn2, hn12, hn22]; ring
  refine sub_eq_zero.mp (eq_zero_of_forall_minkowskiInner fun v ↦ ?_)
  have hv : v ∈ Submodule.span ℝ (Set.range (geomToOrthonormalFrame x y n₁ n₂)) := by
    rw [htop]; trivial
  refine Submodule.span_induction ?_ (minkowskiInner_zero_right d)
    (fun a b _ _ ha hb ↦ by rw [minkowskiInner_add_right, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [minkowskiInner_smul_right, ha, mul_zero]) hv
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change minkowskiInner d ((Real.sqrt 2)⁻¹ • (x - y)) = 0
    rw [minkowskiInner_smul_right, minkowskiInner_sub_right, hdx, hdy, sub_self, mul_zero]
  · exact hdn1
  · exact hdn2
  · change minkowskiInner d ((Real.sqrt 2)⁻¹ • (x + y)) = 0
    rw [minkowskiInner_smul_right, minkowskiInner_add_right, hdx, hdy, add_zero, mul_zero]

/-- Every vector orthogonal to the null tangent plane `span{x, y}` has squared norm equal to
`⟨v, n₁⟩² + ⟨v, n₂⟩²`. -/
theorem normal_quad_eq {x y n₁ n₂ : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂)
    {v : R41} (hvx : minkowskiInner v x = 0) (hvy : minkowskiInner v y = 0) :
    minkowskiQuad v = minkowskiInner v n₁ ^ 2 + minkowskiInner v n₂ ^ 2 := by
  have hexp := eq_geomFrame_expansion hf v
  rcases hf with ⟨_, _, _, hn11, hn22, hn12, _, _, _, _⟩
  have hn21 : minkowskiInner n₂ n₁ = 0 := (minkowskiInner_comm n₂ n₁).trans hn12
  rw [← minkowskiInner_self]
  conv_lhs => rw [hexp]
  simp only [hvx, hvy, neg_zero, zero_smul, zero_add, minkowskiInner_add_left,
    minkowskiInner_add_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
    hn11, hn22, hn12, hn21]
  ring

/-- Every normal vector to a timelike tangent plane has nonnegative Minkowski squared norm. -/
theorem normal_quad_nonneg {x y n₁ n₂ : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂)
    {v : R41} (hvx : minkowskiInner v x = 0) (hvy : minkowskiInner v y = 0) :
    0 ≤ minkowskiQuad v := by
  rw [normal_quad_eq hf hvx hvy]
  positivity

/-- Any normal vector with zero Minkowski squared norm vanishes identically. -/
theorem normal_eq_zero_of_quad_eq_zero {x y n₁ n₂ : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂)
    {v : R41} (hvx : minkowskiInner v x = 0) (hvy : minkowskiInner v y = 0)
    (hq : minkowskiQuad v = 0) : v = 0 := by
  have hsum : minkowskiInner v n₁ ^ 2 + minkowskiInner v n₂ ^ 2 = 0 := by
    rw [← normal_quad_eq hf hvx hvy, hq]
  have h1 : minkowskiInner v n₁ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (minkowskiInner v n₂)])
  have h2 : minkowskiInner v n₂ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (minkowskiInner v n₁)])
  have hexp := eq_geomFrame_expansion hf v
  rw [hvx, hvy, h1, h2] at hexp
  simpa using hexp

/-- Uniqueness up to sign of the second unit normal `n₂` orthogonal to `x, y, n₁`. -/
theorem unitNormal_eq_or_neg {x y n₁ n₂ v : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂)
    (hvx : minkowskiInner x v = 0) (hvy : minkowskiInner y v = 0)
    (hvn1 : minkowskiInner n₁ v = 0) (hvv : minkowskiInner v v = 1) :
    v = n₂ ∨ v = -n₂ := by
  have hvx' : minkowskiInner v x = 0 := (minkowskiInner_comm v x).trans hvx
  have hvy' : minkowskiInner v y = 0 := (minkowskiInner_comm v y).trans hvy
  have hvn1' : minkowskiInner v n₁ = 0 := (minkowskiInner_comm v n₁).trans hvn1
  have hq := normal_quad_eq hf hvx' hvy'
  rw [← minkowskiInner_self, hvv, hvn1'] at hq
  have hsq : minkowskiInner v n₂ ^ 2 = 1 := by linarith
  have hexp := eq_geomFrame_expansion hf v
  rw [hvx', hvy', hvn1'] at hexp
  rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] at hexp
  · left; simpa using hexp
  · right; simpa using hexp

/-- A geometric frame `(x, y, n₁, n₂)` is linearly independent in `ℝ⁴₁`. -/
theorem geomFrame_linearIndependent {x y n₁ n₂ : R41} (hf : IsMinkowskiGeomFrame x y n₁ n₂) :
    LinearIndependent ℝ ![x, y, n₁, n₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨hyx, hn1x, hn2x, hn1y, hn2y, hn21⟩ := geomFrame_symm hf
  rcases hf with ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩
  have hsum : c 0 • x + c 1 • y + c 2 • n₁ + c 3 • n₂ = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have h0 : minkowskiInner (c 0 • x + c 1 • y + c 2 • n₁ + c 3 • n₂) x = 0 := by rw [hsum]; simp
  have h1 : minkowskiInner (c 0 • x + c 1 • y + c 2 • n₁ + c 3 • n₂) y = 0 := by rw [hsum]; simp
  have h2 : minkowskiInner (c 0 • x + c 1 • y + c 2 • n₁ + c 3 • n₂) n₁ = 0 := by rw [hsum]; simp
  have h3 : minkowskiInner (c 0 • x + c 1 • y + c 2 • n₁ + c 3 • n₂) n₂ = 0 := by rw [hsum]; simp
  simp only [minkowskiInner_add_left, minkowskiInner_smul_left,
    hxx, hxy, hyx, hyy, hn11, hn22, hn12, hn21,
    hxn1, hxn2, hyn1, hyn2, hn1x, hn2x, hn1y, hn2y] at h0 h1 h2 h3
  fin_cases i <;> dsimp <;> linarith

end MinkowskiGeometry

/-! ### 2. Two-Dimensional Partial Derivative Calculus on `ℝ × ℝ` -/

section PartialDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial derivative `∂_u g(u, v) = Dg(u, v)(1, 0)` on `ℝ × ℝ`. -/
noncomputable def du (g : ℝ × ℝ → F) (p : ℝ × ℝ) : F := fderiv ℝ g p (1, 0)

/-- Partial derivative `∂_v g(u, v) = Dg(u, v)(0, 1)` on `ℝ × ℝ`. -/
noncomputable def dv (g : ℝ × ℝ → F) (p : ℝ × ℝ) : F := fderiv ℝ g p (0, 1)

theorem du_def (g : ℝ × ℝ → F) (p : ℝ × ℝ) : du g p = fderiv ℝ g p (1, 0) := rfl

theorem dv_def (g : ℝ × ℝ → F) (p : ℝ × ℝ) : dv g p = fderiv ℝ g p (0, 1) := rfl

lemma hasDerivAt_du {g : ℝ × ℝ → F} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun s : ℝ ↦ g (s, p.2)) (du g p) p.1 :=
  TauCeti.hasDerivAt_slice_left hg

lemma hasDerivAt_dv {g : ℝ × ℝ → F} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t : ℝ ↦ g (p.1, t)) (dv g p) p.2 :=
  TauCeti.hasDerivAt_slice_right hg

lemma du_eq_deriv {g : ℝ × ℝ → F} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    du g p = deriv (fun s : ℝ ↦ g (s, p.2)) p.1 :=
  (hasDerivAt_du hg).deriv.symm

lemma dv_eq_deriv {g : ℝ × ℝ → F} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    dv g p = deriv (fun t : ℝ ↦ g (p.1, t)) p.2 :=
  (hasDerivAt_dv hg).deriv.symm

lemma fderiv_apply_eq_du_dv (g : ℝ × ℝ → F) (p : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ g p v = v.1 • du g p + v.2 • dv g p := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

@[simp] lemma du_const (c : F) (p : ℝ × ℝ) : du (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  simp [du_def]

@[simp] lemma dv_const (c : F) (p : ℝ × ℝ) : dv (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  simp [dv_def]

lemma du_add {g₁ g₂ : ℝ × ℝ → F} {p : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ p) (h₂ : DifferentiableAt ℝ g₂ p) :
    du (fun q ↦ g₁ q + g₂ q) p = du g₁ p + du g₂ p := by
  rw [du_def, (h₁.hasFDerivAt.fun_add h₂.hasFDerivAt).fderiv]; rfl

lemma dv_add {g₁ g₂ : ℝ × ℝ → F} {p : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ p) (h₂ : DifferentiableAt ℝ g₂ p) :
    dv (fun q ↦ g₁ q + g₂ q) p = dv g₁ p + dv g₂ p := by
  rw [dv_def, (h₁.hasFDerivAt.fun_add h₂.hasFDerivAt).fderiv]; rfl

lemma du_sub {g₁ g₂ : ℝ × ℝ → F} {p : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ p) (h₂ : DifferentiableAt ℝ g₂ p) :
    du (fun q ↦ g₁ q - g₂ q) p = du g₁ p - du g₂ p := by
  rw [du_def, (h₁.hasFDerivAt.fun_sub h₂.hasFDerivAt).fderiv]; rfl

lemma dv_sub {g₁ g₂ : ℝ × ℝ → F} {p : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ g₁ p) (h₂ : DifferentiableAt ℝ g₂ p) :
    dv (fun q ↦ g₁ q - g₂ q) p = dv g₁ p - dv g₂ p := by
  rw [dv_def, (h₁.hasFDerivAt.fun_sub h₂.hasFDerivAt).fderiv]; rfl

lemma du_neg (g : ℝ × ℝ → F) (p : ℝ × ℝ) : du (fun q ↦ -g q) p = -du g p := by
  change fderiv ℝ (-g) p (1, 0) = -du g p
  rw [fderiv_neg]; rfl

lemma dv_neg (g : ℝ × ℝ → F) (p : ℝ × ℝ) : dv (fun q ↦ -g q) p = -dv g p := by
  change fderiv ℝ (-g) p (0, 1) = -dv g p
  rw [fderiv_neg]; rfl

lemma du_smul {φ : ℝ × ℝ → ℝ} {g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hg : DifferentiableAt ℝ g p) :
    du (fun q ↦ φ q • g q) p = du φ p • g p + φ p • du g p := by
  rw [du_def, (hφ.hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv]
  change φ p • du g p + du φ p • g p = du φ p • g p + φ p • du g p
  rw [add_comm]

lemma dv_smul {φ : ℝ × ℝ → ℝ} {g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hg : DifferentiableAt ℝ g p) :
    dv (fun q ↦ φ q • g q) p = dv φ p • g p + φ p • dv g p := by
  rw [dv_def, (hφ.hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv]
  change φ p • dv g p + dv φ p • g p = dv φ p • g p + φ p • dv g p
  rw [add_comm]

lemma du_const_smul (c : ℝ) (g : ℝ × ℝ → F) (p : ℝ × ℝ) :
    du (fun q ↦ c • g q) p = c • du g p := by
  change fderiv ℝ (c • g) p (1, 0) = c • du g p
  rw [fderiv_const_smul_field]; rfl

lemma dv_const_smul (c : ℝ) (g : ℝ × ℝ → F) (p : ℝ × ℝ) :
    dv (fun q ↦ c • g q) p = c • dv g p := by
  change fderiv ℝ (c • g) p (0, 1) = c • dv g p
  rw [fderiv_const_smul_field]; rfl

lemma du_mul {φ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    du (fun q ↦ φ q * ψ q) p = du φ p * ψ p + φ p * du ψ p := by
  simpa [smul_eq_mul] using du_smul hφ hψ

lemma dv_mul {φ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    dv (fun q ↦ φ q * ψ q) p = dv φ p * ψ p + φ p * dv ψ p := by
  simpa [smul_eq_mul] using dv_smul hφ hψ

lemma du_div {φ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (h0 : ψ p ≠ 0) :
    du (fun q ↦ φ q / ψ q) p = (du φ p * ψ p - φ p * du ψ p) / ψ p ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ φ q / ψ q) p := by
    convert hφ.fun_mul (hψ.inv h0) using 1
    ext q
    exact div_eq_mul_inv (φ q) (ψ q)
  exact (du_eq_deriv hdiff).trans ((hasDerivAt_du hφ).div (hasDerivAt_du hψ) h0).deriv

lemma dv_div {φ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (h0 : ψ p ≠ 0) :
    dv (fun q ↦ φ q / ψ q) p = (dv φ p * ψ p - φ p * dv ψ p) / ψ p ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ φ q / ψ q) p := by
    convert hφ.fun_mul (hψ.inv h0) using 1
    ext q
    exact div_eq_mul_inv (φ q) (ψ q)
  exact (dv_eq_deriv hdiff).trans ((hasDerivAt_dv hφ).div (hasDerivAt_dv hψ) h0).deriv

lemma du_inv {ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ p) (h0 : ψ p ≠ 0) :
    du (fun q ↦ (ψ q)⁻¹) p = -du ψ p / ψ p ^ 2 :=
  (du_eq_deriv (hψ.inv h0)).trans ((hasDerivAt_du hψ).inv h0).deriv

lemma dv_inv {ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ p) (h0 : ψ p ≠ 0) :
    dv (fun q ↦ (ψ q)⁻¹) p = -dv ψ p / ψ p ^ 2 :=
  (dv_eq_deriv (hψ.inv h0)).trans ((hasDerivAt_dv hψ).inv h0).deriv

lemma du_pow {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (n : ℕ) :
    du (fun q ↦ φ q ^ n) p = (n : ℝ) * φ p ^ (n - 1) * du φ p :=
  (du_eq_deriv (hφ.pow n)).trans ((hasDerivAt_du hφ).pow n).deriv

lemma dv_pow {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (n : ℕ) :
    dv (fun q ↦ φ q ^ n) p = (n : ℝ) * φ p ^ (n - 1) * dv φ p :=
  (dv_eq_deriv (hφ.pow n)).trans ((hasDerivAt_dv hφ).pow n).deriv

lemma du_log {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (h0 : φ p ≠ 0) :
    du (fun q ↦ Real.log (φ q)) p = du φ p / φ p :=
  (du_eq_deriv (hφ.log h0)).trans ((hasDerivAt_du hφ).log h0).deriv

lemma dv_log {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (h0 : φ p ≠ 0) :
    dv (fun q ↦ Real.log (φ q)) p = dv φ p / φ p :=
  (dv_eq_deriv (hφ.log h0)).trans ((hasDerivAt_dv hφ).log h0).deriv

lemma du_sqrt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (h0 : φ p ≠ 0) :
    du (fun q ↦ Real.sqrt (φ q)) p = du φ p / (2 * Real.sqrt (φ p)) :=
  (du_eq_deriv (hφ.sqrt h0)).trans ((hasDerivAt_du hφ).sqrt h0).deriv

lemma dv_sqrt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) (h0 : φ p ≠ 0) :
    dv (fun q ↦ Real.sqrt (φ q)) p = dv φ p / (2 * Real.sqrt (φ p)) :=
  (dv_eq_deriv (hφ.sqrt h0)).trans ((hasDerivAt_dv hφ).sqrt h0).deriv

lemma du_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ × ℝ → F} {p : ℝ × ℝ}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) p) :
    du (fun q ↦ ∑ i ∈ s, g i q) p = ∑ i ∈ s, du (g i) p := by
  have hd : HasDerivAt (fun t ↦ ∑ i ∈ s, g i (t, p.2)) (∑ i ∈ s, du (g i) p) p.1 :=
    HasDerivAt.fun_sum fun i hi ↦ hasDerivAt_du (hg i hi)
  exact (du_eq_deriv (DifferentiableAt.fun_sum hg)).trans hd.deriv

lemma dv_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ × ℝ → F} {p : ℝ × ℝ}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) p) :
    dv (fun q ↦ ∑ i ∈ s, g i q) p = ∑ i ∈ s, dv (g i) p := by
  have hd : HasDerivAt (fun t ↦ ∑ i ∈ s, g i (p.1, t)) (∑ i ∈ s, dv (g i) p) p.2 :=
    HasDerivAt.fun_sum fun i hi ↦ hasDerivAt_dv (hg i hi)
  exact (dv_eq_deriv (DifferentiableAt.fun_sum hg)).trans hd.deriv

lemma du_minkowskiInner {u v : ℝ × ℝ → R41} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    du (fun q ↦ minkowskiInner (u q) (v q)) p =
      minkowskiInner (du u p) (v p) + minkowskiInner (u p) (du v p) := by
  have hd : HasDerivAt (fun s ↦ PseudoEuclidean.minkowski31Inner (u (s, p.2)) (v (s, p.2)))
      (PseudoEuclidean.minkowski31Inner (du u p) (v p) +
        PseudoEuclidean.minkowski31Inner (u p) (du v p)) p.1 :=
    PseudoEuclidean.hasDerivAt_signedInner PseudoEuclidean.minkowski31Sign
      (hasDerivAt_du hu) (hasDerivAt_du hv)
  have hu' := differentiableAt_pi.mp hu
  have hv' := differentiableAt_pi.mp hv
  have hdiff : DifferentiableAt ℝ (fun q ↦ minkowskiInner (u q) (v q)) p := by
    simp only [minkowskiInner_apply]
    exact (((((hu' 0).mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add
      ((hu' 2).mul (hv' 2))).sub ((hu' 3).mul (hv' 3)))
  exact (du_eq_deriv hdiff).trans hd.deriv

lemma dv_minkowskiInner {u v : ℝ × ℝ → R41} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    dv (fun q ↦ minkowskiInner (u q) (v q)) p =
      minkowskiInner (dv u p) (v p) + minkowskiInner (u p) (dv v p) := by
  have hd : HasDerivAt (fun t ↦ PseudoEuclidean.minkowski31Inner (u (p.1, t)) (v (p.1, t)))
      (PseudoEuclidean.minkowski31Inner (dv u p) (v p) +
        PseudoEuclidean.minkowski31Inner (u p) (dv v p)) p.2 :=
    PseudoEuclidean.hasDerivAt_signedInner PseudoEuclidean.minkowski31Sign
      (hasDerivAt_dv hu) (hasDerivAt_dv hv)
  have hu' := differentiableAt_pi.mp hu
  have hv' := differentiableAt_pi.mp hv
  have hdiff : DifferentiableAt ℝ (fun q ↦ minkowskiInner (u q) (v q)) p := by
    simp only [minkowskiInner_apply]
    exact (((((hu' 0).mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add
      ((hu' 2).mul (hv' 2))).sub ((hu' 3).mul (hv' 3)))
  exact (dv_eq_deriv hdiff).trans hd.deriv

lemma du_congr_of_eventuallyEq {g₁ g₂ : ℝ × ℝ → F} {p : ℝ × ℝ} (h : g₁ =ᶠ[𝓝 p] g₂) :
    du g₁ p = du g₂ p := by
  simp only [du_def, h.fderiv_eq]

lemma dv_congr_of_eventuallyEq {g₁ g₂ : ℝ × ℝ → F} {p : ℝ × ℝ} (h : g₁ =ᶠ[𝓝 p] g₂) :
    dv g₁ p = dv g₂ p := by
  simp only [dv_def, h.fderiv_eq]

lemma ContDiffOn.du {n : ℕ∞} {g : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hg : ContDiffOn ℝ (n + 1) g D) : ContDiffOn ℝ n (du g) D := by
  have hf : ContDiffOn ℝ n (fderiv ℝ g) D := hg.fderiv_of_isOpen hD le_rfl
  exact hf.clm_apply contDiffOn_const

lemma ContDiffOn.dv {n : ℕ∞} {g : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hg : ContDiffOn ℝ (n + 1) g D) : ContDiffOn ℝ n (dv g) D := by
  have hf : ContDiffOn ℝ n (fderiv ℝ g) D := hg.fderiv_of_isOpen hD le_rfl
  exact hf.clm_apply contDiffOn_const

/-- Schwarz symmetry of mixed second partial derivatives `∂_u ∂_v g = ∂_v ∂_u g` on an open set. -/
theorem du_dv_eq_dv_du {n : ℕ∞} {g : ℝ × ℝ → F} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hg : ContDiffOn ℝ n g D) (hn : 2 ≤ n) {p : ℝ × ℝ} (hp : p ∈ D) :
    du (dv g) p = dv (du g) p := by
  have hgat : ContDiffAt ℝ n g p := hg.contDiffAt (hD.mem_nhds hp)
  have hn' : minSmoothness ℝ 2 ≤ (n : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr hn
  have hsymm : fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0) :=
    hgat.isSymmSndFDerivAt hn' (1, 0) (0, 1)
  have h2 : (1 : ℕ∞) + 1 ≤ n := by simpa only [one_add_one_eq_two] using hn
  have hn1 : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr h2
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hgat.fderiv_right hn1).differentiableAt one_ne_zero
  have hdu_dv : du (dv g) p = fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1) := by
    have hc := TauCeti.hasDerivAt_fderiv_apply_fst hdf (0, 1)
    have hdiff : DifferentiableAt ℝ (dv g) p :=
      (hdf.clm_apply (differentiableAt_const (0, 1)))
    exact (du_eq_deriv hdiff).trans hc.deriv
  have hdv_du : dv (du g) p = fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0) := by
    have hc := TauCeti.hasDerivAt_fderiv_apply_snd hdf (1, 0)
    have hdiff : DifferentiableAt ℝ (du g) p :=
      (hdf.clm_apply (differentiableAt_const (1, 0)))
    exact (dv_eq_deriv hdiff).trans hc.deriv
  rw [hdu_dv, hdv_du, hsymm]

/-- A `C¹` function on an open ball whose partial derivatives `du` and `dv` vanish everywhere
on the ball is constant on the ball. -/
theorem eq_const_on_ball_of_du_dv_eq_zero {g : ℝ × ℝ → F} {p₀ : ℝ × ℝ} {r : ℝ}
    (hg : DifferentiableOn ℝ g (Metric.ball p₀ r))
    (hdu : ∀ p ∈ Metric.ball p₀ r, du g p = 0)
    (hdv : ∀ p ∈ Metric.ball p₀ r, dv g p = 0) :
    ∀ p ∈ Metric.ball p₀ r, g p = g p₀ := by
  intro p hp
  have hr : 0 < r := Metric.pos_of_mem_ball hp
  let γ : ℝ → ℝ × ℝ := fun t ↦ p₀ + t • (p - p₀)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball p₀ r := fun t ht ↦
    (convex_ball p₀ r).add_smul_sub_mem (Metric.mem_ball_self hr) hp ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g ∘ γ) 0 t := by
    intro t ht
    have hgt : DifferentiableAt ℝ g (γ t) :=
      (hg (γ t) (hseg t ht)).differentiableAt (Metric.isOpen_ball.mem_nhds (hseg t ht))
    have hγ : HasDerivAt γ (p - p₀) t := by
      convert ((hasDerivAt_id t).smul_const (p - p₀)).const_add p₀ using 1
      · ext <;> simp [γ]
      · simp
    have hcomp := hgt.hasFDerivAt.comp_hasDerivAt t hγ
    have hzero : fderiv ℝ g (γ t) (p - p₀) = 0 := by
      rw [fderiv_apply_eq_du_dv, hdu _ (hseg t ht), hdv _ (hseg t ht), smul_zero, smul_zero,
        add_zero]
    simpa [hzero] using hcomp
  have hconst := eq_of_has_deriv_right_eq (f := g ∘ γ) (g := fun _ : ℝ ↦ g p₀) (f' := fun _ ↦ 0)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_const t (g p₀)).hasDerivWithinAt)
    (HasDerivAt.continuousOn fun t ht ↦ hderiv t ht)
    continuousOn_const (by simp [γ]) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [γ] using hconst

end PartialDerivatives

/-! ### 3. 2D Linear Matrix PDE Systems, Gram Preservation, and Closed 1-Forms -/

section LinearPDEAndFrobenius

/-- Type of `4 × 4` real coefficient matrices for the moving-frame PDE system. -/
abbrev Mat4 : Type := Fin 4 → Fin 4 → ℝ

/-- Type of four-vector moving frames `Fin 4 → ℝ⁴₁`. -/
abbrev Frame4 : Type := Fin 4 → R41

/-- Left matrix action `(A W)_i = ∑ j, A i j • W j` on a moving frame `W : Frame4`. -/
def frameAction (A : Mat4) (W : Frame4) (i : Fin 4) : R41 := ∑ j : Fin 4, A i j • W j

theorem frameAction_def (A : Mat4) (W : Frame4) (i : Fin 4) :
    frameAction A W i = ∑ j : Fin 4, A i j • W j := rfl

@[simp, grind =] theorem frameAction_apply (A : Mat4) (W : Frame4) (i k : Fin 4) :
    frameAction A W i k = ∑ j : Fin 4, A i j * W j k := by
  simp [frameAction_def, Finset.sum_apply, smul_eq_mul]

/-- Zero-curvature compatibility condition `∂_v A - ∂_u B + A B - B A = 0` at `p`. -/
def IsMatrixPDECompatible (A B : ℝ × ℝ → Mat4) (p : ℝ × ℝ) : Prop :=
  ∀ i k : Fin 4,
    dv (fun q ↦ A q i k) p - du (fun q ↦ B q i k) p +
      ∑ j : Fin 4, (A p i j * B p j k - B p i j * A p j k) = 0

theorem isMatrixPDECompatible_iff (A B : ℝ × ℝ → Mat4) (p : ℝ × ℝ) :
    IsMatrixPDECompatible A B p ↔
      ∀ i k : Fin 4, dv (fun q ↦ A q i k) p - du (fun q ↦ B q i k) p +
        ∑ j : Fin 4, (A p i j * B p j k - B p i j * A p j k) = 0 := Iff.rfl

/-- Symmetry condition `∂_v P = ∂_u Q` for a `1`-form `P du + Q dv` at `p`. -/
def IsClosedOneFormAt (P Q : ℝ × ℝ → R41) (p : ℝ × ℝ) : Prop :=
  dv P p = du Q p

theorem isClosedOneFormAt_iff (P Q : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    IsClosedOneFormAt P Q p ↔ dv P p = du Q p := Iff.rfl

/-- Skew-adjointness of a `4 × 4` generator matrix `M` with respect to the geometric Minkowski
frame Gram matrix `G₀`. -/
def IsGeomFrameGenerator (M : Mat4) : Prop :=
  (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 + M 1 1 = 0) ∧
  (M 0 2 = M 2 1 ∧ M 0 3 = M 3 1) ∧
  (M 1 2 = M 2 0 ∧ M 1 3 = M 3 0) ∧
  (M 2 2 = 0 ∧ M 3 3 = 0 ∧ M 2 3 + M 3 2 = 0)

theorem isGeomFrameGenerator_iff (M : Mat4) :
    IsGeomFrameGenerator M ↔
      (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 + M 1 1 = 0) ∧
      (M 0 2 = M 2 1 ∧ M 0 3 = M 3 1) ∧
      (M 1 2 = M 2 0 ∧ M 1 3 = M 3 0) ∧
      (M 2 2 = 0 ∧ M 3 3 = 0 ∧ M 2 3 + M 3 2 = 0) :=
  Iff.rfl

private noncomputable def twoDimFrobeniusField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ Ψ : (ℝ × ℝ) × E → E) (q : (ℝ × ℝ) × E) : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Φ q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Ψ q)

@[simp] private lemma twoDimFrobeniusField_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ Ψ : (ℝ × ℝ) × E → E) (q : (ℝ × ℝ) × E) (v : ℝ × ℝ) :
    twoDimFrobeniusField Φ Ψ q v = v.1 • Φ q + v.2 • Ψ q := by
  simp [twoDimFrobeniusField]

private lemma contDiffOn_twoDimFrobeniusField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {Φ Ψ : (ℝ × ℝ) × E → E} {s : Set ((ℝ × ℝ) × E)}
    (hΦ : ContDiffOn ℝ n Φ s) (hΨ : ContDiffOn ℝ n Ψ s) :
    ContDiffOn ℝ n (twoDimFrobeniusField Φ Ψ) s := by
  have h1 : ContDiffOn ℝ n (fun q ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Φ q)) s :=
    contDiffOn_const.smulRight hΦ
  have h2 : ContDiffOn ℝ n (fun q ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Ψ q)) s :=
    contDiffOn_const.smulRight hΨ
  exact h1.add h2

private lemma hasFDerivAt_iff_du_dv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ → E} {Φ Ψ : (ℝ × ℝ) × E → E} {p : ℝ × ℝ} :
    HasFDerivAt u (twoDimFrobeniusField Φ Ψ (p, u p)) p ↔
      DifferentiableAt ℝ u p ∧ du u p = Φ (p, u p) ∧ dv u p = Ψ (p, u p) := by
  constructor
  · intro hu
    have hdiff := hu.differentiableAt
    refine ⟨hdiff, ?_, ?_⟩
    · simpa [du_def] using congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (1, 0)) hu.fderiv
    · simpa [dv_def] using congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (0, 1)) hu.fderiv
  · rintro ⟨hdiff, hdu, hdv⟩
    refine hdiff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_apply_eq_du_dv, hdu, hdv, twoDimFrobeniusField_apply]

private lemma isFrobeniusIntegrableAt_twoDim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ Ψ : (ℝ × ℝ) × E → E} {q : (ℝ × ℝ) × E}
    (hΦ : DifferentiableAt ℝ Φ q) (hΨ : DifferentiableAt ℝ Ψ q)
    (hsym : fderiv ℝ Ψ q ((1, 0), Φ q) = fderiv ℝ Φ q ((0, 1), Ψ q)) :
    TauCeti.IsFrobeniusIntegrableAt (twoDimFrobeniusField Φ Ψ) q := by
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro v w
  have hf : HasFDerivAt (twoDimFrobeniusField Φ Ψ)
      (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
        (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L fderiv ℝ Φ q +
      ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
        (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L fderiv ℝ Ψ q) q :=
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.comp q hΦ.hasFDerivAt).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp q hΨ.hasFDerivAt))
  have eval : ∀ a b : ℝ × ℝ,
      fderiv ℝ (twoDimFrobeniusField Φ Ψ) q (a, twoDimFrobeniusField Φ Ψ q a) b =
        b.1 • fderiv ℝ Φ q (a, a.1 • Φ q + a.2 • Ψ q) +
        b.2 • fderiv ℝ Ψ q (a, a.1 • Φ q + a.2 • Ψ q) := fun a b ↦ by
    rw [hf.fderiv]
    simp [twoDimFrobeniusField_apply]
  rw [eval v w, eval w v]
  have hv_split : (v, v.1 • Φ q + v.2 • Ψ q) =
      v.1 • ((1, 0), Φ q) + v.2 • ((0, 1), Ψ q) := by
    ext <;> simp [Prod.smul_mk]
  have hw_split : (w, w.1 • Φ q + w.2 • Ψ q) =
      w.1 • ((1, 0), Φ q) + w.2 • ((0, 1), Ψ q) := by
    ext <;> simp [Prod.smul_mk]
  rw [hv_split, hw_split]
  simp only [map_add, map_smul, smul_add, smul_smul]
  rw [hsym]
  module

/-- Local existence of a smooth solution to `W_u = A W, W_v = B W` on an open ball around `p₀`. -/
theorem exists_smooth_frame_pde {D : Set (ℝ × ℝ)} (hD : IsOpen D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {A B : ℝ × ℝ → Mat4} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A D)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B D)
    (hcomp : ∀ p ∈ D, IsMatrixPDECompatible A B p) (W₀ : Frame4) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ W : ℝ × ℝ → Frame4,
        ContDiffOn ℝ (⊤ : ℕ∞) W (Metric.ball p₀ r) ∧
        W p₀ = W₀ ∧
        ∀ p ∈ Metric.ball p₀ r,
          du W p = frameAction (A p) (W p) ∧ dv W p = frameAction (B p) (W p) := by
  let Φ : (ℝ × ℝ) × Frame4 → Frame4 := fun q ↦ frameAction (A q.1) q.2
  let Ψ : (ℝ × ℝ) × Frame4 → Frame4 := fun q ↦ frameAction (B q.1) q.2
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ (D ×ˢ univ) := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun k ↦ ?_
    simp only [Φ, frameAction_apply]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hAij : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × Frame4 ↦ A q.1 i j) (D ×ˢ univ) :=
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp hA) i)) j).comp contDiffOn_fst
        (fun _ hq ↦ hq.1)
    have hWjk : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × Frame4 ↦ q.2 j k) (D ×ˢ univ) :=
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp contDiffOn_snd) j)) k)
    exact hAij.mul hWjk
  have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (D ×ˢ univ) := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun k ↦ ?_
    simp only [Ψ, frameAction_apply]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hBij : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × Frame4 ↦ B q.1 i j) (D ×ˢ univ) :=
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp hB) i)) j).comp contDiffOn_fst
        (fun _ hq ↦ hq.1)
    have hWjk : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × Frame4 ↦ q.2 j k) (D ×ˢ univ) :=
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp contDiffOn_snd) j)) k)
    exact hBij.mul hWjk
  have hF_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (twoDimFrobeniusField Φ Ψ) (D ×ˢ univ) :=
    contDiffOn_twoDimFrobeniusField hΦ_smooth hΨ_smooth
  have hS_nhds : (D ×ˢ (univ : Set Frame4)) ∈ 𝓝 (p₀, W₀) :=
    (hD.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ W₀⟩
  have hint : ∀ᶠ q in 𝓝 (p₀, W₀),
      TauCeti.IsFrobeniusIntegrableAt (twoDimFrobeniusField Φ Ψ) q := by
    filter_upwards [(hD.prod isOpen_univ).eventually_mem ⟨hp₀, mem_univ W₀⟩] with q hq
    have hpD : q.1 ∈ D := hq.1
    have hΦat : DifferentiableAt ℝ Φ q :=
      (hΦ_smooth.contDiffAt ((hD.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)
    have hΨat : DifferentiableAt ℝ Ψ q :=
      (hΨ_smooth.contDiffAt ((hD.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)
    refine isFrobeniusIntegrableAt_twoDim hΦat hΨat ?_
    ext i k
    have hAat : DifferentiableAt ℝ (fun p ↦ A p i) q.1 :=
      ((contDiffOn_pi.mp hA i).contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)
    have hBat : DifferentiableAt ℝ (fun p ↦ B p i) q.1 :=
      ((contDiffOn_pi.mp hB i).contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)
    have hAat' := differentiableAt_pi.mp hAat
    have hBat' := differentiableAt_pi.mp hBat
    have hΦik : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ Φ x i k)
        (∑ j : Fin 4, (q.2 j k • (fderiv ℝ (fun p ↦ A p i j) q.1).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Frame4) +
          A q.1 i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Frame4))) q := by
      simp only [Φ, frameAction_apply]
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have h1 : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ A x.1 i j)
          ((fderiv ℝ (fun p ↦ A p i j) q.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Frame4)) q :=
        (hAat' j).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := Frame4))
      have h2 : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ x.2 j k)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Frame4)) q := by
        have hpj : HasFDerivAt (fun W : Frame4 ↦ W j)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j) q.2 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j).hasFDerivAt
        have hpk : HasFDerivAt (fun v : R41 ↦ v k)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k) (q.2 j) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt
        exact (hpk.comp q.2 hpj).comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := Frame4))
      convert h1.mul h2 using 1
      exact add_comm _ _
    have hΨik : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ Ψ x i k)
        (∑ j : Fin 4, (q.2 j k • (fderiv ℝ (fun p ↦ B p i j) q.1).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Frame4) +
          B q.1 i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Frame4))) q := by
      simp only [Ψ, frameAction_apply]
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have h1 : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ B x.1 i j)
          ((fderiv ℝ (fun p ↦ B p i j) q.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Frame4)) q :=
        (hBat' j).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := Frame4))
      have h2 : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ x.2 j k)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Frame4)) q := by
        have hpj : HasFDerivAt (fun W : Frame4 ↦ W j)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j) q.2 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) j).hasFDerivAt
        have hpk : HasFDerivAt (fun v : R41 ↦ v k)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k) (q.2 j) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt
        exact (hpk.comp q.2 hpj).comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := Frame4))
      convert h1.mul h2 using 1
      exact add_comm _ _
    have hL : fderiv ℝ Ψ q ((1, 0), Φ q) i k =
        ∑ j : Fin 4, (du (fun p ↦ B p i j) q.1 * q.2 j k +
          B q.1 i j * (∑ m : Fin 4, A q.1 j m * q.2 m k)) := by
      have hp1 : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ Ψ x i k)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) i)).comp
            (fderiv ℝ Ψ q)) q :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
          (Ψ q) (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 4 ↦ R41) i).hasFDerivAt).comp q hΨat.hasFDerivAt
      have heq := congrArg (fun L : (ℝ × ℝ) × Frame4 →L[ℝ] ℝ ↦ L ((1, 0), Φ q))
        (hp1.unique hΨik)
      simpa [du_def, Φ, frameAction_apply, smul_eq_mul, mul_comm] using heq
    have hR : fderiv ℝ Φ q ((0, 1), Ψ q) i k =
        ∑ j : Fin 4, (dv (fun p ↦ A p i j) q.1 * q.2 j k +
          A q.1 i j * (∑ m : Fin 4, B q.1 j m * q.2 m k)) := by
      have hp1 : HasFDerivAt (fun x : (ℝ × ℝ) × Frame4 ↦ Φ x i k)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ R41) i)).comp
            (fderiv ℝ Φ q)) q :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
          (Φ q) (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 4 ↦ R41) i).hasFDerivAt).comp q hΦat.hasFDerivAt
      have heq := congrArg (fun L : (ℝ × ℝ) × Frame4 →L[ℝ] ℝ ↦ L ((0, 1), Ψ q))
        (hp1.unique hΦik)
      simpa [dv_def, Ψ, frameAction_apply, smul_eq_mul, mul_comm] using heq
    rw [hL, hR]
    have hswapA : ∑ j : Fin 4, A q.1 i j * ∑ m : Fin 4, B q.1 j m * q.2 m k =
        ∑ m : Fin 4, (∑ j : Fin 4, A q.1 i j * B q.1 j m) * q.2 m k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hswapB : ∑ j : Fin 4, B q.1 i j * ∑ m : Fin 4, A q.1 j m * q.2 m k =
        ∑ m : Fin 4, (∑ j : Fin 4, B q.1 i j * A q.1 j m) * q.2 m k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswapA, hswapB]
    have hc : ∀ m : Fin 4,
        du (fun p ↦ B p i m) q.1 * q.2 m k +
          (∑ j : Fin 4, B q.1 i j * A q.1 j m) * q.2 m k =
        dv (fun p ↦ A p i m) q.1 * q.2 m k +
          (∑ j : Fin 4, A q.1 i j * B q.1 j m) * q.2 m k := fun m ↦ by
      have hcm := hcomp q.1 hpD i m
      simp only [Finset.sum_sub_distrib] at hcm
      linear_combination -q.2 m k * hcm
    simp only [Finset.sum_add_distrib] at *
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ hc m
  obtain ⟨u, U, hU, hp₀U, husmooth, hu₀, -, husol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt hF_smooth hS_nhds hint
  let W : ℝ × ℝ → Frame4 := fun p ↦ u (p, W₀)
  have hVopen : IsOpen (D ∩ (fun p : ℝ × ℝ ↦ (p, W₀)) ⁻¹' U) :=
    hD.inter (hU.preimage (continuous_id.prodMk continuous_const))
  have hp₀V : p₀ ∈ D ∩ (fun p : ℝ × ℝ ↦ (p, W₀)) ⁻¹' U := ⟨hp₀, hp₀U⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVopen p₀ hp₀V
  refine ⟨r, hr, fun p hp ↦ (hrV hp).1, W, ?_, hu₀, fun p hp ↦ ?_⟩
  · exact husmooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp ↦ (hrV hp).2
  · exact (hasFDerivAt_iff_du_dv.mp (husol (p, W₀) (hrV hp).2)).2

private lemma continuousOn_sum4 {f : ℝ → Fin 4 → ℝ} {s : Set ℝ}
    (hf : ∀ i : Fin 4, ContinuousOn (fun t ↦ f t i) s) :
    ContinuousOn (fun t ↦ ∑ i : Fin 4, f t i) s := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma continuousOn_matAbsSum {M : ℝ → Mat4} {s : Set ℝ}
    (hM : ContinuousOn M s) :
    ContinuousOn (fun t ↦ ∑ i : Fin 4, ∑ j : Fin 4, |M t i j|) s := by
  refine continuousOn_sum4 fun i ↦ continuousOn_sum4 fun j ↦ ?_
  exact (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hM).abs

private lemma norm_frameAction_le (M : Mat4) (V : Frame4) :
    ‖frameAction M V‖ ≤ (∑ i : Fin 4, ∑ j : Fin 4, |M i j|) * ‖V‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)) (norm_nonneg V))]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i' _ ↦
    Finset.sum_nonneg fun j' _ ↦ abs_nonneg (M i' j')) (norm_nonneg V))]
  intro k
  rw [frameAction_apply, Real.norm_eq_abs]
  have h1 : |∑ j : Fin 4, M i j * V j k| ≤ ∑ j : Fin 4, |M i j * V j k| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ j : Fin 4, |M i j * V j k| ≤ ∑ j : Fin 4, |M i j| * ‖V‖ := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (V j) k).trans (norm_le_pi_norm V j))
      (abs_nonneg (M i j))
  have h3 : ∑ j : Fin 4, |M i j| ≤ ∑ i' : Fin 4, ∑ j : Fin 4, |M i' j| :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i' j))
      (Finset.mem_univ i)
  calc |∑ j : Fin 4, M i j * V j k| ≤ ∑ j : Fin 4, |M i j| * ‖V‖ := h1.trans h2
    _ = (∑ j : Fin 4, |M i j|) * ‖V‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin 4, ∑ j : Fin 4, |M i' j|) * ‖V‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg V)

private lemma linear_frame_ode_zero_on_ball {A B : ℝ × ℝ → Mat4} {p₀ : ℝ × ℝ} {r : ℝ}
    (hA : ContinuousOn A (Metric.ball p₀ r)) (hB : ContinuousOn B (Metric.ball p₀ r))
    {V : ℝ × ℝ → Frame4} (hV : ContDiffOn ℝ 1 V (Metric.ball p₀ r))
    (hV0 : V p₀ = 0)
    (hVpde : ∀ p ∈ Metric.ball p₀ r,
      du V p = frameAction (A p) (V p) ∧ dv V p = frameAction (B p) (V p)) :
    ∀ p ∈ Metric.ball p₀ r, V p = 0 := by
  intro p hp
  have hr : 0 < r := Metric.pos_of_mem_ball hp
  let γ : ℝ → ℝ × ℝ := fun t ↦ p₀ + t • (p - p₀)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball p₀ r := fun t ht ↦
    (convex_ball p₀ r).add_smul_sub_mem (Metric.mem_ball_self hr) hp ht
  let φ : ℝ → ℝ := fun t ↦
    |p.1 - p₀.1| * (∑ i : Fin 4, ∑ j : Fin 4, |A (γ t) i j|) +
      |p.2 - p₀.2| * (∑ i : Fin 4, ∑ j : Fin 4, |B (γ t) i j|)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_matAbsSum (hA.comp hγ_cont.continuousOn hseg))).add
      (continuousOn_const.mul (continuousOn_matAbsSum (hB.comp hγ_cont.continuousOn hseg)))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  let y : ℝ → Frame4 := fun t ↦ V (γ t)
  let y' : ℝ → Frame4 := fun t ↦
    (p.1 - p₀.1) • frameAction (A (γ t)) (y t) + (p.2 - p₀.2) • frameAction (B (γ t)) (y t)
  have hy_cont : ContinuousOn y (Icc 0 1) := hV.continuousOn.comp hγ_cont.continuousOn hseg
  have hy_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t ht
    have hmem : γ t ∈ Metric.ball p₀ r := hseg t (Ico_subset_Icc_self ht)
    have hVt : DifferentiableAt ℝ V (γ t) :=
      ((hV.differentiableOn one_ne_zero) (γ t) hmem).differentiableAt
        (Metric.isOpen_ball.mem_nhds hmem)
    have hγt : HasDerivAt γ (p - p₀) t := by
      convert ((hasDerivAt_id t).smul_const (p - p₀)).const_add p₀ using 1
      · ext <;> simp [γ]
      · simp
    have hcomp := hVt.hasFDerivAt.comp_hasDerivAt t hγt
    rw [fderiv_apply_eq_du_dv, (hVpde (γ t) hmem).1, (hVpde (γ t) hmem).2] at hcomp
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖y' t‖ ≤ K * ‖y t‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hφK : φ t ≤ K := (le_abs_self (φ t)).trans (by simpa [Real.norm_eq_abs] using hK t ht')
    have h1 : ‖y' t‖ ≤ |p.1 - p₀.1| * ‖frameAction (A (γ t)) (y t)‖ +
        |p.2 - p₀.2| * ‖frameAction (B (γ t)) (y t)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_eq_abs]
    have h2 : |p.1 - p₀.1| * ‖frameAction (A (γ t)) (y t)‖ +
        |p.2 - p₀.2| * ‖frameAction (B (γ t)) (y t)‖ ≤ φ t * ‖y t‖ := by
      have hA_le := norm_frameAction_le (A (γ t)) (y t)
      have hB_le := norm_frameAction_le (B (γ t)) (y t)
      have ha : |p.1 - p₀.1| * ‖frameAction (A (γ t)) (y t)‖ ≤
          |p.1 - p₀.1| * ((∑ i : Fin 4, ∑ j : Fin 4, |A (γ t) i j|) * ‖y t‖) :=
        mul_le_mul_of_nonneg_left hA_le (abs_nonneg _)
      have hb : |p.2 - p₀.2| * ‖frameAction (B (γ t)) (y t)‖ ≤
          |p.2 - p₀.2| * ((∑ i : Fin 4, ∑ j : Fin 4, |B (γ t) i j|) * ‖y t‖) :=
        mul_le_mul_of_nonneg_left hB_le (abs_nonneg _)
      have heq : φ t * ‖y t‖ =
          |p.1 - p₀.1| * ((∑ i : Fin 4, ∑ j : Fin 4, |A (γ t) i j|) * ‖y t‖) +
          |p.2 - p₀.2| * ((∑ i : Fin 4, ∑ j : Fin 4, |B (γ t) i j|) * ‖y t‖) := by
        simp only [φ]; ring
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hφK (norm_nonneg (y t)))
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hy_cont hy_deriv
    (by simp [y, γ, hV0]) hbound 1 (right_mem_Icc.mpr zero_le_one)
  simpa [y, γ] using hzero

/-- Uniqueness of solutions to `W_u = A W, W_v = B W` on an open ball. -/
theorem frame_pde_unique_on_ball {A B : ℝ × ℝ → Mat4} {p₀ : ℝ × ℝ} {r : ℝ}
    (hA : ContinuousOn A (Metric.ball p₀ r)) (hB : ContinuousOn B (Metric.ball p₀ r))
    {W₁ W₂ : ℝ × ℝ → Frame4}
    (hW₁ : ContDiffOn ℝ 1 W₁ (Metric.ball p₀ r))
    (hW₂ : ContDiffOn ℝ 1 W₂ (Metric.ball p₀ r))
    (h0 : W₁ p₀ = W₂ p₀)
    (h1pde : ∀ p ∈ Metric.ball p₀ r,
      du W₁ p = frameAction (A p) (W₁ p) ∧ dv W₁ p = frameAction (B p) (W₁ p))
    (h2pde : ∀ p ∈ Metric.ball p₀ r,
      du W₂ p = frameAction (A p) (W₂ p) ∧ dv W₂ p = frameAction (B p) (W₂ p)) :
    ∀ p ∈ Metric.ball p₀ r, W₁ p = W₂ p := by
  have hsub := linear_frame_ode_zero_on_ball hA hB (hW₁.sub hW₂) (sub_eq_zero.mpr h0)
    (fun p hp ↦ by
      have hp1 : DifferentiableAt ℝ W₁ p :=
        ((hW₁.differentiableOn one_ne_zero) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
      have hp2 : DifferentiableAt ℝ W₂ p :=
        ((hW₂.differentiableOn one_ne_zero) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
      constructor
      · rw [du_sub hp1 hp2, (h1pde p hp).1, (h2pde p hp).1]
        ext i k; simp [frameAction_apply, mul_sub, Finset.sum_sub_distrib]
      · rw [dv_sub hp1 hp2, (h1pde p hp).2, (h2pde p hp).2]
        ext i k; simp [frameAction_apply, mul_sub, Finset.sum_sub_distrib])
  intro p hp
  exact sub_eq_zero.mp (hsub p hp)

private def targetGram (a b : Fin 4) : ℝ :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then -1
  else if (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then 1
  else 0

private lemma isMinkowskiGeomFrame_iff_gram (W : Frame4) :
    IsMinkowskiGeomFrame (W 0) (W 1) (W 2) (W 3) ↔
      ∀ a b : Fin 4, minkowskiInner (W a) (W b) = targetGram a b := by
  rw [isMinkowskiGeomFrame_iff]
  constructor
  · rintro ⟨h00, h01, h11, h22, h33, h23, h02, h03, h12, h13⟩ a b
    have h10 : minkowskiInner (W 1) (W 0) = -1 := (minkowskiInner_comm _ _).trans h01
    have h32 : minkowskiInner (W 3) (W 2) = 0 := (minkowskiInner_comm _ _).trans h23
    have h20 : minkowskiInner (W 2) (W 0) = 0 := (minkowskiInner_comm _ _).trans h02
    have h30 : minkowskiInner (W 3) (W 0) = 0 := (minkowskiInner_comm _ _).trans h03
    have h21 : minkowskiInner (W 2) (W 1) = 0 := (minkowskiInner_comm _ _).trans h12
    have h31 : minkowskiInner (W 3) (W 1) = 0 := (minkowskiInner_comm _ _).trans h13
    fin_cases a <;> fin_cases b <;> dsimp [targetGram] <;>
      first | exact h00 | exact h01 | exact h10 | exact h11 | exact h22 | exact h33 |
        exact h23 | exact h32 | exact h02 | exact h20 | exact h03 | exact h30 |
        exact h12 | exact h21 | exact h13 | exact h31
  · intro h
    exact ⟨h 0 0, h 0 1, h 1 1, h 2 2, h 3 3, h 2 3, h 0 2, h 0 3, h 1 2, h 1 3⟩

private lemma generator_gram_compat {M : Mat4} (hM : IsGeomFrameGenerator M) (a b : Fin 4) :
    ∑ c : Fin 4, (M a c * targetGram c b + M b c * targetGram a c) = 0 := by
  rcases hM with ⟨⟨h01, h10, h00⟩, ⟨h02, h03⟩, ⟨h12, h13⟩, ⟨h22, h33, h23⟩⟩
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, targetGram] <;>
    linarith

/-- Preservation of the geometric pseudo-orthonormal frame property `IsMinkowskiGeomFrame` along
solutions of `W_u = A W, W_v = B W` on an open ball when `A, B` are skew-adjoint generators. -/
theorem isMinkowskiGeomFrame_of_frame_pde {A B : ℝ × ℝ → Mat4} {p₀ : ℝ × ℝ} {r : ℝ}
    (hA : ContinuousOn A (Metric.ball p₀ r)) (hB : ContinuousOn B (Metric.ball p₀ r))
    {W : ℝ × ℝ → Frame4} (hW : ContDiffOn ℝ 1 W (Metric.ball p₀ r))
    (hW0 : IsMinkowskiGeomFrame (W p₀ 0) (W p₀ 1) (W p₀ 2) (W p₀ 3))
    (hWpde : ∀ p ∈ Metric.ball p₀ r,
      du W p = frameAction (A p) (W p) ∧ dv W p = frameAction (B p) (W p))
    (hAgen : ∀ p ∈ Metric.ball p₀ r, IsGeomFrameGenerator (A p))
    (hBgen : ∀ p ∈ Metric.ball p₀ r, IsGeomFrameGenerator (B p)) :
    ∀ p ∈ Metric.ball p₀ r, IsMinkowskiGeomFrame (W p 0) (W p 1) (W p 2) (W p 3) := by
  let V : ℝ × ℝ → Frame4 := fun p a b ↦ minkowskiInner (W p a) (W p b) - targetGram a b
  have hV_smooth : ContDiffOn ℝ 1 V (Metric.ball p₀ r) := by
    refine contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr fun b ↦ ?_
    have hWa : ContDiffOn ℝ 1 (fun p ↦ W p a) (Metric.ball p₀ r) := (contDiffOn_pi.mp hW) a
    have hWb : ContDiffOn ℝ 1 (fun p ↦ W p b) (Metric.ball p₀ r) := (contDiffOn_pi.mp hW) b
    simp only [V, minkowskiInner_apply]
    exact ((((((contDiffOn_pi.mp hWa 0).mul (contDiffOn_pi.mp hWb 0)).add
      ((contDiffOn_pi.mp hWa 1).mul (contDiffOn_pi.mp hWb 1))).add
      ((contDiffOn_pi.mp hWa 2).mul (contDiffOn_pi.mp hWb 2))).sub
      ((contDiffOn_pi.mp hWa 3).mul (contDiffOn_pi.mp hWb 3))).sub contDiffOn_const)
  intro p hp
  have hr : 0 < r := Metric.pos_of_mem_ball hp
  let γ : ℝ → ℝ × ℝ := fun t ↦ p₀ + t • (p - p₀)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball p₀ r := fun t ht ↦
    (convex_ball p₀ r).add_smul_sub_mem (Metric.mem_ball_self hr) hp ht
  have hV_deriv : ∀ q ∈ Metric.ball p₀ r, ∀ a b : Fin 4,
      du V q a b = ∑ c : Fin 4, (A q a c * V q c b + A q b c * V q a c) ∧
      dv V q a b = ∑ c : Fin 4, (B q a c * V q c b + B q b c * V q a c) := by
    intro q hq a b
    have hWq : DifferentiableAt ℝ W q :=
      ((hW.differentiableOn one_ne_zero) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
    have hWqa : DifferentiableAt ℝ (fun x ↦ W x a) q := (differentiableAt_pi.mp hWq) a
    have hWqb : DifferentiableAt ℝ (fun x ↦ W x b) q := (differentiableAt_pi.mp hWq) b
    have hWqa' := differentiableAt_pi.mp hWqa
    have hWqb' := differentiableAt_pi.mp hWqb
    have hWqa_sub : DifferentiableAt ℝ (fun x ↦ minkowskiInner (W x a) (W x b)) q := by
      simp only [minkowskiInner_apply]
      exact (((((hWqa' 0).mul (hWqb' 0)).add ((hWqa' 1).mul (hWqb' 1))).add
        ((hWqa' 2).mul (hWqb' 2))).sub ((hWqa' 3).mul (hWqb' 3)))
    have hduW : ∀ x, du (fun y ↦ W y x) q = frameAction (A q) (W q) x := fun x ↦ by
      have h1 : HasDerivAt (fun s ↦ W (s, q.2) x) (du W q x) q.1 :=
        (hasDerivAt_pi.mp (hasDerivAt_du hWq)) x
      have h2 : du (fun y ↦ W y x) q = du W q x :=
        (du_eq_deriv ((differentiableAt_pi.mp hWq) x)).trans h1.deriv
      rw [h2, (hWpde q hq).1]
    have hdvW : ∀ x, dv (fun y ↦ W y x) q = frameAction (B q) (W q) x := fun x ↦ by
      have h1 : HasDerivAt (fun t ↦ W (q.1, t) x) (dv W q x) q.2 :=
        (hasDerivAt_pi.mp (hasDerivAt_dv hWq)) x
      have h2 : dv (fun y ↦ W y x) q = dv W q x :=
        (dv_eq_deriv ((differentiableAt_pi.mp hWq) x)).trans h1.deriv
      rw [h2, (hWpde q hq).2]
    have hVq : DifferentiableAt ℝ V q :=
      ((hV_smooth.differentiableOn one_ne_zero) q hq).differentiableAt
        (Metric.isOpen_ball.mem_nhds hq)
    constructor
    · have hdu_ab : du (fun x ↦ V x a b) q = du V q a b := by
        have h1 : HasDerivAt (fun s ↦ V (s, q.2) a b) (du V q a b) q.1 :=
          (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_du hVq)) a)) b
        exact (du_eq_deriv ((differentiableAt_pi.mp ((differentiableAt_pi.mp hVq) a)) b)).trans
          h1.deriv
      rw [← hdu_ab]
      dsimp only [V]
      rw [du_sub hWqa_sub (differentiableAt_const _), du_const, sub_zero,
        du_minkowskiInner hWqa hWqb, hduW a, hduW b]
      simp only [frameAction_def, minkowskiInner_sum_left, minkowskiInner_sum_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, ← Finset.sum_add_distrib]
      have hcompat := generator_gram_compat (hAgen q hq) a b
      have hsum : ∑ c : Fin 4, (A q a c * (minkowskiInner (W q c) (W q b) - targetGram c b) +
          A q b c * (minkowskiInner (W q a) (W q c) - targetGram a c)) =
          ∑ c : Fin 4, (A q a c * minkowskiInner (W q c) (W q b) +
          A q b c * minkowskiInner (W q a) (W q c)) -
          ∑ c : Fin 4, (A q a c * targetGram c b + A q b c * targetGram a c) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hsum, hcompat, sub_zero]
    · have hdv_ab : dv (fun x ↦ V x a b) q = dv V q a b := by
        have h1 : HasDerivAt (fun t ↦ V (q.1, t) a b) (dv V q a b) q.2 :=
          (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_dv hVq)) a)) b
        exact (dv_eq_deriv ((differentiableAt_pi.mp ((differentiableAt_pi.mp hVq) a)) b)).trans
          h1.deriv
      rw [← hdv_ab]
      dsimp only [V]
      rw [dv_sub hWqa_sub (differentiableAt_const _), dv_const, sub_zero,
        dv_minkowskiInner hWqa hWqb, hdvW a, hdvW b]
      simp only [frameAction_def, minkowskiInner_sum_left, minkowskiInner_sum_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, ← Finset.sum_add_distrib]
      have hcompat := generator_gram_compat (hBgen q hq) a b
      have hsum : ∑ c : Fin 4, (B q a c * (minkowskiInner (W q c) (W q b) - targetGram c b) +
          B q b c * (minkowskiInner (W q a) (W q c) - targetGram a c)) =
          ∑ c : Fin 4, (B q a c * minkowskiInner (W q c) (W q b) +
          B q b c * minkowskiInner (W q a) (W q c)) -
          ∑ c : Fin 4, (B q a c * targetGram c b + B q b c * targetGram a c) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hsum, hcompat, sub_zero]
  let φ : ℝ → ℝ := fun t ↦
    2 * |p.1 - p₀.1| * (∑ i : Fin 4, ∑ j : Fin 4, |A (γ t) i j|) +
      2 * |p.2 - p₀.2| * (∑ i : Fin 4, ∑ j : Fin 4, |B (γ t) i j|)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_matAbsSum (hA.comp hγ_cont.continuousOn hseg))).add
      (continuousOn_const.mul (continuousOn_matAbsSum (hB.comp hγ_cont.continuousOn hseg)))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  let y : ℝ → Frame4 := fun t ↦ V (γ t)
  let y' : ℝ → Frame4 := fun t a b ↦
    (p.1 - p₀.1) * (∑ c : Fin 4, (A (γ t) a c * y t c b + A (γ t) b c * y t a c)) +
    (p.2 - p₀.2) * (∑ c : Fin 4, (B (γ t) a c * y t c b + B (γ t) b c * y t a c))
  have hy_cont : ContinuousOn y (Icc 0 1) := hV_smooth.continuousOn.comp hγ_cont.continuousOn hseg
  have hy_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t ht
    have hmem : γ t ∈ Metric.ball p₀ r := hseg t (Ico_subset_Icc_self ht)
    have hVt : DifferentiableAt ℝ V (γ t) :=
      ((hV_smooth.differentiableOn one_ne_zero) (γ t) hmem).differentiableAt
        (Metric.isOpen_ball.mem_nhds hmem)
    have hγt : HasDerivAt γ (p - p₀) t := by
      convert ((hasDerivAt_id t).smul_const (p - p₀)).const_add p₀ using 1
      · ext <;> simp [γ]
      · simp
    have hcomp := hVt.hasFDerivAt.comp_hasDerivAt t hγt
    have heq : fderiv ℝ V (γ t) (p - p₀) = y' t := by
      ext a b
      rw [fderiv_apply_eq_du_dv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (hV_deriv (γ t) hmem a b).1, (hV_deriv (γ t) hmem a b).2, y', y]
      rfl
    rw [heq] at hcomp
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖y' t‖ ≤ K * ‖y t‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hφK : φ t ≤ K := (le_abs_self (φ t)).trans (by simpa [Real.norm_eq_abs] using hK t ht')
    have hrow : ∀ (M : Mat4) (a b : Fin 4),
        |∑ c : Fin 4, (M a c * y t c b + M b c * y t a c)| ≤
          2 * (∑ i : Fin 4, ∑ j : Fin 4, |M i j|) * ‖y t‖ := fun M a b ↦ by
      have h1 : |∑ c : Fin 4, (M a c * y t c b + M b c * y t a c)| ≤
          ∑ c : Fin 4, |M a c * y t c b + M b c * y t a c| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ c : Fin 4, |M a c * y t c b + M b c * y t a c| ≤
          ∑ c : Fin 4, (|M a c| * ‖y t‖ + |M b c| * ‖y t‖) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, ← Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (y t c) b).trans
            (norm_le_pi_norm (y t) c)) (abs_nonneg (M a c))
        · exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (y t a) c).trans
            (norm_le_pi_norm (y t) a)) (abs_nonneg (M b c))
      have h3a : ∑ c : Fin 4, |M a c| ≤ ∑ i : Fin 4, ∑ j : Fin 4, |M i j| :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j))
          (Finset.mem_univ a)
      have h3b : ∑ c : Fin 4, |M b c| ≤ ∑ i : Fin 4, ∑ j : Fin 4, |M i j| :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j))
          (Finset.mem_univ b)
      have hsum_eq : ∑ c : Fin 4, (|M a c| * ‖y t‖ + |M b c| * ‖y t‖) =
          (∑ c : Fin 4, |M a c| + ∑ c : Fin 4, |M b c|) * ‖y t‖ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_mul]
      calc |∑ c : Fin 4, (M a c * y t c b + M b c * y t a c)|
          ≤ ∑ c : Fin 4, (|M a c| * ‖y t‖ + |M b c| * ‖y t‖) := h1.trans h2
        _ = (∑ c : Fin 4, |M a c| + ∑ c : Fin 4, |M b c|) * ‖y t‖ := hsum_eq
        _ ≤ (2 * ∑ i : Fin 4, ∑ j : Fin 4, |M i j|) * ‖y t‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (y t))
        _ = 2 * (∑ i : Fin 4, ∑ j : Fin 4, |M i j|) * ‖y t‖ := by ring
    have hyt : ‖y' t‖ ≤ φ t * ‖y t‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg (y t)))]
      intro a
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg (y t)))]
      intro b
      rw [Real.norm_eq_abs]
      have ha1 := mul_le_mul_of_nonneg_left (hrow (A (γ t)) a b) (abs_nonneg (p.1 - p₀.1))
      have ha2 := mul_le_mul_of_nonneg_left (hrow (B (γ t)) a b) (abs_nonneg (p.2 - p₀.2))
      have habs : |y' t a b| ≤ |p.1 - p₀.1| * |∑ c : Fin 4, (A (γ t) a c * y t c b +
          A (γ t) b c * y t a c)| + |p.2 - p₀.2| * |∑ c : Fin 4, (B (γ t) a c * y t c b +
          B (γ t) b c * y t a c)| := by
        simpa [y', abs_mul] using abs_add_le
          ((p.1 - p₀.1) * ∑ c : Fin 4,
            (A (γ t) a c * y t c b + A (γ t) b c * y t a c))
          ((p.2 - p₀.2) * ∑ c : Fin 4,
            (B (γ t) a c * y t c b + B (γ t) b c * y t a c))
      have heq : φ t * ‖y t‖ =
          |p.1 - p₀.1| * (2 * (∑ i : Fin 4, ∑ j : Fin 4, |A (γ t) i j|) * ‖y t‖) +
          |p.2 - p₀.2| * (2 * (∑ i : Fin 4, ∑ j : Fin 4, |B (γ t) i j|) * ‖y t‖) := by
        simp only [φ]; ring
      linarith
    exact hyt.trans (mul_le_mul_of_nonneg_right hφK (norm_nonneg (y t)))
  have hV0' : y 0 = 0 := by
    ext a b
    have hg0 := (isMinkowskiGeomFrame_iff_gram (W p₀)).mp hW0 a b
    dsimp [y, γ, V]
    rw [zero_smul, add_zero, hg0, sub_self]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hy_cont hy_deriv
    hV0' hbound 1 (right_mem_Icc.mpr zero_le_one)
  rw [isMinkowskiGeomFrame_iff_gram]
  intro a b
  have hab : V p a b = 0 := by
    have := congr_fun (congr_fun hzero a) b
    simpa [y, γ] using this
  exact sub_eq_zero.mp hab

/-- Local existence of a smooth solution to `z_u = P, z_v = Q` when `∂_v P = ∂_u Q`. -/
theorem exists_smooth_closed_one_form {D : Set (ℝ × ℝ)} (hD : IsOpen D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {P Q : ℝ × ℝ → R41} (hP : ContDiffOn ℝ (⊤ : ℕ∞) P D)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q D)
    (hclosed : ∀ p ∈ D, IsClosedOneFormAt P Q p) (z₀ : R41) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ z : ℝ × ℝ → R41,
        ContDiffOn ℝ (⊤ : ℕ∞) z (Metric.ball p₀ r) ∧
        z p₀ = z₀ ∧
        ∀ p ∈ Metric.ball p₀ r, du z p = P p ∧ dv z p = Q p := by
  let Φ : (ℝ × ℝ) × R41 → R41 := fun q ↦ P q.1
  let Ψ : (ℝ × ℝ) × R41 → R41 := fun q ↦ Q q.1
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ (D ×ˢ univ) :=
    hP.comp contDiffOn_fst (fun _ hq ↦ hq.1)
  have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (D ×ˢ univ) :=
    hQ.comp contDiffOn_fst (fun _ hq ↦ hq.1)
  have hF_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (twoDimFrobeniusField Φ Ψ) (D ×ˢ univ) :=
    contDiffOn_twoDimFrobeniusField hΦ_smooth hΨ_smooth
  have hS_nhds : (D ×ˢ (univ : Set R41)) ∈ 𝓝 (p₀, z₀) :=
    (hD.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ z₀⟩
  have hint : ∀ᶠ q in 𝓝 (p₀, z₀),
      TauCeti.IsFrobeniusIntegrableAt (twoDimFrobeniusField Φ Ψ) q := by
    filter_upwards [(hD.prod isOpen_univ).eventually_mem ⟨hp₀, mem_univ z₀⟩] with q hq
    have hpD : q.1 ∈ D := hq.1
    have hPat : DifferentiableAt ℝ P q.1 :=
      (hP.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)
    have hQat : DifferentiableAt ℝ Q q.1 :=
      (hQ.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)
    have hΦat : DifferentiableAt ℝ Φ q :=
      (hΦ_smooth.contDiffAt ((hD.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)
    have hΨat : DifferentiableAt ℝ Ψ q :=
      (hΨ_smooth.contDiffAt ((hD.prod isOpen_univ).mem_nhds hq)).differentiableAt (by simp)
    refine isFrobeniusIntegrableAt_twoDim hΦat hΨat ?_
    have h1 : fderiv ℝ Ψ q ((1, 0), Φ q) = du Q q.1 := by
      have hc : HasFDerivAt Ψ ((fderiv ℝ Q q.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) R41)) q :=
        hQat.hasFDerivAt.comp q hasFDerivAt_fst
      simpa [du_def] using congrArg (fun L : (ℝ × ℝ) × R41 →L[ℝ] R41 ↦ L ((1, 0), Φ q)) hc.fderiv
    have h2 : fderiv ℝ Φ q ((0, 1), Ψ q) = dv P q.1 := by
      have hc : HasFDerivAt Φ ((fderiv ℝ P q.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) R41)) q :=
        hPat.hasFDerivAt.comp q hasFDerivAt_fst
      simpa [dv_def] using congrArg (fun L : (ℝ × ℝ) × R41 →L[ℝ] R41 ↦ L ((0, 1), Ψ q)) hc.fderiv
    rw [h1, h2, (hclosed q.1 hpD).symm]
  obtain ⟨u, U, hU, hp₀U, husmooth, hu₀, -, husol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt hF_smooth hS_nhds hint
  let z : ℝ × ℝ → R41 := fun p ↦ u (p, z₀)
  have hVopen : IsOpen (D ∩ (fun p : ℝ × ℝ ↦ (p, z₀)) ⁻¹' U) :=
    hD.inter (hU.preimage (continuous_id.prodMk continuous_const))
  have hp₀V : p₀ ∈ D ∩ (fun p : ℝ × ℝ ↦ (p, z₀)) ⁻¹' U := ⟨hp₀, hp₀U⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVopen p₀ hp₀V
  refine ⟨r, hr, fun p hp ↦ (hrV hp).1, z, ?_, hu₀, fun p hp ↦ ?_⟩
  · exact husmooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp ↦ (hrV hp).2
  · exact (hasFDerivAt_iff_du_dv.mp (husol (p, z₀) (hrV hp).2)).2

/-- Uniqueness of solutions to `z_u = P, z_v = Q` on an open ball with fixed `z p₀`. -/
theorem closed_one_form_unique_on_ball {P Q : ℝ × ℝ → R41} {p₀ : ℝ × ℝ} {r : ℝ}
    {z₁ z₂ : ℝ × ℝ → R41}
    (hz₁ : ContDiffOn ℝ 1 z₁ (Metric.ball p₀ r))
    (hz₂ : ContDiffOn ℝ 1 z₂ (Metric.ball p₀ r))
    (h0 : z₁ p₀ = z₂ p₀)
    (h1 : ∀ p ∈ Metric.ball p₀ r, du z₁ p = P p ∧ dv z₁ p = Q p)
    (h2 : ∀ p ∈ Metric.ball p₀ r, du z₂ p = P p ∧ dv z₂ p = Q p) :
    ∀ p ∈ Metric.ball p₀ r, z₁ p = z₂ p := by
  have hsub : DifferentiableOn ℝ (fun p ↦ z₁ p - z₂ p) (Metric.ball p₀ r) :=
    (hz₁.sub hz₂).differentiableOn one_ne_zero
  have heq := eq_const_on_ball_of_du_dv_eq_zero hsub
    (fun p hp ↦ by
      have hp1 := ((hz₁.differentiableOn one_ne_zero) p hp).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp)
      have hp2 := ((hz₂.differentiableOn one_ne_zero) p hp).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp)
      rw [du_sub hp1 hp2, (h1 p hp).1, (h2 p hp).1, sub_self])
    (fun p hp ↦ by
      have hp1 := ((hz₁.differentiableOn one_ne_zero) p hp).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp)
      have hp2 := ((hz₂.differentiableOn one_ne_zero) p hp).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp)
      rw [dv_sub hp1 hp2, (h1 p hp).2, (h2 p hp).2, sub_self])
  intro p hp
  have hp0 := heq p hp
  rw [h0, sub_self] at hp0
  exact sub_eq_zero.mp hp0

/-- Any two geometric frames in `ℝ⁴₁` are related by a unique linear Lorentz transformation. -/
theorem exists_lorentz_map_of_isMinkowskiGeomFrame {x y n₁ n₂ x' y' n₁' n₂' : R41}
    (hf : IsMinkowskiGeomFrame x y n₁ n₂) (hf' : IsMinkowskiGeomFrame x' y' n₁' n₂') :
    ∃ L : R41 →ₗ[ℝ] R41,
      PseudoEuclidean.IsLorentz31Transformation L ∧
      L x = x' ∧ L y = y' ∧ L n₁ = n₁' ∧ L n₂ = n₂' := by
  let L : R41 →ₗ[ℝ] R41 :=
    { toFun := fun w ↦
        (-minkowskiInner w y) • x' + (-minkowskiInner w x) • y' +
          (minkowskiInner w n₁) • n₁' + (minkowskiInner w n₂) • n₂'
      map_add' := fun u v ↦ by
        simp only [minkowskiInner_add_left, neg_add_rev, add_smul]
        module
      map_smul' := fun c u ↦ by
        simp only [minkowskiInner_smul_left, RingHom.id_apply, smul_add, smul_smul]
        module }
  obtain ⟨hyx, hn1x, hn2x, hn1y, hn2y, hn21⟩ := geomFrame_symm hf
  rcases hf with ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩
  obtain ⟨hyx', hn1x', hn2x', hn1y', hn2y', hn21'⟩ := geomFrame_symm hf'
  rcases hf' with ⟨hxx', hxy', hyy', hn11', hn22', hn12', hxn1', hxn2', hyn1', hyn2'⟩
  refine ⟨L, fun u v ↦ ?_, ?_, ?_, ?_, ?_⟩
  · change minkowskiInner (L u) (L v) = minkowskiInner u v
    have hu := eq_geomFrame_expansion
      ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩ u
    have hv := eq_geomFrame_expansion
      ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩ v
    conv_rhs => rw [hu, hv]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk,
      minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right,
      hxx, hxy, hyx, hyy, hn11, hn22, hn12, hn21,
      hxn1, hxn2, hyn1, hyn2, hn1x, hn2x, hn1y, hn2y,
      hxx', hxy', hyx', hyy', hn11', hn22', hn12', hn21',
      hxn1', hxn2', hyn1', hyn2', hn1x', hn2x', hn1y', hn2y']
  · change (-minkowskiInner x y) • x' + (-minkowskiInner x x) • y' +
      (minkowskiInner x n₁) • n₁' + (minkowskiInner x n₂) • n₂' = x'
    rw [hxy, hxx, hxn1, hxn2]; simp
  · change (-minkowskiInner y y) • x' + (-minkowskiInner y x) • y' +
      (minkowskiInner y n₁) • n₁' + (minkowskiInner y n₂) • n₂' = y'
    rw [hyy, hyx, hyn1, hyn2]; simp
  · change (-minkowskiInner n₁ y) • x' + (-minkowskiInner n₁ x) • y' +
      (minkowskiInner n₁ n₁) • n₁' + (minkowskiInner n₁ n₂) • n₂' = n₁'
    rw [hn1y, hn1x, hn11, hn12]; simp
  · change (-minkowskiInner n₂ y) • x' + (-minkowskiInner n₂ x) • y' +
      (minkowskiInner n₂ n₁) • n₁' + (minkowskiInner n₂ n₂) • n₂' = n₂'
    rw [hn2y, hn2x, hn21, hn22]; simp

end LinearPDEAndFrobenius

end Papers.arxiv_2403_06721
