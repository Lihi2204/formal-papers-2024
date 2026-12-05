module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Fan, Xiaoliang Li, Shuoguo Zhang,
   Xiangyu Hu, Nikolaus A. Adams, "Analysis of the particle relaxation method for generating
   uniform particle distributions in smoothed particle hydrodynamics", arXiv:2403.00623,
   https://arxiv.org/abs/2403.00623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Basic
public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Wendland

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Int.Interval

/-!
# Planar Bravais Lattices and Characteristic Volumes

This module formalizes the five two-dimensional Bravais lattice classes and their characteristic
volumes from Section 5.1 and Appendix B of
Fan, Li, Zhang, Hu, and Adams (`arXiv:2403.00623v1`):

1. **Planar Bravais lattice bases (`PlanarLatticeBasis`)**: non-degenerate two-dimensional lattice
   bases $(\mathbf{e}_1, \mathbf{e}_2)$ in $\mathbb{R}^2$, unit-cell area
   $|\det(\mathbf{e}_1, \mathbf{e}_2)|$, Cramer-type radial lower bounds on lattice vectors
   $m\mathbf{e}_1 + n\mathbf{e}_2$, compactly supported lattice kernel sums `latticeKernelSum`,
   and characteristic volumes $v_c = (\sum_{(m,n) \in \mathbb{Z}^2} W(\|m\mathbf{e}_1 +
   n\mathbf{e}_2\|))^{-1}$.
2. **Canonical unit-area Bravais lattice families**: explicit unit-area parameterizations for
   **square** (`squareLatticeBasis`), **hexagonal** (`hexagonalLatticeBasis`), **rectangular**
   (`rectangularLatticeBasis`), **centered rectangular / diamond** (`diamondLatticeBasis`), and
   **oblique / parallelogram** (`parallelogramLatticeBasis`) lattices satisfying the exact
   side-length and angle relations of Table 1.
3. **Optimal characteristic volumes and inclusion hierarchy**: variational maximization of
   $v_c$ over the rectangular (`Eq. (37)`), diamond, and parallelogram families, together with
   exact inclusion inequalities $v_{\mathrm{square}} \le v_{\mathrm{rectangle}} \le
   v_{\mathrm{parallelogram}}$ and $v_{\mathrm{hexagon}} \le v_{\mathrm{diamond}} \le
   v_{\mathrm{parallelogram}}$.

## Main declarations

* `PlanarLatticeBasis`, `PlanarLatticeBasis.point`, `PlanarLatticeBasis.unitCellArea`,
  `PlanarLatticeBasis.IsUnitArea`, `latticeKernelSum`, `latticeKernelSum_eq_sum_of_cutoff`,
  `latticeKernelSum_pos`, `characteristicVolume`, `characteristicVolume_pos`: planar lattice
  bases, cutoff-box independence, and characteristic volumes.
* `squareLatticeBasis`, `hexagonalLatticeBasis`, `rectangularLatticeBasis`,
  `diamondLatticeBasis`, `parallelogramLatticeBasis`: the five unit-area 2D Bravais lattice
  families and their geometric characterizations.
* `squareCharVol`, `hexagonalCharVol`, `optimalRectangularCharVol`, `optimalDiamondCharVol`,
  `optimalParallelogramCharVol`, `squareCharVol_le_optimalRectangularCharVol`,
  `optimalRectangularCharVol_le_optimalParallelogramCharVol`,
  `squareCharVol_le_optimalDiamondCharVol`, `hexagonalCharVol_le_optimalDiamondCharVol`,
  `optimalDiamondCharVol_le_optimalParallelogramCharVol`: optimal characteristic volumes and
  inclusion hierarchy.

## Source correspondence

`ex_article.tex` (`arXiv:2403.00623v1`, Section 5.1 & Appendix B):
* Section 5.1: `PlanarLatticeBasis`,
  `latticeKernelSum`, `characteristicVolume`, `squareLatticeBasis`, `hexagonalLatticeBasis`,
  `rectangularLatticeBasis`, `diamondLatticeBasis`, `parallelogramLatticeBasis`.
* Appendix B (`\label{validationpatt}`, Eq. (37)): `optimalRectangularCharVol`,
  `optimalDiamondCharVol`, `optimalParallelogramCharVol`, and the lattice hierarchy inequalities.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open PaperLib
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_00623

/-! ### 1. Planar Bravais lattice bases and compactly supported lattice kernel sums -/

/-- Helper constructor for points in Euclidean $\mathbb{R}^2$. -/
noncomputable def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
theorem mkVec2_zero (x y : ℝ) : mkVec2 x y 0 = x :=
  rfl

@[simp]
theorem mkVec2_one (x y : ℝ) : mkVec2 x y 1 = y :=
  rfl

theorem norm_sq_mkVec2 (x y : ℝ) : ‖mkVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem inner_mkVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkVec2 x₁ y₁, mkVec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, mul_comm]

/-- A non-degenerate two-dimensional Bravais lattice basis $(\mathbf{e}_1, \mathbf{e}_2)$ in
$\mathbb{R}^2$. -/
@[ext]
structure PlanarLatticeBasis where
  /-- First primitive lattice vector $\mathbf{e}_1 \in \mathbb{R}^2$. -/
  e₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second primitive lattice vector $\mathbf{e}_2 \in \mathbb{R}^2$. -/
  e₂ : EuclideanSpace ℝ (Fin 2)
  /-- Linear independence of $(\mathbf{e}_1, \mathbf{e}_2)$, i.e. nonzero unit-cell determinant. -/
  det_ne_zero : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0

namespace PlanarLatticeBasis

/-- Lattice point $m\mathbf{e}_1 + n\mathbf{e}_2$ indexed by $(m, n) \in \mathbb{Z}^2$. -/
noncomputable def point (B : PlanarLatticeBasis) (m n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (m : ℝ) • B.e₁ + (n : ℝ) • B.e₂

@[simp]
theorem point_zero (B : PlanarLatticeBasis) : B.point 0 0 = 0 := by
  simp [point]

/-- Area $|\det(\mathbf{e}_1, \mathbf{e}_2)|$ of a primitive unit cell of $B$. -/
def unitCellArea (B : PlanarLatticeBasis) : ℝ :=
  |B.e₁ 0 * B.e₂ 1 - B.e₁ 1 * B.e₂ 0|

/-- Strict positivity of the primitive unit-cell area. -/
theorem unitCellArea_pos (B : PlanarLatticeBasis) : 0 < B.unitCellArea :=
  abs_pos.mpr B.det_ne_zero

/-- Predicate asserting that $B$ has unit primitive cell area
$|\det(\mathbf{e}_1, \mathbf{e}_2)| = 1$. -/
def IsUnitArea (B : PlanarLatticeBasis) : Prop :=
  B.unitCellArea = 1

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h1 : 0 ≤ |v 1| ^ 2 := sq_nonneg _
      linarith
    · have h0 : 0 ≤ |v 0| ^ 2 := sq_nonneg _
      linarith
  nlinarith [abs_nonneg (v i), norm_nonneg v]

/-- Cramer-type radial lower bound on lattice vectors:
$|m|\,\mathrm{area}(B) \le 2\,\|m\mathbf{e}_1 + n\mathbf{e}_2\|\,\|\mathbf{e}_2\|$. -/
theorem abs_fst_mul_unitCellArea_le (B : PlanarLatticeBasis) (m n : ℤ) :
    |(m : ℝ)| * B.unitCellArea ≤ 2 * ‖B.point m n‖ * ‖B.e₂‖ := by
  let p := B.point m n
  have hp0 : p 0 = (m : ℝ) * B.e₁ 0 + (n : ℝ) * B.e₂ 0 := by simp [p, point]
  have hp1 : p 1 = (m : ℝ) * B.e₁ 1 + (n : ℝ) * B.e₂ 1 := by simp [p, point]
  have hcramer : (m : ℝ) * (B.e₁ 0 * B.e₂ 1 - B.e₁ 1 * B.e₂ 0) =
      p 0 * B.e₂ 1 - p 1 * B.e₂ 0 := by
    rw [hp0, hp1]; ring
  have h1 : |(m : ℝ)| * B.unitCellArea = |p 0 * B.e₂ 1 - p 1 * B.e₂ 0| := by
    rw [unitCellArea, ← abs_mul, hcramer]
  have h2 : |p 0 * B.e₂ 1 - p 1 * B.e₂ 0| ≤ |p 0| * |B.e₂ 1| + |p 1| * |B.e₂ 0| := by
    calc
      |p 0 * B.e₂ 1 - p 1 * B.e₂ 0| ≤ |p 0 * B.e₂ 1| + |p 1 * B.e₂ 0| := abs_sub _ _
      _ = |p 0| * |B.e₂ 1| + |p 1| * |B.e₂ 0| := by rw [abs_mul, abs_mul]
  have h3 : |p 0| * |B.e₂ 1| + |p 1| * |B.e₂ 0| ≤ 2 * ‖p‖ * ‖B.e₂‖ := by
    have hp0_le := abs_coord_le_norm p 0
    have hp1_le := abs_coord_le_norm p 1
    have he0_le := abs_coord_le_norm B.e₂ 0
    have he1_le := abs_coord_le_norm B.e₂ 1
    nlinarith [norm_nonneg p, norm_nonneg B.e₂, abs_nonneg (p 0), abs_nonneg (p 1)]
  linarith

/-- Cramer-type radial lower bound on the second lattice index:
$|n|\,\mathrm{area}(B) \le 2\,\|m\mathbf{e}_1 + n\mathbf{e}_2\|\,\|\mathbf{e}_1\|$. -/
theorem abs_snd_mul_unitCellArea_le (B : PlanarLatticeBasis) (m n : ℤ) :
    |(n : ℝ)| * B.unitCellArea ≤ 2 * ‖B.point m n‖ * ‖B.e₁‖ := by
  let p := B.point m n
  have hp0 : p 0 = (m : ℝ) * B.e₁ 0 + (n : ℝ) * B.e₂ 0 := by simp [p, point]
  have hp1 : p 1 = (m : ℝ) * B.e₁ 1 + (n : ℝ) * B.e₂ 1 := by simp [p, point]
  have hcramer : (n : ℝ) * (B.e₁ 0 * B.e₂ 1 - B.e₁ 1 * B.e₂ 0) =
      B.e₁ 0 * p 1 - B.e₁ 1 * p 0 := by
    rw [hp0, hp1]; ring
  have h1 : |(n : ℝ)| * B.unitCellArea = |B.e₁ 0 * p 1 - B.e₁ 1 * p 0| := by
    rw [unitCellArea, ← abs_mul, hcramer]
  have h2 : |B.e₁ 0 * p 1 - B.e₁ 1 * p 0| ≤ |B.e₁ 0| * |p 1| + |B.e₁ 1| * |p 0| := by
    calc
      |B.e₁ 0 * p 1 - B.e₁ 1 * p 0| ≤ |B.e₁ 0 * p 1| + |B.e₁ 1 * p 0| := abs_sub _ _
      _ = |B.e₁ 0| * |p 1| + |B.e₁ 1| * |p 0| := by rw [abs_mul, abs_mul]
  have h3 : |B.e₁ 0| * |p 1| + |B.e₁ 1| * |p 0| ≤ 2 * ‖p‖ * ‖B.e₁‖ := by
    have hp0_le := abs_coord_le_norm p 0
    have hp1_le := abs_coord_le_norm p 1
    have he0_le := abs_coord_le_norm B.e₁ 0
    have he1_le := abs_coord_le_norm B.e₁ 1
    nlinarith [norm_nonneg p, norm_nonneg B.e₁, abs_nonneg (p 0), abs_nonneg (p 1)]
  linarith

/-- Explicit integer cutoff bound $N_{\mathrm{cut}}(B, h)$ beyond which
$\|m\mathbf{e}_1 + n\mathbf{e}_2\| \ge h$. -/
noncomputable def cutoffBound (B : PlanarLatticeBasis) (h : ℝ) : ℕ :=
  Nat.ceil (2 * max h 0 * max ‖B.e₁‖ ‖B.e₂‖ / B.unitCellArea) + 1

/-- Symmetric integer grid box $[-N, N]^2 \subset \mathbb{Z}^2$. -/
def cutoffBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Outside `cutoffBox (B.cutoffBound h)`, every lattice point satisfies
$\|m\mathbf{e}_1 + n\mathbf{e}_2\| \ge h$. -/
theorem norm_point_ge_of_notMem_cutoffBox (B : PlanarLatticeBasis) (h : ℝ) {m n : ℤ}
    (hnot : (m, n) ∉ cutoffBox (B.cutoffBound h)) :
    h ≤ ‖B.point m n‖ := by
  rcases le_or_gt h 0 with hh0 | hhpos
  · exact hh0.trans (norm_nonneg _)
  · have harea : 0 < B.unitCellArea := B.unitCellArea_pos
    have hmax_pos : 0 < max ‖B.e₁‖ ‖B.e₂‖ := by
      have he1 : 0 < ‖B.e₁‖ := by
        by_contra h0
        have he1_zero : B.e₁ = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
        apply B.det_ne_zero
        simp [he1_zero]
      exact lt_of_lt_of_le he1 (le_max_left _ _)
    have hceil_lt : 2 * max h 0 * max ‖B.e₁‖ ‖B.e₂‖ / B.unitCellArea < (B.cutoffBound h : ℝ) := by
      have hc := Nat.le_ceil (2 * max h 0 * max ‖B.e₁‖ ‖B.e₂‖ / B.unitCellArea)
      have hc' : (Nat.ceil (2 * max h 0 * max ‖B.e₁‖ ‖B.e₂‖ / B.unitCellArea) : ℝ) <
          (B.cutoffBound h : ℝ) := by
        simp [cutoffBound]
      linarith
    have hcoord_gt : (B.cutoffBound h : ℝ) < max |(m : ℝ)| |(n : ℝ)| := by
      simp only [cutoffBox, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hnot
      have hcase : (B.cutoffBound h : ℝ) < |(m : ℝ)| ∨ (B.cutoffBound h : ℝ) < |(n : ℝ)| := by
        rcases hnot with (hm | hm) | (hn | hn)
        · left
          rw [← Int.cast_abs]
          have hlt : (B.cutoffBound h : ℤ) < |m| :=
            lt_of_lt_of_le (by omega) (neg_le_abs m)
          exact_mod_cast hlt
        · left
          rw [← Int.cast_abs]
          have hlt : (B.cutoffBound h : ℤ) < |m| :=
            lt_of_lt_of_le hm (le_abs_self m)
          exact_mod_cast hlt
        · right
          rw [← Int.cast_abs]
          have hlt : (B.cutoffBound h : ℤ) < |n| :=
            lt_of_lt_of_le (by omega) (neg_le_abs n)
          exact_mod_cast hlt
        · right
          rw [← Int.cast_abs]
          have hlt : (B.cutoffBound h : ℤ) < |n| :=
            lt_of_lt_of_le hn (le_abs_self n)
          exact_mod_cast hlt
      rcases hcase with hm | hn
      · exact lt_of_lt_of_le hm (le_max_left _ _)
      · exact lt_of_lt_of_le hn (le_max_right _ _)
    have hprod : 2 * h * max ‖B.e₁‖ ‖B.e₂‖ < max |(m : ℝ)| |(n : ℝ)| * B.unitCellArea := by
      rw [max_eq_left hhpos.le] at hceil_lt
      have h1 := (div_lt_iff₀ harea).mp hceil_lt
      nlinarith
    have hbound : max |(m : ℝ)| |(n : ℝ)| * B.unitCellArea ≤
        2 * ‖B.point m n‖ * max ‖B.e₁‖ ‖B.e₂‖ := by
      rw [max_mul_of_nonneg _ _ harea.le]
      refine max_le ?_ ?_
      · exact (B.abs_fst_mul_unitCellArea_le m n).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      · exact (B.abs_snd_mul_unitCellArea_le m n).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    nlinarith

end PlanarLatticeBasis

/-- Total kernel interaction sum $\sum_{(m, n) \in \mathbb{Z}^2} W(\|m\mathbf{e}_1 +
n\mathbf{e}_2\|)$ over the compact support box of $W$. -/
noncomputable def latticeKernelSum (W : ℝ → ℝ) (h : ℝ) (B : PlanarLatticeBasis) : ℝ :=
  ∑ p ∈ PlanarLatticeBasis.cutoffBox (B.cutoffBound h), W ‖B.point p.1 p.2‖

/-- Independence of `latticeKernelSum` from any finite box containing the cutoff ball. -/
theorem latticeKernelSum_eq_sum_of_cutoff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (B : PlanarLatticeBasis)
    {S : Finset (ℤ × ℤ)} (hsub : PlanarLatticeBasis.cutoffBox (B.cutoffBound h) ⊆ S) :
    latticeKernelSum W h B = ∑ p ∈ S, W ‖B.point p.1 p.2‖ := by
  rw [latticeKernelSum, ← Finset.sum_subset hsub]
  intro p _ hp
  exact (RadialBasis.IsRadialMollifier.eq_zero_iff (d := d) (h := h) (W := W)).mpr
    ((B.norm_point_ge_of_notMem_cutoffBox h hp).trans (le_abs_self _))

/-- Strict positivity of `latticeKernelSum W h B` for any radial mollifier $W$. -/
theorem latticeKernelSum_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (B : PlanarLatticeBasis) :
    0 < latticeKernelSum W h B := by
  have hmem : ((0 : ℤ), (0 : ℤ)) ∈ PlanarLatticeBasis.cutoffBox (B.cutoffBound h) := by
    simp [PlanarLatticeBasis.cutoffBox]
  have hsingle := Finset.single_le_sum
    (f := fun p : ℤ × ℤ ↦ W ‖B.point p.1 p.2‖)
    (fun p _ ↦ RadialBasis.IsRadialMollifier.nonneg (d := d) (h := h) (W := W) _) hmem
  simp only [PlanarLatticeBasis.point_zero, norm_zero] at hsingle
  exact lt_of_lt_of_le
    (RadialBasis.IsRadialMollifier.zero_pos (d := d) (h := h) (W := W)) hsingle

/-- Characteristic volume $v_c = \bigl(\sum_{(m,n) \in \mathbb{Z}^2} W(\|m\mathbf{e}_1 +
n\mathbf{e}_2\|)\bigr)^{-1}$ of a planar Bravais lattice. -/
noncomputable def characteristicVolume (W : ℝ → ℝ) (h : ℝ) (B : PlanarLatticeBasis) : ℝ :=
  (latticeKernelSum W h B)⁻¹

/-- Strict positivity of the characteristic volume $v_c > 0$. -/
theorem characteristicVolume_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (B : PlanarLatticeBasis) :
    0 < characteristicVolume W h B :=
  inv_pos.mpr (latticeKernelSum_pos (d := d) B)

/-- Universal upper bound $v_c \le W(0)^{-1}$ for every planar Bravais lattice. -/
theorem characteristicVolume_le_one_div {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (B : PlanarLatticeBasis) :
    characteristicVolume W h B ≤ (W 0)⁻¹ := by
  have hmem : ((0 : ℤ), (0 : ℤ)) ∈ PlanarLatticeBasis.cutoffBox (B.cutoffBound h) := by
    simp [PlanarLatticeBasis.cutoffBox]
  have hsingle := Finset.single_le_sum
    (f := fun p : ℤ × ℤ ↦ W ‖B.point p.1 p.2‖)
    (fun p _ ↦ RadialBasis.IsRadialMollifier.nonneg (d := d) (h := h) (W := W) _) hmem
  simp only [PlanarLatticeBasis.point_zero, norm_zero] at hsingle
  exact inv_anti₀ (RadialBasis.IsRadialMollifier.zero_pos (d := d) (h := h) (W := W)) hsingle

/-! ### 2. The five unit-area 2D Bravais lattice families -/

/-- Standard unit-area square lattice basis $\mathbf{e}_1 = (1, 0), \mathbf{e}_2 = (0, 1)$. -/
noncomputable def squareLatticeBasis : PlanarLatticeBasis where
  e₁ := mkVec2 1 0
  e₂ := mkVec2 0 1
  det_ne_zero := by simp

theorem squareLatticeBasis_isUnitArea : squareLatticeBasis.IsUnitArea := by
  simp [PlanarLatticeBasis.IsUnitArea, PlanarLatticeBasis.unitCellArea, squareLatticeBasis]

theorem squareLatticeBasis_orthogonal :
    ⟪squareLatticeBasis.e₁, squareLatticeBasis.e₂⟫ = 0 := by
  simp [squareLatticeBasis, inner_mkVec2]

theorem squareLatticeBasis_norm_e₁ : ‖squareLatticeBasis.e₁‖ = 1 := by
  have hsq : ‖squareLatticeBasis.e₁‖ ^ 2 = 1 ^ 2 := by
    simp [squareLatticeBasis, norm_sq_mkVec2]
  nlinarith [norm_nonneg squareLatticeBasis.e₁]

theorem squareLatticeBasis_norm_e₂ : ‖squareLatticeBasis.e₂‖ = 1 := by
  have hsq : ‖squareLatticeBasis.e₂‖ ^ 2 = 1 ^ 2 := by
    simp [squareLatticeBasis, norm_sq_mkVec2]
  nlinarith [norm_nonneg squareLatticeBasis.e₂]

/-- Nearest-neighbor length $a_{\mathrm{hex}} = \sqrt{2 / \sqrt{3}}$ of the unit-area hexagonal
lattice. -/
noncomputable def hexLatticeSpacing : ℝ :=
  Real.sqrt (2 / Real.sqrt 3)

theorem hexLatticeSpacing_pos : 0 < hexLatticeSpacing :=
  Real.sqrt_pos.mpr (by positivity)

theorem hexLatticeSpacing_sq : hexLatticeSpacing ^ 2 = 2 / Real.sqrt 3 :=
  Real.sq_sqrt (by positivity)

/-- Unit-area hexagonal lattice basis with $\|\mathbf{e}_1\| = \|\mathbf{e}_2\| =
\sqrt{2/\sqrt{3}}$ and angle $120^\circ$ ($\langle \mathbf{e}_1, \mathbf{e}_2 \rangle =
-\frac{1}{2}\|\mathbf{e}_1\|^2$). -/
noncomputable def hexagonalLatticeBasis : PlanarLatticeBasis where
  e₁ := mkVec2 hexLatticeSpacing 0
  e₂ := mkVec2 (-hexLatticeSpacing / 2) (Real.sqrt 3 * hexLatticeSpacing / 2)
  det_ne_zero := by
    simp only [mkVec2_zero, mkVec2_one]
    have ha : 0 < hexLatticeSpacing := hexLatticeSpacing_pos
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : 0 < hexLatticeSpacing * (Real.sqrt 3 * hexLatticeSpacing / 2) := by positivity
    nlinarith

theorem hexagonalLatticeBasis_isUnitArea : hexagonalLatticeBasis.IsUnitArea := by
  simp only [PlanarLatticeBasis.IsUnitArea, PlanarLatticeBasis.unitCellArea,
    hexagonalLatticeBasis, mkVec2_zero, mkVec2_one]
  have ha := hexLatticeSpacing_sq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdet : hexLatticeSpacing * (Real.sqrt 3 * hexLatticeSpacing / 2) -
      0 * (-hexLatticeSpacing / 2) = 1 := by
    calc
      hexLatticeSpacing * (Real.sqrt 3 * hexLatticeSpacing / 2) - 0 * (-hexLatticeSpacing / 2)
        = (hexLatticeSpacing ^ 2 * Real.sqrt 3) / 2 := by ring
      _ = ((2 / Real.sqrt 3) * Real.sqrt 3) / 2 := by rw [ha]
      _ = 1 := by
          have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs3_ne]
  rw [hdet, abs_one]

theorem hexagonalLatticeBasis_norm_eq :
    ‖hexagonalLatticeBasis.e₁‖ = hexLatticeSpacing ∧
      ‖hexagonalLatticeBasis.e₂‖ = hexLatticeSpacing := by
  have h1 : ‖hexagonalLatticeBasis.e₁‖ ^ 2 = hexLatticeSpacing ^ 2 := by
    simp [hexagonalLatticeBasis, norm_sq_mkVec2]
  have h2 : ‖hexagonalLatticeBasis.e₂‖ ^ 2 = hexLatticeSpacing ^ 2 := by
    simp only [hexagonalLatticeBasis, norm_sq_mkVec2]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have ha := hexLatticeSpacing_pos
  exact ⟨by nlinarith [norm_nonneg hexagonalLatticeBasis.e₁],
    by nlinarith [norm_nonneg hexagonalLatticeBasis.e₂]⟩

theorem hexagonalLatticeBasis_inner_angle :
    ⟪hexagonalLatticeBasis.e₁, hexagonalLatticeBasis.e₂⟫ =
      -(1 / 2 : ℝ) * ‖hexagonalLatticeBasis.e₁‖ ^ 2 := by
  rw [hexagonalLatticeBasis_norm_eq.1]
  simp only [hexagonalLatticeBasis, inner_mkVec2]
  ring

/-- Unit-area rectangular lattice basis parameterized by aspect ratio $k > 0$:
$\mathbf{e}_1 = (\sqrt{k}, 0)$, $\mathbf{e}_2 = (0, 1/\sqrt{k})$. -/
noncomputable def rectangularLatticeBasis (k : ℝ) (hk : 0 < k) : PlanarLatticeBasis where
  e₁ := mkVec2 (Real.sqrt k) 0
  e₂ := mkVec2 0 (Real.sqrt k)⁻¹
  det_ne_zero := by
    simp only [mkVec2_zero, mkVec2_one]
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hpos : 0 < Real.sqrt k * (Real.sqrt k)⁻¹ := by positivity
    nlinarith

theorem rectangularLatticeBasis_isUnitArea {k : ℝ} (hk : 0 < k) :
    (rectangularLatticeBasis k hk).IsUnitArea := by
  simp only [PlanarLatticeBasis.IsUnitArea, PlanarLatticeBasis.unitCellArea,
    rectangularLatticeBasis, mkVec2_zero, mkVec2_one]
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  rw [zero_mul, sub_zero, mul_inv_cancel₀ hsk, abs_one]

theorem rectangularLatticeBasis_one :
    rectangularLatticeBasis 1 zero_lt_one = squareLatticeBasis := by
  ext i <;> fin_cases i <;> simp [rectangularLatticeBasis, squareLatticeBasis]

/-- Unit-area centered rectangular (diamond) primitive lattice basis parameterized by cell aspect
ratio $k > 0$: $\mathbf{e}_1 = (\sqrt{k/2}, 1/\sqrt{2k})$,
$\mathbf{e}_2 = (\sqrt{k/2}, -1/\sqrt{2k})$. -/
noncomputable def diamondLatticeBasis (k : ℝ) (hk : 0 < k) : PlanarLatticeBasis where
  e₁ := mkVec2 (Real.sqrt (k / 2)) (Real.sqrt (2 * k))⁻¹
  e₂ := mkVec2 (Real.sqrt (k / 2)) (-(Real.sqrt (2 * k))⁻¹)
  det_ne_zero := by
    simp only [mkVec2_zero, mkVec2_one]
    have h1 : 0 < Real.sqrt (k / 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < (Real.sqrt (2 * k))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    nlinarith

theorem diamondLatticeBasis_isUnitArea {k : ℝ} (hk : 0 < k) :
    (diamondLatticeBasis k hk).IsUnitArea := by
  simp only [PlanarLatticeBasis.IsUnitArea, PlanarLatticeBasis.unitCellArea,
    diamondLatticeBasis, mkVec2_zero, mkVec2_one]
  have h1 : Real.sqrt (k / 2) ^ 2 = k / 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have hs1 : 0 < Real.sqrt (k / 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt (k / 2) * Real.sqrt (2 * k) = k := by
    have hsq : (Real.sqrt (k / 2) * Real.sqrt (2 * k)) ^ 2 = k ^ 2 := by
      calc
        (Real.sqrt (k / 2) * Real.sqrt (2 * k)) ^ 2 =
            Real.sqrt (k / 2) ^ 2 * Real.sqrt (2 * k) ^ 2 := by ring
        _ = (k / 2) * (2 * k) := by rw [h1, h2]
        _ = k ^ 2 := by ring
    nlinarith
  have hdet : Real.sqrt (k / 2) * -(Real.sqrt (2 * k))⁻¹ -
      (Real.sqrt (2 * k))⁻¹ * Real.sqrt (k / 2) = -1 := by
    have hs2_ne : Real.sqrt (2 * k) ≠ 0 := hs2.ne'
    calc
      Real.sqrt (k / 2) * -(Real.sqrt (2 * k))⁻¹ - (Real.sqrt (2 * k))⁻¹ * Real.sqrt (k / 2)
        = -(2 * (Real.sqrt (k / 2) * Real.sqrt (2 * k))) / (Real.sqrt (2 * k) ^ 2) := by
            field_simp [hs2_ne]; ring
      _ = -(2 * k) / (2 * k) := by rw [hprod, h2]
      _ = -1 := by field_simp [hk.ne']
  rw [hdet, abs_neg, abs_one]

/-- Unit-area oblique (parallelogram) lattice basis parameterized by aspect ratio $k > 0$ and
slant parameter $r \in \mathbb{R}$: $\mathbf{e}_1 = (\sqrt{k}, 0)$,
$\mathbf{e}_2 = (r\sqrt{k}, 1/\sqrt{k})$. -/
noncomputable def parallelogramLatticeBasis (k : ℝ) (hk : 0 < k) (r : ℝ) : PlanarLatticeBasis where
  e₁ := mkVec2 (Real.sqrt k) 0
  e₂ := mkVec2 (r * Real.sqrt k) (Real.sqrt k)⁻¹
  det_ne_zero := by
    simp only [mkVec2_zero, mkVec2_one]
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hpos : 0 < Real.sqrt k * (Real.sqrt k)⁻¹ := by positivity
    nlinarith

theorem parallelogramLatticeBasis_isUnitArea {k : ℝ} (hk : 0 < k) (r : ℝ) :
    (parallelogramLatticeBasis k hk r).IsUnitArea := by
  simp only [PlanarLatticeBasis.IsUnitArea, PlanarLatticeBasis.unitCellArea,
    parallelogramLatticeBasis, mkVec2_zero, mkVec2_one]
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  rw [zero_mul, sub_zero, mul_inv_cancel₀ hsk, abs_one]

theorem parallelogramLatticeBasis_zero_slant {k : ℝ} (hk : 0 < k) :
    parallelogramLatticeBasis k hk 0 = rectangularLatticeBasis k hk := by
  ext i <;> fin_cases i <;> simp [parallelogramLatticeBasis, rectangularLatticeBasis]

/-! ### 3. Optimal characteristic volumes and inclusion hierarchy -/

/-- Characteristic volume $v_{\mathrm{square}}$ of the unit-area square lattice. -/
noncomputable def squareCharVol (W : ℝ → ℝ) (h : ℝ) : ℝ :=
  characteristicVolume W h squareLatticeBasis

/-- Characteristic volume $v_{\mathrm{hexagon}}$ of the unit-area hexagonal lattice. -/
noncomputable def hexagonalCharVol (W : ℝ → ℝ) (h : ℝ) : ℝ :=
  characteristicVolume W h hexagonalLatticeBasis

/-- Optimal characteristic volume $v_{\mathrm{rectangle}}$ maximized over aspect ratio $k > 0$
(Eq. (37) of `arXiv:2403.00623v1`). -/
noncomputable def optimalRectangularCharVol (W : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℝ) (hk : 0 < k),
    v = characteristicVolume W h (rectangularLatticeBasis k hk)}

/-- Optimal characteristic volume $v_{\mathrm{diamond}}$ maximized over cell aspect ratio
$k > 0$. -/
noncomputable def optimalDiamondCharVol (W : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℝ) (hk : 0 < k),
    v = characteristicVolume W h (diamondLatticeBasis k hk)}

/-- Optimal characteristic volume $v_{\mathrm{parallelogram}}$ maximized over aspect ratio $k > 0$
and slant parameter $r \in \mathbb{R}$. -/
noncomputable def optimalParallelogramCharVol (W : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
    v = characteristicVolume W h (parallelogramLatticeBasis k hk r)}

private lemma bddAbove_rectangularCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    BddAbove {v : ℝ | ∃ (k : ℝ) (hk : 0 < k),
      v = characteristicVolume W h (rectangularLatticeBasis k hk)} := by
  refine ⟨(W 0)⁻¹, ?_⟩
  rintro v ⟨k, hk, rfl⟩
  exact characteristicVolume_le_one_div (d := d) _

private lemma bddAbove_diamondCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    BddAbove {v : ℝ | ∃ (k : ℝ) (hk : 0 < k),
      v = characteristicVolume W h (diamondLatticeBasis k hk)} := by
  refine ⟨(W 0)⁻¹, ?_⟩
  rintro v ⟨k, hk, rfl⟩
  exact characteristicVolume_le_one_div (d := d) _

private lemma bddAbove_parallelogramCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    BddAbove {v : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      v = characteristicVolume W h (parallelogramLatticeBasis k hk r)} := by
  refine ⟨(W 0)⁻¹, ?_⟩
  rintro v ⟨k, hk, r, rfl⟩
  exact characteristicVolume_le_one_div (d := d) _

/-- Square-to-rectangular hierarchy inequality: $v_{\mathrm{square}} \le v_{\mathrm{rectangle}}$. -/
theorem squareCharVol_le_optimalRectangularCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    squareCharVol W h ≤ optimalRectangularCharVol W h := by
  refine le_csSup (bddAbove_rectangularCharVol (d := d)) ?_
  exact ⟨1, zero_lt_one, by rw [squareCharVol, rectangularLatticeBasis_one]⟩

/-- Rectangular-to-parallelogram hierarchy inequality:
$v_{\mathrm{rectangle}} \le v_{\mathrm{parallelogram}}$. -/
theorem optimalRectangularCharVol_le_optimalParallelogramCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    optimalRectangularCharVol W h ≤ optimalParallelogramCharVol W h := by
  refine csSup_le ⟨squareCharVol W h, 1, zero_lt_one,
    by rw [squareCharVol, rectangularLatticeBasis_one]⟩ ?_
  rintro v ⟨k, hk, rfl⟩
  refine le_csSup (bddAbove_parallelogramCharVol (d := d)) ?_
  exact ⟨k, hk, 0, by rw [parallelogramLatticeBasis_zero_slant hk]⟩

private lemma characteristicVolume_eq_of_norm_point_eq {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (B₁ B₂ : PlanarLatticeBasis)
    (hnorm : ∀ m n : ℤ, ‖B₁.point m n‖ = ‖B₂.point m n‖) :
    characteristicVolume W h B₁ = characteristicVolume W h B₂ := by
  let M := max (B₁.cutoffBound h) (B₂.cutoffBound h)
  have h1 := latticeKernelSum_eq_sum_of_cutoff (d := d) (W := W) B₁
    (Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega)) :
      PlanarLatticeBasis.cutoffBox (B₁.cutoffBound h) ⊆ PlanarLatticeBasis.cutoffBox M)
  have h2 := latticeKernelSum_eq_sum_of_cutoff (d := d) (W := W) B₂
    (Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega)) :
      PlanarLatticeBasis.cutoffBox (B₂.cutoffBound h) ⊆ PlanarLatticeBasis.cutoffBox M)
  simp only [characteristicVolume]
  congr 1
  rw [h1, h2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hnorm p.1 p.2]

/-- Square-to-diamond hierarchy inequality: $v_{\mathrm{square}} \le v_{\mathrm{diamond}}$. -/
theorem squareCharVol_le_optimalDiamondCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    squareCharVol W h ≤ optimalDiamondCharVol W h := by
  refine le_csSup (bddAbove_diamondCharVol (d := d)) ?_
  refine ⟨1, zero_lt_one, ?_⟩
  rw [squareCharVol]
  refine characteristicVolume_eq_of_norm_point_eq (d := d) _ _ fun m n ↦ ?_
  have hsq1 : ‖squareLatticeBasis.point m n‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    have hvec : squareLatticeBasis.point m n = mkVec2 (m : ℝ) (n : ℝ) := by
      ext i
      fin_cases i <;> simp [PlanarLatticeBasis.point, squareLatticeBasis]
    rw [hvec, norm_sq_mkVec2]
  have hsq2 : ‖(diamondLatticeBasis 1 zero_lt_one).point m n‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    have hvec : (diamondLatticeBasis 1 zero_lt_one).point m n =
        mkVec2 (((m : ℝ) + n) * Real.sqrt (1 / 2)) (((m : ℝ) - n) * (Real.sqrt 2)⁻¹) := by
      ext i
      fin_cases i <;> simp [PlanarLatticeBasis.point, diamondLatticeBasis] <;> ring
    rw [hvec, norm_sq_mkVec2]
    have hs1 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc
      (((m : ℝ) + n) * Real.sqrt (1 / 2)) ^ 2 + (((m : ℝ) - n) * (Real.sqrt 2)⁻¹) ^ 2
        = ((m : ℝ) + n) ^ 2 * (Real.sqrt (1 / 2) ^ 2) +
            ((m : ℝ) - n) ^ 2 / (Real.sqrt 2 ^ 2) := by field_simp [hs2_ne]
      _ = ((m : ℝ) + n) ^ 2 * (1 / 2) + ((m : ℝ) - n) ^ 2 / 2 := by rw [hs1, hs2]
      _ = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by ring
  nlinarith [norm_nonneg (squareLatticeBasis.point m n),
    norm_nonneg ((diamondLatticeBasis 1 zero_lt_one).point m n)]

private lemma characteristicVolume_eq_of_norm_point_neg_snd {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (B₁ B₂ : PlanarLatticeBasis)
    (hnorm : ∀ m n : ℤ, ‖B₁.point m n‖ = ‖B₂.point m (-n)‖) :
    characteristicVolume W h B₁ = characteristicVolume W h B₂ := by
  let M := max (B₁.cutoffBound h) (B₂.cutoffBound h)
  have h1 := latticeKernelSum_eq_sum_of_cutoff (d := d) (W := W) B₁
    (Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega)) :
      PlanarLatticeBasis.cutoffBox (B₁.cutoffBound h) ⊆ PlanarLatticeBasis.cutoffBox M)
  have h2 := latticeKernelSum_eq_sum_of_cutoff (d := d) (W := W) B₂
    (Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega)) :
      PlanarLatticeBasis.cutoffBox (B₂.cutoffBound h) ⊆ PlanarLatticeBasis.cutoffBox M)
  simp only [characteristicVolume]
  congr 1
  rw [h1, h2]
  refine Finset.sum_nbij (fun p : ℤ × ℤ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ h_eq
    ext
    · exact (Prod.mk.inj h_eq).1
    · have h2' := (Prod.mk.inj h_eq).2
      omega
  · intro q hq
    refine ⟨(q.1, -q.2), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      omega
    · ext <;> simp
  · intro p _
    rw [hnorm p.1 p.2]

/-- Hexagonal-to-diamond hierarchy inequality: $v_{\mathrm{hexagon}} \le v_{\mathrm{diamond}}$. -/
theorem hexagonalCharVol_le_optimalDiamondCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    hexagonalCharVol W h ≤ optimalDiamondCharVol W h := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine le_csSup (bddAbove_diamondCharVol (d := d)) ?_
  refine ⟨Real.sqrt 3, hs3_pos, ?_⟩
  rw [hexagonalCharVol]
  refine characteristicVolume_eq_of_norm_point_neg_snd (d := d) _ _ fun m n ↦ ?_
  have ha := hexLatticeSpacing_sq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 / 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 * Real.sqrt 3) ^ 2 = 2 * Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hs2_ne : Real.sqrt (2 * Real.sqrt 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hsq1 : ‖hexagonalLatticeBasis.point m n‖ ^ 2 =
      ((m : ℝ) ^ 2 - (m : ℝ) * n + (n : ℝ) ^ 2) * (2 / Real.sqrt 3) := by
    have hvec : hexagonalLatticeBasis.point m n =
        mkVec2 (((m : ℝ) - (n : ℝ) / 2) * hexLatticeSpacing)
          ((n : ℝ) * Real.sqrt 3 * hexLatticeSpacing / 2) := by
      ext i
      fin_cases i <;> simp [PlanarLatticeBasis.point, hexagonalLatticeBasis] <;> ring
    rw [hvec, norm_sq_mkVec2]
    calc
      (((m : ℝ) - (n : ℝ) / 2) * hexLatticeSpacing) ^ 2 +
          ((n : ℝ) * Real.sqrt 3 * hexLatticeSpacing / 2) ^ 2
        = (((m : ℝ) - (n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * (Real.sqrt 3 ^ 2) / 4) *
            hexLatticeSpacing ^ 2 := by ring
      _ = (((m : ℝ) - (n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * 3 / 4) * (2 / Real.sqrt 3) := by
            rw [hs3, ha]
      _ = ((m : ℝ) ^ 2 - (m : ℝ) * n + (n : ℝ) ^ 2) * (2 / Real.sqrt 3) := by ring
  have hsq2 : ‖(diamondLatticeBasis (Real.sqrt 3) hs3_pos).point m (-n)‖ ^ 2 =
      ((m : ℝ) ^ 2 - (m : ℝ) * n + (n : ℝ) ^ 2) * (2 / Real.sqrt 3) := by
    have hvec : (diamondLatticeBasis (Real.sqrt 3) hs3_pos).point m (-n) =
        mkVec2 (((m : ℝ) - n) * Real.sqrt (Real.sqrt 3 / 2))
          (((m : ℝ) + n) * (Real.sqrt (2 * Real.sqrt 3))⁻¹) := by
      ext i
      fin_cases i <;> simp [PlanarLatticeBasis.point, diamondLatticeBasis] <;> ring
    rw [hvec, norm_sq_mkVec2]
    calc
      (((m : ℝ) - n) * Real.sqrt (Real.sqrt 3 / 2)) ^ 2 +
          (((m : ℝ) + n) * (Real.sqrt (2 * Real.sqrt 3))⁻¹) ^ 2
        = ((m : ℝ) - n) ^ 2 * (Real.sqrt (Real.sqrt 3 / 2) ^ 2) +
            ((m : ℝ) + n) ^ 2 / (Real.sqrt (2 * Real.sqrt 3) ^ 2) := by field_simp [hs2_ne]
      _ = ((m : ℝ) - n) ^ 2 * (Real.sqrt 3 / 2) +
            ((m : ℝ) + n) ^ 2 / (2 * Real.sqrt 3) := by rw [hs1, hs2]
      _ = (((m : ℝ) - n) ^ 2 * (Real.sqrt 3 ^ 2) + ((m : ℝ) + n) ^ 2) /
            (2 * Real.sqrt 3) := by field_simp [hs3_ne]
      _ = (((m : ℝ) - n) ^ 2 * 3 + ((m : ℝ) + n) ^ 2) / (2 * Real.sqrt 3) := by rw [hs3]
      _ = ((m : ℝ) ^ 2 - (m : ℝ) * n + (n : ℝ) ^ 2) * (2 / Real.sqrt 3) := by ring
  nlinarith [norm_nonneg (hexagonalLatticeBasis.point m n),
    norm_nonneg ((diamondLatticeBasis (Real.sqrt 3) hs3_pos).point m (-n))]

/-- Diamond-to-parallelogram hierarchy inequality:
$v_{\mathrm{diamond}} \le v_{\mathrm{parallelogram}}$. -/
theorem optimalDiamondCharVol_le_optimalParallelogramCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    optimalDiamondCharVol W h ≤ optimalParallelogramCharVol W h := by
  refine csSup_le ⟨squareCharVol W h, 1, zero_lt_one, by
    rw [squareCharVol]
    refine characteristicVolume_eq_of_norm_point_eq (d := d) _ _ fun m n ↦ ?_
    have hsq1 : ‖squareLatticeBasis.point m n‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      have hvec : squareLatticeBasis.point m n = mkVec2 (m : ℝ) (n : ℝ) := by
        ext i
        fin_cases i <;> simp [PlanarLatticeBasis.point, squareLatticeBasis]
      rw [hvec, norm_sq_mkVec2]
    have hsq2 : ‖(diamondLatticeBasis 1 zero_lt_one).point m n‖ ^ 2 =
        (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      have hvec : (diamondLatticeBasis 1 zero_lt_one).point m n =
          mkVec2 (((m : ℝ) + n) * Real.sqrt (1 / 2)) (((m : ℝ) - n) * (Real.sqrt 2)⁻¹) := by
        ext i
        fin_cases i <;> simp [PlanarLatticeBasis.point, diamondLatticeBasis] <;> ring
      rw [hvec, norm_sq_mkVec2]
      have hs1 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc
        (((m : ℝ) + n) * Real.sqrt (1 / 2)) ^ 2 + (((m : ℝ) - n) * (Real.sqrt 2)⁻¹) ^ 2
          = ((m : ℝ) + n) ^ 2 * (Real.sqrt (1 / 2) ^ 2) +
              ((m : ℝ) - n) ^ 2 / (Real.sqrt 2 ^ 2) := by field_simp [hs2_ne]
        _ = ((m : ℝ) + n) ^ 2 * (1 / 2) + ((m : ℝ) - n) ^ 2 / 2 := by rw [hs1, hs2]
        _ = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by ring
    nlinarith [norm_nonneg (squareLatticeBasis.point m n),
      norm_nonneg ((diamondLatticeBasis 1 zero_lt_one).point m n)]⟩ ?_
  rintro v ⟨k, hk, rfl⟩
  refine le_csSup (bddAbove_parallelogramCharVol (d := d)) ?_
  let k' : ℝ := (k ^ 2 + 1) / (2 * k)
  let r' : ℝ := (k ^ 2 - 1) / (k ^ 2 + 1)
  have hk' : 0 < k' := by positivity
  refine ⟨k', hk', r', ?_⟩
  refine characteristicVolume_eq_of_norm_point_eq (d := d) _ _ fun m n ↦ ?_
  have hs1 : Real.sqrt (k / 2) ^ 2 = k / 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have hs2_ne : Real.sqrt (2 * k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsk' : Real.sqrt k' ^ 2 = k' := Real.sq_sqrt hk'.le
  have hsk'_ne : Real.sqrt k' ≠ 0 := (Real.sqrt_pos.mpr hk').ne'
  have hk2_ne : k ^ 2 + 1 ≠ 0 := by positivity
  have hsq1 : ‖(diamondLatticeBasis k hk).point m n‖ ^ 2 =
      ((m : ℝ) ^ 2 * (k ^ 2 + 1) + 2 * (m : ℝ) * n * (k ^ 2 - 1) +
        (n : ℝ) ^ 2 * (k ^ 2 + 1)) / (2 * k) := by
    have hvec : (diamondLatticeBasis k hk).point m n =
        mkVec2 (((m : ℝ) + n) * Real.sqrt (k / 2)) (((m : ℝ) - n) * (Real.sqrt (2 * k))⁻¹) := by
      ext i
      fin_cases i <;> simp [PlanarLatticeBasis.point, diamondLatticeBasis] <;> ring
    rw [hvec, norm_sq_mkVec2]
    calc
      (((m : ℝ) + n) * Real.sqrt (k / 2)) ^ 2 + (((m : ℝ) - n) * (Real.sqrt (2 * k))⁻¹) ^ 2
        = ((m : ℝ) + n) ^ 2 * (Real.sqrt (k / 2) ^ 2) +
            ((m : ℝ) - n) ^ 2 / (Real.sqrt (2 * k) ^ 2) := by field_simp [hs2_ne]
      _ = ((m : ℝ) + n) ^ 2 * (k / 2) + ((m : ℝ) - n) ^ 2 / (2 * k) := by rw [hs1, hs2]
      _ = ((m : ℝ) ^ 2 * (k ^ 2 + 1) + 2 * (m : ℝ) * n * (k ^ 2 - 1) +
            (n : ℝ) ^ 2 * (k ^ 2 + 1)) / (2 * k) := by field_simp [hk.ne']; ring
  have hsq2 : ‖(parallelogramLatticeBasis k' hk' r').point m n‖ ^ 2 =
      ((m : ℝ) ^ 2 * (k ^ 2 + 1) + 2 * (m : ℝ) * n * (k ^ 2 - 1) +
        (n : ℝ) ^ 2 * (k ^ 2 + 1)) / (2 * k) := by
    have hvec : (parallelogramLatticeBasis k' hk' r').point m n =
        mkVec2 (((m : ℝ) + (n : ℝ) * r') * Real.sqrt k') ((n : ℝ) * (Real.sqrt k')⁻¹) := by
      ext i
      fin_cases i
      · simp [PlanarLatticeBasis.point, parallelogramLatticeBasis]
        ring
      · simp [PlanarLatticeBasis.point, parallelogramLatticeBasis]
    rw [hvec, norm_sq_mkVec2]
    calc
      (((m : ℝ) + (n : ℝ) * r') * Real.sqrt k') ^ 2 + ((n : ℝ) * (Real.sqrt k')⁻¹) ^ 2
        = ((m : ℝ) + (n : ℝ) * r') ^ 2 * (Real.sqrt k' ^ 2) +
            (n : ℝ) ^ 2 / (Real.sqrt k' ^ 2) := by field_simp [hsk'_ne]
      _ = ((m : ℝ) + (n : ℝ) * r') ^ 2 * k' + (n : ℝ) ^ 2 / k' := by rw [hsk']
      _ = ((m : ℝ) ^ 2 * (k ^ 2 + 1) + 2 * (m : ℝ) * n * (k ^ 2 - 1) +
            (n : ℝ) ^ 2 * (k ^ 2 + 1)) / (2 * k) := by
          dsimp [k', r']
          field_simp [hk.ne', hk2_ne]
          ring
  nlinarith [norm_nonneg ((diamondLatticeBasis k hk).point m n),
    norm_nonneg ((parallelogramLatticeBasis k' hk' r').point m n)]

end Papers.arxiv_2403_00623

end
