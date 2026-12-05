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
public import Papers.arxiv_2403_00623.BoundaryExtension
public import Papers.arxiv_2403_00623.OptimizationFramework
public import Papers.arxiv_2403_00623.PatternPrediction
public import Papers.arxiv_2403_00623.PlanarBravais

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formal Counterexamples for Source Discrepancies in `arXiv:2403.00623v1`

This module provides constructive counterexamples on canonical Euclidean and quintic Wendland
carriers for three mathematical statement discrepancies in
`ex_article.tex` (`arXiv:2403.00623v1`), all of which are documented with references and repairs
in `README.md#formalization-notes`:

1. **Exterior negativity of the raw smoothed volume fraction (Section 3.1, Eq. (10))**:
   Eq. (10) writes $0 \le P(-\phi(\mathbf{x})) = 1 - 2 \int_{-\phi(\mathbf{x})}^h
   W_1(\max\{r, 0\}, h)\,dr \le 1$. Whenever $\phi(\mathbf{x}) > 0$ (outside $\mathscr{D}$),
   the lower limit $-\phi(\mathbf{x})$ is negative and the integrand equals $W_1(0, h)$ on
   $[-\phi(\mathbf{x}), 0]$, yielding $1 - 2(\phi(\mathbf{x}) W_1(0, h) + \frac{1}{2}) =
   -2 \phi(\mathbf{x}) W_1(0, h) < 0$. We prove this general identity
   (`rawSmoothedVolumeFraction_neg_of_pos`) and instantiate it on $\mathbb{R}^2$ with the
   normalized quintic Wendland kernel (`h = 1`) and unit-disk signed distance function
   (`rawSmoothedVolumeFraction_unitDisk_counterexample`).
2. **Sign error in the deep-interior region $\mathscr{D}_i$ (Section 3, line 173)**:
   Line 173 writes $\mathscr{D}_i = \{\mathbf{x} \in \mathbb{R}^d : \phi(\mathbf{x}) < h\}$
   alongside $\mathscr{D}_b = \{\mathbf{x} \in \mathbb{R}^d : \phi(\mathbf{x}) \in (-h, 0)\}$,
   omitting the minus sign in $\phi(\mathbf{x}) \le -h$ (line 229). We exhibit an explicit point in
   $\mathbb{R}^2$ satisfying $\phi(\mathbf{x}) < h$ that lies inside $\mathscr{D}_b$ and has
   $P(-\phi(\mathbf{x})) < 1$ (`deepInterior_sign_counterexample`).
3. **Bound direction on near-boundary particle volumes (Section 5.2, lines 473 and 485, Eq. (33))**:
   Line 473 states that each near-boundary particle $p$ has volume "bounded by $v_b$" (an upper
   bound $v_p \le v_b$), whereas Eq. (33) requires $1 / v_p \le 1 / v_b$, i.e., a positive lower
   bound $0 < v_b \le v_p$. We construct a two-particle configuration on $\mathbb{R}^2$ with the
   quintic Wendland kernel satisfying $v_p \le v_b$ for which Eq. (33) fails
   (`boundaryVolume_upperBound_counterexample`).

## Main declarations

* `rawSmoothedVolumeFraction_eq_neg_two_mul_of_pos`, `rawSmoothedVolumeFraction_neg_of_pos`,
  `rawSmoothedVolumeFraction_unitDisk_counterexample`: general exterior negativity and concrete
  $\mathbb{R}^2$ unit-disk counterexample for Section 3.1, Eq. (10).
* `deepInterior_sign_counterexample`: concrete $\mathbb{R}^2$ counterexample showing
  $\{\phi < h\} \not\subseteq \{\phi \le -h\}$ and $P(-\phi(\mathbf{x})) < 1$ at $\phi = -1/2$.
* `boundaryVolume_upperBound_counterexample`: concrete $\mathbb{R}^2$ two-particle counterexample
  showing an upper bound $v_p \le v_b$ violates Eq. (33).

## Source correspondence

`ex_article.tex` (`arXiv:2403.00623v1`):
* Section 3.1 (Eq. (10), line 224):
  `rawSmoothedVolumeFraction_eq_neg_two_mul_of_pos`, `rawSmoothedVolumeFraction_neg_of_pos`,
  `rawSmoothedVolumeFraction_unitDisk_counterexample`.
* Section 3 (line 173 vs line 229): `deepInterior_sign_counterexample`.
* Section 5.2 (lines 473 and 485, Eq. (33)): `boundaryVolume_upperBound_counterexample`.
-/

@[expose] public section

open MeasureTheory Set Finset
open PaperLib

namespace Papers.arxiv_2403_00623

/-! ### 1. Exterior negativity of the raw smoothed volume fraction (Section 3.1, Eq. (10)) -/

/-- Exact evaluation of the literal Eq. (10) expression `rawSmoothedVolumeFraction` at any
exterior point $\phi(\mathbf{y}) \ge 0$: it equals $-2\,\phi(\mathbf{y})\,W_1(0)$. -/
theorem rawSmoothedVolumeFraction_eq_neg_two_mul_of_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {y : EuclideanSpace ℝ (Fin d)} (hφ : 0 ≤ φ y) :
    rawSmoothedVolumeFraction h W φ y = -2 * φ y * RadialBasis.oneDimCompanion h W 0 := by
  have hh : 0 < h := RadialBasis.IsRadialMollifier.cutoff_pos (d := d) (h := h) (W := W)
  have hneg : -φ y ≤ 0 := neg_nonpos.mpr hφ
  have hcont_max : Continuous (fun r : ℝ ↦ RadialBasis.oneDimCompanion h W (max r 0)) :=
    (RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)).continuous.comp
      (continuous_id.max continuous_const)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont_max.intervalIntegrable (-φ y) 0)
    (hcont_max.intervalIntegrable 0 h)
  have hleft : ∫ r in (-φ y)..(0 : ℝ), RadialBasis.oneDimCompanion h W (max r 0) =
      φ y * RadialBasis.oneDimCompanion h W 0 := by
    have hcongr : ∫ r in (-φ y)..(0 : ℝ), RadialBasis.oneDimCompanion h W (max r 0) =
        ∫ _ in (-φ y)..(0 : ℝ), RadialBasis.oneDimCompanion h W 0 := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hneg] at hr
      rw [max_eq_right hr.2]
    rw [hcongr, intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul]
  have hright : ∫ r in (0 : ℝ)..h, RadialBasis.oneDimCompanion h W (max r 0) = 1 / 2 := by
    have hcongr : ∫ r in (0 : ℝ)..h, RadialBasis.oneDimCompanion h W (max r 0) =
        ∫ r in (0 : ℝ)..h, RadialBasis.oneDimCompanion h W r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hh.le] at hr
      rw [max_eq_left hr.1]
    rw [hcongr, RadialBasis.intervalIntegral_zero_cutoff_oneDimCompanion (d := d) (h := h) (W := W)]
  rw [rawSmoothedVolumeFraction_def, ← hsplit, hleft, hright]
  ring

/-- Strict negativity `rawSmoothedVolumeFraction h W φ y < 0` at every exterior point
$\phi(\mathbf{y}) > 0$, contradicting the claimed lower bound $0 \le P(-\phi(\mathbf{y}))$ in
Section 3.1, Eq. (10). -/
theorem rawSmoothedVolumeFraction_neg_of_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {y : EuclideanSpace ℝ (Fin d)} (hφ : 0 < φ y) :
    rawSmoothedVolumeFraction h W φ y < 0 := by
  rw [rawSmoothedVolumeFraction_eq_neg_two_mul_of_pos (d := d) φ hφ.le]
  have hw0 : 0 < RadialBasis.oneDimCompanion h W 0 :=
    RadialBasis.oneDimCompanion_zero_pos (d := d) (h := h) (W := W)
  nlinarith

/-- Concrete $\mathbb{R}^2$ unit-disk counterexample to Section 3.1, Eq. (10):
for the unit disk $\mathscr{D} = \{\|\mathbf{x}\| \le 1\}$ with signed distance
$\phi(\mathbf{x}) = \|\mathbf{x}\| - 1$, normalized quintic Wendland kernel $W^{(2)}(\cdot; 1)$
of cutoff $h = 1$, and exterior point $\mathbf{x}_0 = (3/2, 0)$ ($\phi(\mathbf{x}_0) = 1/2 > 0$),
the literal Eq. (10) formula evaluates to $-3/2 < 0$, whereas the corrected
`smoothedVolumeFraction` evaluates to $0$. -/
theorem rawSmoothedVolumeFraction_unitDisk_counterexample :
    let W := RadialBasis.wendlandSphProfile 2 1
    let φ := diskSignedDist (d := 2) 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := mkVec2 (3 / 2) 0
    0 < φ x₀ ∧
      rawSmoothedVolumeFraction 1 W φ x₀ = -(3 / 2 : ℝ) ∧
      rawSmoothedVolumeFraction 1 W φ x₀ < 0 ∧
      smoothedVolumeFraction 1 W φ x₀ = 0 := by
  intro W φ x₀
  have : RadialBasis.IsRadialMollifier 2 1 W :=
    RadialBasis.isRadialMollifier_wendlandSphProfile 2 zero_lt_one
  have hnorm : ‖x₀‖ = 3 / 2 := by
    have hsq : ‖x₀‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      dsimp only [x₀]
      rw [norm_sq_mkVec2]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hφ : φ x₀ = 1 / 2 := by
    dsimp only [φ]
    rw [diskSignedDist_def, hnorm]
    norm_num
  have hw0 : RadialBasis.oneDimCompanion 1 W 0 = 3 / 2 := by
    dsimp only [W]
    rw [RadialBasis.oneDimCompanion_wendlandSphProfile 2 zero_lt_one 0,
      RadialBasis.wendlandSphProfile_zero, RadialBasis.wendlandSphNormConst_one]
    norm_num
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [rawSmoothedVolumeFraction_eq_neg_two_mul_of_pos (d := 2) φ (by linarith), hφ, hw0]
    norm_num
  · exact rawSmoothedVolumeFraction_neg_of_pos (d := 2) φ (by linarith)
  · exact (smoothedVolumeFraction_eq_zero_iff (d := 2) (h := 1) (W := W) φ x₀).mpr (by linarith)

/-! ### 2. Sign error in the deep-interior region $\mathscr{D}_i$ (Section 3, line 173) -/

/-- Concrete $\mathbb{R}^2$ counterexample to line 173 ($\mathscr{D}_i = \{\phi(\mathbf{x}) < h\}$):
for the disk of radius $2$ ($\phi(\mathbf{x}) = \|\mathbf{x}\| - 2$) and cutoff $h = 1$, the point
$\mathbf{x}_1 = (3/2, 0)$ satisfies $\phi(\mathbf{x}_1) = -1/2 < 1 = h$, yet lies inside the
near-boundary layer $-1 < \phi(\mathbf{x}_1) < 0$ and has $P(-\phi(\mathbf{x}_1)) < 1$ (violating
the deep-interior characterization $\phi(\mathbf{x}) \le -h$ of line 229). -/
theorem deepInterior_sign_counterexample :
    let W := RadialBasis.wendlandSphProfile 2 1
    let φ := diskSignedDist (d := 2) 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := mkVec2 (3 / 2) 0
    φ x₁ < 1 ∧
      (-1 < φ x₁ ∧ φ x₁ < 0) ∧
      ¬ (φ x₁ ≤ -1) ∧
      smoothedVolumeFraction 1 W φ x₁ < 1 := by
  intro W φ x₁
  have : RadialBasis.IsRadialMollifier 2 1 W :=
    RadialBasis.isRadialMollifier_wendlandSphProfile 2 zero_lt_one
  have hnorm : ‖x₁‖ = 3 / 2 := by
    have hsq : ‖x₁‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      dsimp only [x₁]
      rw [norm_sq_mkVec2]
      norm_num
    nlinarith [norm_nonneg x₁]
  have hφ : φ x₁ = -(1 / 2 : ℝ) := by
    dsimp only [φ]
    rw [diskSignedDist_def, hnorm]
    norm_num
  have hne1 : smoothedVolumeFraction 1 W φ x₁ ≠ 1 := by
    rw [ne_eq, smoothedVolumeFraction_eq_one_iff (d := 2) (h := 1) (W := W) φ x₁]
    linarith
  have hle1 : smoothedVolumeFraction 1 W φ x₁ ≤ 1 :=
    smoothedVolumeFraction_le_one (d := 2) (h := 1) (W := W) φ x₁
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, lt_of_le_of_ne hle1 hne1⟩

/-! ### 3. Bound direction on near-boundary particle volumes (Section 5.2, Eq. (33)) -/

/-- Concrete two-particle counterexample on $\mathbb{R}^2$ showing that if $v_b$ is an *upper*
bound $v_p \le v_b$ on near-boundary particle volumes (line 473) rather than a positive *lower*
bound $0 < v_b \le v_p$, the upper bound in Eq. (33) (line 485) fails strictly. -/
theorem boundaryVolume_upperBound_counterexample :
    let W := RadialBasis.wendlandSphProfile 2 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then mkVec2 0 0 else mkVec2 2 0
    let S_b : Finset (Fin 2) := {0}
    let vb : ℝ := 1
    let vc : ℝ := particleVolume W x 1
    (∀ p ∈ S_b, particleVolume W x p ≤ vb) ∧
      (∀ q ∈ (Finset.univ \ S_b), particleVolume W x q = vc) ∧
      (1 : ℝ) * 1 * (((S_b.card : ℝ) * (1 / vb) +
        ((Finset.univ \ S_b).card : ℝ) * (1 / vc))) <
        discreteVolumeSumError W x 1 1 := by
  intro W x S_b vb vc
  have : RadialBasis.IsRadialMollifier 2 1 W :=
    RadialBasis.isRadialMollifier_wendlandSphProfile 2 zero_lt_one
  have hdist01 : ‖x 0 - x 1‖ = 2 := by
    have hsq : ‖x 0 - x 1‖ ^ 2 = 2 ^ 2 := by
      have hvec : x 0 - x 1 = mkVec2 (-2) 0 := by
        ext k
        fin_cases k <;> simp [x]
      rw [hvec, norm_sq_mkVec2]
      norm_num
    nlinarith [norm_nonneg (x 0 - x 1)]
  have hw01 : W ‖x 0 - x 1‖ = 0 := by
    rw [hdist01]
    exact RadialBasis.wendlandSphProfile_of_le 2 zero_lt_one (by norm_num)
  have hw10 : W ‖x 1 - x 0‖ = 0 := by
    rw [norm_sub_rev]
    exact hw01
  have hw0 : W 0 = 7 / Real.pi := by
    dsimp only [W]
    rw [RadialBasis.wendlandSphProfile_zero, RadialBasis.wendlandSphNormConst_two]
    norm_num
  have hv0 : particleVolume W x 0 = Real.pi / 7 := by
    rw [particleVolume_def, Fin.sum_univ_two]
    simp only [sub_self, norm_zero, hw01, add_zero, hw0]
    field_simp [Real.pi_ne_zero]
  have hv1 : particleVolume W x 1 = Real.pi / 7 := by
    rw [particleVolume_def, Fin.sum_univ_two]
    simp only [sub_self, norm_zero, hw10, zero_add, hw0]
    field_simp [Real.pi_ne_zero]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hcomp : (Finset.univ \ S_b : Finset (Fin 2)) = {1} := by
    ext i
    fin_cases i <;> simp [S_b]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [S_b, Finset.mem_singleton] at hp
    subst hp
    rw [hv0]
    dsimp only [vb]
    linarith
  · intro q hq
    rw [hcomp, Finset.mem_singleton] at hq
    subst hq
    rfl
  · dsimp only [vc]
    rw [discreteVolumeSumError_def, Fin.sum_univ_two, hv0, hv1, hcomp]
    simp only [S_b, Finset.card_singleton, Nat.cast_one]
    dsimp only [vb]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (Real.pi / 7)⁻¹ * 1 * 1 + (Real.pi / 7)⁻¹ * 1 * 1 = 14 / Real.pi := by
      field_simp [hpi_ne]
      norm_num
    have h2 : (1 : ℝ) * 1 * (1 * (1 / 1) + 1 * (1 / (Real.pi / 7))) = 1 + 7 / Real.pi := by
      field_simp [hpi_ne]
    rw [h1, h2]
    have hlt_pi : (1 + 7 / Real.pi) * Real.pi < (14 / Real.pi) * Real.pi := by
      have h3 : (1 + 7 / Real.pi) * Real.pi = Real.pi + 7 := by field_simp [hpi_ne]
      have h4 : (14 / Real.pi) * Real.pi = 14 := by field_simp [hpi_ne]
      linarith
    exact lt_of_mul_lt_mul_right hlt_pi Real.pi_pos.le

end Papers.arxiv_2403_00623

end
