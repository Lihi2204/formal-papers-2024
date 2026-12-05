module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Esser, Claire Launay, Laurent
   Loosveldt, Béatrice Vedel, "Weighted tensorized fractional Brownian textures",
   arXiv:2406.03313v2, https://arxiv.org/abs/2406.03313v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete Spectral Representation Simulation for Planar Gaussian Textures

Formalization of the discrete spectral representation method on an $(M + 1) \times (M + 1)$ spatial
grid driven by a $(2M) \times (2M)$ array of independent standard complex Gaussian random variables,
parameterized by an arbitrary spectral weight $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$.

## Main declarations

* Grids and kernels: `simFreqRange`, `simFreqBox`, `simGridRange`, `simKernel`, `simPhase`,
  `simCoeff`.
* Discrete two-stage Fourier simulation operators: `simY1`, `simY2`, `simField`,
  `simRectIncrement`, `simRescaledField`, with exact double-sum spectral representations, axis
  boundary vanishing, and zero-mode insensitivity.
* Canonical $(2M) \times (2M)$ complex Gaussian sample space: `simComplexGaussianMeasure`,
  `simGaussianLaw`, `simNoiseExtend`, together with independence, rotation invariance, and
  coordinate covariance formulas.
* Statistical properties under standard Lean axioms: joint centered Gaussianity
  (`isGaussianProcess_simField`, `isGaussianProcess_simRectIncrement`,
  `isGaussianProcess_simRescaledField`), exact zero mean, exact covariance and variance formulas,
  exact stationarity in law of the discrete rectangular increment process
  (`identDistrib_simRectIncrement_simField`), vanishing odd central moments and skewness
  (`simSkewness`), and non-degeneracy (`variance_simField_pos_of_one`).

## Source correspondence

* Section 6 (`WTFBT_Gretsi.tex`, lines 281–319): discrete $(M+1)\times(M+1)$ simulation scheme
  $y_1$, $y_2$, $x = \mathrm{Re}(y_2(k_1/M, k_2/M) - y_2(0, k_2/M))$ using a $(2M \times 2M)$ array
  $W$ of independent standard complex Gaussian random variables.
* Table 1 (`WTFBT_Gretsi.tex`, lines 297–318): theoretical mean and skewness (zero) for the
  simulated field, its rectangular increments, and its rescaled field.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Real Complex

namespace Papers.arxiv_2406_03313

/-! ### 1. Discrete frequency and spatial grids -/

section Grids

/-- Discrete frequency index set $\{-M + 1, \dots, M\} \subset \mathbb{Z}$ of cardinality $2M$. -/
def simFreqRange (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)

theorem simFreqRange_def (M : ℕ) :
    simFreqRange M = Finset.Icc (-(M : ℤ) + 1) (M : ℤ) := rfl

@[simp, grind =]
theorem mem_simFreqRange {M : ℕ} {n : ℤ} :
    n ∈ simFreqRange M ↔ -(M : ℤ) + 1 ≤ n ∧ n ≤ (M : ℤ) := by
  simp [simFreqRange_def]

@[simp, grind =]
theorem card_simFreqRange (M : ℕ) : (simFreqRange M).card = 2 * M := by
  rw [simFreqRange_def, Int.card_Icc]
  omega

@[simp]
theorem simFreqRange_zero : simFreqRange 0 = ∅ := by
  ext n
  simp only [mem_simFreqRange, CharP.cast_eq_zero, neg_zero, zero_add, Finset.notMem_empty,
    iff_false, not_and, not_le]
  omega

theorem zero_mem_simFreqRange {M : ℕ} (hM : 1 ≤ M) : (0 : ℤ) ∈ simFreqRange M := by
  rw [mem_simFreqRange]
  omega

theorem one_mem_simFreqRange {M : ℕ} (hM : 1 ≤ M) : (1 : ℤ) ∈ simFreqRange M := by
  rw [mem_simFreqRange]
  omega

theorem simFreqRange_nonempty {M : ℕ} (hM : 1 ≤ M) : (simFreqRange M).Nonempty :=
  ⟨1, one_mem_simFreqRange hM⟩

/-- Two-dimensional discrete frequency box $\{-M + 1, \dots, M\}^2 \subset \mathbb{Z}^2$ of size
$(2M) \times (2M)$. -/
def simFreqBox (M : ℕ) : Finset (ℤ × ℤ) := simFreqRange M ×ˢ simFreqRange M

theorem simFreqBox_def (M : ℕ) :
    simFreqBox M = simFreqRange M ×ˢ simFreqRange M := rfl

@[simp, grind =]
theorem mem_simFreqBox {M : ℕ} {p : ℤ × ℤ} :
    p ∈ simFreqBox M ↔ p.1 ∈ simFreqRange M ∧ p.2 ∈ simFreqRange M := by
  simp [simFreqBox_def]

@[simp, grind =]
theorem card_simFreqBox (M : ℕ) : (simFreqBox M).card = 4 * M ^ 2 := by
  rw [simFreqBox_def, Finset.card_product, card_simFreqRange]
  ring

/-- Spatial grid index set $\{0, \dots, M\} \subset \mathbb{N}$ of cardinality $M + 1$. -/
def simGridRange (M : ℕ) : Finset ℕ := Finset.Icc 0 M

theorem simGridRange_def (M : ℕ) : simGridRange M = Finset.Icc 0 M := rfl

@[simp, grind =]
theorem mem_simGridRange {M k : ℕ} : k ∈ simGridRange M ↔ k ≤ M := by
  simp [simGridRange_def]

@[simp, grind =]
theorem card_simGridRange (M : ℕ) : (simGridRange M).card = M + 1 := by
  simp [simGridRange_def, Nat.card_Icc]

end Grids

/-! ### 2. Discrete spectral simulation operators -/

section SimulationOperators

/-- Discrete harmonizable kernel
$\pi (e^{-2 i \pi n_1 k_1 / (2 M)} - 1)(e^{-2 i \pi n_2 k_2 / (2 M)} - 1)$
arising from the two-stage discrete Fourier transform and origin subtraction. -/
def simKernel (M : ℕ) (k₁ k₂ : ℕ) (n₁ n₂ : ℤ) : ℂ :=
  (Real.pi : ℂ) *
    (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
    (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1)

theorem simKernel_def (M : ℕ) (k₁ k₂ : ℕ) (n₁ n₂ : ℤ) :
    simKernel M k₁ k₂ n₁ n₂ =
      (Real.pi : ℂ) *
        (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
        (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1) := rfl

@[simp, grind =]
theorem simKernel_zero_left (M k₂ : ℕ) (n₁ n₂ : ℤ) : simKernel M 0 k₂ n₁ n₂ = 0 := by
  simp [simKernel_def]

@[simp, grind =]
theorem simKernel_zero_right (M k₁ : ℕ) (n₁ n₂ : ℤ) : simKernel M k₁ 0 n₁ n₂ = 0 := by
  simp [simKernel_def]

@[simp, grind =]
theorem simKernel_freq_zero_left (M k₁ k₂ : ℕ) (n₂ : ℤ) :
    simKernel M k₁ k₂ 0 n₂ = 0 := by
  simp [simKernel_def]

@[simp, grind =]
theorem simKernel_freq_zero_right (M k₁ k₂ : ℕ) (n₁ : ℤ) :
    simKernel M k₁ k₂ n₁ 0 = 0 := by
  simp [simKernel_def]

/-- For positive grid resolution $M > 0$, the discrete kernel simplifies to the evaluated
harmonizable kernel at spatial coordinates $(k_1 / M, k_2 / M)$ and frequencies
$(\pi n_1, \pi n_2)$ (with negative Fourier sign convention). -/
theorem simKernel_eq_of_pos {M : ℕ} (hM : 0 < M) (k₁ k₂ : ℕ) (n₁ n₂ : ℤ) :
    simKernel M k₁ k₂ n₁ n₂ =
      (Real.pi : ℂ) *
        (Complex.exp (-Complex.I * (Real.pi * n₁) * ((k₁ : ℝ) / M)) - 1) *
        (Complex.exp (-Complex.I * (Real.pi * n₂) * ((k₂ : ℝ) / M)) - 1) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [simKernel_def]
  congr 2
  · congr 2; push_cast; field_simp [hM0]
  · congr 2; push_cast; field_simp [hM0]

/-- Weighted discrete kernel coefficient
$\mathrm{simKernel}(M, k_1, k_2, p_1, p_2) \, g(\pi p_1, \pi p_2)$. -/
def simCoeff (M : ℕ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) (p : ℤ × ℤ) : ℂ :=
  simKernel M k₁ k₂ p.1 p.2 * (g (Real.pi * p.1, Real.pi * p.2) : ℂ)

theorem simCoeff_def (M : ℕ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) (p : ℤ × ℤ) :
    simCoeff M g k₁ k₂ p =
      simKernel M k₁ k₂ p.1 p.2 * (g (Real.pi * p.1, Real.pi * p.2) : ℂ) := rfl

@[simp, grind =]
theorem simCoeff_zero_left (M : ℕ) (g : ℝ × ℝ → ℝ) (k₂ : ℕ) (p : ℤ × ℤ) :
    simCoeff M g 0 k₂ p = 0 := by
  simp [simCoeff_def]

@[simp, grind =]
theorem simCoeff_zero_right (M : ℕ) (g : ℝ × ℝ → ℝ) (k₁ : ℕ) (p : ℤ × ℤ) :
    simCoeff M g k₁ 0 p = 0 := by
  simp [simCoeff_def]

/-- First-stage 1D discrete Fourier transform along the second coordinate:
$y_1(n_1, k_2 / M) = \sum_{n_2 = -M+1}^M W(n_1, n_2) g(\pi n_1, \pi n_2)
e^{-2 i \pi n_2 k_2 / (2 M)}$. -/
def simY1 (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (n₁ : ℤ) (k₂ : ℕ) : ℂ :=
  ∑ n₂ ∈ simFreqRange M,
    W (n₁, n₂) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) *
      Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M))

theorem simY1_def (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (n₁ : ℤ) (k₂ : ℕ) :
    simY1 M W g n₁ k₂ =
      ∑ n₂ ∈ simFreqRange M,
        W (n₁, n₂) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) *
          Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) := rfl

@[simp, grind =]
theorem simY1_zero (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (n₁ : ℤ) :
    simY1 M W g n₁ 0 =
      ∑ n₂ ∈ simFreqRange M, W (n₁, n₂) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) := by
  simp [simY1_def]

theorem simY1_eq_of_pos {M : ℕ} (hM : 0 < M) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (n₁ : ℤ) (k₂ : ℕ) :
    simY1 M W g n₁ k₂ =
      ∑ n₂ ∈ simFreqRange M,
        W (n₁, n₂) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) *
          Complex.exp (-Complex.I * (Real.pi * n₂) * ((k₂ : ℝ) / M)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [simY1_def]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  congr 2
  push_cast
  field_simp [hM0]

theorem simY1_sub_zero (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (n₁ : ℤ) (k₂ : ℕ) :
    simY1 M W g n₁ k₂ - simY1 M W g n₁ 0 =
      ∑ n₂ ∈ simFreqRange M,
        W (n₁, n₂) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) *
          (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1) := by
  rw [simY1_def, simY1_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n₂ _ ↦ by ring

/-- Second-stage 1D discrete Fourier transform along the first coordinate:
$y_2(k_1 / M, k_2 / M) = \pi \sum_{n_1 = -M+1}^M (y_1(n_1, k_2 / M) - y_1(n_1, 0))
e^{-2 i \pi n_1 k_1 / (2 M)}$. -/
def simY2 (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) : ℂ :=
  (Real.pi : ℂ) *
    ∑ n₁ ∈ simFreqRange M,
      (simY1 M W g n₁ k₂ - simY1 M W g n₁ 0) *
        Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M))

theorem simY2_def (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simY2 M W g k₁ k₂ =
      (Real.pi : ℂ) *
        ∑ n₁ ∈ simFreqRange M,
          (simY1 M W g n₁ k₂ - simY1 M W g n₁ 0) *
            Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) := rfl

@[simp, grind =]
theorem simY2_zero_right (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ : ℕ) :
    simY2 M W g k₁ 0 = 0 := by
  simp [simY2_def]

theorem simY2_sub_zero_left (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simY2 M W g k₁ k₂ - simY2 M W g 0 k₂ =
      ∑ n₁ ∈ simFreqRange M, ∑ n₂ ∈ simFreqRange M,
        simCoeff M g k₁ k₂ (n₁, n₂) * W (n₁, n₂) := by
  rw [simY2_def, simY2_def, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Complex.exp_zero, mul_one]
  rw [simY1_sub_zero, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [simCoeff_def, simKernel_def]
  ring

theorem simY2_sub_zero_left_box (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simY2 M W g k₁ k₂ - simY2 M W g 0 k₂ =
      ∑ p ∈ simFreqBox M, simCoeff M g k₁ k₂ p * W p := by
  rw [simY2_sub_zero_left, simFreqBox_def, Finset.sum_product]

theorem simY2_sub_zero_left_eq_of_pos {M : ℕ} (hM : 0 < M) (W : ℤ × ℤ → ℂ)
    (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simY2 M W g k₁ k₂ - simY2 M W g 0 k₂ =
      (Real.pi : ℂ) * ∑ n₁ ∈ simFreqRange M, ∑ n₂ ∈ simFreqRange M,
        W (n₁, n₂) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) *
          (Complex.exp (-Complex.I * (Real.pi * n₁) * ((k₁ : ℝ) / M)) - 1) *
          (Complex.exp (-Complex.I * (Real.pi * n₂) * ((k₂ : ℝ) / M)) - 1) := by
  rw [simY2_sub_zero_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [simCoeff_def, simKernel_eq_of_pos hM]
  ring

/-- Discrete simulated random field on the $(M + 1) \times (M + 1)$ grid:
$x(k_1 / M, k_2 / M) = \mathrm{Re}(y_2(k_1 / M, k_2 / M) - y_2(0, k_2 / M))$. -/
def simField (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) : ℝ :=
  (simY2 M W g k₁ k₂ - simY2 M W g 0 k₂).re

theorem simField_def (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simField M W g k₁ k₂ = (simY2 M W g k₁ k₂ - simY2 M W g 0 k₂).re := rfl

theorem simField_eq_sum_box (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simField M W g k₁ k₂ =
      ∑ p ∈ simFreqBox M, (simCoeff M g k₁ k₂ p * W p).re := by
  rw [simField_def, simY2_sub_zero_left_box, Complex.re_sum]

theorem simField_eq_double_sum (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simField M W g k₁ k₂ =
      ∑ n₁ ∈ simFreqRange M, ∑ n₂ ∈ simFreqRange M,
        (simCoeff M g k₁ k₂ (n₁, n₂) * W (n₁, n₂)).re := by
  rw [simField_eq_sum_box, simFreqBox_def, Finset.sum_product]

@[simp, grind =]
theorem simField_zero_left (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₂ : ℕ) :
    simField M W g 0 k₂ = 0 := by
  simp [simField_def]

@[simp, grind =]
theorem simField_zero_right (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (k₁ : ℕ) :
    simField M W g k₁ 0 = 0 := by
  simp [simField_def]

/-- The simulated field is insensitive to the Gaussian noise values on the frequency axes
$n_1 = 0$ or $n_2 = 0$. -/
theorem simField_congr_off_axes {M : ℕ} {W₁ W₂ : ℤ × ℤ → ℂ} (g : ℝ × ℝ → ℝ)
    (k₁ k₂ : ℕ) (hW : ∀ p ∈ simFreqBox M, p.1 ≠ 0 → p.2 ≠ 0 → W₁ p = W₂ p) :
    simField M W₁ g k₁ k₂ = simField M W₂ g k₁ k₂ := by
  rw [simField_eq_sum_box, simField_eq_sum_box]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hp1 : p.1 = 0
  · simp [simCoeff_def, hp1]
  · by_cases hp2 : p.2 = 0
    · simp [simCoeff_def, hp2]
    · rw [hW p hp hp1 hp2]

/-- The simulated field depends on the weight $g$ only at non-axis frequency grid points
$(\pi n_1, \pi n_2)$ with $n_1 \neq 0$ and $n_2 \neq 0$. -/
theorem simField_congr_weight_off_axes {M : ℕ} (W : ℤ × ℤ → ℂ) {g₁ g₂ : ℝ × ℝ → ℝ}
    (k₁ k₂ : ℕ)
    (hg : ∀ p ∈ simFreqBox M, p.1 ≠ 0 → p.2 ≠ 0 →
      g₁ (Real.pi * p.1, Real.pi * p.2) = g₂ (Real.pi * p.1, Real.pi * p.2)) :
    simField M W g₁ k₁ k₂ = simField M W g₂ k₁ k₂ := by
  rw [simField_eq_sum_box, simField_eq_sum_box]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hp1 : p.1 = 0
  · simp [simCoeff_def, hp1]
  · by_cases hp2 : p.2 = 0
    · simp [simCoeff_def, hp2]
    · rw [simCoeff_def, simCoeff_def, hg p hp hp1 hp2]

end SimulationOperators

/-! ### 3. Discrete rectangular increments and rescaled fields -/

section IncrementsAndScaling

/-- Discrete rectangular increment of `simField` with step $(h_1, h_2)$ and base $(k_1, k_2)$:
$X(h_1 + k_1, h_2 + k_2) - X(k_1, h_2 + k_2) - X(h_1 + k_1, k_2) + X(k_1, k_2)$. -/
def simRectIncrement (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ k₁ k₂ : ℕ) : ℝ :=
  simField M W g (h₁ + k₁) (h₂ + k₂) - simField M W g k₁ (h₂ + k₂) -
    simField M W g (h₁ + k₁) k₂ + simField M W g k₁ k₂

theorem simRectIncrement_def (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ k₁ k₂ : ℕ) :
    simRectIncrement M W g h₁ h₂ k₁ k₂ =
      simField M W g (h₁ + k₁) (h₂ + k₂) - simField M W g k₁ (h₂ + k₂) -
        simField M W g (h₁ + k₁) k₂ + simField M W g k₁ k₂ := rfl

@[simp, grind =]
theorem simRectIncrement_zero_base (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ : ℕ) :
    simRectIncrement M W g h₁ h₂ 0 0 = simField M W g h₁ h₂ := by
  simp [simRectIncrement_def]

@[simp, grind =]
theorem simRectIncrement_zero_left (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (h₂ k₁ k₂ : ℕ) :
    simRectIncrement M W g 0 h₂ k₁ k₂ = 0 := by
  simp [simRectIncrement_def]

@[simp, grind =]
theorem simRectIncrement_zero_right (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (h₁ k₁ k₂ : ℕ) :
    simRectIncrement M W g h₁ 0 k₁ k₂ = 0 := by
  simp [simRectIncrement_def]

/-- Unimodular frequency phase shift $e^{-2 i \pi (p_1 k_1 + p_2 k_2) / (2 M)}$ associated
with translating the base point of a discrete rectangular increment to $(k_1, k_2)$. -/
def simPhase (M k₁ k₂ : ℕ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp
    (-(2 * Complex.I * Real.pi * p.1 * k₁) / (2 * M) -
      (2 * Complex.I * Real.pi * p.2 * k₂) / (2 * M))

theorem simPhase_def (M k₁ k₂ : ℕ) (p : ℤ × ℤ) :
    simPhase M k₁ k₂ p =
      Complex.exp
        (-(2 * Complex.I * Real.pi * p.1 * k₁) / (2 * M) -
          (2 * Complex.I * Real.pi * p.2 * k₂) / (2 * M)) := rfl

@[simp, grind =]
theorem norm_simPhase (M k₁ k₂ : ℕ) (p : ℤ × ℤ) : ‖simPhase M k₁ k₂ p‖ = 1 := by
  rw [simPhase_def]
  have hrew :
      -(2 * Complex.I * Real.pi * p.1 * k₁) / (2 * M) -
          (2 * Complex.I * Real.pi * p.2 * k₂) / (2 * M) =
        ((-Real.pi * p.1 * k₁ / M - Real.pi * p.2 * k₂ / M : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma simKernel_rect (M h₁ h₂ k₁ k₂ : ℕ) (n₁ n₂ : ℤ) :
    simKernel M (h₁ + k₁) (h₂ + k₂) n₁ n₂ - simKernel M k₁ (h₂ + k₂) n₁ n₂ -
        simKernel M (h₁ + k₁) k₂ n₁ n₂ + simKernel M k₁ k₂ n₁ n₂ =
      simKernel M h₁ h₂ n₁ n₂ * simPhase M k₁ k₂ (n₁, n₂) := by
  have hadd₁ :
      -(2 * Complex.I * Real.pi * n₁ * ((h₁ + k₁ : ℕ) : ℂ)) / (2 * M) =
        -(2 * Complex.I * Real.pi * n₁ * h₁) / (2 * M) +
          -(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M) := by
    push_cast; ring
  have hadd₂ :
      -(2 * Complex.I * Real.pi * n₂ * ((h₂ + k₂ : ℕ) : ℂ)) / (2 * M) =
        -(2 * Complex.I * Real.pi * n₂ * h₂) / (2 * M) +
          -(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M) := by
    push_cast; ring
  have hphase :
      (-(2 * Complex.I * Real.pi * ((n₁, n₂).1 : ℂ) * k₁) / (2 * M) -
        (2 * Complex.I * Real.pi * ((n₁, n₂).2 : ℂ) * k₂) / (2 * M)) =
        -(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M) +
          -(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M) := by
    dsimp; ring
  rw [simKernel_def, simKernel_def, simKernel_def, simKernel_def, simKernel_def, simPhase_def]
  rw [hadd₁, hadd₂, hphase, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

/-- A discrete rectangular increment of `simField` equals `simField` evaluated on the
phase-shifted complex noise `fun p ↦ simPhase M k₁ k₂ p * W p`. -/
theorem simRectIncrement_eq_simField_phase (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ k₁ k₂ : ℕ) :
    simRectIncrement M W g h₁ h₂ k₁ k₂ =
      simField M (fun p ↦ simPhase M k₁ k₂ p * W p) g h₁ h₂ := by
  rw [simRectIncrement_def, simField_eq_sum_box, simField_eq_sum_box, simField_eq_sum_box,
    simField_eq_sum_box, simField_eq_sum_box]
  rw [← Complex.re_sum, ← Complex.re_sum, ← Complex.re_sum, ← Complex.re_sum, ← Complex.re_sum]
  rw [← Complex.sub_re, ← Complex.sub_re, ← Complex.add_re]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hk := simKernel_rect M h₁ h₂ k₁ k₂ p.1 p.2
  simp only [simCoeff_def]
  linear_combination (g (Real.pi * p.1, Real.pi * p.2) : ℂ) * W p * hk

/-- Rescaled discrete simulated field $a^{-2H} x(k_1 / M, k_2 / M)$ for scaling parameter $a$ and
Hurst parameter $H$. -/
def simRescaledField (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (a H : ℝ)
    (k₁ k₂ : ℕ) : ℝ :=
  a ^ (-2 * H) * simField M W g k₁ k₂

theorem simRescaledField_def (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (a H : ℝ)
    (k₁ k₂ : ℕ) :
    simRescaledField M W g a H k₁ k₂ = a ^ (-2 * H) * simField M W g k₁ k₂ := rfl

@[simp, grind =]
theorem simRescaledField_one (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (H : ℝ)
    (k₁ k₂ : ℕ) :
    simRescaledField M W g 1 H k₁ k₂ = simField M W g k₁ k₂ := by
  simp [simRescaledField_def]

@[simp, grind =]
theorem simRescaledField_zero_left (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (a H : ℝ)
    (k₂ : ℕ) :
    simRescaledField M W g a H 0 k₂ = 0 := by
  simp [simRescaledField_def]

@[simp, grind =]
theorem simRescaledField_zero_right (M : ℕ) (W : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℝ) (a H : ℝ)
    (k₁ : ℕ) :
    simRescaledField M W g a H k₁ 0 = 0 := by
  simp [simRescaledField_def]

end IncrementsAndScaling

/-! ### 4. Canonical `(2M) × (2M)` independent complex Gaussian noise model -/

section ComplexGaussianSpace

/-- Isotropic complex Gaussian measure on $\mathbb{C}$ whose real and imaginary parts are
independent $\mathcal{N}(0, \sigma^2)$ random variables. Taking $\sigma = 1$ gives unit
componentwise real/imaginary variance, while $\sigma = 1 / \sqrt{2}$ gives unit total second moment
$\mathbb{E}[|Z|^2] = 1$. -/
def simComplexGaussianMeasure (σ : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 (σ ^ 2)).prod (gaussianReal 0 (σ ^ 2))).map
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

theorem simComplexGaussianMeasure_def (σ : ℝ≥0) :
    simComplexGaussianMeasure σ =
      ((gaussianReal 0 (σ ^ 2)).prod (gaussianReal 0 (σ ^ 2))).map
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := rfl

/-- `simComplexGaussianMeasure σ` is a Gaussian measure on `ℂ`. -/
instance isGaussian_simComplexGaussianMeasure (σ : ℝ≥0) :
    IsGaussian (simComplexGaussianMeasure σ) := by
  rw [simComplexGaussianMeasure_def]
  exact ProbabilityTheory.isGaussian_map (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

/-- `simComplexGaussianMeasure σ` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_simComplexGaussianMeasure (σ : ℝ≥0) :
    IsProbabilityMeasure (simComplexGaussianMeasure σ) :=
  inferInstance

theorem hasLaw_re_simComplexGaussianMeasure (σ : ℝ≥0) :
    HasLaw Complex.re (gaussianReal 0 (σ ^ 2)) (simComplexGaussianMeasure σ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [simComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      Complex.re ∘ ⇑(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) = Prod.fst := by
    ext p; simp [Complex.equivRealProdCLM_symm_apply]
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

theorem hasLaw_im_simComplexGaussianMeasure (σ : ℝ≥0) :
    HasLaw Complex.im (gaussianReal 0 (σ ^ 2)) (simComplexGaussianMeasure σ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [simComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      Complex.im ∘ ⇑(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) = Prod.snd := by
    ext p; simp [Complex.equivRealProdCLM_symm_apply]
  rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]

theorem indepFun_re_im_simComplexGaussianMeasure (σ : ℝ≥0) :
    IndepFun Complex.re Complex.im (simComplexGaussianMeasure σ) := by
  rw [indepFun_iff_hasLaw_prodMk_prod (hasLaw_re_simComplexGaussianMeasure σ)
    (hasLaw_im_simComplexGaussianMeasure σ)]
  refine ⟨by fun_prop, ?_⟩
  rw [simComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      (fun g : ℂ ↦ (g.re, g.im)) ∘
        ⇑(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) = id := by
    ext p <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [hcomp, Measure.map_id]

theorem hasLaw_mul_re_simComplexGaussianMeasure (σ : ℝ≥0) (z : ℂ) :
    HasLaw (fun g : ℂ ↦ (z * g).re) (gaussianReal 0 (‖z‖₊ ^ 2 * σ ^ 2))
      (simComplexGaussianMeasure σ) := by
  have hsum := gaussianReal_add_gaussianReal_of_indepFun
    ((indepFun_re_im_simComplexGaussianMeasure σ).comp (measurable_const_mul z.re)
      (measurable_const_mul (-z.im)))
    (gaussianReal_const_mul (hasLaw_re_simComplexGaussianMeasure σ) z.re)
    (gaussianReal_const_mul (hasLaw_im_simComplexGaussianMeasure σ) (-z.im))
  have hfn : (fun x ↦ z.re * x) ∘ Complex.re + (fun x ↦ -z.im * x) ∘ Complex.im =
      fun g : ℂ ↦ (z * g).re := by
    ext g; simp [Complex.mul_re]; ring
  have hvar : NNReal.mk (z.re ^ 2) (sq_nonneg _) * σ ^ 2 +
      NNReal.mk ((-z.im) ^ 2) (sq_nonneg _) * σ ^ 2 = ‖z‖₊ ^ 2 * σ ^ 2 := by
    rw [← NNReal.coe_inj]
    push_cast
    rw [← add_mul, neg_sq, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hfn, mul_zero, mul_zero, add_zero, hvar] at hsum
  exact ⟨by fun_prop, hsum⟩

/-- Expectation of `g ↦ (z * g).re` under `simComplexGaussianMeasure σ` equals zero. -/
theorem integral_mul_re_simComplexGaussianMeasure (σ : ℝ≥0) (z : ℂ) :
    ∫ g : ℂ, (z * g).re ∂(simComplexGaussianMeasure σ) = 0 := by
  rw [(hasLaw_mul_re_simComplexGaussianMeasure σ z).integral_eq, integral_id_gaussianReal]

/-- Variance of `g ↦ (z * g).re` under `simComplexGaussianMeasure σ` equals `σ² ‖z‖²`. -/
theorem variance_mul_re_simComplexGaussianMeasure (σ : ℝ≥0) (z : ℂ) :
    Var[fun g : ℂ ↦ (z * g).re; simComplexGaussianMeasure σ] = (σ : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  rw [← variance_id_map (by fun_prop), (hasLaw_mul_re_simComplexGaussianMeasure σ z).map_eq,
    variance_id_gaussianReal]
  push_cast
  ring

theorem covariance_mul_re_simComplexGaussianMeasure (σ : ℝ≥0) (z₁ z₂ : ℂ) :
    cov[fun g : ℂ ↦ (z₁ * g).re, fun g : ℂ ↦ (z₂ * g).re; simComplexGaussianMeasure σ] =
      (σ : ℝ) ^ 2 * (z₁ * star z₂).re := by
  let ν := gaussianReal 0 (σ ^ 2)
  have hcov : cov[fun g : ℂ ↦ (z₁ * g).re, fun g : ℂ ↦ (z₂ * g).re; simComplexGaussianMeasure σ] =
      ∫ g : ℂ, (z₁ * g).re * (z₂ * g).re ∂(simComplexGaussianMeasure σ) := by
    rw [covariance_eq_sub
      ((hasLaw_mul_re_simComplexGaussianMeasure σ z₁).hasGaussianLaw.memLp_two)
      ((hasLaw_mul_re_simComplexGaussianMeasure σ z₂).hasGaussianLaw.memLp_two)]
    simp only [integral_mul_re_simComplexGaussianMeasure, mul_zero, sub_zero]
    rfl
  rw [hcov, simComplexGaussianMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hexp :
      (fun p : ℝ × ℝ ↦
        (z₁ * (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p).re *
          (z₂ * (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p).re) =
        fun p : ℝ × ℝ ↦
          (z₁.re * z₂.re) * p.1 ^ 2 + (z₁.im * z₂.im) * p.2 ^ 2 -
            (z₁.re * z₂.im + z₁.im * z₂.re) * (p.1 * p.2) := by
    ext p
    have hsymm :
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p =
          (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
      Complex.equivRealProdCLM_symm_apply p
    rw [hsymm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    ring
  have h1m : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (ν.prod ν) :=
    (memLp_id_gaussianReal 2).comp_fst ν
  have h2m : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (ν.prod ν) :=
    (memLp_id_gaussianReal 2).comp_snd ν
  have h1sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ν.prod ν) := h1m.integrable_sq
  have h2sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ν.prod ν) := h2m.integrable_sq
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (ν.prod ν) := h1m.integrable_mul h2m
  have hi1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(ν.prod ν) = (σ : ℝ) ^ 2 := by
    rw [integral_fun_fst (fun x ↦ x ^ 2), TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hi2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(ν.prod ν) = (σ : ℝ) ^ 2 := by
    rw [integral_fun_snd (fun x ↦ x ^ 2), TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hi12 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(ν.prod ν) = 0 := by
    rw [integral_prod_mul (L := ℝ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      integral_id_gaussianReal, mul_zero]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦
      (z₁.re * z₂.re) * p.1 ^ 2 + (z₁.im * z₂.im) * p.2 ^ 2) (ν.prod ν) :=
    (h1sq.const_mul _).add (h2sq.const_mul _)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦
      (z₁.re * z₂.im + z₁.im * z₂.re) * (p.1 * p.2)) (ν.prod ν) :=
    h12.const_mul _
  change ∫ x : ℝ × ℝ,
      (z₁ * (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) x).re *
        (z₂ * (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) x).re ∂(ν.prod ν) = _
  rw [hexp, integral_sub hint1 hint2,
    integral_add (h1sq.const_mul _) (h2sq.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hi1, hi2, hi12]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem integral_norm_sq_simComplexGaussianMeasure (σ : ℝ≥0) :
    ∫ g : ℂ, ‖g‖ ^ 2 ∂(simComplexGaussianMeasure σ) = 2 * (σ : ℝ) ^ 2 := by
  have h1 : Integrable (fun g : ℂ ↦ g.re ^ 2) (simComplexGaussianMeasure σ) := by
    simpa using
      ((hasLaw_mul_re_simComplexGaussianMeasure σ 1).hasGaussianLaw.memLp_two).integrable_sq
  have h2 : Integrable (fun g : ℂ ↦ g.im ^ 2) (simComplexGaussianMeasure σ) := by
    simpa [Complex.mul_re] using
      ((hasLaw_mul_re_simComplexGaussianMeasure σ
        (-Complex.I)).hasGaussianLaw.memLp_two).integrable_sq
  have hrew : (fun g : ℂ ↦ ‖g‖ ^ 2) = fun g : ℂ ↦ g.re ^ 2 + g.im ^ 2 := by
    ext g; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : ∫ g : ℂ, g.re ^ 2 ∂(simComplexGaussianMeasure σ) = (σ : ℝ) ^ 2 := by
    change ∫ g : ℂ, ((fun x : ℝ ↦ x ^ 2) ∘ Complex.re) g ∂(simComplexGaussianMeasure σ) = _
    rw [(hasLaw_re_simComplexGaussianMeasure σ).integral_comp (by fun_prop),
      TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have him : ∫ g : ℂ, g.im ^ 2 ∂(simComplexGaussianMeasure σ) = (σ : ℝ) ^ 2 := by
    change ∫ g : ℂ, ((fun x : ℝ ↦ x ^ 2) ∘ Complex.im) g ∂(simComplexGaussianMeasure σ) = _
    rw [(hasLaw_im_simComplexGaussianMeasure σ).integral_comp (by fun_prop),
      TauCeti.Probability.integral_sq_gaussianReal]
    simp
  rw [hrew, integral_add h1 h2, hre, him, two_mul]

private lemma strongDual_complex_eq_mul_re (L : StrongDual ℝ ℂ) :
    ∃ c : ℂ, ∀ z : ℂ, L z = (c * z).re := by
  refine ⟨(L 1 : ℂ) - (L Complex.I : ℂ) * Complex.I, fun z ↦ ?_⟩
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
    neg_mul, sub_neg_eq_add, add_zero]
  ring

/-- The isotropic complex Gaussian measure `simComplexGaussianMeasure σ` is invariant under
multiplication by any complex number of modulus `1`. -/
theorem measurePreserving_mul_of_norm_eq_one (σ : ℝ≥0) {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z)
      (simComplexGaussianMeasure σ) (simComplexGaussianMeasure σ) := by
  refine ⟨by fun_prop, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  obtain ⟨c, hc⟩ := strongDual_complex_eq_mul_re L
  have hmap : IsGaussian ((simComplexGaussianMeasure σ).map (fun z : ℂ ↦ u * z)) := by
    let M : ℂ →L[ℝ] ℂ :=
      { toFun := fun z ↦ u * z
        map_add' := fun x y ↦ mul_add u x y
        map_smul' := fun r x ↦ by simp [Algebra.smul_def, mul_left_comm] }
    change IsGaussian ((simComplexGaussianMeasure σ).map M)
    infer_instance
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have hcomp : (fun z : ℂ ↦ L (u * z)) = fun z : ℂ ↦ ((c * u) * z).re := by
    ext z; rw [hc, mul_assoc]
  have hm1 : ∫ x : ℂ, L x ∂((simComplexGaussianMeasure σ).map (fun z : ℂ ↦ u * z)) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [hcomp, integral_mul_re_simComplexGaussianMeasure]
  have hm2 : ∫ x : ℂ, L x ∂(simComplexGaussianMeasure σ) = 0 := by
    simp_rw [hc, integral_mul_re_simComplexGaussianMeasure]
  have hv1 : Var[⇑L; (simComplexGaussianMeasure σ).map (fun z : ℂ ↦ u * z)] =
      (σ : ℝ) ^ 2 * ‖c‖ ^ 2 := by
    rw [variance_map (by fun_prop) (by fun_prop)]
    change Var[fun z : ℂ ↦ L (u * z); simComplexGaussianMeasure σ] = _
    simp_rw [hcomp, variance_mul_re_simComplexGaussianMeasure, norm_mul, hu, mul_one]
  have hv2 : Var[⇑L; simComplexGaussianMeasure σ] = (σ : ℝ) ^ 2 * ‖c‖ ^ 2 := by
    change Var[fun z : ℂ ↦ L z; simComplexGaussianMeasure σ] = _
    simp_rw [hc, variance_mul_re_simComplexGaussianMeasure]
  change Complex.exp ((∫ x : ℂ, (L x : ℂ) ∂_) * Complex.I -
      (Var[⇑L; (simComplexGaussianMeasure σ).map (fun z : ℂ ↦ u * z)] : ℂ) / 2) =
    Complex.exp ((∫ x : ℂ, (L x : ℂ) ∂_) * Complex.I -
      (Var[⇑L; simComplexGaussianMeasure σ] : ℂ) / 2)
  rw [integral_complex_ofReal, integral_complex_ofReal, hm1, hm2, hv1, hv2]

/-- Canonical product probability measure for a $(2M) \times (2M)$ array of independent
isotropic complex Gaussian variables $W(n_1, n_2)$ indexed by `simFreqBox M`. -/
def simGaussianLaw (M : ℕ) (σ : ℝ≥0) : Measure (simFreqBox M → ℂ) :=
  Measure.pi (fun _ : simFreqBox M ↦ simComplexGaussianMeasure σ)

theorem simGaussianLaw_def (M : ℕ) (σ : ℝ≥0) :
    simGaussianLaw M σ = Measure.pi (fun _ : simFreqBox M ↦ simComplexGaussianMeasure σ) := rfl

/-- `simGaussianLaw M σ` is a probability measure on `simFreqBox M → ℂ`. -/
instance isProbabilityMeasure_simGaussianLaw (M : ℕ) (σ : ℝ≥0) :
    IsProbabilityMeasure (simGaussianLaw M σ) := by
  rw [simGaussianLaw_def]
  infer_instance

theorem hasLaw_eval_simGaussianLaw (M : ℕ) (σ : ℝ≥0) (p : simFreqBox M) :
    HasLaw (fun ω : simFreqBox M → ℂ ↦ ω p) (simComplexGaussianMeasure σ)
      (simGaussianLaw M σ) := by
  refine ⟨(measurable_pi_apply p).aemeasurable, ?_⟩
  rw [simGaussianLaw_def]
  exact (measurePreserving_eval (fun _ : simFreqBox M ↦ simComplexGaussianMeasure σ) p).map_eq

theorem iIndepFun_eval_simGaussianLaw (M : ℕ) (σ : ℝ≥0) :
    iIndepFun (fun p (ω : simFreqBox M → ℂ) ↦ ω p) (simGaussianLaw M σ) := by
  rw [simGaussianLaw_def]
  exact iIndepFun_pi (X := fun (_ : simFreqBox M) (z : ℂ) ↦ z) (fun _ ↦ measurable_id.aemeasurable)

theorem isGaussianProcess_eval_simGaussianLaw (M : ℕ) (σ : ℝ≥0) :
    IsGaussianProcess (fun p (ω : simFreqBox M → ℂ) ↦ ω p) (simGaussianLaw M σ) where
  hasGaussianLaw I := by
    have h1 : ∀ i : I, HasGaussianLaw (fun ω : simFreqBox M → ℂ ↦ ω i.1) (simGaussianLaw M σ) :=
      fun i ↦ (hasLaw_eval_simGaussianLaw M σ i.1).hasGaussianLaw
    have h2 : iIndepFun (fun (i : I) (ω : simFreqBox M → ℂ) ↦ ω i.1) (simGaussianLaw M σ) :=
      (iIndepFun_eval_simGaussianLaw M σ).precomp Subtype.coe_injective
    simpa [Finset.restrict_def] using h2.hasGaussianLaw h1

/-- Multiplying each complex Gaussian entry of `simGaussianLaw M σ` by a deterministic unit-modulus
factor preserves the joint law. -/
theorem measurePreserving_mul_simGaussianLaw (M : ℕ) (σ : ℝ≥0)
    {u : simFreqBox M → ℂ} (hu : ∀ p, ‖u p‖ = 1) :
    MeasurePreserving (fun ω p ↦ u p * ω p) (simGaussianLaw M σ) (simGaussianLaw M σ) := by
  rw [simGaussianLaw_def]
  exact measurePreserving_pi _ _ fun p ↦ measurePreserving_mul_of_norm_eq_one σ (hu p)

/-- Zero-extended $(2M) \times (2M)$ Gaussian noise array on $\mathbb{Z} \times \mathbb{Z}$. -/
def simNoiseExtend (M : ℕ) (ω : simFreqBox M → ℂ) : ℤ × ℤ → ℂ :=
  fun p ↦ if hp : p ∈ simFreqBox M then ω ⟨p, hp⟩ else 0

theorem simNoiseExtend_def (M : ℕ) (ω : simFreqBox M → ℂ) :
    simNoiseExtend M ω = fun p ↦ if hp : p ∈ simFreqBox M then ω ⟨p, hp⟩ else 0 := rfl

@[simp, grind =]
theorem simNoiseExtend_of_mem {M : ℕ} (ω : simFreqBox M → ℂ) {p : ℤ × ℤ}
    (hp : p ∈ simFreqBox M) :
    simNoiseExtend M ω p = ω ⟨p, hp⟩ :=
  dite_eq_left hp

@[simp, grind =]
theorem simNoiseExtend_of_notMem {M : ℕ} (ω : simFreqBox M → ℂ) {p : ℤ × ℤ}
    (hp : p ∉ simFreqBox M) :
    simNoiseExtend M ω p = 0 :=
  dite_eq_right hp

end ComplexGaussianSpace

/-! ### 5. Gaussianity, mean, covariance, variance, skewness, and increment stationarity -/

section MomentsAndGaussianity

private lemma simField_simNoiseExtend_eq_sum_attach (M : ℕ) (ω : simFreqBox M → ℂ)
    (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simField M (simNoiseExtend M ω) g k₁ k₂ =
      ∑ p : simFreqBox M, (simCoeff M g k₁ k₂ p.1 * ω p).re := by
  rw [simField_eq_sum_box]
  refine (Finset.sum_coe_sort (simFreqBox M)
    (fun p ↦ (simCoeff M g k₁ k₂ p * simNoiseExtend M ω p).re)).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [simNoiseExtend_of_mem ω p.2]

private noncomputable def simFieldLinearMap (M : ℕ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    (simFreqBox M → ℂ) →L[ℝ] ℝ :=
  ∑ p : simFreqBox M,
    { toFun := fun ω ↦ (simCoeff M g k₁ k₂ p.1 * ω p).re
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun r x ↦ by simp [Algebra.smul_def, mul_left_comm]
      cont := by fun_prop }

private lemma simFieldLinearMap_apply (M : ℕ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ)
    (ω : simFreqBox M → ℂ) :
    simFieldLinearMap M g k₁ k₂ ω = simField M (simNoiseExtend M ω) g k₁ k₂ := by
  rw [simField_simNoiseExtend_eq_sum_attach]
  simp [simFieldLinearMap]

@[fun_prop]
theorem measurable_simField (M : ℕ) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    Measurable (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂) := by
  simpa only [← simFieldLinearMap_apply] using
    (simFieldLinearMap M g k₁ k₂).continuous.measurable

/-- The discrete simulated field is a joint Gaussian process over $(k_1, k_2) \in \mathbb{N}^2$
under the canonical $(2M) \times (2M)$ independent complex Gaussian measure. -/
theorem isGaussianProcess_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) :
    IsGaussianProcess
      (fun (k : ℕ × ℕ) (ω : simFreqBox M → ℂ) ↦ simField M (simNoiseExtend M ω) g k.1 k.2)
      (simGaussianLaw M σ) := by
  refine (isGaussianProcess_eval_simGaussianLaw M σ).of_isGaussianProcess fun k ↦ ?_
  let L : (↥(Finset.univ : Finset (simFreqBox M)) → ℂ) →L[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ p : simFreqBox M, (simCoeff M g k.1 k.2 p.1 * x ⟨p, by simp⟩).re
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_left_comm, Complex.re_ofReal_mul]
      cont := by fun_prop }
  refine ⟨Finset.univ, L, fun ω ↦ ?_⟩
  rw [simField_simNoiseExtend_eq_sum_attach]
  rfl

theorem hasGaussianLaw_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    HasGaussianLaw (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂)
      (simGaussianLaw M σ) :=
  (isGaussianProcess_simField M σ g).hasGaussianLaw_eval (k₁, k₂)

theorem memLp_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂) p
      (simGaussianLaw M σ) :=
  (hasGaussianLaw_simField M σ g k₁ k₂).memLp hp

private lemma hasLaw_coord_mul_re (M : ℕ) (σ : ℝ≥0) (p : simFreqBox M) (z : ℂ) :
    HasLaw (fun ω : simFreqBox M → ℂ ↦ (z * ω p).re)
      (gaussianReal 0 (‖z‖₊ ^ 2 * σ ^ 2)) (simGaussianLaw M σ) :=
  (hasLaw_mul_re_simComplexGaussianMeasure σ z).comp (hasLaw_eval_simGaussianLaw M σ p)

/-- The theoretical mean of the discrete simulated field is identically zero. -/
@[simp]
theorem integral_simField_eq_zero (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    ∫ ω : simFreqBox M → ℂ,
      simField M (simNoiseExtend M ω) g k₁ k₂ ∂(simGaussianLaw M σ) = 0 := by
  simp_rw [simField_simNoiseExtend_eq_sum_attach]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [(hasLaw_coord_mul_re M σ p (simCoeff M g k₁ k₂ p.1)).integral_eq,
      integral_id_gaussianReal]
  · intro p _
    exact (hasLaw_coord_mul_re M σ p (simCoeff M g k₁ k₂ p.1)).hasGaussianLaw.integrable

/-- Exact covariance of the discrete simulated field between grid points `(k₁, k₂)` and
`(l₁, l₂)`. -/
theorem covariance_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ l₁ l₂ : ℕ) :
    cov[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂,
        fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g l₁ l₂;
        simGaussianLaw M σ] =
      (σ : ℝ) ^ 2 * Real.pi ^ 2 *
        ∑ n₁ ∈ simFreqRange M, ∑ n₂ ∈ simFreqRange M,
          g (Real.pi * n₁, Real.pi * n₂) ^ 2 *
            (((Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
                (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1)) *
              star ((Complex.exp (-(2 * Complex.I * Real.pi * n₁ * l₁) / (2 * M)) - 1) *
                (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * l₂) / (2 * M)) - 1))).re := by
  let Y₁ : simFreqBox M → (simFreqBox M → ℂ) → ℝ :=
    fun p ω ↦ (simCoeff M g k₁ k₂ p.1 * ω p).re
  let Y₂ : simFreqBox M → (simFreqBox M → ℂ) → ℝ :=
    fun q ω ↦ (simCoeff M g l₁ l₂ q.1 * ω q).re
  have hY₁ : ∀ p, MemLp (Y₁ p) 2 (simGaussianLaw M σ) := fun p ↦
    (hasLaw_coord_mul_re M σ p (simCoeff M g k₁ k₂ p.1)).hasGaussianLaw.memLp_two
  have hY₂ : ∀ q, MemLp (Y₂ q) 2 (simGaussianLaw M σ) := fun q ↦
    (hasLaw_coord_mul_re M σ q (simCoeff M g l₁ l₂ q.1)).hasGaussianLaw.memLp_two
  have hcov_sum :
      cov[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂,
          fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g l₁ l₂;
          simGaussianLaw M σ] =
        ∑ p : simFreqBox M, ∑ q : simFreqBox M, cov[Y₁ p, Y₂ q; simGaussianLaw M σ] := by
    simp_rw [simField_simNoiseExtend_eq_sum_attach]
    exact covariance_fun_sum_fun_sum hY₁ hY₂
  have hdiag : ∀ p : simFreqBox M,
      cov[Y₁ p, Y₂ p; simGaussianLaw M σ] =
        (σ : ℝ) ^ 2 * (simCoeff M g k₁ k₂ p.1 * star (simCoeff M g l₁ l₂ p.1)).re := by
    intro p
    have heval : MeasurePreserving (fun ω : simFreqBox M → ℂ ↦ ω p)
        (simGaussianLaw M σ) (simComplexGaussianMeasure σ) := by
      rw [simGaussianLaw_def]
      exact measurePreserving_eval _ p
    have hmap :
        cov[fun z : ℂ ↦ (simCoeff M g k₁ k₂ p.1 * z).re,
            fun z : ℂ ↦ (simCoeff M g l₁ l₂ p.1 * z).re;
            (simGaussianLaw M σ).map (fun ω : simFreqBox M → ℂ ↦ ω p)] =
          cov[Y₁ p, Y₂ p; simGaussianLaw M σ] :=
      covariance_map_fun (by fun_prop) (by fun_prop) (measurable_pi_apply p).aemeasurable
    rw [heval.map_eq] at hmap
    rw [← hmap, covariance_mul_re_simComplexGaussianMeasure]
  have hoff : ∀ p q : simFreqBox M, p ≠ q → cov[Y₁ p, Y₂ q; simGaussianLaw M σ] = 0 := by
    intro p q hpq
    have hind : IndepFun (Y₁ p) (Y₂ q) (simGaussianLaw M σ) :=
      ((iIndepFun_eval_simGaussianLaw M σ).indepFun hpq).comp
        (φ := fun z : ℂ ↦ (simCoeff M g k₁ k₂ p.1 * z).re)
        (ψ := fun z : ℂ ↦ (simCoeff M g l₁ l₂ q.1 * z).re) (by fun_prop) (by fun_prop)
    exact hind.covariance_eq_zero (hY₁ p) (hY₂ q)
  have hcollapse :
      ∑ p : simFreqBox M, ∑ q : simFreqBox M, cov[Y₁ p, Y₂ q; simGaussianLaw M σ] =
        ∑ p : simFreqBox M,
          (σ : ℝ) ^ 2 * (simCoeff M g k₁ k₂ p.1 * star (simCoeff M g l₁ l₂ p.1)).re := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun q _ hqp ↦ hoff p q hqp.symm,
      hdiag p]
  rw [hcov_sum, hcollapse, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort (simFreqBox M)
    (fun p ↦ (simCoeff M g k₁ k₂ p * star (simCoeff M g l₁ l₂ p)).re)]
  rw [simFreqBox_def, Finset.sum_product, mul_assoc]
  congr 1
  have hterm : ∀ n₁ n₂ : ℤ,
      (simCoeff M g k₁ k₂ (n₁, n₂) * star (simCoeff M g l₁ l₂ (n₁, n₂))).re =
        Real.pi ^ 2 * (g (Real.pi * n₁, Real.pi * n₂) ^ 2 *
          (((Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1)) *
            star ((Complex.exp (-(2 * Complex.I * Real.pi * n₁ * l₁) / (2 * M)) - 1) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * l₂) / (2 * M)) - 1))).re) := by
    intro n₁ n₂
    rw [simCoeff_def, simCoeff_def, simKernel_def, simKernel_def]
    set z₁ : ℂ := (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
      (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1)
    set z₂ : ℂ := (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * l₁) / (2 * M)) - 1) *
      (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * l₂) / (2 * M)) - 1)
    have hrew :
        ((Real.pi : ℂ) *
            (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
            (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1) *
            (g (Real.pi * n₁, Real.pi * n₂) : ℂ)) *
          star ((Real.pi : ℂ) *
            (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * l₁) / (2 * M)) - 1) *
            (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * l₂) / (2 * M)) - 1) *
            (g (Real.pi * n₁, Real.pi * n₂) : ℂ)) =
          ((Real.pi ^ 2 * g (Real.pi * n₁, Real.pi * n₂) ^ 2 : ℝ) : ℂ) * (z₁ * star z₂) := by
      have hmul₁ :
          (Real.pi : ℂ) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1) *
              (g (Real.pi * n₁, Real.pi * n₂) : ℂ) =
            (Real.pi : ℂ) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) * z₁ := by
        dsimp [z₁]; ring
      have hmul₂ :
          (Real.pi : ℂ) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₁ * l₁) / (2 * M)) - 1) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * l₂) / (2 * M)) - 1) *
              (g (Real.pi * n₁, Real.pi * n₂) : ℂ) =
            (Real.pi : ℂ) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) * z₂ := by
        dsimp [z₂]; ring
      have hstar :
          star ((Real.pi : ℂ) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) * z₂) =
            (Real.pi : ℂ) * (g (Real.pi * n₁, Real.pi * n₂) : ℂ) * star z₂ := by
        rw [star_mul, star_mul, Complex.star_def, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal]
        ring
      rw [hmul₁, hmul₂, hstar]
      push_cast
      ring
    rw [hrew, Complex.re_ofReal_mul, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Exact variance of the discrete simulated field at grid point `(k₁, k₂)`. -/
theorem variance_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂;
        simGaussianLaw M σ] =
      (σ : ℝ) ^ 2 * Real.pi ^ 2 *
        ∑ n₁ ∈ simFreqRange M, ∑ n₂ ∈ simFreqRange M,
          g (Real.pi * n₁, Real.pi * n₂) ^ 2 *
            ‖(Complex.exp (-(2 * Complex.I * Real.pi * n₁ * k₁) / (2 * M)) - 1) *
              (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * k₂) / (2 * M)) - 1)‖ ^ 2 := by
  rw [← covariance_self (measurable_simField M g k₁ k₂).aemeasurable, covariance_simField]
  congr 1
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For positive grid resolution `M > 0`, the variance formula uses the scaled frequencies
`(k₁ : ℝ) / M` and `(k₂ : ℝ) / M`. -/
theorem variance_simField_eq_of_pos {M : ℕ} (hM : 0 < M) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (k₁ k₂ : ℕ) :
    Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂;
        simGaussianLaw M σ] =
      (σ : ℝ) ^ 2 * Real.pi ^ 2 *
        ∑ n₁ ∈ simFreqRange M, ∑ n₂ ∈ simFreqRange M,
          g (Real.pi * n₁, Real.pi * n₂) ^ 2 *
            ‖(Complex.exp (-Complex.I * (Real.pi * n₁) * ((k₁ : ℝ) / M)) - 1) *
              (Complex.exp (-Complex.I * (Real.pi * n₂) * ((k₂ : ℝ) / M)) - 1)‖ ^ 2 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg (n : ℤ) (k : ℕ) :
      -(2 * Complex.I * Real.pi * n * k) / (2 * M) =
        -Complex.I * (Real.pi * n) * ((k : ℝ) / M) := by
    push_cast; field_simp [hM0]
  rw [variance_simField]
  simp_rw [harg]

theorem hasLaw_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    HasLaw (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂)
      (gaussianReal 0
        Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂;
            simGaussianLaw M σ].toNNReal)
      (simGaussianLaw M σ) := by
  refine ⟨(measurable_simField M g k₁ k₂).aemeasurable, ?_⟩
  rw [(hasGaussianLaw_simField M σ g k₁ k₂).map_eq_gaussianReal, integral_simField_eq_zero]

/-- Skewness (standardized third central moment) of a real-valued random variable `X` under `P`:
$\mathbb{E}[(X - \mathbb{E}[X])^3] / \mathrm{Var}[X]^{3/2}$ (equal to $0$ by totalization when
$\mathrm{Var}[X] = 0$). -/
def simSkewness {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  centralMoment X 3 P / (Real.sqrt Var[X; P]) ^ 3

theorem simSkewness_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    simSkewness X P = centralMoment X 3 P / (Real.sqrt Var[X; P]) ^ 3 := rfl

/-- Every odd central moment of a Gaussian random variable vanishes. -/
theorem centralMoment_two_mul_add_one_eq_zero_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (n : ℕ) :
    centralMoment X (2 * n + 1) P = 0 := by
  have hlaw : HasLaw X (gaussianReal P[X] Var[X; P].toNNReal) P :=
    ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩
  have hm : centralMoment X (2 * n + 1) P =
      centralMoment id (2 * n + 1) (gaussianReal P[X] Var[X; P].toNNReal) := by
    rw [centralMoment, centralMoment, hlaw.integral_eq, integral_id_gaussianReal,
      ← hlaw.map_eq, integral_map hX.aemeasurable (by fun_prop)]
    congr 1
    ext x
    rw [integral_map hX.aemeasurable aestronglyMeasurable_id]
    rfl
  rw [hm, TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal]

theorem simSkewness_eq_zero_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    simSkewness X P = 0 := by
  rw [simSkewness_def,
    show (3 : ℕ) = 2 * 1 + 1 from rfl,
    centralMoment_two_mul_add_one_eq_zero_of_hasGaussianLaw hX 1, zero_div]

@[simp]
theorem centralMoment_simField_two_mul_add_one (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (k₁ k₂ n : ℕ) :
    centralMoment (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂)
      (2 * n + 1) (simGaussianLaw M σ) = 0 :=
  centralMoment_two_mul_add_one_eq_zero_of_hasGaussianLaw
    (hasGaussianLaw_simField M σ g k₁ k₂) n

@[simp]
theorem centralMoment_simField_three (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    centralMoment (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂)
      3 (simGaussianLaw M σ) = 0 :=
  centralMoment_simField_two_mul_add_one M σ g k₁ k₂ 1

/-- The theoretical skewness of the discrete simulated field is identically zero. -/
@[simp]
theorem simSkewness_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    simSkewness (fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂)
      (simGaussianLaw M σ) = 0 :=
  simSkewness_eq_zero_of_hasGaussianLaw (hasGaussianLaw_simField M σ g k₁ k₂)

private lemma simNoiseExtend_phase_mul (M k₁ k₂ : ℕ) (ω : simFreqBox M → ℂ) :
    (fun p ↦ simPhase M k₁ k₂ p * simNoiseExtend M ω p) =
      simNoiseExtend M (fun q ↦ simPhase M k₁ k₂ q.1 * ω q) := by
  ext p
  by_cases hp : p ∈ simFreqBox M
  · simp [simNoiseExtend_of_mem, hp]
  · simp [simNoiseExtend_of_notMem, hp]

/-- **Exact stationarity of discrete rectangular increments**: for any fixed base point
`(k₁, k₂)`, the discrete rectangular increment field
`(h₁, h₂) ↦ Δ x((h₁, h₂); (k₁, k₂))` has the exact same joint probability law on
`ℕ × ℕ → ℝ` as the original discrete simulated field `(h₁, h₂) ↦ x(h₁, h₂)`. -/
theorem identDistrib_simRectIncrement_simField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (k₁ k₂ : ℕ) :
    IdentDistrib
      (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
        simRectIncrement M (simNoiseExtend M ω) g h.1 h.2 k₁ k₂)
      (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
        simField M (simNoiseExtend M ω) g h.1 h.2)
      (simGaussianLaw M σ) (simGaussianLaw M σ) := by
  let rot : (simFreqBox M → ℂ) → (simFreqBox M → ℂ) :=
    fun ω q ↦ simPhase M k₁ k₂ q.1 * ω q
  have hrot : MeasurePreserving rot (simGaussianLaw M σ) (simGaussianLaw M σ) :=
    measurePreserving_mul_simGaussianLaw M σ fun q ↦ norm_simPhase M k₁ k₂ q.1
  have hmeasF : Measurable
      (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
        simField M (simNoiseExtend M ω) g h.1 h.2) :=
    measurable_pi_iff.mpr fun h ↦ measurable_simField M g h.1 h.2
  have hcomp :
      (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
        simRectIncrement M (simNoiseExtend M ω) g h.1 h.2 k₁ k₂) =
        (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
          simField M (simNoiseExtend M ω) g h.1 h.2) ∘ rot := by
    ext ω h
    rw [Function.comp_apply, simRectIncrement_eq_simField_phase, simNoiseExtend_phase_mul]
  rw [hcomp]
  exact ⟨(hmeasF.comp hrot.measurable).aemeasurable, hmeasF.aemeasurable, by
    rw [← Measure.map_map hmeasF hrot.measurable, hrot.map_eq]⟩

@[fun_prop]
theorem measurable_simRectIncrement (M : ℕ) (g : ℝ × ℝ → ℝ) (h₁ h₂ k₁ k₂ : ℕ) :
    Measurable (fun ω : simFreqBox M → ℂ ↦
      simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂) := by
  simp_rw [simRectIncrement_def]
  exact (((measurable_simField M g _ _).sub (measurable_simField M g _ _)).sub
    (measurable_simField M g _ _)).add (measurable_simField M g _ _)

/-- The discrete rectangular increment field with base `(k₁, k₂)` is a centered joint Gaussian
process. -/
theorem isGaussianProcess_simRectIncrement (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (k₁ k₂ : ℕ) :
    IsGaussianProcess
      (fun (h : ℕ × ℕ) (ω : simFreqBox M → ℂ) ↦
        simRectIncrement M (simNoiseExtend M ω) g h.1 h.2 k₁ k₂)
      (simGaussianLaw M σ) := by
  refine ⟨fun I ↦ ?_⟩
  have hid := identDistrib_simRectIncrement_simField M σ g k₁ k₂
  let proj : (ℕ × ℕ → ℝ) → (I → ℝ) := fun f i ↦ f i.1
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hrest : IdentDistrib
      (fun ω ↦ I.restrict (fun h ↦
        simRectIncrement M (simNoiseExtend M ω) g h.1 h.2 k₁ k₂))
      (fun ω ↦ I.restrict (fun h ↦ simField M (simNoiseExtend M ω) g h.1 h.2))
      (simGaussianLaw M σ) (simGaussianLaw M σ) :=
    hid.comp hproj
  refine ⟨hrest.aemeasurable_fst, ?_⟩
  rw [hrest.map_eq]
  exact ((isGaussianProcess_simField M σ g).hasGaussianLaw I).isGaussian_map

theorem hasGaussianLaw_simRectIncrement (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ k₁ k₂ : ℕ) :
    HasGaussianLaw
      (fun ω : simFreqBox M → ℂ ↦ simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂)
      (simGaussianLaw M σ) :=
  (isGaussianProcess_simRectIncrement M σ g k₁ k₂).hasGaussianLaw_eval (h₁, h₂)

@[simp]
theorem integral_simRectIncrement_eq_zero (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ k₁ k₂ : ℕ) :
    ∫ ω : simFreqBox M → ℂ,
      simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂ ∂(simGaussianLaw M σ) = 0 := by
  have hid := (identDistrib_simRectIncrement_simField M σ g k₁ k₂).comp
    (measurable_pi_apply (h₁, h₂))
  simpa [Function.comp_def] using hid.integral_eq.trans (integral_simField_eq_zero M σ g h₁ h₂)

theorem covariance_simRectIncrement (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ l₁ l₂ k₁ k₂ : ℕ) :
    cov[fun ω : simFreqBox M → ℂ ↦ simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂,
        fun ω : simFreqBox M → ℂ ↦ simRectIncrement M (simNoiseExtend M ω) g l₁ l₂ k₁ k₂;
        simGaussianLaw M σ] =
      cov[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g h₁ h₂,
          fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g l₁ l₂;
          simGaussianLaw M σ] := by
  let rot : (simFreqBox M → ℂ) → (simFreqBox M → ℂ) :=
    fun ω q ↦ simPhase M k₁ k₂ q.1 * ω q
  have hrot : MeasurePreserving rot (simGaussianLaw M σ) (simGaussianLaw M σ) :=
    measurePreserving_mul_simGaussianLaw M σ fun q ↦ norm_simPhase M k₁ k₂ q.1
  have hc :
      cov[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g h₁ h₂,
          fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g l₁ l₂;
          (simGaussianLaw M σ).map rot] =
        cov[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M (rot ω)) g h₁ h₂,
            fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M (rot ω)) g l₁ l₂;
            simGaussianLaw M σ] :=
    covariance_map_fun (measurable_simField M g h₁ h₂).aestronglyMeasurable
      (measurable_simField M g l₁ l₂).aestronglyMeasurable hrot.measurable.aemeasurable
  rw [hrot.map_eq] at hc
  rw [hc]
  congr 1 <;> ext ω <;> rw [simRectIncrement_eq_simField_phase, simNoiseExtend_phase_mul]

theorem variance_simRectIncrement (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (h₁ h₂ k₁ k₂ : ℕ) :
    Var[fun ω : simFreqBox M → ℂ ↦ simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂;
        simGaussianLaw M σ] =
      Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g h₁ h₂;
          simGaussianLaw M σ] := by
  rw [← covariance_self (measurable_simRectIncrement M g h₁ h₂ k₁ k₂).aemeasurable,
    ← covariance_self (measurable_simField M g h₁ h₂).aemeasurable,
    covariance_simRectIncrement]

@[simp]
theorem centralMoment_simRectIncrement_three (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (h₁ h₂ k₁ k₂ : ℕ) :
    centralMoment
      (fun ω : simFreqBox M → ℂ ↦ simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂)
      3 (simGaussianLaw M σ) = 0 :=
  centralMoment_two_mul_add_one_eq_zero_of_hasGaussianLaw
    (hasGaussianLaw_simRectIncrement M σ g h₁ h₂ k₁ k₂) 1

@[simp]
theorem simSkewness_simRectIncrement (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (h₁ h₂ k₁ k₂ : ℕ) :
    simSkewness
      (fun ω : simFreqBox M → ℂ ↦ simRectIncrement M (simNoiseExtend M ω) g h₁ h₂ k₁ k₂)
      (simGaussianLaw M σ) = 0 :=
  simSkewness_eq_zero_of_hasGaussianLaw (hasGaussianLaw_simRectIncrement M σ g h₁ h₂ k₁ k₂)

theorem isGaussianProcess_simRescaledField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (a H : ℝ) :
    IsGaussianProcess
      (fun (k : ℕ × ℕ) (ω : simFreqBox M → ℂ) ↦
        simRescaledField M (simNoiseExtend M ω) g a H k.1 k.2)
      (simGaussianLaw M σ) := by
  simpa only [simRescaledField_def, smul_eq_mul] using
    (isGaussianProcess_simField M σ g).smul (fun _ ↦ a ^ (-2 * H))

theorem hasGaussianLaw_simRescaledField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (a H : ℝ) (k₁ k₂ : ℕ) :
    HasGaussianLaw
      (fun ω : simFreqBox M → ℂ ↦ simRescaledField M (simNoiseExtend M ω) g a H k₁ k₂)
      (simGaussianLaw M σ) :=
  (isGaussianProcess_simRescaledField M σ g a H).hasGaussianLaw_eval (k₁, k₂)

@[simp]
theorem integral_simRescaledField_eq_zero (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (a H : ℝ) (k₁ k₂ : ℕ) :
    ∫ ω : simFreqBox M → ℂ,
      simRescaledField M (simNoiseExtend M ω) g a H k₁ k₂ ∂(simGaussianLaw M σ) = 0 := by
  simp_rw [simRescaledField_def, integral_const_mul, integral_simField_eq_zero, mul_zero]

theorem variance_simRescaledField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ) (a H : ℝ)
    (k₁ k₂ : ℕ) :
    Var[fun ω : simFreqBox M → ℂ ↦ simRescaledField M (simNoiseExtend M ω) g a H k₁ k₂;
        simGaussianLaw M σ] =
      (a ^ (-2 * H)) ^ 2 *
        Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂;
            simGaussianLaw M σ] := by
  simp_rw [simRescaledField_def, variance_const_mul]

theorem variance_simRescaledField_of_nonneg (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (H : ℝ) (k₁ k₂ : ℕ) :
    Var[fun ω : simFreqBox M → ℂ ↦ simRescaledField M (simNoiseExtend M ω) g a H k₁ k₂;
        simGaussianLaw M σ] =
      a ^ (-4 * H) *
        Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g k₁ k₂;
            simGaussianLaw M σ] := by
  rw [variance_simRescaledField, ← Real.rpow_two, ← Real.rpow_mul ha]
  ring_nf

@[simp]
theorem centralMoment_simRescaledField_three (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (a H : ℝ) (k₁ k₂ : ℕ) :
    centralMoment
      (fun ω : simFreqBox M → ℂ ↦ simRescaledField M (simNoiseExtend M ω) g a H k₁ k₂)
      3 (simGaussianLaw M σ) = 0 :=
  centralMoment_two_mul_add_one_eq_zero_of_hasGaussianLaw
    (hasGaussianLaw_simRescaledField M σ g a H k₁ k₂) 1

@[simp]
theorem simSkewness_simRescaledField (M : ℕ) (σ : ℝ≥0) (g : ℝ × ℝ → ℝ)
    (a H : ℝ) (k₁ k₂ : ℕ) :
    simSkewness
      (fun ω : simFreqBox M → ℂ ↦ simRescaledField M (simNoiseExtend M ω) g a H k₁ k₂)
      (simGaussianLaw M σ) = 0 :=
  simSkewness_eq_zero_of_hasGaussianLaw (hasGaussianLaw_simRescaledField M σ g a H k₁ k₂)

private lemma exp_neg_I_pi_div_nat_ne_one {M : ℕ} (hM : 1 ≤ M) :
    Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hMc0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsimp : (-(1 : ℂ) / (M : ℂ)) * ((Real.pi : ℂ) * Complex.I) =
      (2 * (n : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
    calc (-(1 : ℂ) / (M : ℂ)) * ((Real.pi : ℂ) * Complex.I)
        = -(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M) := by
          push_cast; field_simp [hMc0]
      _ = n * (2 * Real.pi * Complex.I) := hn
      _ = (2 * (n : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by ring
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi0 Complex.I_ne_zero
  have heqC : -(1 : ℂ) / (M : ℂ) = 2 * (n : ℂ) := mul_right_cancel₀ hpiI hsimp
  have heqR : -(1 : ℝ) / (M : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast heqC
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hlt0 : -(1 : ℝ) / (M : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hge_neg1 : -(1 : ℝ) ≤ -(1 : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < M)]
    linarith
  rcases le_or_gt 0 n with hn0 | hn0
  · have : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    linarith
  · have hn1 : n ≤ -1 := by omega
    have : 2 * (n : ℝ) ≤ -2 := by
      have : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
      linarith
    linarith

/-- Non-degeneracy: for every grid resolution $M \ge 1$, noise scale $\sigma > 0$, and weight $g$
nonzero at $(\pi, \pi)$, the simulated field has strictly positive variance at $(1, 1)$. -/
theorem variance_simField_pos_of_one {M : ℕ} (hM : 1 ≤ M) {σ : ℝ≥0} (hσ : 0 < σ)
    {g : ℝ × ℝ → ℝ} (hg : g (Real.pi, Real.pi) ≠ 0) :
    0 < Var[fun ω : simFreqBox M → ℂ ↦ simField M (simNoiseExtend M ω) g 1 1;
        simGaussianLaw M σ] := by
  rw [variance_simField]
  have hσR : 0 < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  have hpref : 0 < (σ : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
  refine mul_pos hpref ?_
  have hmem1 : (1 : ℤ) ∈ simFreqRange M := one_mem_simFreqRange hM
  have hnonneg : ∀ n₁ ∈ simFreqRange M,
      0 ≤ ∑ n₂ ∈ simFreqRange M,
        g (Real.pi * n₁, Real.pi * n₂) ^ 2 *
          ‖(Complex.exp (-(2 * Complex.I * Real.pi * n₁ * (1 : ℕ)) / (2 * M)) - 1) *
            (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * (1 : ℕ)) / (2 * M)) - 1)‖ ^ 2 :=
    fun n₁ _ ↦ Finset.sum_nonneg fun n₂ _ ↦ by positivity
  have hinner_nonneg : ∀ n₂ ∈ simFreqRange M,
      0 ≤ g (Real.pi * (1 : ℤ), Real.pi * n₂) ^ 2 *
        ‖(Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) - 1) *
          (Complex.exp (-(2 * Complex.I * Real.pi * n₂ * (1 : ℕ)) / (2 * M)) - 1)‖ ^ 2 :=
    fun n₂ _ ↦ by positivity
  have hexp_ne :
      Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (exp_neg_I_pi_div_nat_ne_one hM)
  have hnorm_pos :
      0 < ‖(Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) - 1) *
        (Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) - 1)‖ := by
    rw [norm_mul]
    exact mul_pos (norm_pos_iff.mpr hexp_ne) (norm_pos_iff.mpr hexp_ne)
  have hterm_pos :
      0 < g (Real.pi * (1 : ℤ), Real.pi * (1 : ℤ)) ^ 2 *
        ‖(Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) - 1) *
          (Complex.exp (-(2 * Complex.I * Real.pi * (1 : ℤ) * (1 : ℕ)) / (2 * M)) - 1)‖ ^ 2 := by
    have hg1 : g (Real.pi * (1 : ℤ), Real.pi * (1 : ℤ)) ≠ 0 := by
      simpa using hg
    positivity
  exact lt_of_lt_of_le
    (lt_of_lt_of_le hterm_pos (Finset.single_le_sum hinner_nonneg hmem1))
    (Finset.single_le_sum hnonneg hmem1)

/-- Specialization of `simComplexGaussianMeasure` with unit second moment $\mathbb{E}[|Z|^2] = 1$,
corresponding to $\sigma = 1/\sqrt{2}$. -/
theorem integral_norm_sq_simComplexGaussianMeasure_unitNormSq :
    ∫ g : ℂ, ‖g‖ ^ 2
      ∂(simComplexGaussianMeasure (Real.toNNReal (Real.sqrt (1 / 2)))) = 1 := by
  rw [integral_norm_sq_simComplexGaussianMeasure,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  norm_num

end MomentsAndGaussianity

end Papers.arxiv_2406_03313

end
