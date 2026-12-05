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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Optimization Framework for SPH Particle Relaxation

This module formalizes Section 3 of Fan, Li, Zhang, Hu, and Adams (`arXiv:2403.00623v1`),
reformulating Smoothed Particle Hydrodynamics (SPH) particle relaxation as minimization of the
integral discrepancy between the discrete particle-based volume fraction and the smoothed-analytical
volume fraction:

1. **Particle-based volume fraction (`particleVolumeFraction`)**: finite radial mollifier
   superposition $\alpha(\mathbf{x}) = \sum_{j=1}^N W(\|\mathbf{x} - \mathbf{x}_j\|, h)\,v_0$, exact
   total volume conservation $\int_{\mathbb{R}^d} \alpha(\mathbf{x})\,d\mathbf{x} = \mathcal{V}$ for
   $v_0 = \mathcal{V} / N$, and asymptotic convergence $v_0 / (\Delta x)^d \to 1$.
2. **Smoothed-analytical volume fraction (`smoothedVolumeFraction`)**: one-dimensional normalized
   boundary profile
   $P(-\phi(\mathbf{x})) = 1 - 2 \int_{\max\{-\phi(\mathbf{x}),\,0\}}^h W_1(r)\,dr$, coincidence
   with the raw integral expression on $\mathscr{D} = \{\phi \le 0\}$, sharp unit-interval bounds
   $0 \le P(-\phi(\mathbf{x})) \le 1$, exterior vanishing ($P = 0 \iff \phi(\mathbf{x}) \ge 0$), and
   interior saturation ($P = 1 \iff \phi(\mathbf{x}) \le -h$).
3. **Local particle volumes, boundary error bound, and non-negativity (`discreteTotalError`)**:
   particle volume $v_i = (\sum_j W(\|\mathbf{x}_i - \mathbf{x}_j\|))^{-1}$ with neighbor-count
   bounds $(M W(0))^{-1} \le v_i \le W(0)^{-1}$, near-boundary $O(N_b \tilde{v})$ error estimate,
   and unconditional non-negativity $E_{\mathrm{disc}} \ge \mathcal{V}(\tilde{v}/H - 1) \ge
   \mathcal{V}(\tilde{v}/\bar{v} - 1) \ge 0$ via the arithmetic–harmonic mean inequality.

## Main declarations

* `avgParticleVolume`, `particleVolumeFraction`, `integral_particleVolumeFraction_eq`,
  `tendsto_avgParticleVolume_div_cellVolume`: discrete volume fraction and total mass conservation.
* `smoothedVolumeFraction`, `rawSmoothedVolumeFraction`,
  `smoothedVolumeFraction_eq_rawSmoothedVolumeFraction_of_nonpos`, `smoothedVolumeFraction_nonneg`,
  `smoothedVolumeFraction_le_one`, `smoothedVolumeFraction_eq_zero_iff`,
  `smoothedVolumeFraction_eq_one_iff`: smoothed-analytical volume fraction and boundary behavior.
* `errorDensity`, `continuousTotalError`, `particleVolume`, `particleVolume_pos`,
  `particleVolume_le_one_div`, `one_div_mul_le_particleVolume`, `meanParticleVolume`,
  `harmonicMeanVolume`, `supMeanParticleVolume`, `boundaryErrorTerm`, `discreteTotalError`:
  error functional and local particle volumes.
* `boundaryErrorTerm_nonneg`, `boundaryErrorTerm_le_card_mul`, `harmonicMeanVolume_le_mean`,
  `discreteTotalError_ge_harmonic`, `discreteTotalError_ge_mean`, `discreteTotalError_nonneg`,
  `abs_discreteTotalError_eq`: boundary error estimate and AM–HM non-negativity chain.

## Source correspondence

`ex_article.tex` (`arXiv:2403.00623v1`, Section 3):
* `\label{vf}` and lines 201–205: `avgParticleVolume`, `particleVolumeFraction`,
  `integral_particleVolumeFraction_eq`, `tendsto_avgParticleVolume_div_cellVolume`.
* `\label{smoothcharac}`: `smoothedVolumeFraction`, `rawSmoothedVolumeFraction`,
  `smoothedVolumeFraction_eq_rawSmoothedVolumeFraction_of_nonpos`, `smoothedVolumeFraction_nonneg`,
  `smoothedVolumeFraction_le_one`, `smoothedVolumeFraction_eq_zero_iff`,
  `smoothedVolumeFraction_eq_one_iff`.
* `\label{eq:conbcf}`, `\label{eq:volcontrol}`:
  `errorDensity`, `continuousTotalError`, `particleVolume`, `particleVolume_le_one_div`,
  `one_div_mul_le_particleVolume`, `boundaryErrorTerm`, `boundaryErrorTerm_le_card_mul`,
  `discreteTotalError`.
* `\label{eq:dissipative_original}`, `\label{meanineq}`:
  `harmonicMeanVolume_le_mean`, `discreteTotalError_ge_harmonic`, `discreteTotalError_ge_mean`,
  `discreteTotalError_nonneg`, `abs_discreteTotalError_eq`.

## Formalization Notes

In `\label{smoothcharac}`, Eq. (10) writes
$1 - 2\int_{-\phi(\mathbf{x})}^h W_1(\max\{r, 0\}, h)\,dr$, which evaluates to
$-2\phi(\mathbf{x}) W_1(0, h) < 0$ when $\phi(\mathbf{x}) > 0$; placing
$\max\{-\phi(\mathbf{x}), 0\}$ in the lower integration limit (`smoothedVolumeFraction`) preserves
the exact values on $\mathscr{D} = \{\phi \le 0\}$ and restores $0 \le P \le 1$ globally
(see `Papers.arxiv_2403_00623.Errata` and `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open PaperLib
open scoped Topology

namespace Papers.arxiv_2403_00623

/-! ### 1. Particle-based and smoothed-analytical volume fractions -/

/-- Average particle volume $v_0 = \mathcal{V} / N$ for total domain volume $\mathcal{V}$ and
$N$ particles. -/
noncomputable def avgParticleVolume (V : ℝ) (N : ℕ) : ℝ :=
  V / N

/-- Definitional unfolding of `avgParticleVolume`. -/
theorem avgParticleVolume_def (V : ℝ) (N : ℕ) : avgParticleVolume V N = V / N :=
  rfl

/-- Discrete particle-based volume fraction $\alpha(\mathbf{y}) = \sum_{j=1}^N
W(\|\mathbf{y} - \mathbf{x}_j\|)\,v_0$. -/
noncomputable def particleVolumeFraction {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, W ‖y - x j‖ * v₀

/-- Definitional unfolding of `particleVolumeFraction`. -/
theorem particleVolumeFraction_def {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    particleVolumeFraction W x v₀ y = ∑ j : Fin N, W ‖y - x j‖ * v₀ :=
  rfl

/-- Total volume conservation $\int_{\mathbb{R}^d} \alpha(\mathbf{y})\,d\mathbf{y} = \mathcal{V}$
when $v_0 = \mathcal{V} / N$ and $N \ge 1$. -/
theorem integral_particleVolumeFraction_eq {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (V : ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin d), particleVolumeFraction W x (avgParticleVolume V N) y = V := by
  have hint : ∀ j : Fin N,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ W ‖y - x j‖ * avgParticleVolume V N) :=
    fun j ↦ (RadialBasis.IsRadialMollifier.integrable_norm_sub
      (d := d) (h := h) (W := W) (x j)).mul_const _
  have hsum : ∀ s : Finset (Fin N),
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ j ∈ s, W ‖y - x j‖ * avgParticleVolume V N) ∧
      (∫ y : EuclideanSpace ℝ (Fin d), ∑ j ∈ s, W ‖y - x j‖ * avgParticleVolume V N) =
        ∑ j ∈ s, ∫ y : EuclideanSpace ℝ (Fin d), W ‖y - x j‖ * avgParticleVolume V N := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hint a).add ih.1, by rw [MeasureTheory.integral_add (hint a) ih.1, ih.2]⟩
  simp only [particleVolumeFraction]
  rw [(hsum Finset.univ).2]
  simp only [integral_mul_const,
    RadialBasis.IsRadialMollifier.integral_norm_sub_eq_one (d := d) (h := h) (W := W),
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    avgParticleVolume]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact mul_div_cancel₀ V hN

/-- Asymptotic convergence $v_0 / (\Delta x)^d \to 1$ as $N \to \infty$ when
$\mathcal{V} / (N (\Delta x)^d) \to 1$. -/
theorem tendsto_avgParticleVolume_div_cellVolume {d : ℕ} {V : ℝ} {dx : ℕ → ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ V / ((N : ℝ) * dx N ^ d)) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ avgParticleVolume V N / dx N ^ d) atTop (𝓝 1) := by
  simpa [avgParticleVolume, div_div] using hlim

/-- Corrected smoothed-analytical volume fraction
$P(-\phi(\mathbf{y})) = 1 - 2 \int_{\max\{-\phi(\mathbf{y}),\,0\}}^h W_1(r)\,dr$. -/
noncomputable def smoothedVolumeFraction {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - 2 * ∫ r in max (-φ y) 0..h, RadialBasis.oneDimCompanion h W r

/-- Definitional unfolding of `smoothedVolumeFraction`. -/
theorem smoothedVolumeFraction_def {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    smoothedVolumeFraction h W φ y =
      1 - 2 * ∫ r in max (-φ y) 0..h, RadialBasis.oneDimCompanion h W r :=
  rfl

/-- Literal source expression $1 - 2 \int_{-\phi(\mathbf{y})}^h W_1(\max\{r, 0\})\,dr$
from Eq. (10) of `arXiv:2403.00623v1`. -/
noncomputable def rawSmoothedVolumeFraction {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - 2 * ∫ r in (-φ y)..h, RadialBasis.oneDimCompanion h W (max r 0)

/-- Definitional unfolding of `rawSmoothedVolumeFraction`. -/
theorem rawSmoothedVolumeFraction_def {d : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    rawSmoothedVolumeFraction h W φ y =
      1 - 2 * ∫ r in (-φ y)..h, RadialBasis.oneDimCompanion h W (max r 0) :=
  rfl

/-- Inside the domain $\mathscr{D} = \{\phi \le 0\}$, `smoothedVolumeFraction` and
`rawSmoothedVolumeFraction` coincide identically. -/
theorem smoothedVolumeFraction_eq_rawSmoothedVolumeFraction_of_nonpos {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} (hφ : φ y ≤ 0) :
    smoothedVolumeFraction h W φ y = rawSmoothedVolumeFraction h W φ y := by
  have hs0 : 0 ≤ -φ y := neg_nonneg.mpr hφ
  have hh0 : 0 ≤ h := (RadialBasis.IsRadialMollifier.cutoff_pos (d := d) (h := h) (W := W)).le
  rw [smoothedVolumeFraction, rawSmoothedVolumeFraction, max_eq_left hs0]
  congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have hr0 : 0 ≤ r := by
    rw [Set.uIcc] at hr
    exact le_trans (le_min hs0 hh0) hr.1
  rw [max_eq_left hr0]

private lemma intervalIntegral_oneDimCompanion_eq_zero_of_ge {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] {s : ℝ} (hhs : h ≤ s) :
    ∫ r in h..s, RadialBasis.oneDimCompanion h W r = 0 := by
  have hcongr : ∫ r in h..s, RadialBasis.oneDimCompanion h W r = ∫ _ in h..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hhs] at hr
    exact RadialBasis.oneDimCompanion_eq_zero_of_le (d := d) (h := h) (W := W) hr.1
  rw [hcongr, intervalIntegral.integral_zero]

private lemma integral_oneDimCompanion_Icc_bounds {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] {s : ℝ} (hs0 : 0 ≤ s) :
    0 ≤ (∫ r in s..h, RadialBasis.oneDimCompanion h W r) ∧
      (∫ r in s..h, RadialBasis.oneDimCompanion h W r) ≤ 1 / 2 := by
  have hcont : Continuous (RadialBasis.oneDimCompanion h W) :=
    (RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)).continuous
  have hnn : ∀ r : ℝ, 0 ≤ RadialBasis.oneDimCompanion h W r :=
    RadialBasis.oneDimCompanion_nonneg (d := d) (h := h) (W := W)
  rcases le_or_gt s h with hsh | hhs
  · refine ⟨intervalIntegral.integral_nonneg hsh fun r _ ↦ hnn r, ?_⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s h)
    have h0s : 0 ≤ ∫ r in (0 : ℝ)..s, RadialBasis.oneDimCompanion h W r :=
      intervalIntegral.integral_nonneg hs0 fun r _ ↦ hnn r
    have hhalf := RadialBasis.intervalIntegral_zero_cutoff_oneDimCompanion
      (d := d) (h := h) (W := W)
    linarith
  · rw [intervalIntegral.integral_symm,
      intervalIntegral_oneDimCompanion_eq_zero_of_ge (d := d) hhs.le, neg_zero]
    norm_num

/-- Nonnegativity $0 \le P(-\phi(\mathbf{y}))$ everywhere on $\mathbb{R}^d$. -/
theorem smoothedVolumeFraction_nonneg {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothedVolumeFraction h W φ y := by
  have hb := (integral_oneDimCompanion_Icc_bounds (d := d) (h := h) (W := W)
    (le_max_right (-φ y) 0)).2
  rw [smoothedVolumeFraction]
  linarith

/-- Upper bound $P(-\phi(\mathbf{y})) \le 1$ everywhere on $\mathbb{R}^d$. -/
theorem smoothedVolumeFraction_le_one {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    smoothedVolumeFraction h W φ y ≤ 1 := by
  have hb := (integral_oneDimCompanion_Icc_bounds (d := d) (h := h) (W := W)
    (le_max_right (-φ y) 0)).1
  rw [smoothedVolumeFraction]
  linarith

/-- Exact exterior vanishing characterization:
$P(-\phi(\mathbf{y})) = 0 \iff \phi(\mathbf{y}) \ge 0$. -/
theorem smoothedVolumeFraction_eq_zero_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    smoothedVolumeFraction h W φ y = 0 ↔ 0 ≤ φ y := by
  have hcont : Continuous (RadialBasis.oneDimCompanion h W) :=
    (RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)).continuous
  have hnn : ∀ r : ℝ, 0 ≤ RadialBasis.oneDimCompanion h W r :=
    RadialBasis.oneDimCompanion_nonneg (d := d) (h := h) (W := W)
  have hhalf := RadialBasis.intervalIntegral_zero_cutoff_oneDimCompanion
    (d := d) (h := h) (W := W)
  rw [smoothedVolumeFraction]
  refine ⟨fun h0 ↦ ?_, fun hφ ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hs_pos : 0 < -φ y := neg_pos.mpr hlt
    rw [max_eq_left hs_pos.le] at h0
    rcases le_or_gt (-φ y) h with hsh | hhs
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hcont.intervalIntegrable 0 (-φ y)) (hcont.intervalIntegrable (-φ y) h)
      have hpos_left : 0 < ∫ r in (0 : ℝ)..(-φ y), RadialBasis.oneDimCompanion h W r :=
        intervalIntegral.integral_pos hs_pos hcont.continuousOn (fun r _ ↦ hnn r)
          ⟨0, ⟨le_rfl, hs_pos.le⟩,
            RadialBasis.oneDimCompanion_zero_pos (d := d) (h := h) (W := W)⟩
      linarith
    · rw [intervalIntegral.integral_symm,
        intervalIntegral_oneDimCompanion_eq_zero_of_ge (d := d) hhs.le, neg_zero] at h0
      norm_num at h0
  · rw [max_eq_right (neg_nonpos.mpr hφ), hhalf]
    norm_num

/-- Exact interior saturation characterization:
$P(-\phi(\mathbf{y})) = 1 \iff \phi(\mathbf{y}) \le -h$. -/
theorem smoothedVolumeFraction_eq_one_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    smoothedVolumeFraction h W φ y = 1 ↔ φ y ≤ -h := by
  have hh : 0 < h := RadialBasis.IsRadialMollifier.cutoff_pos (d := d) (h := h) (W := W)
  have hcont : Continuous (RadialBasis.oneDimCompanion h W) :=
    (RadialBasis.contDiff_oneDimCompanion (d := d) (h := h) (W := W)).continuous
  have hnn : ∀ r : ℝ, 0 ≤ RadialBasis.oneDimCompanion h W r :=
    RadialBasis.oneDimCompanion_nonneg (d := d) (h := h) (W := W)
  rw [smoothedVolumeFraction]
  refine ⟨fun h1 ↦ ?_, fun hφ ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hs_lt : max (-φ y) 0 < h := max_lt (by linarith) hh
    have hmid_mem : (max (-φ y) 0 + h) / 2 ∈ Set.Icc (max (-φ y) 0) h :=
      ⟨by linarith, by linarith⟩
    have hmid_pos : 0 < RadialBasis.oneDimCompanion h W ((max (-φ y) 0 + h) / 2) :=
      RadialBasis.oneDimCompanion_pos_of_lt (d := d) (h := h) (W := W)
        (le_trans (le_max_right _ _) hmid_mem.1) (by linarith)
    have hint_pos : 0 < ∫ r in max (-φ y) 0..h, RadialBasis.oneDimCompanion h W r :=
      intervalIntegral.integral_pos hs_lt hcont.continuousOn (fun r _ ↦ hnn r)
        ⟨(max (-φ y) 0 + h) / 2, hmid_mem, hmid_pos⟩
    linarith
  · have hle : h ≤ -φ y := by linarith
    rw [max_eq_left (le_trans hh.le hle), intervalIntegral.integral_symm,
      intervalIntegral_oneDimCompanion_eq_zero_of_ge (d := d) hle, neg_zero, mul_zero, sub_zero]

/-! ### 2. Error density, local particle volumes, and discrete total error -/

/-- Pointwise error density $e(\mathbf{y}) = \alpha(\mathbf{y}) - P(-\phi(\mathbf{y}))$. -/
noncomputable def errorDensity {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (v₀ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  particleVolumeFraction W x v₀ y - smoothedVolumeFraction h W φ y

/-- Continuous total error $E_{\mathrm{cont}} = \int_{\mathscr{D}} e(\mathbf{y})\,d\mathbf{y}$. -/
noncomputable def continuousTotalError {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ : ℝ) : ℝ :=
  ∫ y in D, errorDensity h W φ x v₀ y

/-- Local volume $v_i = \bigl(\sum_{j=1}^N W(\|\mathbf{x}_i - \mathbf{x}_j\|)\bigr)^{-1}$
associated with particle $i$. -/
noncomputable def particleVolume {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℝ :=
  (∑ j : Fin N, W ‖x i - x j‖)⁻¹

/-- Definitional unfolding of `particleVolume`. -/
theorem particleVolume_def {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    particleVolume W x i = (∑ j : Fin N, W ‖x i - x j‖)⁻¹ :=
  rfl

private lemma sum_kernel_ge_zero_val {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    W 0 ≤ ∑ j : Fin N, W ‖x i - x j‖ := by
  have hmem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  have hsingle := Finset.single_le_sum
    (f := fun j : Fin N ↦ W ‖x i - x j‖)
    (fun j _ ↦ RadialBasis.IsRadialMollifier.nonneg (d := d) (h := h) (W := W) _) hmem
  simpa using hsingle

/-- Strict positivity of every local particle volume $v_i > 0$. -/
theorem particleVolume_pos {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 < particleVolume W x i := by
  rw [particleVolume]
  exact inv_pos.mpr (lt_of_lt_of_le
    (RadialBasis.IsRadialMollifier.zero_pos (d := d) (h := h) (W := W))
    (sum_kernel_ge_zero_val (h := h) x i))

/-- Upper bound $v_i \le W(0)^{-1}$ on every local particle volume. -/
theorem particleVolume_le_one_div {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    particleVolume W x i ≤ (W 0)⁻¹ := by
  rw [particleVolume]
  exact inv_anti₀
    (RadialBasis.IsRadialMollifier.zero_pos (d := d) (h := h) (W := W))
    (sum_kernel_ge_zero_val (h := h) x i)

/-- Lower bound $(M W(0))^{-1} \le v_i$ when at most $M > 0$ particles lie in the open cutoff
ball $B(\mathbf{x}_i, h)$. -/
theorem one_div_mul_le_particleVolume {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (M : ℕ)
    (hcard : (Finset.univ.filter fun j : Fin N ↦ ‖x i - x j‖ < h).card ≤ M) :
    ((M : ℝ) * W 0)⁻¹ ≤ particleVolume W x i := by
  classical
  let S := Finset.univ.filter fun j : Fin N ↦ ‖x i - x j‖ < h
  have hsum_eq : ∑ j : Fin N, W ‖x i - x j‖ = ∑ j ∈ S, W ‖x i - x j‖ := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin N ↦ ‖x i - x j‖ < h) Finset.univ)]
    intro j _ hjS
    have hge : h ≤ ‖x i - x j‖ := not_lt.mp (by simpa [S] using hjS)
    exact (RadialBasis.IsRadialMollifier.eq_zero_iff (d := d) (h := h) (W := W)).mpr
      (hge.trans (le_abs_self _))
  have hsum_le : ∑ j ∈ S, W ‖x i - x j‖ ≤ (M : ℝ) * W 0 := by
    calc
      ∑ j ∈ S, W ‖x i - x j‖ ≤ ∑ _j ∈ S, W 0 :=
        Finset.sum_le_sum fun j _ ↦
          RadialBasis.IsRadialMollifier.le_zero (d := d) (h := h) (W := W) _
      _ = (S.card : ℝ) * W 0 := by simp
      _ ≤ (M : ℝ) * W 0 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (RadialBasis.IsRadialMollifier.zero_pos (d := d) (h := h) (W := W)).le
  have hpos_sum : 0 < ∑ j : Fin N, W ‖x i - x j‖ :=
    lt_of_lt_of_le (RadialBasis.IsRadialMollifier.zero_pos (d := d) (h := h) (W := W))
      (sum_kernel_ge_zero_val (h := h) x i)
  rw [particleVolume, hsum_eq]
  exact inv_anti₀ (by rwa [← hsum_eq]) hsum_le

/-- Arithmetic mean particle volume $\bar{v} = \frac{1}{N} \sum_{i=1}^N v_i$. -/
noncomputable def meanParticleVolume {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin N, particleVolume W x i) / N

/-- Harmonic mean particle volume $H = N / \sum_{i=1}^N v_i^{-1}$. -/
noncomputable def harmonicMeanVolume {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ) / ∑ i : Fin N, (particleVolume W x i)⁻¹

/-- Supremum $\tilde{v} = \sup_{(\mathbf{x}_1, \dots, \mathbf{x}_N)} \bar{v}(\mathbf{x}_1, \dots,
\mathbf{x}_N)$ of the mean particle volume over all configurations. -/
noncomputable def supMeanParticleVolume (d N : ℕ) (W : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ meanParticleVolume W x)

/-- Every configuration satisfies $\bar{v}(\mathbf{x}) \le \tilde{v}$. -/
theorem meanParticleVolume_le_supMeanParticleVolume {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    meanParticleVolume W x ≤ supMeanParticleVolume d N W := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine le_csSup ⟨(W 0)⁻¹, ?_⟩ (Set.mem_range_self x)
  rintro _ ⟨y, rfl⟩
  change (∑ i : Fin N, particleVolume W y i) / N ≤ (W 0)⁻¹
  rw [div_le_iff₀ hN_pos]
  calc
    ∑ i : Fin N, particleVolume W y i ≤ ∑ _i : Fin N, (W 0)⁻¹ :=
      Finset.sum_le_sum fun i _ ↦ particleVolume_le_one_div (h := h) y i
    _ = (W 0)⁻¹ * N := by simp [mul_comm]

/-- Discrete boundary quadrature contribution
$\sum_{i=1}^N \bigl[2 \int_{\max\{-\phi(\mathbf{x}_i),\,0\}}^h W_1(r)\,dr\bigr]\,\tilde{v}$. -/
noncomputable def boundaryErrorTerm {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (vtilde : ℝ) : ℝ :=
  ∑ i : Fin N, (2 * ∫ r in max (-φ (x i)) 0..h, RadialBasis.oneDimCompanion h W r) * vtilde

/-- Discrete total error functional $E_{\mathrm{disc}}$ from Eq. (13) of `arXiv:2403.00623v1`. -/
noncomputable def discreteTotalError {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (v₀ vtilde V : ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, W ‖x i - x j‖ * v₀ * vtilde) - V +
    boundaryErrorTerm h W φ x vtilde

/-! ### 3. Boundary error estimate and AM–HM non-negativity chain -/

/-- Nonnegativity of the discrete boundary error term whenever $\tilde{v} \ge 0$. -/
theorem boundaryErrorTerm_nonneg {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {vtilde : ℝ} (hv : 0 ≤ vtilde) :
    0 ≤ boundaryErrorTerm h W φ x vtilde := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ hv
  have hb := (integral_oneDimCompanion_Icc_bounds (d := d) (h := h) (W := W)
    (le_max_right (-φ (x i)) 0)).1
  linarith

/-- Vanishing of the boundary error term when all particles lie in the deep interior
$\phi(\mathbf{x}_i) \le -h$. -/
theorem boundaryErrorTerm_eq_zero_of_interior {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i : Fin N, φ (x i) ≤ -h) (vtilde : ℝ) :
    boundaryErrorTerm h W φ x vtilde = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 := (smoothedVolumeFraction_eq_one_iff (h := h) (W := W) φ (x i)).mpr (hint i)
  rw [smoothedVolumeFraction] at h1
  have hz : 2 * ∫ r in max (-φ (x i)) 0..h, RadialBasis.oneDimCompanion h W r = 0 := by linarith
  rw [hz, zero_mul]

/-- Near-boundary particle bound: the boundary term is bounded above by $N_b \tilde{v}$, where
$N_b = |\{i : -h < \phi(\mathbf{x}_i)\}|$ is the number of non-interior particles. -/
theorem boundaryErrorTerm_le_card_mul {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {vtilde : ℝ} (hv : 0 ≤ vtilde) :
    boundaryErrorTerm h W φ x vtilde ≤
      ((Finset.univ.filter fun i : Fin N ↦ -h < φ (x i)).card : ℝ) * vtilde := by
  classical
  let B := Finset.univ.filter fun i : Fin N ↦ -h < φ (x i)
  have hsum_eq : boundaryErrorTerm h W φ x vtilde =
      ∑ i ∈ B, (2 * ∫ r in max (-φ (x i)) 0..h, RadialBasis.oneDimCompanion h W r) * vtilde := by
    rw [boundaryErrorTerm,
      ← Finset.sum_subset (Finset.filter_subset (fun i : Fin N ↦ -h < φ (x i)) Finset.univ)]
    intro i _ hiB
    have hle : φ (x i) ≤ -h := not_lt.mp (by simpa [B] using hiB)
    have h1 := (smoothedVolumeFraction_eq_one_iff (h := h) (W := W) φ (x i)).mpr hle
    rw [smoothedVolumeFraction] at h1
    have hz : 2 * ∫ r in max (-φ (x i)) 0..h, RadialBasis.oneDimCompanion h W r = 0 := by linarith
    rw [hz, zero_mul]
  rw [hsum_eq]
  calc
    ∑ i ∈ B, (2 * ∫ r in max (-φ (x i)) 0..h, RadialBasis.oneDimCompanion h W r) * vtilde
      ≤ ∑ _i ∈ B, (1 : ℝ) * vtilde := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ hv
        have hb := (integral_oneDimCompanion_Icc_bounds (d := d) (h := h) (W := W)
          (le_max_right (-φ (x i)) 0)).2
        linarith
    _ = (B.card : ℝ) * vtilde := by simp

/-- Arithmetic–harmonic mean inequality $H \le \bar{v}$ for the local particle volumes. -/
theorem harmonicMeanVolume_le_mean {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    harmonicMeanVolume W x ≤ meanParticleVolume W x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpos : ∀ i : Fin N, 0 < particleVolume W x i := particleVolume_pos (h := h) x
  have hinv_sum_pos : 0 < ∑ i : Fin N, (particleVolume W x i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hpos i)) Finset.univ_nonempty
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ Real.sqrt (particleVolume W x i))
    (fun i ↦ (Real.sqrt (particleVolume W x i))⁻¹)
  have hid : (∑ i ∈ (Finset.univ : Finset (Fin N)),
      Real.sqrt (particleVolume W x i) * (Real.sqrt (particleVolume W x i))⁻¹) = (N : ℝ) := by
    have h1 : ∀ i : Fin N,
        Real.sqrt (particleVolume W x i) * (Real.sqrt (particleVolume W x i))⁻¹ = 1 := fun i ↦
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hpos i))
    simp [h1]
  have hsq1 : (∑ i ∈ (Finset.univ : Finset (Fin N)), Real.sqrt (particleVolume W x i) ^ 2) =
      ∑ i : Fin N, particleVolume W x i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hpos i).le
  have hsq2 : (∑ i ∈ (Finset.univ : Finset (Fin N)), ((Real.sqrt (particleVolume W x i))⁻¹) ^ 2) =
      ∑ i : Fin N, (particleVolume W x i)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [inv_pow, Real.sq_sqrt (hpos i).le]
  rw [hid, hsq1, hsq2] at hcs
  rw [harmonicMeanVolume, meanParticleVolume, div_le_div_iff₀ hinv_sum_pos hN_pos]
  simpa [sq] using hcs

/-- Harmonic-mean lower bound $E_{\mathrm{disc}} \ge \mathcal{V}(\tilde{v} / H - 1)$
(Eq. (20) of `arXiv:2403.00623v1`). -/
theorem discreteTotalError_ge_harmonic {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {vtilde : ℝ} (hv : 0 ≤ vtilde) (V : ℝ) :
    V * (vtilde / harmonicMeanVolume W x - 1) ≤
      discreteTotalError h W φ x (avgParticleVolume V N) vtilde V := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpos : ∀ i : Fin N, 0 < particleVolume W x i := particleVolume_pos (h := h) x
  have hinv_sum_pos : 0 < ∑ i : Fin N, (particleVolume W x i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hpos i)) Finset.univ_nonempty
  have hbdry := boundaryErrorTerm_nonneg (d := d) (h := h) (W := W) φ x hv
  have hsum_id : (∑ i : Fin N, ∑ j : Fin N, W ‖x i - x j‖ * avgParticleVolume V N * vtilde) - V =
      V * (vtilde / harmonicMeanVolume W x - 1) := by
    simp only [← Finset.sum_mul, particleVolume, inv_inv, harmonicMeanVolume, avgParticleVolume]
    field_simp [hN_ne, hinv_sum_pos.ne']
  rw [discreteTotalError, hsum_id]
  linarith

/-- Mean-volume lower bound $E_{\mathrm{disc}} \ge \mathcal{V}(\tilde{v} / \bar{v} - 1)$
(Eq. (21) of `arXiv:2403.00623v1`). -/
theorem discreteTotalError_ge_mean {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {vtilde : ℝ} (hv : 0 ≤ vtilde) {V : ℝ} (hV : 0 ≤ V) :
    V * (vtilde / meanParticleVolume W x - 1) ≤
      discreteTotalError h W φ x (avgParticleVolume V N) vtilde V := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hmean_pos : 0 < meanParticleVolume W x := by
    rw [meanParticleVolume]
    exact div_pos (Finset.sum_pos (fun i _ ↦ particleVolume_pos (h := h) x i)
      Finset.univ_nonempty) hN_pos
  have hinv_sum_pos : 0 < ∑ i : Fin N, (particleVolume W x i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (particleVolume_pos (h := h) x i)) Finset.univ_nonempty
  have hharm_pos : 0 < harmonicMeanVolume W x := div_pos hN_pos hinv_sum_pos
  have hdiv : vtilde / meanParticleVolume W x ≤ vtilde / harmonicMeanVolume W x :=
    div_le_div_of_nonneg_left hv hharm_pos (harmonicMeanVolume_le_mean (h := h) x)
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hdiv 1) hV)
    (discreteTotalError_ge_harmonic (h := h) φ x hv V)

/-- Non-negativity $E_{\mathrm{disc}} \ge 0$ whenever $\tilde{v} \ge \bar{v}(\mathbf{x})$
(in particular for $\tilde{v} = \sup \bar{v}$) and $\mathcal{V} \ge 0$. -/
theorem discreteTotalError_nonneg {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {vtilde : ℝ} (hv_ge : meanParticleVolume W x ≤ vtilde) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ discreteTotalError h W φ x (avgParticleVolume V N) vtilde V := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hmean_pos : 0 < meanParticleVolume W x := by
    rw [meanParticleVolume]
    exact div_pos (Finset.sum_pos (fun i _ ↦ particleVolume_pos (h := h) x i)
      Finset.univ_nonempty) hN_pos
  have hv_nonneg : 0 ≤ vtilde := le_trans hmean_pos.le hv_ge
  have hge1 : 1 ≤ vtilde / meanParticleVolume W x := (one_le_div hmean_pos).mpr hv_ge
  exact le_trans (mul_nonneg hV (sub_nonneg.mpr hge1))
    (discreteTotalError_ge_mean (h := h) φ x hv_nonneg hV)

/-- Identity $|E_{\mathrm{disc}}| = E_{\mathrm{disc}}$ from non-negativity of the discrete
total error. -/
theorem abs_discreteTotalError_eq {d N : ℕ} [NeZero N] {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {vtilde : ℝ} (hv_ge : meanParticleVolume W x ≤ vtilde) {V : ℝ} (hV : 0 ≤ V) :
    |discreteTotalError h W φ x (avgParticleVolume V N) vtilde V| =
      discreteTotalError h W φ x (avgParticleVolume V N) vtilde V :=
  abs_of_nonneg (discreteTotalError_nonneg (h := h) φ x hv_ge hV)

end Papers.arxiv_2403_00623

end
