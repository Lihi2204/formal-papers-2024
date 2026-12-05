module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier $\ell^t$ Dimensions and Non-Concentration

This module formalizes the Fourier-analytic portion of Section 2.2
of Chow–Yu, *Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Measure Fourier transforms**: continuous transform `measureFourierCoeffReal` and integer
  Fourier coefficients `measureFourierCoeff` of a finite Borel measure on $[0, 1]^k$.
- **Fourier $\ell^t$ dimensions**: integer frequency boxes `freqBox`, admissible decay exponents
  `fourierLtGrowthSet`, $\ell^t$ Fourier dimension `fourierLtDim`, $\ell^1$ and $\ell^2$
  specializations `fourierL1Dim` and `fourierL2Dim`, and the Cauchy–Schwarz sandwich
  $\frac{1}{2}\dim_{\ell^2}(\mu) \le \dim_{\ell^1}(\mu) \le \dim_{\ell^2}(\mu)$
  (`fourierL2Dim_div_two_le_fourierL1Dim`, `fourierL1Dim_le_fourierL2Dim`).
- **Non-concentration on coordinate hyperplanes and affine subspaces**: coordinate hyperplane
  nullity `measure_coord_eq_zero_of_fourierL1Dim_gt`, half-open unit cube full mass
  `measure_unitHalfOpenCube_eq_one_of_fourierL1Dim_gt`, and affine-subspace non-containment
  `not_subset_affineSubspace_of_dimH_gt`.

## Main declarations

- `Papers.arxiv_2412_12070.measureFourierCoeffReal`,
  `Papers.arxiv_2412_12070.measureFourierCoeff`,
  `Papers.arxiv_2412_12070.freqBox`,
  `Papers.arxiv_2412_12070.fourierLtGrowthSet`,
  `Papers.arxiv_2412_12070.fourierLtDim`,
  `Papers.arxiv_2412_12070.fourierL1Dim`,
  `Papers.arxiv_2412_12070.fourierL2Dim`.
- `Papers.arxiv_2412_12070.fourierL2Dim_div_two_le_fourierL1Dim`,
  `Papers.arxiv_2412_12070.fourierL1Dim_le_fourierL2Dim`,
  `Papers.arxiv_2412_12070.measure_coord_eq_zero_of_fourierL1Dim_gt`,
  `Papers.arxiv_2412_12070.measure_unitHalfOpenCube_eq_one_of_fourierL1Dim_gt`,
  `Papers.arxiv_2412_12070.not_subset_affineSubspace_of_dimH_gt`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 985–1025 (§2.2
`\label{sec: dimension}`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-- Continuous Fourier transform
$\hat{\mu}(\boldsymbol{\xi}) = \int_{[0, 1]^k} e(-\boldsymbol{\xi} \cdot \mathbf{x})\,
\mathrm{d}\mu(\mathbf{x})$ for $\boldsymbol{\xi} \in \mathbb{R}^k$. -/
noncomputable def measureFourierCoeffReal {k : ℕ} (μ : Measure (Fin k → ℝ))
    (ξ : Fin k → ℝ) : ℂ :=
  ∫ x in Set.Icc (0 : Fin k → ℝ) 1, stdAddChar (-dotReal ξ x) ∂μ

/-- Definitional expansion of `measureFourierCoeffReal`. -/
theorem measureFourierCoeffReal_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (ξ : Fin k → ℝ) :
    measureFourierCoeffReal μ ξ =
      ∫ x in Set.Icc (0 : Fin k → ℝ) 1, stdAddChar (-dotReal ξ x) ∂μ := by
  rw [measureFourierCoeffReal]

/-- Integer-frequency Fourier coefficient
$\hat{\mu}(\boldsymbol{\xi}) = \int_{[0, 1]^k} e(-\boldsymbol{\xi} \cdot \mathbf{x})\,
\mathrm{d}\mu(\mathbf{x})$ for $\boldsymbol{\xi} \in \mathbb{Z}^k$. -/
noncomputable def measureFourierCoeff {k : ℕ} (μ : Measure (Fin k → ℝ))
    (ξ : Fin k → ℤ) : ℂ :=
  measureFourierCoeffReal μ (fun j ↦ (ξ j : ℝ))

/-- Definitional expansion of `measureFourierCoeff`. -/
theorem measureFourierCoeff_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (ξ : Fin k → ℤ) :
    measureFourierCoeff μ ξ =
      ∫ x in Set.Icc (0 : Fin k → ℝ) 1, stdAddChar (-dotIntReal ξ x) ∂μ := by
  rw [measureFourierCoeff, measureFourierCoeffReal_def]
  simp_rw [dotReal_intCast_left]

/-- When $\mu([0, 1]^k{}^c) = 0$, the restricted integral defining `measureFourierCoeffReal`
equals the global integral over $\mathbb{R}^k$. -/
@[simp, grind =]
theorem measureFourierCoeffReal_eq_integral {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) (ξ : Fin k → ℝ) :
    measureFourierCoeffReal μ ξ = ∫ x, stdAddChar (-dotReal ξ x) ∂μ := by
  rw [measureFourierCoeffReal_def, ← integral_eq_setIntegral (ae_iff.mpr hμ)]

/-- When $\mu([0, 1]^k{}^c) = 0$, `measureFourierCoeff μ ξ` equals the global integral over
$\mathbb{R}^k$. -/
@[simp, grind =]
theorem measureFourierCoeff_eq_integral {k : ℕ} {μ : Measure (Fin k → ℝ)}
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) (ξ : Fin k → ℤ) :
    measureFourierCoeff μ ξ = ∫ x, stdAddChar (-dotIntReal ξ x) ∂μ := by
  rw [measureFourierCoeff, measureFourierCoeffReal_eq_integral hμ]
  simp_rw [dotReal_intCast_left]

/-- At $\boldsymbol{\xi} = \mathbf{0}$, `measureFourierCoeffReal μ 0 = (μ [0, 1]^k).toReal`. -/
@[simp, grind =]
theorem measureFourierCoeffReal_zero {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    measureFourierCoeffReal μ 0 = ((μ (Set.Icc (0 : Fin k → ℝ) 1)).toReal : ℂ) := by
  simp [measureFourierCoeffReal_def, Measure.real]

/-- At $\boldsymbol{\xi} = \mathbf{0}$, `measureFourierCoeff μ 0 = (μ [0, 1]^k).toReal`. -/
@[simp, grind =]
theorem measureFourierCoeff_zero {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    measureFourierCoeff μ 0 = ((μ (Set.Icc (0 : Fin k → ℝ) 1)).toReal : ℂ) := by
  rw [measureFourierCoeff]
  have hzero : (fun j : Fin k ↦ ((0 : Fin k → ℤ) j : ℝ)) = 0 := by ext j; simp
  rw [hzero, measureFourierCoeffReal_zero]

/-- Uniform modulus bound $|\hat{\mu}(\boldsymbol{\xi})| \le \mu([0, 1]^k)$. -/
theorem norm_measureFourierCoeffReal_le {k : ℕ} (μ : Measure (Fin k → ℝ))
    (ξ : Fin k → ℝ) :
    ‖measureFourierCoeffReal μ ξ‖ ≤ (μ (Set.Icc (0 : Fin k → ℝ) 1)).toReal := by
  rw [measureFourierCoeffReal_def]
  calc ‖∫ x in Set.Icc (0 : Fin k → ℝ) 1, stdAddChar (-dotReal ξ x) ∂μ‖
      ≤ ∫ x in Set.Icc (0 : Fin k → ℝ) 1, ‖stdAddChar (-dotReal ξ x)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _x in Set.Icc (0 : Fin k → ℝ) 1, (1 : ℝ) ∂μ := by
        simp_rw [norm_stdAddChar]
    _ = (μ (Set.Icc (0 : Fin k → ℝ) 1)).toReal := by
        simp [Measure.real]

/-- For a probability measure $\mu$, $|\hat{\mu}(\boldsymbol{\xi})| \le 1$ everywhere. -/
theorem norm_measureFourierCoeffReal_le_one {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (ξ : Fin k → ℝ) :
    ‖measureFourierCoeffReal μ ξ‖ ≤ 1 := by
  refine (norm_measureFourierCoeffReal_le μ ξ).trans ?_
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- For a probability measure $\mu$, $|\hat{\mu}(\boldsymbol{\xi})| \le 1$ for all
$\boldsymbol{\xi} \in \mathbb{Z}^k$. -/
theorem norm_measureFourierCoeff_le_one {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (ξ : Fin k → ℤ) :
    ‖measureFourierCoeff μ ξ‖ ≤ 1 :=
  norm_measureFourierCoeffReal_le_one μ _

/-- Integer $\ell^\infty$ frequency box
$\{\boldsymbol{\xi} \in \mathbb{Z}^k : \|\boldsymbol{\xi}\|_\infty \le Q\}$. -/
noncomputable def freqBox (k : ℕ) (Q : ℝ) : Finset (Fin k → ℤ) :=
  if 0 ≤ Q then Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc (-⌊Q⌋) ⌊Q⌋) else ∅

/-- Definitional expansion of `freqBox`. -/
theorem freqBox_def (k : ℕ) (Q : ℝ) :
    freqBox k Q =
      if 0 ≤ Q then Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc (-⌊Q⌋) ⌊Q⌋) else ∅ := by
  rw [freqBox]

/-- Membership characterization for `freqBox k Q`. -/
@[simp, grind =]
theorem mem_freqBox_iff {k : ℕ} {Q : ℝ} {ξ : Fin k → ℤ} :
    ξ ∈ freqBox k Q ↔ 0 ≤ Q ∧ ∀ j : Fin k, |(ξ j : ℝ)| ≤ Q := by
  rw [freqBox_def]
  split_ifs with hQ
  · simp only [hQ, true_and, Fintype.mem_piFinset, Finset.mem_Icc]
    refine forall_congr' fun j ↦ ?_
    rw [abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : (-(⌊Q⌋ : ℤ) : ℝ) ≤ (ξ j : ℝ) := by exact_mod_cast hlo
      have h2 : (ξ j : ℝ) ≤ (⌊Q⌋ : ℝ) := by exact_mod_cast hhi
      have hfl : (⌊Q⌋ : ℝ) ≤ Q := Int.floor_le Q
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨?_, Int.le_floor.mpr hhi⟩
      have hneg : -(ξ j : ℝ) ≤ Q := by linarith
      have hle_fl : -(ξ j : ℤ) ≤ ⌊Q⌋ := Int.le_floor.mpr (by exact_mod_cast hneg)
      omega
  · simp [hQ]

/-- Monotonicity of `freqBox k Q` in $Q$. -/
theorem freqBox_mono {k : ℕ} {Q₁ Q₂ : ℝ} (hQ : Q₁ ≤ Q₂) : freqBox k Q₁ ⊆ freqBox k Q₂ := by
  intro ξ hξ
  rw [mem_freqBox_iff] at hξ ⊢
  exact ⟨hξ.1.trans hQ, fun j ↦ (hξ.2 j).trans hQ⟩

/-- Exact cardinality of `freqBox k Q` for $Q \ge 0$. -/
theorem card_freqBox {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) :
    (freqBox k Q).card = (2 * ⌊Q⌋₊ + 1) ^ k := by
  rw [freqBox_def]
  simp only [hQ, ↓reduceIte, Fintype.card_piFinset_const, Int.card_Icc]
  have heq : (⌊Q⌋ + 1 - -⌊Q⌋).toNat = 2 * ⌊Q⌋₊ + 1 := by
    have hnat : (⌊Q⌋₊ : ℤ) = ⌊Q⌋ := Int.natCast_floor_eq_floor hQ
    omega
  rw [heq]

/-- Real cardinality bound $\#(\mathrm{freqBox}(k, Q)) \le (3 Q)^k$ for $Q \ge 1$. -/
theorem card_freqBox_le {k : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) :
    ((freqBox k Q).card : ℝ) ≤ (3 : ℝ) ^ k * Q ^ k := by
  rw [card_freqBox (zero_le_one.trans hQ)]
  push_cast
  have hfl : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (zero_le_one.trans hQ)
  have hbase : 2 * (⌊Q⌋₊ : ℝ) + 1 ≤ 3 * Q := by linarith
  calc (2 * (⌊Q⌋₊ : ℝ) + 1) ^ k ≤ (3 * Q) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = (3 : ℝ) ^ k * Q ^ k := mul_pow 3 Q k

/-- The origin $\mathbf{0}$ belongs to `freqBox k Q` whenever $Q \ge 0$. -/
theorem zero_mem_freqBox {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) : (0 : Fin k → ℤ) ∈ freqBox k Q :=
  mem_freqBox_iff.mpr ⟨hQ, fun _ ↦ by simpa using hQ⟩

/-- Set of admissible Fourier $\ell^t$ decay exponents:
$s \ge 0$ such that $\sum_{\|\boldsymbol{\xi}\|_\infty \le Q} |\hat{\mu}(\boldsymbol{\xi})|^t \le
C Q^{k - s}$ for all $Q \ge 1$ and some $C > 0$. -/
def fourierLtGrowthSet {k : ℕ} (t : ℝ) (μ : Measure (Fin k → ℝ)) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∃ C > 0, ∀ Q : ℝ, 1 ≤ Q →
    (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ t) ≤ C * Q ^ ((k : ℝ) - s)}

/-- Definitional expansion of `fourierLtGrowthSet`. -/
theorem fourierLtGrowthSet_def {k : ℕ} (t : ℝ) (μ : Measure (Fin k → ℝ)) :
    fourierLtGrowthSet t μ =
      {s : ℝ | 0 ≤ s ∧ ∃ C > 0, ∀ Q : ℝ, 1 ≤ Q →
        (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ t) ≤ C * Q ^ ((k : ℝ) - s)} := by
  rw [fourierLtGrowthSet]

/-- Fourier $\ell^t$ dimension $\dim_{\ell^t}(\mu) = \sup\{s \ge 0 :
\sum_{\|\boldsymbol{\xi}\|_\infty \le Q} |\hat{\mu}(\boldsymbol{\xi})|^t \ll Q^{k - s}\}$. -/
noncomputable def fourierLtDim {k : ℕ} (t : ℝ) (μ : Measure (Fin k → ℝ)) : ℝ :=
  sSup (fourierLtGrowthSet t μ)

/-- Definitional expansion of `fourierLtDim`. -/
theorem fourierLtDim_def {k : ℕ} (t : ℝ) (μ : Measure (Fin k → ℝ)) :
    fourierLtDim t μ = sSup (fourierLtGrowthSet t μ) := by
  rw [fourierLtDim]

/-- Fourier $\ell^1$ dimension $\dim_{\ell^1}(\mu)$. -/
noncomputable def fourierL1Dim {k : ℕ} (μ : Measure (Fin k → ℝ)) : ℝ :=
  fourierLtDim 1 μ

/-- Definitional expansion of `fourierL1Dim`. -/
theorem fourierL1Dim_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    fourierL1Dim μ = fourierLtDim 1 μ := by
  rw [fourierL1Dim]

/-- Fourier $\ell^2$ dimension $\dim_{\ell^2}(\mu)$. -/
noncomputable def fourierL2Dim {k : ℕ} (μ : Measure (Fin k → ℝ)) : ℝ :=
  fourierLtDim 2 μ

/-- Definitional expansion of `fourierL2Dim`. -/
theorem fourierL2Dim_def {k : ℕ} (μ : Measure (Fin k → ℝ)) :
    fourierL2Dim μ = fourierLtDim 2 μ := by
  rw [fourierL2Dim]

/-- Zero belongs to `fourierLtGrowthSet t μ` for any probability measure $\mu$ and $t \ge 0$. -/
theorem zero_mem_fourierLtGrowthSet {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] : (0 : ℝ) ∈ fourierLtGrowthSet t μ := by
  refine ⟨le_rfl, (3 : ℝ) ^ k, by positivity, fun Q hQ ↦ ?_⟩
  have hterm : ∀ ξ : Fin k → ℤ, ‖measureFourierCoeff μ ξ‖ ^ t ≤ 1 := fun ξ ↦
    Real.rpow_le_one (norm_nonneg _) (norm_measureFourierCoeff_le_one μ ξ) ht
  calc (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ t)
      ≤ ∑ _ξ ∈ freqBox k Q, (1 : ℝ) := Finset.sum_le_sum fun ξ _ ↦ hterm ξ
    _ = ((freqBox k Q).card : ℝ) := by simp
    _ ≤ (3 : ℝ) ^ k * Q ^ k := card_freqBox_le hQ
    _ = (3 : ℝ) ^ k * Q ^ ((k : ℝ) - 0) := by simp [Real.rpow_natCast]

/-- For a measure assigning positive mass to $[0, 1]^k$, every
$s \in \mathrm{fourierLtGrowthSet}\,t\,\mu$ satisfies $s \le k$. -/
theorem le_dim_of_mem_fourierLtGrowthSet {k : ℕ} {t : ℝ} (μ : Measure (Fin k → ℝ))
    [IsFiniteMeasure μ] (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1))
    {s : ℝ} (hs : s ∈ fourierLtGrowthSet t μ) : s ≤ (k : ℝ) := by
  obtain ⟨_, C, hC, hbound⟩ := hs
  by_contra hlt
  push Not at hlt
  have hpos_0 : 0 < ‖measureFourierCoeff μ 0‖ ^ t := by
    rw [measureFourierCoeff_zero, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)) t
  have htend : Filter.Tendsto (fun Q : ℝ ↦ C * Q ^ ((k : ℝ) - s)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop (sub_pos.mpr hlt)
    have h2 : (fun Q : ℝ ↦ Q ^ ((k : ℝ) - s)) = (fun Q : ℝ ↦ Q ^ (-(s - (k : ℝ)))) := by
      ext Q; ring_nf
    simpa [h2] using h1.const_mul C
  obtain ⟨Q₀, hQ₀⟩ :=
    ((tendsto_order.mp htend).2 (‖measureFourierCoeff μ 0‖ ^ t) hpos_0).exists_forall_of_atTop
  let Q : ℝ := max 1 Q₀
  have hQ1 : 1 ≤ Q := le_max_left 1 Q₀
  have hQ_ge : Q₀ ≤ Q := le_max_right 1 Q₀
  have hsingle : ‖measureFourierCoeff μ 0‖ ^ t ≤
      ∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ t :=
    Finset.single_le_sum (fun ξ _ ↦ Real.rpow_nonneg (norm_nonneg _) t)
      (zero_mem_freqBox (zero_le_one.trans hQ1))
  exact (hsingle.trans (hbound Q hQ1)).not_gt (hQ₀ Q hQ_ge)

/-- `fourierLtGrowthSet t μ` is bounded above whenever $\mu([0, 1]^k) > 0$. -/
theorem bddAbove_fourierLtGrowthSet {k : ℕ} (t : ℝ) (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1)) :
    BddAbove (fourierLtGrowthSet t μ) :=
  ⟨(k : ℝ), fun _ hs ↦ le_dim_of_mem_fourierLtGrowthSet μ hμ hs⟩

/-- Nonnegativity $0 \le \dim_{\ell^t}(\mu)$ for any probability measure $\mu$ and $t \ge 0$. -/
theorem fourierLtDim_nonneg {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1)) :
    0 ≤ fourierLtDim t μ :=
  le_csSup (bddAbove_fourierLtGrowthSet t μ hμ) (zero_mem_fourierLtGrowthSet ht μ)

/-- Dimensional upper bound $\dim_{\ell^t}(\mu) \le k$ for any probability measure $\mu$
with $\mu([0, 1]^k) > 0$ and $t \ge 0$. -/
theorem fourierLtDim_le_dim {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1)) :
    fourierLtDim t μ ≤ (k : ℝ) :=
  csSup_le ⟨0, zero_mem_fourierLtGrowthSet ht μ⟩ fun _ hs ↦
    le_dim_of_mem_fourierLtGrowthSet μ hμ hs

/-- `fourierLtGrowthSet t μ` is downward closed on $[0, \infty)$. -/
theorem mem_fourierLtGrowthSet_of_le {k : ℕ} {t : ℝ} {μ : Measure (Fin k → ℝ)}
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (hs₂ : s₂ ∈ fourierLtGrowthSet t μ) :
    s₁ ∈ fourierLtGrowthSet t μ := by
  obtain ⟨_, C, hC, hbound⟩ := hs₂
  refine ⟨hs₁, C, hC, fun Q hQ ↦ (hbound Q hQ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) hC.le

/-- Any exponent $s < \dim_{\ell^t}(\mu)$ belongs to `fourierLtGrowthSet t μ`, yielding a
polynomial bound $\sum_{\|\boldsymbol{\xi}\|_\infty \le Q} |\hat{\mu}(\boldsymbol{\xi})|^t \le
C Q^{k - s}$ for all $Q \ge 1$. -/
theorem sum_freqBox_le_of_lt_fourierLtDim {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : s < fourierLtDim t μ) :
    ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
      (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ t) ≤ C * Q ^ ((k : ℝ) - s) := by
  obtain ⟨s', hs'_mem, hss'⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_fourierLtGrowthSet ht μ⟩ hs
  rcases le_total 0 s with hs0 | hs0
  · exact (mem_fourierLtGrowthSet_of_le hs0 hss'.le hs'_mem).2
  · obtain ⟨hs'_nn, C, hC, hbound⟩ := hs'_mem
    refine ⟨C, hC, fun Q hQ ↦ (hbound Q hQ).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) hC.le

/-- Natural-number threshold criterion for `fourierLtDim t μ`: $s \le \dim_{\ell^t}(\mu)$ if
the $\ell^t$ box sum is $O(Q^{k - s})$ for $Q \in \mathbb{N}_{\ge 1}$. -/
theorem le_fourierLtDim_of_nat_bound {k : ℕ} {t : ℝ} (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1)) {s : ℝ} (hs : 0 ≤ s)
    (hbound : ∃ C > (0 : ℝ), ∀ Q : ℕ, 1 ≤ Q →
      (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ t) ≤ C * (Q : ℝ) ^ ((k : ℝ) - s)) :
    s ≤ fourierLtDim t μ := by
  refine le_csSup (bddAbove_fourierLtGrowthSet t μ hμ) ⟨hs, ?_⟩
  obtain ⟨C, hC, hnat⟩ := hbound
  refine ⟨C, hC, fun Q hQ ↦ ?_⟩
  let N : ℕ := ⌊Q⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hQ
  have hN_le_Q : (N : ℝ) ≤ Q := Nat.floor_le (zero_le_one.trans hQ)
  have hbox_eq : freqBox k Q = freqBox k (N : ℝ) := by
    ext ξ
    simp only [mem_freqBox_iff]
    refine ⟨fun ⟨_, hξ⟩ ↦ ⟨by positivity, fun j ↦ ?_⟩,
      fun ⟨_, hξ⟩ ↦ ⟨zero_le_one.trans hQ, fun j ↦ (hξ j).trans hN_le_Q⟩⟩
    have hfl : (|(ξ j : ℝ)| : ℝ) ≤ (N : ℝ) := by
      rw [← Int.cast_abs]
      have habs_le : |ξ j| ≤ ⌊Q⌋ := by
        rw [Int.le_floor]
        exact_mod_cast hξ j
      have hcast : (⌊Q⌋ : ℤ) = (N : ℤ) := (Int.natCast_floor_eq_floor (zero_le_one.trans hQ)).symm
      exact_mod_cast (habs_le.trans_eq hcast)
    exact hfl
  rw [hbox_eq]
  have hle_k : s ≤ (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpos_0 : 0 < ‖measureFourierCoeff μ 0‖ ^ t := by
      rw [measureFourierCoeff_zero, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)) t
    have htend : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ ((k : ℝ) - s)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
      have h2 : (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) - s)) =
          (fun n : ℕ ↦ (n : ℝ) ^ (-(s - (k : ℝ)))) := by ext n; ring_nf
      simpa [Function.comp, h2] using h1.const_mul C
    obtain ⟨M, hM⟩ :=
      ((tendsto_order.mp htend).2 (‖measureFourierCoeff μ 0‖ ^ t) hpos_0).exists_forall_of_atTop
    let M' : ℕ := max 1 M
    have hsingle : ‖measureFourierCoeff μ 0‖ ^ t ≤
        ∑ ξ ∈ freqBox k (M' : ℝ), ‖measureFourierCoeff μ ξ‖ ^ t :=
      Finset.single_le_sum (fun ξ _ ↦ Real.rpow_nonneg (norm_nonneg _) t)
        (zero_mem_freqBox (by positivity))
    exact (hsingle.trans (hnat M' (le_max_left 1 M))).not_gt (hM M' (le_max_right 1 M))
  calc (∑ ξ ∈ freqBox k (N : ℝ), ‖measureFourierCoeff μ ξ‖ ^ t)
      ≤ C * (N : ℝ) ^ ((k : ℝ) - s) := hnat N hN1
    _ ≤ C * Q ^ ((k : ℝ) - s) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hN_le_Q (sub_nonneg.mpr hle_k)) hC.le

/-- **Cauchy–Schwarz upper bound (line 996)**: $\dim_{\ell^1}(\mu) \le \dim_{\ell^2}(\mu)$ for
any probability measure $\mu$ with $\mu([0, 1]^k) > 0$. -/
theorem fourierL1Dim_le_fourierL2Dim {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1)) :
    fourierL1Dim μ ≤ fourierL2Dim μ := by
  rw [fourierL1Dim_def, fourierL2Dim_def]
  refine csSup_le ⟨0, zero_mem_fourierLtGrowthSet zero_le_one μ⟩ fun s hs ↦ ?_
  refine le_csSup (bddAbove_fourierLtGrowthSet 2 μ hμ) ?_
  obtain ⟨hs0, C, hC, hbound⟩ := hs
  refine ⟨hs0, C, hC, fun Q hQ ↦ ?_⟩
  have hle1 : ∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (2 : ℝ) ≤
      ∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (1 : ℝ) := by
    refine Finset.sum_le_sum fun ξ _ ↦ ?_
    rw [Real.rpow_one]
    exact Real.rpow_le_self_of_le_one (norm_nonneg _) (norm_measureFourierCoeff_le_one μ ξ)
      one_le_two
  exact hle1.trans (hbound Q hQ)

/-- **Cauchy–Schwarz lower bound (line 996)**:
$\frac{1}{2}\dim_{\ell^2}(\mu) \le \dim_{\ell^1}(\mu)$ for any probability measure $\mu$ with
$\mu([0, 1]^k) > 0$. -/
theorem fourierL2Dim_div_two_le_fourierL1Dim {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1)) :
    fourierL2Dim μ / 2 ≤ fourierL1Dim μ := by
  rw [fourierL2Dim_def, fourierL1Dim_def, div_le_iff₀ zero_lt_two]
  refine csSup_le ⟨0, zero_mem_fourierLtGrowthSet zero_le_two μ⟩ fun s hs ↦ ?_
  rw [← div_le_iff₀ zero_lt_two]
  refine le_csSup (bddAbove_fourierLtGrowthSet 1 μ hμ) ?_
  obtain ⟨hs0, C, hC, hbound⟩ := hs
  refine ⟨div_nonneg hs0 zero_le_two, Real.sqrt ((3 : ℝ) ^ k * C),
    Real.sqrt_pos.mpr (by positivity), fun Q hQ ↦ ?_⟩
  have hcs : (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (1 : ℝ)) ^ 2 ≤
      ((freqBox k Q).card : ℝ) * ∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (2 : ℝ) := by
    simpa [Real.rpow_one, Real.rpow_two] using
      (sq_sum_le_card_mul_sum_sq (s := freqBox k Q) (f := fun ξ ↦ ‖measureFourierCoeff μ ξ‖))
  have hprod : ((freqBox k Q).card : ℝ) * ∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (2 : ℝ) ≤
      ((3 : ℝ) ^ k * C) * (Q ^ ((k : ℝ) - s / 2)) ^ 2 := by
    have hcard := card_freqBox_le (k := k) hQ
    have h2 := hbound Q hQ
    have hq_exp : Q ^ k * Q ^ ((k : ℝ) - s) = (Q ^ ((k : ℝ) - s / 2)) ^ 2 := by
      have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
      rw [← Real.rpow_natCast Q k, ← Real.rpow_add hQ_pos, ← Real.rpow_two,
        ← Real.rpow_mul hQ_pos.le]
      congr 1
      ring
    calc ((freqBox k Q).card : ℝ) * ∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (2 : ℝ)
        ≤ ((3 : ℝ) ^ k * Q ^ k) * (C * Q ^ ((k : ℝ) - s)) :=
          mul_le_mul hcard h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ((3 : ℝ) ^ k * C) * (Q ^ k * Q ^ ((k : ℝ) - s)) := by ring
      _ = ((3 : ℝ) ^ k * C) * (Q ^ ((k : ℝ) - s / 2)) ^ 2 := by rw [hq_exp]
  have hsq : (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff μ ξ‖ ^ (1 : ℝ)) ^ 2 ≤
      (Real.sqrt ((3 : ℝ) ^ k * C) * Q ^ ((k : ℝ) - s / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs.trans hprod
  have hrhs_nn : 0 ≤ Real.sqrt ((3 : ℝ) ^ k * C) * Q ^ ((k : ℝ) - s / 2) := by positivity
  exact le_of_sq_le_sq hsq hrhs_nn

/-- Coordinate-hyperplane nullity: if $\mu$ is a Borel probability measure supported on $[0, 1]^k$
($\mu([0, 1]^k{}^c) = 0$) with $\dim_{\ell^1}(\mu) > k - 1$, then every coordinate hyperplane
$\{\mathbf{x} : x_j = c\}$ has $\mu$-measure $0$. -/
theorem measure_coord_eq_zero_of_fourierL1Dim_gt {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hdim : (k : ℝ) - 1 < fourierL1Dim μ) (j : Fin k) (c : ℝ) :
    μ {x : Fin k → ℝ | x j = c} = 0 := by
  obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hdim
  obtain ⟨C, hC, hbound⟩ := sum_freqBox_le_of_lt_fourierLtDim zero_le_one hs_lt
  let H : Set (Fin k → ℝ) := {x | x j = c}
  have hH_meas : MeasurableSet H :=
    (isClosed_eq (continuous_apply j) continuous_const).measurableSet
  have hle_real : ∀ Q : ℕ, 1 ≤ Q →
      μ.real H ≤ C * (Q : ℝ) ^ ((k : ℝ) - s - 1) := fun Q hQ ↦ by
    have hQ1_pos : (0 : ℝ) < ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Q
    have hQ1_ne : ((Q + 1 : ℕ) : ℝ) ≠ 0 := hQ1_pos.ne'
    let F : (Fin k → ℝ) → ℝ := fun x ↦
      (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))‖ ^ 2
    have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ by dsimp only [F]; positivity
    have hF_cont : Continuous F := by
      have heq : F = fun x ↦
          (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))‖ ^ 2 := rfl
      rw [heq]
      fun_prop
    have hF_one : ∀ x ∈ H, F x = 1 := fun x hx ↦ by
      have hxj : x j - c = 0 := sub_eq_zero.mpr hx
      dsimp only [F]
      have hsum : (∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))) =
          ((Q + 1 : ℕ) : ℂ) := by
        simp [hxj]
      rw [hsum, Complex.norm_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hQ1_ne)
    have hF_int : Integrable F μ := by
      have hbd : ∀ x, ‖F x‖ ≤ 1 := fun x ↦ by
        rw [Real.norm_of_nonneg (hF_nn x)]
        have hsum_le : ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))‖ ≤
            ((Q + 1 : ℕ) : ℝ) := by
          calc ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))‖
              ≤ ∑ _r ∈ Finset.range (Q + 1), (1 : ℝ) :=
                (norm_sum_le _ _).trans_eq (by
                  simp only [norm_stdAddChar, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                    mul_one])
            _ = ((Q + 1 : ℕ) : ℝ) := by simp
        calc (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
              ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))‖ ^ 2
            ≤ (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((Q + 1 : ℕ) : ℝ) ^ 2 := by gcongr
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hQ1_ne)
      exact Integrable.of_bound hF_cont.aestronglyMeasurable 1 (Eventually.of_forall hbd)
    have hF_expand : ∀ x : Fin k → ℝ, (F x : ℂ) = (((Q + 1 : ℕ) : ℂ) ^ 2)⁻¹ *
        ∑ r ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
          stdAddChar (((r : ℤ) - (l : ℤ) : ℤ) * (-c)) *
            stdAddChar (-dotIntReal (fun i ↦ if i = j then (l : ℤ) - (r : ℤ) else 0) x) := by
      intro x
      dsimp only [F]
      push_cast
      rw [← Complex.mul_conj', starRingEnd_apply]
      congr 1
      have hstar_sum : star (∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - c))) =
          ∑ l ∈ Finset.range (Q + 1), star (stdAddChar ((l : ℝ) * (x j - c))) :=
        map_sum (starRingEnd ℂ) _ _
      rw [hstar_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hconj : star (stdAddChar ((l : ℝ) * (x j - c))) =
          stdAddChar (-(l : ℝ) * (x j - c)) := by
        rw [stdAddChar_def, stdAddChar_def, CircleMethod.star_stdExp, neg_mul]
      rw [hconj, ← stdAddChar_add, ← stdAddChar_add]
      congr 1
      have hdot : dotIntReal (fun i ↦ if i = j then (l : ℤ) - (r : ℤ) else 0) x =
          ((l : ℝ) - (r : ℝ)) * x j := by
        rw [dotIntReal_def, Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hdot]
      ring
    have hint_F_eq : (∫ x, (F x : ℂ) ∂μ) = (((Q + 1 : ℕ) : ℂ) ^ 2)⁻¹ *
        ∑ r ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
          stdAddChar (((r : ℤ) - (l : ℤ) : ℤ) * (-c)) *
            measureFourierCoeff μ (fun i ↦ if i = j then (l : ℤ) - (r : ℤ) else 0) := by
      simp_rw [hF_expand]
      rw [integral_const_mul]
      congr 1
      have hint_term : ∀ r l : ℕ, Integrable (fun x : Fin k → ℝ ↦
          stdAddChar (((r : ℤ) - (l : ℤ) : ℤ) * (-c)) *
            stdAddChar (-dotIntReal (fun i ↦ if i = j then (l : ℤ) - (r : ℤ) else 0) x)) μ :=
        fun r l ↦ by
          refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1
            (Eventually.of_forall fun x ↦ ?_)
          · simp_rw [dotIntReal_def]
            fun_prop
          · rw [norm_mul, norm_stdAddChar, norm_stdAddChar, mul_one]
      rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun l _ ↦ hint_term r l]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ hint_term r l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, measureFourierCoeff_eq_integral hμ_supp]
    have hnorm_int : ∫ x, F x ∂μ ≤ (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((Q + 1 : ℕ) : ℝ) *
          ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖ := by
      have hreal : ‖(∫ x, (F x : ℂ) ∂μ)‖ = ∫ x, F x ∂μ := by
        have hint_cast : (∫ x, (F x : ℂ) ∂μ) = ((∫ x, F x ∂μ : ℝ) : ℂ) := integral_ofReal
        rw [hint_cast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hF_nn)]
      rw [← hreal, hint_F_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
      let g : ℤ → ℝ := fun m ↦ ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖
      calc ‖∑ r ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
              stdAddChar (((r : ℤ) - (l : ℤ) : ℤ) * (-c)) *
                measureFourierCoeff μ (fun i ↦ if i = j then (l : ℤ) - (r : ℤ) else 0)‖
          ≤ ∑ r ∈ Finset.range (Q + 1),
              ‖∑ l ∈ Finset.range (Q + 1),
                stdAddChar (((r : ℤ) - (l : ℤ) : ℤ) * (-c)) *
                  measureFourierCoeff μ (fun i ↦ if i = j then (l : ℤ) - (r : ℤ) else 0)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), g ((l : ℤ) - (r : ℤ)) := by
            refine Finset.sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans ?_
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [norm_mul, norm_stdAddChar, one_mul]
        _ ≤ ∑ _r ∈ Finset.range (Q + 1), ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), g m := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_le : r ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            calc ∑ l ∈ Finset.range (Q + 1), g ((l : ℤ) - (r : ℤ))
                = ∑ m ∈ (Finset.range (Q + 1)).image (fun l : ℕ ↦ (l : ℤ) - (r : ℤ)), g m := by
                  rw [Finset.sum_image]
                  intro a _ b _ hab
                  have hab_nat : (a : ℤ) = (b : ℤ) := sub_left_injective hab
                  exact Int.ofNat.inj hab_nat
              _ ≤ ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), g m := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
                  intro m hm
                  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
                  have hl_le : l ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ = ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((Q + 1 : ℕ) : ℝ) * g m := by
            rw [Finset.sum_comm]
            simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_single : ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
        ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖ ≤
        ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
      let emb : ℤ → (Fin k → ℤ) := fun m i ↦ if i = j then m else 0
      have hemb_inj : Function.Injective emb := fun m₁ m₂ heq ↦ by
        simpa [emb] using congrFun heq j
      calc ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ‖measureFourierCoeff μ (emb m)‖
          = ∑ ξ ∈ (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).image emb, ‖measureFourierCoeff μ ξ‖ := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
        _ ≤ ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
            intro ξ hξ
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hξ
            obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
            rw [mem_freqBox_iff]
            refine ⟨by positivity, fun i ↦ ?_⟩
            by_cases hij : i = j
            · subst hij
              simp only [emb, ↓reduceIte]
              rw [abs_le]
              exact ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
            · simp [emb, hij]
    have hμ_le_int : μ.real H ≤ ∫ x, F x ∂μ := by
      have h1 : μ.real H = ∫ x in H, (1 : ℝ) ∂μ := by simp [Measure.real]
      have h2 : ∫ x in H, (1 : ℝ) ∂μ = ∫ x in H, F x ∂μ :=
        setIntegral_congr_fun hH_meas fun x hx ↦ (hF_one x hx).symm
      rw [h1, h2]
      exact setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hbox_bound := hbound (Q : ℝ) hQ1
    simp only [Real.rpow_one] at hbox_bound
    have hinv_le : ((Q + 1 : ℕ) : ℝ)⁻¹ ≤ (Q : ℝ)⁻¹ :=
      inv_anti₀ hQ_pos (by push_cast; linarith)
    have hcancel : (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((Q + 1 : ℕ) : ℝ) *
          ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖ =
        ((Q + 1 : ℕ) : ℝ)⁻¹ *
          ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
            ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖ := by
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1
      field_simp [hQ1_ne]
    calc μ.real H ≤ ∫ x, F x ∂μ := hμ_le_int
      _ ≤ (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ((Q + 1 : ℕ) : ℝ) *
              ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖ := hnorm_int
      _ = ((Q + 1 : ℕ) : ℝ)⁻¹ *
            ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
              ‖measureFourierCoeff μ (fun i ↦ if i = j then m else 0)‖ := hcancel
      _ ≤ (Q : ℝ)⁻¹ * ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ :=
          mul_le_mul hinv_le hsum_single (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (inv_nonneg.mpr hQ_pos.le)
      _ ≤ (Q : ℝ)⁻¹ * (C * (Q : ℝ) ^ ((k : ℝ) - s)) :=
          mul_le_mul_of_nonneg_left hbox_bound (inv_nonneg.mpr hQ_pos.le)
      _ = C * (Q : ℝ) ^ ((k : ℝ) - s - 1) := by
          rw [← Real.rpow_neg_one (Q : ℝ), mul_left_comm, ← Real.rpow_add hQ_pos]
          congr 2
          ring
  have hexp_neg : 0 < s + 1 - (k : ℝ) := by linarith
  have htend :
      Filter.Tendsto (fun Q : ℕ ↦ C * ((Q + 1 : ℕ) : ℝ) ^ ((k : ℝ) - s - 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hexp_neg).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 : (fun Q : ℕ ↦ C * ((Q + 1 : ℕ) : ℝ) ^ ((k : ℝ) - s - 1)) =
        fun Q : ℕ ↦ C * ((Q + 1 : ℕ) : ℝ) ^ (-(s + 1 - (k : ℝ))) := by
      ext Q; congr 2; ring
    have h3 :
        Filter.Tendsto (fun Q : ℕ ↦ C * ((Q + 1 : ℕ) : ℝ) ^ (-(s + 1 - (k : ℝ))))
          atTop (𝓝 0) := by
      simpa [Function.comp] using h1.const_mul C
    exact h2 ▸ h3
  have hreal0 : μ.real H = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun Q ↦ ?_
    exact hle_real (Q + 1) (Nat.le_add_left 1 Q)
  exact ((ENNReal.toReal_eq_zero_iff (μ H)).mp hreal0).resolve_right (measure_ne_top μ H)

/-- Half-open unit-cube full measure: if $\mu$ is a Borel probability measure supported on
$[0, 1]^k$ with $\dim_{\ell^1}(\mu) > k - 1$, then $\mu([0, 1)^k) = 1$. -/
theorem measure_unitHalfOpenCube_eq_one_of_fourierL1Dim_gt {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hdim : (k : ℝ) - 1 < fourierL1Dim μ) :
    μ (unitHalfOpenCube k) = 1 := by
  have hsub : (unitHalfOpenCube k)ᶜ ⊆
      (Set.Icc (0 : Fin k → ℝ) 1)ᶜ ∪ ⋃ j : Fin k, {x : Fin k → ℝ | x j = 1} := by
    intro x hx
    by_cases hx_cube : x ∈ Set.Icc (0 : Fin k → ℝ) 1
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      by_contra hnot
      push Not at hnot
      apply hx
      rw [mem_unitHalfOpenCube]
      intro j
      exact ⟨hx_cube.1 j, lt_of_le_of_ne (hx_cube.2 j) (hnot j)⟩
    · exact Or.inl hx_cube
  have hnull_faces : μ (⋃ j : Fin k, {x : Fin k → ℝ | x j = 1}) = 0 :=
    measure_iUnion_null fun j ↦ measure_coord_eq_zero_of_fourierL1Dim_gt μ hμ_supp hdim j 1
  have hcompl0 : μ (unitHalfOpenCube k)ᶜ = 0 := by
    refine measure_mono_null hsub ?_
    rw [measure_union_null hμ_supp hnull_faces]
  rwa [prob_compl_eq_zero_iff (measurableSet_unitHalfOpenCube k)] at hcompl0

/-- Affine-subspace non-containment: if $K \subseteq \mathbb{R}^k$ has
$\dim_{\mathrm{H}}(K) > k - 1$, then $K$ is not contained in any proper affine subspace (or affine
hyperplane) of $\mathbb{R}^k$. -/
theorem not_subset_affineSubspace_of_dimH_gt {k : ℕ} {K : Set (Fin k → ℝ)}
    (hdim : ENNReal.ofReal ((k : ℝ) - 1) < dimH K)
    (S : AffineSubspace ℝ (Fin k → ℝ)) (hS : S ≠ ⊤) : ¬K ⊆ (S : Set (Fin k → ℝ)) := by
  intro hsub
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [hemp, dimH_empty] at hdim
    exact not_lt_zero hdim
  obtain ⟨p, hpK⟩ := hK_ne
  have hpS : p ∈ S := hsub hpK
  have hlt_finrank : Module.finrank ℝ S.direction < k := by
    have hne_top : S.direction ≠ ⊤ := fun hdir ↦ hS (AffineSubspace.ext_of_direction_eq
      (hdir.trans (AffineSubspace.direction_top ℝ (Fin k → ℝ) (Fin k → ℝ)).symm)
      ⟨p, hpS, trivial⟩)
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hne_top
  let φ : S.direction → (Fin k → ℝ) := fun v ↦ (v : Fin k → ℝ) + p
  have hφ_range : Set.range φ = (S : Set (Fin k → ℝ)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, φ]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      exact S.vadd_mem_of_mem_direction hv hpS
    · intro hx
      refine ⟨⟨x - p, S.vsub_mem_direction hx hpS⟩, ?_⟩
      simp
  have hφ_diff : Differentiable ℝ φ :=
    (S.direction.subtypeL.differentiable).add (differentiable_const p)
  have hdim_S : dimH (S : Set (Fin k → ℝ)) ≤ (Module.finrank ℝ S.direction : ℝ≥0∞) := by
    rw [← hφ_range]
    exact hφ_diff.dimH_range_le
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have : Module.finrank ℝ S.direction < 0 := hlt_finrank
    omega
  have hfin_le : (Module.finrank ℝ S.direction : ℝ) ≤ (k : ℝ) - 1 := by
    have hnat : Module.finrank ℝ S.direction ≤ k - 1 := Nat.le_pred_of_lt hlt_finrank
    have hreal : (Module.finrank ℝ S.direction : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hk_pos, Nat.cast_one] at hreal
  have hdim_le : dimH K ≤ ENNReal.ofReal ((k : ℝ) - 1) := by
    calc dimH K ≤ dimH (S : Set (Fin k → ℝ)) := dimH_mono hsub
      _ ≤ (Module.finrank ℝ S.direction : ℝ≥0∞) := hdim_S
      _ = ENNReal.ofReal (Module.finrank ℝ S.direction : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((k : ℝ) - 1) := ENNReal.ofReal_le_ofReal hfin_le
  exact hdim.not_ge hdim_le

end Papers.arxiv_2412_12070
