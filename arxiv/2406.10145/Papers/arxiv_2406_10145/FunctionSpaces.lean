module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2406_10145.Basic
public import TauCeti.Analysis.InnerProductSpace.L2.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.HilbertBasis
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Multivariate Function Spaces and Cubature Exactness

Product probability measures, univariate and multivariate Fourier/cosine/Chebyshev complete
orthonormal systems (`HilbertBasis`), function spaces `\mathcal{F}^{\mathrm{Four}}`,
`\mathcal{F}^{\mathrm{cos}}`, `\mathcal{F}^{\mathrm{Cheb}}` and `\Lambda`-supported subspaces, and
general cubature exactness, non-aliasing, bi-orthonormality, and measurement-matrix rank lower
bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_10145.unitIntervalMeasure`, `Papers.arxiv_2406_10145.unitCubeMeasure`,
  `Papers.arxiv_2406_10145.chebyshevUnitMeasure`,
  `Papers.arxiv_2406_10145.chebyshevCubeMeasure`, `Papers.arxiv_2406_10145.fourierBasis`,
  `Papers.arxiv_2406_10145.cosineBasis`, `Papers.arxiv_2406_10145.chebyshevBasis`: product
  probability measures and multivariate orthonormal bases.
- `Papers.arxiv_2406_10145.InFourierSpace`, `Papers.arxiv_2406_10145.InFourierTruncated`,
  `Papers.arxiv_2406_10145.InCosineSpace`, `Papers.arxiv_2406_10145.InCosineTruncated`,
  `Papers.arxiv_2406_10145.InChebyshevSpace`, `Papers.arxiv_2406_10145.InChebyshevTruncated`,
  `Papers.arxiv_2406_10145.fourierCoeff`, `Papers.arxiv_2406_10145.cosineCoeff`,
  `Papers.arxiv_2406_10145.chebyshevCoeff`,
  `Papers.arxiv_2406_10145.inChebyshevTruncated_iff_inCosineTruncated`: function spaces, `L^2`
  membership, coefficient recovery, and cosine-Chebyshev equivalence.
- `Papers.arxiv_2406_10145.fourierUnitHilbertBasis`,
  `Papers.arxiv_2406_10145.cosineUnitHilbertBasis`,
  `Papers.arxiv_2406_10145.chebyshevUnitHilbertBasis`,
  `Papers.arxiv_2406_10145.fourierCubeHilbertBasis`,
  `Papers.arxiv_2406_10145.cosineCubeHilbertBasis`,
  `Papers.arxiv_2406_10145.chebyshevCubeHilbertBasis`,
  `Papers.arxiv_2406_10145.fourierCubeHilbertBasis_repr_apply`,
  `Papers.arxiv_2406_10145.cosineCubeHilbertBasis_repr_apply`,
  `Papers.arxiv_2406_10145.chebyshevCubeHilbertBasis_repr_apply`,
  `Papers.arxiv_2406_10145.orthogonal_span_fourierCubeHilbertBasis`,
  `Papers.arxiv_2406_10145.orthogonal_span_cosineCubeHilbertBasis`,
  `Papers.arxiv_2406_10145.orthogonal_span_chebyshevCubeHilbertBasis`,
  `Papers.arxiv_2406_10145.ae_eq_zero_of_forall_fourierCoeff_eq_zero`,
  `Papers.arxiv_2406_10145.ae_eq_zero_of_forall_cosineCoeff_eq_zero`,
  `Papers.arxiv_2406_10145.ae_eq_zero_of_forall_chebyshevCoeff_eq_zero`: univariate and
  multivariate `L^2` Hilbert bases, coordinate identifications, trivial orthogonal complements, and
  almost-everywhere uniqueness from vanishing expansion coefficients.
- `Papers.arxiv_2406_10145.CubatureRule`,
  `Papers.arxiv_2406_10145.cubature_exact_chebyshev_iff`,
  `Papers.arxiv_2406_10145.cubature_exact_cosine_iff`,
  `Papers.arxiv_2406_10145.cubature_exact_fourier_iff`,
  `Papers.arxiv_2406_10145.cubature_biorthonormal_reconstruct_chebyshev_iff`,
  `Papers.arxiv_2406_10145.cubature_reconstruct_chebyshev_iff`,
  `Papers.arxiv_2406_10145.cubature_reconstruct_cosine_iff`,
  `Papers.arxiv_2406_10145.cubature_reconstruct_fourier_iff`,
  `Papers.arxiv_2406_10145.cubature_biorthonormal_iff_matrix_eq_diagonal`,
  `Papers.arxiv_2406_10145.card_le_of_matrix_eq_diagonal`,
  `Papers.arxiv_2406_10145.card_le_of_cubature_biorthonormal`: cubature exactness, non-aliasing,
  bi-orthonormality, measurement matrices, and cardinality bound `\#\Lambda \le m`.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`): Section 2, Section 2.1, and Section 3.1
  (measurement-matrix rank lower bound).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2406_10145

/-! ### 1. Product Probability Measures on `[0, 1]^d` and `[-1, 1]^d` -/

/-- Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)
/-- Product Lebesgue probability measure on `[0, 1]^d`. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ ↦ unitIntervalMeasure
/-- Normalized arcsine probability measure `\pi^{-1} (1 - x^2)^{-1/2} dx` on `(-1, 1]`. -/
noncomputable def chebyshevUnitMeasure : Measure ℝ :=
  ENNReal.ofReal Real.pi⁻¹ • Polynomial.Chebyshev.measureT
/-- Product normalized arcsine probability measure on `[-1, 1]^d`. -/
noncomputable def chebyshevCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ ↦ chebyshevUnitMeasure

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Set.Icc 0 1) := rfl
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = Measure.pi fun _ ↦ unitIntervalMeasure := rfl
theorem chebyshevUnitMeasure_def :
    chebyshevUnitMeasure = ENNReal.ofReal Real.pi⁻¹ • Polynomial.Chebyshev.measureT := rfl
theorem chebyshevCubeMeasure_def (d : ℕ) :
    chebyshevCubeMeasure d = Measure.pi fun _ ↦ chebyshevUnitMeasure := rfl

instance : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; simp
instance (d : ℕ) : IsProbabilityMeasure (unitCubeMeasure d) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma measureT_univ : Polynomial.Chebyshev.measureT Set.univ = ENNReal.ofReal Real.pi := by
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT continuousOn_const
  have hfin : IsFiniteMeasure Polynomial.Chebyshev.measureT :=
    (integrable_const_iff (c := (1 : ℝ))).mp hint |>.resolve_left one_ne_zero
  have hreal : (Polynomial.Chebyshev.measureT Set.univ).toReal = Real.pi := by
    simpa [Polynomial.Chebyshev.T_zero, measureReal_def] using
      Polynomial.Chebyshev.integral_eval_T_real_measureT_zero
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

instance : IsProbabilityMeasure chebyshevUnitMeasure where
  measure_univ := by
    rw [chebyshevUnitMeasure, smul_apply, smul_eq_mul, measureT_univ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_ne_zero,
      ENNReal.ofReal_one]
instance (d : ℕ) : IsProbabilityMeasure (chebyshevCubeMeasure d) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Change-of-variables identity `\int_0^1 g(\cos(\pi t))\,dt = \int_{-1}^1 g(x)\,d\mu(x)`. -/
theorem integral_cos_pi_unitIntervalMeasure (g : ℝ → ℝ) :
    ∫ t, g (Real.cos (Real.pi * t)) ∂unitIntervalMeasure = ∫ x, g x ∂chebyshevUnitMeasure := by
  rw [chebyshevUnitMeasure, integral_smul_measure,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos, unitIntervalMeasure,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun θ ↦ g (Real.cos θ)) Real.pi_ne_zero]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le)]

/-- Almost every point under `unitIntervalMeasure` lies in `[0, 1]`. -/
theorem ae_mem_Icc_unitIntervalMeasure : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

/-- Almost every point under `unitCubeMeasure d` lies in `[0, 1]^d`. -/
theorem ae_mem_unitCube (d : ℕ) :
    ∀ᵐ x ∂unitCubeMeasure d, x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  have h1 : unitIntervalMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitIntervalMeasure, Measure.restrict_apply_self, Real.volume_Icc]; simp
  rw [ae_iff]; change unitCubeMeasure d (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
    measure_univ, unitCubeMeasure, Measure.pi_pi]; simp [h1]

/-- Almost every point under `chebyshevUnitMeasure` lies in `[-1, 1]`. -/
theorem ae_mem_Icc_chebyshevUnitMeasure : ∀ᵐ x ∂chebyshevUnitMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hint0 : ∫ x, (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ) x ∂chebyshevUnitMeasure = 0 := by
    rw [← integral_cos_pi_unitIntervalMeasure]
    simp_rw [show ∀ t : ℝ,
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ) (Real.cos (Real.pi * t)) = 0 from fun _ ↦
      Set.indicator_of_notMem (not_not.mpr (Real.cos_mem_Icc _)) _, integral_zero]
  rw [integral_indicator_one measurableSet_Icc.compl, measureReal_def] at hint0
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hint0 |>.resolve_right (measure_ne_top _ _))

/-- Almost every point under `chebyshevCubeMeasure d` lies in `[-1, 1]^d`. -/
theorem ae_mem_chebyshevCube (d : ℕ) :
    ∀ᵐ x ∂chebyshevCubeMeasure d, x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by
  have h1 : chebyshevUnitMeasure (Set.Icc (-1 : ℝ) 1) = 1 := by
    have hc : chebyshevUnitMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
      ae_iff.mp ae_mem_Icc_chebyshevUnitMeasure
    have hu := measure_union (μ := chebyshevUnitMeasure) (s₁ := Set.Icc (-1 : ℝ) 1)
      (s₂ := (Set.Icc (-1 : ℝ) 1)ᶜ) disjoint_compl_right measurableSet_Icc.compl
    rw [Set.union_compl_self, measure_univ, hc, add_zero] at hu
    exact hu.symm
  rw [ae_iff]
  change chebyshevCubeMeasure d (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0
  rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
    measure_univ, chebyshevCubeMeasure, Measure.pi_pi, Finset.prod_const, h1, one_pow, tsub_self]

/-! ### 2. Univariate and Multivariate Basis Functions -/

/-- Univariate Fourier basis function `e_k(x) = \exp(2\pi i k x)`. -/
noncomputable def fourierBasis1D (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k * x)
/-- Multivariate tensor-product Fourier basis function `e_k(x) = \prod_{j=1}^d e_{k_j}(x_j)`. -/
noncomputable def fourierBasis {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  ∏ j : Fin d, fourierBasis1D (k j) (x j)
/-- Univariate cosine basis function `\phi_0(x) = 1` and `\phi_k(x) = \sqrt{2}\cos(\pi k x)`. -/
noncomputable def cosineBasis1D (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else √2 * Real.cos (Real.pi * k * x)
/-- Multivariate tensor-product cosine basis `\phi_k(x) = \prod_{j=1}^d \phi_{k_j}(x_j)`. -/
noncomputable def cosineBasis {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, cosineBasis1D (k j) (x j)
/-- Univariate Chebyshev basis function `\eta_0(x) = 1` and `\eta_k(x) = \sqrt{2} T_k(x)`. -/
noncomputable def chebyshevBasis1D (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else √2 * (Polynomial.Chebyshev.T ℝ k).eval x
/-- Multivariate tensor-product Chebyshev basis `\eta_k(x) = \prod_{j=1}^d \eta_{k_j}(x_j)`. -/
noncomputable def chebyshevBasis {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, chebyshevBasis1D (k j) (x j)

theorem fourierBasis1D_def (k : ℤ) (x : ℝ) :
    fourierBasis1D k x = Complex.exp (2 * Real.pi * Complex.I * k * x) := rfl
theorem fourierBasis_def {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    fourierBasis k x = ∏ j : Fin d, fourierBasis1D (k j) (x j) := rfl
theorem cosineBasis1D_def (k : ℕ) (x : ℝ) :
    cosineBasis1D k x = if k = 0 then 1 else √2 * Real.cos (Real.pi * k * x) := rfl
theorem cosineBasis_def {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    cosineBasis k x = ∏ j : Fin d, cosineBasis1D (k j) (x j) := rfl
theorem chebyshevBasis1D_def (k : ℕ) (x : ℝ) :
    chebyshevBasis1D k x = if k = 0 then 1 else √2 * (Polynomial.Chebyshev.T ℝ k).eval x := rfl
theorem chebyshevBasis_def {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    chebyshevBasis k x = ∏ j : Fin d, chebyshevBasis1D (k j) (x j) := rfl

@[simp] theorem fourierBasis1D_zero (x : ℝ) : fourierBasis1D 0 x = 1 := by simp [fourierBasis1D]
@[simp] theorem fourierBasis_zero {d : ℕ} (x : Fin d → ℝ) :
    fourierBasis (0 : Fin d → ℤ) x = 1 := by simp [fourierBasis]
@[simp] theorem cosineBasis1D_zero (x : ℝ) : cosineBasis1D 0 x = 1 := by simp [cosineBasis1D]
@[simp] theorem cosineBasis_zero {d : ℕ} (x : Fin d → ℝ) :
    cosineBasis (0 : Fin d → ℕ) x = 1 := by simp [cosineBasis]
@[simp] theorem chebyshevBasis1D_zero (x : ℝ) : chebyshevBasis1D 0 x = 1 := by
  simp [chebyshevBasis1D]
@[simp] theorem chebyshevBasis_zero {d : ℕ} (x : Fin d → ℝ) :
    chebyshevBasis (0 : Fin d → ℕ) x = 1 := by simp [chebyshevBasis]

/-- Exponential-dot-product form `e_k(x) = \exp(2\pi i \sum_{j=1}^d k_j x_j)`. -/
theorem fourierBasis_eq_exp_sum {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    fourierBasis k x = Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (k j : ℝ) * x j) := by
  simp_rw [fourierBasis, fourierBasis1D, ← Complex.exp_sum]
  congr 1; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem conj_fourierBasis1D (k : ℤ) (x : ℝ) :
    starRingEnd ℂ (fourierBasis1D k x) = fourierBasis1D (-k) x := by
  rw [fourierBasis1D, fourierBasis1D, ← Complex.exp_conj]; congr 1; push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; ring
@[simp] theorem conj_fourierBasis {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    starRingEnd ℂ (fourierBasis k x) = fourierBasis (-k) x := by simp [fourierBasis, map_prod]

theorem fourierBasis1D_add (k k' : ℤ) (x : ℝ) :
    fourierBasis1D (k + k') x = fourierBasis1D k x * fourierBasis1D k' x := by
  rw [fourierBasis1D, fourierBasis1D, fourierBasis1D, ← Complex.exp_add]; congr 1; push_cast; ring
theorem fourierBasis_add {d : ℕ} (k k' : Fin d → ℤ) (x : Fin d → ℝ) :
    fourierBasis (k + k') x = fourierBasis k x * fourierBasis k' x := by
  simp only [fourierBasis, Pi.add_apply, fourierBasis1D_add, Finset.prod_mul_distrib]

/-- Product-conjugate identity `e_k(x) \overline{e_{k'}(x)} = e_{k - k'}(x)`. -/
theorem fourierBasis_mul_conj {d : ℕ} (k k' : Fin d → ℤ) (x : Fin d → ℝ) :
    fourierBasis k x * starRingEnd ℂ (fourierBasis k' x) = fourierBasis (k - k') x := by
  rw [conj_fourierBasis, ← fourierBasis_add, sub_eq_add_neg]

@[simp] theorem norm_fourierBasis1D (k : ℤ) (x : ℝ) : ‖fourierBasis1D k x‖ = 1 := by
  rw [fourierBasis1D, show (2 : ℂ) * Real.pi * Complex.I * k * x =
    ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
@[simp] theorem norm_fourierBasis {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖fourierBasis k x‖ = 1 := by simp [fourierBasis]

/-- Support-power factorization `\phi_k(x) = \sqrt{2}^{|k|_0} \prod_{j=1}^d \cos(\pi k_j x_j)`. -/
theorem cosineBasis_eq_sqrt_two_pow_mul_prod {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    cosineBasis k x = (√2) ^ supportCard k * ∏ j : Fin d, Real.cos (Real.pi * k j * x j) := by
  simp_rw [cosineBasis, show ∀ j : Fin d, cosineBasis1D (k j) (x j) =
    (if k j = 0 then (1 : ℝ) else √2) * Real.cos (Real.pi * k j * x j) from fun j ↦ by
      by_cases hj : k j = 0 <;> simp [cosineBasis1D, hj],
    Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

/-- Support-power factorization `\eta_k(x) = \sqrt{2}^{|k|_0} \prod_{j=1}^d T_{k_j}(x_j)`. -/
theorem chebyshevBasis_eq_sqrt_two_pow_mul_prod {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    chebyshevBasis k x =
      (√2) ^ supportCard k * ∏ j : Fin d, (Polynomial.Chebyshev.T ℝ (k j)).eval (x j) := by
  simp_rw [chebyshevBasis, show ∀ j : Fin d, chebyshevBasis1D (k j) (x j) =
    (if k j = 0 then (1 : ℝ) else √2) * (Polynomial.Chebyshev.T ℝ (k j)).eval (x j) from fun j ↦ by
      by_cases hj : k j = 0 <;> simp [chebyshevBasis1D, hj],
    Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

@[simp] theorem chebyshevBasis1D_cos (k : ℕ) (t : ℝ) :
    chebyshevBasis1D k (Real.cos (Real.pi * t)) = cosineBasis1D k t := by
  simp only [chebyshevBasis1D, cosineBasis1D]; split_ifs
  · rfl
  · rw [Polynomial.Chebyshev.T_real_cos]; congr 2; push_cast; ring
@[simp] theorem chebyshevBasis_cos {d : ℕ} (k : Fin d → ℕ) (t : Fin d → ℝ) :
    chebyshevBasis k (fun j ↦ Real.cos (Real.pi * t j)) = cosineBasis k t := by
  simp [chebyshevBasis, cosineBasis]

theorem abs_cosineBasis1D_le (k : ℕ) (x : ℝ) : |cosineBasis1D k x| ≤ √2 := by
  rw [cosineBasis1D]; split_ifs
  · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

theorem abs_cosineBasis_le {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    |cosineBasis k x| ≤ (√2) ^ d := by
  rw [cosineBasis, Finset.abs_prod]
  calc ∏ j : Fin d, |cosineBasis1D (k j) (x j)| ≤ ∏ _j : Fin d, √2 := by
        gcongr with j; exact abs_cosineBasis1D_le (k j) (x j)
    _ = (√2) ^ d := by simp

private lemma abs_eval_T_le_one (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _

theorem abs_chebyshevBasis1D_le (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |chebyshevBasis1D k x| ≤ √2 := by
  rw [chebyshevBasis1D]; split_ifs
  · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (abs_eval_T_le_one k hx)

theorem abs_chebyshevBasis_le {d : ℕ} (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1) : |chebyshevBasis k x| ≤ (√2) ^ d := by
  rw [chebyshevBasis, Finset.abs_prod]
  calc ∏ j : Fin d, |chebyshevBasis1D (k j) (x j)| ≤ ∏ _j : Fin d, √2 := by
        gcongr with j; exact abs_chebyshevBasis1D_le (k j) (hx j (Set.mem_univ j))
    _ = (√2) ^ d := by simp

@[fun_prop] theorem continuous_fourierBasis1D (k : ℤ) : Continuous (fourierBasis1D k) := by
  unfold fourierBasis1D; fun_prop
@[fun_prop] theorem continuous_fourierBasis {d : ℕ} (k : Fin d → ℤ) :
    Continuous (fourierBasis k) := by unfold fourierBasis; fun_prop
@[fun_prop] theorem continuous_cosineBasis1D (k : ℕ) : Continuous (cosineBasis1D k) := by
  unfold cosineBasis1D; split_ifs <;> fun_prop
@[fun_prop] theorem continuous_cosineBasis {d : ℕ} (k : Fin d → ℕ) :
    Continuous (cosineBasis k) := by unfold cosineBasis; fun_prop
@[fun_prop] theorem continuous_chebyshevBasis1D (k : ℕ) : Continuous (chebyshevBasis1D k) := by
  unfold chebyshevBasis1D; split_ifs <;> fun_prop
@[fun_prop] theorem continuous_chebyshevBasis {d : ℕ} (k : Fin d → ℕ) :
    Continuous (chebyshevBasis k) := by unfold chebyshevBasis; fun_prop

/-! ### 3. Orthonormality of the Fourier, Cosine, and Chebyshev Bases -/

/-- Univariate Fourier integral `\int_0^1 e_k(x)\,dx = \delta_{k,0}`. -/
theorem integral_fourierBasis1D (k : ℤ) :
    ∫ x, fourierBasis1D k x ∂unitIntervalMeasure = if k = 0 then 1 else 0 := by
  rw [unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * k
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (fourierBasis1D k x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul c)
      simpa [fourierBasis1D, c, mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_fourierBasis1D k).intervalIntegrable 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      rw [show c = (k : ℤ) * (2 * Real.pi * Complex.I) by simp [c]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

private lemma prod_kronecker_eq {α 𝕜 : Type*} [DecidableEq α] [CommSemiring 𝕜] {d : ℕ}
    (k k' : Fin d → α) :
    (∏ j : Fin d, if k j = k' j then (1 : 𝕜) else 0) = if k = k' then 1 else 0 := by
  split_ifs with hkk'
  · subst hkk'; simp
  · obtain ⟨j, hj⟩ : ∃ j, k j ≠ k' j := by simpa [funext_iff] using hkk'
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Multivariate Fourier integral `\int_{[0,1]^d} e_k(x)\,dx = \delta_{k,0}`. -/
theorem integral_fourierBasis {d : ℕ} (k : Fin d → ℤ) :
    ∫ x, fourierBasis k x ∂unitCubeMeasure d = if k = 0 then 1 else 0 := by
  simp_rw [unitCubeMeasure, fourierBasis_def]
  rw [integral_fintype_prod_eq_prod (f := fun j x ↦ fourierBasis1D (k j) x)]
  simp_rw [integral_fourierBasis1D]; exact prod_kronecker_eq (𝕜 := ℂ) k 0

/-- Multivariate Fourier orthonormality
`\int_{[0,1]^d} e_k(x)\overline{e_{k'}(x)}\,dx = \delta_{k,k'}`. -/
theorem integral_fourierBasis_mul_conj {d : ℕ} (k k' : Fin d → ℤ) :
    ∫ x, fourierBasis k x * starRingEnd ℂ (fourierBasis k' x) ∂unitCubeMeasure d =
      if k = k' then 1 else 0 := by
  simp_rw [fourierBasis_mul_conj, integral_fourierBasis, sub_eq_zero]

/-- Univariate Chebyshev orthonormality `\int_{-1}^1 \eta_k(x)\eta_{k'}(x)\,d\mu = \delta_{k,k'}`.
-/
theorem integral_chebyshevBasis1D_mul (k k' : ℕ) :
    ∫ x, chebyshevBasis1D k x * chebyshevBasis1D k' x ∂chebyshevUnitMeasure =
      if k = k' then 1 else 0 := by
  rw [chebyshevUnitMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul]
  split_ifs with hkk'
  · subst hkk'; by_cases hk : k = 0
    · subst hk
      have h0 := Polynomial.Chebyshev.integral_eval_T_real_measureT_zero
      simp only [Polynomial.Chebyshev.T_zero, Polynomial.eval_one] at h0
      simp only [chebyshevBasis1D_zero, mul_one]; rw [h0, inv_mul_cancel₀ Real.pi_ne_zero]
    · simp_rw [show ∀ x : ℝ, chebyshevBasis1D k x * chebyshevBasis1D k x =
          2 * ((Polynomial.Chebyshev.T ℝ k).eval x * (Polynomial.Chebyshev.T ℝ k).eval x) from
        fun x ↦ by
          simp only [chebyshevBasis1D, hk, ↓reduceIte]
          rw [show √2 * (Polynomial.Chebyshev.T ℝ k).eval x *
              (√2 * (Polynomial.Chebyshev.T ℝ k).eval x) = (√2 * √2) *
                ((Polynomial.Chebyshev.T ℝ k).eval x * (Polynomial.Chebyshev.T ℝ k).eval x) by ring,
            Real.mul_self_sqrt (by norm_num)],
        integral_const_mul, Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hk]
      field_simp [Real.pi_ne_zero]
  · have h1D : ∀ m : ℕ, ∀ x : ℝ, chebyshevBasis1D m x =
        (if m = 0 then (1 : ℝ) else √2) * (Polynomial.Chebyshev.T ℝ m).eval x := fun m x ↦ by
      by_cases hm : m = 0 <;> simp [chebyshevBasis1D, hm]
    simp_rw [show ∀ x : ℝ, chebyshevBasis1D k x * chebyshevBasis1D k' x =
        ((if k = 0 then (1 : ℝ) else √2) * (if k' = 0 then (1 : ℝ) else √2)) *
          ((Polynomial.Chebyshev.T ℝ k).eval x * (Polynomial.Chebyshev.T ℝ k').eval x) from
      fun x ↦ by rw [h1D k x, h1D k' x]; ring, integral_const_mul,
      Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkk', mul_zero]

/-- Multivariate Chebyshev orthonormality
`\int_{[-1,1]^d} \eta_k(x)\eta_{k'}(x)\,d\mu = \delta_{k,k'}`. -/
theorem integral_chebyshevBasis_mul {d : ℕ} (k k' : Fin d → ℕ) :
    ∫ x, chebyshevBasis k x * chebyshevBasis k' x ∂chebyshevCubeMeasure d =
      if k = k' then 1 else 0 := by
  simp_rw [chebyshevCubeMeasure, chebyshevBasis_def, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (f := fun j x ↦ chebyshevBasis1D (k j) x * chebyshevBasis1D (k' j) x)]
  simp_rw [integral_chebyshevBasis1D_mul]; exact prod_kronecker_eq (𝕜 := ℝ) k k'

/-- Multivariate Chebyshev integral `\int_{[-1,1]^d} \eta_k(x)\,d\mu = \delta_{k,0}`. -/
theorem integral_chebyshevBasis {d : ℕ} (k : Fin d → ℕ) :
    ∫ x, chebyshevBasis k x ∂chebyshevCubeMeasure d = if k = 0 then 1 else 0 := by
  simpa using integral_chebyshevBasis_mul k 0

/-- Univariate cosine orthonormality `\int_0^1 \phi_k(t)\phi_{k'}(t)\,dt = \delta_{k,k'}`. -/
theorem integral_cosineBasis1D_mul (k k' : ℕ) :
    ∫ t, cosineBasis1D k t * cosineBasis1D k' t ∂unitIntervalMeasure =
      if k = k' then 1 else 0 := by
  simp_rw [← chebyshevBasis1D_cos]
  exact (integral_cos_pi_unitIntervalMeasure
    (fun x ↦ chebyshevBasis1D k x * chebyshevBasis1D k' x)).trans
    (integral_chebyshevBasis1D_mul k k')

/-- Multivariate cosine orthonormality
`\int_{[0,1]^d} \phi_k(x)\phi_{k'}(x)\,dx = \delta_{k,k'}`. -/
theorem integral_cosineBasis_mul {d : ℕ} (k k' : Fin d → ℕ) :
    ∫ x, cosineBasis k x * cosineBasis k' x ∂unitCubeMeasure d =
      if k = k' then 1 else 0 := by
  simp_rw [unitCubeMeasure, cosineBasis_def, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (f := fun j x ↦ cosineBasis1D (k j) x * cosineBasis1D (k' j) x)]
  simp_rw [integral_cosineBasis1D_mul]; exact prod_kronecker_eq (𝕜 := ℝ) k k'

/-- Multivariate cosine integral `\int_{[0,1]^d} \phi_k(x)\,dx = \delta_{k,0}`. -/
theorem integral_cosineBasis {d : ℕ} (k : Fin d → ℕ) :
    ∫ x, cosineBasis k x ∂unitCubeMeasure d = if k = 0 then 1 else 0 := by
  simpa using integral_cosineBasis_mul k 0

/-! ### 4. Function Spaces, Truncated Subspaces, `L^2` Membership, and Coefficient Recovery -/

/-- Space `\mathcal{F}^{\mathrm{Four}}` of functions on `[0, 1]^d` with absolutely summable Fourier
series. -/
def InFourierSpace (d : ℕ) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ c : (Fin d → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖) ∧
    ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * fourierBasis k x
/-- Truncated Fourier subspace `\mathcal{F}_\Lambda^{\mathrm{Four}}` supported on `\Lambda`. -/
def InFourierTruncated {d : ℕ} (Λ : Set (Fin d → ℤ)) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ c : (Fin d → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖) ∧ (∀ k ∉ Λ, c k = 0) ∧
    ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * fourierBasis k x
/-- Space `\mathcal{F}^{\mathrm{cos}}` of functions on `[0, 1]^d` with absolutely summable cosine
series. -/
def InCosineSpace (d : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧
    ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * cosineBasis k x
/-- Truncated cosine subspace `\mathcal{F}_\Lambda^{\mathrm{cos}}` supported on `\Lambda`. -/
def InCosineTruncated {d : ℕ} (Λ : Set (Fin d → ℕ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧ (∀ k ∉ Λ, c k = 0) ∧
    ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * cosineBasis k x
/-- Space `\mathcal{F}^{\mathrm{Cheb}}` of functions on `[-1, 1]^d` with absolutely summable
Chebyshev series. -/
def InChebyshevSpace (d : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧
    ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1), f x = ∑' k, c k * chebyshevBasis k x
/-- Truncated Chebyshev subspace `\mathcal{F}_\Lambda^{\mathrm{Cheb}}` supported on `\Lambda`. -/
def InChebyshevTruncated {d : ℕ} (Λ : Set (Fin d → ℕ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧ (∀ k ∉ Λ, c k = 0) ∧
    ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1), f x = ∑' k, c k * chebyshevBasis k x

/-- Exact `k`-th Fourier coefficient `\widehat{f}_k = \int_{[0,1]^d} f(x)\overline{e_k(x)}\,dx`. -/
noncomputable def fourierCoeff {d : ℕ} (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ x, f x * starRingEnd ℂ (fourierBasis k x) ∂unitCubeMeasure d
/-- Exact `k`-th cosine coefficient `\widehat{f}_k = \int_{[0,1]^d} f(x)\phi_k(x)\,dx`. -/
noncomputable def cosineCoeff {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∫ x, f x * cosineBasis k x ∂unitCubeMeasure d
/-- Exact `k`-th Chebyshev coefficient `\widehat{f}_k = \int_{[-1,1]^d} f(x)\eta_k(x)\,d\mu(x)`. -/
noncomputable def chebyshevCoeff {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∫ x, f x * chebyshevBasis k x ∂chebyshevCubeMeasure d

theorem inFourierSpace_iff {d : ℕ} {f : (Fin d → ℝ) → ℂ} : InFourierSpace d f ↔
    ∃ c : (Fin d → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * fourierBasis k x :=
  Iff.rfl
theorem inFourierTruncated_iff {d : ℕ} {Λ : Set (Fin d → ℤ)} {f : (Fin d → ℝ) → ℂ} :
    InFourierTruncated Λ f ↔ ∃ c : (Fin d → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖) ∧ (∀ k ∉ Λ, c k = 0) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * fourierBasis k x :=
  Iff.rfl
theorem inCosineSpace_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} : InCosineSpace d f ↔
    ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * cosineBasis k x :=
  Iff.rfl
theorem inCosineTruncated_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {f : (Fin d → ℝ) → ℝ} :
    InCosineTruncated Λ f ↔ ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧ (∀ k ∉ Λ, c k = 0) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), f x = ∑' k, c k * cosineBasis k x :=
  Iff.rfl
theorem inChebyshevSpace_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} : InChebyshevSpace d f ↔
    ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1), f x = ∑' k, c k * chebyshevBasis k x :=
  Iff.rfl
theorem inChebyshevTruncated_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {f : (Fin d → ℝ) → ℝ} :
    InChebyshevTruncated Λ f ↔
      ∃ c : (Fin d → ℕ) → ℝ, Summable (fun k ↦ ‖c k‖) ∧ (∀ k ∉ Λ, c k = 0) ∧
        ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1), f x = ∑' k, c k * chebyshevBasis k x :=
  Iff.rfl

theorem fourierCoeff_def {d : ℕ} (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) :
    fourierCoeff f k = ∫ x, f x * starRingEnd ℂ (fourierBasis k x) ∂unitCubeMeasure d := rfl
theorem cosineCoeff_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) :
    cosineCoeff f k = ∫ x, f x * cosineBasis k x ∂unitCubeMeasure d := rfl
theorem chebyshevCoeff_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℕ) :
    chebyshevCoeff f k = ∫ x, f x * chebyshevBasis k x ∂chebyshevCubeMeasure d := rfl

@[simp] theorem fourierCoeff_zero {d : ℕ} (f : (Fin d → ℝ) → ℂ) :
    fourierCoeff f 0 = ∫ x, f x ∂unitCubeMeasure d := by simp [fourierCoeff]
@[simp] theorem cosineCoeff_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    cosineCoeff f 0 = ∫ x, f x ∂unitCubeMeasure d := by simp [cosineCoeff]
@[simp] theorem chebyshevCoeff_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    chebyshevCoeff f 0 = ∫ x, f x ∂chebyshevCubeMeasure d := by simp [chebyshevCoeff]

theorem InFourierTruncated.inFourierSpace {d : ℕ} {Λ : Set (Fin d → ℤ)} {f : (Fin d → ℝ) → ℂ} :
    InFourierTruncated Λ f → InFourierSpace d f | ⟨c, hsum, _, hrep⟩ => ⟨c, hsum, hrep⟩
theorem InCosineTruncated.inCosineSpace {d : ℕ} {Λ : Set (Fin d → ℕ)} {f : (Fin d → ℝ) → ℝ} :
    InCosineTruncated Λ f → InCosineSpace d f | ⟨c, hsum, _, hrep⟩ => ⟨c, hsum, hrep⟩
theorem InChebyshevTruncated.inChebyshevSpace {d : ℕ} {Λ : Set (Fin d → ℕ)} {f : (Fin d → ℝ) → ℝ} :
    InChebyshevTruncated Λ f → InChebyshevSpace d f | ⟨c, hsum, _, hrep⟩ => ⟨c, hsum, hrep⟩

private lemma single_basis_witness {ι 𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (basis : ι → (Fin d → ℝ) → 𝕜) {Λ : Set ι} {k : ι} (hk : k ∈ Λ) (s : Set (Fin d → ℝ)) :
    ∃ c : ι → 𝕜, Summable (fun h ↦ ‖c h‖) ∧ (∀ h ∉ Λ, c h = 0) ∧
      ∀ x ∈ s, basis k x = ∑' h, c h * basis h x := by
  classical
  refine ⟨Pi.single k 1, summable_of_ne_finset_zero (s := {k}) fun h hh ↦ ?_,
    fun h hh ↦ Pi.single_eq_of_ne (fun heq ↦ hh (by rwa [heq])) 1, fun x _ ↦ ?_⟩
  · rw [Finset.mem_singleton] at hh; simp [Pi.single_eq_of_ne hh]
  · rw [tsum_eq_single k (fun h hne ↦ by simp [Pi.single_eq_of_ne hne])]; simp

theorem inFourierTruncated_fourierBasis {d : ℕ} {Λ : Set (Fin d → ℤ)} {k : Fin d → ℤ} (hk : k ∈ Λ) :
    InFourierTruncated Λ (fourierBasis k) := single_basis_witness fourierBasis hk _
theorem inCosineTruncated_cosineBasis {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ} (hk : k ∈ Λ) :
    InCosineTruncated Λ (cosineBasis k) := single_basis_witness cosineBasis hk _
theorem inChebyshevTruncated_chebyshevBasis {d : ℕ} {Λ : Set (Fin d → ℕ)} {k : Fin d → ℕ}
    (hk : k ∈ Λ) : InChebyshevTruncated Λ (chebyshevBasis k) :=
  single_basis_witness chebyshevBasis hk _

private lemma memLp_two_of_tsum {ι 𝕜 : Type*} [Countable ι] [RCLike 𝕜] {d : ℕ}
    {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ] {s : Set (Fin d → ℝ)} (hs : ∀ᵐ x ∂μ, x ∈ s)
    {basis : ι → (Fin d → ℝ) → 𝕜} (hcont : ∀ k, Continuous (basis k))
    {B : ℝ} (hB : ∀ k, ∀ x ∈ s, ‖basis k x‖ ≤ B) {f : (Fin d → ℝ) → 𝕜}
    {c : ι → 𝕜} (hsum : Summable fun k ↦ ‖c k‖)
    (hrep : ∀ x ∈ s, f x = ∑' k, c k * basis k x) : MemLp f 2 μ := by
  have hsumB : Summable fun k ↦ ‖c k‖ * B := hsum.mul_right B
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑' k, c k * basis k x) μ :=
    AEStronglyMeasurable.tsum fun k ↦ (continuous_const.mul (hcont k)).aestronglyMeasurable
  have hae : (fun x ↦ ∑' k, c k * basis k x) =ᵐ[μ] f := by
    filter_upwards [hs] with x hx using (hrep x hx).symm
  refine MemLp.of_bound (hmeas.congr hae) (∑' k, ‖c k‖ * B) ?_
  filter_upwards [hs] with x hx; rw [hrep x hx]
  have hterm : ∀ k, ‖c k * basis k x‖ ≤ ‖c k‖ * B := fun k ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB k x hx) (norm_nonneg _)
  exact (norm_tsum_le_tsum_norm (hsumB.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
    (Summable.tsum_le_tsum hterm (hsumB.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hsumB)

/-- Every function in `InFourierSpace d` belongs to `L^2([0, 1]^d)`. -/
theorem InFourierSpace.memLp_two {d : ℕ} {f : (Fin d → ℝ) → ℂ} :
    InFourierSpace d f → MemLp f 2 (unitCubeMeasure d)
  | ⟨_, hsum, hrep⟩ => memLp_two_of_tsum (ae_mem_unitCube d) continuous_fourierBasis
      (B := 1) (fun _ _ _ ↦ by simp) hsum hrep
/-- Every function in `InCosineSpace d` belongs to `L^2([0, 1]^d)`. -/
theorem InCosineSpace.memLp_two {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    InCosineSpace d f → MemLp f 2 (unitCubeMeasure d)
  | ⟨_, hsum, hrep⟩ => memLp_two_of_tsum (ae_mem_unitCube d) continuous_cosineBasis
      (fun k x _ ↦ (Real.norm_eq_abs _).trans_le (abs_cosineBasis_le k x)) hsum hrep
/-- Every function in `InChebyshevSpace d` belongs to `L^2([-1, 1]^d, \mu)`. -/
theorem InChebyshevSpace.memLp_two {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    InChebyshevSpace d f → MemLp f 2 (chebyshevCubeMeasure d)
  | ⟨_, hsum, hrep⟩ => memLp_two_of_tsum (ae_mem_chebyshevCube d) continuous_chebyshevBasis
      (fun k _ hx ↦ (Real.norm_eq_abs _).trans_le (abs_chebyshevBasis_le k hx)) hsum hrep

private lemma coeff_tsum_eq_of_orthonormal {ι 𝕜 : Type*} [Countable ι] [DecidableEq ι] [RCLike 𝕜]
    {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] {s : Set (Fin d → ℝ)}
    (hs : ∀ᵐ x ∂μ, x ∈ s) {basis dual : ι → (Fin d → ℝ) → 𝕜}
    (hcont : ∀ k, Continuous (basis k)) (hcont_d : ∀ k, Continuous (dual k))
    {B : ℝ} (hB : ∀ h k, ∀ x ∈ s, ‖basis h x * dual k x‖ ≤ B)
    (hortho : ∀ h k, ∫ x, basis h x * dual k x ∂μ = if h = k then 1 else 0)
    {f : (Fin d → ℝ) → 𝕜} {c : ι → 𝕜} (hsum : Summable fun k ↦ ‖c k‖)
    (hrep : ∀ x ∈ s, f x = ∑' k, c k * basis k x) (k : ι) :
    ∫ x, f x * dual k x ∂μ = c k := by
  let F : ι → (Fin d → ℝ) → 𝕜 := fun h x ↦ c h * (basis h x * dual k x)
  have hF_ae : ∀ h, ∀ᵐ x ∂μ, ‖F h x‖ ≤ ‖c h‖ * B := fun h ↦ by
    filter_upwards [hs] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB h k x hx) (norm_nonneg _)
  have hF_int : ∀ h, Integrable (F h) μ := fun h ↦
    (MemLp.of_bound (p := 1)
      (continuous_const.mul ((hcont h).mul (hcont_d k))).aestronglyMeasurable
      (‖c h‖ * B) (hF_ae h)).integrable le_rfl
  have hF_sum : Summable fun h ↦ ∫ x, ‖F h x‖ ∂μ :=
    (hsum.mul_right B).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun h ↦
      (integral_mono_ae (hF_int h).norm (integrable_const _) (hF_ae h)).trans (by simp)
  have hae : (fun x ↦ f x * dual k x) =ᵐ[μ] fun x ↦ ∑' h, F h x := by
    filter_upwards [hs] with x hx
    rw [hrep x hx, ← tsum_mul_right]; exact tsum_congr fun h ↦ mul_assoc _ _ _
  rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [F, integral_const_mul, hortho]
  rw [tsum_eq_single k (fun h hne ↦ by simp [hne])]; simp

/-- Integral recovery and uniqueness of Fourier expansion coefficients. -/
theorem fourierCoeff_tsum_eq {d : ℕ} {f : (Fin d → ℝ) → ℂ} {c : (Fin d → ℤ) → ℂ}
    (hsum : Summable fun k ↦ ‖c k‖)
    (hrep : ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
      f x = ∑' k, c k * fourierBasis k x) (k : Fin d → ℤ) : fourierCoeff f k = c k := by
  classical
  exact coeff_tsum_eq_of_orthonormal (ae_mem_unitCube d) continuous_fourierBasis
    (fun m ↦ continuous_star.comp (continuous_fourierBasis m)) (B := 1) (fun _ _ _ _ ↦ by simp)
    integral_fourierBasis_mul_conj hsum hrep k

/-- Integral recovery and uniqueness of cosine expansion coefficients. -/
theorem cosineCoeff_tsum_eq {d : ℕ} {f : (Fin d → ℝ) → ℝ} {c : (Fin d → ℕ) → ℝ}
    (hsum : Summable fun k ↦ ‖c k‖)
    (hrep : ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
      f x = ∑' k, c k * cosineBasis k x) (k : Fin d → ℕ) : cosineCoeff f k = c k :=
  coeff_tsum_eq_of_orthonormal (ae_mem_unitCube d) continuous_cosineBasis continuous_cosineBasis
    (B := (√2) ^ d * (√2) ^ d)
    (fun h m x _ ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (abs_cosineBasis_le h x) (abs_cosineBasis_le m x)
        (abs_nonneg _) (by positivity))
    integral_cosineBasis_mul hsum hrep k

/-- Integral recovery and uniqueness of Chebyshev expansion coefficients. -/
theorem chebyshevCoeff_tsum_eq {d : ℕ} {f : (Fin d → ℝ) → ℝ} {c : (Fin d → ℕ) → ℝ}
    (hsum : Summable fun k ↦ ‖c k‖)
    (hrep : ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1),
      f x = ∑' k, c k * chebyshevBasis k x) (k : Fin d → ℕ) : chebyshevCoeff f k = c k :=
  coeff_tsum_eq_of_orthonormal (ae_mem_chebyshevCube d) continuous_chebyshevBasis
    continuous_chebyshevBasis (B := (√2) ^ d * (√2) ^ d)
    (fun h m _ hx ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (abs_chebyshevBasis_le h hx) (abs_chebyshevBasis_le m hx)
        (abs_nonneg _) (by positivity))
    integral_chebyshevBasis_mul hsum hrep k

@[simp] theorem fourierCoeff_fourierBasis {d : ℕ} (h k : Fin d → ℤ) :
    fourierCoeff (fourierBasis h) k = if h = k then 1 else 0 := integral_fourierBasis_mul_conj h k
@[simp] theorem cosineCoeff_cosineBasis {d : ℕ} (h k : Fin d → ℕ) :
    cosineCoeff (cosineBasis h) k = if h = k then 1 else 0 := integral_cosineBasis_mul h k
@[simp] theorem chebyshevCoeff_chebyshevBasis {d : ℕ} (h k : Fin d → ℕ) :
    chebyshevCoeff (chebyshevBasis h) k = if h = k then 1 else 0 := integral_chebyshevBasis_mul h k

theorem InFourierSpace.eq_tsum_fourierCoeff {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : InFourierSpace d f) : Summable (fun k ↦ ‖fourierCoeff f k‖) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        f x = ∑' k, fourierCoeff f k * fourierBasis k x := by
  rcases hf with ⟨c, hsum, hrep⟩; rw [funext (fourierCoeff_tsum_eq hsum hrep)]; exact ⟨hsum, hrep⟩
theorem InCosineSpace.eq_tsum_cosineCoeff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : InCosineSpace d f) : Summable (fun k ↦ ‖cosineCoeff f k‖) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        f x = ∑' k, cosineCoeff f k * cosineBasis k x := by
  rcases hf with ⟨c, hsum, hrep⟩; rw [funext (cosineCoeff_tsum_eq hsum hrep)]; exact ⟨hsum, hrep⟩
theorem InChebyshevSpace.eq_tsum_chebyshevCoeff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : InChebyshevSpace d f) : Summable (fun k ↦ ‖chebyshevCoeff f k‖) ∧
      ∀ x ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1),
        f x = ∑' k, chebyshevCoeff f k * chebyshevBasis k x := by
  rcases hf with ⟨c, hsum, hrep⟩; rw [funext (chebyshevCoeff_tsum_eq hsum hrep)]; exact ⟨hsum, hrep⟩

theorem InFourierTruncated.fourierCoeff_eq_zero_of_notMem {d : ℕ} {Λ : Set (Fin d → ℤ)}
    {f : (Fin d → ℝ) → ℂ} : InFourierTruncated Λ f → ∀ {k}, k ∉ Λ → fourierCoeff f k = 0
  | ⟨_, hsum, hsupp, hrep⟩, k, hk => (fourierCoeff_tsum_eq hsum hrep k).trans (hsupp k hk)
theorem InCosineTruncated.cosineCoeff_eq_zero_of_notMem {d : ℕ} {Λ : Set (Fin d → ℕ)}
    {f : (Fin d → ℝ) → ℝ} : InCosineTruncated Λ f → ∀ {k}, k ∉ Λ → cosineCoeff f k = 0
  | ⟨_, hsum, hsupp, hrep⟩, k, hk => (cosineCoeff_tsum_eq hsum hrep k).trans (hsupp k hk)
theorem InChebyshevTruncated.chebyshevCoeff_eq_zero_of_notMem {d : ℕ} {Λ : Set (Fin d → ℕ)}
    {f : (Fin d → ℝ) → ℝ} : InChebyshevTruncated Λ f → ∀ {k}, k ∉ Λ → chebyshevCoeff f k = 0
  | ⟨_, hsum, hsupp, hrep⟩, k, hk => (chebyshevCoeff_tsum_eq hsum hrep k).trans (hsupp k hk)

theorem InFourierTruncated.eq_sum_fourierCoeff {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {f : (Fin d → ℝ) → ℂ} (hf : InFourierTruncated (Λ : Set (Fin d → ℤ)) f)
    {x : Fin d → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) :
    f x = ∑ k ∈ Λ, fourierCoeff f k * fourierBasis k x :=
  (hf.inFourierSpace.eq_tsum_fourierCoeff.2 x hx).trans
    (tsum_eq_sum fun k hk ↦ by rw [hf.fourierCoeff_eq_zero_of_notMem hk, zero_mul])
theorem InCosineTruncated.eq_sum_cosineCoeff {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {f : (Fin d → ℝ) → ℝ} (hf : InCosineTruncated (Λ : Set (Fin d → ℕ)) f)
    {x : Fin d → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) :
    f x = ∑ k ∈ Λ, cosineCoeff f k * cosineBasis k x :=
  (hf.inCosineSpace.eq_tsum_cosineCoeff.2 x hx).trans
    (tsum_eq_sum fun k hk ↦ by rw [hf.cosineCoeff_eq_zero_of_notMem hk, zero_mul])
theorem InChebyshevTruncated.eq_sum_chebyshevCoeff {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {f : (Fin d → ℝ) → ℝ} (hf : InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f)
    {x : Fin d → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1) :
    f x = ∑ k ∈ Λ, chebyshevCoeff f k * chebyshevBasis k x :=
  (hf.inChebyshevSpace.eq_tsum_chebyshevCoeff.2 x hx).trans
    (tsum_eq_sum fun k hk ↦ by rw [hf.chebyshevCoeff_eq_zero_of_notMem hk, zero_mul])

/-- Equivalence between truncated Chebyshev and cosine spaces:
`f \in \mathcal{F}_\Lambda^{\mathrm{Cheb}} \iff f(\cos(\pi \cdot)) \in
\mathcal{F}_\Lambda^{\mathrm{cos}}`. -/
theorem inChebyshevTruncated_iff_inCosineTruncated {d : ℕ} {Λ : Set (Fin d → ℕ)}
    {f : (Fin d → ℝ) → ℝ} : InChebyshevTruncated Λ f ↔
      InCosineTruncated Λ (fun t ↦ f (fun j ↦ Real.cos (Real.pi * t j))) := by
  refine ⟨fun ⟨c, hsum, hsupp, hrep⟩ ↦ ⟨c, hsum, hsupp, fun t _ ↦ ?_⟩,
    fun ⟨c, hsum, hsupp, hrep⟩ ↦ ⟨c, hsum, hsupp, fun x hx ↦ ?_⟩⟩
  · dsimp only; rw [hrep _ (fun _ _ ↦ Real.cos_mem_Icc _)]; simp_rw [chebyshevBasis_cos]
  · have hval := hrep (fun j ↦ Real.arccos (x j) / Real.pi) fun _ _ ↦
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
    dsimp only at hval; simp_rw [← chebyshevBasis_cos] at hval
    rwa [show (fun j ↦ Real.cos (Real.pi * (Real.arccos (x j) / Real.pi))) = x from funext fun j ↦
      by rw [mul_div_cancel₀ _ Real.pi_ne_zero]; exact
        Real.cos_arccos (hx j (Set.mem_univ j)).1 (hx j (Set.mem_univ j)).2] at hval

/-- Equivalence between `InChebyshevSpace d` and `InCosineSpace d` under `t \mapsto \cos(\pi t)`. -/
theorem inChebyshevSpace_iff_inCosineSpace {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    InChebyshevSpace d f ↔ InCosineSpace d (fun t ↦ f (fun j ↦ Real.cos (Real.pi * t j))) := by
  refine ⟨fun ⟨c, hsum, hrep⟩ ↦ ?_, fun ⟨c, hsum, hrep⟩ ↦ ?_⟩
  · obtain ⟨c', hs', _, hr'⟩ := (inChebyshevTruncated_iff_inCosineTruncated (Λ := Set.univ)).mp
      ⟨c, hsum, fun _ h ↦ absurd (Set.mem_univ _) h, hrep⟩
    exact ⟨c', hs', hr'⟩
  · obtain ⟨c', hs', _, hr'⟩ := (inChebyshevTruncated_iff_inCosineTruncated (Λ := Set.univ)).mpr
      ⟨c, hsum, fun _ h ↦ absurd (Set.mem_univ _) h, hrep⟩
    exact ⟨c', hs', hr'⟩

/-- For `f` in `InChebyshevSpace d`, the cosine coefficients of `t \mapsto f(\cos(\pi t))` match
the Chebyshev coefficients of `f`. -/
theorem InChebyshevSpace.cosineCoeff_comp_cos {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : InChebyshevSpace d f) (k : Fin d → ℕ) :
    cosineCoeff (fun t ↦ f (fun j ↦ Real.cos (Real.pi * t j))) k = chebyshevCoeff f k := by
  rcases hf.eq_tsum_chebyshevCoeff with ⟨hsum, hrep⟩
  refine cosineCoeff_tsum_eq hsum (fun t _ ↦ ?_) k
  rw [hrep _ (fun _ _ ↦ Real.cos_mem_Icc _)]; simp_rw [chebyshevBasis_cos]

/-! ### 5. `L^2` Completeness and Hilbert Bases of the Univariate and Multivariate Systems -/

/-- Every univariate Fourier mode `fourierBasis1D k` belongs to `L^2([0, 1])`. -/
theorem memLp_fourierBasis1D (k : ℤ) : MemLp (fourierBasis1D k) 2 unitIntervalMeasure :=
  MemLp.of_bound (continuous_fourierBasis1D k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (norm_fourierBasis1D k x).le)

/-- Every univariate cosine mode `cosineBasis1D k` belongs to `L^2([0, 1])`. -/
theorem memLp_cosineBasis1D (k : ℕ) : MemLp (cosineBasis1D k) 2 unitIntervalMeasure :=
  MemLp.of_bound (continuous_cosineBasis1D k).aestronglyMeasurable √2
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_cosineBasis1D_le k x))

/-- Every univariate Chebyshev mode `chebyshevBasis1D k` belongs to `L^2([-1, 1], \mu)`. -/
theorem memLp_chebyshevBasis1D (k : ℕ) : MemLp (chebyshevBasis1D k) 2 chebyshevUnitMeasure :=
  MemLp.of_bound (continuous_chebyshevBasis1D k).aestronglyMeasurable √2
    (ae_mem_Icc_chebyshevUnitMeasure.mono fun _ hx ↦
      (Real.norm_eq_abs _).trans_le (abs_chebyshevBasis1D_le k hx))

private lemma orthogonal_span_hilbertBasis_eq_bot {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : HilbertBasis ι 𝕜 E) :
    (Submodule.span 𝕜 (Set.range b))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  refine b.repr.map_eq_zero_iff.mp (lp.ext (funext fun k ↦ ?_))
  rw [lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
  exact (Submodule.mem_orthogonal _ _).mp hx (b k) (Submodule.subset_span ⟨k, rfl⟩)

private lemma dense_span_hilbertBasis {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : HilbertBasis ι 𝕜 E) :
    Dense (Submodule.span 𝕜 (Set.range b) : Set E) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span

private lemma orthonormal_and_orthogonal_eq_bot_of_ae_eq {ι 𝕜 α : Type*} [RCLike 𝕜]
    [MeasurableSpace α] {μ : Measure α} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) {f : ι → α → 𝕜}
    (hf : ∀ k, MemLp (f k) 2 μ) (hb : ∀ k, ⇑(b k) =ᵐ[μ] f k) :
    Orthonormal 𝕜 (fun k ↦ (hf k).toLp (f k)) ∧
      (Submodule.span 𝕜 (Set.range fun k ↦ (hf k).toLp (f k)))ᗮ = ⊥ := by
  have heq : ⇑b = fun k ↦ (hf k).toLp (f k) :=
    funext fun k ↦ Lp.ext ((hb k).trans (hf k).coeFn_toLp.symm)
  exact ⟨heq ▸ b.orthonormal, heq ▸ orthogonal_span_hilbertBasis_eq_bot b⟩

private lemma exists_fourierUnitHilbertBasis :
    ∃ b : HilbertBasis ℤ ℂ (Lp ℂ 2 unitIntervalMeasure),
      ∀ k, ⇑(b k) =ᵐ[unitIntervalMeasure] fourierBasis1D k := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hIoc : volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)) = unitIntervalMeasure := by
    rw [zero_add, restrict_Ioc_eq_restrict_Icc, unitIntervalMeasure_def]
  have hTo : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ)) unitIntervalMeasure
      (AddCircle.haarAddCircle (T := 1)) := by
    rw [← hIoc, ← hvol]; exact AddCircle.measurePreserving_mk 1 0
  have hFrom : MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) (0 : ℝ))
      (AddCircle.haarAddCircle (T := 1)) unitIntervalMeasure := by
    rw [← hvol, ← hIoc]
    exact (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0))
  have hId : (((↑) : ℝ → AddCircle (1 : ℝ)) ∘
      (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) (0 : ℝ))) =ᵐ[AddCircle.haarAddCircle (T := 1)] id :=
    Filter.Eventually.of_forall fun _ ↦ AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ))
  let e : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ 2 unitIntervalMeasure :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hTo hFrom hId
  refine ⟨(@_root_.fourierBasis 1 this).mapₗᵢ e, fun k ↦ ?_⟩
  rw [HilbertBasis.mapₗᵢ_apply]
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv (p := 2) ℂ hTo hFrom hId
    (@_root_.fourierBasis 1 this k)
  have h2 : ⇑(@_root_.fourierBasis 1 this k) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      @_root_.fourier 1 k := by
    rw [@_root_.coe_fourierBasis 1 this]; exact @_root_.coeFn_fourierLp 1 this 2 _ k
  filter_upwards [h1, hTo.quasiMeasurePreserving.ae_eq_comp h2] with x hx1 hx2
  refine (hx1.trans hx2).trans ?_
  change _root_.fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) = fourierBasis1D k x
  rw [_root_.fourier_coe_apply, Complex.ofReal_one, div_one, fourierBasis1D_def]

private lemma exists_piRescaledRealHilbertBasis {μUnit μRef : Measure ℝ} {toRef fromRef : ℝ → ℝ}
    (hTo : MeasurePreserving toRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi) μRef)
    (hFrom : MeasurePreserving fromRef μRef (μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi))
    (hId : toRef ∘ fromRef =ᵐ[μRef] id) (bRef : HilbertBasis ℕ ℝ (Lp ℝ 2 μRef))
    (g : ℕ → ℝ → ℝ) (hbRef : ∀ k, ⇑(bRef k) =ᵐ[μRef] g k) {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ k x, φ k x = √Real.pi * g k (toRef x)) :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 μUnit), ∀ k, ⇑(b k) =ᵐ[μUnit] φ k := by
  let e : Lp ℝ 2 μRef ≃ₗᵢ[ℝ] Lp ℝ 2 μUnit :=
    (Lp.compMeasurePreservingₗᵢEquiv ℝ hTo hFrom hId).trans
      (TauCeti.weightL2Isometry (E := ℝ) ℝ μUnit (fun _ ↦ Real.pi)
        (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const)
  have hac : μUnit ≪ μUnit.withDensity fun _ ↦ ENNReal.ofReal Real.pi :=
    absolutelyContinuous_withDensity_ofReal aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos)
  refine ⟨bRef.mapₗᵢ e, fun k ↦ ?_⟩
  rw [HilbertBasis.mapₗᵢ_apply]
  have h1 := TauCeti.coeFn_weightL2Isometry (𝕜 := ℝ) (E := ℝ) μUnit (fun _ ↦ Real.pi)
    (Filter.Eventually.of_forall fun _ ↦ Real.pi_pos) aemeasurable_const
    (Lp.compMeasurePreservingₗᵢEquiv ℝ hTo hFrom hId (bRef k))
  have h2 := (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hTo hFrom hId (bRef k)).filter_mono hac.ae_le
  have h3 := (hTo.quasiMeasurePreserving.ae_eq_comp (hbRef k)).filter_mono hac.ae_le
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  rw [LinearIsometryEquiv.trans_apply, hx1, hx2, Function.comp_apply, hx3, smul_eq_mul, hφ k x]

private lemma exists_chebyshevUnitHilbertBasis :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 chebyshevUnitMeasure),
      ∀ k, ⇑(b k) =ᵐ[chebyshevUnitMeasure] chebyshevBasis1D k := by
  have hwd : chebyshevUnitMeasure.withDensity (fun _ ↦ ENNReal.ofReal Real.pi) =
      Polynomial.Chebyshev.measureT := by
    rw [withDensity_const, chebyshevUnitMeasure_def, smul_smul,
      ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one,
      one_smul]
  have hmp₁ : MeasurePreserving id
      (chebyshevUnitMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi)
      Polynomial.Chebyshev.measureT := ⟨measurable_id, by rw [Measure.map_id, hwd]⟩
  have hmp₂ : MeasurePreserving id Polynomial.Chebyshev.measureT
      (chebyshevUnitMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi) :=
    ⟨measurable_id, by rw [Measure.map_id, hwd]⟩
  refine exists_piRescaledRealHilbertBasis hmp₁ hmp₂ (Filter.Eventually.of_forall fun _ ↦ rfl)
    (TauCeti.chebyshevTHilbertBasis ℝ) TauCeti.normalizedChebyshevT
    (fun k ↦ by
      rw [TauCeti.coe_chebyshevTHilbertBasis]
      exact (TauCeti.coeFn_normalizedChebyshevTLp (𝕜 := ℝ) k).mono fun _ hx ↦
        hx.trans (RingHom.id_apply _))
    fun k x ↦ ?_
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [id_eq, chebyshevBasis1D_def, TauCeti.normalizedChebyshevT_def]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
      TauCeti.chebyshevTNormSq_zero]
    exact (mul_one_div_cancel hpi).symm
  · simp only [hk, ↓reduceIte, TauCeti.chebyshevTNormSq_of_ne_zero hk,
      Real.sqrt_div Real.pi_pos.le 2]
    have htwo : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hpi, htwo]

private lemma exists_cosineUnitHilbertBasis :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure),
      ∀ k, ⇑(b k) =ᵐ[unitIntervalMeasure] cosineBasis1D k := by
  have hpre : (fun t : ℝ ↦ Real.pi * t) ⁻¹' Set.Ioc (0 : ℝ) Real.pi = Set.Ioc (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨pos_of_mul_pos_right h1 Real.pi_pos.le,
        (mul_le_iff_le_one_right Real.pi_pos).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨mul_pos Real.pi_pos h1, mul_le_of_le_one_right Real.pi_pos.le h2⟩⟩
  have hTo : MeasurePreserving (fun t : ℝ ↦ Real.pi * t)
      (unitIntervalMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi)
      TauCeti.chebyshevAngleMeasure := by
    refine ⟨measurable_const_mul Real.pi, ?_⟩
    rw [withDensity_const, Measure.map_smul _ (measurable_const_mul Real.pi).aemeasurable,
      unitIntervalMeasure_def, ← restrict_Ioc_eq_restrict_Icc, ← hpre,
      ← Measure.restrict_map (measurable_const_mul Real.pi) measurableSet_Ioc,
      Real.map_volume_mul_left Real.pi_ne_zero, abs_of_pos (inv_pos.mpr Real.pi_pos),
      Measure.restrict_smul, ← TauCeti.chebyshevAngleMeasure_def, smul_smul,
      ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one,
      one_smul]
  have hFrom : MeasurePreserving (fun θ : ℝ ↦ θ / Real.pi) TauCeti.chebyshevAngleMeasure
      (unitIntervalMeasure.withDensity fun _ ↦ ENNReal.ofReal Real.pi) := by
    have hm : Measurable (fun θ : ℝ ↦ θ / Real.pi) := measurable_id.div_const Real.pi
    refine ⟨hm, ?_⟩
    have hinv : ((fun θ : ℝ ↦ θ / Real.pi) ∘ fun t : ℝ ↦ Real.pi * t) = id :=
      funext fun t ↦ mul_div_cancel_left₀ t Real.pi_ne_zero
    rw [← hTo.map_eq, Measure.map_map hm hTo.measurable, hinv, Measure.map_id]
  have hId : ((fun t : ℝ ↦ Real.pi * t) ∘ fun θ : ℝ ↦ θ / Real.pi) =ᵐ[TauCeti.chebyshevAngleMeasure]
      id := Filter.Eventually.of_forall fun θ ↦ mul_div_cancel₀ θ Real.pi_ne_zero
  refine exists_piRescaledRealHilbertBasis hTo hFrom hId (TauCeti.chebyshevCosineHilbertBasis ℝ)
    TauCeti.normalizedChebyshevCosine
    (fun k ↦ (TauCeti.coeFn_chebyshevCosineHilbertBasis ℝ k).mono fun _ hx ↦
      hx.trans (RingHom.id_apply _)) fun k t ↦ ?_
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [cosineBasis1D_def]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, TauCeti.normalizedChebyshevCosine_zero]
    exact (mul_one_div_cancel hpi).symm
  · simp only [hk, ↓reduceIte, TauCeti.normalizedChebyshevCosine_of_ne_zero hk,
      Real.sqrt_div Real.pi_pos.le 2,
      show (k : ℝ) * (Real.pi * t) = Real.pi * (k : ℝ) * t by ring]
    have htwo : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hpi, htwo]

/-- Orthonormality of the univariate Fourier `L^2` modes `(e_k)_{k \in \mathbb{Z}}` on `[0, 1]`. -/
theorem orthonormal_fourierBasis1D_toLp :
    Orthonormal ℂ (fun k : ℤ ↦ (memLp_fourierBasis1D k).toLp (fourierBasis1D k)) :=
  let ⟨b, hb⟩ := exists_fourierUnitHilbertBasis
  (orthonormal_and_orthogonal_eq_bot_of_ae_eq b memLp_fourierBasis1D hb).1
/-- Triviality of the orthogonal complement of the univariate Fourier modes in `L^2([0, 1])`. -/
theorem orthogonal_span_fourierBasis1D_toLp_eq_bot :
    (Submodule.span ℂ (Set.range fun k : ℤ ↦ (memLp_fourierBasis1D k).toLp (fourierBasis1D k)))ᗮ =
      ⊥ :=
  let ⟨b, hb⟩ := exists_fourierUnitHilbertBasis
  (orthonormal_and_orthogonal_eq_bot_of_ae_eq b memLp_fourierBasis1D hb).2
/-- Canonical `ℤ`-indexed Fourier Hilbert basis `(e_k)_{k \in \mathbb{Z}}` of `L^2([0, 1], dx)`. -/
noncomputable def fourierUnitHilbertBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 unitIntervalMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fourierBasis1D_toLp
    orthogonal_span_fourierBasis1D_toLp_eq_bot
theorem fourierUnitHilbertBasis_def :
    fourierUnitHilbertBasis =
      HilbertBasis.mkOfOrthogonalEqBot orthonormal_fourierBasis1D_toLp
        orthogonal_span_fourierBasis1D_toLp_eq_bot := rfl
/-- Almost-everywhere representative of the `k`-th univariate Fourier Hilbert-basis vector. -/
theorem coeFn_fourierUnitHilbertBasis (k : ℤ) :
    ⇑(fourierUnitHilbertBasis k) =ᵐ[unitIntervalMeasure] fourierBasis1D k := by
  rw [fourierUnitHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_fourierBasis1D k).coeFn_toLp

/-- Orthonormality of the univariate Chebyshev `L^2` modes `(\eta_k)_{k \in \mathbb{N}_0}`. -/
theorem orthonormal_chebyshevBasis1D_toLp :
    Orthonormal ℝ (fun k : ℕ ↦ (memLp_chebyshevBasis1D k).toLp (chebyshevBasis1D k)) :=
  let ⟨b, hb⟩ := exists_chebyshevUnitHilbertBasis
  (orthonormal_and_orthogonal_eq_bot_of_ae_eq b memLp_chebyshevBasis1D hb).1
/-- Triviality of the orthogonal complement of the univariate Chebyshev modes in
`L^2([-1, 1], \mu)`. -/
theorem orthogonal_span_chebyshevBasis1D_toLp_eq_bot :
    (Submodule.span ℝ
        (Set.range fun k : ℕ ↦ (memLp_chebyshevBasis1D k).toLp (chebyshevBasis1D k)))ᗮ = ⊥ :=
  let ⟨b, hb⟩ := exists_chebyshevUnitHilbertBasis
  (orthonormal_and_orthogonal_eq_bot_of_ae_eq b memLp_chebyshevBasis1D hb).2
/-- Canonical `ℕ`-indexed Chebyshev Hilbert basis `(\eta_k)_{k \in \mathbb{N}_0}` of
`L^2([-1, 1], dx / (\pi \sqrt{1 - x^2}))`. -/
noncomputable def chebyshevUnitHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 chebyshevUnitMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_chebyshevBasis1D_toLp
    orthogonal_span_chebyshevBasis1D_toLp_eq_bot
theorem chebyshevUnitHilbertBasis_def :
    chebyshevUnitHilbertBasis =
      HilbertBasis.mkOfOrthogonalEqBot orthonormal_chebyshevBasis1D_toLp
        orthogonal_span_chebyshevBasis1D_toLp_eq_bot := rfl
/-- Almost-everywhere representative of the `k`-th univariate Chebyshev Hilbert-basis vector. -/
theorem coeFn_chebyshevUnitHilbertBasis (k : ℕ) :
    ⇑(chebyshevUnitHilbertBasis k) =ᵐ[chebyshevUnitMeasure] chebyshevBasis1D k := by
  rw [chebyshevUnitHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_chebyshevBasis1D k).coeFn_toLp

/-- Orthonormality of the univariate cosine `L^2` modes `(\phi_k)_{k \in \mathbb{N}_0}` on `[0, 1]`.
-/
theorem orthonormal_cosineBasis1D_toLp :
    Orthonormal ℝ (fun k : ℕ ↦ (memLp_cosineBasis1D k).toLp (cosineBasis1D k)) :=
  let ⟨b, hb⟩ := exists_cosineUnitHilbertBasis
  (orthonormal_and_orthogonal_eq_bot_of_ae_eq b memLp_cosineBasis1D hb).1
/-- Triviality of the orthogonal complement of the univariate cosine modes in `L^2([0, 1])`. -/
theorem orthogonal_span_cosineBasis1D_toLp_eq_bot :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦ (memLp_cosineBasis1D k).toLp (cosineBasis1D k)))ᗮ =
      ⊥ :=
  let ⟨b, hb⟩ := exists_cosineUnitHilbertBasis
  (orthonormal_and_orthogonal_eq_bot_of_ae_eq b memLp_cosineBasis1D hb).2
/-- Canonical `ℕ`-indexed cosine Hilbert basis `(\phi_k)_{k \in \mathbb{N}_0}` of
`L^2([0, 1], dx)`. -/
noncomputable def cosineUnitHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosineBasis1D_toLp
    orthogonal_span_cosineBasis1D_toLp_eq_bot
theorem cosineUnitHilbertBasis_def :
    cosineUnitHilbertBasis =
      HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosineBasis1D_toLp
        orthogonal_span_cosineBasis1D_toLp_eq_bot := rfl
/-- Almost-everywhere representative of the `k`-th univariate cosine Hilbert-basis vector. -/
theorem coeFn_cosineUnitHilbertBasis (k : ℕ) :
    ⇑(cosineUnitHilbertBasis k) =ᵐ[unitIntervalMeasure] cosineBasis1D k := by
  rw [cosineUnitHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_cosineBasis1D k).coeFn_toLp

/-- Multivariate tensor-product Fourier Hilbert basis `(e_k)_{k \in \mathbb{Z}^d}` of
`L^2([0, 1]^d, dx)`. -/
noncomputable def fourierCubeHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (unitCubeMeasure d)) :=
  TauCeti.piHilbertBasis fun _ : Fin d ↦ fourierUnitHilbertBasis
/-- Multivariate tensor-product cosine Hilbert basis `(\phi_k)_{k \in \mathbb{N}_0^d}` of
`L^2([0, 1]^d, dx)`. -/
noncomputable def cosineCubeHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (unitCubeMeasure d)) :=
  TauCeti.piHilbertBasis fun _ : Fin d ↦ cosineUnitHilbertBasis
/-- Multivariate tensor-product Chebyshev Hilbert basis `(\eta_k)_{k \in \mathbb{N}_0^d}` of
`L^2([-1, 1]^d, d\mu)`. -/
noncomputable def chebyshevCubeHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (chebyshevCubeMeasure d)) :=
  TauCeti.piHilbertBasis fun _ : Fin d ↦ chebyshevUnitHilbertBasis

theorem fourierCubeHilbertBasis_def (d : ℕ) :
    fourierCubeHilbertBasis d = TauCeti.piHilbertBasis fun _ : Fin d ↦ fourierUnitHilbertBasis :=
  rfl
theorem cosineCubeHilbertBasis_def (d : ℕ) :
    cosineCubeHilbertBasis d = TauCeti.piHilbertBasis fun _ : Fin d ↦ cosineUnitHilbertBasis := rfl
theorem chebyshevCubeHilbertBasis_def (d : ℕ) :
    chebyshevCubeHilbertBasis d =
      TauCeti.piHilbertBasis fun _ : Fin d ↦ chebyshevUnitHilbertBasis := rfl

private lemma coeFn_piHilbertBasis_const {κ 𝕜 : Type*} [RCLike 𝕜] {μ₁ : Measure ℝ}
    [SigmaFinite μ₁] (b1D : HilbertBasis κ 𝕜 (Lp 𝕜 2 μ₁)) (f1D : κ → ℝ → 𝕜)
    (hb1D : ∀ m, ⇑(b1D m) =ᵐ[μ₁] f1D m) {d : ℕ} (k : Fin d → κ) :
    ⇑(TauCeti.piHilbertBasis (fun _ : Fin d ↦ b1D) k) =ᵐ[Measure.pi fun _ : Fin d ↦ μ₁]
      fun x : Fin d → ℝ ↦ ∏ j : Fin d, f1D (k j) (x j) := by
  have hcoord : ∀ᵐ x : Fin d → ℝ ∂(Measure.pi fun _ : Fin d ↦ μ₁),
      ∀ j : Fin d, b1D (k j) (x j) = f1D (k j) (x j) :=
    ae_all_iff.mpr fun j ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ μ₁) j).ae_eq_comp (hb1D (k j))
  filter_upwards [TauCeti.coeFn_piHilbertBasis (fun _ : Fin d ↦ b1D) k, hcoord] with x hx hcx
  exact hx.trans (Finset.prod_congr rfl fun j _ ↦ hcx j)

/-- Almost-everywhere representative of `fourierCubeHilbertBasis d k`. -/
theorem coeFn_fourierCubeHilbertBasis {d : ℕ} (k : Fin d → ℤ) :
    ⇑(fourierCubeHilbertBasis d k) =ᵐ[unitCubeMeasure d] fourierBasis k :=
  coeFn_piHilbertBasis_const fourierUnitHilbertBasis fourierBasis1D
    coeFn_fourierUnitHilbertBasis k
/-- Almost-everywhere representative of `cosineCubeHilbertBasis d k`. -/
theorem coeFn_cosineCubeHilbertBasis {d : ℕ} (k : Fin d → ℕ) :
    ⇑(cosineCubeHilbertBasis d k) =ᵐ[unitCubeMeasure d] cosineBasis k :=
  coeFn_piHilbertBasis_const cosineUnitHilbertBasis cosineBasis1D coeFn_cosineUnitHilbertBasis k
/-- Almost-everywhere representative of `chebyshevCubeHilbertBasis d k`. -/
theorem coeFn_chebyshevCubeHilbertBasis {d : ℕ} (k : Fin d → ℕ) :
    ⇑(chebyshevCubeHilbertBasis d k) =ᵐ[chebyshevCubeMeasure d] chebyshevBasis k :=
  coeFn_piHilbertBasis_const chebyshevUnitHilbertBasis chebyshevBasis1D
    coeFn_chebyshevUnitHilbertBasis k

private lemma repr_apply_eq_integral_mul_conj {ι 𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) {φ : ι → α → 𝕜}
    (hb : ∀ k, ⇑(b k) =ᵐ[μ] φ k) (f : Lp 𝕜 2 μ) (k : ι) :
    b.repr f k = ∫ x, f x * starRingEnd 𝕜 (φ k x) ∂μ := by
  rw [b.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hb k] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- Integral formula for coordinates in `fourierUnitHilbertBasis`. -/
theorem fourierUnitHilbertBasis_repr_apply (f : Lp ℂ 2 unitIntervalMeasure) (k : ℤ) :
    fourierUnitHilbertBasis.repr f k =
      ∫ x, f x * starRingEnd ℂ (fourierBasis1D k x) ∂unitIntervalMeasure :=
  repr_apply_eq_integral_mul_conj fourierUnitHilbertBasis coeFn_fourierUnitHilbertBasis f k
/-- Integral formula for coordinates in `cosineUnitHilbertBasis`. -/
theorem cosineUnitHilbertBasis_repr_apply (f : Lp ℝ 2 unitIntervalMeasure) (k : ℕ) :
    cosineUnitHilbertBasis.repr f k = ∫ x, f x * cosineBasis1D k x ∂unitIntervalMeasure := by
  simpa using repr_apply_eq_integral_mul_conj cosineUnitHilbertBasis
    coeFn_cosineUnitHilbertBasis f k
/-- Integral formula for coordinates in `chebyshevUnitHilbertBasis`. -/
theorem chebyshevUnitHilbertBasis_repr_apply (f : Lp ℝ 2 chebyshevUnitMeasure) (k : ℕ) :
    chebyshevUnitHilbertBasis.repr f k = ∫ x, f x * chebyshevBasis1D k x ∂chebyshevUnitMeasure := by
  simpa using repr_apply_eq_integral_mul_conj chebyshevUnitHilbertBasis
    coeFn_chebyshevUnitHilbertBasis f k

/-- Coordinates of `f \in L^2([0, 1]^d)` in `fourierCubeHilbertBasis d` equal `fourierCoeff f`. -/
@[simp] theorem fourierCubeHilbertBasis_repr_apply {d : ℕ} (f : Lp ℂ 2 (unitCubeMeasure d))
    (k : Fin d → ℤ) : (fourierCubeHilbertBasis d).repr f k = fourierCoeff f k :=
  repr_apply_eq_integral_mul_conj (fourierCubeHilbertBasis d) coeFn_fourierCubeHilbertBasis f k
/-- Coordinates of `f \in L^2([0, 1]^d)` in `cosineCubeHilbertBasis d` equal `cosineCoeff f`. -/
@[simp] theorem cosineCubeHilbertBasis_repr_apply {d : ℕ} (f : Lp ℝ 2 (unitCubeMeasure d))
    (k : Fin d → ℕ) : (cosineCubeHilbertBasis d).repr f k = cosineCoeff f k := by
  simpa [cosineCoeff_def] using repr_apply_eq_integral_mul_conj (cosineCubeHilbertBasis d)
    coeFn_cosineCubeHilbertBasis f k
/-- Coordinates of `f \in L^2([-1, 1]^d, \mu)` in `chebyshevCubeHilbertBasis d` equal
`chebyshevCoeff f`. -/
@[simp] theorem chebyshevCubeHilbertBasis_repr_apply {d : ℕ} (f : Lp ℝ 2 (chebyshevCubeMeasure d))
    (k : Fin d → ℕ) : (chebyshevCubeHilbertBasis d).repr f k = chebyshevCoeff f k := by
  simpa [chebyshevCoeff_def] using repr_apply_eq_integral_mul_conj (chebyshevCubeHilbertBasis d)
    coeFn_chebyshevCubeHilbertBasis f k

/-- The linear span of `fourierUnitHilbertBasis` has trivial orthogonal complement in
`L^2([0, 1])`. -/
theorem orthogonal_span_fourierUnitHilbertBasis :
    (Submodule.span ℂ (Set.range fourierUnitHilbertBasis))ᗮ = ⊥ :=
  orthogonal_span_hilbertBasis_eq_bot fourierUnitHilbertBasis
/-- The linear span of `cosineUnitHilbertBasis` has trivial orthogonal complement in
`L^2([0, 1])`. -/
theorem orthogonal_span_cosineUnitHilbertBasis :
    (Submodule.span ℝ (Set.range cosineUnitHilbertBasis))ᗮ = ⊥ :=
  orthogonal_span_hilbertBasis_eq_bot cosineUnitHilbertBasis
/-- The linear span of `chebyshevUnitHilbertBasis` has trivial orthogonal complement in
`L^2([-1, 1], \mu)`. -/
theorem orthogonal_span_chebyshevUnitHilbertBasis :
    (Submodule.span ℝ (Set.range chebyshevUnitHilbertBasis))ᗮ = ⊥ :=
  orthogonal_span_hilbertBasis_eq_bot chebyshevUnitHilbertBasis
/-- The linear span of `fourierCubeHilbertBasis d` has trivial orthogonal complement in
`L^2([0, 1]^d)`. -/
theorem orthogonal_span_fourierCubeHilbertBasis (d : ℕ) :
    (Submodule.span ℂ (Set.range (fourierCubeHilbertBasis d)))ᗮ = ⊥ :=
  orthogonal_span_hilbertBasis_eq_bot (fourierCubeHilbertBasis d)
/-- The linear span of `cosineCubeHilbertBasis d` has trivial orthogonal complement in
`L^2([0, 1]^d)`. -/
theorem orthogonal_span_cosineCubeHilbertBasis (d : ℕ) :
    (Submodule.span ℝ (Set.range (cosineCubeHilbertBasis d)))ᗮ = ⊥ :=
  orthogonal_span_hilbertBasis_eq_bot (cosineCubeHilbertBasis d)
/-- The linear span of `chebyshevCubeHilbertBasis d` has trivial orthogonal complement in
`L^2([-1, 1]^d, \mu)`. -/
theorem orthogonal_span_chebyshevCubeHilbertBasis (d : ℕ) :
    (Submodule.span ℝ (Set.range (chebyshevCubeHilbertBasis d)))ᗮ = ⊥ :=
  orthogonal_span_hilbertBasis_eq_bot (chebyshevCubeHilbertBasis d)

/-- The linear span of `fourierUnitHilbertBasis` is dense in `L^2([0, 1])`. -/
theorem dense_span_fourierUnitHilbertBasis :
    Dense (Submodule.span ℂ (Set.range fourierUnitHilbertBasis) :
      Set (Lp ℂ 2 unitIntervalMeasure)) :=
  dense_span_hilbertBasis fourierUnitHilbertBasis
/-- The linear span of `cosineUnitHilbertBasis` is dense in `L^2([0, 1])`. -/
theorem dense_span_cosineUnitHilbertBasis :
    Dense (Submodule.span ℝ (Set.range cosineUnitHilbertBasis) :
      Set (Lp ℝ 2 unitIntervalMeasure)) :=
  dense_span_hilbertBasis cosineUnitHilbertBasis
/-- The linear span of `chebyshevUnitHilbertBasis` is dense in `L^2([-1, 1], \mu)`. -/
theorem dense_span_chebyshevUnitHilbertBasis :
    Dense (Submodule.span ℝ (Set.range chebyshevUnitHilbertBasis) :
      Set (Lp ℝ 2 chebyshevUnitMeasure)) :=
  dense_span_hilbertBasis chebyshevUnitHilbertBasis
/-- The linear span of `fourierCubeHilbertBasis d` is dense in `L^2([0, 1]^d)`. -/
theorem dense_span_fourierCubeHilbertBasis (d : ℕ) :
    Dense (Submodule.span ℂ (Set.range (fourierCubeHilbertBasis d)) :
      Set (Lp ℂ 2 (unitCubeMeasure d))) :=
  dense_span_hilbertBasis (fourierCubeHilbertBasis d)
/-- The linear span of `cosineCubeHilbertBasis d` is dense in `L^2([0, 1]^d)`. -/
theorem dense_span_cosineCubeHilbertBasis (d : ℕ) :
    Dense (Submodule.span ℝ (Set.range (cosineCubeHilbertBasis d)) :
      Set (Lp ℝ 2 (unitCubeMeasure d))) :=
  dense_span_hilbertBasis (cosineCubeHilbertBasis d)
/-- The linear span of `chebyshevCubeHilbertBasis d` is dense in `L^2([-1, 1]^d, \mu)`. -/
theorem dense_span_chebyshevCubeHilbertBasis (d : ℕ) :
    Dense (Submodule.span ℝ (Set.range (chebyshevCubeHilbertBasis d)) :
      Set (Lp ℝ 2 (chebyshevCubeMeasure d))) :=
  dense_span_hilbertBasis (chebyshevCubeHilbertBasis d)

private lemma ae_eq_zero_of_forall_integral_mul_conj_eq_zero {ι 𝕜 α : Type*} [RCLike 𝕜]
    [MeasurableSpace α] {μ : Measure α} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) {φ : ι → α → 𝕜}
    (hb : ∀ k, ⇑(b k) =ᵐ[μ] φ k) {f : α → 𝕜} (hf : MemLp f 2 μ)
    (hzero : ∀ k, ∫ x, f x * starRingEnd 𝕜 (φ k x) ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hrepr : b.repr (hf.toLp f) = 0 := by
    refine lp.ext (funext fun k ↦ ?_)
    rw [lp.coeFn_zero, Pi.zero_apply, repr_apply_eq_integral_mul_conj b hb]
    refine (integral_congr_ae ?_).trans (hzero k)
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hf0 : hf.toLp f = 0 := b.repr.map_eq_zero_iff.mp hrepr
  exact hf.coeFn_toLp.symm.trans (hf0 ▸ Lp.coeFn_zero 𝕜 2 μ)

/-- An `L^2([0, 1]^d)` function whose Fourier coefficients all vanish is almost everywhere zero. -/
theorem ae_eq_zero_of_forall_fourierCoeff_eq_zero {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (unitCubeMeasure d)) (hcoeff : ∀ k : Fin d → ℤ, fourierCoeff f k = 0) :
    f =ᵐ[unitCubeMeasure d] 0 :=
  ae_eq_zero_of_forall_integral_mul_conj_eq_zero (fourierCubeHilbertBasis d)
    coeFn_fourierCubeHilbertBasis hf hcoeff

/-- An `L^2([0, 1]^d)` function whose cosine coefficients all vanish is almost everywhere zero. -/
theorem ae_eq_zero_of_forall_cosineCoeff_eq_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (unitCubeMeasure d)) (hcoeff : ∀ k : Fin d → ℕ, cosineCoeff f k = 0) :
    f =ᵐ[unitCubeMeasure d] 0 :=
  ae_eq_zero_of_forall_integral_mul_conj_eq_zero (cosineCubeHilbertBasis d)
    coeFn_cosineCubeHilbertBasis hf fun k ↦ by simpa [cosineCoeff_def] using hcoeff k

/-- An `L^2([-1, 1]^d, \mu)` function whose Chebyshev coefficients all vanish is almost everywhere
zero. -/
theorem ae_eq_zero_of_forall_chebyshevCoeff_eq_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (chebyshevCubeMeasure d)) (hcoeff : ∀ k : Fin d → ℕ, chebyshevCoeff f k = 0) :
    f =ᵐ[chebyshevCubeMeasure d] 0 :=
  ae_eq_zero_of_forall_integral_mul_conj_eq_zero (chebyshevCubeHilbertBasis d)
    coeFn_chebyshevCubeHilbertBasis hf fun k ↦ by simpa [chebyshevCoeff_def] using hcoeff k

/-! ### 6. General Cubature Rules, Exactness, Non-Aliasing, Bi-Orthonormality, and Rank Bounds -/

/-- General `m`-point cubature rule in dimension `d` with weights `w_i` and nodes `t_i`. -/
structure CubatureRule (d m : ℕ) : Type where
  /-- Cubature weights `w_1, \dots, w_m \in \mathbb{R}`. -/
  weights : Fin m → ℝ
  /-- Cubature evaluation nodes `t_1, \dots, t_m \in \mathbb{R}^d`. -/
  nodes : Fin m → Fin d → ℝ

/-- Real cubature evaluation `Q(f) = \sum_{i=1}^m w_i f(t_i)`. -/
def CubatureRule.eval {d m : ℕ} (Q : CubatureRule d m) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin m, Q.weights i * f (Q.nodes i)
/-- Complex cubature evaluation `Q(f) = \sum_{i=1}^m w_i f(t_i)`. -/
def CubatureRule.evalComplex {d m : ℕ} (Q : CubatureRule d m) (f : (Fin d → ℝ) → ℂ) : ℂ :=
  ∑ i : Fin m, (Q.weights i : ℂ) * f (Q.nodes i)
/-- Diagonal weight matrix `W = \mathrm{diag}(w_i)_{i=1,\dots,m}` of a cubature rule `Q`. -/
def CubatureRule.weightMatrix {d m : ℕ} (Q : CubatureRule d m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal Q.weights
/-- Measurement matrix `\Phi_\alpha = (\alpha_k(t_i))_{1 \le i \le m, k \in \Lambda}`. -/
def CubatureRule.measurementMatrix {ι : Type*} {d m : ℕ} (Q : CubatureRule d m)
    (Λ : Finset ι) (α : ι → (Fin d → ℝ) → ℝ) : Matrix (Fin m) Λ ℝ :=
  Matrix.of fun i k ↦ α k.1 (Q.nodes i)

theorem CubatureRule.eval_def {d m : ℕ} (Q : CubatureRule d m) (f : (Fin d → ℝ) → ℝ) :
    Q.eval f = ∑ i : Fin m, Q.weights i * f (Q.nodes i) := rfl
theorem CubatureRule.evalComplex_def {d m : ℕ} (Q : CubatureRule d m) (f : (Fin d → ℝ) → ℂ) :
    Q.evalComplex f = ∑ i : Fin m, (Q.weights i : ℂ) * f (Q.nodes i) := rfl
theorem CubatureRule.weightMatrix_def {d m : ℕ} (Q : CubatureRule d m) :
    Q.weightMatrix = Matrix.diagonal Q.weights := rfl
theorem CubatureRule.measurementMatrix_def {ι : Type*} {d m : ℕ} (Q : CubatureRule d m)
    (Λ : Finset ι) (α : ι → (Fin d → ℝ) → ℝ) :
    Q.measurementMatrix Λ α = Matrix.of fun i k ↦ α k.1 (Q.nodes i) := rfl
@[simp, grind =] theorem CubatureRule.measurementMatrix_apply {ι : Type*} {d m : ℕ}
    (Q : CubatureRule d m) (Λ : Finset ι) (α : ι → (Fin d → ℝ) → ℝ) (i : Fin m) (k : Λ) :
    Q.measurementMatrix Λ α i k = α k.1 (Q.nodes i) := rfl

private lemma CubatureRule.eval_eq_sum_mul {ι : Type*} {d m : ℕ} (Q : CubatureRule d m)
    (Λ : Finset ι) (c : ι → ℝ) (g : ι → (Fin d → ℝ) → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ i, f (Q.nodes i) = ∑ h ∈ Λ, c h * g h (Q.nodes i)) :
    Q.eval f = ∑ h ∈ Λ, c h * Q.eval (g h) := by
  simp only [CubatureRule.eval, hf, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma CubatureRule.evalComplex_eq_sum_mul {ι : Type*} {d m : ℕ} (Q : CubatureRule d m)
    (Λ : Finset ι) (c : ι → ℂ) (g : ι → (Fin d → ℝ) → ℂ) {f : (Fin d → ℝ) → ℂ}
    (hf : ∀ i, f (Q.nodes i) = ∑ h ∈ Λ, c h * g h (Q.nodes i)) :
    Q.evalComplex f = ∑ h ∈ Λ, c h * Q.evalComplex (g h) := by
  simp only [CubatureRule.evalComplex, hf, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_kronecker_zero {ι 𝕜 : Type*} [DecidableEq ι] [Zero ι] [Semiring 𝕜]
    (Λ : Finset ι) (c q : ι → 𝕜) (h0_out : 0 ∉ Λ → c 0 = 0)
    (hq : ∀ k ∈ Λ, q k = if k = 0 then 1 else 0) : ∑ k ∈ Λ, c k * q k = c 0 := by
  by_cases h0 : (0 : ι) ∈ Λ
  · rw [Finset.sum_eq_single 0 (fun k hk hne ↦ by simp [hq k hk, hne]) (fun h ↦ absurd h0 h)]
    simp [hq 0 h0]
  · rw [Finset.sum_eq_zero, h0_out h0]
    exact fun k hk ↦ by simp [hq k hk, show k ≠ 0 from fun heq ↦ h0 (heq ▸ hk)]

/-- Integral exactness of `Q` on `\mathcal{F}_\Lambda^{\mathrm{Cheb}}` holds iff
`Q(\eta_k) = \delta_{k,0}` on `\Lambda`. -/
theorem cubature_exact_chebyshev_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
    (Λ : Finset (Fin d → ℕ)) :
    (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
      Q.eval f = ∫ x, f x ∂chebyshevCubeMeasure d) ↔
      ∀ k ∈ Λ, Q.eval (chebyshevBasis k) = if k = 0 then 1 else 0 :=
  ⟨fun hexact k hk ↦ (hexact _ (inChebyshevTruncated_chebyshevBasis hk)).trans
      (integral_chebyshevBasis k),
    fun hbasis f hf ↦ (Q.eval_eq_sum_mul Λ (chebyshevCoeff f) chebyshevBasis
      (fun i ↦ hf.eq_sum_chebyshevCoeff (hnodes i))).trans
      ((sum_kronecker_zero Λ _ _ hf.chebyshevCoeff_eq_zero_of_notMem hbasis).trans
        (chebyshevCoeff_zero f))⟩

/-- Integral exactness of `Q` on `\mathcal{F}_\Lambda^{\mathrm{cos}}` holds iff
`Q(\phi_k) = \delta_{k,0}` on `\Lambda`. -/
theorem cubature_exact_cosine_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (Fin d → ℕ)) :
    (∀ f, InCosineTruncated (Λ : Set (Fin d → ℕ)) f →
      Q.eval f = ∫ x, f x ∂unitCubeMeasure d) ↔
      ∀ k ∈ Λ, Q.eval (cosineBasis k) = if k = 0 then 1 else 0 :=
  ⟨fun hexact k hk ↦ (hexact _ (inCosineTruncated_cosineBasis hk)).trans (integral_cosineBasis k),
    fun hbasis f hf ↦ (Q.eval_eq_sum_mul Λ (cosineCoeff f) cosineBasis
      (fun i ↦ hf.eq_sum_cosineCoeff (hnodes i))).trans
      ((sum_kronecker_zero Λ _ _ hf.cosineCoeff_eq_zero_of_notMem hbasis).trans
        (cosineCoeff_zero f))⟩

/-- Integral exactness of `Q` on `\mathcal{F}_\Lambda^{\mathrm{Four}}` holds iff
`Q(e_k) = \delta_{k,0}` on `\Lambda`. -/
theorem cubature_exact_fourier_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (Fin d → ℤ)) :
    (∀ f, InFourierTruncated (Λ : Set (Fin d → ℤ)) f →
      Q.evalComplex f = ∫ x, f x ∂unitCubeMeasure d) ↔
      ∀ k ∈ Λ, Q.evalComplex (fourierBasis k) = if k = 0 then 1 else 0 := by
  classical
  exact ⟨fun hexact k hk ↦ (hexact _ (inFourierTruncated_fourierBasis hk)).trans
      (integral_fourierBasis k),
    fun hbasis f hf ↦ (Q.evalComplex_eq_sum_mul Λ (fourierCoeff f) fourierBasis
      (fun i ↦ hf.eq_sum_fourierCoeff (hnodes i))).trans
      ((sum_kronecker_zero Λ _ _ hf.fourierCoeff_eq_zero_of_notMem hbasis).trans
        (fourierCoeff_zero f))⟩

/-- Bi-orthonormal Chebyshev reconstruction `Q(f \beta_k) / c_k = \widehat{f}_k` holds on
`\mathcal{F}_\Lambda^{\mathrm{Cheb}}` (with `c_k \neq 0` on `\Lambda`) iff
`Q(\eta_k \beta_{k'}) = c_k \delta_{k,k'}` for all `k, k' \in \Lambda`. -/
theorem cubature_biorthonormal_reconstruct_chebyshev_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
    (Λ : Finset (Fin d → ℕ)) (β : (Fin d → ℕ) → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℕ) → ℝ) (hc : ∀ k ∈ Λ, c k ≠ 0) :
    (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
      ∀ k ∈ Λ, Q.eval (fun x ↦ f x * β k x) / c k = chebyshevCoeff f k) ↔
      ∀ k ∈ Λ, ∀ k' ∈ Λ,
        Q.eval (fun x ↦ chebyshevBasis k x * β k' x) = if k = k' then c k else 0 := by
  refine ⟨fun hrec k hk k' hk' ↦ ?_, fun hbi f hf k hk ↦ ?_⟩
  · have hval := hrec (chebyshevBasis k) (inChebyshevTruncated_chebyshevBasis hk) k' hk'
    rw [chebyshevCoeff_chebyshevBasis, div_eq_iff (hc k' hk')] at hval
    split_ifs at hval ⊢ with hkk'
    · subst hkk'; linarith
    · linarith
  · rw [Q.eval_eq_sum_mul Λ (chebyshevCoeff f) (fun h x ↦ chebyshevBasis h x * β k x)
      (fun i ↦ by rw [hf.eq_sum_chebyshevCoeff (hnodes i), Finset.sum_mul]; exact
        Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _),
      Finset.sum_eq_single k (fun h hh hne ↦ by simp [hbi h hh k hk, hne])
        (fun habs ↦ absurd hk habs)]; simp [hbi k hk k hk, mul_div_cancel_right₀ _ (hc k hk)]

/-- Non-aliasing Chebyshev reconstruction holds on `\mathcal{F}_\Lambda^{\mathrm{Cheb}}` iff
`Q(\eta_k \eta_{k'}) = \delta_{k,k'}` on `\Lambda`. -/
theorem cubature_reconstruct_chebyshev_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
    (Λ : Finset (Fin d → ℕ)) :
    (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
      ∀ k ∈ Λ, Q.eval (fun x ↦ f x * chebyshevBasis k x) = chebyshevCoeff f k) ↔
      ∀ k ∈ Λ, ∀ k' ∈ Λ,
        Q.eval (fun x ↦ chebyshevBasis k x * chebyshevBasis k' x) =
          if k = k' then 1 else 0 := by
  simpa using cubature_biorthonormal_reconstruct_chebyshev_iff Q hnodes Λ chebyshevBasis
    (fun _ ↦ 1) (fun _ _ ↦ one_ne_zero)

/-- Non-aliasing cosine reconstruction holds on `\mathcal{F}_\Lambda^{\mathrm{cos}}` iff
`Q(\phi_k \phi_{k'}) = \delta_{k,k'}` on `\Lambda`. -/
theorem cubature_reconstruct_cosine_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (Fin d → ℕ)) :
    (∀ f, InCosineTruncated (Λ : Set (Fin d → ℕ)) f →
      ∀ k ∈ Λ, Q.eval (fun x ↦ f x * cosineBasis k x) = cosineCoeff f k) ↔
      ∀ k ∈ Λ, ∀ k' ∈ Λ,
        Q.eval (fun x ↦ cosineBasis k x * cosineBasis k' x) =
          if k = k' then 1 else 0 := by
  refine ⟨fun hrec k hk k' hk' ↦ (hrec _ (inCosineTruncated_cosineBasis hk) k' hk').trans
      (cosineCoeff_cosineBasis k k'), fun hortho f hf k hk ↦ ?_⟩
  rw [Q.eval_eq_sum_mul Λ (cosineCoeff f) (fun h x ↦ cosineBasis h x * cosineBasis k x)
    (fun i ↦ by rw [hf.eq_sum_cosineCoeff (hnodes i), Finset.sum_mul]; exact
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _),
    Finset.sum_eq_single k (fun h hh hne ↦ by simp [hortho h hh k hk, hne])
      (fun habs ↦ absurd hk habs)]; simp [hortho k hk k hk]

/-- Non-aliasing Fourier reconstruction holds on `\mathcal{F}_\Lambda^{\mathrm{Four}}` iff
`Q(e_k \overline{e_{k'}}) = \delta_{k,k'}` on `\Lambda`. -/
theorem cubature_reconstruct_fourier_iff {d m : ℕ} (Q : CubatureRule d m)
    (hnodes : ∀ i, Q.nodes i ∈ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (Fin d → ℤ)) :
    (∀ f, InFourierTruncated (Λ : Set (Fin d → ℤ)) f →
      ∀ k ∈ Λ, Q.evalComplex (fun x ↦ f x * starRingEnd ℂ (fourierBasis k x)) =
        fourierCoeff f k) ↔
      ∀ k ∈ Λ, ∀ k' ∈ Λ,
        Q.evalComplex (fun x ↦ fourierBasis k x * starRingEnd ℂ (fourierBasis k' x)) =
          if k = k' then 1 else 0 := by
  classical
  refine ⟨fun hrec k hk k' hk' ↦ (hrec _ (inFourierTruncated_fourierBasis hk) k' hk').trans
      (fourierCoeff_fourierBasis k k'), fun hortho f hf k hk ↦ ?_⟩
  rw [Q.evalComplex_eq_sum_mul Λ (fourierCoeff f)
    (fun h x ↦ fourierBasis h x * starRingEnd ℂ (fourierBasis k x))
    (fun i ↦ by rw [hf.eq_sum_fourierCoeff (hnodes i), Finset.sum_mul]; exact
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _),
    Finset.sum_eq_single k (fun h hh hne ↦ by rw [hortho h hh k hk]; simp [hne])
      (fun habs ↦ absurd hk habs), hortho k hk k hk]; simp

/-- Matrix characterization `Q(\alpha_k \beta_{k'}) = c_k \delta_{k,k'}` iff
`\Phi_\alpha^\top W \Phi_\beta = \mathrm{diag}(c_k)_{k \in \Lambda}`. -/
theorem cubature_biorthonormal_iff_matrix_eq_diagonal {ι : Type*} [DecidableEq ι] {d m : ℕ}
    (Q : CubatureRule d m) (Λ : Finset ι) (α β : ι → (Fin d → ℝ) → ℝ) (c : ι → ℝ) :
    (∀ k ∈ Λ, ∀ k' ∈ Λ, Q.eval (fun x ↦ α k x * β k' x) = if k = k' then c k else 0) ↔
      (Q.measurementMatrix Λ α)ᵀ * Q.weightMatrix * Q.measurementMatrix Λ β =
        Matrix.diagonal (fun k : Λ ↦ c k.1) := by
  have hentry : ∀ k k' : Λ,
      ((Q.measurementMatrix Λ α)ᵀ * Q.weightMatrix * Q.measurementMatrix Λ β) k k' =
        Q.eval (fun x ↦ α k.1 x * β k'.1 x) := fun k k' ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, CubatureRule.measurementMatrix_apply,
      CubatureRule.weightMatrix, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, CubatureRule.eval]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← Matrix.ext_iff]
  refine ⟨fun hbi k k' ↦ ?_, fun hmat k hk k' hk' ↦ ?_⟩
  · rw [hentry k k', hbi k.1 k.2 k'.1 k'.2, Matrix.diagonal_apply]
    by_cases hkk' : k = k'
    · subst hkk'; simp
    · simp [hkk', show k.1 ≠ k'.1 from fun heq ↦ hkk' (Subtype.ext heq)]
  · have hkk' := hmat ⟨k, hk⟩ ⟨k', hk'⟩; rw [hentry, Matrix.diagonal_apply] at hkk'
    by_cases heq : k = k'
    · subst heq; simpa using hkk'
    · simpa [heq, show (⟨k, hk⟩ : Λ) ≠ ⟨k', hk'⟩ from fun h ↦ heq (congr_arg Subtype.val h)]
        using hkk'

/-- Measurement-matrix rank lower bound: if `\Phi_\alpha^\top W \Phi_\beta =
\mathrm{diag}(c_k)_{k \in \Lambda}` with `c_k \neq 0` on `\Lambda`, then `\#\Lambda \le m`. -/
theorem card_le_of_matrix_eq_diagonal {ι : Type*} [DecidableEq ι] {d m : ℕ}
    (Q : CubatureRule d m) (Λ : Finset ι) (α β : ι → (Fin d → ℝ) → ℝ)
    (c : ι → ℝ) (hc : ∀ k ∈ Λ, c k ≠ 0)
    (hmat : (Q.measurementMatrix Λ α)ᵀ * Q.weightMatrix * Q.measurementMatrix Λ β =
      Matrix.diagonal (fun k : Λ ↦ c k.1)) : Λ.card ≤ m := by
  let Dinv : Matrix Λ Λ ℝ := Matrix.diagonal fun k : Λ ↦ (c k.1)⁻¹
  have hD : Dinv * Matrix.diagonal (fun k : Λ ↦ c k.1) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, show (fun k : Λ ↦ (c k.1)⁻¹ * c k.1) = fun _ ↦ (1 : ℝ) from
      funext fun k ↦ inv_mul_cancel₀ (hc k.1 k.2), Matrix.diagonal_one]
  have hinj : Function.Injective (Matrix.mulVecLin (Q.weightMatrix * Q.measurementMatrix Λ β)) :=
    Function.LeftInverse.injective (g := Matrix.mulVecLin (Dinv * (Q.measurementMatrix Λ α)ᵀ))
      fun v ↦ by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
        rw [show Dinv * (Q.measurementMatrix Λ α)ᵀ * (Q.weightMatrix * Q.measurementMatrix Λ β) =
            Dinv * ((Q.measurementMatrix Λ α)ᵀ * Q.weightMatrix * Q.measurementMatrix Λ β) by
          simp only [Matrix.mul_assoc], hmat, hD, Matrix.one_mulVec]
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Any `m`-point cubature rule satisfying `Q(\alpha_k \beta_{k'}) = c_k \delta_{k,k'}` on
`\Lambda` with `c_k \neq 0` satisfies `\#\Lambda \le m`. -/
theorem card_le_of_cubature_biorthonormal {ι : Type*} [DecidableEq ι] {d m : ℕ}
    (Q : CubatureRule d m) (Λ : Finset ι) (α β : ι → (Fin d → ℝ) → ℝ)
    (c : ι → ℝ) (hc : ∀ k ∈ Λ, c k ≠ 0)
    (hbi : ∀ k ∈ Λ, ∀ k' ∈ Λ, Q.eval (fun x ↦ α k x * β k' x) = if k = k' then c k else 0) :
    Λ.card ≤ m :=
  card_le_of_matrix_eq_diagonal Q Λ α β c hc
    ((cubature_biorthonormal_iff_matrix_eq_diagonal Q Λ α β c).mp hbi)

end Papers.arxiv_2406_10145
