module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Golsa Ghiaasi, Bruno
   Clerckx, "Localized and Distributed Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Lossy Interconnections: Modeling and Optimization", arXiv:2402.05881 (v2),
   https://arxiv.org/abs/2402.05881v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_05881.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Rayleigh Fading Scaling Laws for Localized and Distributed BD-RIS

This module formalizes the probabilistic Rayleigh-fading scaling laws from Section III of
Nerini, Ghiaasi, and Clerckx (`arXiv:2402.05881v2`) under
standard Lean axioms.

The RIS-to-receiver and transmitter-to-RIS channel vectors $\mathbf{h}_R, \mathbf{h}_T$ are
modeled as independent centered proper complex Gaussian random vectors
$\mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}_i))$ via
`TauCeti.Probability.properComplexGaussianMeasure` and the product measure on
`(Fin N → ℂ) × (Fin N → ℂ)`. Using the chi distribution with two degrees of freedom
(`TauCeti.Probability.chiMeasure`) and Gaussian coordinate independence, we derive the exact
first and second modulus moments and the closed-form expected received power scaling laws for
localized and distributed single-connected and fully-connected BD-RIS.

## Main declarations and source correspondence

- `diagOfReal_posSemidef`, `rayleighChannelMeasure`,
  `map_diagSqrt_properComplexGaussianMeasure_one`: diagonal PSD covariance, centered Rayleigh
  channel law $\mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}))$, and pushforward from
  i.i.d. $\mathcal{CN}(\mathbf{0}, \mathbf{I})$ fading.
- `integral_norm_properComplexGaussian`, `integral_norm_sq_properComplexGaussian`: $\chi(2)$
  coordinate moments $\mathbb{E}[|z_i|] = \frac{\sqrt{\pi}}{2}\sqrt{C_{ii}}$ and
  $\mathbb{E}[|z_i|^2] = C_{ii}$.
- `indepFun_norm_eval_rayleighChannelMeasure`, `integral_norm_mul_norm_rayleighChannelMeasure`:
  coordinate modulus independence for $n \neq m$ under diagonal covariance.
- `expected_disSC_power` (`\eqref{eq:P-Dis-SC}`), `expected_disFC_power` (`\eqref{eq:P-Dis-FC}`),
  `expected_locSC_power` (`\eqref{eq:P-Loc-SC}`), `expected_locFC_power` (`\eqref{eq:P-Loc-FC}`):
  expected received power scaling laws.
- `expected_disSC_sisoReceivedPower`, `expected_locSC_sisoReceivedPower`,
  `exists_symm_unitary_expected_disFC_sisoReceivedPower`,
  `exists_symm_unitary_expected_locFC_sisoReceivedPower`: bridge to `sisoReceivedPower`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_05881

open Complex Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder

/-! ### Rayleigh Channel Law and Diagonal Covariance -/

/-- A diagonal complex matrix with nonnegative real diagonal entries is positive semidefinite. -/
theorem diagOfReal_posSemidef {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ n, 0 ≤ ρ n) :
    (Matrix.diagonal fun n ↦ (ρ n : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun n ↦ RCLike.nonneg_iff.mpr ⟨hρ n, rfl⟩

/-- Centered Rayleigh-fading channel distribution
$\mathbf{h} \sim \mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}))$ on $\mathbb{C}^N$
with per-element path gains $\boldsymbol{\rho}$. -/
@[expose] def rayleighChannelMeasure {N : ℕ} (ρ : Fin N → ℝ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure 0 (Matrix.diagonal fun n ↦ (ρ n : ℂ))

theorem rayleighChannelMeasure_def {N : ℕ} (ρ : Fin N → ℝ) :
    rayleighChannelMeasure ρ =
      properComplexGaussianMeasure 0 (Matrix.diagonal fun n ↦ (ρ n : ℂ)) :=
  rfl

/-- `rayleighChannelMeasure ρ` is a probability measure for every path-gain vector `ρ`. -/
instance isProbabilityMeasure_rayleighChannelMeasure {N : ℕ} (ρ : Fin N → ℝ) :
    IsProbabilityMeasure (rayleighChannelMeasure ρ) :=
  inferInstanceAs
    (IsProbabilityMeasure (properComplexGaussianMeasure 0 (Matrix.diagonal fun n ↦ (ρ n : ℂ))))

/-- Scaling i.i.d. standard complex Gaussian fading $\widetilde{\mathbf{h}} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I})$ by $\mathrm{diag}(\sqrt{\boldsymbol{\rho}})$ recovers
`rayleighChannelMeasure ρ`. -/
theorem map_diagSqrt_properComplexGaussianMeasure_one {N : ℕ} {ρ : Fin N → ℝ}
    (hρ : ∀ n, 0 ≤ ρ n) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun h n ↦ (Real.sqrt (ρ n) : ℂ) * h n) =
      rayleighChannelMeasure ρ := by
  let L : Matrix (Fin N) (Fin N) ℂ := diagonal fun n ↦ (Real.sqrt (ρ n) : ℂ)
  have hfn :
      (fun h : Fin N → ℂ ↦ fun n ↦ (Real.sqrt (ρ n) : ℂ) * h n) = fun h ↦ L *ᵥ h + 0 := by
    funext h
    ext n
    simp [L, Matrix.mulVec_diagonal]
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      Matrix.diagonal fun n ↦ (ρ n : ℂ) := by
    rw [Matrix.mul_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext n
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ n)]
  rw [hfn, map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
    Matrix.mulVec_zero, add_zero, hcov, rayleighChannelMeasure_def]

/-! ### Chi(2) Coordinate Moments and Integrability -/

/-- Every coordinate modulus `‖z i‖` is integrable under a proper complex Gaussian law. -/
theorem integrable_norm_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) :
    Integrable (fun z ↦ ‖z i‖) (properComplexGaussianMeasure m C) :=
  ((memLp_apply_properComplexGaussianMeasure m C i 1 (by simp)).norm).integrable le_rfl

/-- Every pairwise product of coordinate moduli `‖z i‖ * ‖z j‖` is integrable under a proper
complex Gaussian law. -/
theorem integrable_norm_mul_norm_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ ‖z i‖ * ‖z j‖) (properComplexGaussianMeasure m C) :=
  ((memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).norm).integrable_mul
    ((memLp_apply_properComplexGaussianMeasure m C j 2 (by simp)).norm)

/-- The squared modulus of each coordinate is integrable under `rayleighChannelMeasure ρ`. -/
theorem integrable_norm_sq_rayleighChannelMeasure {N : ℕ} (ρ : Fin N → ℝ) (n : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2) (rayleighChannelMeasure ρ) := by
  rw [rayleighChannelMeasure_def]
  simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
    (Matrix.diagonal fun k ↦ (ρ k : ℂ)) n

/-- First moment of the modulus of a centered proper complex Gaussian coordinate with positive
variance, computed via the chi distribution with two degrees of freedom. -/
theorem integral_norm_properComplexGaussian_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) (hi : 0 < (C i i).re) :
    ∫ z, ‖z i‖ ∂properComplexGaussianMeasure 0 C =
      (Real.sqrt Real.pi / 2) * Real.sqrt (C i i).re := by
  have hmap := map_norm_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) hC i hi
  have hsub : (fun z : ι → ℂ ↦ ‖z i‖) = fun z ↦ ‖z i - (0 : ι → ℂ) i‖ := by funext z; simp
  have hint :
      ∫ z, ‖z i‖ ∂properComplexGaussianMeasure 0 C =
        ∫ x, x ∂chiMeasure 2 (Real.sqrt ((C i i).re / 2)) := by
    rw [hsub, ← hmap]
    exact (integral_map
      (f := id) (φ := fun z : ι → ℂ ↦ ‖z i - (0 : ι → ℂ) i‖)
      ((continuous_norm.comp ((continuous_apply i).sub continuous_const)).measurable.aemeasurable)
      continuous_id.aestronglyMeasurable).symm
  rw [hint, integral_id_chiMeasure (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
    show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one]
  rw [show Real.sqrt ((C i i).re / 2) * Real.sqrt 2 * ((1 / 2 : ℝ) * Real.sqrt Real.pi) =
      (Real.sqrt Real.pi / 2) * (Real.sqrt ((C i i).re / 2) * Real.sqrt 2) by ring,
    ← Real.sqrt_mul (by positivity), show (C i i).re / 2 * 2 = (C i i).re by ring]

/-- First moment of the modulus of a centered proper complex Gaussian coordinate, including zero
coordinate variance: $\mathbb{E}[|z_i|] = \frac{\sqrt{\pi}}{2} \sqrt{C_{ii}}$. -/
theorem integral_norm_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i‖ ∂properComplexGaussianMeasure 0 C =
      (Real.sqrt Real.pi / 2) * Real.sqrt (C i i).re := by
  have hdiag : 0 ≤ (C i i).re := (RCLike.nonneg_iff.mp hC.diag_nonneg).1
  rcases hdiag.eq_or_lt' with h0 | hi
  · have hsq_int := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) C i
    have hsq_zero : ∫ z, ‖z i - (0 : ι → ℂ) i‖ ^ 2 ∂properComplexGaussianMeasure 0 C = 0 := by
      rw [integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC i, h0]
    have hae_sq : ∀ᵐ z ∂properComplexGaussianMeasure 0 C, ‖z i - (0 : ι → ℂ) i‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hsq_int).1 hsq_zero
    have hae : ∀ᵐ z ∂properComplexGaussianMeasure 0 C, ‖z i‖ = 0 := by
      filter_upwards [hae_sq] with z hz
      simpa using sq_eq_zero_iff.1 hz
    rw [integral_congr_ae hae, integral_zero, h0, Real.sqrt_zero, mul_zero]
  · exact integral_norm_properComplexGaussian_pos hC i hi

/-- Second moment of the modulus of a centered proper complex Gaussian coordinate:
$\mathbb{E}[|z_i|^2] = C_{ii}$. -/
theorem integral_norm_sq_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure 0 C = (C i i).re := by
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) hC i

/-- First modulus moment of coordinate `n` under `rayleighChannelMeasure ρ`. -/
theorem integral_norm_rayleighChannelMeasure {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (n : Fin N) :
    ∫ z, ‖z n‖ ∂rayleighChannelMeasure ρ = (Real.sqrt Real.pi / 2) * Real.sqrt (ρ n) := by
  simpa [rayleighChannelMeasure_def] using
    integral_norm_properComplexGaussian (diagOfReal_posSemidef hρ) n

/-- Second modulus moment of coordinate `n` under `rayleighChannelMeasure ρ`. -/
theorem integral_norm_sq_rayleighChannelMeasure {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (n : Fin N) :
    ∫ z, ‖z n‖ ^ 2 ∂rayleighChannelMeasure ρ = ρ n := by
  simpa [rayleighChannelMeasure_def] using
    integral_norm_sq_properComplexGaussian (diagOfReal_posSemidef hρ) n

/-! ### Independence of Distinct Coordinates under Diagonal Covariance -/

private def coordSelectMatrix (N : ℕ) (k : Fin N) : Matrix (Fin 2) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun i s ↦
    if i = 0 then (if s = Sum.inl k then 1 else 0)
    else (if s = Sum.inr k then 1 else 0)

private lemma coordSelectMatrix_norm_toEuclideanLin {N : ℕ} (k : Fin N) (z : Fin N → ℂ) :
    ‖(coordSelectMatrix N k).toEuclideanLin (complexToRealEuclidean (Fin N) z)‖ = ‖z k‖ := by
  have hcoord (i : Fin 2) :
      ((coordSelectMatrix N k).toEuclideanLin (complexToRealEuclidean (Fin N) z)) i =
        ((coordSelectMatrix N k).mulVec (complexToRealEuclidean (Fin N) z).ofLp) i :=
    congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (coordSelectMatrix N k)
      (complexToRealEuclidean (Fin N) z)) i
  have h0 : ((coordSelectMatrix N k).toEuclideanLin (complexToRealEuclidean (Fin N) z)) 0 =
      (z k).re := by
    rw [hcoord 0]
    simp [coordSelectMatrix, Matrix.mulVec, dotProduct, complexToRealEuclidean_apply]
  have h1 : ((coordSelectMatrix N k).toEuclideanLin (complexToRealEuclidean (Fin N) z)) 1 =
      (z k).im := by
    rw [hcoord 1]
    simp [coordSelectMatrix, Matrix.mulVec, dotProduct, complexToRealEuclidean_apply]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Complex.norm_eq_sqrt_sq_add_sq]

private lemma coordSelectMatrix_cross_eq_zero {N : ℕ} (ρ : Fin N → ℝ) {n m : Fin N}
    (hne : n ≠ m) :
    coordSelectMatrix N n *
        complexGaussianRealCovariance (Matrix.diagonal fun k ↦ (ρ k : ℂ)) *
        (coordSelectMatrix N m)ᵀ = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [coordSelectMatrix, hne]

/-- Distinct coordinates `n ≠ m` of `rayleighChannelMeasure ρ` have independent moduli `‖z n‖`
and `‖z m‖`. -/
theorem indepFun_norm_eval_rayleighChannelMeasure {N : ℕ} {ρ : Fin N → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) {n m : Fin N} (hne : n ≠ m) :
    IndepFun (fun z : Fin N → ℂ ↦ ‖z n‖) (fun z : Fin N → ℂ ↦ ‖z m‖)
      (rayleighChannelMeasure ρ) := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k ↦ (ρ k : ℂ)
  have hS : (complexGaussianRealCovariance D).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff D).2 (diagOfReal_posSemidef hρ)
  have hX : HasLaw (fun z : Fin N → ℂ ↦ complexToRealEuclidean (Fin N) z)
      (multivariateGaussian (complexToRealEuclidean (Fin N) 0)
        (complexGaussianRealCovariance D))
      (rayleighChannelMeasure ρ) :=
    HasLaw.mk (complexToRealEuclidean (Fin N)).continuous.measurable.aemeasurable
      (map_complexToRealEuclidean_properComplexGaussianMeasure 0 D)
  have hind :=
    (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hX
      (coordSelectMatrix N n) (coordSelectMatrix N m)).2
      (coordSelectMatrix_cross_eq_zero ρ hne)
  simpa only [Function.comp_def, coordSelectMatrix_norm_toEuclideanLin] using
    hind.comp continuous_norm.measurable continuous_norm.measurable

/-- Expectation of the product of distinct coordinate moduli `‖z n‖ * ‖z m‖` ($n \neq m$) under
`rayleighChannelMeasure ρ`. -/
theorem integral_norm_mul_norm_rayleighChannelMeasure {N : ℕ} {ρ : Fin N → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) {n m : Fin N} (hne : n ≠ m) :
    ∫ z, ‖z n‖ * ‖z m‖ ∂rayleighChannelMeasure ρ =
      (Real.pi / 4) * Real.sqrt (ρ n) * Real.sqrt (ρ m) := by
  have hind := indepFun_norm_eval_rayleighChannelMeasure hρ hne
  have hm :
      ∫ z, ‖z n‖ * ‖z m‖ ∂rayleighChannelMeasure ρ =
        (∫ z, ‖z n‖ ∂rayleighChannelMeasure ρ) * (∫ z, ‖z m‖ ∂rayleighChannelMeasure ρ) :=
    hind.integral_fun_mul_eq_mul_integral
      (continuous_norm.comp (continuous_apply n)).aestronglyMeasurable
      (continuous_norm.comp (continuous_apply m)).aestronglyMeasurable
  rw [hm, integral_norm_rayleighChannelMeasure hρ n, integral_norm_rayleighChannelMeasure hρ m]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc
    (Real.sqrt Real.pi / 2 * Real.sqrt (ρ n)) * (Real.sqrt Real.pi / 2 * Real.sqrt (ρ m))
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 * Real.sqrt (ρ n) * Real.sqrt (ρ m) := by
          ring
    _ = Real.pi / 4 * Real.sqrt (ρ n) * Real.sqrt (ρ m) := by rw [hpi]

/-! ### Expected Received Signal Power Scaling Laws (Section III) -/

/-- General closed-form expectation of the single-connected coherent-combining power
$\left(\sum_{n=1}^N |[\mathbf{h}_R]_n||[\mathbf{h}_T]_n|\right)^2$ for independent centered
Rayleigh channels $\mathbf{h}_R \sim \mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}_R))$
and $\mathbf{h}_T \sim \mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}_T))$. -/
theorem expected_singleConnected_power_of_gains {N : ℕ} {ρ_R ρ_T : Fin N → ℝ}
    (hρR : ∀ n, 0 ≤ ρ_R n) (hρT : ∀ n, 0 ≤ ρ_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure ρ_R).prod (rayleighChannelMeasure ρ_T)) =
      (∑ n : Fin N, ρ_R n * ρ_T n) +
        (Real.pi ^ 2 / 16) * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          Real.sqrt (ρ_R n * ρ_T n * ρ_R m * ρ_T m) := by
  let μR := rayleighChannelMeasure ρ_R
  let μT := rayleighChannelMeasure ρ_T
  have hexpand (p : (Fin N → ℂ) × (Fin N → ℂ)) :
      (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2 =
        ∑ n : Fin N, ∑ m : Fin N, (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hint_prod (n m : Fin N) :
      Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖)) (μR.prod μT) :=
    (integrable_norm_mul_norm_eval_properComplexGaussianMeasure 0 _ n m).mul_prod
      (integrable_norm_mul_norm_eval_properComplexGaussianMeasure 0 _ n m)
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ hint_prod n m]
  have hinner (n : Fin N) :
      (∫ p : (Fin N → ℂ) × (Fin N → ℂ),
          ∑ m : Fin N, (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖) ∂(μR.prod μT)) =
        ρ_R n * ρ_T n +
          (Real.pi ^ 2 / 16) * ∑ m ∈ Finset.univ.erase n,
            Real.sqrt (ρ_R n * ρ_T n * ρ_R m * ρ_T m) := by
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_prod n m]
    have hterm (m : Fin N) :
        (∫ p : (Fin N → ℂ) × (Fin N → ℂ),
            (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖) ∂(μR.prod μT)) =
          (∫ z, ‖z n‖ * ‖z m‖ ∂μR) * (∫ z, ‖z n‖ * ‖z m‖ ∂μT) :=
      integral_prod_mul (μ := μR) (ν := μT)
        (fun z : Fin N → ℂ ↦ ‖z n‖ * ‖z m‖) (fun z : Fin N → ℂ ↦ ‖z n‖ * ‖z m‖)
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    have hdiag : (∫ z, ‖z n‖ * ‖z n‖ ∂μR) * (∫ z, ‖z n‖ * ‖z n‖ ∂μT) = ρ_R n * ρ_T n := by
      simp_rw [← sq]
      rw [integral_norm_sq_rayleighChannelMeasure hρR n,
        integral_norm_sq_rayleighChannelMeasure hρT n]
    have hoff :
        ∑ m ∈ Finset.univ.erase n,
            (∫ z, ‖z n‖ * ‖z m‖ ∂μR) * (∫ z, ‖z n‖ * ‖z m‖ ∂μT) =
          (Real.pi ^ 2 / 16) * ∑ m ∈ Finset.univ.erase n,
            Real.sqrt (ρ_R n * ρ_T n * ρ_R m * ρ_T m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : n ≠ m := (Finset.mem_erase.mp hm).1.symm
      rw [integral_norm_mul_norm_rayleighChannelMeasure hρR hne,
        integral_norm_mul_norm_rayleighChannelMeasure hρT hne]
      rw [show (Real.pi / 4 * Real.sqrt (ρ_R n) * Real.sqrt (ρ_R m)) *
            (Real.pi / 4 * Real.sqrt (ρ_T n) * Real.sqrt (ρ_T m)) =
          (Real.pi ^ 2 / 16) * ((Real.sqrt (ρ_R n) * Real.sqrt (ρ_T n)) *
            (Real.sqrt (ρ_R m) * Real.sqrt (ρ_T m))) by ring,
        ← Real.sqrt_mul (hρR n), ← Real.sqrt_mul (hρR m),
        ← Real.sqrt_mul (mul_nonneg (hρR n) (hρT n)), mul_assoc (ρ_R n * ρ_T n)]
    rw [hdiag, hoff]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.mul_sum]

/-- General closed-form expectation of the fully-connected BD-RIS received power
$\|\mathbf{h}_R\|_2^2 \|\mathbf{h}_T\|_2^2$ for independent centered Rayleigh channels
$\mathbf{h}_R \sim \mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}_R))$ and
$\mathbf{h}_T \sim \mathcal{CN}(\mathbf{0}, \mathrm{diag}(\boldsymbol{\rho}_T))$. -/
theorem expected_fullyConnected_power_of_gains {N : ℕ} {ρ_R ρ_T : Fin N → ℝ}
    (hρR : ∀ n, 0 ≤ ρ_R n) (hρT : ∀ n, 0 ≤ ρ_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure ρ_R).prod (rayleighChannelMeasure ρ_T)) =
      (∑ n : Fin N, ρ_R n) * (∑ n : Fin N, ρ_T n) := by
  rw [integral_prod_mul (μ := rayleighChannelMeasure ρ_R) (ν := rayleighChannelMeasure ρ_T)
    (fun z : Fin N → ℂ ↦ ∑ n : Fin N, ‖z n‖ ^ 2)
    (fun z : Fin N → ℂ ↦ ∑ n : Fin N, ‖z n‖ ^ 2),
    integral_finsetSum Finset.univ fun n _ ↦ integrable_norm_sq_rayleighChannelMeasure ρ_R n,
    integral_finsetSum Finset.univ fun n _ ↦ integrable_norm_sq_rayleighChannelMeasure ρ_T n]
  simp_rw [integral_norm_sq_rayleighChannelMeasure hρR,
    integral_norm_sq_rayleighChannelMeasure hρT]

/-- Distributed single-connected RIS expected received power scaling law:
$$\mathrm{E}[P_R^{\mathrm{Dis\text{-}SC}}] = C_0^2\left(\sum_{n=1}^N
([\mathbf{d}_R]_n[\mathbf{d}_T]_n)^{-a} + \frac{\pi^2}{16}\sum_{n \neq m}
([\mathbf{d}_R]_n[\mathbf{d}_T]_n[\mathbf{d}_R]_m[\mathbf{d}_T]_m)^{-a/2}\right).$$ -/
theorem expected_disSC_power {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
      C₀ ^ 2 *
        ((∑ n : Fin N, (d_R n * d_T n) ^ (-a)) +
          (Real.pi ^ 2 / 16) * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
            (d_R n * d_T n * d_R m * d_T m) ^ (-a / 2)) := by
  have hρR : ∀ n, 0 ≤ C₀ * d_R n ^ (-a) := fun n ↦ mul_nonneg hC₀ (Real.rpow_nonneg (hdR n) _)
  have hρT : ∀ n, 0 ≤ C₀ * d_T n ^ (-a) := fun n ↦ mul_nonneg hC₀ (Real.rpow_nonneg (hdT n) _)
  rw [expected_singleConnected_power_of_gains hρR hρT]
  have hdiag (n : Fin N) :
      (C₀ * d_R n ^ (-a)) * (C₀ * d_T n ^ (-a)) = C₀ ^ 2 * (d_R n * d_T n) ^ (-a) := by
    rw [Real.mul_rpow (hdR n) (hdT n)]; ring
  have hoff (n m : Fin N) :
      Real.sqrt ((C₀ * d_R n ^ (-a)) * (C₀ * d_T n ^ (-a)) *
          (C₀ * d_R m ^ (-a)) * (C₀ * d_T m ^ (-a))) =
        C₀ ^ 2 * (d_R n * d_T n * d_R m * d_T m) ^ (-a / 2) := by
    have hprod_nonneg : 0 ≤ d_R n * d_T n * d_R m * d_T m :=
      mul_nonneg (mul_nonneg (mul_nonneg (hdR n) (hdT n)) (hdR m)) (hdT m)
    have hmul :
        (C₀ * d_R n ^ (-a)) * (C₀ * d_T n ^ (-a)) *
            (C₀ * d_R m ^ (-a)) * (C₀ * d_T m ^ (-a)) =
          (C₀ ^ 2) ^ 2 * (d_R n * d_T n * d_R m * d_T m) ^ (-a) := by
      rw [show (C₀ * d_R n ^ (-a)) * (C₀ * d_T n ^ (-a)) *
            (C₀ * d_R m ^ (-a)) * (C₀ * d_T m ^ (-a)) =
          (C₀ ^ 2) ^ 2 * ((d_R n ^ (-a) * d_T n ^ (-a)) *
            (d_R m ^ (-a) * d_T m ^ (-a))) by ring,
        ← Real.mul_rpow (hdR n) (hdT n), ← Real.mul_rpow (hdR m) (hdT m),
        ← Real.mul_rpow (mul_nonneg (hdR n) (hdT n)) (mul_nonneg (hdR m) (hdT m)),
        mul_assoc (d_R n * d_T n)]
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg C₀), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hprod_nonneg]
    congr 2; ring
  simp_rw [hoff, hdiag, ← Finset.mul_sum]
  ring

/-- Distributed fully-connected RIS expected received power scaling law:
$$\mathrm{E}[P_R^{\mathrm{Dis\text{-}FC}}] =
C_0^2 \left(\sum_{n=1}^N [\mathbf{d}_R]_n^{-a}\right)
\left(\sum_{n=1}^N [\mathbf{d}_T]_n^{-a}\right).$$ -/
theorem expected_disFC_power {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
      C₀ ^ 2 * (∑ n : Fin N, d_R n ^ (-a)) * (∑ n : Fin N, d_T n ^ (-a)) := by
  have hρR : ∀ n, 0 ≤ C₀ * d_R n ^ (-a) := fun n ↦ mul_nonneg hC₀ (Real.rpow_nonneg (hdR n) _)
  have hρT : ∀ n, 0 ≤ C₀ * d_T n ^ (-a) := fun n ↦ mul_nonneg hC₀ (Real.rpow_nonneg (hdT n) _)
  rw [expected_fullyConnected_power_of_gains hρR hρT, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Localized single-connected RIS expected received power scaling law:
$$\mathrm{E}[P_R^{\mathrm{Loc\text{-}SC}}] =
\left(N + \frac{\pi^2}{16} N(N - 1)\right) C_0^2 d_R^{-a} d_T^{-a}.$$ -/
theorem expected_locSC_power {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
      ((N : ℝ) + (Real.pi ^ 2 / 16) * (N : ℝ) * ((N : ℝ) - 1)) *
        C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) := by
  rw [expected_disSC_power hC₀ (fun _ ↦ hdR) (fun _ ↦ hdT)]
  have hrpow_diag : (d_R * d_T) ^ (-a) = d_R ^ (-a) * d_T ^ (-a) := Real.mul_rpow hdR hdT
  have hrpow_off : (d_R * d_T * d_R * d_T) ^ (-a / 2) = d_R ^ (-a) * d_T ^ (-a) := by
    have hsq : d_R * d_T * d_R * d_T = (d_R * d_T) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hsq, ← Real.rpow_mul (mul_nonneg hdR hdT), show (2 : ℝ) * (-a / 2) = -a by ring,
      hrpow_diag]
  have hsum_off :
      ∑ n : Fin N, ∑ _m ∈ Finset.univ.erase n, (d_R * d_T * d_R * d_T) ^ (-a / 2) =
        (N : ℝ) * ((N : ℝ) - 1) * (d_R ^ (-a) * d_T ^ (-a)) := by
    simp_rw [hrpow_off, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun n (_ : n ∈ Finset.univ) ↦ by
      rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) n.isLt)),
        Nat.cast_one]]
    simp [mul_assoc]
  rw [show ∑ _n : Fin N, (d_R * d_T) ^ (-a) = (N : ℝ) * (d_R ^ (-a) * d_T ^ (-a)) by
    simp [hrpow_diag], hsum_off]
  ring

/-- Localized fully-connected RIS expected received power scaling law:
$$\mathrm{E}[P_R^{\mathrm{Loc\text{-}FC}}] = N^2 C_0^2 d_R^{-a} d_T^{-a}.$$ -/
theorem expected_locFC_power {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
      (N : ℝ) ^ 2 * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) := by
  rw [expected_disFC_power hC₀ (fun _ ↦ hdR) (fun _ ↦ hdT)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Connection to SISO Optimal Received Signal Power (`SystemModel.lean`) -/

/-- Optimal coherent-combining phase shifts $\theta_n = -(\arg([\mathbf{h}_R]_n) +
\arg([\mathbf{h}_T]_n))$ for a single-connected RIS. -/
@[expose] def singleConnectedOptimalPhase {N : ℕ} (h_R h_T : Fin N → ℂ) : Fin N → ℝ :=
  fun n ↦ -(Complex.arg (h_R n) + Complex.arg (h_T n))

theorem singleConnectedOptimalPhase_def {N : ℕ} (h_R h_T : Fin N → ℂ) :
    singleConnectedOptimalPhase h_R h_T =
      fun n ↦ -(Complex.arg (h_R n) + Complex.arg (h_T n)) :=
  rfl

/-- Exact achieved SISO received signal power under `singleConnectedOptimalPhase`. -/
theorem sisoReceivedPower_singleConnectedOptimalPhase {N : ℕ} (h_R h_T : Fin N → ℂ) :
    sisoReceivedPower h_R (singleConnectedMatrix (singleConnectedOptimalPhase h_R h_T)) h_T =
      (∑ n : Fin N, ‖h_R n‖ * ‖h_T n‖) ^ 2 := by
  rw [sisoReceivedPower_singleConnected]
  have hterm (n : Fin N) :
      h_R n * Complex.exp ((singleConnectedOptimalPhase h_R h_T n : ℂ) * I) * h_T n =
        ((‖h_R n‖ * ‖h_T n‖ : ℝ) : ℂ) := by
    conv_lhs =>
      rw [← Complex.norm_mul_exp_arg_mul_I (h_R n), ← Complex.norm_mul_exp_arg_mul_I (h_T n)]
    rw [show (↑‖h_R n‖ * Complex.exp (↑(Complex.arg (h_R n)) * I)) *
          Complex.exp ((singleConnectedOptimalPhase h_R h_T n : ℂ) * I) *
          (↑‖h_T n‖ * Complex.exp (↑(Complex.arg (h_T n)) * I)) =
        ↑(‖h_R n‖ * ‖h_T n‖) * (Complex.exp (↑(Complex.arg (h_R n)) * I) *
          Complex.exp ((singleConnectedOptimalPhase h_R h_T n : ℂ) * I) *
          Complex.exp (↑(Complex.arg (h_T n)) * I)) by push_cast; ring,
      ← Complex.exp_add, ← Complex.exp_add, singleConnectedOptimalPhase_def,
      show (↑(Complex.arg (h_R n)) * I + ↑(-(Complex.arg (h_R n) + Complex.arg (h_T n))) * I +
        ↑(Complex.arg (h_T n)) * I : ℂ) = 0 by push_cast; ring, Complex.exp_zero, mul_one]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_of_nonneg
    (Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Expected optimal SISO received signal power of a distributed single-connected RIS
in terms of `sisoReceivedPower` and `singleConnectedMatrix`. -/
theorem expected_disSC_sisoReceivedPower {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        sisoReceivedPower p.1 (singleConnectedMatrix (singleConnectedOptimalPhase p.1 p.2)) p.2
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
      C₀ ^ 2 *
        ((∑ n : Fin N, (d_R n * d_T n) ^ (-a)) +
          (Real.pi ^ 2 / 16) * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
            (d_R n * d_T n * d_R m * d_T m) ^ (-a / 2)) := by
  simp_rw [sisoReceivedPower_singleConnectedOptimalPhase]
  exact expected_disSC_power hC₀ hdR hdT

/-- Expected optimal SISO received signal power of a localized single-connected RIS
in terms of `sisoReceivedPower` and `singleConnectedMatrix`. -/
theorem expected_locSC_sisoReceivedPower {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        sisoReceivedPower p.1 (singleConnectedMatrix (singleConnectedOptimalPhase p.1 p.2)) p.2
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
      ((N : ℝ) + (Real.pi ^ 2 / 16) * (N : ℝ) * ((N : ℝ) - 1)) *
        C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) := by
  simp_rw [sisoReceivedPower_singleConnectedOptimalPhase]
  exact expected_locSC_power hC₀ hdR hdT

/-- Existence of a symmetric unitary BD-RIS scattering-matrix field achieving the distributed
fully-connected Rayleigh scaling law. -/
theorem exists_symm_unitary_expected_disFC_sisoReceivedPower {N : ℕ} [NeZero N] {C₀ a : ℝ}
    (hC₀ : 0 ≤ C₀) {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∃ Θ : (Fin N → ℂ) → (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ,
      (∀ h_R h_T, (Θ h_R h_T).IsSymm ∧ Θ h_R h_T ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∫ p : (Fin N → ℂ) × (Fin N → ℂ), sisoReceivedPower p.1 (Θ p.1 p.2) p.2
          ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
            (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
        C₀ ^ 2 * (∑ n : Fin N, d_R n ^ (-a)) * (∑ n : Fin N, d_T n ^ (-a)) := by
  choose Θ hsymm hunit heq using exists_symm_unitary_sisoReceivedPower_eq (N := N)
  refine ⟨Θ, fun h_R h_T ↦ ⟨hsymm h_R h_T, hunit h_R h_T⟩, ?_⟩
  simp_rw [heq]
  exact expected_disFC_power hC₀ hdR hdT

/-- Existence of a symmetric unitary BD-RIS scattering-matrix field achieving the localized
fully-connected Rayleigh scaling law. -/
theorem exists_symm_unitary_expected_locFC_sisoReceivedPower {N : ℕ} [NeZero N]
    {C₀ d_R d_T a : ℝ} (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∃ Θ : (Fin N → ℂ) → (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ,
      (∀ h_R h_T, (Θ h_R h_T).IsSymm ∧ Θ h_R h_T ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∫ p : (Fin N → ℂ) × (Fin N → ℂ), sisoReceivedPower p.1 (Θ p.1 p.2) p.2
          ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
            (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
        (N : ℝ) ^ 2 * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) := by
  choose Θ hsymm hunit heq using exists_symm_unitary_sisoReceivedPower_eq (N := N)
  refine ⟨Θ, fun h_R h_T ↦ ⟨hsymm h_R h_T, hunit h_R h_T⟩, ?_⟩
  simp_rw [heq]
  exact expected_locFC_power hC₀ hdR hdT

/-- Dominance of expected fully-connected BD-RIS received power over expected single-connected
received power for arbitrary path-gain vectors. -/
theorem expected_singleConnected_power_le_fullyConnected_power {N : ℕ} {ρ_R ρ_T : Fin N → ℝ} :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure ρ_R).prod (rayleighChannelMeasure ρ_T)) ≤
      ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure ρ_R).prod (rayleighChannelMeasure ρ_T)) := by
  let μR := rayleighChannelMeasure ρ_R
  let μT := rayleighChannelMeasure ρ_T
  have hint_sc :
      Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2) (μR.prod μT) := by
    rw [show (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2) =
        fun p ↦ ∑ n : Fin N, ∑ m : Fin N, (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖) by
      funext p; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring]
    exact integrable_finsetSum Finset.univ fun n _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_norm_mul_norm_eval_properComplexGaussianMeasure 0 _ n m).mul_prod
        (integrable_norm_mul_norm_eval_properComplexGaussianMeasure 0 _ n m)
  have hint_fc :
      Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)) (μR.prod μT) :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_norm_sq_rayleighChannelMeasure ρ_R n).mul_prod
      (integrable_finsetSum Finset.univ fun n _ ↦
        integrable_norm_sq_rayleighChannelMeasure ρ_T n)
  exact integral_mono hint_sc hint_fc fun p ↦
    singleConnected_power_le_fullyConnected_power p.1 p.2

end Papers.arxiv_2402_05881
