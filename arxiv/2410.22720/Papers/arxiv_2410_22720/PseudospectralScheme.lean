module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_22720.Defs
public import Papers.arxiv_2410_22720.DislocationElasticity
public import PaperLib.NumericalAnalysis.Approximation.TrigonometricInterpolation
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fourier Pseudospectral Discretization and Spectral Error Bound for the APFC Model

Fourier pseudospectral spatial discretization, semi-implicit reciprocal-space time stepping,
exponential $L^2$ trigonometric interpolation error bounds, modal Parseval error identities, and
piecewise-linear quadrupole-dislocation initial strain fields for the Amplitude Expansion Phase
Field Crystal (APFC) model of `arXiv:2410.22720v3`.

## Main declarations

- `Papers.arxiv_2410_22720.spectralDof_card`, `norm_displacedAmplitude`,
  `amplitudeSqField_displacedAmplitude`, `apfcDensity_displacedAmplitude`,
  `printedGridInner_not_orthonormal`: grid degree-of-freedom count `N^d`, elastic-displacement
  amplitude modulation properties, shifted-lattice density identity, and discrete inner-product
  normalization counterexample.
- `Papers.arxiv_2410_22720.freqVec`, `transformedPlaneWave`, `transformedSpectralSum`,
  `fderiv_transformedSpectralSum_apply`, `printedSpectralGrad_ne_fderiv`,
  `laplacian_transformedSpectralSum_apply`, `apfcSigmaOp_sq_transformedSpectralSum`: transformed
  reciprocal plane waves and exact spectral gradient, Laplacian, and squared-envelope operators.
- `Papers.arxiv_2410_22720.apfcNonlin`, `apfcSpectralMultiplier`,
  `discreteFourierCoeff_apfcRhs_spectralSum`, `printedSemiDiscreteRhs_ne_projected`,
  `apfcSemiImplicitStep`, `semiImplicit_step_iff`, `norm_apfcSemiImplicitStep_zero_le`:
  semi-discrete mode projection, unconditional denominator positivity, and linear A-stability.
- `Papers.arxiv_2410_22720.apfc_trigonometricInterpolant_l2_exp_decay_of_slice`,
  `apfc_trigonometricInterpolant_l2_exp_decay`,
  `no_solution_independent_trigonometricInterpolant_bound`, `l2_norm_sq_spectralSum_sub`:
  exponential $L^2$ interpolation convergence, solution-dependence sharpness counterexample on
  fourth-order APFC solutions, and Parseval modal error identity.
- `Papers.arxiv_2410_22720.shearDisplacement2D`, `shearDisplacement3D`,
  `fderiv_shearDisplacement2D_slab`, `fderiv_shearDisplacement3D_slab`: 2D and 3D quadrupole-shear
  initial displacements and exact piecewise constant strains `∓ a_x / L_x`, `∓ a_y / L_y`.

## Source correspondence

- `sec: Fourier pseudospectral method` and `sec: Implementation of Fourier pseudospectral method`
  (`template.tex`, lines 331-460; `eqn:orthogonality`, `eq:disFourierCoeff`, `eq:IN`, `amplitude`,
  `dim-D`, `eq:derivative`, `eqn:convolution`, `eqn:iterative format`, `eqn:periodic expansion`):
  `spectralDof_card`, `norm_displacedAmplitude`, `amplitudeSqField_displacedAmplitude`,
  `apfcDensity_displacedAmplitude`, `transformedPlaneWave`, `transformedSpectralSum`,
  `fderiv_transformedSpectralSum_apply`, `laplacian_transformedSpectralSum_apply`,
  `apfcSigmaOp_sq_transformedSpectralSum`, `apfcNonlin`, `apfcSpectralMultiplier`,
  `discreteFourierCoeff_apfcRhs_spectralSum`, `apfcSemiImplicitStep`.
- `thm:error-estimate` (`template.tex`, lines 464-471):
  `apfc_trigonometricInterpolant_l2_exp_decay_of_slice`,
  `apfc_trigonometricInterpolant_l2_exp_decay`.
- `sec:numericalexperiments:2d` and `3Dstrain` (`template.tex`, lines 496-520, 701-719; `eq:exact`,
  `eq:error`, `3Dstrain`): `l2_norm_sq_spectralSum_sub`, `shearDisplacement2D`,
  `shearDisplacement3D`, `fderiv_shearDisplacement2D_slab`, `fderiv_shearDisplacement3D_slab`.

## Formalization Notes

- In Section 3.1 (`template.tex`, lines 352 and 356), the discrete inner product is printed with
  prefactor `(2π N)⁻ᵈ`, whereas `eqn:orthogonality` omits the prefactor entirely and asserts
  `⟨1, 1⟩_N = 1` (requiring `N⁻ᵈ` as in `NumericalAnalysis.discreteTorusInner`); see
  `printedGridInner_not_orthonormal`.
- In `eq:derivative` (`template.tex`, line 421), the spectral gradient omits the factor `i`; see
  `fderiv_transformedSpectralSum_apply` and `printedSpectralGrad_ne_fderiv`.
- In `eqn:convolution` (`template.tex`, lines 441 and 447), the projected nonlinear term is printed
  as `+ G_k(η)` rather than `-‖k_j‖² G_k(η)` (used in lines 431 and 451); see
  `discreteFourierCoeff_apfcRhs_spectralSum` and `printedSemiDiscreteRhs_ne_projected`.
- In Theorem 2 (`thm:error-estimate`, line 466), constants `(C_s, c)` are uniform in the mode index
  `j ∈ {1, ..., M}` and `N ≥ 1` for a fixed solution `η`, not independent of `η` itself; see
  `no_solution_independent_trigonometricInterpolant_bound`.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian
open MeasureTheory NumericalAnalysis

/-! ### Grid Degrees of Freedom, Displaced Amplitudes, and Normalization -/

/-- The discrete wavevector box `freqBox d N` has cardinality `N ^ d`. -/
theorem spectralDof_card (d N : ℕ) : (freqBox d N).card = N ^ d := card_freqBox d N

/-- Pointwise modulus `‖displacedAmplitude k φ u j r‖ = |φ j|`. -/
theorem norm_displacedAmplitude {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : Fin M → ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) :
    ‖displacedAmplitude k φ u j r‖ = |φ j| := by
  rw [displacedAmplitude_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pure elastic phase modulation `displacedAmplitude` preserves spatially uniform `A²(r)`. -/
theorem amplitudeSqField_displacedAmplitude {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : Fin M → ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    amplitudeSqField (displacedAmplitude k φ u) r = 2 * ∑ j : Fin M, φ j ^ 2 := by
  simp [amplitudeSqField_apply, amplitudeSq_apply, sq_abs]

/-- Substituting `η_j(r) = φ_j exp(i ⟪k_j, u(r)⟫_ℝ)` into `apfcDensity` shifts the reference
lattice coordinates by `r ↦ r + u(r)`. -/
theorem apfcDensity_displacedAmplitude {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin M → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : EuclideanSpace ℝ (Fin d)) :
    apfcDensity k nZero (displacedAmplitude k φ u) r = nZero r + ∑ j : Fin M,
      ((φ j : ℂ) * Complex.exp (Complex.I * (⟪k j, r + u r⟫_ℝ : ℂ)) +
        (φ j : ℂ) * Complex.exp (-Complex.I * (⟪k j, r + u r⟫_ℝ : ℂ))).re := by
  rw [apfcDensity_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconj : (starRingEnd ℂ) (Complex.I * (⟪k j, u r⟫_ℝ : ℂ)) =
      -Complex.I * (⟪k j, u r⟫_ℝ : ℂ) := by simp
  rw [displacedAmplitude_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hconj, mul_assoc,
    mul_assoc, ← Complex.exp_add, ← Complex.exp_add, inner_add_right, Complex.ofReal_add]
  congr 2 <;> congr 2 <;> ring

/-- Counterexample on `d = 1, N = 2` showing that neither the `(2π N)⁻ᵈ` prefactor nor the
unnormalized grid sum makes `planeWave 0` have unit discrete norm, whereas `discreteTorusInner`
(`N⁻ᵈ` prefactor) satisfies `⟨1, 1⟩_N = 1`. -/
theorem printedGridInner_not_orthonormal :
    let u : EuclideanSpace ℝ (Fin 1) → ℂ := planeWave 0
    (((2 * (Real.pi : ℂ) * (2 : ℂ)) ^ 1)⁻¹ *
        ∑ p : Fin 1 → Fin 2, u (torusGridPoint 2 p) * starRingEnd ℂ (u (torusGridPoint 2 p))) ≠ 1 ∧
      (∑ p : Fin 1 → Fin 2, u (torusGridPoint 2 p) * starRingEnd ℂ (u (torusGridPoint 2 p))) ≠ 1 ∧
      discreteTorusInner 2 u u = 1 := by
  intro u
  have hcard : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
  have hsum : (∑ p : Fin 1 → Fin 2,
      u (torusGridPoint 2 p) * starRingEnd ℂ (u (torusGridPoint 2 p))) = 2 := by
    simp [u, planeWave_zero, hcard]
  refine ⟨?_, by rw [hsum]; norm_num,
    by simpa [u] using discreteTorusInner_planeWave (by decide : 0 < 2) (0 : Fin 1 → ℤ) 0⟩
  rw [hsum, pow_one]; intro h
  have hc : (2 * (Real.pi : ℂ) * (2 : ℂ))⁻¹ * (2 : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hre := congrArg Complex.re h
  rw [hc, Complex.ofReal_re, Complex.one_re] at hre
  have hmul : (2 * Real.pi) * (2 * Real.pi)⁻¹ = (2 * Real.pi) * 1 :=
    congrArg (2 * Real.pi * ·) hre
  rw [mul_inv_cancel₀ (by positivity)] at hmul
  linarith [Real.two_le_pi]

/-! ### Transformed Reciprocal Basis and Spectral Differential Calculus -/

/-- Embedding of an integer wavevector index `k : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def freqVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)

theorem freqVec_def {d : ℕ} (k : Fin d → ℤ) :
    freqVec k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) := by rfl

@[simp] theorem freqVec_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    freqVec k i = (k i : ℝ) := by rfl

@[simp] theorem freqVec_zero {d : ℕ} : freqVec (0 : Fin d → ℤ) = 0 := by ext i; simp

/-- Transformed reciprocal-space plane wave `exp(i ⟪B k, r⟫_ℝ)` associated with a physical-to-
reciprocal linear map `B : ℝ^d →ₗ[ℝ] ℝ^d` and integer mode index `k : Fin d → ℤ`. -/
noncomputable def transformedPlaneWave {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * (⟪B (freqVec k), r⟫_ℝ : ℂ))

theorem transformedPlaneWave_def {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    transformedPlaneWave B k =
      fun r ↦ Complex.exp (Complex.I * (⟪B (freqVec k), r⟫_ℝ : ℂ)) := by rfl

theorem transformedPlaneWave_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    transformedPlaneWave B k r = Complex.exp (Complex.I * (⟪B (freqVec k), r⟫_ℝ : ℂ)) := by rfl

@[simp] theorem norm_transformedPlaneWave {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    ‖transformedPlaneWave B k r‖ = 1 := by
  rw [transformedPlaneWave_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem transformedPlaneWave_apply_zero {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    transformedPlaneWave B k 0 = 1 := by simp [transformedPlaneWave_apply]

@[simp] theorem transformedPlaneWave_id {d : ℕ} (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    transformedPlaneWave LinearMap.id k r = planeWave k r := by
  rw [transformedPlaneWave_apply, LinearMap.id_apply, planeWave_def]; congr 2
  rw [Complex.ofReal_inj, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- When `B` maps the standard basis of `ℝ^d` to `reciprocalBasisVec b`, `transformedPlaneWave B k`
is invariant under translation by every Bravais lattice vector `bravaisVec b n`. -/
theorem transformedPlaneWave_add_bravaisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ∀ i : Fin d, B (EuclideanSpace.single i 1) = reciprocalBasisVec b i)
    (k n : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    transformedPlaneWave B k (r + bravaisVec b n) = transformedPlaneWave B k r := by
  have hBk : B (freqVec k) = reciprocalVec b k := by
    have hdecomp : freqVec k = ∑ i : Fin d, (k i : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum, reciprocalVec_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hB i]
  rw [transformedPlaneWave_apply, transformedPlaneWave_apply, hBk, inner_add_right,
    Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_inner_reciprocalVec_bravaisVec, mul_one]

/-- Finite spectral expansion `∑ k ∈ freqBox d N, c_k exp(i ⟪B k, r⟫_ℝ)` on a transformed
reciprocal grid. -/
noncomputable def transformedSpectralSum {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (N : ℕ) (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ freqBox d N, c k * transformedPlaneWave B k r

theorem transformedSpectralSum_def {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (N : ℕ) (c : (Fin d → ℤ) → ℂ) :
    transformedSpectralSum B N c =
      fun r ↦ ∑ k ∈ freqBox d N, c k * transformedPlaneWave B k r := by rfl

@[simp] theorem transformedSpectralSum_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (N : ℕ) (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    transformedSpectralSum B N c r = ∑ k ∈ freqBox d N, c k * transformedPlaneWave B k r := by rfl

private noncomputable def phaseCLM {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ := (innerSL ℝ w).smulRight Complex.I

private lemma phaseCLM_apply {d : ℕ} (w r : EuclideanSpace ℝ (Fin d)) :
    phaseCLM w r = Complex.I * (⟪w, r⟫_ℝ : ℂ) := by simp [phaseCLM, Complex.real_smul, mul_comm]

private lemma transformedPlaneWave_eq_exp_comp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    transformedPlaneWave B k = Complex.exp ∘ phaseCLM (B (freqVec k)) := by
  ext r; simp [transformedPlaneWave_apply, phaseCLM_apply]

/-- Every transformed plane wave is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_transformedPlaneWave {d : ℕ} {n : WithTop ℕ∞}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    ContDiff ℝ n (transformedPlaneWave B k) := by
  rw [transformedPlaneWave_eq_exp_comp]
  exact ((Complex.contDiff_exp : ContDiff ℂ n Complex.exp).restrict_scalars ℝ).comp
    (phaseCLM _).contDiff

/-- Every transformed plane wave is real-analytic on `ℝ^d`. -/
theorem analyticOnNhd_transformedPlaneWave {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    AnalyticOnNhd ℝ (transformedPlaneWave B k) Set.univ := fun r _ ↦ by
  rw [transformedPlaneWave_eq_exp_comp]
  exact analyticAt_cexp.restrictScalars.comp ((phaseCLM _).analyticAt r)

/-- Every finite transformed spectral sum is `C^∞` smooth on `ℝ^d`. -/
theorem contDiff_transformedSpectralSum {d : ℕ} {n : WithTop ℕ∞}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (N : ℕ) (c : (Fin d → ℤ) → ℂ) :
    ContDiff ℝ n (transformedSpectralSum B N c) := by
  rw [transformedSpectralSum_def]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_transformedPlaneWave B k)

/-- Exact Fréchet derivative of `transformedPlaneWave B k` at `r`. -/
theorem hasFDerivAt_transformedPlaneWave {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (transformedPlaneWave B k)
      ((innerSL ℝ (B (freqVec k))).smulRight (Complex.I * transformedPlaneWave B k r)) r := by
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.id ℂ ℂ).smulRight
        (Complex.exp (phaseCLM (B (freqVec k)) r)) |>.restrictScalars ℝ)
      (phaseCLM (B (freqVec k)) r) := (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp r (phaseCLM (B (freqVec k))).hasFDerivAt
  rw [← transformedPlaneWave_eq_exp_comp] at hcomp
  refine hcomp.congr_fderiv ?_; ext ξ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    transformedPlaneWave_apply, phaseCLM_apply, Complex.real_smul, smul_eq_mul]; ring

/-- Directional derivative of `transformedPlaneWave B k` along `ξ ∈ ℝ^d`. -/
theorem fderiv_transformedPlaneWave_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (transformedPlaneWave B k) r ξ =
      Complex.I * (⟪B (freqVec k), ξ⟫_ℝ : ℂ) * transformedPlaneWave B k r := by
  rw [(hasFDerivAt_transformedPlaneWave B k r).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul]; ring

/-- Exact directional derivative of `transformedSpectralSum B N c` along `ξ ∈ ℝ^d`. -/
theorem fderiv_transformedSpectralSum_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (N : ℕ) (c : (Fin d → ℤ) → ℂ) (r ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (transformedSpectralSum B N c) r ξ = ∑ k ∈ freqBox d N,
      Complex.I * (⟪B (freqVec k), ξ⟫_ℝ : ℂ) * c k * transformedPlaneWave B k r := by
  have hd : HasFDerivAt (transformedSpectralSum B N c)
      (∑ k ∈ freqBox d N, c k • (innerSL ℝ (B (freqVec k))).smulRight
        (Complex.I * transformedPlaneWave B k r)) r := by
    rw [transformedSpectralSum_def]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_transformedPlaneWave B k r).const_mul (c k)
  rw [hd.fderiv, sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Complex.real_smul, smul_eq_mul]; ring

/-- Counterexample on `d = 1, N = 4, B = id` showing that omitting the factor `i` from the spectral
gradient formula gives `1` rather than the true derivative `i` of `e^{i x_0}` at `0`. -/
theorem printedSpectralGrad_ne_fderiv :
    let c : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = ![1] then 1 else 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (∑ k ∈ freqBox 1 4, (⟪LinearMap.id (R := ℝ) (freqVec k), e₀⟫_ℝ : ℂ) * c k *
        transformedPlaneWave LinearMap.id k 0) = 1 ∧
      fderiv ℝ (transformedSpectralSum LinearMap.id 4 c) 0 e₀ = Complex.I ∧
      (∑ k ∈ freqBox 1 4, (⟪LinearMap.id (R := ℝ) (freqVec k), e₀⟫_ℝ : ℂ) * c k *
          transformedPlaneWave LinearMap.id k 0) ≠
        fderiv ℝ (transformedSpectralSum LinearMap.id 4 c) 0 e₀ := by
  intro c e₀
  have hmem : (![1] : Fin 1 → ℤ) ∈ freqBox 1 4 := by
    rw [mem_freqBox_iff]; intro i; fin_cases i; simp
  have hinner : ⟪freqVec (![1] : Fin 1 → ℤ), e₀⟫_ℝ = 1 := by simp [e₀, PiLp.inner_apply]
  have h1 : (∑ k ∈ freqBox 1 4, (⟪LinearMap.id (R := ℝ) (freqVec k), e₀⟫_ℝ : ℂ) * c k *
      transformedPlaneWave LinearMap.id k 0) = 1 := by
    rw [Finset.sum_eq_single ![1]]
    · simp [c, hinner]
    · intro k _ hk; simp [c, hk]
    · exact fun hnot ↦ absurd hmem hnot
  have h2 : fderiv ℝ (transformedSpectralSum LinearMap.id 4 c) 0 e₀ = Complex.I := by
    rw [fderiv_transformedSpectralSum_apply, Finset.sum_eq_single ![1]]
    · simp [c, hinner]
    · intro k _ hk; simp [c, hk]
    · exact fun hnot ↦ absurd hmem hnot
  refine ⟨h1, h2, fun hEq ↦ ?_⟩; rw [h1, h2] at hEq; simpa using congrArg Complex.im hEq

private lemma laplacian_finset_sum {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d) → ℂ) (hf : ∀ a ∈ s, ContDiff ℝ 2 (f a))
    (r : EuclideanSpace ℝ (Fin d)) :
    Δ (fun x ↦ ∑ a ∈ s, f a x) r = ∑ a ∈ s, Δ (f a) r := by
  classical
  induction s using Finset.induction with
  | empty => simp [InnerProductSpace.laplacian_const]
  | @insert a s ha ih =>
    have ha2 : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hs2 : ContDiff ℝ 2 (fun x ↦ ∑ b ∈ s, f b x) :=
      ContDiff.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + fun x ↦ ∑ b ∈ s, f b x from
        funext fun _ ↦ Finset.sum_insert ha,
      ha2.contDiffAt.laplacian_add hs2.contDiffAt,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

/-- Exact Laplacian of `transformedPlaneWave B k`:
`Δ(e^{i ⟪B k, ·⟫})(r) = -‖B k‖² e^{i ⟪B k, r⟫}`. -/
theorem laplacian_transformedPlaneWave {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    Δ (transformedPlaneWave B k) r =
      -((‖B (freqVec k)‖ ^ 2 : ℝ) : ℂ) * transformedPlaneWave B k r := by
  let v := EuclideanSpace.basisFun (Fin d) ℝ
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (transformedPlaneWave B k)) r :=
    ((contDiff_transformedPlaneWave (n := 2) B k).contDiffAt.fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply v hdiff2]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (transformedPlaneWave B k) y (v i)) r (v i) =
        -((⟪B (freqVec k), v i⟫_ℝ ^ 2 : ℝ) : ℂ) * transformedPlaneWave B k r := fun i ↦ by
    rw [show (fun y ↦ fderiv ℝ (transformedPlaneWave B k) y (v i)) =
        fun y ↦ (Complex.I * (⟪B (freqVec k), v i⟫_ℝ : ℂ)) * transformedPlaneWave B k y from
      funext fun y ↦ fderiv_transformedPlaneWave_apply B k y (v i),
      ((hasFDerivAt_transformedPlaneWave B k r).const_mul
        (Complex.I * (⟪B (freqVec k), v i⟫_ℝ : ℂ))).fderiv]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, Complex.real_smul]
    calc Complex.I * (⟪B (freqVec k), v i⟫_ℝ : ℂ) *
          ((⟪B (freqVec k), v i⟫_ℝ : ℂ) * (Complex.I * transformedPlaneWave B k r))
        = (Complex.I * Complex.I) * ((⟪B (freqVec k), v i⟫_ℝ : ℂ) ^ 2) *
            transformedPlaneWave B k r := by ring
      _ = -((⟪B (freqVec k), v i⟫_ℝ ^ 2 : ℝ) : ℂ) * transformedPlaneWave B k r := by
          rw [Complex.I_mul_I]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]; congr 1
  have hparseval : ∑ i : Fin d, ⟪B (freqVec k), v i⟫_ℝ ^ 2 = ‖B (freqVec k)‖ ^ 2 := by
    simp_rw [fun i ↦ real_inner_comm (v i) (B (freqVec k))]
    exact v.sum_sq_inner_right (B (freqVec k))
  rw [← hparseval]; push_cast; rfl

/-- Exact Laplacian of `transformedSpectralSum B N c`. -/
theorem laplacian_transformedSpectralSum_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (N : ℕ) (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    Δ (transformedSpectralSum B N c) r =
      -∑ k ∈ freqBox d N, ((‖B (freqVec k)‖ ^ 2 : ℝ) : ℂ) * c k * transformedPlaneWave B k r := by
  rw [transformedSpectralSum_def, laplacian_finset_sum (freqBox d N)
    (fun k x ↦ c k * transformedPlaneWave B k x)
    (fun k _ ↦ contDiff_const.mul (contDiff_transformedPlaneWave B k)) r, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun x ↦ c k * transformedPlaneWave B k x) = c k • transformedPlaneWave B k by rfl,
    InnerProductSpace.laplacian_smul (c k) (contDiff_transformedPlaneWave B k).contDiffAt,
    laplacian_transformedPlaneWave, smul_eq_mul]; ring

private lemma apfcSigmaOp_const_mul {d : ℕ} (kj : EuclideanSpace ℝ (Fin d)) (a : ℂ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 2 u) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp kj (fun x ↦ a * u x) r = a * apfcSigmaOp kj u r := by
  have hd : DifferentiableAt ℝ u r := hu.contDiffAt.differentiableAt (by norm_num)
  rw [apfcSigmaOp_apply, apfcSigmaOp_apply, show (fun x ↦ a * u x) = a • u by rfl,
    InnerProductSpace.laplacian_smul a hu.contDiffAt, fderiv_const_smul hd,
    smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma apfcSigmaOp_finset_sum {d : ℕ} {α : Type*} (kj : EuclideanSpace ℝ (Fin d))
    (s : Finset α) (f : α → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ a ∈ s, ContDiff ℝ 2 (f a)) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp kj (fun x ↦ ∑ a ∈ s, f a x) r = ∑ a ∈ s, apfcSigmaOp kj (f a) r := by
  have hd : ∀ a ∈ s, DifferentiableAt ℝ (f a) r :=
    fun a ha ↦ (hf a ha).contDiffAt.differentiableAt (by norm_num)
  rw [apfcSigmaOp_apply, laplacian_finset_sum s f hf r, fderiv_fun_sum hd,
    sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ (apfcSigmaOp_apply kj (f a) r).symm

/-- Action of `apfcSigmaOp kj = Δ + 2 i kj · ∇` on `transformedPlaneWave B k`: multiplication by
`-‖B k‖² - 2 ⟪kj, B k⟫_ℝ`. -/
theorem apfcSigmaOp_transformedPlaneWave {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp kj (transformedPlaneWave B k) r =
      ((-‖B (freqVec k)‖ ^ 2 - 2 * ⟪kj, B (freqVec k)⟫_ℝ : ℝ) : ℂ) *
        transformedPlaneWave B k r := by
  rw [apfcSigmaOp_apply, laplacian_transformedPlaneWave, fderiv_transformedPlaneWave_apply]
  calc -((‖B (freqVec k)‖ ^ 2 : ℝ) : ℂ) * transformedPlaneWave B k r +
        2 * Complex.I * (Complex.I * (⟪B (freqVec k), kj⟫_ℝ : ℂ) * transformedPlaneWave B k r)
      = (-((‖B (freqVec k)‖ ^ 2 : ℝ) : ℂ) +
          2 * (Complex.I * Complex.I) * (⟪B (freqVec k), kj⟫_ℝ : ℂ)) *
          transformedPlaneWave B k r := by ring
    _ = ((-‖B (freqVec k)‖ ^ 2 - 2 * ⟪kj, B (freqVec k)⟫_ℝ : ℝ) : ℂ) *
          transformedPlaneWave B k r := by
          rw [Complex.I_mul_I, real_inner_comm (B (freqVec k)) kj]; push_cast; ring

/-- Action of the iterated operator `ς_j²` on `transformedPlaneWave B k`: multiplication by
`(-‖B k‖² - 2 ⟪kj, B k⟫_ℝ)²`. -/
theorem apfcSigmaOp_sq_transformedPlaneWave {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp kj (apfcSigmaOp kj (transformedPlaneWave B k)) r =
      (((-‖B (freqVec k)‖ ^ 2 - 2 * ⟪kj, B (freqVec k)⟫_ℝ) ^ 2 : ℝ) : ℂ) *
        transformedPlaneWave B k r := by
  rw [funext (apfcSigmaOp_transformedPlaneWave kj B k),
    apfcSigmaOp_const_mul kj _ (contDiff_transformedPlaneWave B k) r,
    apfcSigmaOp_transformedPlaneWave]; push_cast; ring

/-- Action of `ς_j²` on `transformedSpectralSum B N c`. -/
theorem apfcSigmaOp_sq_transformedSpectralSum {d : ℕ} (kj : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (N : ℕ) (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp kj (apfcSigmaOp kj (transformedSpectralSum B N c)) r =
      ∑ k ∈ freqBox d N, (((-‖B (freqVec k)‖ ^ 2 - 2 * ⟪kj, B (freqVec k)⟫_ℝ) ^ 2 : ℝ) : ℂ) *
        c k * transformedPlaneWave B k r := by
  have h1 : apfcSigmaOp kj (transformedSpectralSum B N c) = fun x ↦ ∑ k ∈ freqBox d N,
      c k * (((-‖B (freqVec k)‖ ^ 2 - 2 * ⟪kj, B (freqVec k)⟫_ℝ : ℝ) : ℂ) *
        transformedPlaneWave B k x) := funext fun x ↦ by
    rw [transformedSpectralSum_def, apfcSigmaOp_finset_sum kj (freqBox d N) _
      (fun k _ ↦ contDiff_const.mul (contDiff_transformedPlaneWave B k)) x]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [apfcSigmaOp_const_mul kj (c k) (contDiff_transformedPlaneWave B k) x,
        apfcSigmaOp_transformedPlaneWave]
  rw [h1, apfcSigmaOp_finset_sum kj (freqBox d N) _
    (fun k _ ↦ contDiff_const.mul (contDiff_const.mul (contDiff_transformedPlaneWave B k))) r]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [apfcSigmaOp_const_mul kj (c k) (contDiff_const.mul (contDiff_transformedPlaneWave B k)) r,
    apfcSigmaOp_const_mul kj _ (contDiff_transformedPlaneWave B k) r,
    apfcSigmaOp_transformedPlaneWave]; push_cast; ring

/-! ### Semi-Discrete Mode Projection and Semi-Implicit Time Stepping -/

/-- Explicit nonlinear reaction part `G_j(η) = 3v (A² - ‖η_j‖²) η_j + δf^s / δη_j*` of the APFC
variational derivative. -/
noncomputable def apfcNonlin (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
    S.symVarDeriv p j (fun l ↦ η l r)

theorem apfcNonlin_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) :
    apfcNonlin p S η j = fun r ↦
      (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
        S.symVarDeriv p j (fun l ↦ η l r) := by rfl

@[simp] theorem apfcNonlin_apply (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) :
    apfcNonlin p S η j r =
      (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
        S.symVarDeriv p j (fun l ↦ η l r) := by rfl

/-- Decomposition of `apfcVarDeriv` into its linear fourth-order part and `apfcNonlin`. -/
theorem apfcVarDeriv_eq_linear_add_nonlin (p : PfcCoefficients) {d M : ℕ}
    (S : CrystalSymmetry d M) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) :
    apfcVarDeriv p S η j r = (p.bZero : ℂ) * η j r +
      (p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (apfcSigmaOp (S.wavevec j) (η j)) r +
      apfcNonlin p S η j r := by rw [apfcVarDeriv_apply, apfcNonlin_apply]; ring

/-- Fourth-order reciprocal-space linear multiplier
`‖k_j‖² [B₀ + Bₓ (-‖B k‖² - 2 ⟪k_j, B k⟫_ℝ)²]`. -/
noncomputable def apfcSpectralMultiplier (p : PfcCoefficients) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖kj‖ ^ 2 * (p.bZero + p.bX * (-‖Bk‖ ^ 2 - 2 * ⟪kj, Bk⟫_ℝ) ^ 2)

theorem apfcSpectralMultiplier_def (p : PfcCoefficients) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) :
    apfcSpectralMultiplier p kj Bk =
      ‖kj‖ ^ 2 * (p.bZero + p.bX * (-‖Bk‖ ^ 2 - 2 * ⟪kj, Bk⟫_ℝ) ^ 2) := by rfl

@[simp] theorem apfcSpectralMultiplier_apply (p : PfcCoefficients) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) :
    apfcSpectralMultiplier p kj Bk =
      ‖kj‖ ^ 2 * (p.bZero + p.bX * (-‖Bk‖ ^ 2 - 2 * ⟪kj, Bk⟫_ℝ) ^ 2) := by rfl

/-- Nonnegativity of `apfcSpectralMultiplier` whenever `0 ≤ p.bZero` and `0 ≤ p.bX`. -/
theorem apfcSpectralMultiplier_nonneg {p : PfcCoefficients} {d : ℕ}
    (hb0 : 0 ≤ p.bZero) (hbX : 0 ≤ p.bX) (kj Bk : EuclideanSpace ℝ (Fin d)) :
    0 ≤ apfcSpectralMultiplier p kj Bk := by rw [apfcSpectralMultiplier_apply]; positivity

/-- Nonnegativity of `apfcSpectralMultiplier` for the benchmark parameter set `benchmarkPfc`. -/
theorem benchmarkPfc_spectralMultiplier_nonneg {d : ℕ} (kj Bk : EuclideanSpace ℝ (Fin d)) :
    0 ≤ apfcSpectralMultiplier benchmarkPfc kj Bk :=
  apfcSpectralMultiplier_nonneg (by norm_num [benchmarkPfc_bZero])
    (by norm_num [benchmarkPfc_bX]) kj Bk

/-- Exact physical-space evaluation of `apfcRhs` on transformed spectral expansions
`η_l = transformedSpectralSum B N (c l)`. -/
theorem apfcRhs_transformedSpectralSum (p : PfcCoefficients) {d M : ℕ}
    (S : CrystalSymmetry d M) (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (N : ℕ) (c : Fin M → (Fin d → ℤ) → ℂ) (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) :
    apfcRhs p S (fun l ↦ transformedSpectralSum B N (c l)) j r =
      -(∑ k ∈ freqBox d N, (apfcSpectralMultiplier p (S.wavevec j) (B (freqVec k)) : ℂ) *
          c j k * transformedPlaneWave B k r) -
        ((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
          apfcNonlin p S (fun l ↦ transformedSpectralSum B N (c l)) j r := by
  have hsum : ((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
      ((p.bZero : ℂ) * (∑ k ∈ freqBox d N, c j k * transformedPlaneWave B k r) +
        (p.bX : ℂ) * ∑ k ∈ freqBox d N,
          (((-‖B (freqVec k)‖ ^ 2 - 2 * ⟪S.wavevec j, B (freqVec k)⟫_ℝ) ^ 2 : ℝ) : ℂ) *
            c j k * transformedPlaneWave B k r) =
      ∑ k ∈ freqBox d N, (apfcSpectralMultiplier p (S.wavevec j) (B (freqVec k)) : ℂ) *
        c j k * transformedPlaneWave B k r := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [apfcSpectralMultiplier_apply]; push_cast; ring
  rw [apfcRhs_apply, apfcVarDeriv_eq_linear_add_nonlin, apfcSigmaOp_sq_transformedSpectralSum,
    transformedSpectralSum_apply]
  linear_combination -hsum

private lemma discreteFourierCoeff_const_mul {d N : ℕ} (a : ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    discreteFourierCoeff N (fun r ↦ a * u r) k = a * discreteFourierCoeff N u k := by
  simp only [discreteFourierCoeff_def, discreteTorusInner_def, mul_assoc, ← Finset.mul_sum]; ring

private lemma discreteFourierCoeff_neg_sub_mul {d N : ℕ} (a : ℂ)
    (u v : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    discreteFourierCoeff N (fun r ↦ -u r - a * v r) k =
      -discreteFourierCoeff N u k - a * discreteFourierCoeff N v k := by
  simp only [discreteFourierCoeff_def, discreteTorusInner_def, sub_mul, neg_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

private lemma discreteFourierCoeff_sum_freqBox {d N : ℕ} (hN : 0 < N)
    (a : (Fin d → ℤ) → ℂ) {k : Fin d → ℤ} (hk : k ∈ freqBox d N) :
    discreteFourierCoeff N (fun r ↦ ∑ m ∈ freqBox d N, a m * planeWave m r) k = a k := by
  have hswap : discreteFourierCoeff N (fun r ↦ ∑ m ∈ freqBox d N, a m * planeWave m r) k =
      ∑ m ∈ freqBox d N, a m * discreteTorusInner N (planeWave m) (planeWave k) := by
    simp only [discreteFourierCoeff_def, discreteTorusInner_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hswap, Finset.sum_eq_single k]
  · simp [discreteTorusInner_planeWave_of_mem_freqBox hN hk hk]
  · intro m hm hmk; simp [discreteTorusInner_planeWave_of_mem_freqBox hN hm hk, hmk]
  · exact fun hnot ↦ absurd hk hnot

/-- Exact discrete Fourier projection of `apfcRhs` onto mode `k ∈ freqBox d N`: the nonlinear
coefficient carries the prefactor `-‖k_j‖²`. -/
theorem discreteFourierCoeff_apfcRhs_spectralSum (p : PfcCoefficients) {d M N : ℕ}
    (hN : 0 < N) (S : CrystalSymmetry d M) (c : Fin M → (Fin d → ℤ) → ℂ)
    (j : Fin M) {k : Fin d → ℤ} (hk : k ∈ freqBox d N) :
    discreteFourierCoeff N
        (apfcRhs p S (fun l ↦ transformedSpectralSum LinearMap.id N (c l)) j) k =
      -(apfcSpectralMultiplier p (S.wavevec j) (freqVec k) : ℂ) * c j k -
        ((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) * discreteFourierCoeff N
          (apfcNonlin p S (fun l ↦ transformedSpectralSum LinearMap.id N (c l)) j) k := by
  have hfun : apfcRhs p S (fun l ↦ transformedSpectralSum LinearMap.id N (c l)) j =
      fun r ↦ -(∑ m ∈ freqBox d N,
          ((apfcSpectralMultiplier p (S.wavevec j) (freqVec m) : ℂ) * c j m) * planeWave m r) -
        ((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
          apfcNonlin p S (fun l ↦ transformedSpectralSum LinearMap.id N (c l)) j r := by
    ext r; rw [apfcRhs_transformedSpectralSum]
    simp only [LinearMap.id_apply, transformedPlaneWave_id, mul_assoc]
  rw [hfun, discreteFourierCoeff_neg_sub_mul, discreteFourierCoeff_sum_freqBox hN _ hk]; ring

/-- For every wavevector `kj ∈ ℝ^d` and every nonzero nonlinear Fourier mode `Gk ≠ 0`, omitting the
factor `-‖kj‖²` from the nonlinear mode term never yields the projected mode right-hand side. -/
theorem printedSemiDiscreteRhs_ne_projected (p : PfcCoefficients) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) (ηk : ℂ) {Gk : ℂ} (hGk : Gk ≠ 0) :
    -(apfcSpectralMultiplier p kj Bk : ℂ) * ηk + Gk ≠
      -(apfcSpectralMultiplier p kj Bk : ℂ) * ηk - ((‖kj‖ ^ 2 : ℝ) : ℂ) * Gk := by
  intro hEq
  have hsub : Gk = -((‖kj‖ ^ 2 : ℝ) : ℂ) * Gk := by linear_combination hEq
  have hfac : ((1 + ‖kj‖ ^ 2 : ℝ) : ℂ) * Gk = 0 := by push_cast at hsub ⊢; linear_combination hsub
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact (by positivity : (0 : ℝ) < 1 + ‖kj‖ ^ 2).ne' (Complex.ofReal_eq_zero.mp h0)
  · exact hGk h0

/-- Semi-implicit reciprocal-space time-stepping update
`η_k^{(n+1)} = (η_k^{(n)} - Δt ‖k_j‖² G_k^{(n)}) / (1 + Δt apfcSpectralMultiplier p k_j (B k))`. -/
noncomputable def apfcSemiImplicitStep (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) (ηk Gk : ℂ) : ℂ :=
  (ηk - ((dt * ‖kj‖ ^ 2 : ℝ) : ℂ) * Gk) / ((1 + dt * apfcSpectralMultiplier p kj Bk : ℝ) : ℂ)

theorem apfcSemiImplicitStep_def (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) (ηk Gk : ℂ) :
    apfcSemiImplicitStep p dt kj Bk ηk Gk =
      (ηk - ((dt * ‖kj‖ ^ 2 : ℝ) : ℂ) * Gk) /
        ((1 + dt * apfcSpectralMultiplier p kj Bk : ℝ) : ℂ) := by rfl

@[simp] theorem apfcSemiImplicitStep_apply (p : PfcCoefficients) (dt : ℝ) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d)) (ηk Gk : ℂ) :
    apfcSemiImplicitStep p dt kj Bk ηk Gk =
      (ηk - ((dt * ‖kj‖ ^ 2 : ℝ) : ℂ) * Gk) /
        ((1 + dt * apfcSpectralMultiplier p kj Bk : ℝ) : ℂ) := by rfl

/-- Unconditional lower bound `1 ≤ 1 + Δt apfcSpectralMultiplier p kj Bk` when `Δt, B₀, Bₓ ≥ 0`. -/
theorem one_le_semiImplicitDenom {p : PfcCoefficients} {dt : ℝ} {d : ℕ}
    (hdt : 0 ≤ dt) (hb0 : 0 ≤ p.bZero) (hbX : 0 ≤ p.bX) (kj Bk : EuclideanSpace ℝ (Fin d)) :
    1 ≤ 1 + dt * apfcSpectralMultiplier p kj Bk := by
  nlinarith [apfcSpectralMultiplier_nonneg hb0 hbX kj Bk]

/-- Positivity `0 < 1 + Δt apfcSpectralMultiplier p kj Bk` valid even for `B₀ < 0` whenever
`Bₓ ≥ 0`, `Δt ≥ 0`, and `Δt ‖kj‖² |B₀| < 1`. -/
theorem semiImplicitDenom_pos_of_lt {p : PfcCoefficients} {dt : ℝ} {d : ℕ}
    (hdt : 0 ≤ dt) (hbX : 0 ≤ p.bX) (kj Bk : EuclideanSpace ℝ (Fin d))
    (hlt : dt * ‖kj‖ ^ 2 * |p.bZero| < 1) :
    0 < 1 + dt * apfcSpectralMultiplier p kj Bk := by
  rw [apfcSpectralMultiplier_apply]
  have h1 : -|p.bZero| ≤ p.bZero := neg_abs_le p.bZero
  have h2 : 0 ≤ p.bX * (-‖Bk‖ ^ 2 - 2 * ⟪kj, Bk⟫_ℝ) ^ 2 := by positivity
  have h3 : dt * (‖kj‖ ^ 2 * (-|p.bZero|)) ≤
      dt * (‖kj‖ ^ 2 * (p.bZero + p.bX * (-‖Bk‖ ^ 2 - 2 * ⟪kj, Bk⟫_ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hdt
  linarith

/-- Exact algebraic equivalence between the semi-implicit finite-difference equation and the
explicit rational update `apfcSemiImplicitStep`. -/
theorem semiImplicit_step_iff (p : PfcCoefficients) {dt : ℝ} (hdt : dt ≠ 0) {d : ℕ}
    (kj Bk : EuclideanSpace ℝ (Fin d))
    (hden : 1 + dt * apfcSpectralMultiplier p kj Bk ≠ 0) (ηNext ηCurr Gk : ℂ) :
    (ηNext - ηCurr) / (dt : ℂ) =
        -(apfcSpectralMultiplier p kj Bk : ℂ) * ηNext - ((‖kj‖ ^ 2 : ℝ) : ℂ) * Gk ↔
      ηNext = apfcSemiImplicitStep p dt kj Bk ηCurr Gk := by
  rw [apfcSemiImplicitStep_apply, div_eq_iff (Complex.ofReal_ne_zero.mpr hdt),
    eq_div_iff (Complex.ofReal_ne_zero.mpr hden)]
  push_cast; constructor <;> intro h <;> linear_combination h

/-- Unconditional linear A-stability: for zero nonlinear forcing (`Gk = 0`) and `Δt, B₀, Bₓ ≥ 0`,
every Fourier mode contracts in norm (`‖apfcSemiImplicitStep p dt kj Bk ηk 0‖ ≤ ‖ηk‖`). -/
theorem norm_apfcSemiImplicitStep_zero_le {p : PfcCoefficients} {dt : ℝ} {d : ℕ}
    (hdt : 0 ≤ dt) (hb0 : 0 ≤ p.bZero) (hbX : 0 ≤ p.bX)
    (kj Bk : EuclideanSpace ℝ (Fin d)) (ηk : ℂ) :
    ‖apfcSemiImplicitStep p dt kj Bk ηk 0‖ ≤ ‖ηk‖ := by
  have h1 : 1 ≤ 1 + dt * apfcSpectralMultiplier p kj Bk :=
    one_le_semiImplicitDenom hdt hb0 hbX kj Bk
  rw [apfcSemiImplicitStep_apply, mul_zero, sub_zero, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact div_le_self (norm_nonneg ηk) h1

/-! ### Exponential $L^2$ Spectral Interpolation Bound, Sharpness, and Parseval Identity -/

/-- If each spatial slice `η_j(·, T)` (`j : Fin M`) is `2π`-periodic and real-analytic on `ℝ^d`,
there exist constants `Cs > 0` and `c > 0` uniform in `j : Fin M` and `N ≥ 1` such that
`‖I_N η_j(·, T) - η_j(·, T)‖_{L²([0, 2π]^d)} ≤ Cs exp(-c N)`. -/
theorem apfc_trigonometricInterpolant_l2_exp_decay_of_slice {d M : ℕ}
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (T : ℝ)
    (hper : ∀ j : Fin M, IsTwoPiPeriodic (fun r ↦ η j r T))
    (hanaT : ∀ j : Fin M, AnalyticOnNhd ℝ (fun r ↦ η j r T) Set.univ) :
    ∃ Cs > 0, ∃ c > 0, ∀ j : Fin M, ∀ N : ℕ, 0 < N →
      Real.sqrt (∫ r in torusBox d,
        ‖trigonometricInterpolant N (fun x ↦ η j x T) r - η j r T‖ ^ 2) ≤
        Cs * Real.exp (-c * (N : ℝ)) := by
  by_cases hM : Nonempty (Fin M)
  · choose Csj hCsj cj hcj hbound using fun j ↦
      exists_l2_trigonometricInterpolant_exp_bound (hper j) (hanaT j)
    have huniv : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty
    let Cs : ℝ := Finset.univ.sup' huniv Csj
    let c : ℝ := Finset.univ.inf' huniv cj
    obtain ⟨j₀⟩ := hM
    have hCs_pos : 0 < Cs := lt_of_lt_of_le (hCsj j₀) (Finset.le_sup' Csj (Finset.mem_univ j₀))
    have hc_pos : 0 < c := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hcj j
    refine ⟨Cs, hCs_pos, c, hc_pos, fun j N hN ↦ (hbound j N hN).trans ?_⟩
    have hexp_le : Real.exp (-cj j * (N : ℝ)) ≤ Real.exp (-c * (N : ℝ)) :=
      Real.exp_le_exp.mpr (by
        nlinarith [Finset.inf'_le cj (Finset.mem_univ j), Nat.cast_nonneg (α := ℝ) N])
    exact mul_le_mul (Finset.le_sup' Csj (Finset.mem_univ j)) hexp_le
      (Real.exp_pos _).le hCs_pos.le
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun j ↦ False.elim (hM ⟨j⟩)⟩

/-- Under space-time real analyticity on `ℝ^d × (0, ∞)` and spatial `2π`-periodicity at time
`T > 0`, there exist positive constants `Cs > 0` and `c > 0`, uniform across all mode indices
`j : Fin M` and all grid resolutions `N ≥ 1`, such that
`‖I_N η_j(·, T) - η_j(·, T)‖_{L²([0, 2π]^d)} ≤ Cs exp(-c N)`. -/
theorem apfc_trigonometricInterpolant_l2_exp_decay {d M : ℕ}
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) {T : ℝ} (hT : 0 < T)
    (hper : ∀ j : Fin M, IsTwoPiPeriodic (fun r ↦ η j r T))
    (hana : ∀ j : Fin M, AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2)
      (Set.univ ×ˢ Set.Ioi 0)) :
    ∃ Cs > 0, ∃ c > 0, ∀ j : Fin M, ∀ N : ℕ, 0 < N →
      Real.sqrt (∫ r in torusBox d,
        ‖trigonometricInterpolant N (fun x ↦ η j x T) r - η j r T‖ ^ 2) ≤
        Cs * Real.exp (-c * (N : ℝ)) := by
  refine apfc_trigonometricInterpolant_l2_exp_decay_of_slice η T hper fun j r _ ↦ ?_
  let emb : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun x ↦ (x, T)
  exact (hana j (emb r) ⟨trivial, hT⟩).comp (analyticAt_id.prod analyticAt_const)

private lemma trigonometricInterpolant_const_mul {d N : ℕ} (a : ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    trigonometricInterpolant N (fun x ↦ a * u x) r = a * trigonometricInterpolant N u r := by
  rw [trigonometricInterpolant_def, trigonometricInterpolant_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteFourierCoeff_const_mul, mul_assoc]

/-- Even for a fixed fourth-order parabolic APFC model with `B₀ = 0.02 > 0, Bₓ = 0.98 > 0`
(`coeffV = γ = 0`) and unit reciprocal wavevector `‖k₀‖ = 1`, there do not exist constants
`Cs, c > 0` independent of the solution `η` itself that bound `‖I_N η_j(·, T) - η_j(·, T)‖_{L²}`
across all global `2π`-periodic space-time real-analytic solutions `η` of `IsApfcSolutionOn`. -/
theorem no_solution_independent_trigonometricInterpolant_bound (T : ℝ) :
    let p : PfcCoefficients := ⟨0.02, 0.98, 0, 0⟩
    let S : CrystalSymmetry 1 1 := ⟨fun _ ↦ EuclideanSpace.single 0 1, fun _ _ ↦ 0, fun _ _ _ ↦ 0⟩
    p.bZero > 0 ∧ p.bX > 0 ∧ ‖S.wavevec 0‖ = 1 ∧
      ¬∃ Cs > 0, ∃ c > 0,
        ∀ η : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ,
          IsApfcSolutionOn p S Set.univ (Set.Ioi 0) η →
          (∀ j : Fin 1, IsTwoPiPeriodic (fun r ↦ η j r T)) →
          (∀ j : Fin 1, AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ η j q.1 q.2)
            (Set.univ ×ˢ Set.Ioi 0)) →
          ∀ j : Fin 1, ∀ N : ℕ, 0 < N →
            Real.sqrt (∫ r in torusBox 1,
              ‖trigonometricInterpolant N (fun x ↦ η j x T) r - η j r T‖ ^ 2) ≤
              Cs * Real.exp (-c * (N : ℝ)) := by
  intro p S
  have hnormk : ‖S.wavevec 0‖ = 1 := by
    have hsq : ‖S.wavevec 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [S]
    nlinarith [norm_nonneg (S.wavevec 0)]
  refine ⟨by norm_num [p], by norm_num [p], hnormk, ?_⟩
  rintro ⟨Cs, hCs, c, hc, hAll⟩
  let m : Fin 1 → ℤ := Pi.single ⟨0, by decide⟩ (((2 : ℕ) : ℤ) / 2)
  let μ : ℝ := apfcSpectralMultiplier p (S.wavevec 0) (freqVec m)
  obtain ⟨_, _, hl2, hl2_pos⟩ :=
    trigonometricInterpolant_nyquist_alias (d := 1) (N := 2) ⟨1, rfl⟩ (by decide) (by decide)
  let err0 : ℝ := Real.sqrt 2 * (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2)
  let A : ℝ := (Cs * Real.exp (-c * 2) + 1) / (err0 * Real.exp (-μ * T))
  have hA_pos : 0 < A := by positivity
  let η : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℂ :=
    fun _ r t ↦ ((A * Real.exp (-μ * t) : ℝ) : ℂ) * planeWave m r
  have hpw_eq : planeWave m = transformedPlaneWave LinearMap.id m :=
    funext fun r ↦ (transformedPlaneWave_id m r).symm
  have hsol : IsApfcSolutionOn p S Set.univ (Set.Ioi 0) η := by
    rw [isApfcSolutionOn_iff]; intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
    refine ⟨fun t _ ↦ ?_, fun r _ t _ ↦ ?_⟩
    · dsimp [η]; rw [hpw_eq]
      exact (contDiff_const.mul (contDiff_transformedPlaneWave LinearMap.id m)).contDiffOn
    · let αt : ℂ := ((A * Real.exp (-μ * t) : ℝ) : ℂ)
      have hη_fn : (fun x ↦ η 0 x t) = fun x ↦ αt * transformedPlaneWave LinearMap.id m x := by
        ext x; dsimp [η, αt]; rw [hpw_eq]
      have hsig1 : apfcSigmaOp (S.wavevec 0) (fun x ↦ η 0 x t) =
          fun x ↦ αt * apfcSigmaOp (S.wavevec 0) (transformedPlaneWave LinearMap.id m) x :=
        funext fun x ↦ by
          rw [hη_fn, apfcSigmaOp_const_mul _ αt (contDiff_transformedPlaneWave _ m) x]
      have hcd_sig : ContDiff ℝ 2
          (apfcSigmaOp (S.wavevec 0) (transformedPlaneWave LinearMap.id m)) := by
        rw [funext (apfcSigmaOp_transformedPlaneWave (S.wavevec 0) LinearMap.id m)]
        exact contDiff_const.mul (contDiff_transformedPlaneWave LinearMap.id m)
      have hsig2 : apfcSigmaOp (S.wavevec 0) (apfcSigmaOp (S.wavevec 0) (fun x ↦ η 0 x t)) r =
          αt * (((-‖freqVec m‖ ^ 2 - 2 * ⟪S.wavevec 0, freqVec m⟫_ℝ) ^ 2 : ℝ) : ℂ) *
            planeWave m r := by
        rw [hsig1, apfcSigmaOp_const_mul _ αt hcd_sig r, apfcSigmaOp_sq_transformedPlaneWave,
          LinearMap.id_apply, transformedPlaneWave_id]; ring
      have hrhs : apfcRhs p S (fun l x ↦ η l x t) 0 r = -((μ : ℂ) * η 0 r t) := by
        rw [apfcRhs_apply, apfcVarDeriv_apply, hsig2]
        simp only [p, S, η, αt, μ, apfcSpectralMultiplier_apply]; push_cast; ring
      rw [hrhs]
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
      refine ((((hd1.const_mul A).ofReal_comp).mul_const (planeWave m r)).congr_deriv ?_)
        |>.hasDerivWithinAt
      dsimp [η]; push_cast; ring
  have hper : ∀ j : Fin 1, IsTwoPiPeriodic (fun r ↦ η j r T) := fun _ ↦
    (isTwoPiPeriodic_planeWave m).smul ((A * Real.exp (-μ * T) : ℝ) : ℂ)
  have hana : ∀ j : Fin 1, AnalyticOnNhd ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ η j q.1 q.2)
      (Set.univ ×ˢ Set.Ioi 0) := fun _ q _ ↦ by
    dsimp [η]
    have hexp_t : AnalyticAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ((A * Real.exp (-μ * q.2) : ℝ) : ℂ)) q :=
      Complex.ofRealCLM.analyticAt _ |>.comp
        (analyticAt_const.mul (analyticAt_const.mul analyticAt_snd).rexp)
    have hexp_x : AnalyticAt ℝ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ planeWave m q.1) q := by
      rw [hpw_eq]
      exact (analyticOnNhd_transformedPlaneWave LinearMap.id m q.1 trivial).comp analyticAt_fst
    exact hexp_t.mul hexp_x
  have hbound := hAll η hsol hper hana 0 2 (by decide)
  have hscale : Real.sqrt (∫ r in torusBox 1,
      ‖trigonometricInterpolant 2 (fun x ↦ η 0 x T) r - η 0 r T‖ ^ 2) =
      Cs * Real.exp (-c * 2) + 1 := by
    let α : ℝ := A * Real.exp (-μ * T)
    have hα_pos : 0 < α := mul_pos hA_pos (Real.exp_pos _)
    have hfun : ∀ r, ‖trigonometricInterpolant 2 (fun x ↦ η 0 x T) r - η 0 r T‖ ^ 2 =
        α ^ 2 * ‖trigonometricInterpolant 2 (planeWave m) r - planeWave m r‖ ^ 2 := fun r ↦ by
      dsimp [η]; rw [trigonometricInterpolant_const_mul, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hfun]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le, hl2]
    dsimp [α, A, err0]; field_simp [hl2_pos.ne', (Real.exp_pos (-μ * T)).ne']
  rw [hscale] at hbound; norm_num at hbound

/-- Squared $L^2(\Omega_d)$ norm of the difference of two spectral expansions on `torusBox d`
equals `(2π)^d` times the discrete $\ell^2$ squared error of their Fourier coefficients. -/
theorem l2_norm_sq_spectralSum_sub {d N : ℕ} (a b : (Fin d → ℤ) → ℂ) :
    ∫ r in torusBox d,
        ‖transformedSpectralSum LinearMap.id N a r -
          transformedSpectralSum LinearMap.id N b r‖ ^ 2 =
      (2 * Real.pi) ^ d * ∑ k ∈ freqBox d N, ‖a k - b k‖ ^ 2 := by
  have hsub : ∀ r : EuclideanSpace ℝ (Fin d),
      transformedSpectralSum LinearMap.id N a r - transformedSpectralSum LinearMap.id N b r =
        ∑ k ∈ freqBox d N, (a k - b k) * planeWave k r := fun r ↦ by
    simp only [transformedSpectralSum_apply, transformedPlaneWave_id, ← Finset.sum_sub_distrib,
      sub_mul]
  simp_rw [hsub]; exact integral_torusBox_norm_sum_planeWave_sq (freqBox d N) (fun k ↦ a k - b k)

/-- Volume-normalized Parseval modal error identity `|Ω_d|⁻¹ ‖u - v‖²_{L²} = ∑_k ‖a_k - b_k‖²`. -/
theorem normalized_l2_norm_sq_spectralSum_sub {d N : ℕ} (a b : (Fin d → ℤ) → ℂ) :
    ((2 * Real.pi) ^ d)⁻¹ *
        ∫ r in torusBox d, ‖transformedSpectralSum LinearMap.id N a r -
          transformedSpectralSum LinearMap.id N b r‖ ^ 2 =
      ∑ k ∈ freqBox d N, ‖a k - b k‖ ^ 2 := by
  rw [l2_norm_sq_spectralSum_sub, inv_mul_cancel_left₀ (by positivity)]

/-! ### Quadrupole-Dislocation Initial Shear Displacements and Piecewise Strain -/

private lemma fderiv_coord_mul_on_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ U) (i : Fin d) (c : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ q ∈ U, g q = c * q i) :
    fderiv ℝ g r (EuclideanSpace.single i 1) = c := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hev : g =ᶠ[nhds r] fun q ↦ c * proj q := by
    filter_upwards [hU.mem_nhds hr] with q hq; simpa [proj] using hg q hq
  rw [hev.fderiv_eq, (proj.hasFDerivAt.const_mul c).fderiv]; simp [proj]

/-- Two-dimensional quadrupole-dislocation initial displacement field
`u(x, y) = (∓ (ax / Lx) x, 0)` on the horizontal slab `Ly / 4 < y < 3 Ly / 4` and its
complement. -/
noncomputable def shearDisplacement2D (Lx Ly ax : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if Ly / 4 < r 1 ∧ r 1 < 3 * Ly / 4 then WithLp.toLp 2 ![-(ax / Lx) * r 0, 0]
  else WithLp.toLp 2 ![(ax / Lx) * r 0, 0]

theorem shearDisplacement2D_def (Lx Ly ax : ℝ) :
    shearDisplacement2D Lx Ly ax = fun r ↦
      if Ly / 4 < r 1 ∧ r 1 < 3 * Ly / 4 then WithLp.toLp 2 ![-(ax / Lx) * r 0, 0]
      else WithLp.toLp 2 ![(ax / Lx) * r 0, 0] := by rfl

@[simp] theorem shearDisplacement2D_apply (Lx Ly ax : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    shearDisplacement2D Lx Ly ax r =
      if Ly / 4 < r 1 ∧ r 1 < 3 * Ly / 4 then WithLp.toLp 2 ![-(ax / Lx) * r 0, 0]
      else WithLp.toLp 2 ![(ax / Lx) * r 0, 0] := by rfl

/-- Exact tensile and compressive normal strain `∂_x u_x(r) = ∓ ax / Lx` of `shearDisplacement2D`
on the open inner slab `Ly / 4 < y < 3 Ly / 4` and the open outer slabs
`y < Ly / 4 ∨ 3 Ly / 4 < y`. -/
theorem fderiv_shearDisplacement2D_slab (Lx Ly ax : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ((Ly / 4 < r 1 ∧ r 1 < 3 * Ly / 4) →
      fderiv ℝ (fun q ↦ shearDisplacement2D Lx Ly ax q 0) r e₀ = -(ax / Lx)) ∧
    ((r 1 < Ly / 4 ∨ 3 * Ly / 4 < r 1) →
      fderiv ℝ (fun q ↦ shearDisplacement2D Lx Ly ax q 0) r e₀ = ax / Lx) := by
  intro e₀
  have hc1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hopen_in : IsOpen {q : EuclideanSpace ℝ (Fin 2) | Ly / 4 < q 1 ∧ q 1 < 3 * Ly / 4} :=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)
  have hopen_out : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 1 < Ly / 4 ∨ 3 * Ly / 4 < q 1} :=
    (isOpen_lt hc1 continuous_const).union (isOpen_lt continuous_const hc1)
  refine ⟨fun hin ↦ fderiv_coord_mul_on_open hopen_in hin 0 (-(ax / Lx)) fun q hq ↦ by
      have hq' : Ly / 4 < q 1 ∧ q 1 < 3 * Ly / 4 := hq
      simp only [shearDisplacement2D_apply, hq']; rfl,
    fun hout ↦ fderiv_coord_mul_on_open hopen_out hout 0 (ax / Lx) fun q hq ↦ ?_⟩
  have hnot : ¬(Ly / 4 < q 1 ∧ q 1 < 3 * Ly / 4) := by
    rcases hq with h1 | h2 <;> exact fun ⟨ha, hb⟩ ↦ by linarith
  simp only [shearDisplacement2D_apply, hnot, ↓reduceIte]; rfl

/-- Three-dimensional quadrupole-dislocation initial displacement field
`u(x, y, z) = (∓ (ax / Lx) x, ∓ (ay / Ly) y, 0)` on the slab `Lz / 4 < z < 3 Lz / 4` and its
complement. -/
noncomputable def shearDisplacement3D (Lx Ly Lz ax ay : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if Lz / 4 < r 2 ∧ r 2 < 3 * Lz / 4 then WithLp.toLp 2 ![-(ax / Lx) * r 0, -(ay / Ly) * r 1, 0]
  else WithLp.toLp 2 ![(ax / Lx) * r 0, (ay / Ly) * r 1, 0]

theorem shearDisplacement3D_def (Lx Ly Lz ax ay : ℝ) :
    shearDisplacement3D Lx Ly Lz ax ay = fun r ↦
      if Lz / 4 < r 2 ∧ r 2 < 3 * Lz / 4 then
        WithLp.toLp 2 ![-(ax / Lx) * r 0, -(ay / Ly) * r 1, 0]
      else WithLp.toLp 2 ![(ax / Lx) * r 0, (ay / Ly) * r 1, 0] := by rfl

@[simp] theorem shearDisplacement3D_apply (Lx Ly Lz ax ay : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    shearDisplacement3D Lx Ly Lz ax ay r =
      if Lz / 4 < r 2 ∧ r 2 < 3 * Lz / 4 then
        WithLp.toLp 2 ![-(ax / Lx) * r 0, -(ay / Ly) * r 1, 0]
      else WithLp.toLp 2 ![(ax / Lx) * r 0, (ay / Ly) * r 1, 0] := by rfl

/-- Exact piecewise normal strains `ε_x = ∓ ax / Lx` and `ε_y = ∓ ay / Ly` of `shearDisplacement3D`
on the open inner slab `Lz / 4 < z < 3 Lz / 4` and the open outer slabs
`z < Lz / 4 ∨ 3 Lz / 4 < z`. -/
theorem fderiv_shearDisplacement3D_slab (Lx Ly Lz ax ay : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    ((Lz / 4 < r 2 ∧ r 2 < 3 * Lz / 4) →
      fderiv ℝ (fun q ↦ shearDisplacement3D Lx Ly Lz ax ay q 0) r e₀ = -(ax / Lx) ∧
      fderiv ℝ (fun q ↦ shearDisplacement3D Lx Ly Lz ax ay q 1) r e₁ = -(ay / Ly)) ∧
    ((r 2 < Lz / 4 ∨ 3 * Lz / 4 < r 2) →
      fderiv ℝ (fun q ↦ shearDisplacement3D Lx Ly Lz ax ay q 0) r e₀ = ax / Lx ∧
      fderiv ℝ (fun q ↦ shearDisplacement3D Lx Ly Lz ax ay q 1) r e₁ = ay / Ly) := by
  intro e₀ e₁
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hopen_in : IsOpen {q : EuclideanSpace ℝ (Fin 3) | Lz / 4 < q 2 ∧ q 2 < 3 * Lz / 4} :=
    (isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const)
  have hopen_out : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 2 < Lz / 4 ∨ 3 * Lz / 4 < q 2} :=
    (isOpen_lt hc2 continuous_const).union (isOpen_lt continuous_const hc2)
  have hnot : ∀ q ∈ {q : EuclideanSpace ℝ (Fin 3) | q 2 < Lz / 4 ∨ 3 * Lz / 4 < q 2},
      ¬(Lz / 4 < q 2 ∧ q 2 < 3 * Lz / 4) := fun q hq ↦ by
    rcases hq with h1 | h2 <;> exact fun ⟨ha, hb⟩ ↦ by linarith
  exact ⟨fun hin ↦
      ⟨fderiv_coord_mul_on_open hopen_in hin 0 (-(ax / Lx)) fun q hq ↦ by
          have hq' : Lz / 4 < q 2 ∧ q 2 < 3 * Lz / 4 := hq
          simp only [shearDisplacement3D_apply, hq']; rfl,
       fderiv_coord_mul_on_open hopen_in hin 1 (-(ay / Ly)) fun q hq ↦ by
          have hq' : Lz / 4 < q 2 ∧ q 2 < 3 * Lz / 4 := hq
          simp only [shearDisplacement3D_apply, hq']; rfl⟩,
    fun hout ↦
      ⟨fderiv_coord_mul_on_open hopen_out hout 0 (ax / Lx) fun q hq ↦ by
          simp only [shearDisplacement3D_apply, hnot q hq, ↓reduceIte]; rfl,
       fderiv_coord_mul_on_open hopen_out hout 1 (ay / Ly) fun q hq ↦ by
          simp only [shearDisplacement3D_apply, hnot q hq, ↓reduceIte]; rfl⟩⟩

end Papers.arxiv_2410_22720
