module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Hu, Samuel Q. Van Fleet, Andy T. S.
   Wan, "Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods
   for a Class of Continuity Equations", arXiv:2407.00533, https://arxiv.org/abs/2407.00533,
   DOI: https://doi.org/10.1137/24m1674054. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2407_00533.ContinuumBilinear

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Particle Approximation, Regularized Energies, and Compatibility Condition

Formalizes the particle method, regularized energies, and compatibility condition on
`EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin N × Fin d)` under standard Lean axioms:
empirical particle measures, Gaussian mollifiers (`InformationTheory.isotropicGaussianPDF`),
regularized energies and particle bilinear identities, block-gradient compatibility
(`compatibility_generalRegEnergy`), and unconditional Gaussian-mollifier corollaries for
aggregation-diffusion and Landau particle systems.

## Main declarations

* `particleMeasure`, `gaussianMollifier`, `blobDensity`, `aggDiffRegEnergy`,
  `aggDiffRegEnergy_particle`, `landauRegEnergy`, `landauRegEnergy_particle`
* `hepsLog`, `hepsPower`, `aggDiffVarGrad_particle`, `landauVarGrad_particle`,
  `aggDiffParticleVelocity`, `landauParticleVelocity`
* `aggDiffBilinearMeasure_particle_eq`, `landauBilinearMeasure_particle_eq`
* `stateBlock`, `packParticles`, `particleBlockGradient`, `generalRegEnergy_particle`,
  `compatibility_generalRegEnergy`, `compatibility_aggDiffRegEnergy_log`,
  `compatibility_aggDiffRegEnergy_power`, `compatibility_landauRegEnergy`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.00533`), Section 2
(`\label{sec:Particle method}`, lines 276–394): `\eqref{fparticle}`–`\eqref{eq:heps2}`,
`\eqref{eq:regularE}`, `\label{lem:compCond}` (lines 323–364), and `\label{cor}` (lines 374–385).

## Formalization Notes

The compiled statement of `\label{lem:compCond}` (line 324) assumes global integrability on
`(0, ∞) × ℝ^d × ℝ`, which fails for `G_y = 1 / 2` in `\eqref{eq:EA alt}`. Here
`compatibility_generalRegEnergy` uses spatial dominated integrability, and the Gaussian-mollifier
compatibility corollaries hold unconditionally; see `README.md#formalization-notes` and
`Papers.arxiv_2407_00533.ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00533

open MeasureTheory Filter Topology Set Matrix InformationTheory TauCeti
open scoped InnerProductSpace

local notation "ℝ^(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "ℝ^(" N "," d ")" => EuclideanSpace ℝ (Fin N × Fin d)

variable {d N : ℕ}

/-! ### 1. Empirical Particle Measure and Isotropic Gaussian Mollifier -/

/-- Empirical particle measure `f^N = ∑_p w_p δ(· - x_p)` on `ℝ^d`. -/
noncomputable def particleMeasure (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) : Measure ℝ^(d) :=
  ∑ p : Fin N, ENNReal.ofReal (w p) • Measure.dirac (X p)
/-- Definitional expansion of `particleMeasure`. -/
theorem particleMeasure_def (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) :
    particleMeasure w X = ∑ p : Fin N, ENNReal.ofReal (w p) • Measure.dirac (X p) := rfl
/-- Convolution `(u * μ)(x) = ∫ y, u (x - y) ∂μ` of a kernel `u` with a measure `μ`. -/
noncomputable def measureConv (u : ℝ^(d) → ℝ) (μ : Measure ℝ^(d)) (x : ℝ^(d)) : ℝ :=
  ∫ y, u (x - y) ∂μ
/-- Definitional expansion of `measureConv`. -/
@[simp, grind =] theorem measureConv_apply (u : ℝ^(d) → ℝ) (μ : Measure ℝ^(d)) (x : ℝ^(d)) :
    measureConv u μ x = ∫ y, u (x - y) ∂μ := rfl
/-- Particle convolution `(u * f^N)(x) = ∑_p w_p u(x - x_p)`. -/
noncomputable abbrev particleConv (u : ℝ^(d) → ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d))
    (x : ℝ^(d)) : ℝ := ∑ p : Fin N, w p * u (x - X p)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `particleMeasure w X` is a finite measure on `ℝ^d`. -/
theorem isFiniteMeasure_particleMeasure (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) :
    IsFiniteMeasure (particleMeasure w X) := ⟨by
  rw [particleMeasure, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
/-- Bochner integration against `particleMeasure w X`: `∫ g df^N = ∑_p w_p g(x_p)`. -/
theorem integral_particleMeasure {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (X : Fin N → ℝ^(d))
    (g : ℝ^(d) → ℝ) : ∫ x, g x ∂(particleMeasure w X) = ∑ p : Fin N, w p * g (X p) := by
  rw [particleMeasure_def, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw p), smul_eq_mul]
/-- Convolution of a kernel `u` with `particleMeasure w X`: `(u * f^N)(x) = ∑_p w_p u(x - x_p)`. -/
theorem conv_particleMeasure {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (X : Fin N → ℝ^(d))
    (u : ℝ^(d) → ℝ) (x : ℝ^(d)) :
    ∫ y, u (x - y) ∂(particleMeasure w X) = ∑ p : Fin N, w p * u (x - X p) :=
  integral_particleMeasure hw X (fun y ↦ u (x - y))
/-- Isotropic Gaussian mollifier `φ_ε(x) = (2π ε)^(-d/2) exp(-‖x‖² / (2ε))` on `ℝ^d`. -/
noncomputable abbrev gaussianMollifier (ε : ℝ) (x : ℝ^(d)) : ℝ := isotropicGaussianPDF ε x
/-- Closed-form expression for `gaussianMollifier` when `0 < ε`. -/
theorem gaussianMollifier_apply {ε : ℝ} (hε : 0 < ε) (x : ℝ^(d)) :
    gaussianMollifier ε x = (2 * Real.pi * ε) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * ε)) := by
  simpa [finrank_euclideanSpace_fin] using isotropicGaussianPDF_apply (E := ℝ^(d)) hε x
/-- Evenness of `gaussianMollifier`: `φ_ε(-x) = φ_ε(x)`. -/
theorem gaussianMollifier_neg (ε : ℝ) (x : ℝ^(d)) :
    gaussianMollifier ε (-x) = gaussianMollifier ε x := isotropicGaussianPDF_neg ε x
/-- Strict positivity of `gaussianMollifier` for `0 < ε`. -/
theorem gaussianMollifier_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ^(d)) : 0 < gaussianMollifier ε x :=
  isotropicGaussianPDF_pos hε x
/-- Smoothness (`C^k`) of `gaussianMollifier ε` on `ℝ^d`. -/
theorem contDiff_gaussianMollifier (ε : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (gaussianMollifier ε : ℝ^(d) → ℝ) := contDiff_isotropicGaussianPDF ε
/-- Unit mass of `gaussianMollifier ε` for `0 < ε`. -/
theorem integral_gaussianMollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ^(d), gaussianMollifier ε x = 1 := integral_isotropicGaussianPDF hε
/-- Even functions on `ℝ^d` have odd gradients: `∇v(-x) = -∇v(x)`. -/
theorem gradient_neg_of_even {v : ℝ^(d) → ℝ} (hv : ∀ x, v (-x) = v x) (x : ℝ^(d)) :
    gradient v (-x) = -gradient v x := by
  have h := gradient_comp_linearIsometryEquiv_right (LinearIsometryEquiv.neg ℝ (E := ℝ^(d))) v x
  rw [show v ∘ (LinearIsometryEquiv.neg ℝ (E := ℝ^(d))) = v from funext hv] at h
  exact (neg_neg _).symm.trans (congrArg Neg.neg h.symm)
/-- Even functions on `ℝ^d` have vanishing gradient at the origin: `∇v(0) = 0`. -/
theorem gradient_zero_of_even {v : ℝ^(d) → ℝ} (hv : ∀ x, v (-x) = v x) : gradient v 0 = 0 := by
  have h := gradient_neg_of_even hv (0 : ℝ^(d)); rw [neg_zero] at h
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h :
    (2 : ℝ) • gradient v 0 = 0)).resolve_left two_ne_zero
/-- Exact gradient of `gaussianMollifier` for `0 < ε`: `∇φ_ε(x) = -(ε⁻¹ * φ_ε(x)) • x`. -/
theorem gradient_gaussianMollifier {ε : ℝ} (hε : 0 < ε) (x : ℝ^(d)) :
    gradient (gaussianMollifier ε) x = -(ε⁻¹ * gaussianMollifier ε x) • x := by
  have hpos := gaussianMollifier_pos hε x
  have hmul := congrArg (fun L : StrongDual ℝ ℝ^(d) ↦ gaussianMollifier ε x • L) <|
    (((contDiff_gaussianMollifier ε (k := 1)).differentiable one_ne_zero x).hasFDerivAt.log
      hpos.ne').fderiv.symm.trans (fderiv_log_isotropicGaussianPDF hε x)
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, smul_smul, mul_neg, mul_comm] at hmul
  rw [gradient, hmul, map_smul]
  exact congrArg _ ((InnerProductSpace.toDual ℝ ℝ^(d)).symm_apply_apply x)
/-- The Gaussian mollifier has zero gradient at the origin for every `ε : ℝ`. -/
theorem gradient_gaussianMollifier_zero (ε : ℝ) : gradient (gaussianMollifier ε) (0 : ℝ^(d)) = 0 :=
  gradient_zero_of_even (gaussianMollifier_neg ε)
/-- Every translate of the Gaussian mollifier gradient has integral zero for `0 < ε`. -/
theorem integral_gradient_gaussianMollifier_sub {ε : ℝ} (hε : 0 < ε) (z : ℝ^(d)) :
    ∫ x : ℝ^(d), gradient (gaussianMollifier ε) (z - x) = 0 := by
  rw [integral_sub_left_eq_self (gradient (gaussianMollifier ε)) volume z,
    show gradient (gaussianMollifier ε) = fun y : ℝ^(d) ↦ (-ε⁻¹) • (gaussianMollifier ε y • y) from
      funext fun y ↦ by rw [gradient_gaussianMollifier hε y, smul_smul]; ring_nf,
    integral_smul, ← densityFirstMoment_def, densityFirstMoment_isotropicGaussianPDF, smul_zero]

/-! ### 2. Regularized Energies, Particle Velocities, and Particle Bilinear Forms -/

/-- Regularized blob density `(f^N * φ_ε)(x) = ∑_p w_p φ_ε(x - x_p)`. -/
noncomputable def blobDensity (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (x : ℝ^(d)) : ℝ :=
  ∑ p : Fin N, w p * gaussianMollifier ε (x - X p)
/-- Definitional expansion of `blobDensity`. -/
theorem blobDensity_def (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (x : ℝ^(d)) :
    blobDensity ε w X x = ∑ p : Fin N, w p * gaussianMollifier ε (x - X p) := rfl
/-- `blobDensity` coincides with `measureConv (gaussianMollifier ε) (particleMeasure w X)`. -/
theorem blobDensity_eq_measureConv (ε : ℝ) {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p)
    (X : Fin N → ℝ^(d)) (x : ℝ^(d)) :
    measureConv (gaussianMollifier ε) (particleMeasure w X) x = blobDensity ε w X x :=
  conv_particleMeasure hw X (gaussianMollifier ε) x
/-- Nonnegativity of `blobDensity` for nonnegative weights. -/
theorem blobDensity_nonneg (ε : ℝ) {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (X : Fin N → ℝ^(d))
    (x : ℝ^(d)) : 0 ≤ blobDensity ε w X x :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (isotropicGaussianPDF_nonneg ε _)
/-- Strict positivity of `blobDensity` for `0 < ε`, nonnegative weights, and some `w p₀ > 0`. -/
theorem blobDensity_pos {ε : ℝ} (hε : 0 < ε) {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hpos : ∃ p₀ : Fin N, 0 < w p₀) (X : Fin N → ℝ^(d)) (x : ℝ^(d)) : 0 < blobDensity ε w X x := by
  obtain ⟨p₀, hp₀⟩ := hpos
  exact (mul_pos hp₀ (gaussianMollifier_pos hε (x - X p₀))).trans_le <| Finset.single_le_sum
    (f := fun p ↦ w p * gaussianMollifier ε (x - X p))
    (fun p _ ↦ mul_nonneg (hw p) (isotropicGaussianPDF_nonneg ε _)) (Finset.mem_univ p₀)
/-- Smoothness (`C^k`) of `blobDensity ε w X`. -/
theorem contDiff_blobDensity (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (blobDensity ε w X) := ContDiff.sum fun _ _ ↦
  contDiff_const.mul ((contDiff_gaussianMollifier ε).comp (contDiff_id.sub contDiff_const))
private lemma continuous_blobDensity (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) :
    Continuous (blobDensity ε w X) := (contDiff_blobDensity ε w X (k := 1)).continuous

/-- Measure-level regularized aggregation-diffusion energy functional `E_A^ε[μ]`. -/
noncomputable def aggDiffRegEnergy (Htilde : ℝ → ℝ) (V W : ℝ^(d) → ℝ) (ε : ℝ)
    (μ : Measure ℝ^(d)) : ℝ :=
  (∫ x, Htilde (measureConv (gaussianMollifier ε) μ x)) + (∫ x, V x ∂μ) +
    (1 / 2 : ℝ) * ∫ x, measureConv W μ x ∂μ
/-- Particle-evaluated regularized aggregation-diffusion energy `E_A^ε(X)`. -/
noncomputable def aggDiffRegEnergy_particle (Htilde : ℝ → ℝ) (V W : ℝ^(d) → ℝ) (ε : ℝ)
    (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) : ℝ :=
  (∫ x, Htilde (blobDensity ε w X x)) + (∑ p : Fin N, w p * V (X p)) +
    (1 / 2 : ℝ) * ∑ p : Fin N, ∑ q : Fin N, w p * w q * W (X p - X q)
/-- Evaluating `aggDiffRegEnergy` on `particleMeasure w X` yields `aggDiffRegEnergy_particle`. -/
theorem aggDiffRegEnergy_particleMeasure (Htilde : ℝ → ℝ) (V W : ℝ^(d) → ℝ) (ε : ℝ)
    {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (X : Fin N → ℝ^(d)) :
    aggDiffRegEnergy Htilde V W ε (particleMeasure w X) =
      aggDiffRegEnergy_particle Htilde V W ε w X := by
  simp only [aggDiffRegEnergy, aggDiffRegEnergy_particle, blobDensity_eq_measureConv ε hw,
    integral_particleMeasure hw, measureConv_apply, Finset.mul_sum]
  congr 2; funext p; exact Finset.sum_congr rfl fun q _ ↦ by ring
/-- Measure-level regularized Boltzmann entropy `E_L^ε[μ]`. -/
noncomputable def landauRegEnergy (ε : ℝ) (μ : Measure ℝ^(d)) : ℝ :=
  ∫ x, measureConv (gaussianMollifier ε) μ x * Real.log (measureConv (gaussianMollifier ε) μ x)
/-- Particle-evaluated regularized Boltzmann entropy `E_L^ε(X)`. -/
noncomputable def landauRegEnergy_particle (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) : ℝ :=
  ∫ x, blobDensity ε w X x * Real.log (blobDensity ε w X x)
/-- Evaluating `landauRegEnergy` on `particleMeasure w X` yields `landauRegEnergy_particle`. -/
theorem landauRegEnergy_particleMeasure (ε : ℝ) {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p)
    (X : Fin N → ℝ^(d)) :
    landauRegEnergy ε (particleMeasure w X) = landauRegEnergy_particle ε w X := by
  simp only [landauRegEnergy, landauRegEnergy_particle, blobDensity_eq_measureConv ε hw]
/-- Logarithmic internal-energy gradient term `h^ε(z)` for `H(f) = f log f`. -/
noncomputable def hepsLog (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (z : ℝ^(d)) : ℝ^(d) :=
  ∫ x, Real.log (blobDensity ε w X x) • gradient (gaussianMollifier ε) (z - x)
/-- Power-law internal-energy gradient term `h^ε(z)` for `H(f) = f^m / (m - 1)`. -/
noncomputable def hepsPower (m ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (z : ℝ^(d)) : ℝ^(d) :=
  (m / (m - 1)) • ∫ x, (blobDensity ε w X x) ^ (m - 1) • gradient (gaussianMollifier ε) (z - x)
/-- Explicit particle variational gradient `∇(δE_A^ε / δf)[f^N](z)` for aggregation-diffusion. -/
noncomputable def aggDiffVarGrad_particle (hε : ℝ^(d) → ℝ^(d)) (V W : ℝ^(d) → ℝ)
    (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (z : ℝ^(d)) : ℝ^(d) :=
  hε z + gradient V z + ∑ q : Fin N, w q • gradient W (z - X q)
/-- Explicit particle variational gradient `∇(δE_L^ε / δf)[f^N](z)` for the Landau equation. -/
noncomputable def landauVarGrad_particle (ε : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d))
    (z : ℝ^(d)) : ℝ^(d) := hepsLog ε w X z
/-- Particle velocity field `U_A[f^N](z) = -∇(δE_A^ε / δf)[f^N](z)` for aggregation-diffusion. -/
noncomputable def aggDiffParticleVelocity (g : ℝ^(d) → ℝ^(d)) (z : ℝ^(d)) : ℝ^(d) := -g z
/-- Particle velocity field `U_L[f^N](z)` for the regularized Landau particle method. -/
noncomputable def landauParticleVelocity (C γ : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d))
    (varGrad : ℝ^(d) → ℝ^(d)) (z : ℝ^(d)) : ℝ^(d) :=
  -∑ q : Fin N, w q • (landauKernelMatrix C γ (z - X q)).toEuclideanLin (varGrad z - varGrad (X q))
/-- Measure-level aggregation-diffusion bilinear form `B_A[μ](φ, ψ) = -∫ ⟪∇φ, ∇ψ⟫ dμ`. -/
noncomputable def aggDiffBilinearMeasure (μ : Measure ℝ^(d)) (φ ψ : ℝ^(d) → ℝ) : ℝ :=
  -∫ x, ⟪gradient φ x, gradient ψ x⟫_ℝ ∂μ
/-- Measure-level Landau bilinear form `B_L[μ](φ, ψ)`. -/
noncomputable def landauBilinearMeasure (C γ : ℝ) (μ : Measure ℝ^(d)) (φ ψ : ℝ^(d) → ℝ) : ℝ :=
  -∫ p : ℝ^(d) × ℝ^(d), ⟪gradient φ p.1, (landauKernelMatrix C γ (p.1 - p.2)).toEuclideanLin
    (gradient ψ p.1 - gradient ψ p.2)⟫_ℝ ∂(μ.prod μ)

section ParticleBilinear
variable {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (X : Fin N → ℝ^(d)) (φ ψ : ℝ^(d) → ℝ)
include hw
/-- Particle bilinear identity for aggregation-diffusion: `B_A[f^N](φ, ψ) = ∫ ⟪∇φ, U_A⟫ df^N`. -/
theorem aggDiffBilinearMeasure_particle_eq :
    aggDiffBilinearMeasure (particleMeasure w X) φ ψ =
      ∫ x, ⟪gradient φ x, aggDiffParticleVelocity (gradient ψ) x⟫_ℝ ∂(particleMeasure w X) := by
  simp only [aggDiffBilinearMeasure, aggDiffParticleVelocity, integral_particleMeasure hw,
    inner_neg_right, mul_neg, Finset.sum_neg_distrib]
/-- Explicit double-sum expansion of `landauBilinearMeasure` on `particleMeasure w X`. -/
theorem landauBilinearMeasure_particle (C γ : ℝ) :
    landauBilinearMeasure C γ (particleMeasure w X) φ ψ =
      -∑ p : Fin N, ∑ q : Fin N, w p * w q * ⟪gradient φ (X p),
        (landauKernelMatrix C γ (X p - X q)).toEuclideanLin
          (gradient ψ (X p) - gradient ψ (X q))⟫_ℝ := by
  let _ := isFiniteMeasure_particleMeasure w X
  have hprod : (particleMeasure w X).prod (particleMeasure w X) =
      ∑ p : Fin N × Fin N, ENNReal.ofReal (w p.1 * w p.2) • Measure.dirac (X p.1, X p.2) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    simp only [particleMeasure, finset_sum_measure_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht, Measure.dirac_apply' _ (hs.prod ht),
      indicator, mem_prod, Pi.one_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun pq _ ↦ by
      rw [ENNReal.ofReal_mul (hw pq.1)]
      by_cases hp : X pq.1 ∈ s <;> by_cases hq : X pq.2 ∈ t <;> simp [hp, hq]
  rw [landauBilinearMeasure, hprod, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg (hw p) (hw q)),
      smul_eq_mul]
/-- Particle bilinear identity for the Landau equation: `B_L[f^N](φ, ψ) = ∫ ⟪∇φ, U_L⟫ df^N`. -/
theorem landauBilinearMeasure_particle_eq (C γ : ℝ) :
    landauBilinearMeasure C γ (particleMeasure w X) φ ψ =
      ∫ x, ⟪gradient φ x, landauParticleVelocity C γ w X (gradient ψ) x⟫_ℝ
        ∂(particleMeasure w X) := by
  rw [landauBilinearMeasure_particle hw X φ ψ C γ, integral_particleMeasure hw]
  simp only [landauParticleVelocity, inner_neg_right, inner_sum, real_inner_smul_right,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
end ParticleBilinear

/-! ### 3. Block-Gradient Infrastructure and General Compatibility Theorem -/

/-- Extract the `p`-th particle coordinate block from `EuclideanSpace ℝ (Fin N × Fin d)`. -/
def stateBlock (X : ℝ^(N,d)) (p : Fin N) : ℝ^(d) := WithLp.toLp 2 fun i ↦ X (p, i)
/-- Pack `N` particle positions in `ℝ^d` into `EuclideanSpace ℝ (Fin N × Fin d)`. -/
def packParticles (X : Fin N → ℝ^(d)) : ℝ^(N,d) := WithLp.toLp 2 fun pi ↦ X pi.1 pi.2
/-- Coordinate evaluation of `stateBlock`. -/
@[simp, grind =] theorem stateBlock_apply (X : ℝ^(N,d)) (p : Fin N) (i : Fin d) :
    stateBlock X p i = X (p, i) := rfl
/-- Coordinate evaluation of `packParticles`. -/
@[simp, grind =] theorem packParticles_apply (X : Fin N → ℝ^(d)) (p : Fin N) (i : Fin d) :
    packParticles X (p, i) = X p i := rfl
/-- Left inverse `stateBlock ∘ packParticles = id`. -/
@[simp] theorem stateBlock_packParticles (X : Fin N → ℝ^(d)) :
    stateBlock (packParticles X) = X := by ext p i; rfl
/-- Right inverse `packParticles ∘ stateBlock = id`. -/
@[simp] theorem packParticles_stateBlock (X : ℝ^(N,d)) :
    packParticles (stateBlock X) = X := by ext ⟨p, i⟩; rfl
/-- Continuous linear projection onto the `p`-th particle block. -/
noncomputable def blockProj (p : Fin N) : ℝ^(N,d) →L[ℝ] ℝ^(d) := LinearMap.toContinuousLinearMap
  { toFun := (stateBlock · p), map_add' := fun _ _ ↦ by ext i; rfl,
    map_smul' := fun _ _ ↦ by ext i; rfl }
/-- Continuous linear embedding of a single particle vector into the `p`-th block. -/
noncomputable def blockEmbed (p : Fin N) : ℝ^(d) →L[ℝ] ℝ^(N,d) := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ WithLp.toLp 2 fun pi : Fin N × Fin d ↦ if pi.1 = p then v pi.2 else 0
    map_add' := fun v w ↦ by ext ⟨q, i⟩; by_cases h : q = p <;> simp [h]
    map_smul' := fun c v ↦ by ext ⟨q, i⟩; by_cases h : q = p <;> simp [h] }

private lemma blockEmbed_apply (p : Fin N) (v : ℝ^(d)) (q : Fin N) (i : Fin d) :
    blockEmbed p v (q, i) = if q = p then v i else 0 := rfl
private lemma blockProj_packParticles (g : Fin N → ℝ^(d)) (p : Fin N) :
    blockProj p (packParticles g) = g p := by ext i; rfl
private lemma blockProj_blockEmbed (p q : Fin N) (v : ℝ^(d)) :
    blockProj p (blockEmbed q v) = if p = q then v else 0 := by
  ext i; by_cases h : p = q <;> simp [blockProj, blockEmbed_apply, h]
private lemma inner_blockEmbed_left (p : Fin N) (v : ℝ^(d)) (Y : ℝ^(N,d)) :
    ⟪blockEmbed p v, Y⟫_ℝ = ⟪v, stateBlock Y p⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [blockEmbed_apply]
  · intro q _ hqp; exact Finset.sum_eq_zero fun i _ ↦ by simp [blockEmbed_apply, hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp
private lemma packParticles_eq_sum_blockEmbed (g : Fin N → ℝ^(d)) :
    packParticles g = ∑ p : Fin N, blockEmbed p (g p) := by
  rw [← packParticles_stateBlock (∑ p : Fin N, blockEmbed p (g p))]
  congr 1; funext q; change g q = blockProj q _; simp [map_sum, blockProj_blockEmbed]
private lemma norm_packParticles_le_sum (g : Fin N → ℝ^(d)) :
    ‖packParticles g‖ ≤ ∑ p : Fin N, ‖g p‖ := by
  rw [packParticles_eq_sum_blockEmbed]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
  have hsq : ‖blockEmbed p (g p)‖ ^ 2 = ‖g p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_blockEmbed_left]
    congr 1; ext i; simp [blockEmbed_apply]
  nlinarith [norm_nonneg (blockEmbed p (g p)), norm_nonneg (g p)]

/-- The `p`-th particle gradient block `∇_{x_p} Φ(x_1, ..., x_N)` of `Φ : (Fin N → ℝ^d) → ℝ`. -/
noncomputable def particleBlockGradient (Φ : (Fin N → ℝ^(d)) → ℝ)
    (X : Fin N → ℝ^(d)) (p : Fin N) : ℝ^(d) :=
  gradient (fun z : ℝ^(d) ↦ Φ (Function.update X p z)) (X p)
/-- `particleBlockGradient` equals the `p`-th block of the full gradient `∇ Φ` on `ℝ^(N,d)`. -/
theorem stateBlock_gradient_eq_particleBlockGradient {Φ : (Fin N → ℝ^(d)) → ℝ} {X : ℝ^(N,d)}
    (hΦ : DifferentiableAt ℝ (fun Y : ℝ^(N,d) ↦ Φ (stateBlock Y)) X) (p : Fin N) :
    stateBlock (gradient (fun Y : ℝ^(N,d) ↦ Φ (stateBlock Y)) X) p =
      particleBlockGradient Φ (stateBlock X) p := by
  let ψ : ℝ^(d) → ℝ^(N,d) := fun z ↦ X + blockEmbed p (z - stateBlock X p)
  have hψ : HasFDerivAt ψ (blockEmbed p) (stateBlock X p) := by
    simpa [ψ] using ((blockEmbed p).hasFDerivAt.comp (stateBlock X p)
      ((hasFDerivAt_id (stateBlock X p)).sub_const (stateBlock X p))).const_add X
  refine (show HasGradientAt (fun z ↦ Φ (Function.update (stateBlock X) p z))
      (stateBlock (gradient (fun Y : ℝ^(N,d) ↦ Φ (stateBlock Y)) X) p) (stateBlock X p) by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((((by simpa [ψ] using hΦ.hasGradientAt.hasFDerivAt : HasFDerivAt
        (fun Y ↦ Φ (stateBlock Y)) _ (ψ (stateBlock X p))).comp _ hψ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Function.comp_apply]; congr 1; ext q i
        by_cases h : q = p <;> simp [ψ, blockEmbed_apply, h])).congr_fderiv ?_)
    ext v; simp only [ContinuousLinearMap.comp_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm, inner_blockEmbed_left, real_inner_comm]).gradient.symm
/-- Full gradient `packParticles g` yields `particleBlockGradient Φ X p = g p`. -/
theorem particleBlockGradient_eq_of_hasGradientAt {Φ : (Fin N → ℝ^(d)) → ℝ} {X g : Fin N → ℝ^(d)}
    (hΦ : HasGradientAt (fun Y : ℝ^(N,d) ↦ Φ (stateBlock Y)) (packParticles g) (packParticles X))
    (p : Fin N) : particleBlockGradient Φ X p = g p := by
  have h := stateBlock_gradient_eq_particleBlockGradient hΦ.differentiableAt p
  rw [hΦ.gradient, stateBlock_packParticles] at h; exact h.symm

section GradHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma hasGradientAt_congr {f : H → ℝ} {g₁ g₂ x : H} (h : HasGradientAt f g₁ x)
    (heq : g₁ = g₂) : HasGradientAt f g₂ x := heq ▸ h
private lemma hasGradientAt_add' {f g : H → ℝ} {f' g' x : H} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt
private lemma hasGradientAt_const_mul' {f : H → ℝ} {f' x : H} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c
private lemma hasGradientAt_sum' {ι : Type*} (s : Finset ι) {f : ι → H → ℝ} {f' : ι → H} {x : H}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
private lemma hasGradientAt_integral_of_dominated [FiniteDimensional ℝ H]
    {F : H → ℝ^(d) → ℝ} {g : H → ℝ^(d) → H} {x₀ : H} {s : Set H} {bound : ℝ^(d) → ℝ}
    (hs : s ∈ 𝓝 x₀) (hF_meas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (F y) volume)
    (hF_int : Integrable (F x₀) volume) (hg_meas : AEStronglyMeasurable (g x₀) volume)
    (h_bound : ∀ᵐ x, ∀ y ∈ s, ‖g y x‖ ≤ bound x) (hb_int : Integrable bound volume)
    (h_grad : ∀ᵐ x, ∀ y ∈ s, HasGradientAt (F · x) (g y x) y) :
    HasGradientAt (fun y ↦ ∫ x, F y x) (∫ x, g x₀ x) x₀ := by
  let φ := InnerProductSpace.toDual ℝ H
  have hg_int := hb_int.mono' hg_meas (h_bound.mono fun x hx ↦ hx x₀ (mem_of_mem_nhds hs))
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := fun y x ↦ φ (g y x))
    hs hF_meas hF_int (φ.continuous.comp_aestronglyMeasurable hg_meas)
    (h_bound.mono fun x hx y hy ↦ by simpa [φ.norm_map] using hx y hy)
    hb_int (h_grad.mono fun x hx y hy ↦ (hx y hy).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hfd.congr_fderiv (φ.toContinuousLinearMap.integral_comp_comm hg_int)
end GradHelpers

private lemma hasGradientAt_comp_sub_const {u : ℝ^(d) → ℝ} (hu : Differentiable ℝ u) (a x : ℝ^(d)) :
    HasGradientAt (fun z ↦ u (z - a)) (gradient u (x - a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [Function.comp_def] using
    (hu (x - a)).hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
private lemma hasGradientAt_comp_sub_blockProj {u : ℝ^(d) → ℝ} (hu_even : ∀ z, u (-z) = u z)
    (hu_diff : Differentiable ℝ u) (x : ℝ^(d)) (q : Fin N) (Y : ℝ^(N,d)) :
    HasGradientAt (fun Z : ℝ^(N,d) ↦ u (x - stateBlock Z q))
      (blockEmbed q (gradient u (stateBlock Y q - x))) Y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hu_diff _).hasGradientAt.hasFDerivAt.comp Y
    ((blockProj q).hasFDerivAt.const_sub x)).congr_fderiv ?_
  ext V; have hneg : gradient u (stateBlock Y q - x) = -gradient u (x - stateBlock Y q) := by
    simpa [neg_sub] using gradient_neg_of_even hu_even (x - stateBlock Y q)
  simp [InnerProductSpace.toDual_apply_apply, hneg, inner_blockEmbed_left, blockProj]
private lemma hasGradientAt_comp_blockProj_sub {v : ℝ^(d) → ℝ} (hv_diff : Differentiable ℝ v)
    (q r : Fin N) (Y : ℝ^(N,d)) :
    HasGradientAt (fun Z : ℝ^(N,d) ↦ v (stateBlock Z q - stateBlock Z r))
      (blockEmbed q (gradient v (stateBlock Y q - stateBlock Y r)) -
        blockEmbed r (gradient v (stateBlock Y q - stateBlock Y r))) Y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hv_diff _).hasGradientAt.hasFDerivAt.comp Y
    ((blockProj q).hasFDerivAt.sub (blockProj r).hasFDerivAt)).congr_fderiv ?_
  ext V; simp [InnerProductSpace.toDual_apply_apply, inner_blockEmbed_left, blockProj]
private lemma fderiv_uncurry_apply {G G_y : ℝ^(d) → ℝ → ℝ}
    (hG : Differentiable ℝ (Function.uncurry G))
    (hG_y : ∀ z y, HasDerivAt (G z) (G_y z y) y) (z₀ : ℝ^(d)) (y₀ : ℝ) (dx : ℝ^(d)) (dy : ℝ) :
    fderiv ℝ (Function.uncurry G) (z₀, y₀) (dx, dy) =
      ⟪gradient (fun z ↦ G z y₀) z₀, dx⟫_ℝ + G_y z₀ y₀ * dy := by
  have hL := (hG (z₀, y₀)).hasFDerivAt
  have h1 := hL.comp z₀ ((hasFDerivAt_id (𝕜 := ℝ) z₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) y₀ z₀))
  have h2 : HasDerivAt (G z₀) (fderiv ℝ (Function.uncurry G) (z₀, y₀) (0, 1)) y₀ :=
    hL.comp_hasDerivAt y₀ ((hasDerivAt_const y₀ z₀).prodMk (hasDerivAt_id y₀))
  have hx : fderiv ℝ (Function.uncurry G) (z₀, y₀) (dx, 0) = ⟪gradient (G · y₀) z₀, dx⟫_ℝ := by
    simpa [toDual_gradient, InnerProductSpace.toDual_apply_apply, Function.comp_def] using
      (congrArg (fun L : StrongDual ℝ ℝ^(d) ↦ L dx) h1.fderiv).symm
  rw [show (dx, dy) = (dx, (0 : ℝ)) + dy • ((0 : ℝ^(d)), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, hx, h2.unique (hG_y z₀ y₀), smul_eq_mul, mul_comm]

/-- Measure-level general regularized energy functional `E[μ](t)`. -/
noncomputable def generalRegEnergy (u v : ℝ^(d) → ℝ) (F G : ℝ → ℝ^(d) → ℝ → ℝ) (t : ℝ)
    (μ : Measure ℝ^(d)) : ℝ :=
  (∫ x, F t x (measureConv u μ x)) + ∫ x, G t x (measureConv v μ x) ∂μ
/-- Particle-evaluated general regularized energy functional `E[f^N](X)`. -/
noncomputable def generalRegEnergy_particle (u v : ℝ^(d) → ℝ) (F G : ℝ → ℝ^(d) → ℝ → ℝ) (t : ℝ)
    (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) : ℝ :=
  (∫ x, F t x (particleConv u w X x)) + ∑ q : Fin N, w q * G t (X q) (particleConv v w X (X q))
/-- Evaluating `generalRegEnergy` at `particleMeasure w X` yields `generalRegEnergy_particle`. -/
theorem generalRegEnergy_particleMeasure (u v : ℝ^(d) → ℝ) (F G : ℝ → ℝ^(d) → ℝ → ℝ) (t : ℝ)
    {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (X : Fin N → ℝ^(d)) :
    generalRegEnergy u v F G t (particleMeasure w X) =
      generalRegEnergy_particle u v F G t w X := by
  simp only [generalRegEnergy, generalRegEnergy_particle, particleConv, measureConv_apply,
    integral_particleMeasure hw]
/-- Particle-evaluated variational derivative `(δE / δf)[f^N](x)` of the general energy. -/
noncomputable def generalVarDeriv (u v : ℝ^(d) → ℝ) (F_y G G_y : ℝ → ℝ^(d) → ℝ → ℝ) (t : ℝ)
    (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (x : ℝ^(d)) : ℝ :=
  (∫ y, F_y t y (particleConv u w X y) * u (x - y)) +
    (∑ q : Fin N, w q * G_y t (X q) (particleConv v w X (X q)) * v (x - X q)) +
    G t x (particleConv v w X x)
/-- Diagonal cancellation in the general compatibility sums via `gradient_zero_of_even`:
the full sums agree with the punctured sums over `r ≠ p` and `q ≠ p`. -/
theorem compatibility_sums_eq_punctured {v : ℝ^(d) → ℝ} (hv_even : ∀ z, v (-z) = v z)
    (G_y : ℝ → ℝ^(d) → ℝ → ℝ) (t : ℝ) (w : Fin N → ℝ) (X : Fin N → ℝ^(d)) (p : Fin N) :
    (∑ r : Fin N, w r • gradient v (X p - X r) =
      ∑ r ∈ Finset.univ.erase p, w r • gradient v (X p - X r)) ∧
    (∑ q : Fin N, (w q * G_y t (X q) (particleConv v w X (X q))) • gradient v (X p - X q) =
      ∑ q ∈ Finset.univ.erase p,
        (w q * G_y t (X q) (particleConv v w X (X q))) • gradient v (X p - X q)) := by
  constructor <;> rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), sub_self,
    gradient_zero_of_even hv_even, smul_zero, zero_add]

section GeneralCompatibility
variable {u v : ℝ^(d) → ℝ} {F F_y G G_y : ℝ → ℝ^(d) → ℝ → ℝ} {t : ℝ} {w : Fin N → ℝ}
  {X : Fin N → ℝ^(d)} {sX : Set ℝ^(N,d)} {boundX : ℝ^(d) → ℝ}
  (hu_even : ∀ z, u (-z) = u z) (hv_even : ∀ z, v (-z) = v z)
  (hu_diff : Differentiable ℝ u) (hv_diff : Differentiable ℝ v)
  (hG_diff : Differentiable ℝ (Function.uncurry (G t)))
  (hG_y : ∀ z y, HasDerivAt (G t z) (G_y t z y) y) (hsX : sX ∈ 𝓝 (packParticles X))
  (hF_meas : ∀ᶠ Y in 𝓝 (packParticles X),
    AEStronglyMeasurable (fun x ↦ F t x (particleConv u w (stateBlock Y) x)) volume)
  (hF_int : Integrable (fun x ↦ F t x (particleConv u w X x)) volume)
  (hF_diff : ∀ᵐ x, ∀ Y ∈ sX, HasDerivAt (F t x) (F_y t x (particleConv u w (stateBlock Y) x))
    (particleConv u w (stateBlock Y) x))
  (hFy_meas : AEStronglyMeasurable (fun x ↦ packParticles fun p : Fin N ↦
    (w p * F_y t x (particleConv u w X x)) • gradient u (X p - x)) volume)
  (h_boundX : ∀ᵐ x, ∀ Y ∈ sX, ‖packParticles fun p : Fin N ↦
    (w p * F_y t x (particleConv u w (stateBlock Y) x)) •
      gradient u (stateBlock Y p - x)‖ ≤ boundX x)
  (hbX_int : Integrable boundX volume)
include hu_even hv_even hu_diff hv_diff hG_diff hG_y hsX hF_meas hF_int hF_diff hFy_meas h_boundX
  hbX_int

/-- Full gradient on `ℝ^(N,d)` of `generalRegEnergy_particle`. -/
theorem hasGradientAt_generalRegEnergy_particle :
    HasGradientAt (fun Y : ℝ^(N,d) ↦ generalRegEnergy_particle u v F G t w (stateBlock Y))
      (packParticles fun p : Fin N ↦
        w p • ((∫ x, F_y t x (particleConv u w X x) • gradient u (X p - x)) +
          gradient (fun z ↦ G t z (particleConv v w X (X p))) (X p) +
          G_y t (X p) (particleConv v w X (X p)) • (∑ r : Fin N, w r • gradient v (X p - X r)) +
          ∑ q : Fin N, (w q * G_y t (X q) (particleConv v w X (X q))) • gradient v (X p - X q)))
      (packParticles X) := by
  let gF : ℝ^(N,d) → ℝ^(d) → ℝ^(N,d) := fun Y x ↦ packParticles fun p : Fin N ↦
    (w p * F_y t x (particleConv u w (stateBlock Y) x)) • gradient u (stateBlock Y p - x)
  have h1 : HasGradientAt (fun Y : ℝ^(N,d) ↦ ∫ x, F t x (particleConv u w (stateBlock Y) x))
      (packParticles fun p : Fin N ↦
        w p • ∫ x, F_y t x (particleConv u w X x) • gradient u (X p - x)) (packParticles X) := by
    have hgF_int : Integrable (gF (packParticles X)) volume := hbX_int.mono'
      (by simpa [gF] using hFy_meas) (h_boundX.mono fun x hx ↦ hx _ (mem_of_mem_nhds hsX))
    refine hasGradientAt_congr (hasGradientAt_integral_of_dominated hsX hF_meas
      (by simpa using hF_int) (by simpa [gF] using hFy_meas) h_boundX hbX_int
      (hF_diff.mono fun x hx Y hY ↦ by
        have hS := hasGradientAt_sum' Finset.univ fun q _ ↦
          hasGradientAt_const_mul' (w q) (hasGradientAt_comp_sub_blockProj hu_even hu_diff x q Y)
        refine hasGradientAt_congr (HasDerivAt.comp_hasGradientAt
          (g := fun Z : ℝ^(N,d) ↦ particleConv u w (stateBlock Z) x) (hx Y hY) hS) ?_
        simp only [packParticles_eq_sum_blockEmbed, Finset.smul_sum, map_smul, smul_smul,
          mul_comm])) ?_
    rw [← packParticles_stateBlock (∫ x, gF (packParticles X) x)]; congr 1; funext p
    change blockProj p (∫ x, gF (packParticles X) x) = _
    rw [← (blockProj p).integral_comp_comm hgF_int, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [gF, blockProj_packParticles, mul_smul])
  let G_x (q : Fin N) := gradient (fun z ↦ G t z (particleConv v w X (X q))) (X q)
  let G_y' (q : Fin N) := G_y t (X q) (particleConv v w X (X q))
  let g_v (q r : Fin N) := gradient v (X q - X r)
  have h2_term (q : Fin N) : HasGradientAt (fun Y : ℝ^(N,d) ↦
        w q * G t (stateBlock Y q) (particleConv v w (stateBlock Y) (stateBlock Y q)))
      (w q • (blockEmbed q (G_x q) +
        G_y' q • ∑ r : Fin N, w r • (blockEmbed q (g_v q r) - blockEmbed r (g_v q r))))
      (packParticles X) := by
    let B : ℝ^(N,d) → ℝ := fun Y ↦ particleConv v w (stateBlock Y) (stateBlock Y q)
    let gB : ℝ^(N,d) := ∑ r : Fin N, w r • (blockEmbed q (g_v q r) - blockEmbed r (g_v q r))
    have hB : HasGradientAt B gB (packParticles X) := hasGradientAt_congr (hasGradientAt_sum'
      Finset.univ fun r _ ↦ hasGradientAt_const_mul' (w r) (hasGradientAt_comp_blockProj_sub hv_diff
        q r (packParticles X))) (by simp [gB, g_v])
    refine hasGradientAt_const_mul' (w q) ?_; rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hG_diff (X q, B (packParticles X))).hasFDerivAt.comp (packParticles X)
      (by simpa [B] using (blockProj q).hasFDerivAt.prodMk hB.hasFDerivAt)).congr_fderiv ?_
    ext V; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderiv_uncurry_apply hG_diff hG_y, InnerProductSpace.toDual_apply_apply, inner_add_left,
      real_inner_smul_left, inner_blockEmbed_left, B, G_x, G_y', stateBlock_packParticles]; rfl
  refine hasGradientAt_congr
    (hasGradientAt_add' h1 (hasGradientAt_sum' Finset.univ fun q _ ↦ h2_term q)) ?_
  rw [← packParticles_stateBlock (_ + _)]; congr 1; funext p; change blockProj p _ = _
  simp only [map_add, map_sum, map_smul, map_sub, blockProj_packParticles, blockProj_blockEmbed]
  have hterm (q : Fin N) : w q • ((if p = q then G_x q else 0) + G_y' q • ∑ r : Fin N, w r •
      ((if p = q then g_v q r else 0) - (if p = r then g_v q r else 0))) =
      (if p = q then w q • (G_x q + G_y' q • ∑ r : Fin N, w r • g_v q r) else 0) +
      w p • ((w q * G_y' q) • g_v p q) := by
    have hneg : -g_v q p = g_v p q := by
      simpa [g_v, neg_sub] using (gradient_neg_of_even hv_even (X q - X p)).symm
    have hsub : ∑ r : Fin N, w r • ((if p = q then g_v q r else 0) -
          (if p = r then g_v q r else 0)) =
        (if p = q then ∑ r : Fin N, w r • g_v q r else 0) + w p • g_v p q := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, sub_eq_add_neg, ← smul_neg, hneg]
      congr 1; by_cases h : p = q <;> simp [h]
    rw [hsub, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul (w p),
      show w q * G_y' q * w p = w p * (w q * G_y' q) by ring]
    by_cases h : p = q <;> simp [h, smul_add, smul_smul, add_assoc]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.smul_sum, ← smul_add]; congr 1; abel

/-- Compatibility condition: `(w p)⁻¹ • ∇_{x_p} E[f^N](X) = ∇_x (δE / δf)[f^N](x_p)`. -/
theorem compatibility_generalRegEnergy {p : Fin N} {sx : Set ℝ^(d)} {boundx : ℝ^(d) → ℝ}
    (hwp : w p ≠ 0) (hsx : sx ∈ 𝓝 (X p))
    (hvar_meas : ∀ᶠ x in 𝓝 (X p),
      AEStronglyMeasurable (fun y ↦ F_y t y (particleConv u w X y) * u (x - y)) volume)
    (hvar_int : Integrable (fun y ↦ F_y t y (particleConv u w X y) * u (X p - y)) volume)
    (hg_meas : AEStronglyMeasurable
      (fun y ↦ F_y t y (particleConv u w X y) • gradient u (X p - y)) volume)
    (h_boundx : ∀ᵐ y, ∀ x ∈ sx, ‖F_y t y (particleConv u w X y) • gradient u (x - y)‖ ≤ boundx y)
    (hbx_int : Integrable boundx volume) :
    (w p)⁻¹ • particleBlockGradient (generalRegEnergy_particle u v F G t w) X p =
      gradient (generalVarDeriv u v F_y G G_y t w X) (X p) := by
  have hL := particleBlockGradient_eq_of_hasGradientAt
    (hasGradientAt_generalRegEnergy_particle hu_even hv_even hu_diff hv_diff hG_diff hG_y hsX
      hF_meas hF_int hF_diff hFy_meas h_boundX hbX_int) p
  have hR1 := hasGradientAt_integral_of_dominated hsx hvar_meas hvar_int hg_meas h_boundx hbx_int
    (Filter.Eventually.of_forall fun y x _ ↦
      hasGradientAt_const_mul' _ (hasGradientAt_comp_sub_const hu_diff y x))
  have hR2 := hasGradientAt_sum' Finset.univ fun q _ ↦
    hasGradientAt_const_mul' (w q * G_y t (X q) (particleConv v w X (X q)))
      (hasGradientAt_comp_sub_const hv_diff (X q) (X p))
  have hR3 : HasGradientAt (fun x ↦ G t x (particleConv v w X x))
      (gradient (fun z ↦ G t z (particleConv v w X (X p))) (X p) +
        G_y t (X p) (particleConv v w X (X p)) • ∑ r : Fin N, w r • gradient v (X p - X r))
      (X p) := by
    have hB : HasGradientAt (fun x ↦ particleConv v w X x) _ (X p) := hasGradientAt_sum' Finset.univ
      fun r _ ↦ hasGradientAt_const_mul' (w r) (hasGradientAt_comp_sub_const hv_diff (X r) (X p))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hG_diff (X p, _)).hasFDerivAt.comp (X p)
      ((hasFDerivAt_id (X p)).prodMk hB.hasFDerivAt)).congr_fderiv ?_
    ext dx; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderiv_uncurry_apply hG_diff hG_y,
      InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  rw [hL, inv_smul_smul₀ hwp, show gradient (generalVarDeriv u v F_y G G_y t w X) (X p) = _ from
    (hasGradientAt_add' (hasGradientAt_add' hR1 hR2) hR3).gradient]; abel
end GeneralCompatibility

/-! ### 4. Gaussian Domination, Corollaries for `E_A^ε` and `E_L^ε`, and Particle Systems -/

section GaussianDomination

variable {V W : ℝ^(d) → ℝ} {m ε : ℝ} {w : Fin N → ℝ}

private lemma gaussianMollifier_sub_le (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) (x z : ℝ^(d))
    (hz : ‖z‖ ≤ R) : gaussianMollifier ε (x - z) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε)) * heatKernel ε x := by
  have h1 := heatKernel_add_le (half_pos hε) x (-z)
  rw [finrank_euclideanSpace_fin, norm_neg, show 4 * (ε / 2) = 2 * ε by ring,
    show 2 * (ε / 2) = ε by ring, ← sub_eq_add_neg] at h1
  change isotropicGaussianPDF ε (x - z) ≤ _; rw [isotropicGaussianPDF_of_pos hε]
  have : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
  exact h1.trans (by gcongr; exact (heatKernel_pos hε x).le)
private lemma norm_gradient_gaussianMollifier_sub_le (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R)
    (x z : ℝ^(d)) (hz : ‖z‖ ≤ R) : ‖gradient (gaussianMollifier ε) (z - x)‖ ≤
      (ε⁻¹ * (R + 1) * 2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε))) *
        ((1 + ‖x‖) * heatKernel ε x) := by
  rw [gradient_gaussianMollifier hε, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (isotropicGaussianPDF_nonneg ε _)),
    ← neg_sub x z, isotropicGaussianPDF_neg, norm_neg]
  have hsub : ‖x - z‖ ≤ (R + 1) * (1 + ‖x‖) := by have := norm_sub_le x z; nlinarith [norm_nonneg x]
  have := (heatKernel_pos hε x).le
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (gaussianMollifier_sub_le hε hR x z hz)
    (inv_nonneg.mpr hε.le)) hsub (norm_nonneg _) (by positivity)).trans_eq (by ring)
private lemma blobDensity_le_const (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q) (Y : Fin N → ℝ^(d))
    (x : ℝ^(d)) :
    blobDensity ε w Y x ≤ (∑ q : Fin N, w q) * (2 * Real.pi * ε) ^ (-(d : ℝ) / 2) := by
  rw [blobDensity_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (by
    change isotropicGaussianPDF ε _ ≤ _; rw [isotropicGaussianPDF_of_pos hε]
    simpa [finrank_euclideanSpace_fin, show 4 * Real.pi * (ε / 2) = 2 * Real.pi * ε by ring] using
      heatKernel_le (half_pos hε) (x - Y q)) (hw q)
private lemma abs_log_blobDensity_le (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q)
    (hpos : ∃ q₀ : Fin N, 0 < w q₀) (R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ Y : Fin N → ℝ^(d),
      (∀ q, ‖Y q‖ ≤ R) → ∀ x : ℝ^(d), |Real.log (blobDensity ε w Y x)| ≤ A * (1 + ‖x‖) ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hpos
  let c : ℝ := (2 * Real.pi * ε) ^ (-(d : ℝ) / 2); have hc : 0 < c := by positivity
  let M : ℝ := (∑ q : Fin N, w q) * c; let L₀ : ℝ := Real.log (w q₀ * c) - R ^ 2 / ε
  let A : ℝ := max (|Real.log M|) (|L₀| + ε⁻¹)
  have hA_nn : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨A, hA_nn, fun Y hY x ↦ ?_⟩
  have hlower : w q₀ * c * Real.exp (-(‖x‖ ^ 2 + R ^ 2) / ε) ≤ blobDensity ε w Y x := by
    have hnorm : ‖x - Y q₀‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + R ^ 2) := by
      have := norm_sub_le x (Y q₀)
      nlinarith [hY q₀, norm_nonneg (x - Y q₀), norm_nonneg x, sq_nonneg (‖x‖ - R)]
    have hexp : -(‖x‖ ^ 2 + R ^ 2) / ε ≤ -‖x - Y q₀‖ ^ 2 / (2 * ε) := by
      rw [div_le_div_iff₀ hε (by positivity)]; nlinarith
    refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ w q * gaussianMollifier ε (x - Y q))
      (fun q _ ↦ mul_nonneg (hw q) (isotropicGaussianPDF_nonneg ε _)) (Finset.mem_univ q₀))
    rw [gaussianMollifier_apply hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp) hc.le) hq₀.le
  have hlog_hi : Real.log (blobDensity ε w Y x) ≤ Real.log M :=
    Real.log_le_log (blobDensity_pos hε hw ⟨q₀, hq₀⟩ Y x) (blobDensity_le_const hε hw Y x)
  have hlog_lo : L₀ - ε⁻¹ * ‖x‖ ^ 2 ≤ Real.log (blobDensity ε w Y x) := by
    have h := Real.log_le_log (by positivity) hlower
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
    exact (le_of_eq (by dsimp [L₀]; field_simp [hε.ne']; ring)).trans h
  have h1 : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  rw [abs_le]; refine ⟨?_, hlog_hi.trans ((le_abs_self _).trans <|
    (le_max_left _ _).trans (le_mul_of_one_le_right hA_nn h1))⟩
  have hle := mul_le_mul_of_nonneg_right (le_max_right (|Real.log M|) (|L₀| + ε⁻¹))
    (sq_nonneg (1 + ‖x‖))
  rw [add_mul] at hle
  linarith [neg_abs_le L₀, mul_le_mul_of_nonneg_left h1 (abs_nonneg L₀),
    mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)]
private lemma integrable_poly_mul_heatKernel (hε : 0 < ε) (k : ℕ) :
    Integrable (fun x : ℝ^(d) ↦ (1 + ‖x‖) ^ k * heatKernel ε x) volume := by
  obtain ⟨C, -, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ^(d)) hε k
  exact ((integrable_heatKernel (by positivity : 0 < 2 * ε)).const_mul C).mono'
    (((continuous_const.add continuous_norm).pow k).mul
      (contDiff_heatKernel ε (k := 1)).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos hε x).le)]; exact hC x)
private lemma stateBlock_ball_bound (X : Fin N → ℝ^(d)) {Y : ℝ^(N,d)}
    (hY : Y ∈ Metric.ball (packParticles X) 1) (q : Fin N) :
    ‖stateBlock Y q‖ ≤ (∑ r : Fin N, ‖X r‖) + 1 := by
  have hdist : ‖Y - packParticles X‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hY
  have hsq : ‖stateBlock Y q - X q‖ ^ 2 ≤ ‖Y - packParticles X‖ ^ 2 := by
    rw [show stateBlock Y q - X q = stateBlock (Y - packParticles X) q by ext i; rfl,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun p ↦ ∑ i : Fin d, ‖(Y - packParticles X) (p, i)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
  have h3 := norm_add_le (stateBlock Y q - X q) (X q); rw [sub_add_cancel] at h3
  nlinarith [Finset.single_le_sum (fun r _ ↦ norm_nonneg (X r)) (Finset.mem_univ q),
    norm_nonneg (stateBlock Y q - X q), norm_nonneg (Y - packParticles X)]
private lemma continuous_grad_mollifier_sub (ε : ℝ) (z : ℝ^(d)) :
    Continuous fun x : ℝ^(d) ↦ gradient (gaussianMollifier ε) (z - x) :=
  ((contDiff_gaussianMollifier ε (k := 1)).continuous_gradient one_ne_zero).comp
    (continuous_const.sub continuous_id)
private lemma hepsLog_eq_add_one (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q)
    (hpos : ∃ q₀ : Fin N, 0 < w q₀) (X : Fin N → ℝ^(d)) (z : ℝ^(d)) :
    ∫ x, (Real.log (blobDensity ε w X x) + 1) • gradient (gaussianMollifier ε) (z - x) =
      hepsLog ε w X z := by
  let R : ℝ := (∑ r : Fin N, ‖X r‖) + ‖z‖ + 1; have hR : 0 ≤ R := by positivity
  obtain ⟨A, hA_nn, hA⟩ := abs_log_blobDensity_le hε hw hpos R
  have hX_le : ∀ q, ‖X q‖ ≤ R := fun q ↦ by
    linarith [Finset.single_le_sum (fun r _ ↦ norm_nonneg (X r)) (Finset.mem_univ q), norm_nonneg z]
  have hz_le : ‖z‖ ≤ R := by linarith [Finset.sum_nonneg (s := .univ) fun r _ ↦ norm_nonneg (X r)]
  let Cg : ℝ := ε⁻¹ * (R + 1) * 2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε))
  have hcl := (continuous_blobDensity ε w X).log fun x ↦ (blobDensity_pos hε hw hpos X x).ne'
  have hint_log : Integrable
      (fun x ↦ Real.log (blobDensity ε w X x) • gradient (gaussianMollifier ε) (z - x)) volume :=
    ((integrable_poly_mul_heatKernel hε 3).const_mul (A * Cg)).mono'
      (hcl.smul (continuous_grad_mollifier_sub ε z)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hA X hX_le x) (norm_gradient_gaussianMollifier_sub_le hε hR x z hz_le)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hint_grad : Integrable (fun x ↦ gradient (gaussianMollifier ε) (z - x)) volume :=
    ((integrable_poly_mul_heatKernel hε 1).const_mul Cg).mono'
      (continuous_grad_mollifier_sub ε z).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦
        (norm_gradient_gaussianMollifier_sub_le hε hR x z hz_le).trans_eq (by simp [Cg]))
  simp_rw [add_smul, one_smul]
  rw [integral_add hint_log hint_grad, integral_gradient_gaussianMollifier_sub hε z, add_zero]; rfl

section AggDiffCorollaries
variable (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q) (hV : Differentiable ℝ V) (hW : Differentiable ℝ W)
  (hW_even : ∀ z, W (-z) = W z)
include hε hw hV hW hW_even

private lemma hasGradientAt_aggDiffRegEnergy_aux {Htilde Htilde' : ℝ → ℝ} {k : ℕ} {C_H : ℝ}
    (X : Fin N → ℝ^(d)) (hC_H : 0 ≤ C_H)
    (hH_cont : ∀ Y : ℝ^(N,d), Continuous fun x ↦ Htilde (blobDensity ε w (stateBlock Y) x))
    (hH_int : Integrable (fun x ↦ Htilde (blobDensity ε w X x)) volume)
    (hH_deriv : ∀ x, ∀ Y ∈ Metric.ball (packParticles X) 1, HasDerivAt Htilde
      (Htilde' (blobDensity ε w (stateBlock Y) x)) (blobDensity ε w (stateBlock Y) x))
    (hH'_cont : Continuous fun x ↦ Htilde' (blobDensity ε w X x))
    (hH'_bound : ∀ x, ∀ Y ∈ Metric.ball (packParticles X) 1,
      |Htilde' (blobDensity ε w (stateBlock Y) x)| ≤ C_H * (1 + ‖x‖) ^ k) :
    HasGradientAt (fun Y : ℝ^(N,d) ↦ aggDiffRegEnergy_particle Htilde V W ε w (stateBlock Y))
      (packParticles fun p : Fin N ↦ w p • aggDiffVarGrad_particle
        (fun z ↦ ∫ x, Htilde' (blobDensity ε w X x) • gradient (gaussianMollifier ε) (z - x))
        V W w X (X p)) (packParticles X) := by
  let R : ℝ := (∑ r : Fin N, ‖X r‖) + 1; have hR : 0 ≤ R := by positivity
  let Cg : ℝ := ε⁻¹ * (R + 1) * 2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε))
  rw [show (fun Y : ℝ^(N,d) ↦ aggDiffRegEnergy_particle Htilde V W ε w (stateBlock Y)) =
      fun Y ↦ generalRegEnergy_particle (gaussianMollifier ε) W (fun _ _ y ↦ Htilde y)
        (fun _ x y ↦ V x + (1 / 2 : ℝ) * y) 0 w (stateBlock Y) from funext fun Y ↦ by
    simp only [aggDiffRegEnergy_particle, generalRegEnergy_particle, particleConv, blobDensity,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring]
  refine hasGradientAt_congr (hasGradientAt_generalRegEnergy_particle (t := 0) (w := w) (X := X)
    (u := gaussianMollifier ε) (v := W) (F := fun _ _ y ↦ Htilde y) (F_y := fun _ _ y ↦ Htilde' y)
    (G := fun _ x y ↦ V x + (1 / 2 : ℝ) * y) (G_y := fun _ _ _ ↦ (1 / 2 : ℝ))
    (sX := Metric.ball (packParticles X) 1) (boundX := fun x ↦ ((∑ q : Fin N, w q) * C_H * Cg) *
      ((1 + ‖x‖) ^ (k + 1) * heatKernel ε x)) (gaussianMollifier_neg ε) hW_even
    ((contDiff_gaussianMollifier ε (k := 1)).differentiable one_ne_zero) hW
    ((hV.comp differentiable_fst).add (differentiable_snd.const_mul _))
    (fun z y ↦ by simpa using ((hasDerivAt_id y).const_mul (1 / 2 : ℝ)).const_add (V z))
    (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun Y ↦ (hH_cont Y).aestronglyMeasurable) hH_int
    (Filter.Eventually.of_forall hH_deriv) (Continuous.aestronglyMeasurable <| by
      simp_rw [packParticles_eq_sum_blockEmbed]
      exact continuous_finsetSum _ fun q _ ↦ (blockEmbed q).continuous.comp
        ((continuous_const.mul hH'_cont).smul (continuous_grad_mollifier_sub ε (X q))))
    (Filter.Eventually.of_forall fun x Y hY ↦ (norm_packParticles_le_sum _).trans <|
      (Finset.sum_le_sum (g := fun q ↦ w q * ((C_H * (1 + ‖x‖) ^ k) *
          (Cg * ((1 + ‖x‖) * heatKernel ε x)))) fun q _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw q), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hH'_bound x Y hY)
          (norm_gradient_gaussianMollifier_sub_le hε hR x (stateBlock Y q)
            (stateBlock_ball_bound X hY q)) (norm_nonneg _) (by positivity)) (hw q)).trans_eq
        (by rw [← Finset.sum_mul, pow_succ]; ring))
    ((integrable_poly_mul_heatKernel hε (k + 1)).const_mul _)) ?_
  congr 1; funext p; congr 1
  rw [show gradient (fun z ↦ V z + (1 / 2 : ℝ) * particleConv W w X (X p)) (X p) = gradient V (X p)
    by rw [gradient, gradient, fderiv_add_const], add_assoc,
    show (1 / 2 : ℝ) • (∑ r : Fin N, w r • gradient W (X p - X r)) +
        ∑ q : Fin N, (w q * (1 / 2 : ℝ)) • gradient W (X p - X q) =
      ∑ q : Fin N, w q • gradient W (X p - X q) by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, ← add_smul]; congr 1; ring]
  simp only [aggDiffVarGrad_particle, add_assoc, blobDensity]

/-- Unconditional full gradient on `ℝ^(N,d)` of the logarithmic aggregation-diffusion energy. -/
theorem hasGradientAt_aggDiffRegEnergy_log (hpos : ∃ q₀ : Fin N, 0 < w q₀) (X : Fin N → ℝ^(d)) :
    HasGradientAt (fun Y : ℝ^(N,d) ↦
        aggDiffRegEnergy_particle (fun y ↦ y * Real.log y) V W ε w (stateBlock Y))
      (packParticles fun p : Fin N ↦
        w p • aggDiffVarGrad_particle (hepsLog ε w X) V W w X (X p)) (packParticles X) := by
  let R : ℝ := (∑ r : Fin N, ‖X r‖) + 1; have hR : 0 ≤ R := by positivity
  obtain ⟨A, hA_nn, hA⟩ := abs_log_blobDensity_le hε hw hpos R
  let C0 : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε)); have hC0 : 0 ≤ C0 := by positivity
  have hX_le : ∀ q, ‖X q‖ ≤ R := fun q ↦ by
    linarith [Finset.single_le_sum (fun r _ ↦ norm_nonneg (X r)) (Finset.mem_univ q)]
  have hcl (Z : Fin N → ℝ^(d)) :=
    (continuous_blobDensity ε w Z).log fun x ↦ (blobDensity_pos hε hw hpos Z x).ne'
  refine hasGradientAt_congr (hasGradientAt_aggDiffRegEnergy_aux hε hw hV hW hW_even
    (Htilde := fun y ↦ y * Real.log y) (Htilde' := fun y ↦ Real.log y + 1) (k := 2) (C_H := A + 1)
    X (by linarith) (fun Y ↦ (continuous_blobDensity ε w _).mul (hcl _))
    (((integrable_poly_mul_heatKernel hε 2).const_mul ((∑ q : Fin N, w q) * C0 * A)).mono'
      ((continuous_blobDensity ε w X).mul (hcl X)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (blobDensity_nonneg ε hw X x)]
        have hbd : blobDensity ε w X x ≤ (∑ q : Fin N, w q) * C0 * heatKernel ε x := by
          rw [blobDensity_def, mul_assoc, Finset.sum_mul]
          exact Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (gaussianMollifier_sub_le hε hR x (X q) (hX_le q)) (hw q)
        have := Finset.sum_nonneg (s := .univ) fun q _ ↦ hw q; have := (heatKernel_pos hε x).le
        exact (mul_le_mul hbd (hA X hX_le x) (abs_nonneg _) (by positivity)).trans_eq (by ring)))
    (fun x Y _ ↦ by
      have hp := (blobDensity_pos hε hw hpos (stateBlock Y) x).ne'
      exact ((hasDerivAt_id _).mul (Real.hasDerivAt_log hp)).congr_deriv (by field_simp))
    ((hcl X).add continuous_const) (fun x Y hY ↦ by
      have h3 := abs_add_le (Real.log (blobDensity ε w (stateBlock Y) x)) (1 : ℝ)
      rw [abs_one] at h3
      nlinarith [norm_nonneg x, hA (stateBlock Y) (stateBlock_ball_bound X hY) x])) ?_
  congr 1; funext p; simp only [aggDiffVarGrad_particle, hepsLog_eq_add_one hε hw hpos X (X p)]

/-- Unconditional full gradient on `ℝ^(N,d)` of the power-law aggregation-diffusion energy. -/
theorem hasGradientAt_aggDiffRegEnergy_power (hm : 1 < m) (hpos : ∃ q₀ : Fin N, 0 < w q₀)
    (X : Fin N → ℝ^(d)) : HasGradientAt (fun Y : ℝ^(N,d) ↦
        aggDiffRegEnergy_particle (fun y ↦ y ^ m / (m - 1)) V W ε w (stateBlock Y))
      (packParticles fun p : Fin N ↦
        w p • aggDiffVarGrad_particle (hepsPower m ε w X) V W w X (X p)) (packParticles X) := by
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  let M : ℝ := (∑ q : Fin N, w q) * (2 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hbd_int : Integrable (blobDensity ε w X) volume := integrable_finsetSum Finset.univ fun q _ ↦
    ((integrable_isotropicGaussianPDF ε).comp_sub_right (X q)).const_mul (w q)
  have hcr (p : ℝ) (Z : Fin N → ℝ^(d)) := (continuous_blobDensity ε w Z).rpow_const (p := p)
    fun x ↦ Or.inl (blobDensity_pos hε hw hpos Z x).ne'
  refine hasGradientAt_congr (hasGradientAt_aggDiffRegEnergy_aux hε hw hV hW hW_even
    (Htilde := fun y ↦ y ^ m / (m - 1)) (Htilde' := fun y ↦ (m / (m - 1)) * y ^ (m - 1)) (k := 0)
    (C_H := m / (m - 1) * M ^ (m - 1)) X (mul_nonneg (div_nonneg (by linarith) hm1_pos.le)
      (Real.rpow_nonneg (mul_nonneg (Finset.sum_nonneg fun q _ ↦ hw q) (by positivity)) _))
    (fun Y ↦ (hcr m _).div_const (m - 1)) ((hbd_int.const_mul (M ^ (m - 1) / (m - 1))).mono'
      ((hcr m X).div_const (m - 1)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        have hbx := blobDensity_pos hε hw hpos X x
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hbx.le m) hm1_pos.le),
          show blobDensity ε w X x ^ m = blobDensity ε w X x ^ (m - 1) * blobDensity ε w X x by
            rw [← Real.rpow_add_one hbx.ne', sub_add_cancel], mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hbx.le (blobDensity_le_const hε hw X x) hm1_pos.le) hm1_pos.le)
          hbx.le))
    (fun x Y _ ↦ ((Real.hasDerivAt_rpow_const (p := m)
      (Or.inl (blobDensity_pos hε hw hpos _ x).ne')).div_const (m - 1)).congr_deriv (by ring))
    (continuous_const.mul (hcr (m - 1) X)) (fun x Y _ ↦ by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) hm1_pos.le)
        (Real.rpow_nonneg (blobDensity_nonneg ε hw _ x) _)), pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (blobDensity_nonneg ε hw _ x)
        (blobDensity_le_const hε hw _ x) hm1_pos.le) (div_nonneg (by linarith) hm1_pos.le))) ?_
  congr 1; funext p; simp only [aggDiffVarGrad_particle, hepsPower, mul_smul, integral_smul]

/-- Compatibility condition for the logarithmic aggregation-diffusion energy `E_A^ε`. -/
theorem compatibility_aggDiffRegEnergy_log {p : Fin N} (hwp : w p ≠ 0) (X : Fin N → ℝ^(d)) :
    (w p)⁻¹ • particleBlockGradient
        (aggDiffRegEnergy_particle (fun y ↦ y * Real.log y) V W ε w) X p =
      aggDiffVarGrad_particle (hepsLog ε w X) V W w X (X p) := by
  rw [particleBlockGradient_eq_of_hasGradientAt (hasGradientAt_aggDiffRegEnergy_log hε hw hV hW
    hW_even ⟨p, lt_of_le_of_ne (hw p) hwp.symm⟩ X) p, inv_smul_smul₀ hwp]
/-- Compatibility condition for the power-law aggregation-diffusion energy `E_A^ε`. -/
theorem compatibility_aggDiffRegEnergy_power (hm : 1 < m) {p : Fin N} (hwp : w p ≠ 0)
    (X : Fin N → ℝ^(d)) : (w p)⁻¹ • particleBlockGradient
        (aggDiffRegEnergy_particle (fun y ↦ y ^ m / (m - 1)) V W ε w) X p =
      aggDiffVarGrad_particle (hepsPower m ε w X) V W w X (X p) := by
  rw [particleBlockGradient_eq_of_hasGradientAt (hasGradientAt_aggDiffRegEnergy_power hε hw hV hW
    hW_even hm ⟨p, lt_of_le_of_ne (hw p) hwp.symm⟩ X) p, inv_smul_smul₀ hwp]
/-- Semi-discrete aggregation-diffusion velocity identity (logarithmic internal energy). -/
theorem aggDiffParticleVelocity_eq_neg_inv_weight_grad_log {p : Fin N} (hwp : w p ≠ 0)
    (X : Fin N → ℝ^(d)) :
    aggDiffParticleVelocity (aggDiffVarGrad_particle (hepsLog ε w X) V W w X) (X p) =
      -((w p)⁻¹ • particleBlockGradient
        (aggDiffRegEnergy_particle (fun y ↦ y * Real.log y) V W ε w) X p) := by
  rw [aggDiffParticleVelocity, compatibility_aggDiffRegEnergy_log hε hw hV hW hW_even hwp X]
/-- Semi-discrete aggregation-diffusion velocity identity (power-law internal energy). -/
theorem aggDiffParticleVelocity_eq_neg_inv_weight_grad_power (hm : 1 < m) {p : Fin N}
    (hwp : w p ≠ 0) (X : Fin N → ℝ^(d)) :
    aggDiffParticleVelocity (aggDiffVarGrad_particle (hepsPower m ε w X) V W w X) (X p) =
      -((w p)⁻¹ • particleBlockGradient
        (aggDiffRegEnergy_particle (fun y ↦ y ^ m / (m - 1)) V W ε w) X p) := by
  rw [aggDiffParticleVelocity, compatibility_aggDiffRegEnergy_power hε hw hV hW hW_even hm hwp X]
end AggDiffCorollaries

/-- Unconditional full gradient on `ℝ^(N,d)` of the regularized Landau entropy `E_L^ε(X)`. -/
theorem hasGradientAt_landauRegEnergy (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q)
    (hpos : ∃ q₀ : Fin N, 0 < w q₀) (X : Fin N → ℝ^(d)) :
    HasGradientAt (fun Y : ℝ^(N,d) ↦ landauRegEnergy_particle ε w (stateBlock Y))
      (packParticles fun p : Fin N ↦ w p • landauVarGrad_particle ε w X (X p))
      (packParticles X) := by
  simpa only [aggDiffRegEnergy_particle, landauRegEnergy_particle, aggDiffVarGrad_particle,
    landauVarGrad_particle, mul_zero, Finset.sum_const_zero, add_zero, gradient_fun_const,
    smul_zero] using hasGradientAt_aggDiffRegEnergy_log (V := fun _ ↦ (0 : ℝ))
      (W := fun _ ↦ (0 : ℝ)) hε hw (differentiable_const 0) (differentiable_const 0)
      (fun _ ↦ rfl) hpos X
/-- Compatibility condition for the regularized Landau Boltzmann entropy `E_L^ε`. -/
theorem compatibility_landauRegEnergy (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q) {p : Fin N}
    (hwp : w p ≠ 0) (X : Fin N → ℝ^(d)) :
    (w p)⁻¹ • particleBlockGradient (landauRegEnergy_particle ε w) X p =
      landauVarGrad_particle ε w X (X p) := by
  rw [particleBlockGradient_eq_of_hasGradientAt (hasGradientAt_landauRegEnergy hε hw
    ⟨p, lt_of_le_of_ne (hw p) hwp.symm⟩ X) p, inv_smul_smul₀ hwp]
/-- Semi-discrete Landau velocity identity in terms of particle energy block gradients. -/
theorem landauParticleVelocity_eq_blockGrad (C γ : ℝ) (hε : 0 < ε) (hw : ∀ q, 0 < w q)
    (X : Fin N → ℝ^(d)) (p : Fin N) :
    landauParticleVelocity C γ w X (landauVarGrad_particle ε w X) (X p) =
      -∑ q : Fin N, w q • (landauKernelMatrix C γ (X p - X q)).toEuclideanLin
        ((w p)⁻¹ • particleBlockGradient (landauRegEnergy_particle ε w) X p -
          (w q)⁻¹ • particleBlockGradient (landauRegEnergy_particle ε w) X q) := by
  have h := fun q ↦ compatibility_landauRegEnergy hε (fun r ↦ (hw r).le) (hw q).ne' X
  simp only [landauParticleVelocity, h]
end GaussianDomination

end Papers.arxiv_2407_00533
