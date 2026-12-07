module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v2), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Core Definitions for Bayes Partition Functions

Foundational definitions for the partition function formulation of Bayesian inference on a
parameter space `Θ` equipped with an invariant measure `μ` (in Euclidean coordinates, the
Jeffreys volume element `dμ(θ) = √(det F(θ)) d^n θ`).

## Main declarations

* `jeffreysDensity`, `jeffreysMeasure`: Jeffreys covolume `√(det F)` and invariant volume measure
  on parameter space `Fin n → ℝ`, together with its coordinate-reparameterization transformation
  law `jeffreysDensity_reparam`.
* `expFamilyDensity`, `fderiv_log_expFamilyDensity_single`: canonical exponential-family
  probability density `p_θ(y)` and its log-likelihood score `y_μ - ∂_μ ψ(θ)`.
* `fisherInfoMatrix`, `fisherInfoMatrix_isSymm`, `fisherInfoMatrix_posSemidef`: Fisher
  information matrix `F_{μν}(θ) = ⟨∂_μ ln L ∂_ν ln L⟩`, symmetry, and positive semidefiniteness.
* `bayesEvidence`, `bayesPosterior`, `integral_bayesPosterior_eq_one`: Bayesian evidence `p(y)`,
  posterior density `p(θ | y)`, and normalization.
* `shiftedPotential`, `bayesPartition`, `potentialPartition`, `bayesPartition_one_zero`: Bayes
  partition function `Z[T, J]` in likelihood-prior and potential forms, and recovery of the
  evidence at `T = 1, J = 0`.
* `tiltedPosteriorMeasure`, `bayesPosterior_withDensity_eq_tilted`: bridge between the Bayesian
  posterior and Mathlib's exponentially tilted measure `Measure.tilted`.
* `ensembleExpectation`, `gibbsFreeEnergy`, `thermoEnthalpy`, `thermoEntropy`: thermodynamic
  state potentials, ensemble averages, `H(T) = ⟨Φ_J⟩`, and first source cumulant
  `∂_{J_α} (T ln Z[T, J]) = ⟨θ_α⟩`.

## Source correspondence

* Section 1 (`partition_info_new.tex`, lines 131–188, Eqs. (1)–(7)): Bayes' theorem, exponential
  family, Fisher information matrix and covolume, Bayes partition function `Z[T, J]`, and source
  cumulant generation.
* Section 3.1 (`partition_info_new.tex`, lines 405–423, Eqs. (35)–(41)): ensemble expectation
  `⟨X⟩`, enthalpy `H`, internal energy `U`, and entropy `S`.
-/

open MeasureTheory Set Filter

open scoped BigOperators Topology

namespace Papers.arxiv_2411_13625

public section

/-! ### Jeffreys Covolume, Exponential Family, and Fisher Information -/

/-- Jeffreys covolume density `√(det F)` of a Fisher information matrix `F`. -/
noncomputable def jeffreysDensity {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt F.det

theorem jeffreysDensity_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    jeffreysDensity F = Real.sqrt F.det := by rfl

@[simp]
theorem jeffreysDensity_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    jeffreysDensity F = Real.sqrt F.det := by rfl

/-- Invariant Jeffreys volume measure `dμ(θ) = √(det F(θ)) d^n θ` on `Fin n → ℝ`. -/
noncomputable def jeffreysMeasure {n : ℕ} (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    Measure (Fin n → ℝ) :=
  volume.withDensity (fun θ ↦ ENNReal.ofReal (jeffreysDensity (F θ)))

theorem jeffreysMeasure_def {n : ℕ} (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    jeffreysMeasure F = volume.withDensity (fun θ ↦ ENNReal.ofReal (jeffreysDensity (F θ))) := by
  rfl

/-- Covariant pullback `Jᵀ * F * J` of the Fisher information matrix under a coordinate
reparameterization with Jacobian matrix `J`. -/
def fisherMetricReparam {n : ℕ} (J F : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  J.transpose * F * J

theorem fisherMetricReparam_def {n : ℕ} (J F : Matrix (Fin n) (Fin n) ℝ) :
    fisherMetricReparam J F = J.transpose * F * J := by rfl

/-- Coordinate reparameterization law for Jeffreys covolume: the transformed covolume satisfies
`√(det (Jᵀ F J)) = |det J| √(det F)`, matching the Lebesgue Jacobian. -/
theorem jeffreysDensity_reparam {n : ℕ} (J F : Matrix (Fin n) (Fin n) ℝ) :
    jeffreysDensity (fisherMetricReparam J F) = |J.det| * jeffreysDensity F := by
  rw [jeffreysDensity_apply, jeffreysDensity_apply, fisherMetricReparam_def]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hsq : J.det * F.det * J.det = J.det ^ 2 * F.det := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]

/-- Exponential-family probability density
`p_θ(y) = exp(∑_i θ_i y_i + k(y) - ψ(θ))` for natural parameters `θ : Fin n → ℝ` and data
`y : Fin n → ℝ` (Eq. (3)). -/
noncomputable def expFamilyDensity {n : ℕ} (k : (Fin n → ℝ) → ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (θ y : Fin n → ℝ) : ℝ :=
  Real.exp ((∑ i : Fin n, θ i * y i) + k y - ψ θ)

theorem expFamilyDensity_def {n : ℕ} (k : (Fin n → ℝ) → ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (θ y : Fin n → ℝ) :
    expFamilyDensity k ψ θ y = Real.exp ((∑ i : Fin n, θ i * y i) + k y - ψ θ) := by rfl

@[simp]
theorem expFamilyDensity_apply {n : ℕ} (k : (Fin n → ℝ) → ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (θ y : Fin n → ℝ) :
    expFamilyDensity k ψ θ y = Real.exp ((∑ i : Fin n, θ i * y i) + k y - ψ θ) := by rfl

/-- Score component `∂_μ ln p_θ(y) = y_μ - ∂_μ ψ(θ)` for an exponential-family density with
differentiable cumulant function `ψ` (Eq. (3)). -/
theorem fderiv_log_expFamilyDensity_single {n : ℕ} (k : (Fin n → ℝ) → ℝ)
    {ψ : (Fin n → ℝ) → ℝ} {θ : Fin n → ℝ} (hψ : DifferentiableAt ℝ ψ θ)
    (y : Fin n → ℝ) (μ : Fin n) :
    fderiv ℝ (fun t ↦ Real.log (expFamilyDensity k ψ t y)) θ (Pi.single μ 1) =
      y μ - fderiv ℝ ψ θ (Pi.single μ 1) := by
  have hlog : (fun t ↦ Real.log (expFamilyDensity k ψ t y)) =
      fun t ↦ (∑ i : Fin n, t i * y i) + k y - ψ t := by
    ext t
    rw [expFamilyDensity_apply, Real.log_exp]
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (y i)
  have hL : ∀ t, L t = ∑ i : Fin n, t i * y i := fun t ↦ by
    simp [L, smul_eq_mul]
  have hlin : HasFDerivAt (fun t : Fin n → ℝ ↦ ∑ i : Fin n, t i * y i) L θ := by
    simpa only [← hL] using L.hasFDerivAt
  have hsub : HasFDerivAt (fun t ↦ (∑ i : Fin n, t i * y i) + k y - ψ t)
      (L - fderiv ℝ ψ θ) θ :=
    (hlin.add_const (k y)).sub hψ.hasFDerivAt
  rw [hlog, hsub.fderiv, sub_apply]
  congr 1
  rw [hL]
  simp [Pi.single_apply]

/-- Fisher information matrix `F_{μν}(θ) = ∫ y, L(θ, y) ∂_μ ln L(θ, y) ∂_ν ln L(θ, y) dν(y)`
of a parametric likelihood `L` (Eq. (4)). -/
noncomputable def fisherInfoMatrix {n : ℕ} {Y : Type*} [MeasurableSpace Y] (ν_data : Measure Y)
    (L : (Fin n → ℝ) → Y → ℝ) (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun μ ν ↦
    ∫ y, L θ y *
      (fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single μ 1) *
        fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single ν 1)) ∂ν_data

theorem fisherInfoMatrix_def {n : ℕ} {Y : Type*} [MeasurableSpace Y] (ν_data : Measure Y)
    (L : (Fin n → ℝ) → Y → ℝ) (θ : Fin n → ℝ) :
    fisherInfoMatrix ν_data L θ = Matrix.of fun μ ν ↦
      ∫ y, L θ y *
        (fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single μ 1) *
          fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single ν 1)) ∂ν_data := by rfl

@[simp]
theorem fisherInfoMatrix_apply {n : ℕ} {Y : Type*} [MeasurableSpace Y] (ν_data : Measure Y)
    (L : (Fin n → ℝ) → Y → ℝ) (θ : Fin n → ℝ) (μ ν : Fin n) :
    fisherInfoMatrix ν_data L θ μ ν =
      ∫ y, L θ y *
        (fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single μ 1) *
          fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single ν 1)) ∂ν_data := by rfl

/-- The Fisher information matrix `F_{μν}(θ)` is symmetric (`Fᴴ = F`). -/
theorem fisherInfoMatrix_isHermitian {n : ℕ} {Y : Type*} [MeasurableSpace Y] (ν_data : Measure Y)
    (L : (Fin n → ℝ) → Y → ℝ) (θ : Fin n → ℝ) :
    (fisherInfoMatrix ν_data L θ).IsHermitian := by
  ext μ ν
  simp only [Matrix.conjTranspose_apply, star_trivial, fisherInfoMatrix_apply]
  congr 1 with y
  ring

/-- The Fisher information matrix `F_{μν}(θ)` is positive semidefinite whenever `L(θ, y) ≥ 0`
almost everywhere and the score products are integrable (Eq. (4)). -/
theorem fisherInfoMatrix_posSemidef {n : ℕ} {Y : Type*} [MeasurableSpace Y] (ν_data : Measure Y)
    (L : (Fin n → ℝ) → Y → ℝ) (θ : Fin n → ℝ)
    (hL : ∀ᵐ y ∂ν_data, 0 ≤ L θ y)
    (hint : ∀ μ ν : Fin n, Integrable (fun y ↦
      L θ y * (fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single μ 1) *
        fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single ν 1))) ν_data) :
    (fisherInfoMatrix ν_data L θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (fisherInfoMatrix_isHermitian ν_data L θ) fun v ↦ ?_
  let s : Fin n → Y → ℝ := fun μ y ↦ fderiv ℝ (fun t ↦ Real.log (L t y)) θ (Pi.single μ 1)
  have hquad : star v ⬝ᵥ (fisherInfoMatrix ν_data L θ).mulVec v =
      ∫ y, L θ y * (∑ μ : Fin n, v μ * s μ y) ^ 2 ∂ν_data := by
    have h1 : star v ⬝ᵥ (fisherInfoMatrix ν_data L θ).mulVec v =
        ∑ μ : Fin n, ∑ ν : Fin n,
          ∫ y, (v μ * v ν) * (L θ y * (s μ y * s ν y)) ∂ν_data := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, fisherInfoMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← mul_assoc, mul_right_comm (v μ), ← integral_const_mul]
    have h2 : (∑ μ : Fin n, ∑ ν : Fin n,
          ∫ y, (v μ * v ν) * (L θ y * (s μ y * s ν y)) ∂ν_data) =
        ∑ μ : Fin n, ∫ y, ∑ ν : Fin n, (v μ * v ν) * (L θ y * (s μ y * s ν y)) ∂ν_data := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      exact (integral_finsetSum _ fun ν _ ↦ (hint μ ν).const_mul (v μ * v ν)).symm
    have h3 : (∑ μ : Fin n, ∫ y, ∑ ν : Fin n,
          (v μ * v ν) * (L θ y * (s μ y * s ν y)) ∂ν_data) =
        ∫ y, ∑ μ : Fin n, ∑ ν : Fin n, (v μ * v ν) * (L θ y * (s μ y * s ν y)) ∂ν_data :=
      (integral_finsetSum _ fun μ _ ↦
        integrable_finsetSum _ fun ν _ ↦ (hint μ ν).const_mul (v μ * v ν)).symm
    rw [h1, h2, h3]
    congr 1 with y
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    dsimp only [s]; ring
  rw [hquad]
  exact integral_nonneg_of_ae (hL.mono fun y hy ↦ mul_nonneg hy (sq_nonneg _))

/-! ### Bayes Evidence, Posterior, and Partition Functions -/

/-- Bayesian evidence `p(y) = ∫ L(θ) π(θ) dμ(θ)` with respect to an invariant measure `μ`. -/
noncomputable def bayesEvidence {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) : ℝ :=
  ∫ θ, L θ * π θ ∂μ

theorem bayesEvidence_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (L π : Θ → ℝ) :
    bayesEvidence μ L π = ∫ θ, L θ * π θ ∂μ := by rfl

/-- Bayesian posterior density `p(θ | y) = L(θ) π(θ) / p(y)`. -/
noncomputable def bayesPosterior {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (θ : Θ) : ℝ :=
  L θ * π θ / bayesEvidence μ L π

theorem bayesPosterior_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (θ : Θ) :
    bayesPosterior μ L π θ = L θ * π θ / bayesEvidence μ L π := by rfl

@[simp]
theorem bayesPosterior_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (θ : Θ) :
    bayesPosterior μ L π θ = L θ * π θ / bayesEvidence μ L π := by rfl

/-- When the Bayesian evidence is nonzero, the posterior density integrates to `1`. -/
theorem integral_bayesPosterior_eq_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hev : bayesEvidence μ L π ≠ 0) :
    ∫ θ, bayesPosterior μ L π θ ∂μ = 1 := by
  simp_rw [bayesPosterior_apply, div_eq_mul_inv]
  rw [integral_mul_const, ← bayesEvidence_def, mul_inv_cancel₀ hev]

/-- Shifted potential `Φ_J(θ) = Φ(θ) - ∑_α J_α θ_α` on `Fin n → ℝ`. -/
def shiftedPotential {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (J θ : Fin n → ℝ) : ℝ :=
  Φ θ - ∑ α : Fin n, J α * θ α

theorem shiftedPotential_def {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (J θ : Fin n → ℝ) :
    shiftedPotential Φ J θ = Φ θ - ∑ α : Fin n, J α * θ α := by rfl

@[simp]
theorem shiftedPotential_apply {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (J θ : Fin n → ℝ) :
    shiftedPotential Φ J θ = Φ θ - ∑ α : Fin n, J α * θ α := by rfl

/-- Bayes partition function in likelihood-prior form:
`Z[T, J] = ∫ (L(θ) π(θ) exp(∑_α J_α θ_α))^(1 / T) dμ(θ)`. -/
noncomputable def bayesPartition {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) : ℝ :=
  ∫ θ, (L θ * π θ * Real.exp (∑ α : Fin n, J α * θ α)) ^ (1 / T) ∂μ

theorem bayesPartition_def {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) :
    bayesPartition μ L π T J =
      ∫ θ, (L θ * π θ * Real.exp (∑ α : Fin n, J α * θ α)) ^ (1 / T) ∂μ := by rfl

/-- Bayes partition function in potential form:
`Z_Φ[T, J] = ∫ exp(-(Φ(θ) - ∑_α J_α θ_α) / T) dμ(θ)`. -/
noncomputable def potentialPartition {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) : ℝ :=
  ∫ θ, Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ

theorem potentialPartition_def {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) :
    potentialPartition μ Φ T J = ∫ θ, Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ := by rfl

/-- When `L(θ) π(θ) = exp(-Φ(θ))`, the likelihood-prior Bayes partition function coincides
with the potential partition function `Z_Φ[T, J]`. -/
theorem bayesPartition_eq_potentialPartition {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π Φ : (Fin n → ℝ) → ℝ)
    (hLπ : ∀ θ, L θ * π θ = Real.exp (-Φ θ)) (T : ℝ) (J : Fin n → ℝ) :
    bayesPartition μ L π T J = potentialPartition μ Φ T J := by
  rw [bayesPartition_def, potentialPartition_def]
  congr 1 with θ
  rw [hLπ θ, ← Real.exp_add, ← Real.exp_mul, shiftedPotential_apply]
  congr 1
  ring

/-- At `T = 1` and `J = 0`, the Bayes partition function recovers the Bayesian evidence `p(y)`. -/
theorem bayesPartition_one_zero {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π : (Fin n → ℝ) → ℝ) :
    bayesPartition μ L π 1 0 = bayesEvidence μ L π := by
  rw [bayesPartition_def, bayesEvidence_def]
  congr 1 with θ
  simp

/-- Tempered Boltzmann/Gibbs posterior measure `μ.tilted (fun θ ↦ -shiftedPotential Φ J θ / T)`. -/
noncomputable def tiltedPosteriorMeasure {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  μ.tilted (fun θ ↦ -(shiftedPotential Φ J θ) / T)

theorem tiltedPosteriorMeasure_def {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) :
    tiltedPosteriorMeasure μ Φ T J = μ.tilted (fun θ ↦ -(shiftedPotential Φ J θ) / T) := by rfl

/-- When `L(θ) π(θ) = exp(-Φ(θ))`, the Bayesian posterior measure coincides with Mathlib's
exponentially tilted measure `μ.tilted (-Φ)`. -/
theorem bayesPosterior_withDensity_eq_tilted {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π Φ : Θ → ℝ) (hLπ : ∀ θ, L θ * π θ = Real.exp (-Φ θ)) :
    μ.withDensity (fun θ ↦ ENNReal.ofReal (bayesPosterior μ L π θ)) = μ.tilted (-Φ) := by
  have hcongr : (fun θ ↦ ENNReal.ofReal (bayesPosterior μ L π θ)) =
      fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ) / ∫ x, Real.exp (-Φ x) ∂μ) := by
    ext θ
    rw [bayesPosterior_apply, hLπ θ, bayesEvidence_def]
    congr 2
    congr 1 with x
    exact hLπ x
  rw [hcongr]
  ext s hs
  rw [withDensity_apply _ hs, tilted_apply' _ _ hs]
  rfl

/-! ### Ensemble Expectations and Thermodynamic Potentials -/

/-- Thermodynamic ensemble average `⟨X⟩_{T, J}` induced by the potential `Φ` and source `J`. -/
noncomputable def ensembleExpectation {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) (X : (Fin n → ℝ) → ℝ) : ℝ :=
  (potentialPartition μ Φ T J)⁻¹ * ∫ θ, X θ * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ

theorem ensembleExpectation_def {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) (X : (Fin n → ℝ) → ℝ) :
    ensembleExpectation μ Φ T J X =
      (potentialPartition μ Φ T J)⁻¹ *
        ∫ θ, X θ * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ := by rfl

/-- The ensemble expectation `⟨X⟩_{T, J}` agrees with the integral of `X` against
`tiltedPosteriorMeasure μ Φ T J`. -/
theorem ensembleExpectation_eq_integral_tilted {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) (T : ℝ) (J : Fin n → ℝ) (X : (Fin n → ℝ) → ℝ) :
    ensembleExpectation μ Φ T J X = ∫ θ, X θ ∂(tiltedPosteriorMeasure μ Φ T J) := by
  rw [tiltedPosteriorMeasure_def, integral_tilted, ensembleExpectation_def, potentialPartition_def]
  simp_rw [smul_eq_mul, div_eq_inv_mul]
  rw [← integral_const_mul]
  congr 1 with θ
  ring

/-- Information-theoretic Gibbs free energy `G(T) = -T ln Z(T)`. -/
noncomputable def gibbsFreeEnergy (Z : ℝ → ℝ) (T : ℝ) : ℝ :=
  -T * Real.log (Z T)

theorem gibbsFreeEnergy_def (Z : ℝ → ℝ) (T : ℝ) :
    gibbsFreeEnergy Z T = -T * Real.log (Z T) := by rfl

@[simp]
theorem gibbsFreeEnergy_apply (Z : ℝ → ℝ) (T : ℝ) :
    gibbsFreeEnergy Z T = -T * Real.log (Z T) := by rfl

/-- Thermodynamic enthalpy analogue `H(T) = T^2 ∂_T ln Z(T)`. -/
noncomputable def thermoEnthalpy (Z : ℝ → ℝ) (T : ℝ) : ℝ :=
  T ^ 2 * deriv (fun t ↦ Real.log (Z t)) T

theorem thermoEnthalpy_def (Z : ℝ → ℝ) (T : ℝ) :
    thermoEnthalpy Z T = T ^ 2 * deriv (fun t ↦ Real.log (Z t)) T := by rfl

@[simp]
theorem thermoEnthalpy_apply (Z : ℝ → ℝ) (T : ℝ) :
    thermoEnthalpy Z T = T ^ 2 * deriv (fun t ↦ Real.log (Z t)) T := by rfl

/-- Thermodynamic information entropy `S(T) = ∂_T (T ln Z(T))`. -/
noncomputable def thermoEntropy (Z : ℝ → ℝ) (T : ℝ) : ℝ :=
  deriv (fun t ↦ t * Real.log (Z t)) T

theorem thermoEntropy_def (Z : ℝ → ℝ) (T : ℝ) :
    thermoEntropy Z T = deriv (fun t ↦ t * Real.log (Z t)) T := by rfl

@[simp]
theorem thermoEntropy_apply (Z : ℝ → ℝ) (T : ℝ) :
    thermoEntropy Z T = deriv (fun t ↦ t * Real.log (Z t)) T := by rfl

/-- Relation `S(T) = ln Z(T) + T ∂_T ln Z(T)` for a differentiable positive partition function. -/
theorem thermoEntropy_eq_log_add_mul_deriv {Z : ℝ → ℝ} {T : ℝ}
    (hZ : DifferentiableAt ℝ Z T) (hZpos : Z T ≠ 0) :
    thermoEntropy Z T = Real.log (Z T) + T * (deriv Z T / Z T) := by
  rw [thermoEntropy_apply]
  have hlog : HasDerivAt (fun t ↦ Real.log (Z t)) (deriv Z T / Z T) T :=
    (hZ.hasDerivAt).log hZpos
  have hprod : HasDerivAt (fun t ↦ t * Real.log (Z t))
      (1 * Real.log (Z T) + T * (deriv Z T / Z T)) T :=
    (hasDerivAt_id T).mul hlog
  rw [hprod.deriv, one_mul]

/-- Relation `H(T) = T^2 (∂_T Z(T) / Z(T))` for a differentiable positive partition function. -/
theorem thermoEnthalpy_eq_sq_mul_deriv_div {Z : ℝ → ℝ} {T : ℝ}
    (hZ : DifferentiableAt ℝ Z T) (hZpos : Z T ≠ 0) :
    thermoEnthalpy Z T = T ^ 2 * (deriv Z T / Z T) := by
  rw [thermoEnthalpy_apply]
  have hlog : HasDerivAt (fun t ↦ Real.log (Z t)) (deriv Z T / Z T) T :=
    (hZ.hasDerivAt).log hZpos
  rw [hlog.deriv]

/-- Gibbs relation `G(T) = H(T) - T S(T)` for any differentiable positive partition function. -/
theorem gibbsFreeEnergy_eq_enthalpy_sub_mul_entropy {Z : ℝ → ℝ} {T : ℝ}
    (hZ : DifferentiableAt ℝ Z T) (hZpos : Z T ≠ 0) :
    gibbsFreeEnergy Z T = thermoEnthalpy Z T - T * thermoEntropy Z T := by
  rw [gibbsFreeEnergy_apply, thermoEnthalpy_eq_sq_mul_deriv_div hZ hZpos,
    thermoEntropy_eq_log_add_mul_deriv hZ hZpos]
  ring

/-- Differentiation under the integral sign with respect to temperature `T ≠ 0` for
`potentialPartition μ Φ T J`. -/
theorem hasDerivAt_potentialPartition_temp {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) {T : ℝ} (hT : T ≠ 0) (J : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ᶠ t in 𝓝 T,
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(shiftedPotential Φ J θ) / t)) μ)
    (hint : Integrable (fun θ ↦ Real.exp (-(shiftedPotential Φ J θ) / T)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ T⁻¹ ^ 2 * (shiftedPotential Φ J θ *
        Real.exp (-(shiftedPotential Φ J θ) / T))) μ)
    {bound : (Fin n → ℝ) → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖t⁻¹ ^ 2 * (shiftedPotential Φ J θ *
        Real.exp (-(shiftedPotential Φ J θ) / t))‖ ≤ bound θ) :
    HasDerivAt (fun t ↦ potentialPartition μ Φ t J)
      (T⁻¹ ^ 2 * ∫ θ, shiftedPotential Φ J θ * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ) T := by
  have hsub : Metric.ball T r ∩ {0}ᶜ ∈ 𝓝 T :=
    Filter.inter_mem (Metric.ball_mem_nhds T hr) (isOpen_ne.mem_nhds hT)
  have hdiff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r ∩ {0}ᶜ,
      HasDerivAt (fun s ↦ Real.exp (-(shiftedPotential Φ J θ) / s))
        (t⁻¹ ^ 2 * (shiftedPotential Φ J θ * Real.exp (-(shiftedPotential Φ J θ) / t))) t := by
    refine ae_of_all _ fun θ t ht ↦ ?_
    have hinv : HasDerivAt (fun s : ℝ ↦ -(shiftedPotential Φ J θ) * s⁻¹)
        (-(shiftedPotential Φ J θ) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht.2).const_mul (-(shiftedPotential Φ J θ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(shiftedPotential Φ J θ) / s))
        (Real.exp (-(shiftedPotential Φ J θ) * t⁻¹) *
          (-(shiftedPotential Φ J θ) * -(t ^ 2)⁻¹)) t := by
      simpa only [← div_eq_mul_inv] using hinv.exp
    convert hexp using 1
    rw [div_eq_mul_inv]
    ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsub hmeas hint hmeas'
    (hbound.mono fun θ hθ t ht ↦ hθ t ht.1) hbound_int hdiff).2
  simpa only [potentialPartition_def, integral_const_mul] using hres

/-- Under dominated convergence at `T ≠ 0`, the enthalpy `H(T)` coincides with the ensemble
average `⟨Φ_J⟩_{T, J}` of the shifted potential (Eqs. (34)–(35)). -/
theorem thermoEnthalpy_eq_expectation_shiftedPotential {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) {T : ℝ} (hT : T ≠ 0) (J : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hZpos : potentialPartition μ Φ T J ≠ 0)
    (hmeas : ∀ᶠ t in 𝓝 T,
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(shiftedPotential Φ J θ) / t)) μ)
    (hint : Integrable (fun θ ↦ Real.exp (-(shiftedPotential Φ J θ) / T)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ T⁻¹ ^ 2 * (shiftedPotential Φ J θ *
        Real.exp (-(shiftedPotential Φ J θ) / T))) μ)
    {bound : (Fin n → ℝ) → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖t⁻¹ ^ 2 * (shiftedPotential Φ J θ *
        Real.exp (-(shiftedPotential Φ J θ) / t))‖ ≤ bound θ) :
    thermoEnthalpy (fun t ↦ potentialPartition μ Φ t J) T =
      ensembleExpectation μ Φ T J (shiftedPotential Φ J) := by
  have hd := hasDerivAt_potentialPartition_temp μ Φ hT J hr hmeas hint hmeas' hbound_int hbound
  rw [thermoEnthalpy_eq_sq_mul_deriv_div hd.differentiableAt hZpos, hd.deriv,
    ensembleExpectation_def]
  have hT2 : T ^ 2 * T⁻¹ ^ 2 = 1 := by field_simp
  calc
    T ^ 2 * (T⁻¹ ^ 2 *
        (∫ θ, shiftedPotential Φ J θ * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ) /
        potentialPartition μ Φ T J)
      = (T ^ 2 * T⁻¹ ^ 2) * (potentialPartition μ Φ T J)⁻¹ *
          ∫ θ, shiftedPotential Φ J θ * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ := by ring
    _ = (potentialPartition μ Φ T J)⁻¹ *
          ∫ θ, shiftedPotential Φ J θ * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ := by
        rw [hT2, one_mul]

/-- Differentiation of the cumulant generating function `J ↦ T ln Z_Φ[T, J]` with respect to
the source component `J_α` yields the posterior expectation `⟨θ_α⟩_{T, J}` (line 180). -/
theorem hasDerivAt_cumulantGen_source {n : ℕ} (μ : Measure (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → ℝ) {T : ℝ} (hT : T ≠ 0) (J : Fin n → ℝ) (α : Fin n)
    {r : ℝ} (hr : 0 < r)
    (hZpos : potentialPartition μ Φ T J ≠ 0)
    (hmeas : ∀ᶠ j in 𝓝 (J α),
      AEStronglyMeasurable
        (fun θ ↦ Real.exp (-(shiftedPotential Φ (Function.update J α j) θ) / T)) μ)
    (hint : Integrable (fun θ ↦ Real.exp (-(shiftedPotential Φ J θ) / T)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ (T⁻¹ * θ α) * Real.exp (-(shiftedPotential Φ J θ) / T)) μ)
    {bound : (Fin n → ℝ) → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ j ∈ Metric.ball (J α) r,
      ‖(T⁻¹ * θ α) * Real.exp (-(shiftedPotential Φ (Function.update J α j) θ) / T)‖ ≤
        bound θ) :
    HasDerivAt (fun j ↦ T * Real.log (potentialPartition μ Φ T (Function.update J α j)))
      (ensembleExpectation μ Φ T J (fun θ ↦ θ α)) (J α) := by
  have hsub : Metric.ball (J α) r ∈ 𝓝 (J α) := Metric.ball_mem_nhds (J α) hr
  have hint0 : Integrable
      (fun θ ↦ Real.exp (-(shiftedPotential Φ (Function.update J α (J α)) θ) / T)) μ := by
    simpa only [Function.update_eq_self] using hint
  have hmeas'0 : AEStronglyMeasurable
      (fun θ ↦ (T⁻¹ * θ α) *
        Real.exp (-(shiftedPotential Φ (Function.update J α (J α)) θ) / T)) μ := by
    simpa only [Function.update_eq_self] using hmeas'
  have hdiff : ∀ᵐ θ ∂μ, ∀ j ∈ Metric.ball (J α) r,
      HasDerivAt (fun s ↦ Real.exp (-(shiftedPotential Φ (Function.update J α s) θ) / T))
        ((T⁻¹ * θ α) *
          Real.exp (-(shiftedPotential Φ (Function.update J α j) θ) / T)) j := by
    refine ae_of_all _ fun θ j _ ↦ ?_
    have hsum_upd : ∀ s, (∑ β : Fin n, Function.update J α s β * θ β) =
        (∑ β ∈ Finset.univ.erase α, J β * θ β) + s * θ α := fun s ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun β ↦ Function.update J α s β * θ β)
        (Finset.mem_univ α)]
      simp only [Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
    have harg : (fun s ↦ -(shiftedPotential Φ (Function.update J α s) θ) / T) =
        fun s ↦ ((∑ β ∈ Finset.univ.erase α, J β * θ β) - Φ θ) / T + (T⁻¹ * θ α) * s := by
      ext s
      rw [shiftedPotential_apply, hsum_upd]
      ring
    have hlin : HasDerivAt (fun s ↦ -(shiftedPotential Φ (Function.update J α s) θ) / T)
        (T⁻¹ * θ α) j := by
      rw [harg]
      simpa using ((hasDerivAt_id j).const_mul (T⁻¹ * θ α)).const_add
        (((∑ β ∈ Finset.univ.erase α, J β * θ β) - Φ θ) / T)
    simpa [mul_comm] using hlin.exp
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsub hmeas hint0 hmeas'0
    hbound hbound_int hdiff).2
  have hZ' : HasDerivAt (fun j ↦ potentialPartition μ Φ T (Function.update J α j))
      (T⁻¹ * ∫ θ, θ α * Real.exp (-(shiftedPotential Φ J θ) / T) ∂μ) (J α) := by
    convert hres using 1
    · ext s; rw [potentialPartition_def]
    · simp only [Function.update_eq_self, ← integral_const_mul]
      congr 1 with θ; ring
  have hlog := (hZ'.log (by simpa only [Function.update_eq_self] using hZpos)).const_mul T
  convert hlog using 1
  rw [ensembleExpectation_def, Function.update_eq_self]
  field_simp

end

end Papers.arxiv_2411_13625
