module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2408_15913.TemporalIntegration.DeterministicBE
public import Papers.arxiv_2408_15913.TemporalIntegration.Rodrigues

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Deterministic and Brownian Temporal Integration for Inextensible Fibers

This module exports the deterministic backward Euler, preconditioner, time-lagged nonlocal
solver, and nonlinear Rodrigues rotation sub-modules
(`Papers.arxiv-2408.15913.TemporalIntegration.DeterministicBE` and
`Papers.arxiv-2408.15913.TemporalIntegration.Rodrigues`) and formalizes Section 5.2 of Maxian
and Donev (`arXiv:2408.15913v2`) under standard Lean axioms: the Brownian midpoint temporal
integrator, covariance identities for the Brownian and modified-backward-Euler velocity
increments, exact tangent unit-norm preservation across trial midpoint and final nonlinear steps,
the expectation equivalence between the dense local mobility drift and the nonlocal random finite
difference (RFD), and non-vacuity witnesses on Rademacher probability spaces and a curved filament.

## Main declarations

- **Re-exported deterministic & geometric integration**: all declarations from
  `Papers.arxiv-2408.15913.TemporalIntegration.DeterministicBE` and
  `Papers.arxiv-2408.15913.TemporalIntegration.Rodrigues`.
- **Brownian and MBE increments and midpoint integrator**: `brownianVelocityIncrement`,
  `integral_brownianVelocityIncrement_mul_eq`, `midpointTrialAlpha`, `midpointTrialState`,
  `midpointTrialPos`, `midpointTrialTangents_unit`, `mobilityDriftLocal`, `rfdPerturbedState`,
  `rfdPerturbedPos`, `rfdPerturbedTangents_unit`, `mobilityDriftRFD`, `mbeVelocityIncrement`,
  `integral_mbeVelocityIncrement_mul_eq`, `midpointExternalVelocity`,
  `IsMidpointBrownianSolution`, `exists_isMidpointBrownianSolution`, `midpointNextStep`,
  `midpointNextStep_unit_tangents`.
- **Mobility drift expectation equivalence**: `targetMobilityDrift`,
  `targetMobilityDrift_eq_kBT_mul_matrixDivergence`, `tendsto_integral_mobilityDriftLocal`,
  `tendsto_integral_mobilityDriftRFD`, `mobilityDrift_expectation_equivalence`.
- **Non-vacuity witnesses**: `exists_rademacherProbabilityWitness`,
  `brownianMidpoint_nonvacuity_witness`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Section 5 (`\label{sec:TInt}`, lines 584--722; specifically Section 5.2, lines 669--722).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory Filter
open scoped MatrixOrder Topology InnerProductSpace ENNReal

namespace Papers.arxiv_2408_15913

/-! ### 4. Brownian Midpoint Temporal Integrator and Mobility Drift -/

section BrownianMidpoint

/-- Brownian velocity increment $\mathbf{U}_n^{(B)} = \sqrt{2 k_B T / \Delta t}\,
\widetilde{\mathbf{M}}_n^{1/2}\boldsymbol{\eta}_n$. -/
def brownianVelocityIncrement {m : Type*} [Fintype m]
    (kBT dt : ℝ) (Mhalf : Matrix m m ℝ) (η : m → ℝ) : m → ℝ :=
  Real.sqrt (2 * kBT / dt) • (Mhalf *ᵥ η)

/-- Definitional unfolding of `brownianVelocityIncrement`. -/
theorem brownianVelocityIncrement_def {m : Type*} [Fintype m]
    (kBT dt : ℝ) (Mhalf : Matrix m m ℝ) (η : m → ℝ) :
    brownianVelocityIncrement kBT dt Mhalf η = Real.sqrt (2 * kBT / dt) • (Mhalf *ᵥ η) := by
  rfl

/-- Coordinate evaluation of `brownianVelocityIncrement`. -/
@[simp, grind =] theorem brownianVelocityIncrement_apply {m : Type*} [Fintype m]
    (kBT dt : ℝ) (Mhalf : Matrix m m ℝ) (η : m → ℝ) (i : m) :
    brownianVelocityIncrement kBT dt Mhalf η i =
      Real.sqrt (2 * kBT / dt) * (Mhalf *ᵥ η) i := by rfl

/-- Modified-backward-Euler Brownian velocity increment
$\mathbf{U}_n^{(\mathrm{MBE})} = \sqrt{k_B T}\,\widetilde{\mathbf{M}}_n \mathbf{L}^{1/2}
\widetilde{\boldsymbol{\eta}}_n$. -/
def mbeVelocityIncrement {m : Type*} [Fintype m]
    (kBT : ℝ) (M Lhalf : Matrix m m ℝ) (ηtilde : m → ℝ) : m → ℝ :=
  Real.sqrt kBT • (M *ᵥ (Lhalf *ᵥ ηtilde))

/-- Definitional unfolding of `mbeVelocityIncrement`. -/
theorem mbeVelocityIncrement_def {m : Type*} [Fintype m]
    (kBT : ℝ) (M Lhalf : Matrix m m ℝ) (ηtilde : m → ℝ) :
    mbeVelocityIncrement kBT M Lhalf ηtilde = Real.sqrt kBT • (M *ᵥ (Lhalf *ᵥ ηtilde)) := by
  rfl

/-- Coordinate evaluation of `mbeVelocityIncrement`. -/
@[simp, grind =] theorem mbeVelocityIncrement_apply {m : Type*} [Fintype m]
    (kBT : ℝ) (M Lhalf : Matrix m m ℝ) (ηtilde : m → ℝ) (i : m) :
    mbeVelocityIncrement kBT M Lhalf ηtilde i =
      Real.sqrt kBT * (M *ᵥ (Lhalf *ᵥ ηtilde)) i := by rfl

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

private lemma integral_matrix_bilinear_eq {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [DecidableEq m] {η : Ω → m → ℝ}
    (hL2 : ∀ j : m, MemLp (fun ω ↦ η ω j) 2 μ)
    (hcov : ∀ a b : m, ∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else 0)
    (A B : Matrix m m ℝ) (i j : m) :
    ∫ ω, (A *ᵥ η ω) i * (B *ᵥ η ω) j ∂μ = (A * Bᵀ) i j := by
  have hsum_eq : (fun ω ↦ (A *ᵥ η ω) i * (B *ᵥ η ω) j) =
      fun ω ↦ ∑ a : m, ∑ b : m, (A i a * B j b) * (η ω a * η ω b) := by
    ext ω
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsum_eq, integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_of_memLp_two (hL2 a) (hL2 b)).const_mul _)]
  calc ∑ a : m, ∫ ω, ∑ b : m, (A i a * B j b) * (η ω a * η ω b) ∂μ
      = ∑ a : m, ∑ b : m, ∫ ω, (A i a * B j b) * (η ω a * η ω b) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact integral_finsetSum _ fun b _ ↦
            (integrable_mul_of_memLp_two (hL2 a) (hL2 b)).const_mul _
    _ = ∑ a : m, ∑ b : m, (A i a * B j b) * (if a = b then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_const_mul, hcov a b]
    _ = ∑ a : m, A i a * B j a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp
    _ = (A * Bᵀ) i j := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- **Brownian increment covariance identity**: whenever `η` has unit-covariance components in
$L^2(\mu)$, `0 ≤ kBT`, `0 ≤ dt`, and `Mhalf * Mhalfᵀ = M`,
$\mathbb{E}[(\mathbf{U}^{(B)})_i (\mathbf{U}^{(B)})_j] = \frac{2 k_B T}{\Delta t} M_{ij}$. -/
theorem integral_brownianVelocityIncrement_mul_eq {Ω m : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype m] [DecidableEq m] {kBT dt : ℝ} (hk : 0 ≤ kBT) (hdt : 0 ≤ dt)
    {Mhalf M : Matrix m m ℝ} (hM : Mhalf * Mhalfᵀ = M) {η : Ω → m → ℝ}
    (hL2 : ∀ j : m, MemLp (fun ω ↦ η ω j) 2 μ)
    (hcov : ∀ a b : m, ∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else 0) (i j : m) :
    ∫ ω, brownianVelocityIncrement kBT dt Mhalf (η ω) i *
        brownianVelocityIncrement kBT dt Mhalf (η ω) j ∂μ =
      (2 * kBT / dt) * M i j := by
  have hnonneg : 0 ≤ 2 * kBT / dt := by positivity
  have hfn : (fun ω ↦ brownianVelocityIncrement kBT dt Mhalf (η ω) i *
        brownianVelocityIncrement kBT dt Mhalf (η ω) j) =
      fun ω ↦ (2 * kBT / dt) * ((Mhalf *ᵥ η ω) i * (Mhalf *ᵥ η ω) j) := by
    ext ω
    simp only [brownianVelocityIncrement_apply]
    have hsq : Real.sqrt (2 * kBT / dt) * Real.sqrt (2 * kBT / dt) = 2 * kBT / dt :=
      Real.mul_self_sqrt hnonneg
    calc (Real.sqrt (2 * kBT / dt) * (Mhalf *ᵥ η ω) i) *
          (Real.sqrt (2 * kBT / dt) * (Mhalf *ᵥ η ω) j)
        = (Real.sqrt (2 * kBT / dt) * Real.sqrt (2 * kBT / dt)) *
            ((Mhalf *ᵥ η ω) i * (Mhalf *ᵥ η ω) j) := by ring
      _ = (2 * kBT / dt) * ((Mhalf *ᵥ η ω) i * (Mhalf *ᵥ η ω) j) := by rw [hsq]
  rw [hfn, integral_const_mul, integral_matrix_bilinear_eq hL2 hcov Mhalf Mhalf i j, hM]

/-- **MBE increment covariance identity**: whenever `ηtilde` has unit-covariance components in
$L^2(\mu)$, `0 ≤ kBT`, and `Lhalf * Lhalfᵀ = Lmat`,
$\mathbb{E}[(\mathbf{U}^{(\mathrm{MBE})})_i (\mathbf{U}^{(\mathrm{MBE})})_j] =
k_B T \, (\mathbf{M}\mathbf{L}\mathbf{M}^T)_{ij}$. -/
theorem integral_mbeVelocityIncrement_mul_eq {Ω m : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype m] [DecidableEq m] {kBT : ℝ} (hk : 0 ≤ kBT)
    {M Lhalf Lmat : Matrix m m ℝ} (hL : Lhalf * Lhalfᵀ = Lmat) {ηtilde : Ω → m → ℝ}
    (hL2 : ∀ j : m, MemLp (fun ω ↦ ηtilde ω j) 2 μ)
    (hcov : ∀ a b : m, ∫ ω, ηtilde ω a * ηtilde ω b ∂μ = if a = b then 1 else 0) (i j : m) :
    ∫ ω, mbeVelocityIncrement kBT M Lhalf (ηtilde ω) i *
        mbeVelocityIncrement kBT M Lhalf (ηtilde ω) j ∂μ =
      kBT * (M * Lmat * Mᵀ) i j := by
  have hfn : (fun ω ↦ mbeVelocityIncrement kBT M Lhalf (ηtilde ω) i *
        mbeVelocityIncrement kBT M Lhalf (ηtilde ω) j) =
      fun ω ↦ kBT * (((M * Lhalf) *ᵥ ηtilde ω) i * ((M * Lhalf) *ᵥ ηtilde ω) j) := by
    ext ω
    simp only [mbeVelocityIncrement_apply, mulVec_mulVec]
    have hsq : Real.sqrt kBT * Real.sqrt kBT = kBT := Real.mul_self_sqrt hk
    calc (Real.sqrt kBT * ((M * Lhalf) *ᵥ ηtilde ω) i) *
          (Real.sqrt kBT * ((M * Lhalf) *ᵥ ηtilde ω) j)
        = (Real.sqrt kBT * Real.sqrt kBT) *
            (((M * Lhalf) *ᵥ ηtilde ω) i * ((M * Lhalf) *ᵥ ηtilde ω) j) := by ring
      _ = kBT * (((M * Lhalf) *ᵥ ηtilde ω) i * ((M * Lhalf) *ᵥ ηtilde ω) j) := by rw [hsq]
  rw [hfn, integral_const_mul, integral_matrix_bilinear_eq hL2 hcov (M * Lhalf) (M * Lhalf) i j]
  have hML : M * Lhalf * (M * Lhalf)ᵀ = M * Lmat * Mᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc M Lhalf, ← Matrix.mul_assoc Lhalf Lhalfᵀ, hL,
      ← Matrix.mul_assoc]
  rw [hML]

/-- Proposed midpoint rotation/midpoint velocity
$\boldsymbol{\alpha}_{n,*} = \mathbf{K}_n^\dagger \mathbf{U}_n^{(B)}$. -/
def midpointTrialAlpha {N : ℕ}
    (Kn : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (UB : Fin (N + 1) × Fin 3 → ℝ) : (Fin N × Fin 3) ⊕ Fin 3 → ℝ :=
  Kn.pinv *ᵥ UB

/-- Definitional unfolding of `midpointTrialAlpha`. -/
theorem midpointTrialAlpha_def {N : ℕ}
    (Kn : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (UB : Fin (N + 1) × Fin 3 → ℝ) :
    midpointTrialAlpha Kn UB = Kn.pinv *ᵥ UB := by rfl

/-- Trial midpoint fiber state
$(\boldsymbol{\tau}_{n+1/2,*}, \mathbf{X}_{\mathrm{MP},n+1/2,*}, \mathbf{X}_{n+1/2,*}) =
\mathrm{RotateAndIntegrate}(\boldsymbol{\mathcal{X}}, \boldsymbol{\tau}_n,
\mathbf{X}_{\mathrm{MP},n}, (\Delta t / 2)\,\boldsymbol{\alpha}_{n,*})$. -/
def midpointTrialState {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αstar : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    (Fin N → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (N + 1) × Fin 3 → ℝ) :=
  rotateAndIntegrate 𝒳 τ Xmp ((dt / 2) • αstar)

/-- Trial midpoint node positions $\mathbf{X}_{n+1/2,*}$. -/
def midpointTrialPos {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αstar : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    Fin (N + 1) × Fin 3 → ℝ :=
  rotateAndIntegratePos 𝒳 τ Xmp ((dt / 2) • αstar)

/-- Definitional unfolding of `midpointTrialState`. -/
theorem midpointTrialState_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αstar : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    midpointTrialState 𝒳 τ Xmp dt αstar = rotateAndIntegrate 𝒳 τ Xmp ((dt / 2) • αstar) := by rfl

/-- Definitional unfolding of `midpointTrialPos`. -/
theorem midpointTrialPos_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αstar : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    midpointTrialPos 𝒳 τ Xmp dt αstar = rotateAndIntegratePos 𝒳 τ Xmp ((dt / 2) • αstar) := by
  rfl

/-- Exact unit tangent preservation at the trial midpoint configuration. -/
theorem midpointTrialTangents_unit {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ⬝ᵥ τ p = 1) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αstar : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) (p : Fin N) :
    (midpointTrialState 𝒳 τ Xmp dt αstar).1 p ⬝ᵥ
      (midpointTrialState 𝒳 τ Xmp dt αstar).1 p = 1 :=
  rotateAndIntegrate_unit_tangents 𝒳 hτ Xmp ((dt / 2) • αstar) p

/-- Dense local mobility drift velocity
$\mathbf{U}_n^{(\mathrm{MD,loc})} = \sqrt{2 k_B T / \Delta t}\,
(\widetilde{\mathbf{M}}(\mathbf{X}_{n+1/2,*}) - \widetilde{\mathbf{M}}(\mathbf{X}_n))
\,\widetilde{\mathbf{M}}_n^{-T/2}\,\boldsymbol{\eta}_n$. -/
def mobilityDriftLocal {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (Mhalf : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT dt : ℝ) (η : Fin (N + 1) × Fin 3 → ℝ) : Fin (N + 1) × Fin 3 → ℝ :=
  let Kn := kinematicMatrix 𝒳 τ
  let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let UB := brownianVelocityIncrement kBT dt Mhalf η
  let Xmid := midpointTrialPos 𝒳 τ Xmp dt (midpointTrialAlpha Kn UB)
  Real.sqrt (2 * kBT / dt) • ((M Xmid - M Xn) *ᵥ ((Mhalf⁻¹)ᵀ *ᵥ η))

/-- Definitional unfolding of `mobilityDriftLocal`. -/
theorem mobilityDriftLocal_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (Mhalf : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT dt : ℝ) (η : Fin (N + 1) × Fin 3 → ℝ) :
    mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt η =
      let Kn := kinematicMatrix 𝒳 τ
      let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
      let UB := brownianVelocityIncrement kBT dt Mhalf η
      let Xmid := midpointTrialPos 𝒳 τ Xmp dt (midpointTrialAlpha Kn UB)
      Real.sqrt (2 * kBT / dt) • ((M Xmid - M Xn) *ᵥ ((Mhalf⁻¹)ᵀ *ᵥ η)) := by rfl

/-- Random finite difference (RFD) perturbed fiber state
$\mathbf{X}^{(\mathrm{RFD})} = \mathrm{RotateAndIntegrate}(\mathbf{X}_n,
\delta L\,\mathbf{K}_n^\dagger \boldsymbol{\eta}^{(\mathrm{RFD})})$. -/
def rfdPerturbedState {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) :
    (Fin N → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (N + 1) × Fin 3 → ℝ) :=
  let Kn := kinematicMatrix 𝒳 τ
  rotateAndIntegrate 𝒳 τ Xmp ((δ * L) • (Kn.pinv *ᵥ ηRFD))

/-- RFD perturbed node positions $\mathbf{X}^{(\mathrm{RFD})}$. -/
def rfdPerturbedPos {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) : Fin (N + 1) × Fin 3 → ℝ :=
  (rfdPerturbedState 𝒳 τ Xmp δ L ηRFD).2.2

/-- Definitional unfolding of `rfdPerturbedState`. -/
theorem rfdPerturbedState_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) :
    rfdPerturbedState 𝒳 τ Xmp δ L ηRFD =
      rotateAndIntegrate 𝒳 τ Xmp ((δ * L) • (kinematicMatrix 𝒳 τ).pinv *ᵥ ηRFD) := by rfl

/-- Definitional unfolding of `rfdPerturbedPos`. -/
theorem rfdPerturbedPos_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) :
    rfdPerturbedPos 𝒳 τ Xmp δ L ηRFD =
      rotateAndIntegratePos 𝒳 τ Xmp ((δ * L) • ((kinematicMatrix 𝒳 τ).pinv *ᵥ ηRFD)) := by
  rw [rfdPerturbedPos, rfdPerturbedState_def, rotateAndIntegrate_def, rotateAndIntegratePos_def]

/-- Exact unit tangent preservation under the RFD perturbation. -/
theorem rfdPerturbedTangents_unit {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ⬝ᵥ τ p = 1) (Xmp : Fin 3 → ℝ)
    (δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) (p : Fin N) :
    (rfdPerturbedState 𝒳 τ Xmp δ L ηRFD).1 p ⬝ᵥ
      (rfdPerturbedState 𝒳 τ Xmp δ L ηRFD).1 p = 1 :=
  rotateAndIntegrate_unit_tangents 𝒳 hτ Xmp _ p

/-- Random finite difference (RFD) mobility drift velocity
$\mathbf{U}_n^{(\mathrm{MD,RFD})} = \frac{k_B T}{\delta L}\,
(\widetilde{\mathbf{M}}(\mathbf{X}^{(\mathrm{RFD})}) - \widetilde{\mathbf{M}}(\mathbf{X}_n))
\,\boldsymbol{\eta}^{(\mathrm{RFD})}$. -/
def mobilityDriftRFD {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) : Fin (N + 1) × Fin 3 → ℝ :=
  let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let Xrfd := rfdPerturbedPos 𝒳 τ Xmp δ L ηRFD
  (kBT / (δ * L)) • ((M Xrfd - M Xn) *ᵥ ηRFD)

/-- Definitional unfolding of `mobilityDriftRFD`. -/
theorem mobilityDriftRFD_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT δ L : ℝ) (ηRFD : Fin (N + 1) × Fin 3 → ℝ) :
    mobilityDriftRFD 𝒳 τ Xmp M kBT δ L ηRFD =
      let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
      let Xrfd := rfdPerturbedPos 𝒳 τ Xmp δ L ηRFD
      (kBT / (δ * L)) • ((M Xrfd - M Xn) *ᵥ ηRFD) := by rfl

/-- Total Brownian effective external velocity
$\mathbf{U}_n^{(\mathrm{ext})} = \mathbf{U}_n^{(B)} + \mathbf{U}_n^{(\mathrm{MBE})} +
\mathbf{U}_n^{(\mathrm{MD})}$. -/
def midpointExternalVelocity {m : Type*} (UB UMBE UMD : m → ℝ) : m → ℝ :=
  UB + UMBE + UMD

/-- Definitional unfolding of `midpointExternalVelocity`. -/
theorem midpointExternalVelocity_def {m : Type*} (UB UMBE UMD : m → ℝ) :
    midpointExternalVelocity UB UMBE UMD = UB + UMBE + UMD := by rfl

/-- Solution predicate for the midpoint Brownian saddle-point linear system at
$\mathbf{X}_{n+1/2,*}$:
$\begin{pmatrix} -\widetilde{\mathbf{M}}_{n+1/2,*} & \mathbf{K}_{n+1/2,*} + \Delta t\,
\widetilde{\mathbf{M}}_{n+1/2,*}\mathbf{L}\mathbf{K}_{n+1/2,*} \\ \mathbf{K}_{n+1/2,*}^T &
\mathbf{0} \end{pmatrix} \begin{pmatrix} \boldsymbol{\Lambda}_{n+1/2} \\
\boldsymbol{\alpha}_{n+1/2} \end{pmatrix} = \begin{pmatrix}
-\widetilde{\mathbf{M}}_{n+1/2,*}\mathbf{L}\mathbf{X}_n + \mathbf{U}_n^{(\mathrm{ext})} \\
\mathbf{0} \end{pmatrix}$. -/
def IsMidpointBrownianSolution {m k : Type*} [Fintype m] [Fintype k]
    (Mmid Lmat : Matrix m m ℝ) (Kmid : Matrix m k ℝ) (dt : ℝ)
    (Xn Uext Λmid : m → ℝ) (αmid : k → ℝ) : Prop :=
  IsGeneralBESolution Mmid Lmat Kmid dt (-(Mmid *ᵥ (Lmat *ᵥ Xn)) + Uext) Λmid αmid

/-- Definitional unfolding of `IsMidpointBrownianSolution`. -/
theorem isMidpointBrownianSolution_def {m k : Type*} [Fintype m] [Fintype k]
    (Mmid Lmat : Matrix m m ℝ) (Kmid : Matrix m k ℝ) (dt : ℝ)
    (Xn Uext Λmid : m → ℝ) (αmid : k → ℝ) :
    IsMidpointBrownianSolution Mmid Lmat Kmid dt Xn Uext Λmid αmid ↔
      -(Mmid *ᵥ Λmid) + (Kmid + dt • (Mmid * Lmat * Kmid)) *ᵥ αmid =
          -(Mmid *ᵥ (Lmat *ᵥ Xn)) + Uext ∧
        Kmidᵀ *ᵥ Λmid = 0 := by
  rw [IsMidpointBrownianSolution, isGeneralBESolution_def]

/-- Characterization of `IsMidpointBrownianSolution`. -/
@[simp, grind =] theorem isMidpointBrownianSolution_iff {m k : Type*} [Fintype m] [Fintype k]
    {Mmid Lmat : Matrix m m ℝ} {Kmid : Matrix m k ℝ} {dt : ℝ}
    {Xn Uext Λmid : m → ℝ} {αmid : k → ℝ} :
    IsMidpointBrownianSolution Mmid Lmat Kmid dt Xn Uext Λmid αmid ↔
      -(Mmid *ᵥ Λmid) + (Kmid + dt • (Mmid * Lmat * Kmid)) *ᵥ αmid =
          -(Mmid *ᵥ (Lmat *ᵥ Xn)) + Uext ∧
        Kmidᵀ *ᵥ Λmid = 0 := by
  rw [IsMidpointBrownianSolution, isGeneralBESolution_def]

/-- **Unconditional solvability of the Brownian midpoint saddle-point system** whenever
`Mmid.PosDef`, `Lmat.PosSemidef`, and `0 ≤ dt`. -/
theorem exists_isMidpointBrownianSolution {m k : Type*} [Fintype m] [Fintype k]
    {Mmid Lmat : Matrix m m ℝ} (hM : Mmid.PosDef) (hL : Lmat.PosSemidef) (Kmid : Matrix m k ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (Xn Uext : m → ℝ) :
    ∃ Λmid αmid, IsMidpointBrownianSolution Mmid Lmat Kmid dt Xn Uext Λmid αmid :=
  exists_isGeneralBESolution hM hL Kmid hdt _

/-- Unique constrained velocity for any solution `(Λmid, αmid)` of
`IsMidpointBrownianSolution`. -/
theorem IsMidpointBrownianSolution.velocity_eq {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] {Mmid Lmat : Matrix m m ℝ} (hM : Mmid.PosDef) (hL : Lmat.PosSemidef)
    {Kmid : Matrix m k ℝ} {dt : ℝ} (hdt : 0 ≤ dt) {Xn Uext Λmid : m → ℝ} {αmid : k → ℝ}
    (hsol : IsMidpointBrownianSolution Mmid Lmat Kmid dt Xn Uext Λmid αmid) :
    Kmid *ᵥ αmid =
      projectedMobility (effectiveBEMobility Mmid Lmat dt) Kmid *ᵥ
        (Mmid⁻¹ *ᵥ (-(Mmid *ᵥ (Lmat *ᵥ Xn)) + Uext)) :=
  IsGeneralBESolution.velocity_eq hM hL hdt hsol

/-- Full nonlinear midpoint step update
$\mathbf{X}_{n+1} = \mathrm{RotateAndIntegrate}(\mathbf{X}_n,
\boldsymbol{\alpha}_{n+1/2}\Delta t)$. -/
def midpointNextStep {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αmid : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    (Fin N → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (N + 1) × Fin 3 → ℝ) :=
  rotateAndIntegrate 𝒳 τ Xmp (dt • αmid)

/-- Definitional unfolding of `midpointNextStep`. -/
theorem midpointNextStep_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αmid : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    midpointNextStep 𝒳 τ Xmp dt αmid = rotateAndIntegrate 𝒳 τ Xmp (dt • αmid) := by rfl

/-- Exact unit tangent preservation after the full nonlinear midpoint step `midpointNextStep`. -/
theorem midpointNextStep_unit_tangents {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ⬝ᵥ τ p = 1) (Xmp : Fin 3 → ℝ)
    (dt : ℝ) (αmid : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) (p : Fin N) :
    (midpointNextStep 𝒳 τ Xmp dt αmid).1 p ⬝ᵥ
      (midpointNextStep 𝒳 τ Xmp dt αmid).1 p = 1 :=
  rotateAndIntegrate_unit_tangents 𝒳 hτ Xmp (dt • αmid) p

/-! #### Mobility Drift Expectation Equivalence ($\Delta t \to 0^+$ and $\delta \to 0$) -/

/-- Exact limiting mobility drift vector
$k_B T \sum_{p, j} (\mathbf{K}_n \mathbf{K}_n^\dagger)_{pj}\,
\partial_{X_p} M_{ij}(\mathbf{X}_n)$. -/
def targetMobilityDrift {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT : ℝ) : Fin (N + 1) × Fin 3 → ℝ :=
  let Kn := kinematicMatrix 𝒳 τ
  let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let P := Kn * Kn.pinv
  fun i ↦ kBT * ∑ p : Fin (N + 1) × Fin 3, ∑ j : Fin (N + 1) × Fin 3,
    P p j * fderiv ℝ (fun X ↦ M X i j) Xn (Pi.single p 1)

/-- Definitional unfolding of `targetMobilityDrift`. -/
theorem targetMobilityDrift_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT : ℝ) (i : Fin (N + 1) × Fin 3) :
    targetMobilityDrift 𝒳 τ Xmp M kBT i =
      let Kn := kinematicMatrix 𝒳 τ
      let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
      let P := Kn * Kn.pinv
      kBT * ∑ p : Fin (N + 1) × Fin 3, ∑ j : Fin (N + 1) × Fin 3,
        P p j * fderiv ℝ (fun X ↦ M X i j) Xn (Pi.single p 1) := by rfl

/-- Exact projected-divergence representation of `targetMobilityDrift` for every `N : ℕ`:
for any mobility field `M` differentiable at `Xn`, `targetMobilityDrift 𝒳 τ Xmp M kBT` equals
$k_B T \, \partial_{\mathbf{X}} \cdot \bigl(\widetilde{\mathbf{M}}(\mathbf{X})
(\mathbf{K}_n \mathbf{K}_n^\dagger)\bigr)\big|_{\mathbf{X}_n}$. -/
theorem targetMobilityDrift_eq_kBT_mul_matrixDivergence {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    {M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ}
    (hM_diff : ∀ i j, DifferentiableAt ℝ (fun X ↦ M X i j)
      (𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp))
    (kBT : ℝ) :
    targetMobilityDrift 𝒳 τ Xmp M kBT =
      kBT • matrixDivergence
        (fun y : EuclideanSpace ℝ (Fin (N + 1) × Fin 3) ↦
          M y.ofLp * (kinematicMatrix 𝒳 τ * (kinematicMatrix 𝒳 τ).pinv))
        (WithLp.toLp 2 (𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp)) := by
  classical
  let Kn := kinematicMatrix 𝒳 τ
  let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let P := Kn * Kn.pinv
  have hPsymm : ∀ p j, P j p = P p j := fun p j ↦ by
    have hH : Pᴴ = P := (isHermitian_mul_pinv Kn).eq
    rw [conjTranspose_eq_transpose_of_trivial] at hH
    exact congrArg (fun A ↦ A p j) hH
  let e := (EuclideanSpace.equiv (Fin (N + 1) × Fin 3) ℝ).toContinuousLinearMap
  ext i
  rw [targetMobilityDrift_def, Pi.smul_apply, smul_eq_mul, matrixDivergence_apply]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hd_entry : ∀ j : Fin (N + 1) × Fin 3,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1) × Fin 3) ↦ M y.ofLp i j * P j p)
        (P j p • ((fderiv ℝ (fun X ↦ M X i j) Xn).comp e)) (WithLp.toLp 2 Xn) := fun j ↦ by
    have hf : HasFDerivAt (fun X ↦ M X i j) (fderiv ℝ (fun X ↦ M X i j) Xn)
        (e (WithLp.toLp 2 Xn)) := (hM_diff i j).hasFDerivAt
    exact (hf.comp (WithLp.toLp 2 Xn) e.hasFDerivAt).mul_const (P j p)
  have hd_sum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (N + 1) × Fin 3) ↦ (M y.ofLp * P) i p)
      (∑ j : Fin (N + 1) × Fin 3, P j p • ((fderiv ℝ (fun X ↦ M X i j) Xn).comp e))
      (WithLp.toLp 2 Xn) := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hd_entry j
    have hfn : (∑ j ∈ Finset.univ,
          fun y : EuclideanSpace ℝ (Fin (N + 1) × Fin 3) ↦ M y.ofLp i j * P j p) =
        fun y ↦ (M y.ofLp * P) i p := by
      ext y; simp [Finset.sum_apply, Matrix.mul_apply]
    rwa [hfn] at hs
  change ∑ j, P p j * (fderiv ℝ (fun X ↦ M X i j) Xn) (Pi.single p 1) =
    (fderiv ℝ (fun y ↦ (M y.ofLp * P) i p) (WithLp.toLp 2 Xn)) (EuclideanSpace.single p 1)
  rw [hd_sum.fderiv]
  have he_single : e (EuclideanSpace.single p 1) = Pi.single p 1 := by
    ext q; simp [e, EuclideanSpace.equiv, EuclideanSpace.single, Pi.single_apply]
  simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, he_single, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hPsymm p j]

private lemma norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ j : ι, v j ^ 2 := by
  have hsum_nn : 0 ≤ ∑ j : ι, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖v‖ ≤ Real.sqrt (∑ j : ι, v j ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi : v i ^ 2 ≤ ∑ j : ι, v j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ v j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ j : ι, v j ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ j : ι, v j ^ 2 := Real.sq_sqrt hsum_nn

private lemma integrable_norm_sq_of_memLp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {η : Ω → ι → ℝ} (hL2 : ∀ j : ι, MemLp (fun ω ↦ η ω j) 2 μ) :
    Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ := by
  have hη : MemLp η 2 μ := MemLp.of_eval hL2
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖η ω‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hη.aestronglyMeasurable
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ ↦ (hL2 j).integrable_sq)
    hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sq_le_sum_sq (η ω)

private lemma exists_linear_bound_of_differentiableAt_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) {C : ℝ} (hC : ∀ x : E, |f x| ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E, |f x - f x₀| ≤ K * ‖x - x₀‖ := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hf.hasFDerivAt.isLittleO one_pos)
  let K := max (‖fderiv ℝ f x₀‖ + 1) (2 * |C| / r)
  have hK : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K, hK, fun x ↦ ?_⟩
  by_cases hx : dist x x₀ < r
  · have hlin : |f x - f x₀ - fderiv ℝ f x₀ (x - x₀)| ≤ ‖x - x₀‖ := by
      simpa only [Real.norm_eq_abs, one_mul] using hball hx
    have hfder : |fderiv ℝ f x₀ (x - x₀)| ≤ ‖fderiv ℝ f x₀‖ * ‖x - x₀‖ :=
      (fderiv ℝ f x₀).le_opNorm (x - x₀)
    have htri : |f x - f x₀| ≤
        |f x - f x₀ - fderiv ℝ f x₀ (x - x₀)| + |fderiv ℝ f x₀ (x - x₀)| := by
      calc |f x - f x₀|
          = |(f x - f x₀ - fderiv ℝ f x₀ (x - x₀)) + fderiv ℝ f x₀ (x - x₀)| := by ring_nf
        _ ≤ |f x - f x₀ - fderiv ℝ f x₀ (x - x₀)| + |fderiv ℝ f x₀ (x - x₀)| := abs_add_le _ _
    calc |f x - f x₀| ≤ (‖fderiv ℝ f x₀‖ + 1) * ‖x - x₀‖ := by linarith
      _ ≤ K * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hr_le : r ≤ ‖x - x₀‖ := by
      simpa only [dist_eq_norm, not_lt] using hx
    have h2C : |f x - f x₀| ≤ 2 * |C| := by
      calc |f x - f x₀| ≤ |f x| + |f x₀| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC x) (hC x₀)
        _ ≤ |C| + |C| := add_le_add (le_abs_self C) (le_abs_self C)
        _ = 2 * |C| := by ring
    calc |f x - f x₀| ≤ 2 * |C| := h2C
      _ = (2 * |C| / r) * r := by field_simp [hr.ne']
      _ ≤ K * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
      _ ≤ K * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hr_le hK

private lemma exists_rotateAndIntegratePos_bound {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : (Fin N × Fin 3) ⊕ Fin 3 → ℝ,
      ‖rotateAndIntegratePos 𝒳 τ Xmp δ - rotateAndIntegratePos 𝒳 τ Xmp 0‖ ≤ K * ‖δ‖ := by
  let u : ((Fin N × Fin 3) ⊕ Fin 3 → ℝ) → ((Fin N × Fin 3) ⊕ Fin 3 → ℝ) := fun δ ↦
    Sum.elim (fun q ↦ rodriguesRotate (τ q.1) (fun i ↦ δ (Sum.inl (q.1, i))) q.2)
      (Xmp + fun i ↦ δ (Sum.inr i))
  let Cτ : ℝ := (∑ p : Fin N, 8 * ‖τ p‖) + 1
  have hCτ : 0 ≤ Cτ := by positivity
  let K := ‖𝒳.mulVecLin.toContinuousLinearMap‖ * Cτ
  refine ⟨K, mul_nonneg (norm_nonneg _) hCτ, fun δ ↦ ?_⟩
  have hz : (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := rfl
  have hu : ‖u δ - u 0‖ ≤ Cτ * ‖δ‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCτ (norm_nonneg δ))]
    rintro (⟨p, j⟩ | i)
    · have h8 : 8 * ‖τ p‖ ≤ Cτ := by
        have hp : 8 * ‖τ p‖ ≤ ∑ q : Fin N, 8 * ‖τ q‖ :=
          Finset.single_le_sum (f := fun q ↦ 8 * ‖τ q‖) (fun _ _ ↦ by positivity)
            (Finset.mem_univ p)
        linarith
      have hω : ‖fun i : Fin 3 ↦ δ (Sum.inl (p, i))‖ ≤ ‖δ‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg δ)]
        intro k
        exact norm_le_pi_norm δ (Sum.inl (p, k))
      have hrod : ‖rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i))) - τ p‖ ≤
          8 * ‖τ p‖ * ‖δ‖ :=
        (norm_rodriguesRotate_sub_self_le (τ p) _).trans
          (mul_le_mul_of_nonneg_left hω (by positivity))
      have hcoord : |(u δ - u 0) (Sum.inl (p, j))| =
          ‖(rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i))) - τ p) j‖ := by
        simp [u, hz, Real.norm_eq_abs]
      rw [Real.norm_eq_abs, hcoord]
      calc ‖(rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i))) - τ p) j‖
          ≤ ‖rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i))) - τ p‖ :=
            norm_le_pi_norm (rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i))) - τ p) j
        _ ≤ 8 * ‖τ p‖ * ‖δ‖ := hrod
        _ ≤ Cτ * ‖δ‖ := mul_le_mul_of_nonneg_right h8 (norm_nonneg δ)
    · have h1 : 1 ≤ Cτ := by
        have hsum : 0 ≤ ∑ q : Fin N, 8 * ‖τ q‖ := Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have hcoord : |(u δ - u 0) (Sum.inr i)| = ‖δ (Sum.inr i)‖ := by
        simp [u, Real.norm_eq_abs]
      rw [Real.norm_eq_abs, hcoord]
      calc ‖δ (Sum.inr i)‖ ≤ ‖δ‖ := norm_le_pi_norm δ (Sum.inr i)
        _ = 1 * ‖δ‖ := (one_mul _).symm
        _ ≤ Cτ * ‖δ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg δ)
  have hdiff : rotateAndIntegratePos 𝒳 τ Xmp δ - rotateAndIntegratePos 𝒳 τ Xmp 0 =
      𝒳.mulVecLin.toContinuousLinearMap (u δ - u 0) := by
    rw [rotateAndIntegratePos_def, rotateAndIntegratePos_zero]
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, ← mulVec_sub]
    congr 1
    ext (⟨p, j⟩ | i)
    · simp [u, hz]
    · simp [u]
  rw [hdiff]
  calc ‖𝒳.mulVecLin.toContinuousLinearMap (u δ - u 0)‖
      ≤ ‖𝒳.mulVecLin.toContinuousLinearMap‖ * ‖u δ - u 0‖ :=
        𝒳.mulVecLin.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖𝒳.mulVecLin.toContinuousLinearMap‖ * (Cτ * ‖δ‖) :=
        mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = K * ‖δ‖ := by ring

private lemma continuous_rotateAndIntegratePos {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) :
    Continuous (rotateAndIntegratePos 𝒳 τ Xmp) := by
  have hfn : rotateAndIntegratePos 𝒳 τ Xmp = fun δ ↦ 𝒳.mulVecLin.toContinuousLinearMap
      (Sum.elim (fun q ↦ rodriguesRotate (τ q.1) (fun i ↦ δ (Sum.inl (q.1, i))) q.2)
        (Xmp + fun i ↦ δ (Sum.inr i))) := by
    funext δ; rw [rotateAndIntegratePos_def]; rfl
  rw [hfn]
  refine 𝒳.mulVecLin.toContinuousLinearMap.continuous.comp (continuous_pi ?_)
  rintro (⟨p, j⟩ | i)
  · simp only [Sum.elim_inl]
    have hrod : Continuous (rodriguesRotate (τ p)) :=
      (contDiff_rodriguesRotate (τ p) (n := 0)).continuous
    exact (continuous_apply j).comp <| hrod.comp <| continuous_pi fun k ↦ continuous_apply _
  · simp only [Sum.elim_inr, Pi.add_apply]
    exact continuous_const.add (continuous_apply (Sum.inr i))

private lemma norm_matrix_mulVec_entry_le {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    ‖(A *ᵥ v) i‖ ≤ (Fintype.card n : ℝ) * (⨆ j : n, |A i j|) * ‖v‖ := by
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  have hsup_nn : 0 ≤ ⨆ j : n, |A i j| := by
    by_cases hne : Nonempty n
    · obtain ⟨j₀⟩ := hne
      exact le_trans (abs_nonneg (A i j₀))
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ |A i k|)) j₀)
    · rw [not_nonempty_iff] at hne
      simp
  calc |∑ j : n, A i j * v j| ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |A i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ _j : n, (⨆ k : n, |A i k|) * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ |A i k|)) j)
          (norm_le_pi_norm v j) (abs_nonneg _) hsup_nn
    _ = (Fintype.card n : ℝ) * (⨆ j : n, |A i j|) * ‖v‖ := by simp [mul_assoc]

private lemma integral_matrix_fderiv_eq {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [DecidableEq m] {η : Ω → m → ℝ}
    (hL2 : ∀ j : m, MemLp (fun ω ↦ η ω j) 2 μ)
    (hcov : ∀ a b : m, ∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else 0)
    (D : m → (m → ℝ) →L[ℝ] ℝ) (A B : Matrix m m ℝ) :
    ∫ ω, ∑ j : m, D j (A *ᵥ η ω) * (B *ᵥ η ω) j ∂μ =
      ∑ p : m, ∑ j : m, (A * Bᵀ) p j * D j (Pi.single p 1) := by
  have hint_prod : ∀ p j : m, Integrable (fun ω ↦ (A *ᵥ η ω) p * (B *ᵥ η ω) j) μ := by
    intro p j
    have h1 : MemLp (fun ω ↦ (A *ᵥ η ω) p) 2 μ := by
      simp_rw [mulVec, dotProduct]
      exact memLp_finsetSum Finset.univ fun a _ ↦ (hL2 a).const_mul (A p a)
    have h2 : MemLp (fun ω ↦ (B *ᵥ η ω) j) 2 μ := by
      simp_rw [mulVec, dotProduct]
      exact memLp_finsetSum Finset.univ fun b _ ↦ (hL2 b).const_mul (B j b)
    exact integrable_mul_of_memLp_two h1 h2
  have hexp : ∀ ω : Ω,
      ∑ j : m, D j (A *ᵥ η ω) * (B *ᵥ η ω) j =
        ∑ p : m, ∑ j : m, D j (Pi.single p 1) * ((A *ᵥ η ω) p * (B *ᵥ η ω) j) := by
    intro ω
    have hv : A *ᵥ η ω = ∑ p : m, ((A *ᵥ η ω) p) • Pi.single p (1 : ℝ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    have hDj : ∀ j : m, D j (A *ᵥ η ω) = ∑ p : m, (A *ᵥ η ω) p * D j (Pi.single p 1) := by
      intro j
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    simp_rw [hDj, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint_prod p j).const_mul _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_prod p j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_matrix_bilinear_eq hL2 hcov A B p j]
  exact mul_comm _ _

/-- **Expectation convergence of the dense local mobility drift ($\Delta t \to 0^+$).**
For any probability/measure space `(Ω, μ)`, any $L^2(\mu)$ unit-covariance noise vector `η`, any
`0 ≤ kBT`, any invertible square-root factor `Mhalf`, and any globally bounded continuous mobility
`M` differentiable at `Xn`, the expected local mobility drift
`∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) ∂μ` converges as `dt → 0⁺` (`𝓝[>] 0`) to
`targetMobilityDrift 𝒳 τ Xmp M kBT`. -/
theorem tendsto_integral_mobilityDriftLocal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    {Mhalf : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ}
    (hdet : IsUnit Mhalf.det) {kBT : ℝ} (hk : 0 ≤ kBT)
    (hM_cont : ∀ i j, Continuous (fun X ↦ M X i j))
    (hM_diff : ∀ i j, DifferentiableAt ℝ (fun X ↦ M X i j)
      (𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp))
    (hM_bdd : ∃ C : ℝ, ∀ X i j, |M X i j| ≤ C)
    {η : Ω → Fin (N + 1) × Fin 3 → ℝ}
    (hL2 : ∀ j, MemLp (fun ω ↦ η ω j) 2 μ)
    (hcov : ∀ a b, ∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else 0) :
    Tendsto (fun dt : ℝ ↦ ∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) ∂μ)
      (𝓝[>] 0) (𝓝 (targetMobilityDrift 𝒳 τ Xmp M kBT)) := by
  classical
  let Kn := kinematicMatrix 𝒳 τ
  let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let B := (Mhalf⁻¹)ᵀ
  let A := Kn * Kn.pinv * Mhalf
  have hAB : A * Bᵀ = Kn * Kn.pinv := by
    simp only [A, B, Matrix.transpose_transpose, Matrix.mul_assoc,
      Mhalf.mul_nonsing_inv hdet, Matrix.mul_one]
  by_cases hk0 : kBT = 0
  · subst hk0
    have hzero_fn : ∀ dt ω,
        mobilityDriftLocal 𝒳 τ Xmp M Mhalf 0 dt (η ω) = 0 := fun dt ω ↦ by
      ext i; simp [mobilityDriftLocal_def]
    have htgt : targetMobilityDrift 𝒳 τ Xmp M 0 = 0 := by
      ext i; simp [targetMobilityDrift_def]
    simp_rw [hzero_fn, integral_zero, htgt]
    exact tendsto_const_nhds
  · have hk_pos : 0 < kBT := lt_of_le_of_ne hk (Ne.symm hk0)
    obtain ⟨C, hC⟩ := hM_bdd
    obtain ⟨Kx, hKx_nn, hKx⟩ := exists_rotateAndIntegratePos_bound 𝒳 τ Xmp
    have hKM_ex : ∀ i j, ∃ Kij : ℝ, 0 ≤ Kij ∧
        ∀ X, |M X i j - M Xn i j| ≤ Kij * ‖X - Xn‖ :=
      fun i j ↦ exists_linear_bound_of_differentiableAt_of_bounded (hM_diff i j) (fun X ↦ hC X i j)
    choose KM hKM_nn hKM using hKM_ex
    let idx0 : Fin (N + 1) × Fin 3 := (0, 0)
    let Kmax : ℝ := ⨆ i, ⨆ j, KM i j
    have hKmax_nn : 0 ≤ Kmax :=
      le_trans (hKM_nn idx0 idx0) <|
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range (KM idx0))) idx0).trans
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i ↦ ⨆ j, KM i j)) idx0)
    have hKM_le : ∀ i j X, |M X i j - M Xn i j| ≤ Kmax * ‖X - Xn‖ := fun i j X ↦
      (hKM i j X).trans <| mul_le_mul_of_nonneg_right
        ((le_ciSup (Set.Finite.bddAbove (Set.finite_range (KM i))) j).trans
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i' ↦ ⨆ j', KM i' j')) i))
        (norm_nonneg _)
    let Cpinv := ‖(Kn.pinv * Mhalf).mulVecLin.toContinuousLinearMap‖
    let CB := ‖B.mulVecLin.toContinuousLinearMap‖
    let Ncard : ℝ := (Fintype.card (Fin (N + 1) × Fin 3) : ℝ)
    let Cbound : ℝ := kBT * Ncard * Kmax * Kx * Cpinv * CB
    have hbound_int : Integrable (fun ω ↦ Cbound * ‖η ω‖ ^ 2) μ :=
      (integrable_norm_sq_of_memLp hL2).const_mul Cbound
    have hη_meas : AEStronglyMeasurable η μ := (MemLp.of_eval hL2).aestronglyMeasurable
    have hF_meas : ∀ dt : ℝ,
        AEStronglyMeasurable (fun ω ↦ mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω)) μ := by
      intro dt
      have hcont : Continuous (fun w : Fin (N + 1) × Fin 3 → ℝ ↦
          mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt w) := by
        refine continuous_pi fun i ↦ ?_
        simp only [mobilityDriftLocal_def, midpointTrialPos_def, midpointTrialAlpha_def,
          brownianVelocityIncrement_def, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
          Matrix.sub_apply]
        refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
        have hXmid_cont : Continuous (fun w : Fin (N + 1) × Fin 3 → ℝ ↦
            rotateAndIntegratePos 𝒳 τ Xmp
              ((dt / 2) • ((kinematicMatrix 𝒳 τ).pinv *ᵥ
                (Real.sqrt (2 * kBT / dt) • (Mhalf *ᵥ w))))) := by
          refine (continuous_rotateAndIntegratePos 𝒳 τ Xmp).comp (continuous_pi fun r ↦ ?_)
          simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
          exact continuous_const.mul <| continuous_finsetSum _ fun a _ ↦
            continuous_const.mul <| continuous_const.mul <|
              continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_apply b)
        have hBw : Continuous (fun w : Fin (N + 1) × Fin 3 → ℝ ↦
            ∑ k, Mhalf⁻¹ᵀ j k * w k) :=
          continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k)
        exact (((hM_cont i j).comp hXmid_cont).sub continuous_const).mul hBw
      exact hcont.comp_aestronglyMeasurable hη_meas
    have hnorm_bound : ∀ dt : ℝ, dt ∈ Set.Ioi (0 : ℝ) → ∀ ω : Ω, ∀ i : Fin (N + 1) × Fin 3,
        ‖mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) i‖ ≤ Cbound * ‖η ω‖ ^ 2 := by
      intro dt hdt ω i
      have hdt_pos : 0 < dt := hdt
      let eps := (dt / 2) * Real.sqrt (2 * kBT / dt)
      have heps_mul : Real.sqrt (2 * kBT / dt) * eps = kBT := by
        calc Real.sqrt (2 * kBT / dt) * ((dt / 2) * Real.sqrt (2 * kBT / dt))
            = (dt / 2) * (Real.sqrt (2 * kBT / dt) * Real.sqrt (2 * kBT / dt)) := by ring
          _ = (dt / 2) * (2 * kBT / dt) := by rw [Real.mul_self_sqrt (by positivity)]
          _ = kBT := by field_simp [hdt_pos.ne']
      have hδ_eq : (dt / 2) • midpointTrialAlpha (kinematicMatrix 𝒳 τ)
          (brownianVelocityIncrement kBT dt Mhalf (η ω)) =
          eps • ((Kn.pinv * Mhalf) *ᵥ η ω) := by
        simp only [midpointTrialAlpha_def, brownianVelocityIncrement_def, Kn, eps, mulVec_smul,
          smul_smul, ← mulVec_mulVec]
      let Xmid := rotateAndIntegratePos 𝒳 τ Xmp (eps • ((Kn.pinv * Mhalf) *ᵥ η ω))
      have hXdiff : ‖Xmid - Xn‖ ≤ Kx * eps * ‖(Kn.pinv * Mhalf) *ᵥ η ω‖ := by
        have hX0 : rotateAndIntegratePos 𝒳 τ Xmp 0 = Xn := rotateAndIntegratePos_zero 𝒳 τ Xmp
        rw [← hX0]
        calc ‖rotateAndIntegratePos 𝒳 τ Xmp (eps • ((Kn.pinv * Mhalf) *ᵥ η ω)) -
              rotateAndIntegratePos 𝒳 τ Xmp 0‖
            ≤ Kx * ‖eps • ((Kn.pinv * Mhalf) *ᵥ η ω)‖ := hKx _
          _ = Kx * (eps * ‖(Kn.pinv * Mhalf) *ᵥ η ω‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ = Kx * eps * ‖(Kn.pinv * Mhalf) *ᵥ η ω‖ := by ring
      have hnorm_mat : ‖((M Xmid - M Xn) *ᵥ (B *ᵥ η ω)) i‖ ≤
          Ncard * (Kmax * (Kx * eps * (Cpinv * ‖η ω‖))) * (CB * ‖η ω‖) := by
        refine (norm_matrix_mulVec_entry_le (M Xmid - M Xn) (B *ᵥ η ω) i).trans ?_
        have h2 : (⨆ j, |(M Xmid - M Xn) i j|) ≤ Kmax * (Kx * eps * (Cpinv * ‖η ω‖)) :=
          (ciSup_le fun j ↦ hKM_le i j Xmid).trans <|
            mul_le_mul_of_nonneg_left
              (hXdiff.trans (mul_le_mul_of_nonneg_left
                ((Kn.pinv * Mhalf).mulVecLin.toContinuousLinearMap.le_opNorm (η ω))
                (by positivity))) hKmax_nn
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
          (B.mulVecLin.toContinuousLinearMap.le_opNorm (η ω)) (norm_nonneg _) (by positivity)
      have hval : ‖mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) i‖ =
          Real.sqrt (2 * kBT / dt) * ‖((M Xmid - M Xn) *ᵥ (B *ᵥ η ω)) i‖ := by
        rw [mobilityDriftLocal_def]
        dsimp only
        rw [midpointTrialPos_def, hδ_eq]
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rfl
      rw [hval]
      calc Real.sqrt (2 * kBT / dt) * ‖((M Xmid - M Xn) *ᵥ (B *ᵥ η ω)) i‖
          ≤ Real.sqrt (2 * kBT / dt) *
              (Ncard * (Kmax * (Kx * eps * (Cpinv * ‖η ω‖))) * (CB * ‖η ω‖)) :=
            mul_le_mul_of_nonneg_left hnorm_mat (Real.sqrt_nonneg _)
        _ = (Real.sqrt (2 * kBT / dt) * eps) * Ncard * Kmax * Kx * Cpinv * CB * ‖η ω‖ ^ 2 := by
            ring
        _ = Cbound * ‖η ω‖ ^ 2 := by rw [heps_mul]
    have h_coord : ∀ i : Fin (N + 1) × Fin 3,
        Tendsto (fun dt : ℝ ↦ ∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) i ∂μ)
          (𝓝[>] 0) (𝓝 (targetMobilityDrift 𝒳 τ Xmp M kBT i)) := by
      intro i
      let limFn : Ω → ℝ := fun ω ↦
        kBT * ∑ j, fderiv ℝ (fun X ↦ M X i j) Xn (A *ᵥ η ω) * (B *ᵥ η ω) j
      have hlim_int : ∫ ω, limFn ω ∂μ = targetMobilityDrift 𝒳 τ Xmp M kBT i := by
        simp only [limFn, integral_const_mul]
        rw [integral_matrix_fderiv_eq hL2 hcov (fun j ↦ fderiv ℝ (fun X ↦ M X i j) Xn) A B, hAB]
        rfl
      rw [← hlim_int]
      refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ Cbound * ‖η ω‖ ^ 2) ?_ ?_
        hbound_int ?_
      · exact Filter.Eventually.of_forall fun dt ↦
          (continuous_apply i).comp_aestronglyMeasurable (hF_meas dt)
      · exact eventually_nhdsWithin_of_forall fun dt hdt ↦
          Filter.Eventually.of_forall fun ω ↦ hnorm_bound dt hdt ω i
      · refine Filter.Eventually.of_forall fun ω ↦ ?_
        let v := (Kn.pinv * Mhalf) *ᵥ η ω
        let epsFn : ℝ → ℝ := fun dt ↦ (dt / 2) * Real.sqrt (2 * kBT / dt)
        have heps_tend : Tendsto epsFn (𝓝[>] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have hsq : ∀ dt ∈ Set.Ioi (0 : ℝ), epsFn dt = Real.sqrt (kBT * dt / 2) := by
              intro dt hdt
              have hdt_pos : 0 < dt := hdt
              calc (dt / 2) * Real.sqrt (2 * kBT / dt)
                  = Real.sqrt ((dt / 2) ^ 2) * Real.sqrt (2 * kBT / dt) := by
                    rw [Real.sqrt_sq (by positivity)]
                _ = Real.sqrt ((dt / 2) ^ 2 * (2 * kBT / dt)) := by
                    rw [← Real.sqrt_mul (by positivity)]
                _ = Real.sqrt (kBT * dt / 2) := by
                    congr 1; field_simp [hdt_pos.ne']
            have ht_cont : Continuous (fun dt : ℝ ↦ Real.sqrt (kBT * dt / 2)) :=
              ((continuous_const.mul continuous_id).div_const 2).sqrt
            have ht0 : Tendsto (fun dt : ℝ ↦ Real.sqrt (kBT * dt / 2)) (𝓝[>] 0) (𝓝 0) := by
              simpa using (ht_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            exact ht0.congr' (eventually_nhdsWithin_of_forall fun dt hdt ↦ (hsq dt hdt).symm)
          · refine eventually_nhdsWithin_of_forall fun dt hdt ↦ ?_
            have hdt_pos : 0 < dt := hdt
            exact mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
        have hderiv : ∀ j, HasDerivAt
            (fun t : ℝ ↦ M (rotateAndIntegratePos 𝒳 τ Xmp (t • v)) i j)
            (fderiv ℝ (fun X ↦ M X i j) Xn (Kn *ᵥ v)) 0 := fun j ↦ by
          have hpos0 : rotateAndIntegratePos 𝒳 τ Xmp ((0 : ℝ) • v) = Xn := by
            rw [zero_smul]; exact rotateAndIntegratePos_zero 𝒳 τ Xmp
          have hM' : HasFDerivAt (fun X ↦ M X i j) (fderiv ℝ (fun X ↦ M X i j) Xn)
              (rotateAndIntegratePos 𝒳 τ Xmp ((0 : ℝ) • v)) := by
            rw [hpos0]; exact (hM_diff i j).hasFDerivAt
          exact hM'.comp_hasDerivAt 0 (hasDerivAt_rotateAndIntegratePos_smul 𝒳 τ Xmp v)
        have hslope : ∀ j, Tendsto
            (fun dt : ℝ ↦ (epsFn dt)⁻¹ *
              (M (rotateAndIntegratePos 𝒳 τ Xmp (epsFn dt • v)) i j - M Xn i j))
            (𝓝[>] 0) (𝓝 (fderiv ℝ (fun X ↦ M X i j) Xn (A *ᵥ η ω))) := by
          intro j
          have hsl := (hderiv j).tendsto_slope_zero
          have h0 : M (rotateAndIntegratePos 𝒳 τ Xmp ((0 : ℝ) • v)) i j = M Xn i j := by
            rw [zero_smul, rotateAndIntegratePos_zero]
          have hAv : Kn *ᵥ v = A *ᵥ η ω := by
            simp only [v, A, Matrix.mul_assoc, ← mulVec_mulVec]
          rw [hAv] at hsl
          have hcomp := hsl.comp heps_tend
          simpa only [Function.comp_def, slope_def_module, zero_add, sub_zero, smul_eq_mul, h0]
            using hcomp
        have hsum_tend : Tendsto
            (fun dt : ℝ ↦ kBT * ∑ j, (epsFn dt)⁻¹ *
              (M (rotateAndIntegratePos 𝒳 τ Xmp (epsFn dt • v)) i j - M Xn i j) * (B *ᵥ η ω) j)
            (𝓝[>] 0) (𝓝 (limFn ω)) := by
          refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
          exact (hslope j).mul tendsto_const_nhds
        refine hsum_tend.congr' (eventually_nhdsWithin_of_forall fun dt hdt ↦ ?_)
        dsimp only
        have hdt_pos : 0 < dt := hdt
        have heps_mul : Real.sqrt (2 * kBT / dt) * epsFn dt = kBT := by
          calc Real.sqrt (2 * kBT / dt) * ((dt / 2) * Real.sqrt (2 * kBT / dt))
              = (dt / 2) * (Real.sqrt (2 * kBT / dt) * Real.sqrt (2 * kBT / dt)) := by ring
            _ = (dt / 2) * (2 * kBT / dt) := by rw [Real.mul_self_sqrt (by positivity)]
            _ = kBT := by field_simp [hdt_pos.ne']
        have heps_ne : epsFn dt ≠ 0 :=
          mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
        have hδ_eq : (dt / 2) • midpointTrialAlpha (kinematicMatrix 𝒳 τ)
            (brownianVelocityIncrement kBT dt Mhalf (η ω)) =
            epsFn dt • v := by
          simp only [midpointTrialAlpha_def, brownianVelocityIncrement_def, v, Kn, epsFn,
            mulVec_smul, smul_smul, ← mulVec_mulVec]
        rw [mobilityDriftLocal_def]
        dsimp only
        rw [midpointTrialPos_def, hδ_eq]
        simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.sub_apply]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfac : kBT * (epsFn dt)⁻¹ = Real.sqrt (2 * kBT / dt) := by
          calc kBT * (epsFn dt)⁻¹ = (Real.sqrt (2 * kBT / dt) * epsFn dt) * (epsFn dt)⁻¹ := by
                rw [heps_mul]
            _ = Real.sqrt (2 * kBT / dt) := by field_simp [heps_ne]
        calc kBT * ((epsFn dt)⁻¹ *
              (M (rotateAndIntegratePos 𝒳 τ Xmp (epsFn dt • v)) i j - M Xn i j) * (B *ᵥ η ω) j)
            = (kBT * (epsFn dt)⁻¹) *
                ((M (rotateAndIntegratePos 𝒳 τ Xmp (epsFn dt • v)) i j - M Xn i j) *
                  (B *ᵥ η ω) j) := by ring
          _ = Real.sqrt (2 * kBT / dt) *
                ((M (rotateAndIntegratePos 𝒳 τ Xmp (epsFn dt • v)) i j - M Xn i j) *
                  (B *ᵥ η ω) j) := by rw [hfac]
    rw [tendsto_pi_nhds]
    intro i
    have h_int : ∀ dt : ℝ, dt ∈ Set.Ioi 0 →
        Integrable (fun ω ↦ mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω)) μ := by
      intro dt hdt
      refine Integrable.mono' hbound_int (hF_meas dt) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      exact hnorm_bound dt hdt ω
    have h_apply : ∀ᶠ dt in 𝓝[>] 0,
        (∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) ∂μ) i =
          ∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η ω) i ∂μ :=
      eventually_nhdsWithin_of_forall fun dt hdt ↦
        ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm (h_int dt hdt)).symm
    exact (h_coord i).congr' (h_apply.mono fun _ h ↦ h.symm)

/-- **Expectation convergence of the nonlocal RFD mobility drift ($\delta \to 0$).**
For any measure space `(Ω, μ)`, any $L^2(\mu)$ unit-covariance noise vector `ηRFD`, any `L ≠ 0`,
and any globally bounded continuous mobility `M` differentiable at `Xn`, the expected RFD mobility
drift `∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) ∂μ` converges as `δ → 0` (`𝓝[≠] 0`)
to `targetMobilityDrift 𝒳 τ Xmp M kBT`. -/
theorem tendsto_integral_mobilityDriftRFD {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (kBT : ℝ) {L : ℝ} (hL : L ≠ 0)
    (hM_cont : ∀ i j, Continuous (fun X ↦ M X i j))
    (hM_diff : ∀ i j, DifferentiableAt ℝ (fun X ↦ M X i j)
      (𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp))
    (hM_bdd : ∃ C : ℝ, ∀ X i j, |M X i j| ≤ C)
    {ηRFD : Ω → Fin (N + 1) × Fin 3 → ℝ}
    (hL2 : ∀ j, MemLp (fun ω ↦ ηRFD ω j) 2 μ)
    (hcov : ∀ a b, ∫ ω, ηRFD ω a * ηRFD ω b ∂μ = if a = b then 1 else 0) :
    Tendsto (fun δ : ℝ ↦ ∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) ∂μ)
      (𝓝[≠] 0) (𝓝 (targetMobilityDrift 𝒳 τ Xmp M kBT)) := by
  classical
  let Kn := kinematicMatrix 𝒳 τ
  let Xn := 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let P := Kn * Kn.pinv
  obtain ⟨C, hC⟩ := hM_bdd
  obtain ⟨Kx, hKx_nn, hKx⟩ := exists_rotateAndIntegratePos_bound 𝒳 τ Xmp
  have hKM_ex : ∀ i j, ∃ Kij : ℝ, 0 ≤ Kij ∧
      ∀ X, |M X i j - M Xn i j| ≤ Kij * ‖X - Xn‖ :=
    fun i j ↦ exists_linear_bound_of_differentiableAt_of_bounded (hM_diff i j) (fun X ↦ hC X i j)
  choose KM hKM_nn hKM using hKM_ex
  let idx0 : Fin (N + 1) × Fin 3 := (0, 0)
  let Kmax : ℝ := ⨆ i, ⨆ j, KM i j
  have hKmax_nn : 0 ≤ Kmax :=
    le_trans (hKM_nn idx0 idx0) <|
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range (KM idx0))) idx0).trans
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i ↦ ⨆ j, KM i j)) idx0)
  have hKM_le : ∀ i j X, |M X i j - M Xn i j| ≤ Kmax * ‖X - Xn‖ := fun i j X ↦
    (hKM i j X).trans <| mul_le_mul_of_nonneg_right
      ((le_ciSup (Set.Finite.bddAbove (Set.finite_range (KM i))) j).trans
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i' ↦ ⨆ j', KM i' j')) i))
      (norm_nonneg _)
  let Cpinv := ‖Kn.pinv.mulVecLin.toContinuousLinearMap‖
  let Ncard : ℝ := (Fintype.card (Fin (N + 1) × Fin 3) : ℝ)
  let Cbound : ℝ := |kBT| * Ncard * Kmax * Kx * Cpinv
  have hbound_int : Integrable (fun ω ↦ Cbound * ‖ηRFD ω‖ ^ 2) μ :=
    (integrable_norm_sq_of_memLp hL2).const_mul Cbound
  have hη_meas : AEStronglyMeasurable ηRFD μ := (MemLp.of_eval hL2).aestronglyMeasurable
  have hF_meas : ∀ δ : ℝ,
      AEStronglyMeasurable (fun ω ↦ mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω)) μ := by
    intro δ
    have hcont : Continuous (fun w : Fin (N + 1) × Fin 3 → ℝ ↦
        mobilityDriftRFD 𝒳 τ Xmp M kBT δ L w) := by
      refine continuous_pi fun i ↦ ?_
      simp only [mobilityDriftRFD_def, rfdPerturbedPos_def, Pi.smul_apply, smul_eq_mul, mulVec,
        dotProduct, Matrix.sub_apply]
      refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
      have hXrfd_cont : Continuous (fun w : Fin (N + 1) × Fin 3 → ℝ ↦
          rotateAndIntegratePos 𝒳 τ Xmp ((δ * L) • ((kinematicMatrix 𝒳 τ).pinv *ᵥ w))) := by
        refine (continuous_rotateAndIntegratePos 𝒳 τ Xmp).comp (continuous_pi fun r ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
        exact continuous_const.mul <|
          continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)
      exact (((hM_cont i j).comp hXrfd_cont).sub continuous_const).mul (continuous_apply j)
    exact hcont.comp_aestronglyMeasurable hη_meas
  have hnorm_bound : ∀ δ : ℝ, δ ≠ 0 → ∀ ω : Ω, ∀ i : Fin (N + 1) × Fin 3,
      ‖mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) i‖ ≤ Cbound * ‖ηRFD ω‖ ^ 2 := by
    intro δ hδ ω i
    have hdL_ne : δ * L ≠ 0 := mul_ne_zero hδ hL
    let Xrfd := rotateAndIntegratePos 𝒳 τ Xmp ((δ * L) • (Kn.pinv *ᵥ ηRFD ω))
    have hXdiff : ‖Xrfd - Xn‖ ≤ Kx * |δ * L| * (Cpinv * ‖ηRFD ω‖) := by
      have hX0 : rotateAndIntegratePos 𝒳 τ Xmp 0 = Xn := rotateAndIntegratePos_zero 𝒳 τ Xmp
      rw [← hX0]
      calc ‖rotateAndIntegratePos 𝒳 τ Xmp ((δ * L) • (Kn.pinv *ᵥ ηRFD ω)) -
            rotateAndIntegratePos 𝒳 τ Xmp 0‖
          ≤ Kx * ‖(δ * L) • (Kn.pinv *ᵥ ηRFD ω)‖ := hKx _
        _ = Kx * (|δ * L| * ‖Kn.pinv *ᵥ ηRFD ω‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Kx * (|δ * L| * (Cpinv * ‖ηRFD ω‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Kn.pinv.mulVecLin.toContinuousLinearMap.le_opNorm (ηRFD ω)) (abs_nonneg _))
              hKx_nn
        _ = Kx * |δ * L| * (Cpinv * ‖ηRFD ω‖) := by ring
    have hnorm_mat : ‖((M Xrfd - M Xn) *ᵥ ηRFD ω) i‖ ≤
        Ncard * (Kmax * (Kx * |δ * L| * (Cpinv * ‖ηRFD ω‖))) * ‖ηRFD ω‖ := by
      refine (norm_matrix_mulVec_entry_le (M Xrfd - M Xn) (ηRFD ω) i).trans ?_
      have h2 : (⨆ j, |(M Xrfd - M Xn) i j|) ≤ Kmax * (Kx * |δ * L| * (Cpinv * ‖ηRFD ω‖)) :=
        (ciSup_le fun j ↦ hKM_le i j Xrfd).trans (mul_le_mul_of_nonneg_left hXdiff hKmax_nn)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) (norm_nonneg _)
    have hval : ‖mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) i‖ =
        |kBT / (δ * L)| * ‖((M Xrfd - M Xn) *ᵥ ηRFD ω) i‖ := by
      rw [mobilityDriftRFD_def]
      dsimp only
      rw [rfdPerturbedPos_def]
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rfl
    rw [hval]
    calc |kBT / (δ * L)| * ‖((M Xrfd - M Xn) *ᵥ ηRFD ω) i‖
        ≤ (|kBT| / |δ * L|) *
            (Ncard * (Kmax * (Kx * |δ * L| * (Cpinv * ‖ηRFD ω‖))) * ‖ηRFD ω‖) := by
          rw [abs_div]; exact mul_le_mul_of_nonneg_left hnorm_mat (by positivity)
      _ = Cbound * ‖ηRFD ω‖ ^ 2 := by
          have habs : |δ * L| ≠ 0 := abs_ne_zero.mpr hdL_ne
          dsimp only [Cbound]
          field_simp [habs]
  have h_coord : ∀ i : Fin (N + 1) × Fin 3,
      Tendsto (fun δ : ℝ ↦ ∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) i ∂μ)
        (𝓝[≠] 0) (𝓝 (targetMobilityDrift 𝒳 τ Xmp M kBT i)) := by
    intro i
    let limFn : Ω → ℝ := fun ω ↦
      kBT * ∑ j, fderiv ℝ (fun X ↦ M X i j) Xn (P *ᵥ ηRFD ω) * ηRFD ω j
    have hlim_int : ∫ ω, limFn ω ∂μ = targetMobilityDrift 𝒳 τ Xmp M kBT i := by
      simp only [limFn, integral_const_mul]
      have h1 : P * (1 : Matrix _ _ ℝ)ᵀ = P := by simp
      have hB : ∀ ω, (1 : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ) *ᵥ ηRFD ω =
          ηRFD ω := fun ω ↦ one_mulVec (ηRFD ω)
      have h_eq := integral_matrix_fderiv_eq hL2 hcov (fun j ↦ fderiv ℝ (fun X ↦ M X i j) Xn) P 1
      simp only [h1, hB] at h_eq
      rw [h_eq]
      rfl
    rw [← hlim_int]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ Cbound * ‖ηRFD ω‖ ^ 2) ?_ ?_
      hbound_int ?_
    · exact Filter.Eventually.of_forall fun δ ↦
        (continuous_apply i).comp_aestronglyMeasurable (hF_meas δ)
    · exact eventually_nhdsWithin_of_forall fun δ hδ ↦
        Filter.Eventually.of_forall fun ω ↦ hnorm_bound δ hδ ω i
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      let v := Kn.pinv *ᵥ ηRFD ω
      have ht_tend : Tendsto (fun δ : ℝ ↦ δ * L) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun δ hδ ↦ mul_ne_zero hδ hL⟩
        have ht0 : Tendsto (fun δ : ℝ ↦ δ * L) (𝓝 0) (𝓝 (0 * L)) :=
          tendsto_id.mul tendsto_const_nhds
        rw [zero_mul] at ht0
        exact ht0.mono_left nhdsWithin_le_nhds
      have hderiv : ∀ j, HasDerivAt
          (fun t : ℝ ↦ M (rotateAndIntegratePos 𝒳 τ Xmp (t • v)) i j)
          (fderiv ℝ (fun X ↦ M X i j) Xn (Kn *ᵥ v)) 0 := fun j ↦ by
        have hpos0 : rotateAndIntegratePos 𝒳 τ Xmp ((0 : ℝ) • v) = Xn := by
          rw [zero_smul]; exact rotateAndIntegratePos_zero 𝒳 τ Xmp
        have hM' : HasFDerivAt (fun X ↦ M X i j) (fderiv ℝ (fun X ↦ M X i j) Xn)
            (rotateAndIntegratePos 𝒳 τ Xmp ((0 : ℝ) • v)) := by
          rw [hpos0]; exact (hM_diff i j).hasFDerivAt
        exact hM'.comp_hasDerivAt 0 (hasDerivAt_rotateAndIntegratePos_smul 𝒳 τ Xmp v)
      have hslope : ∀ j, Tendsto
          (fun δ : ℝ ↦ (δ * L)⁻¹ *
            (M (rotateAndIntegratePos 𝒳 τ Xmp ((δ * L) • v)) i j - M Xn i j))
          (𝓝[≠] 0) (𝓝 (fderiv ℝ (fun X ↦ M X i j) Xn (P *ᵥ ηRFD ω))) := by
        intro j
        have hsl := (hderiv j).tendsto_slope_zero
        have h0 : M (rotateAndIntegratePos 𝒳 τ Xmp ((0 : ℝ) • v)) i j = M Xn i j := by
          rw [zero_smul, rotateAndIntegratePos_zero]
        have hPv : Kn *ᵥ v = P *ᵥ ηRFD ω := by
          simp only [v, P, ← mulVec_mulVec]
        rw [hPv] at hsl
        have hcomp := hsl.comp ht_tend
        simpa only [Function.comp_def, slope_def_module, zero_add, sub_zero, smul_eq_mul, h0]
          using hcomp
      have hsum_tend : Tendsto
          (fun δ : ℝ ↦ kBT * ∑ j, (δ * L)⁻¹ *
            (M (rotateAndIntegratePos 𝒳 τ Xmp ((δ * L) • v)) i j - M Xn i j) * ηRFD ω j)
          (𝓝[≠] 0) (𝓝 (limFn ω)) := by
        refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
        exact (hslope j).mul tendsto_const_nhds
      refine hsum_tend.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ ?_)
      simp only [mobilityDriftRFD_def, rfdPerturbedPos_def, v, Pi.smul_apply, smul_eq_mul,
        mulVec, dotProduct, Matrix.sub_apply]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
  rw [tendsto_pi_nhds]
  intro i
  have h_int : ∀ δ : ℝ, δ ∈ ({(0 : ℝ)}ᶜ : Set ℝ) →
      Integrable (fun ω ↦ mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω)) μ := by
    intro δ hδ
    refine Integrable.mono' hbound_int (hF_meas δ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact hnorm_bound δ hδ ω
  have h_apply : ∀ᶠ δ in 𝓝[≠] 0,
      (∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) ∂μ) i =
        ∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (ηRFD ω) i ∂μ :=
    eventually_nhdsWithin_of_forall fun δ hδ ↦
      ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm (h_int δ hδ)).symm
  exact (h_coord i).congr' (h_apply.mono fun _ h ↦ h.symm)

/-- **Expectation equivalence between dense local mobility drift and nonlocal RFD drift.**
Both `∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η₁ ω) ∂μ₁` (as `dt → 0⁺`) and
`∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (η₂ ω) ∂μ₂` (as `δ → 0`) converge to the identical
limiting mobility drift `targetMobilityDrift 𝒳 τ Xmp M kBT`. -/
theorem mobilityDrift_expectation_equivalence {N : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (M : (Fin (N + 1) × Fin 3 → ℝ) →
      Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    {Mhalf : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ}
    (hdet : IsUnit Mhalf.det) {kBT : ℝ} (hk : 0 ≤ kBT) {L : ℝ} (hL : L ≠ 0)
    (hM_cont : ∀ i j, Continuous (fun X ↦ M X i j))
    (hM_diff : ∀ i j, DifferentiableAt ℝ (fun X ↦ M X i j)
      (𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp))
    (hM_bdd : ∃ C : ℝ, ∀ X i j, |M X i j| ≤ C)
    {η₁ : Ω₁ → Fin (N + 1) × Fin 3 → ℝ} {η₂ : Ω₂ → Fin (N + 1) × Fin 3 → ℝ}
    (hL2₁ : ∀ j, MemLp (fun ω ↦ η₁ ω j) 2 μ₁)
    (hcov₁ : ∀ a b, ∫ ω, η₁ ω a * η₁ ω b ∂μ₁ = if a = b then 1 else 0)
    (hL2₂ : ∀ j, MemLp (fun ω ↦ η₂ ω j) 2 μ₂)
    (hcov₂ : ∀ a b, ∫ ω, η₂ ω a * η₂ ω b ∂μ₂ = if a = b then 1 else 0) :
    Tendsto (fun dt : ℝ ↦ ∫ ω, mobilityDriftLocal 𝒳 τ Xmp M Mhalf kBT dt (η₁ ω) ∂μ₁)
        (𝓝[>] 0) (𝓝 (targetMobilityDrift 𝒳 τ Xmp M kBT)) ∧
      Tendsto (fun δ : ℝ ↦ ∫ ω, mobilityDriftRFD 𝒳 τ Xmp M kBT δ L (η₂ ω) ∂μ₂)
        (𝓝[≠] 0) (𝓝 (targetMobilityDrift 𝒳 τ Xmp M kBT)) :=
  ⟨tendsto_integral_mobilityDriftLocal 𝒳 τ Xmp M hdet hk hM_cont hM_diff hM_bdd hL2₁ hcov₁,
   tendsto_integral_mobilityDriftRFD 𝒳 τ Xmp M kBT hL hM_cont hM_diff hM_bdd hL2₂ hcov₂⟩

end BrownianMidpoint

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- **Finite Rademacher probability witness**: for every finite index type `m`, there exists an
explicit probability space `(Ω, μ)` and coordinatewise i.i.d. Rademacher noise `η : Ω → m → ℝ` in
$L^2(\mu)$ with exact zero mean and unit covariance `∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else
0`. -/
theorem exists_rademacherProbabilityWitness.{u} (m : Type u) [Finite m] [DecidableEq m] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (η : Ω → m → ℝ),
      (∀ j, MemLp (fun ω ↦ η ω j) 2 μ) ∧
      (∀ j, ∫ ω, η ω j ∂μ = 0) ∧
      (∀ a b, ∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else 0) := by
  have : Fintype m := Fintype.ofFinite m
  let Ω := m → Bool
  let instM : MeasurableSpace Ω := inferInstance
  let c : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ Fintype.card m
  let μ : Measure Ω := c • Measure.count
  have hcnt : Measure.count (Set.univ : Set Ω) = (2 : ℝ≥0∞) ^ Fintype.card m := by
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, smul_apply, smul_eq_mul, hcnt, c]
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let η : Ω → m → ℝ := fun ω j ↦ if ω j then 1 else -1
  have hη_L2 : ∀ j : m, MemLp (fun ω ↦ η ω j) 2 μ := fun j ↦
    MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [η, Real.norm_eq_abs]; split_ifs <;> norm_num)
  let flip (j : m) (ω : Ω) : Ω := Function.update ω j (!ω j)
  have hflip_invol : ∀ j : m, Function.Involutive (flip j) := fun j ω ↦ by
    ext k
    by_cases hk : k = j
    · subst hk; simp [flip]
    · simp [flip, hk]
  have hsum_zero : ∀ j : m, ∑ ω : Ω, η ω j = 0 := fun j ↦ by
    have hinv : ∑ ω : Ω, η ω j = ∑ ω : Ω, η (flip j ω) j :=
      (Equiv.sum_comp (hflip_invol j).toPerm (fun ω ↦ η ω j)).symm
    have hneg : ∑ ω : Ω, η (flip j ω) j = -∑ ω : Ω, η ω j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [η, flip, Function.update_self]
      cases ω j <;> norm_num
    linarith
  have h_int_formula : ∀ f : Ω → ℝ, ∫ ω, f ω ∂μ = ((1 / 2 : ℝ) ^ Fintype.card m) * ∑ ω : Ω, f ω :=
    fun f ↦ by
      rw [integral_smul_measure, integral_count]
      simp only [c, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div,
        smul_eq_mul]
  have hη_mean : ∀ j : m, ∫ ω, η ω j ∂μ = 0 := fun j ↦ by
    rw [h_int_formula, hsum_zero j, mul_zero]
  have hη_cov : ∀ a b : m, ∫ ω, η ω a * η ω b ∂μ = if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      have h1 : (fun ω : Ω ↦ η ω a * η ω a) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp only [η]; cases ω a <;> norm_num
      simp only [↓reduceIte, h1, integral_const, measureReal_def, hμ_univ, ENNReal.toReal_one,
        smul_eq_mul, mul_one]
    · have hsum_ab : ∑ ω : Ω, η ω a * η ω b = 0 := by
        have hinv : ∑ ω : Ω, η ω a * η ω b = ∑ ω : Ω, η (flip a ω) a * η (flip a ω) b :=
          (Equiv.sum_comp (hflip_invol a).toPerm (fun ω ↦ η ω a * η ω b)).symm
        have hneg : ∑ ω : Ω, η (flip a ω) a * η (flip a ω) b = -∑ ω : Ω, η ω a * η ω b := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have hne : b ≠ a := Ne.symm hab
          simp only [η, flip, Function.update_self, Function.update_of_ne hne]
          cases ω a <;> cases ω b <;> norm_num
        linarith
      simp only [hab, ↓reduceIte, h_int_formula, hsum_ab, mul_zero]
  exact ⟨Ω, instM, μ, hprob, η, hη_L2, hη_mean, hη_cov⟩

/-- Discrete midpoint-centered integration matrix for a 2-segment 3D filament (`N = 2`, 3 nodes),
mapping `(τ₀, τ₁, X_MP)` to `(X₀, X₁, X₂)` with `X₁ - X₀ = τ₀`, `X₂ - X₁ = τ₁`, and
`(X₀ + X₁ + X₂) / 3 = X_MP`. -/
def filamentIntegrator2 : Matrix (Fin 3 × Fin 3) ((Fin 2 × Fin 3) ⊕ Fin 3) ℝ :=
  Matrix.of fun (node, c) col ↦
    match col with
    | Sum.inl (seg, c') =>
        if c = c' then
          if seg = 0 then (if node = 0 then (-2 / 3 : ℝ) else 1 / 3)
          else (if node = 2 then (2 / 3 : ℝ) else -1 / 3)
        else 0
    | Sum.inr c' => if c = c' then 1 else 0

/-- Smooth, globally bounded, strictly positive-definite position-dependent mobility field
$\widetilde{\mathbf{M}}(\mathbf{X}) = \big(2 + (1 + \|\mathbf{X}\|_2^2)^{-1}\big)\mathbf{I}$
on a 2-segment filament (`N = 2`, 9 DOFs). -/
def sampleSmoothMobility (X : Fin 3 × Fin 3 → ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  (2 + (1 + ∑ r : Fin 3 × Fin 3, X r ^ 2)⁻¹) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)

private lemma posDef_sampleSmoothMobility (X : Fin 3 × Fin 3 → ℝ) :
    (sampleSmoothMobility X).PosDef := by
  have hsum : 0 ≤ ∑ r : Fin 3 × Fin 3, X r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpos : 0 < 2 + (1 + ∑ r : Fin 3 × Fin 3, X r ^ 2)⁻¹ := by positivity
  exact Matrix.PosDef.one.smul hpos

private lemma continuous_sampleSmoothMobility (i j : Fin 3 × Fin 3) :
    Continuous (fun X ↦ sampleSmoothMobility X i j) := by
  simp only [sampleSmoothMobility, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hden : ∀ X : Fin 3 × Fin 3 → ℝ, 1 + ∑ r : Fin 3 × Fin 3, X r ^ 2 ≠ 0 := fun X ↦ by
    have hsum : 0 ≤ ∑ r : Fin 3 × Fin 3, X r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hcont_den : Continuous (fun X : Fin 3 × Fin 3 → ℝ ↦ 1 + ∑ r, X r ^ 2) :=
    continuous_const.add (continuous_finsetSum _ fun r _ ↦ (continuous_apply r).pow 2)
  exact (continuous_const.add (hcont_den.inv₀ hden)).mul continuous_const

private lemma differentiableAt_sampleSmoothMobility (X₀ : Fin 3 × Fin 3 → ℝ) (i j : Fin 3 × Fin 3) :
    DifferentiableAt ℝ (fun X ↦ sampleSmoothMobility X i j) X₀ := by
  simp only [sampleSmoothMobility, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hden : 1 + ∑ r : Fin 3 × Fin 3, X₀ r ^ 2 ≠ 0 := by
    have hsum : 0 ≤ ∑ r : Fin 3 × Fin 3, X₀ r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hdiff_den : DifferentiableAt ℝ (fun X : Fin 3 × Fin 3 → ℝ ↦ 1 + ∑ r, X r ^ 2) X₀ :=
    (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_apply r X₀).pow 2)
  exact ((differentiableAt_const _).add (hdiff_den.inv hden)).mul_const _

private lemma bounded_sampleSmoothMobility :
    ∃ C : ℝ, ∀ X i j, |sampleSmoothMobility X i j| ≤ C := by
  refine ⟨3, fun X i j ↦ ?_⟩
  simp only [sampleSmoothMobility, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : 0 ≤ ∑ r : Fin 3 × Fin 3, X r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinv_nn : 0 ≤ (1 + ∑ r : Fin 3 × Fin 3, X r ^ 2)⁻¹ := by positivity
  have hinv_le : (1 + ∑ r : Fin 3 × Fin 3, X r ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]
    linarith
  split_ifs
  · rw [mul_one, abs_of_nonneg (by positivity)]
    linarith
  · simp

/-- **Non-vacuity witness for the full deterministic and Brownian temporal integrator.**
Instantiates a non-degenerate curved `N = 2` filament (`τ 0 = e₀`, `τ 1 = e₁`), the discrete
antiderivative matrix `filamentIntegrator2`, the non-constant smooth bounded positive-definite
mobility `sampleSmoothMobility`, `Lmat = 1`, positive temperature `kBT = 1`, positive step
`dt = 1 / 2`, and Rademacher noise, proving simultaneous satisfiability of unit tangents,
deterministic backward Euler solvability and energy decay, Brownian midpoint solvability, and
expectation equivalence of local vs RFD mobility drifts. -/
theorem brownianMidpoint_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (η : Ω → Fin 3 × Fin 3 → ℝ)
      (τ : Fin 2 → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
      (Lmat Lhalf : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
      (Mhalf : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
      (kBT dt L : ℝ),
      0 < kBT ∧ 0 < dt ∧ L ≠ 0 ∧
      (∀ p : Fin 2, τ p ⬝ᵥ τ p = 1) ∧
      Lmat.PosSemidef ∧ Lhalf * Lhalfᵀ = Lmat ∧
      (sampleSmoothMobility (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp)).PosDef ∧
      Mhalf * Mhalfᵀ =
        sampleSmoothMobility (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp) ∧
      IsUnit Mhalf.det ∧
      (∃ Λdet αdet,
        IsImplicitBESolution
          (sampleSmoothMobility (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp))
          Lmat (kinematicMatrix filamentIntegrator2 τ) dt
          (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp) 0 Λdet αdet ∧
        discreteBendingEnergy Lmat
            (linearizedPositionUpdate (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp)
              dt (kinematicMatrix filamentIntegrator2 τ) αdet) ≤
          discreteBendingEnergy Lmat (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp)) ∧
      (∀ ω : Ω, ∃ Λmid αmid,
        let Kn := kinematicMatrix filamentIntegrator2 τ
        let UB := brownianVelocityIncrement kBT dt Mhalf (η ω)
        let αstar := midpointTrialAlpha Kn UB
        let stMid := midpointTrialState filamentIntegrator2 τ Xmp dt αstar
        let Xmid := stMid.2.2
        let Kmid := kinematicMatrix filamentIntegrator2 stMid.1
        let UMD := mobilityDriftLocal filamentIntegrator2 τ Xmp sampleSmoothMobility Mhalf kBT dt
          (η ω)
        let UMBE := mbeVelocityIncrement kBT
          (sampleSmoothMobility (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp))
          Lhalf (η ω)
        IsMidpointBrownianSolution (sampleSmoothMobility Xmid) Lmat Kmid dt
          (filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp)
          (midpointExternalVelocity UB UMBE UMD) Λmid αmid ∧
        (∀ p : Fin 2, (midpointNextStep filamentIntegrator2 τ Xmp dt αmid).1 p ⬝ᵥ
          (midpointNextStep filamentIntegrator2 τ Xmp dt αmid).1 p = 1)) ∧
      Tendsto (fun t : ℝ ↦ ∫ ω, mobilityDriftLocal filamentIntegrator2 τ Xmp
          sampleSmoothMobility Mhalf kBT t (η ω) ∂μ)
        (𝓝[>] 0) (𝓝 (targetMobilityDrift filamentIntegrator2 τ Xmp sampleSmoothMobility kBT)) ∧
      Tendsto (fun δ : ℝ ↦ ∫ ω, mobilityDriftRFD filamentIntegrator2 τ Xmp
          sampleSmoothMobility kBT δ L (η ω) ∂μ)
        (𝓝[≠] 0) (𝓝 (targetMobilityDrift filamentIntegrator2 τ Xmp sampleSmoothMobility kBT)) := by
  obtain ⟨Ω, instM, μ, hprob, η, hL2, _, hcov⟩ :=
    exists_rademacherProbabilityWitness (Fin 3 × Fin 3)
  let τ : Fin 2 → Fin 3 → ℝ := fun p ↦ if p = 0 then ![1, 0, 0] else ![0, 1, 0]
  let Xmp : Fin 3 → ℝ := ![1, 2, 0]
  let Xn : Fin 3 × Fin 3 → ℝ := filamentIntegrator2 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp
  let Lmat : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := 1
  let Lhalf : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := 1
  let c₀ : ℝ := 2 + (1 + ∑ r : Fin 3 × Fin 3, Xn r ^ 2)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have hsum : 0 ≤ ∑ r : Fin 3 × Fin 3, Xn r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  let Mhalf : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := Real.sqrt c₀ • 1
  have hτ : ∀ p : Fin 2, τ p ⬝ᵥ τ p = 1 := fun p ↦ by
    fin_cases p <;> simp [τ, dotProduct, Fin.sum_univ_three]
  have hL : Lmat.PosSemidef := Matrix.PosDef.one.posSemidef
  have hLL : Lhalf * Lhalfᵀ = Lmat := by simp [Lhalf, Lmat]
  have hMn : (sampleSmoothMobility Xn).PosDef := posDef_sampleSmoothMobility Xn
  have hMM : Mhalf * Mhalfᵀ = sampleSmoothMobility Xn := by
    simp only [Mhalf, sampleSmoothMobility, c₀, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [Real.mul_self_sqrt hc₀_pos.le]
  have hdet : IsUnit Mhalf.det := by
    dsimp only [Mhalf]
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr hc₀_pos).ne')
  have hk : (0 : ℝ) < 1 := zero_lt_one
  have hdt : (0 : ℝ) < 1 / 2 := by norm_num
  have hLne : (1 : ℝ) ≠ 0 := one_ne_zero
  obtain ⟨Λdet, αdet, hBE⟩ := exists_isImplicitBESolution hMn hL
    (kinematicMatrix filamentIntegrator2 τ) hdt.le Xn 0
  have hle := discreteBendingEnergy_linearizedPositionUpdate_le hMn hL hdt.le hBE
  have hmid : ∀ ω : Ω, ∃ Λmid αmid,
      let Kn := kinematicMatrix filamentIntegrator2 τ
      let UB := brownianVelocityIncrement 1 (1 / 2) Mhalf (η ω)
      let αstar := midpointTrialAlpha Kn UB
      let stMid := midpointTrialState filamentIntegrator2 τ Xmp (1 / 2) αstar
      let Xmid := stMid.2.2
      let Kmid := kinematicMatrix filamentIntegrator2 stMid.1
      let UMD := mobilityDriftLocal filamentIntegrator2 τ Xmp sampleSmoothMobility Mhalf 1 (1 / 2)
        (η ω)
      let UMBE := mbeVelocityIncrement 1 (sampleSmoothMobility Xn) Lhalf (η ω)
      IsMidpointBrownianSolution (sampleSmoothMobility Xmid) Lmat Kmid (1 / 2) Xn
        (midpointExternalVelocity UB UMBE UMD) Λmid αmid ∧
      (∀ p : Fin 2, (midpointNextStep filamentIntegrator2 τ Xmp (1 / 2) αmid).1 p ⬝ᵥ
        (midpointNextStep filamentIntegrator2 τ Xmp (1 / 2) αmid).1 p = 1) := fun ω ↦ by
    dsimp only
    let stMid := midpointTrialState filamentIntegrator2 τ Xmp (1 / 2)
      (midpointTrialAlpha (kinematicMatrix filamentIntegrator2 τ)
        (brownianVelocityIncrement 1 (1 / 2) Mhalf (η ω)))
    obtain ⟨Λmid, αmid, hsol⟩ := exists_isMidpointBrownianSolution
      (posDef_sampleSmoothMobility stMid.2.2) hL (kinematicMatrix filamentIntegrator2 stMid.1)
      hdt.le Xn
      (midpointExternalVelocity (brownianVelocityIncrement 1 (1 / 2) Mhalf (η ω))
        (mbeVelocityIncrement 1 (sampleSmoothMobility Xn) Lhalf (η ω))
        (mobilityDriftLocal filamentIntegrator2 τ Xmp sampleSmoothMobility Mhalf 1 (1 / 2) (η ω)))
    exact ⟨Λmid, αmid, hsol, fun p ↦
      midpointNextStep_unit_tangents filamentIntegrator2 hτ Xmp (1 / 2) αmid p⟩
  obtain ⟨htloc, htrfd⟩ := mobilityDrift_expectation_equivalence filamentIntegrator2 τ Xmp
    sampleSmoothMobility hdet hk.le hLne continuous_sampleSmoothMobility
    (differentiableAt_sampleSmoothMobility Xn) bounded_sampleSmoothMobility hL2 hcov hL2 hcov
  exact ⟨Ω, instM, μ, hprob, η, τ, Xmp, Lmat, Lhalf, Mhalf, 1, 1 / 2, 1,
    hk, hdt, hLne, hτ, hL, hLL, hMn, hMM, hdet, ⟨Λdet, αdet, hBE, hle⟩, hmid, htloc, htrfd⟩

end NonVacuity

end Papers.arxiv_2408_15913
