module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson,
   P. N. Smith, C. C. Pain, "Coarsening and parallelism with reduction multigrids for hyperbolic
   Boltzmann transport", arXiv:2408.08262, https://arxiv.org/abs/2408.08262. Original paper
   UK Ministry of Defence © Crown owned copyright 2024/AWE, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Boltzmann Transport Discretisation and Sub-Grid Scale Schur Elimination

This module formalizes the continuous first-order time-independent Boltzmann Transport Equation
(BTE), its Sub-Grid Scale (SGS) continuous/discontinuous Galerkin finite-element block system, the
exact three-step Schur-complement elimination algorithm, the angular block-diagonal decoupling under
uniform angular discretisations, and an explicit stabilized finite-element witness demonstrating
asymmetry, non-normality, and permutation-invariant non-triangularity of the Schur-complement
streaming/removal operator.

## Main declarations

* `Papers.arxiv_2408_08262.scatteringOperator`, `Papers.arxiv_2408_08262.streamingOperator`,
  `Papers.arxiv_2408_08262.bteOperator`: continuous scattering, directional streaming, and BTE
  operators on `EuclideanSpace ℝ (Fin d)`, with `ℝ`-linearity and `bteOperator_streamingLimit`.
* `Papers.arxiv_2408_08262.sgsBlockMatrix`, `Papers.arxiv_2408_08262.sgsSchurOperator`,
  `Papers.arxiv_2408_08262.sgsModifiedSource`, `Papers.arxiv_2408_08262.sgsFineCorrection`,
  `Papers.arxiv_2408_08262.sgsCombinedSolution`: the `2 × 2` CG/DG SGS block matrix,
  Schur-complement operator `A - B * Dhat⁻¹ * C`, modified coarse source, fine-scale correction,
  and reconstructed solution.
* `Papers.arxiv_2408_08262.sgsThreeStep_iff_blockSystem`,
  `Papers.arxiv_2408_08262.sgsBlockMatrix_inv_eq`: equivalence of the three-step Schur elimination
  algorithm with the full block system and explicit block inverse via Schur complement.
* `Papers.arxiv_2408_08262.angularBlockMatrix`,
  `Papers.arxiv_2408_08262.angularBlockMatrix_mul`,
  `Papers.arxiv_2408_08262.angularBlockMatrix_one`,
  `Papers.arxiv_2408_08262.isUnit_angularBlockMatrix_iff`,
  `Papers.arxiv_2408_08262.sgsSchurOperator_angularBlock`: angular block-diagonal matrix algebra
  and angle-by-angle decoupling of the SGS Schur complement.
* `Papers.arxiv_2408_08262.SgsDiscretisation`, `Papers.arxiv_2408_08262.sgsAdvectionWitness`:
  1D stabilized CG/DG advection-reaction SGS discretisation on `Fin 3` and `Fin 2` over `ℝ` proving
  invertibility of `Dhat` and `S`, asymmetry, non-normality, bidirectional off-diagonal coupling,
  and non-triangularity under every permutation of unknowns.

## Source correspondence

Corresponds to Section 2 (`Discretisation`) of S. Dargaville, R. P. Smedley-Stevenson, P. N. Smith,
and C. C. Pain, *Coarsening and parallelism with reduction multigrids for hyperbolic Boltzmann
transport*, `arXiv:2408.08262`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08262

open scoped Matrix

/-! ### 1. Continuous first-order Boltzmann Transport Equation -/

noncomputable section ContinuousBTE

open MeasureTheory

/-- Integral scattering operator of the continuous Boltzmann Transport Equation:
`(scatteringOperator σs μΩ μE ψ) r ω e = ∫ ω', (∫ e', σs r ω' ω e' e * ψ r ω' e' ∂μE) ∂μΩ`. -/
def scatteringOperator {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (σs : EuclideanSpace ℝ (Fin d) → Ω → Ω → E → E → ℝ) (μΩ : Measure Ω) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ) : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ :=
  fun r ω e ↦ ∫ ω', (∫ e', σs r ω' ω e' e * ψ r ω' e' ∂μE) ∂μΩ

/-- Definitional equation for `scatteringOperator`. -/
theorem scatteringOperator_def {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (σs : EuclideanSpace ℝ (Fin d) → Ω → Ω → E → E → ℝ) (μΩ : Measure Ω) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ) :
    scatteringOperator σs μΩ μE ψ =
      fun r ω e ↦ ∫ ω', (∫ e', σs r ω' ω e' e * ψ r ω' e' ∂μE) ∂μΩ := rfl

/-- Pointwise evaluation of `scatteringOperator`. -/
@[simp, grind =]
theorem scatteringOperator_apply {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (σs : EuclideanSpace ℝ (Fin d) → Ω → Ω → E → E → ℝ) (μΩ : Measure Ω) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ) (r : EuclideanSpace ℝ (Fin d)) (ω : Ω) (e : E) :
    scatteringOperator σs μΩ μE ψ r ω e =
      ∫ ω', (∫ e', σs r ω' ω e' e * ψ r ω' e' ∂μE) ∂μΩ := rfl

/-- When the scattering cross-section vanishes identically, the scattering operator is zero. -/
@[simp, grind =]
theorem scatteringOperator_zero_kernel {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μΩ : Measure Ω) (μE : Measure E) (ψ : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ) :
    scatteringOperator (0 : EuclideanSpace ℝ (Fin d) → Ω → Ω → E → E → ℝ) μΩ μE ψ = 0 := by
  ext r ω e; simp

/-- Pointwise additivity of the scattering operator under energy and angular integrability. -/
theorem scatteringOperator_add {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (σs : EuclideanSpace ℝ (Fin d) → Ω → Ω → E → E → ℝ) (μΩ : Measure Ω) (μE : Measure E)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ} {r : EuclideanSpace ℝ (Fin d)} {ω : Ω} {e : E}
    (hiE₁ : ∀ ω', Integrable (fun e' ↦ σs r ω' ω e' e * ψ₁ r ω' e') μE)
    (hiE₂ : ∀ ω', Integrable (fun e' ↦ σs r ω' ω e' e * ψ₂ r ω' e') μE)
    (hiΩ₁ : Integrable (fun ω' ↦ ∫ e', σs r ω' ω e' e * ψ₁ r ω' e' ∂μE) μΩ)
    (hiΩ₂ : Integrable (fun ω' ↦ ∫ e', σs r ω' ω e' e * ψ₂ r ω' e' ∂μE) μΩ) :
    scatteringOperator σs μΩ μE (ψ₁ + ψ₂) r ω e =
      scatteringOperator σs μΩ μE ψ₁ r ω e + scatteringOperator σs μΩ μE ψ₂ r ω e := by
  simp only [scatteringOperator_apply, Pi.add_apply, mul_add]
  have hinner :
      (fun ω' ↦ ∫ e', σs r ω' ω e' e * ψ₁ r ω' e' + σs r ω' ω e' e * ψ₂ r ω' e' ∂μE) =
        fun ω' ↦ (∫ e', σs r ω' ω e' e * ψ₁ r ω' e' ∂μE) +
          (∫ e', σs r ω' ω e' e * ψ₂ r ω' e' ∂μE) := by
    ext ω'; exact integral_add (hiE₁ ω') (hiE₂ ω')
  rw [hinner]; exact integral_add hiΩ₁ hiΩ₂

/-- Scalar homogeneity of the scattering operator over `ℝ`. -/
theorem scatteringOperator_smul {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (σs : EuclideanSpace ℝ (Fin d) → Ω → Ω → E → E → ℝ) (μΩ : Measure Ω) (μE : Measure E)
    (c : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → Ω → E → ℝ) :
    scatteringOperator σs μΩ μE (c • ψ) = c • scatteringOperator σs μΩ μE ψ := by
  ext r ω e
  simp only [scatteringOperator_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    integral_const_mul]

/-- Directional streaming operator `Ω · ∇ψ(r, Ω, E)` of the continuous Boltzmann Transport
Equation, formalized via the Fréchet derivative in spatial position `r` along `ω`. -/
def streamingOperator {d : ℕ} {E : Type*}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ :=
  fun r ω e ↦ fderiv ℝ (fun r' ↦ ψ r' ω e) r ω

/-- Definitional equation for `streamingOperator`. -/
theorem streamingOperator_def {d : ℕ} {E : Type*}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ) :
    streamingOperator ψ = fun r ω e ↦ fderiv ℝ (fun r' ↦ ψ r' ω e) r ω := rfl

/-- Pointwise evaluation of `streamingOperator`. -/
@[simp, grind =]
theorem streamingOperator_apply {d : ℕ} {E : Type*}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (r ω : EuclideanSpace ℝ (Fin d)) (e : E) :
    streamingOperator ψ r ω e = fderiv ℝ (fun r' ↦ ψ r' ω e) r ω := rfl

/-- Pointwise additivity of `streamingOperator` at spatially differentiable angular fluxes. -/
theorem streamingOperator_add {d : ℕ} {E : Type*}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ}
    {r ω : EuclideanSpace ℝ (Fin d)} {e : E}
    (h₁ : DifferentiableAt ℝ (fun r' ↦ ψ₁ r' ω e) r)
    (h₂ : DifferentiableAt ℝ (fun r' ↦ ψ₂ r' ω e) r) :
    streamingOperator (ψ₁ + ψ₂) r ω e =
      streamingOperator ψ₁ r ω e + streamingOperator ψ₂ r ω e := by
  simp only [streamingOperator_apply, Pi.add_apply]; rw [fderiv_fun_add h₁ h₂]; simp

/-- Scalar homogeneity of `streamingOperator` over `ℝ`. -/
theorem streamingOperator_smul {d : ℕ} {E : Type*} (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ) :
    streamingOperator (c • ψ) = c • streamingOperator ψ := by
  ext r ω e; simp only [streamingOperator_apply, Pi.smul_apply]
  change fderiv ℝ (c • fun r' ↦ ψ r' ω e) r ω = c • fderiv ℝ (fun r' ↦ ψ r' ω e) r ω
  rw [fderiv_const_smul_field c]; simp

/-- Left-hand-side operator of the continuous first-order time-independent Boltzmann Transport
Equation: `(bteOperator σt σs μΩ μE ψ) r ω e = (Ω · ∇ψ)(r, ω, e) + σt r ω e * ψ r ω e -
∫ ω', (∫ e', σs r ω' ω e' e * ψ r ω' e' ∂μE) ∂μΩ`. -/
def bteOperator {d : ℕ} {E : Type*} [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    (σt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (σs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      E → E → ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d))) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ :=
  fun r ω e ↦ streamingOperator ψ r ω e + σt r ω e * ψ r ω e - scatteringOperator σs μΩ μE ψ r ω e

/-- Definitional equation for `bteOperator`. -/
theorem bteOperator_def {d : ℕ} {E : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    (σt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (σs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      E → E → ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d))) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ) :
    bteOperator σt σs μΩ μE ψ = fun r ω e ↦
      streamingOperator ψ r ω e + σt r ω e * ψ r ω e - scatteringOperator σs μΩ μE ψ r ω e := rfl

/-- Pointwise evaluation of `bteOperator`. -/
@[simp, grind =]
theorem bteOperator_apply {d : ℕ} {E : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    (σt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (σs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      E → E → ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d))) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (r ω : EuclideanSpace ℝ (Fin d)) (e : E) :
    bteOperator σt σs μΩ μE ψ r ω e =
      streamingOperator ψ r ω e + σt r ω e * ψ r ω e - scatteringOperator σs μΩ μE ψ r ω e := rfl

/-- Pointwise additivity of `bteOperator` under spatial differentiability and scattering
integrability hypotheses. -/
theorem bteOperator_add {d : ℕ} {E : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    {σt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ}
    {σs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      E → E → ℝ}
    {μΩ : Measure (EuclideanSpace ℝ (Fin d))} {μE : Measure E}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ}
    {r ω : EuclideanSpace ℝ (Fin d)} {e : E}
    (hd₁ : DifferentiableAt ℝ (fun r' ↦ ψ₁ r' ω e) r)
    (hd₂ : DifferentiableAt ℝ (fun r' ↦ ψ₂ r' ω e) r)
    (hiE₁ : ∀ ω', Integrable (fun e' ↦ σs r ω' ω e' e * ψ₁ r ω' e') μE)
    (hiE₂ : ∀ ω', Integrable (fun e' ↦ σs r ω' ω e' e * ψ₂ r ω' e') μE)
    (hiΩ₁ : Integrable (fun ω' ↦ ∫ e', σs r ω' ω e' e * ψ₁ r ω' e' ∂μE) μΩ)
    (hiΩ₂ : Integrable (fun ω' ↦ ∫ e', σs r ω' ω e' e * ψ₂ r ω' e' ∂μE) μΩ) :
    bteOperator σt σs μΩ μE (ψ₁ + ψ₂) r ω e =
      bteOperator σt σs μΩ μE ψ₁ r ω e + bteOperator σt σs μΩ μE ψ₂ r ω e := by
  simp only [bteOperator_apply, Pi.add_apply]
  rw [streamingOperator_add hd₁ hd₂, scatteringOperator_add σs μΩ μE hiE₁ hiE₂ hiΩ₁ hiΩ₂]; ring

/-- Scalar homogeneity of `bteOperator` over `ℝ`. -/
theorem bteOperator_smul {d : ℕ} {E : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    (σt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (σs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      E → E → ℝ)
    (μΩ : Measure (EuclideanSpace ℝ (Fin d))) (μE : Measure E)
    (c : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ) :
    bteOperator σt σs μΩ μE (c • ψ) = c • bteOperator σt σs μΩ μE ψ := by
  ext r ω e; simp only [bteOperator_apply, Pi.smul_apply, smul_eq_mul]
  rw [streamingOperator_smul, scatteringOperator_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Streaming limit of the BTE**: in a transparent medium with zero total and scattering
cross-sections (`σt = 0` and `σs = 0`), `bteOperator` reduces to `streamingOperator ψ`. -/
theorem bteOperator_streamingLimit {d : ℕ} {E : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    {σt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ}
    {σs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      E → E → ℝ}
    (μΩ : Measure (EuclideanSpace ℝ (Fin d))) (μE : Measure E)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ)
    (hσt : σt = 0) (hσs : σs = 0) :
    bteOperator σt σs μΩ μE ψ = streamingOperator ψ := by
  subst hσt hσs; ext r ω e; simp

/-- Action of the continuous streaming and BTE operators on an affine spatial flux
`ψ r ω e = inner ℝ k r + c`, confirming nontriviality of the continuous operators. -/
theorem streamingOperator_inner_add_const {d : ℕ} {E : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace E]
    (μΩ : Measure (EuclideanSpace ℝ (Fin d))) (μE : Measure E)
    (k : EuclideanSpace ℝ (Fin d)) (c : ℝ) (r ω : EuclideanSpace ℝ (Fin d)) (e : E) :
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E → ℝ :=
      fun r' _ _ ↦ inner ℝ k r' + c
    streamingOperator ψ r ω e = inner ℝ k ω ∧ bteOperator 0 0 μΩ μE ψ r ω e = inner ℝ k ω := by
  intro ψ
  have hd : HasFDerivAt (fun r' ↦ inner ℝ k r' + c) (innerSL ℝ k) r :=
    (innerSL ℝ k).hasFDerivAt.add_const c
  have hstream : streamingOperator ψ r ω e = inner ℝ k ω := by
    simp [ψ, streamingOperator_apply, hd.fderiv]
  exact ⟨hstream, by rw [bteOperator_streamingLimit μΩ μE ψ rfl rfl]; exact hstream⟩

end ContinuousBTE

/-! ### 2. Sub-Grid Scale (SGS) FEM block system and 3-step Schur elimination -/

noncomputable section SGSBlockSystem

/-- `2 × 2` block matrix `Matrix.fromBlocks A B C D` on `V_C ⊕ V_D` arising from the Sub-Grid
Scale (SGS) continuous/discontinuous Galerkin finite-element discretisation. -/
def sgsBlockMatrix {V_C V_D R : Type*} (A : Matrix V_C V_C R) (B : Matrix V_C V_D R)
    (C : Matrix V_D V_C R) (D : Matrix V_D V_D R) : Matrix (V_C ⊕ V_D) (V_C ⊕ V_D) R :=
  Matrix.fromBlocks A B C D

/-- Definitional equation for `sgsBlockMatrix`. -/
theorem sgsBlockMatrix_def {V_C V_D R : Type*} (A : Matrix V_C V_C R) (B : Matrix V_C V_D R)
    (C : Matrix V_D V_C R) (D : Matrix V_D V_D R) :
    sgsBlockMatrix A B C D = Matrix.fromBlocks A B C D := rfl

/-- Entrywise evaluation of `sgsBlockMatrix`. -/
@[simp, grind =]
theorem sgsBlockMatrix_apply {V_C V_D R : Type*} (A : Matrix V_C V_C R) (B : Matrix V_C V_D R)
    (C : Matrix V_D V_C R) (D : Matrix V_D V_D R) (i j : V_C ⊕ V_D) :
    sgsBlockMatrix A B C D i j = Matrix.fromBlocks A B C D i j := rfl

/-- Stabilized continuous Galerkin Schur-complement streaming/removal operator
`A - B * Dhat⁻¹ * C` formed from the block-diagonal approximation `Dhat` of `D`. -/
def sgsSchurOperator {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (A : Matrix V_C V_C R) (B : Matrix V_C V_D R) (C : Matrix V_D V_C R)
    (Dhat : Matrix V_D V_D R) : Matrix V_C V_C R :=
  Matrix.genSchurComplement₂₂ A B C Dhat⁻¹

/-- Definitional equation for `sgsSchurOperator`. -/
theorem sgsSchurOperator_def {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (A : Matrix V_C V_C R) (B : Matrix V_C V_D R) (C : Matrix V_D V_C R) (Dhat : Matrix V_D V_D R) :
    sgsSchurOperator A B C Dhat = Matrix.genSchurComplement₂₂ A B C Dhat⁻¹ := rfl

/-- Entrywise formula for `sgsSchurOperator`. -/
@[simp, grind =]
theorem sgsSchurOperator_apply {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (A : Matrix V_C V_C R) (B : Matrix V_C V_D R) (C : Matrix V_D V_C R)
    (Dhat : Matrix V_D V_D R) (i j : V_C) :
    sgsSchurOperator A B C Dhat i j = A i j - (B * Dhat⁻¹ * C) i j := rfl

/-- Modified coarse-scale source vector `sΦ - B *ᵥ (Dhat⁻¹ *ᵥ sΘ)` in Step 1 of the three-step
SGS Schur elimination algorithm. -/
def sgsModifiedSource {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (B : Matrix V_C V_D R) (Dhat : Matrix V_D V_D R) (sΦ : V_C → R) (sΘ : V_D → R) : V_C → R :=
  sΦ - B *ᵥ (Dhat⁻¹ *ᵥ sΘ)

/-- Definitional equation for `sgsModifiedSource`. -/
theorem sgsModifiedSource_def {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (B : Matrix V_C V_D R) (Dhat : Matrix V_D V_D R) (sΦ : V_C → R) (sΘ : V_D → R) :
    sgsModifiedSource B Dhat sΦ sΘ = sΦ - B *ᵥ (Dhat⁻¹ *ᵥ sΘ) := rfl

/-- Entrywise evaluation of `sgsModifiedSource`. -/
@[simp, grind =]
theorem sgsModifiedSource_apply {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (B : Matrix V_C V_D R) (Dhat : Matrix V_D V_D R) (sΦ : V_C → R) (sΘ : V_D → R) (i : V_C) :
    sgsModifiedSource B Dhat sΦ sΘ i = sΦ i - (B *ᵥ (Dhat⁻¹ *ᵥ sΘ)) i := rfl

/-- Fine-scale discontinuous correction `Dhat⁻¹ *ᵥ (sΘ - C *ᵥ Φ)` in Step 2 of the three-step
SGS Schur elimination algorithm. -/
def sgsFineCorrection {V_C V_D R : Type*} [Fintype V_C] [Fintype V_D] [DecidableEq V_D]
    [CommRing R] (C : Matrix V_D V_C R) (Dhat : Matrix V_D V_D R)
    (sΘ : V_D → R) (Φ : V_C → R) : V_D → R :=
  Dhat⁻¹ *ᵥ (sΘ - C *ᵥ Φ)

/-- Definitional equation for `sgsFineCorrection`. -/
theorem sgsFineCorrection_def {V_C V_D R : Type*} [Fintype V_C] [Fintype V_D] [DecidableEq V_D]
    [CommRing R] (C : Matrix V_D V_C R) (Dhat : Matrix V_D V_D R) (sΘ : V_D → R) (Φ : V_C → R) :
    sgsFineCorrection C Dhat sΘ Φ = Dhat⁻¹ *ᵥ (sΘ - C *ᵥ Φ) := rfl

/-- Entrywise evaluation of `sgsFineCorrection`. -/
@[simp, grind =]
theorem sgsFineCorrection_apply {V_C V_D R : Type*} [Fintype V_C] [Fintype V_D] [DecidableEq V_D]
    [CommRing R] (C : Matrix V_D V_C R) (Dhat : Matrix V_D V_D R)
    (sΘ : V_D → R) (Φ : V_C → R) (i : V_D) :
    sgsFineCorrection C Dhat sΘ Φ i = (Dhat⁻¹ *ᵥ (sΘ - C *ᵥ Φ)) i := rfl

/-- Reconstructed discontinuous solution `interp *ᵥ Φ + Θ` combining the interpolated coarse CG
solution and fine-scale DG correction in Step 3 of the SGS algorithm. -/
def sgsCombinedSolution {V_C V_D R : Type*} [Fintype V_C] [NonUnitalNonAssocSemiring R]
    (interp : Matrix V_D V_C R) (Φ : V_C → R) (Θ : V_D → R) : V_D → R :=
  interp *ᵥ Φ + Θ

/-- Definitional equation for `sgsCombinedSolution`. -/
theorem sgsCombinedSolution_def {V_C V_D R : Type*} [Fintype V_C] [NonUnitalNonAssocSemiring R]
    (interp : Matrix V_D V_C R) (Φ : V_C → R) (Θ : V_D → R) :
    sgsCombinedSolution interp Φ Θ = interp *ᵥ Φ + Θ := rfl

/-- Entrywise evaluation of `sgsCombinedSolution`. -/
@[simp, grind =]
theorem sgsCombinedSolution_apply {V_C V_D R : Type*} [Fintype V_C] [NonUnitalNonAssocSemiring R]
    (interp : Matrix V_D V_C R) (Φ : V_C → R) (Θ : V_D → R) (i : V_D) :
    sgsCombinedSolution interp Φ Θ i = (interp *ᵥ Φ) i + Θ i := rfl

private theorem sum_elim_eq_iff {α β γ : Type*} {f₁ f₂ : α → γ} {g₁ g₂ : β → γ} :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨funext fun x ↦ congr_fun h (Sum.inl x), funext fun y ↦ congr_fun h (Sum.inr y)⟩,
    fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- **Three-step SGS Schur elimination equivalence**: whenever the element-local DG block `Dhat`
is invertible (`IsUnit Dhat`), solving the coupled `2 × 2` SGS block system for `(Φ, Θ)` is
equivalent to solving the reduced Schur-complement equation `sgsSchurOperator A B C Dhat *ᵥ Φ =
sgsModifiedSource B Dhat sΦ sΘ` (Step 1) and back-substituting `Θ = sgsFineCorrection C Dhat sΘ Φ`
(Step 2). -/
theorem sgsThreeStep_iff_blockSystem {V_C V_D R : Type*}
    [Fintype V_C] [Fintype V_D] [DecidableEq V_D] [CommRing R]
    (A : Matrix V_C V_C R) (B : Matrix V_C V_D R) (C : Matrix V_D V_C R)
    (Dhat : Matrix V_D V_D R) (hDhat : IsUnit Dhat) (Φ sΦ : V_C → R) (Θ sΘ : V_D → R) :
    (sgsBlockMatrix A B C Dhat) *ᵥ (Sum.elim Φ Θ) = Sum.elim sΦ sΘ ↔
      sgsSchurOperator A B C Dhat *ᵥ Φ = sgsModifiedSource B Dhat sΦ sΘ ∧
        Θ = sgsFineCorrection C Dhat sΘ Φ := by
  have hdet : IsUnit Dhat.det := (Matrix.isUnit_iff_isUnit_det Dhat).1 hDhat
  have hmul₁ : Dhat * Dhat⁻¹ = 1 := Matrix.mul_nonsing_inv Dhat hdet
  have hmul₂ : Dhat⁻¹ * Dhat = 1 := Matrix.nonsing_inv_mul Dhat hdet
  rw [sgsBlockMatrix_def, Matrix.fromBlocks_mulVec]
  change Sum.elim (A *ᵥ Φ + B *ᵥ Θ) (C *ᵥ Φ + Dhat *ᵥ Θ) = Sum.elim sΦ sΘ ↔ _
  rw [sum_elim_eq_iff]
  have hfine : C *ᵥ Φ + Dhat *ᵥ Θ = sΘ ↔ Θ = sgsFineCorrection C Dhat sΘ Φ := by
    rw [sgsFineCorrection_def]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_mulVec, hmul₁, Matrix.one_mulVec,
      add_sub_cancel]⟩
    calc
      Θ = (1 : Matrix V_D V_D R) *ᵥ Θ := (Matrix.one_mulVec Θ).symm
      _ = (Dhat⁻¹ * Dhat) *ᵥ Θ := congrArg (· *ᵥ Θ) hmul₂.symm
      _ = Dhat⁻¹ *ᵥ (Dhat *ᵥ Θ) := by rw [← Matrix.mulVec_mulVec]
      _ = Dhat⁻¹ *ᵥ (sΘ - C *ᵥ Φ) := by rw [← h, add_sub_cancel_left]
  rw [hfine]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · subst h2
    rw [sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def, sgsModifiedSource_def,
      Matrix.sub_mulVec]
    rw [sgsFineCorrection_def] at h1
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc] at h1 ⊢
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1]; abel)
  · subst h2
    rw [sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def, sgsModifiedSource_def,
      Matrix.sub_mulVec] at h1
    rw [sgsFineCorrection_def]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc] at h1 ⊢
    have h1' := sub_eq_sub_iff_add_eq_add.mp h1
    calc
      A *ᵥ Φ + ((B * Dhat⁻¹) *ᵥ sΘ - (B * (Dhat⁻¹ * C)) *ᵥ Φ)
        = (A *ᵥ Φ + (B * Dhat⁻¹) *ᵥ sΘ) - (B * (Dhat⁻¹ * C)) *ᵥ Φ := by abel
      _ = (sΦ + (B * (Dhat⁻¹ * C)) *ᵥ Φ) - (B * (Dhat⁻¹ * C)) *ᵥ Φ := by rw [h1']
      _ = sΦ := add_sub_cancel_right _ _

/-- When `Dhat` is invertible, the `2 × 2` SGS block matrix is invertible if and only if its
Schur-complement operator `sgsSchurOperator A B C Dhat` is invertible. -/
theorem isUnit_sgsBlockMatrix_iff {V_C V_D R : Type*}
    [Fintype V_C] [Fintype V_D] [DecidableEq V_C] [DecidableEq V_D] [CommRing R]
    (A : Matrix V_C V_C R) (B : Matrix V_C V_D R) (C : Matrix V_D V_C R)
    (Dhat : Matrix V_D V_D R) (hDhat : IsUnit Dhat) :
    IsUnit (sgsBlockMatrix A B C Dhat) ↔ IsUnit (sgsSchurOperator A B C Dhat) := by
  cases hDhat.nonempty_invertible
  simpa [sgsBlockMatrix_def, sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def] using
    (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := Dhat))

/-- **Explicit block inverse formula via Schur complement**: when both `Dhat` and
`S = sgsSchurOperator A B C Dhat` are units, `(sgsBlockMatrix A B C Dhat)⁻¹` is given explicitly
in `2 × 2` block form in terms of `Dhat⁻¹` and `S⁻¹`. -/
theorem sgsBlockMatrix_inv_eq {V_C V_D R : Type*}
    [Fintype V_C] [Fintype V_D] [DecidableEq V_C] [DecidableEq V_D] [CommRing R]
    (A : Matrix V_C V_C R) (B : Matrix V_C V_D R) (C : Matrix V_D V_C R)
    (Dhat : Matrix V_D V_D R) (hDhat : IsUnit Dhat) (hS : IsUnit (sgsSchurOperator A B C Dhat)) :
    (sgsBlockMatrix A B C Dhat)⁻¹ =
      Matrix.fromBlocks
        (sgsSchurOperator A B C Dhat)⁻¹
        (-((sgsSchurOperator A B C Dhat)⁻¹ * B * Dhat⁻¹))
        (-(Dhat⁻¹ * C * (sgsSchurOperator A B C Dhat)⁻¹))
        (Dhat⁻¹ + Dhat⁻¹ * C * (sgsSchurOperator A B C Dhat)⁻¹ * B * Dhat⁻¹) := by
  cases hDhat.nonempty_invertible
  have hS' : IsUnit (A - B * ⅟Dhat * C) := by
    simpa [sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def] using hS
  cases hS'.nonempty_invertible
  let := Matrix.fromBlocks₂₂Invertible A B C Dhat
  rw [sgsBlockMatrix_def, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  simp only [Matrix.invOf_eq_nonsing_inv, sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def]

end SGSBlockSystem

/-! ### 3. Uniform angular discretisation block-diagonal structure -/

noncomputable section AngularBlockDiagonal

/-- Block-diagonal matrix on `(G × V) × (G × W)` induced by a family `M : G → Matrix V W R` over
angular groups `G` when angular coupling vanishes. -/
def angularBlockMatrix {G V W R : Type*} [DecidableEq G] [Zero R]
    (M : G → Matrix V W R) : Matrix (G × V) (G × W) R :=
  Matrix.of fun (g₁, i) (g₂, j) ↦ if g₁ = g₂ then M g₁ i j else 0

/-- Definitional equation for `angularBlockMatrix`. -/
theorem angularBlockMatrix_def {G V W R : Type*} [DecidableEq G] [Zero R] (M : G → Matrix V W R) :
    angularBlockMatrix M = Matrix.of fun (g₁, i) (g₂, j) ↦ if g₁ = g₂ then M g₁ i j else 0 := rfl

/-- General entrywise formula for `angularBlockMatrix`. -/
@[grind =]
theorem angularBlockMatrix_apply {G V W R : Type*} [DecidableEq G] [Zero R]
    (M : G → Matrix V W R) (g₁ g₂ : G) (i : V) (j : W) :
    angularBlockMatrix M (g₁, i) (g₂, j) = if g₁ = g₂ then M g₁ i j else 0 := rfl

/-- Diagonal-block entry evaluation for `angularBlockMatrix`. -/
@[simp, grind =]
theorem angularBlockMatrix_apply_same {G V W R : Type*} [DecidableEq G] [Zero R]
    (M : G → Matrix V W R) (g : G) (i : V) (j : W) :
    angularBlockMatrix M (g, i) (g, j) = M g i j := by simp [angularBlockMatrix]

/-- Off-diagonal-block entry evaluation for `angularBlockMatrix`. -/
@[simp, grind =]
theorem angularBlockMatrix_apply_ne {G V W R : Type*} [DecidableEq G] [Zero R]
    (M : G → Matrix V W R) {g₁ g₂ : G} (h : g₁ ≠ g₂) (i : V) (j : W) :
    angularBlockMatrix M (g₁, i) (g₂, j) = 0 := by simp [angularBlockMatrix, h]

/-- `angularBlockMatrix` is injective on families of blocks. -/
@[simp]
theorem angularBlockMatrix_inj {G V W R : Type*} [DecidableEq G] [Zero R]
    {M N : G → Matrix V W R} : angularBlockMatrix M = angularBlockMatrix N ↔ M = N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext g i j; simpa using congr_fun₂ h (g, i) (g, j)

/-- Subtraction of angular block-diagonal matrices acts blockwise. -/
@[simp]
theorem angularBlockMatrix_sub {G V W R : Type*} [DecidableEq G] [AddGroup R]
    (M N : G → Matrix V W R) :
    angularBlockMatrix M - angularBlockMatrix N = angularBlockMatrix fun g ↦ M g - N g := by
  ext ⟨g₁, i⟩ ⟨g₂, j⟩; by_cases h : g₁ = g₂ <;> simp [h]

/-- Multiplication of angular block-diagonal matrices acts blockwise across angles `g : G`. -/
@[simp, grind =]
theorem angularBlockMatrix_mul {G U V W R : Type*} [Fintype G] [Fintype V]
    [DecidableEq G] [NonUnitalNonAssocSemiring R]
    (M : G → Matrix U V R) (N : G → Matrix V W R) :
    angularBlockMatrix M * angularBlockMatrix N = angularBlockMatrix fun g ↦ M g * N g := by
  ext ⟨g₁, i⟩ ⟨g₂, k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g₁]
  · simp only [angularBlockMatrix_apply_same]
    by_cases h : g₁ = g₂
    · subst h; simp [Matrix.mul_apply]
    · simp [h]
  · intro g _ hg
    simp only [angularBlockMatrix_apply_ne M hg.symm, zero_mul, Finset.sum_const_zero]
  · intro hg; exact absurd (Finset.mem_univ g₁) hg

/-- The identity matrix on `G × V` is the angular block-diagonal matrix of identity blocks. -/
@[simp, grind =]
theorem angularBlockMatrix_one {G V R : Type*} [DecidableEq G] [DecidableEq V] [Zero R] [One R] :
    angularBlockMatrix (fun _ : G ↦ (1 : Matrix V V R)) = 1 := by
  ext ⟨g₁, i⟩ ⟨g₂, j⟩
  by_cases hg : g₁ = g₂
  · subst hg; by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  · have hne : (g₁, i) ≠ (g₂, j) := fun h ↦ hg (Prod.mk.inj h).1
    simp [hg, Matrix.one_apply_ne hne]

/-- An angular block-diagonal matrix `angularBlockMatrix M` is a unit if and only if every
angular block `M g` is a unit. -/
theorem isUnit_angularBlockMatrix_iff {G V R : Type*} [Fintype G] [Fintype V]
    [DecidableEq G] [DecidableEq V] [Ring R] (M : G → Matrix V V R) :
    IsUnit (angularBlockMatrix M) ↔ ∀ g, IsUnit (M g) := by
  constructor
  · rintro ⟨U, hU⟩ g
    let Vinv : Matrix (G × V) (G × V) R := (U⁻¹ : (Matrix (G × V) (G × V) R)ˣ)
    let Ng : Matrix V V R := Matrix.of fun i j ↦ Vinv (g, i) (g, j)
    have hmulR : M g * Ng = 1 := by
      ext i k
      have h1 : (angularBlockMatrix M * Vinv) (g, i) (g, k) =
          (1 : Matrix (G × V) (G × V) R) (g, i) (g, k) := by
        rw [show angularBlockMatrix M * Vinv = 1 by dsimp [Vinv]; rw [← hU]; exact Units.mul_inv U]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g] at h1
      · simpa [Matrix.mul_apply, Matrix.one_apply, Ng] using h1
      · intro g' _ hg'; simp [angularBlockMatrix_apply_ne M hg'.symm]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    have hmulL : Ng * M g = 1 := by
      ext i k
      have h1 : (Vinv * angularBlockMatrix M) (g, i) (g, k) =
          (1 : Matrix (G × V) (G × V) R) (g, i) (g, k) := by
        rw [show Vinv * angularBlockMatrix M = 1 by dsimp [Vinv]; rw [← hU]; exact Units.inv_mul U]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g] at h1
      · simpa [Matrix.mul_apply, Matrix.one_apply, Ng] using h1
      · intro g' _ hg'; simp [angularBlockMatrix_apply_ne M hg']
      · intro hg; exact absurd (Finset.mem_univ g) hg
    exact ⟨⟨M g, Ng, hmulR, hmulL⟩, rfl⟩
  · intro h
    choose u hu using h
    let N : G → Matrix V V R := fun g ↦ ((u g)⁻¹ : (Matrix V V R)ˣ)
    refine ⟨⟨angularBlockMatrix M, angularBlockMatrix N, ?_, ?_⟩, rfl⟩
    · rw [angularBlockMatrix_mul, show (fun g ↦ M g * N g) = fun _ ↦ 1 from
        funext fun g ↦ by dsimp [N]; rw [← hu g, Units.mul_inv], angularBlockMatrix_one]
    · rw [angularBlockMatrix_mul, show (fun g ↦ N g * M g) = fun _ ↦ 1 from
        funext fun g ↦ by dsimp [N]; rw [← hu g, Units.inv_mul], angularBlockMatrix_one]

/-- When every angular diagonal block `M g` is a unit, inversion of `angularBlockMatrix M`
commutes with `angularBlockMatrix`. -/
theorem angularBlockMatrix_inv {G V R : Type*} [Fintype G] [Fintype V]
    [DecidableEq G] [DecidableEq V] [CommRing R] (M : G → Matrix V V R) (h : ∀ g, IsUnit (M g)) :
    (angularBlockMatrix M)⁻¹ = angularBlockMatrix fun g ↦ (M g)⁻¹ := by
  let N : Matrix (G × V) (G × V) R := angularBlockMatrix fun g ↦ (M g)⁻¹
  have hMN : angularBlockMatrix M * N = 1 := by
    rw [angularBlockMatrix_mul, show (fun g ↦ M g * (M g)⁻¹) = fun _ ↦ 1 from funext fun g ↦
      Matrix.mul_nonsing_inv (M g) ((Matrix.isUnit_iff_isUnit_det (M g)).1 (h g)),
      angularBlockMatrix_one]
  have hBlk : IsUnit (angularBlockMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_angularBlockMatrix_iff M).2 h)
  calc
    (angularBlockMatrix M)⁻¹ = (angularBlockMatrix M)⁻¹ * (angularBlockMatrix M * N) := by
      rw [hMN, Matrix.mul_one]
    _ = N := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBlk, Matrix.one_mul]

/-- **Angular block-diagonal decoupling of the SGS Schur complement**: under a uniform angular
discretisation without inter-angle coupling, when `A, B, C, Dhat` are angular block-diagonal
and each angular block `Dhat g` is invertible, `sgsSchurOperator` is angular block-diagonal
with `g`-th block `sgsSchurOperator (A g) (B g) (C g) (Dhat g)`. -/
theorem sgsSchurOperator_angularBlock {G V_C V_D R : Type*}
    [Fintype G] [Fintype V_D] [DecidableEq G] [DecidableEq V_D] [CommRing R]
    (A : G → Matrix V_C V_C R) (B : G → Matrix V_C V_D R)
    (C : G → Matrix V_D V_C R) (Dhat : G → Matrix V_D V_D R) (hDhat : ∀ g, IsUnit (Dhat g)) :
    sgsSchurOperator (angularBlockMatrix A) (angularBlockMatrix B)
      (angularBlockMatrix C) (angularBlockMatrix Dhat) =
      angularBlockMatrix fun g ↦ sgsSchurOperator (A g) (B g) (C g) (Dhat g) := by
  rw [sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def, angularBlockMatrix_inv Dhat hDhat,
    angularBlockMatrix_mul, angularBlockMatrix_mul, angularBlockMatrix_sub]
  rfl

end AngularBlockDiagonal

/-! ### 4. Non-triangularity and non-normality witness -/

noncomputable section NonTriangularNonNormalWitness

/-- A Sub-Grid Scale (SGS) finite-element block discretisation `(A, B, C, Dhat)` coupling coarse
continuous Galerkin (`V_C`) and fine discontinuous Galerkin (`V_D`) degrees of freedom. -/
@[ext]
structure SgsDiscretisation (V_C V_D R : Type*) where
  /-- Coarse-coarse continuous Galerkin block `A`. -/
  A : Matrix V_C V_C R
  /-- Coarse-fine coupling block `B`. -/
  B : Matrix V_C V_D R
  /-- Fine-coarse coupling block `C`. -/
  C : Matrix V_D V_C R
  /-- Element-local discontinuous Galerkin diagonal block `Dhat`. -/
  Dhat : Matrix V_D V_D R

/-- Schur-complement operator associated with an `SgsDiscretisation`. -/
def SgsDiscretisation.schurOperator {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D]
    [CommRing R] (disc : SgsDiscretisation V_C V_D R) : Matrix V_C V_C R :=
  sgsSchurOperator disc.A disc.B disc.C disc.Dhat

/-- Definitional formula for `SgsDiscretisation.schurOperator`. -/
theorem SgsDiscretisation.schurOperator_def {V_C V_D R : Type*} [Fintype V_D] [DecidableEq V_D]
    [CommRing R] (disc : SgsDiscretisation V_C V_D R) :
    disc.schurOperator = sgsSchurOperator disc.A disc.B disc.C disc.Dhat := rfl

/-- Uniform angular block-diagonal lift of a family of spatial `SgsDiscretisation`s across
angles `G`. -/
def SgsDiscretisation.angularBlock {G V_C V_D R : Type*} [DecidableEq G] [Zero R]
    (disc : G → SgsDiscretisation V_C V_D R) : SgsDiscretisation (G × V_C) (G × V_D) R where
  A := angularBlockMatrix fun g ↦ (disc g).A
  B := angularBlockMatrix fun g ↦ (disc g).B
  C := angularBlockMatrix fun g ↦ (disc g).C
  Dhat := angularBlockMatrix fun g ↦ (disc g).Dhat

/-- Definitional formula for `SgsDiscretisation.angularBlock`. -/
theorem SgsDiscretisation.angularBlock_def {G V_C V_D R : Type*} [DecidableEq G] [Zero R]
    (disc : G → SgsDiscretisation V_C V_D R) :
    SgsDiscretisation.angularBlock disc =
      { A := angularBlockMatrix fun g ↦ (disc g).A
        B := angularBlockMatrix fun g ↦ (disc g).B
        C := angularBlockMatrix fun g ↦ (disc g).C
        Dhat := angularBlockMatrix fun g ↦ (disc g).Dhat } := rfl

@[simp, grind =]
theorem SgsDiscretisation.angularBlock_A {G V_C V_D R : Type*} [DecidableEq G] [Zero R]
    (disc : G → SgsDiscretisation V_C V_D R) :
    (SgsDiscretisation.angularBlock disc).A = angularBlockMatrix fun g ↦ (disc g).A := rfl

@[simp, grind =]
theorem SgsDiscretisation.angularBlock_B {G V_C V_D R : Type*} [DecidableEq G] [Zero R]
    (disc : G → SgsDiscretisation V_C V_D R) :
    (SgsDiscretisation.angularBlock disc).B = angularBlockMatrix fun g ↦ (disc g).B := rfl

@[simp, grind =]
theorem SgsDiscretisation.angularBlock_C {G V_C V_D R : Type*} [DecidableEq G] [Zero R]
    (disc : G → SgsDiscretisation V_C V_D R) :
    (SgsDiscretisation.angularBlock disc).C = angularBlockMatrix fun g ↦ (disc g).C := rfl

@[simp, grind =]
theorem SgsDiscretisation.angularBlock_Dhat {G V_C V_D R : Type*} [DecidableEq G] [Zero R]
    (disc : G → SgsDiscretisation V_C V_D R) :
    (SgsDiscretisation.angularBlock disc).Dhat = angularBlockMatrix fun g ↦ (disc g).Dhat := rfl

/-- Concrete 1D stabilized CG/DG advection-reaction SGS discretisation on `Fin 3` (three
piecewise-linear CG nodes on `[0, 1]` with mesh size `h = 1 / 2`) and `Fin 2` (two
piecewise-constant DG element modes on `[0, 1 / 2]` and `[1 / 2, 1]`) over `ℝ`, with unit
streaming velocity `Ω = 1`, total cross-section `σt = 1`, weakly imposed inflow boundary condition
at `x = 0`, and element-local vacuum conditions in `Dhat`. -/
def sgsAdvectionWitness : SgsDiscretisation (Fin 3) (Fin 2) ℝ where
  A := !![2 / 3, 7 / 12, 0; -5 / 12, 1 / 3, 7 / 12; 0, -5 / 12, 2 / 3]
  B := !![5 / 4, 0; 1 / 4, 5 / 4; 0, 1 / 4]
  C := !![-3 / 4, 5 / 4, 0; 0, -3 / 4, 5 / 4]
  Dhat := !![3 / 2, 0; 0, 3 / 2]

/-- The element-local DG block `Dhat` of `sgsAdvectionWitness` is invertible (`det Dhat = 9 / 4`).
-/
theorem sgsAdvectionWitness_isUnit_Dhat : IsUnit sgsAdvectionWitness.Dhat := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : sgsAdvectionWitness.Dhat.det = 9 / 4 := by
    simp [sgsAdvectionWitness, Matrix.det_fin_two]; norm_num
  rw [hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)

private theorem sgsAdvectionWitness_Dhat_inv :
    sgsAdvectionWitness.Dhat⁻¹ = !![2 / 3, 0; 0, 2 / 3] := by
  have hdet : IsUnit sgsAdvectionWitness.Dhat.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 sgsAdvectionWitness_isUnit_Dhat
  have hmul : sgsAdvectionWitness.Dhat * !![2 / 3, 0; 0, 2 / 3] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sgsAdvectionWitness, Matrix.mul_apply]
  calc
    sgsAdvectionWitness.Dhat⁻¹
      = sgsAdvectionWitness.Dhat⁻¹ * (sgsAdvectionWitness.Dhat * !![2 / 3, 0; 0, 2 / 3]) := by
        rw [hmul, Matrix.mul_one]
    _ = !![2 / 3, 0; 0, 2 / 3] := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Explicit entrywise evaluation of the Schur-complement operator
`S = sgsSchurOperator A B C Dhat` for `sgsAdvectionWitness`. -/
theorem sgsAdvectionWitness_schurOperator :
    sgsSchurOperator sgsAdvectionWitness.A sgsAdvectionWitness.B
        sgsAdvectionWitness.C sgsAdvectionWitness.Dhat =
      !![31 / 24, -11 / 24, 0; -7 / 24, 3 / 4, -11 / 24; 0, -7 / 24, 11 / 24] := by
  rw [sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def, sgsAdvectionWitness_Dhat_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sgsAdvectionWitness, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num

/-- The Schur-complement operator `S` of `sgsAdvectionWitness` is invertible (`det S = 121 / 576`).
-/
theorem sgsAdvectionWitness_isUnit_schurOperator :
    IsUnit (sgsSchurOperator sgsAdvectionWitness.A sgsAdvectionWitness.B
      sgsAdvectionWitness.C sgsAdvectionWitness.Dhat) := by
  rw [sgsAdvectionWitness_schurOperator, Matrix.isUnit_iff_isUnit_det]
  have hdet :
      (!![(31 : ℝ) / 24, -11 / 24, 0; -7 / 24, 3 / 4, -11 / 24; 0, -7 / 24, 11 / 24] :
        Matrix (Fin 3) (Fin 3) ℝ).det = 121 / 576 := by
    simp [Matrix.det_fin_three]; norm_num
  rw [hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)

/-- The Schur-complement operator `S` of `sgsAdvectionWitness` is asymmetric (`¬ S.IsSymm`). -/
theorem sgsAdvectionWitness_not_isSymm :
    ¬ (sgsSchurOperator sgsAdvectionWitness.A sgsAdvectionWitness.B
        sgsAdvectionWitness.C sgsAdvectionWitness.Dhat).IsSymm := by
  rw [sgsAdvectionWitness_schurOperator]; intro hsymm
  have h01 := congr_fun₂ hsymm 0 1; norm_num at h01

/-- The Schur-complement operator `S` of `sgsAdvectionWitness` is non-normal (`S * Sᴴ ≠ Sᴴ * S`). -/
theorem sgsAdvectionWitness_not_normal :
    let S := sgsSchurOperator sgsAdvectionWitness.A sgsAdvectionWitness.B
      sgsAdvectionWitness.C sgsAdvectionWitness.Dhat
    S * Sᴴ ≠ Sᴴ * S := by
  intro S hnorm
  have h00 := congr_fun₂ hnorm 0 0
  dsimp only [S] at h00
  rw [sgsAdvectionWitness_schurOperator] at h00
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h00
  norm_num at h00

/-- The Schur-complement operator `S` of `sgsAdvectionWitness` exhibits bidirectional off-diagonal
coupling `∃ i j, i ≠ j ∧ S i j ≠ 0 ∧ S j i ≠ 0` (at `(i, j) = (0, 1)`). -/
theorem sgsAdvectionWitness_bidirectional_coupling :
    let S := sgsSchurOperator sgsAdvectionWitness.A sgsAdvectionWitness.B
      sgsAdvectionWitness.C sgsAdvectionWitness.Dhat
    ∃ i j : Fin 3, i ≠ j ∧ S i j ≠ 0 ∧ S j i ≠ 0 := by
  intro S
  refine ⟨0, 1, by decide, ?_, ?_⟩ <;>
    · dsimp only [S]; rw [sgsAdvectionWitness_schurOperator]; norm_num

private theorem not_blockTriangular_of_bidirectional {m n R : Type*}
    [LinearOrder m] [Zero R] {M : Matrix n n R} {i j : n}
    (hij : i ≠ j) (h1 : M i j ≠ 0) (h2 : M j i ≠ 0) (e : m ≃ n) :
    ¬ (M.submatrix e e).BlockTriangular id ∧
      ¬ (M.submatrix e e).BlockTriangular OrderDual.toDual := by
  obtain ⟨a, ha⟩ : ∃ a, e a = i := ⟨e.symm i, e.apply_symm_apply i⟩
  obtain ⟨b, hb⟩ : ∃ b, e b = j := ⟨e.symm j, e.apply_symm_apply j⟩
  have hab_ne : a ≠ b := fun h ↦ hij (by rw [← ha, ← hb, h])
  have hstep : ∀ {x y : m} {u v : n}, e x = u → e y = v → M u v ≠ 0 → M v u ≠ 0 → x < y →
      ¬ (M.submatrix e e).BlockTriangular id ∧
        ¬ (M.submatrix e e).BlockTriangular OrderDual.toDual := by
    intro x y u v hx hy hxy hyx hlt
    refine ⟨fun htri ↦ hyx ?_, fun htri ↦ hxy ?_⟩
    · have hzero := htri hlt; rwa [Matrix.submatrix_apply, hy, hx] at hzero
    · have hzero := htri (OrderDual.toDual_lt_toDual.mpr hlt)
      rwa [Matrix.submatrix_apply, hx, hy] at hzero
  rcases lt_trichotomy a b with hab | hab | hba
  · exact hstep ha hb h1 h2 hab
  · exact absurd hab hab_ne
  · exact hstep hb ha h2 h1 hba

/-- **Permutation-invariant non-triangularity of the SGS Schur operator**: for every permutation
`σ : Equiv.Perm (Fin 3)` of the unknowns, `S.submatrix σ σ` is neither lower-triangular nor
upper-triangular. -/
theorem sgsAdvectionWitness_not_triangular_perm (σ : Equiv.Perm (Fin 3)) :
    let S := sgsSchurOperator sgsAdvectionWitness.A sgsAdvectionWitness.B
      sgsAdvectionWitness.C sgsAdvectionWitness.Dhat
    ¬ (S.submatrix σ σ).BlockTriangular OrderDual.toDual ∧
      ¬ (S.submatrix σ σ).BlockTriangular id := by
  intro S
  obtain ⟨i, j, hij, h1, h2⟩ := sgsAdvectionWitness_bidirectional_coupling
  exact (not_blockTriangular_of_bidirectional hij h1 h2 σ).symm

end NonTriangularNonNormalWitness

end Papers.arxiv_2408_08262
