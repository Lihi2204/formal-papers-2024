module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Chiara Segala, and Giuseppe
Visconti, "Controllability of continuous networks and a kernel-based learning approximation",
arXiv:2403.08690 (v1), https://arxiv.org/abs/2403.08690v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2403_08690/README.md.
-/

public import Papers.arxiv_2403_08690.MeanFieldLimit
public import PaperLib.Analysis.PositiveDefinite.GaussianKernel
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kernel-Based Learning Approximation for Microscopic and Mean-Field Neural Control

Formalizes Section 4 and Subsections 4.1–4.2 of Michael Herty, Chiara Segala, and
Giuseppe Visconti, *Controllability of continuous networks and a kernel-based learning
approximation* (`arXiv:2403.08690v1`), in Lean with standard axioms.

## Main declarations

- **Parameter space & losses**: `Dynamics.ParamSpace`, `Dynamics.toParamSpace`,
  `Dynamics.paramWeight`, `Dynamics.paramBias`, `Dynamics.norm_toParamSpace_sq`,
  `Dynamics.norm_paramSpace_sq`, `Dynamics.inner_paramSpace`, `Dynamics.kernelMicroLoss`,
  `Dynamics.kernelDiscreteResnetLoss`, `Dynamics.kernelMesoLoss`,
  `Dynamics.kernelMicroLoss_eq_kernelMesoLoss_dirac`.
- **RKHS, KRR, & interpolation**: `Dynamics.kernelExpansion`,
  `Dynamics.kernel_rkhs_realization_tfae`, `Dynamics.gaussianKernel_rkhs_realization`,
  `Dynamics.isScalarIdKernel_iff_kernel_apply_one`, `Dynamics.norm_sum_kerFun_gaussianKernel_sq`,
  `Dynamics.kernelRegObjective`, `Dynamics.mul_kernelRegObjective_eq_krrObjective`,
  `Dynamics.existsUnique_kernelReg_minimizer`, `Dynamics.posDef_gaussianGramMatrix_add_smul`,
  `Dynamics.isUnit_gaussianGramMatrix_add_smul`, `Dynamics.existsUnique_kernelReg_coeffs`,
  `Dynamics.existsUnique_kernelInterp_coeffs`, `Dynamics.existsUnique_kernelInterp_rkhs_minNorm`,
  `Dynamics.norm_kernelInterp_reg_coeff_sub_le`, `Dynamics.tendsto_kernelInterp_reg_coeffs`,
  `Dynamics.tendsto_kernelExpansion_reg_coeffs`.
- **Gradient & PGD**: `Dynamics.kernelExpansionGrad`, `Dynamics.hasFDerivAt_kernelExpansion`,
  `Dynamics.hasGradientAt_kernelExpansion`, `Dynamics.ParamBox`, `Dynamics.boxProject`,
  `Dynamics.mem_paramBox_boxProject`, `Dynamics.boxProject_eq_self_of_mem`,
  `Dynamics.lipschitzWith_boxProject`, `Dynamics.inner_sub_boxProject_nonpos`,
  `Dynamics.norm_sub_boxProject_le`, `Dynamics.pgdStep`, `Dynamics.pgdIterate`,
  `Dynamics.mem_paramBox_pgdIterate`, `Dynamics.pgdStep_eq_self_implies_variational_ineq`.
- **Benchmarks**: `Dynamics.paperParamBox`, `Dynamics.microParamGrid`, `Dynamics.mesoParamGrid`,
  `Dynamics.mem_paperParamBox_microParamGrid`, `Dynamics.injective_microParamGrid`,
  `Dynamics.mem_paperParamBox_mesoParamGrid`, `Dynamics.injective_mesoParamGrid`,
  `Dynamics.microBenchmark_gram_posDef_and_interpolant`, `Dynamics.microBenchmark_concrete_witness`,
  `Dynamics.mesoBenchmark_gram_posDef_and_interpolant`, `Dynamics.mesoBenchmark_concrete_witness`.

## Source correspondence

- `Sections/Results.tex`:
  - `\label{subsec:kernelmethod}`, `\eqref{eq:cal_L}`, RKHS Definitions 3–5
    (`Sections/Results.tex`, lines 25–39), $k_\gamma$ (8–48): `Dynamics.ParamSpace`,
    `Dynamics.kernelExpansion`, `Dynamics.kernel_rkhs_realization_tfae`,
    `Dynamics.gaussianKernel_rkhs_realization`.
  - `\eqref{inference}`–`\eqref{regression2}`, $\Sigma = 0, \lambda = 0$, gradient descent (50–71):
    `Dynamics.kernelRegObjective`, `Dynamics.existsUnique_kernelReg_minimizer`,
    `Dynamics.posDef_gaussianGramMatrix_add_smul`, `Dynamics.existsUnique_kernelReg_coeffs`,
    `Dynamics.existsUnique_kernelInterp_coeffs`, `Dynamics.existsUnique_kernelInterp_rkhs_minNorm`,
    `Dynamics.tendsto_kernelInterp_reg_coeffs`, `Dynamics.kernelExpansionGrad`,
    `Dynamics.hasGradientAt_kernelExpansion`, `Dynamics.ParamBox`, `Dynamics.boxProject`,
    `Dynamics.pgdIterate`.
  - `\label{sec:kernel:micro}` (76–125): `Dynamics.kernelMicroLoss`,
    `Dynamics.kernelDiscreteResnetLoss`, `Dynamics.paperParamBox`, `Dynamics.microParamGrid`,
    `Dynamics.microBenchmark_gram_posDef_and_interpolant`,
    `Dynamics.microBenchmark_concrete_witness`.
  - `\label{sec:kernel:meso}`, `\eqref{eq:mesoL}` (142–181): `Dynamics.kernelMesoLoss`,
    `Dynamics.kernelMicroLoss_eq_kernelMesoLoss_dirac`, `Dynamics.mesoParamGrid`,
    `Dynamics.mesoBenchmark_gram_posDef_and_interpolant`, `Dynamics.mesoBenchmark_concrete_witness`.

## Formalization notes

- Textbook RKHS Definitions 3–5 (`Sections/Results.tex`, lines 25–39) are internalized via
  `PaperLib`'s `RKHS` typeclass (`PaperLib.Analysis.PositiveDefinite.*`), and proved
  equivalent to positive-type kernels and Hilbert feature maps in
  `Dynamics.kernel_rkhs_realization_tfae` and `Dynamics.gaussianKernel_rkhs_realization`.
-/

public section

open Filter Matrix MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology

universe v

namespace Papers.arxiv_2403_08690

namespace Dynamics

/-! ### 1. Parameter Hilbert Space and Parameterized Neural Control Losses -/

section ParamSpace

/-- Euclidean parameter Hilbert space `X := ℝ^{d × d} × ℝ^d` with `L²` norm and inner product. -/
abbrev ParamSpace (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d × Fin d) × EuclideanSpace ℝ (Fin d))

/-- Pack a weight matrix `w` and bias vector `b` into `Dynamics.ParamSpace d`. -/
noncomputable def toParamSpace {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ParamSpace d :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun idx : Fin d × Fin d ↦ w idx.1 idx.2), b)

/-- Extract the weight matrix `w : Matrix (Fin d) (Fin d) ℝ` from `p : Dynamics.ParamSpace d`. -/
noncomputable def paramWeight {d : ℕ} (p : ParamSpace d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (WithLp.ofLp p).1.ofLp (i, j)

/-- Extract the bias vector `b : EuclideanSpace ℝ (Fin d)` from `p : Dynamics.ParamSpace d`. -/
noncomputable def paramBias {d : ℕ} (p : ParamSpace d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp p).2

theorem toParamSpace_def {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    toParamSpace w b =
      WithLp.toLp 2 (WithLp.toLp 2 (fun idx : Fin d × Fin d ↦ w idx.1 idx.2), b) := by rfl

theorem paramWeight_def {d : ℕ} (p : ParamSpace d) :
    paramWeight p = Matrix.of fun i j ↦ (WithLp.ofLp p).1.ofLp (i, j) := by rfl

theorem paramBias_def {d : ℕ} (p : ParamSpace d) : paramBias p = (WithLp.ofLp p).2 := by rfl

@[simp, grind =]
theorem paramWeight_apply {d : ℕ} (p : ParamSpace d) (i j : Fin d) :
    paramWeight p i j = (WithLp.ofLp p).1.ofLp (i, j) := by rfl

@[simp, grind =]
theorem paramBias_apply {d : ℕ} (p : ParamSpace d) (j : Fin d) :
    (paramBias p).ofLp j = (WithLp.ofLp p).2.ofLp j := by rfl

@[simp, grind =]
theorem paramWeight_toParamSpace {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : paramWeight (toParamSpace w b) = w := by ext i j; rfl

@[simp, grind =]
theorem paramBias_toParamSpace {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : paramBias (toParamSpace w b) = b := by rfl

@[simp, grind =]
theorem toParamSpace_paramWeight_paramBias {d : ℕ} (p : ParamSpace d) :
    toParamSpace (paramWeight p) (paramBias p) = p :=
  (WithLp.ofLp_injective 2) (Prod.ext (PiLp.ext fun _ ↦ rfl) (PiLp.ext fun _ ↦ rfl))

theorem paramWeight_sub {d : ℕ} (p q : ParamSpace d) (i j : Fin d) :
    paramWeight (p - q) i j = paramWeight p i j - paramWeight q i j := by rfl

theorem paramBias_sub {d : ℕ} (p q : ParamSpace d) (j : Fin d) :
    (paramBias (p - q)).ofLp j = (paramBias p).ofLp j - (paramBias q).ofLp j := by rfl

/-- Extensionality for `Dynamics.ParamSpace d` via weight and bias coordinates. -/
theorem paramSpace_ext {d : ℕ} {p q : ParamSpace d}
    (hw : ∀ i j : Fin d, paramWeight p i j = paramWeight q i j)
    (hb : ∀ j : Fin d, (paramBias p).ofLp j = (paramBias q).ofLp j) : p = q :=
  (WithLp.ofLp_injective 2) (Prod.ext (PiLp.ext fun ⟨i, j⟩ ↦ hw i j) (PiLp.ext hb))

/-- Squared Euclidean norm of `toParamSpace w b`. -/
theorem norm_toParamSpace_sq {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    ‖toParamSpace w b‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, w i j ^ 2) + ∑ j : Fin d, b.ofLp j ^ 2 := by
  rw [toParamSpace_def, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : (WithLp.toLp 2 (WithLp.toLp 2 (fun idx : Fin d × Fin d ↦ w idx.1 idx.2), b)).fst =
      WithLp.toLp 2 (fun idx : Fin d × Fin d ↦ w idx.1 idx.2) := rfl
  have h2 : (WithLp.toLp 2 (WithLp.toLp 2 (fun idx : Fin d × Fin d ↦ w idx.1 idx.2), b)).snd =
      b := rfl
  rw [h1, h2]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]

/-- Squared Euclidean norm of `p : Dynamics.ParamSpace d`. -/
theorem norm_paramSpace_sq {d : ℕ} (p : ParamSpace d) :
    ‖p‖ ^ 2 = (∑ i : Fin d, ∑ j : Fin d, paramWeight p i j ^ 2) +
      ∑ j : Fin d, (paramBias p).ofLp j ^ 2 := by
  rw [← toParamSpace_paramWeight_paramBias p, norm_toParamSpace_sq,
    paramWeight_toParamSpace, paramBias_toParamSpace]

/-- Coordinatewise formula for the real inner product on `Dynamics.ParamSpace d`. -/
theorem inner_paramSpace {d : ℕ} (p q : ParamSpace d) :
    ⟪p, q⟫_ℝ = (∑ i : Fin d, ∑ j : Fin d, paramWeight p i j * paramWeight q i j) +
      ∑ j : Fin d, (paramBias p).ofLp j * (paramBias q).ofLp j := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [RCLike.inner_apply, mul_comm]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

end ParamSpace

section ParameterizedLosses

/-- Continuous microscopic control loss `\mathcal{L}(w, b)`
evaluated along constant-in-time trajectories `Dynamics.neuralCharFlow` on `[0, T]`. -/
noncomputable def kernelMicroLoss {M d : ℕ} [NeZero M] {σ : ℝ → ℝ} {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) {T : ℝ} (hT : 0 ≤ T)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ y : Fin M → EuclideanSpace ℝ (Fin d))
    (p : ParamSpace d) : ℝ :=
  microTrainingLoss ℓ (fun i ↦ neuralCharFlow hσ hT
    (continuousOn_const : ContinuousOn (fun _ ↦ paramWeight p) _)
    (continuousOn_const : ContinuousOn (fun _ ↦ paramBias p) _) (x₀ i) T) y

theorem kernelMicroLoss_def {M d : ℕ} [NeZero M] {σ : ℝ → ℝ} {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) {T : ℝ} (hT : 0 ≤ T) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ y : Fin M → EuclideanSpace ℝ (Fin d)) (p : ParamSpace d) :
    kernelMicroLoss hσ hT ℓ x₀ y p = microTrainingLoss ℓ (fun i ↦ neuralCharFlow hσ hT
      (continuousOn_const : ContinuousOn (fun _ ↦ paramWeight p) _)
      (continuousOn_const : ContinuousOn (fun _ ↦ paramBias p) _) (x₀ i) T) y := by rfl

/-- Nonnegativity of `Dynamics.kernelMicroLoss` for pointwise nonnegative `ℓ`. -/
theorem kernelMicroLoss_nonneg {M d : ℕ} [NeZero M] {σ : ℝ → ℝ} {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) {T : ℝ} (hT : 0 ≤ T) {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : ∀ z, 0 ≤ ℓ z) (x₀ y : Fin M → EuclideanSpace ℝ (Fin d)) (p : ParamSpace d) :
    0 ≤ kernelMicroLoss hσ hT ℓ x₀ y p := microTrainingLoss_nonneg hℓ _ y

/-- Explicit forward-Euler discrete ResNet control loss over `K` steps of size `dt`. -/
noncomputable def kernelDiscreteResnetLoss {M d : ℕ} [NeZero M] (σ : ℝ → ℝ) (K : ℕ) (dt : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ y : Fin M → EuclideanSpace ℝ (Fin d))
    (p : ParamSpace d) : ℝ :=
  discreteResnetLoss ℓ
    (fun i ↦ (uniformResnetStep σ dt (paramWeight p) (paramBias p))^[K] (x₀ i)) y

theorem kernelDiscreteResnetLoss_def {M d : ℕ} [NeZero M] (σ : ℝ → ℝ) (K : ℕ) (dt : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ y : Fin M → EuclideanSpace ℝ (Fin d))
    (p : ParamSpace d) :
    kernelDiscreteResnetLoss σ K dt ℓ x₀ y p = discreteResnetLoss ℓ
      (fun i ↦ (uniformResnetStep σ dt (paramWeight p) (paramBias p))^[K] (x₀ i)) y := by rfl

/-- Nonnegativity of `Dynamics.kernelDiscreteResnetLoss` for pointwise nonnegative `ℓ`. -/
theorem kernelDiscreteResnetLoss_nonneg {M d : ℕ} [NeZero M] (σ : ℝ → ℝ) (K : ℕ) (dt : ℝ)
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (x₀ y : Fin M → EuclideanSpace ℝ (Fin d)) (p : ParamSpace d) :
    0 ≤ kernelDiscreteResnetLoss σ K dt ℓ x₀ y p := discreteResnetLoss_nonneg hℓ _ y

/-- Mean-field control loss `\mathcal{L}(w, b) = ∫∫ ℓ(x - y) dν(y) dμ(T, x)` (`\eqref{eq:mesoL}`).
-/
noncomputable def kernelMesoLoss {d : ℕ} {σ : ℝ → ℝ} {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    {T : ℝ} (hT : 0 ≤ T) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ ν : Measure (EuclideanSpace ℝ (Fin d))) (p : ParamSpace d) : ℝ :=
  meanFieldLoss ℓ ν (μ₀.map fun x ↦ neuralCharFlow hσ hT
    (continuousOn_const : ContinuousOn (fun _ ↦ paramWeight p) _)
    (continuousOn_const : ContinuousOn (fun _ ↦ paramBias p) _) x T)

theorem kernelMesoLoss_def {d : ℕ} {σ : ℝ → ℝ} {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    {T : ℝ} (hT : 0 ≤ T) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ₀ ν : Measure (EuclideanSpace ℝ (Fin d))) (p : ParamSpace d) :
    kernelMesoLoss hσ hT ℓ μ₀ ν p = meanFieldLoss ℓ ν (μ₀.map fun x ↦ neuralCharFlow hσ hT
      (continuousOn_const : ContinuousOn (fun _ ↦ paramWeight p) _)
      (continuousOn_const : ContinuousOn (fun _ ↦ paramBias p) _) x T) := by rfl

/-- Nonnegativity of `Dynamics.kernelMesoLoss` for pointwise nonnegative `ℓ`. -/
theorem kernelMesoLoss_nonneg {d : ℕ} {σ : ℝ → ℝ} {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ)
    {T : ℝ} (hT : 0 ≤ T) {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (μ₀ ν : Measure (EuclideanSpace ℝ (Fin d))) (p : ParamSpace d) :
    0 ≤ kernelMesoLoss hσ hT ℓ μ₀ ν p := meanFieldLoss_nonneg hℓ ν _

/-- **Microscopic-to-mean-field consistency**: for empirical initial data `x₀` and Dirac target
`Measure.dirac y₀`, `Dynamics.kernelMicroLoss` equals `Dynamics.kernelMesoLoss`. -/
theorem kernelMicroLoss_eq_kernelMesoLoss_dirac {M d : ℕ} [NeZero M] {σ : ℝ → ℝ} {Lσ : ℝ≥0}
    (hσ : LipschitzWith Lσ σ) {T : ℝ} (hT : 0 ≤ T) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : Fin M → EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d))
    (p : ParamSpace d) :
    kernelMicroLoss hσ hT ℓ x₀ (fun _ ↦ y₀) p = kernelMesoLoss hσ hT ℓ
      (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.dirac y₀) p := by
  have hw : ContinuousOn (fun _ : ℝ ↦ paramWeight p) (Set.Icc 0 T) := continuousOn_const
  have hb : ContinuousOn (fun _ : ℝ ↦ paramBias p) (Set.Icc 0 T) := continuousOn_const
  have heq := empiricalMeasure_neuralODESol_eq_map_neuralCharFlow hσ hT hw hb
    (fun i ↦ isNeuralODESolOn_neuralCharFlow hσ hT hw hb (x₀ i)) ⟨hT, le_rfl⟩
  rw [kernelMesoLoss_def, ← heq, meanFieldLoss_dirac_empiricalMeasureOfFintype, kernelMicroLoss_def]

end ParameterizedLosses

/-! ### 2. RKHS Theory, Gaussian Kernel Ridge Regression, and Noise-Free Interpolation -/

section KernelAndKRR

/-- Gaussian kernel expansion `\widehat{\mathcal{L}}(p) = ∑ n, α_n k_γ(p, x_n)`
(`\eqref{eq:cal_L}`). -/
noncomputable def kernelExpansion {V ι : Type*} [SeminormedAddCommGroup V] [Fintype ι]
    (γ : ℝ) (x : ι → V) (α : ι → ℝ) (p : V) : ℝ :=
  ∑ n : ι, α n * RKHS.gaussianLengthScaleKernel γ p (x n)

theorem kernelExpansion_def {V ι : Type*} [SeminormedAddCommGroup V] [Fintype ι]
    (γ : ℝ) (x : ι → V) (α : ι → ℝ) (p : V) :
    kernelExpansion γ x α p = ∑ n : ι, α n * RKHS.gaussianLengthScaleKernel γ p (x n) := by rfl

@[simp, grind =]
theorem kernelExpansion_apply {V ι : Type*} [SeminormedAddCommGroup V] [Fintype ι]
    (γ : ℝ) (x : ι → V) (α : ι → ℝ) (p : V) :
    kernelExpansion γ x α p = ∑ n : ι, α n * RKHS.gaussianLengthScaleKernel γ p (x n) := by rfl

/-- On any scalar RKHS `H` realizing `RKHS.gaussianLengthScaleKernel γ`, linear combinations of
reproducing feature functions evaluate pointwise to `Dynamics.kernelExpansion`. -/
theorem kernelExpansion_eq_sum_kerFun {V H ι : Type*} [SeminormedAddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] [Fintype ι]
    {γ : ℝ} (hker : ∀ u v : V, RKHS.kernel H u v 1 = RKHS.gaussianLengthScaleKernel γ u v)
    (x : ι → V) (α : ι → ℝ) (p : V) :
    (∑ n : ι, α n • RKHS.kerFun H (x n) 1) p = kernelExpansion γ x α p := by
  rw [← RKHS.eval_apply p, map_sum, kernelExpansion_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, hker, smul_eq_mul]

/-- Four-way equivalence of the paper's RKHS/kernel definitions (`arXiv:2403.08690v1`,
Section 4, lines 25–45): symmetric positive-type kernel, `Matrix.PosSemidef`, Hilbert feature-map
realization, and scalar RKHS `H` with continuous point evaluations and reproducing property. -/
theorem kernel_rkhs_realization_tfae {X : Type v} (K : X → X → ℝ) :
    List.TFAE [
      (∀ x y : X, K x y = K y x) ∧ ∀ (N : ℕ) (x : Fin N → X) (α : Fin N → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, α i * α j * K (x j) (x i),
      Matrix.PosSemidef K,
      ∃ (E : Type v) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : CompleteSpace E) (Φ : X → E), ∀ x y : X, ⟪Φ y, Φ x⟫_ℝ = K x y,
      ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
        (∀ x y : X, RKHS.kernel H x y 1 = K x y) ∧ (∀ x : X, Continuous (RKHS.eval H x)) ∧
        (∀ (f : H) (x : X), f x = ⟪f, RKHS.kerFun H x 1⟫_ℝ) ] := by
  tfae_have 1 → 2 := fun ⟨hsymm, hquad⟩ ↦ by
    refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ v c ↦ ?_⟩
    · simpa only [star_trivial] using hsymm a b
    · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      refine (hquad (Fintype.card ι) (v ∘ e.symm) (c ∘ e.symm)).trans_eq ?_
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp e.symm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Function.comp_apply, star_trivial, hsymm (v (e.symm j)) (v (e.symm i))]; ring
  tfae_have 2 → 1 := fun hK ↦ by
    obtain ⟨hsymm, hquad⟩ := TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hK
    have hsymm' : ∀ x y : X, K x y = K y x := fun x y ↦ by simpa only [star_trivial] using hsymm x y
    refine ⟨hsymm', fun N x α ↦ (hquad x α).trans_eq ?_⟩
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [star_trivial, hsymm' (x i) (x j)]; ring
  tfae_have 2 → 3 := fun hK ↦ by
    obtain ⟨E, _, _, _, Φ, hΦ⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae.{0, v} K).out 1 2).mp hK
    exact ⟨E, inferInstance, inferInstance, inferInstance, Φ,
      fun x y ↦ by rw [real_inner_comm, hΦ x y]⟩
  tfae_have 3 → 2 := fun ⟨E, _, _, _, Φ, hΦ⟩ ↦ by
    have h21 := (TauCeti.posSemidef_feature_rkhs_tfae.{0, v} K).out 2 1
    exact h21.mp ⟨E, inferInstance, inferInstance, inferInstance, Φ,
      fun x y ↦ by rw [real_inner_comm, hΦ x y]⟩
  tfae_have 2 → 4 := fun hK ↦ by
    obtain ⟨H, _, _, _, _, hker⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae.{0, v} K).out 1 4).mp hK
    exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker,
      fun x ↦ (RKHS.eval H x).continuous,
      fun f x ↦ by rw [RKHS.inner_kerFun]; simp⟩
  tfae_have 4 → 2 := fun ⟨H, _, _, _, _, hker, _, _⟩ ↦ by
    have h41 := (TauCeti.posSemidef_feature_rkhs_tfae.{0, v} K).out 4 1
    exact h41.mp ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker⟩
  tfae_finish

/-- For any `γ > 0` on a real inner-product space `V`, `RKHS.gaussianLengthScaleKernel γ` is
positive semidefinite and strictly positive definite, and admits both a Hilbert feature realization
and a scalar RKHS `H` with continuous point evaluations and the reproducing property. -/
theorem gaussianKernel_rkhs_realization {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {γ : ℝ} (hγ : 0 < γ) :
    Matrix.PosSemidef (RKHS.gaussianLengthScaleKernel (V := V) γ) ∧
      Matrix.IsStrictlyPosDef (RKHS.gaussianLengthScaleKernel (V := V) γ) ∧
      (∃ (E : Type v) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : CompleteSpace E) (Φ : V → E),
        ∀ x y : V, ⟪Φ y, Φ x⟫_ℝ = RKHS.gaussianLengthScaleKernel γ x y) ∧
      (∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H V ℝ),
        (∀ x y : V, RKHS.kernel H x y 1 = RKHS.gaussianLengthScaleKernel γ x y) ∧
        (∀ x : V, Continuous (RKHS.eval H x)) ∧
        (∀ (f : H) (x : V), f x = ⟪f, RKHS.kerFun H x 1⟫_ℝ)) := by
  have hpsd := RKHS.posSemidef_gaussianLengthScaleKernel (V := V) hγ
  exact ⟨hpsd, RKHS.isStrictlyPosDef_gaussianLengthScaleKernel hγ,
    ((kernel_rkhs_realization_tfae (RKHS.gaussianLengthScaleKernel (V := V) γ)).out 2 3).mp hpsd,
    ((kernel_rkhs_realization_tfae (RKHS.gaussianLengthScaleKernel (V := V) γ)).out 2 4).mp hpsd⟩

/-- A real scalar RKHS `H` satisfies `RKHS.IsScalarIdKernel H k` iff `RKHS.kernel H x y 1 = k x y`.
-/
theorem isScalarIdKernel_iff_kernel_apply_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (k : X → X → ℝ) :
    RKHS.IsScalarIdKernel H k ↔ ∀ x y : X, RKHS.kernel H x y 1 = k x y := by
  rw [RKHS.isScalarIdKernel_iff]
  refine ⟨fun h x y ↦ by simp [h x y], fun h x y ↦ ContinuousLinearMap.ext fun r ↦ ?_⟩
  calc RKHS.kernel H x y r = RKHS.kernel H x y (r • 1) := by simp
    _ = r * RKHS.kernel H x y 1 := by rw [map_smul, smul_eq_mul]
    _ = (k x y • ContinuousLinearMap.id ℝ ℝ) r := by simp [h x y, mul_comm]

/-- Exact RKHS squared norm of a finite kernel expansion
`‖∑ n, α_n • RKHS.kerFun H (x n) 1‖ ^ 2 = ∑ i, ∑ j, α_i α_j k_γ(x_i, x_j)`. -/
theorem norm_sum_kerFun_gaussianKernel_sq {V H ι : Type*} [SeminormedAddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] [Fintype ι]
    {γ : ℝ} (hker : ∀ u v : V, RKHS.kernel H u v 1 = RKHS.gaussianLengthScaleKernel γ u v)
    (x : ι → V) (α : ι → ℝ) :
    ‖∑ n : ι, α n • RKHS.kerFun H (x n) 1‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, α i * α j * RKHS.gaussianLengthScaleKernel γ (x i) (x j) := by
  have hinner := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, hinner, mul_assoc]

/-- Regularized Kernel Ridge Regression objective (`\eqref{inference2}`–`\eqref{regression2}`)
with noise variance `sig` (`Σ`) and ridge parameter `lam`. -/
noncomputable def kernelRegObjective {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {N : ℕ} (x : Fin N → X) (z : Fin N → ℝ)
    (sig lam : ℝ) (f : H) : ℝ :=
  sig⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (x i) - z i) ^ 2) + lam * ‖f‖ ^ 2

theorem kernelRegObjective_def {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {N : ℕ} (x : Fin N → X) (z : Fin N → ℝ)
    (sig lam : ℝ) (f : H) : kernelRegObjective H x z sig lam f =
      sig⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (x i) - z i) ^ 2) + lam * ‖f‖ ^ 2 := by rfl

/-- For `sig ≠ 0`, `sig * kernelRegObjective H x z sig lam f` equals
`RKHS.krrObjective H x z (sig * lam) f`. -/
theorem mul_kernelRegObjective_eq_krrObjective {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {N : ℕ} (x : Fin N → X) (z : Fin N → ℝ)
    {sig : ℝ} (hsig : sig ≠ 0) (lam : ℝ) (f : H) :
    sig * kernelRegObjective H x z sig lam f = RKHS.krrObjective H x z (sig * lam) f := by
  rw [kernelRegObjective_def, RKHS.krrObjective_def, mul_add, ← mul_assoc, mul_inv_cancel₀ hsig,
    one_mul, ← mul_assoc]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- **Existence, uniqueness, representer expansion, and exact RKHS norm for `\eqref{inference2}`**:
for `sig > 0, lam > 0` in any scalar RKHS realizing `RKHS.gaussianLengthScaleKernel γ`,
`Dynamics.kernelRegObjective` admits a unique global minimizer `f_hat` solving
`(K + (N * sig * lam) • 1) *ᵥ α = z` with squared RKHS norm `∑ i, ∑ j, α_i α_j k_γ(x_i, x_j)`. -/
theorem existsUnique_kernelReg_minimizer {V H : Type*} [SeminormedAddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H V ℝ] {N : ℕ}
    {γ sig lam : ℝ} (hsig : 0 < sig) (hlam : 0 < lam)
    (hker : ∀ u v : V, RKHS.kernel H u v 1 = RKHS.gaussianLengthScaleKernel γ u v)
    (x : Fin N → V) (z : Fin N → ℝ) :
    ∃ f_hat : H,
      (∀ g : H, IsMinOn (kernelRegObjective H x z sig lam) Set.univ g ↔ g = f_hat) ∧
        ∃ α : Fin N → ℝ, f_hat = ∑ n : Fin N, α n • RKHS.kerFun H (x n) 1 ∧
          (∀ p : V, f_hat p = kernelExpansion γ x α p) ∧ ‖f_hat‖ ^ 2 =
            (∑ i : Fin N, ∑ j : Fin N,
              α i * α j * RKHS.gaussianLengthScaleKernel γ (x i) (x j)) ∧
          (RKHS.gaussianGramMatrix γ x + ((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
            α = z := by
  have hμ : 0 < sig * lam := mul_pos hsig hlam
  set f_hat : H := RKHS.krrEstimator H x z hμ
  have hmin : IsMinOn (kernelRegObjective H x z sig lam) Set.univ f_hat := fun f _ ↦ by
    have hle : sig * kernelRegObjective H x z sig lam f_hat ≤
        sig * kernelRegObjective H x z sig lam f := by
      simpa only [mul_kernelRegObjective_eq_krrObjective H x z hsig.ne' lam] using
        (RKHS.isLeast_krrObjective H x z hμ).2 ⟨f, rfl⟩
    exact le_of_mul_le_mul_left hle hsig
  have hk : RKHS.IsScalarIdKernel H (RKHS.gaussianLengthScaleKernel γ) :=
    (isScalarIdKernel_iff_kernel_apply_one (H := H) (RKHS.gaussianLengthScaleKernel γ)).mpr hker
  obtain ⟨α, hrep, hgram⟩ := RKHS.krrEstimator_scalarId_gram_representer H hk x z hμ
  have hrep' : f_hat = ∑ n : Fin N, α n • RKHS.kerFun H (x n) 1 := by
    rw [show f_hat = RKHS.krrEstimator H x z hμ from rfl, hrep]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_smul, smul_eq_mul, mul_one]
  have hsys :
      (RKHS.gaussianGramMatrix γ x + ((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        α = z := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext i
    by_cases hN : N = 0
    · subst hN; exact i.elim0
    · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hi := congrArg ((N : ℝ) * ·) (hgram i)
      simp only [smul_eq_mul, mul_add] at hi
      rw [← mul_assoc (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hNr, one_mul,
        ← mul_assoc (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hNr, one_mul] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        RKHS.gaussianGramMatrix_apply]
      linarith [hi]
  refine ⟨f_hat, fun g ↦ ⟨fun hg ↦ ?_, by rintro rfl; exact hmin⟩,
    α, hrep', fun p ↦ ?_, ?_, hsys⟩
  · refine RKHS.eq_krrEstimator_of_isMinOn H x z hμ fun h hh ↦ ?_
    change RKHS.krrObjective H x z (sig * lam) g ≤ RKHS.krrObjective H x z (sig * lam) h
    rw [← mul_kernelRegObjective_eq_krrObjective H x z hsig.ne' lam g,
      ← mul_kernelRegObjective_eq_krrObjective H x z hsig.ne' lam h]
    exact mul_le_mul_of_nonneg_left (hg hh) hsig.le
  · rw [hrep']; exact kernelExpansion_eq_sum_kerFun hker x α p
  · rw [hrep']; exact norm_sum_kerFun_gaussianKernel_sq hker x α

/-- Strict positive definiteness of `RKHS.gaussianGramMatrix γ x + ((N : ℝ) * sig * lam) • 1` for
`γ > 0`, `sig > 0`, `lam > 0`. -/
theorem posDef_gaussianGramMatrix_add_smul {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {N : ℕ} {γ sig lam : ℝ} (hγ : 0 < γ) (hsig : 0 < sig) (hlam : 0 < lam)
    (x : Fin N → V) :
    (RKHS.gaussianGramMatrix γ x +
      ((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  by_cases hN : N = 0
  · subst hN
    exact Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i; exact i.elim0, fun {v} hv ↦ absurd (funext fun i ↦ i.elim0) hv⟩
  · have hG_eq : Matrix.submatrix (RKHS.gaussianLengthScaleKernel (V := V) γ) x x =
        RKHS.gaussianGramMatrix γ x := by
      ext i j; rw [RKHS.gaussianGramMatrix_apply]; rfl
    have hG : (RKHS.gaussianGramMatrix γ x).PosSemidef :=
      hG_eq ▸ (RKHS.posSemidef_gaussianLengthScaleKernel hγ).submatrix x
    have hI : (((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨hG.isHermitian.add hI.isHermitian, fun v hv ↦ ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg v)
      (by simpa only [star_trivial] using hI.dotProduct_mulVec_pos hv)

/-- Invertibility (`IsUnit`) of `RKHS.gaussianGramMatrix γ x + ((N : ℝ) * sig * lam) • 1`. -/
theorem isUnit_gaussianGramMatrix_add_smul {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {N : ℕ} {γ sig lam : ℝ} (hγ : 0 < γ) (hsig : 0 < sig) (hlam : 0 < lam)
    (x : Fin N → V) : IsUnit
      (RKHS.gaussianGramMatrix γ x + ((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  (posDef_gaussianGramMatrix_add_smul hγ hsig hlam x).isUnit

/-- Unique coefficient solution `α` of `(K + (N * sig * lam) • 1) *ᵥ α = z`. -/
theorem existsUnique_kernelReg_coeffs {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {N : ℕ} {γ sig lam : ℝ} (hγ : 0 < γ) (hsig : 0 < sig) (hlam : 0 < lam)
    (x : Fin N → V) (z : Fin N → ℝ) :
    ∃! α : Fin N → ℝ,
      (RKHS.gaussianGramMatrix γ x +
        ((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ α = z := by
  let A := RKHS.gaussianGramMatrix γ x + ((N : ℝ) * sig * lam) • (1 : Matrix (Fin N) (Fin N) ℝ)
  let u : (Matrix (Fin N) (Fin N) ℝ)ˣ := (isUnit_gaussianGramMatrix_add_smul hγ hsig hlam x).unit
  have hu : (u : Matrix (Fin N) (Fin N) ℝ) = A := IsUnit.unit_spec _
  let B : Matrix (Fin N) (Fin N) ℝ := ↑u⁻¹
  refine ⟨B *ᵥ z, ?_, fun α' hα' ↦ ?_⟩
  · change A *ᵥ (B *ᵥ z) = z; rw [Matrix.mulVec_mulVec, ← hu, u.mul_inv, Matrix.one_mulVec]
  · calc α' = 1 *ᵥ α' := (Matrix.one_mulVec α').symm
      _ = (B * A) *ᵥ α' := by rw [← hu, u.inv_mul]
      _ = B *ᵥ (A *ᵥ α') := (Matrix.mulVec_mulVec α' B A).symm
      _ = B *ᵥ z := by rw [hα']

/-- **Noise-free kernel interpolation (`Σ = 0`, `λ = 0`, lines 65–69)**: for `γ > 0` and pairwise
distinct nodes `x : ι → V`, there exists a unique coefficient vector `α` solving
`RKHS.gaussianGramMatrix γ x *ᵥ α = z`, equivalently `kernelExpansion γ x α (x i) = z i`. -/
theorem existsUnique_kernelInterp_coeffs {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {x : ι → V}
    (hx : Function.Injective x) (z : ι → ℝ) :
    ∃! α : ι → ℝ, RKHS.gaussianGramMatrix γ x *ᵥ α = z ∧
      ∀ i : ι, kernelExpansion γ x α (x i) = z i := by
  have hiff : ∀ α : ι → ℝ,
      (RKHS.gaussianGramMatrix γ x *ᵥ α = z ∧ ∀ i : ι, kernelExpansion γ x α (x i) = z i) ↔
        ∀ i : ι, (∑ j : ι, α j * RKHS.gaussianLengthScaleKernel γ (x i) (x j)) = z i := fun α ↦ by
    have hsys : RKHS.gaussianGramMatrix γ x *ᵥ α = z ↔
        ∀ i : ι, (∑ j : ι, α j * RKHS.gaussianLengthScaleKernel γ (x i) (x j)) = z i := by
      rw [funext_iff]; refine forall_congr' fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct, RKHS.gaussianGramMatrix_apply]
      rw [show (∑ j : ι, RKHS.gaussianLengthScaleKernel γ (x i) (x j) * α j) =
        ∑ j : ι, α j * RKHS.gaussianLengthScaleKernel γ (x i) (x j) from
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    exact ⟨fun ⟨hs, _⟩ ↦ hsys.mp hs, fun h ↦ ⟨hsys.mpr h, fun i ↦ (rfl : _).trans (h i)⟩⟩
  simpa only [hiff] using RKHS.existsUnique_gaussianLengthScaleKernel_interpolant hγ hx z

/-- **Noise-free RKHS minimum-norm interpolation**: in any real scalar RKHS `H` realizing
`RKHS.gaussianLengthScaleKernel γ` (`γ > 0`), for pairwise distinct `x : ι → V`, the unique
interpolant `∑ j, α j • RKHS.kerFun H (x j) 1` minimizes `‖f‖` among all interpolants in `H`. -/
theorem existsUnique_kernelInterp_rkhs_minNorm {V H ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H V ℝ] [CompleteSpace H] [Fintype ι] {γ : ℝ} (hγ : 0 < γ)
    (hker : ∀ u v : V, RKHS.kernel H u v 1 = RKHS.gaussianLengthScaleKernel γ u v)
    {x : ι → V} (hx : Function.Injective x) (z : ι → ℝ) :
    ∃! α : ι → ℝ,
      RKHS.gaussianGramMatrix γ x *ᵥ α = z ∧
        (∀ i : ι, (∑ j : ι, α j • RKHS.kerFun H (x j) 1) (x i) = z i) ∧
        (∀ p : V, (∑ j : ι, α j • RKHS.kerFun H (x j) 1) p = kernelExpansion γ x α p) ∧
        ‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ ^ 2 =
          (∑ i : ι, ∑ j : ι, α i * α j * RKHS.gaussianLengthScaleKernel γ (x i) (x j)) ∧
        ∀ f : H, (∀ i : ι, f (x i) = z i) →
          ‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ ≤ ‖f‖ ∧
            (‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ = ‖f‖ ↔
              f = ∑ j : ι, α j • RKHS.kerFun H (x j) 1) := by
  obtain ⟨α, ⟨hmat, heval, hnorm, hmin⟩, huniq⟩ :=
    RKHS.existsUnique_gaussianLengthScaleKernel_rkhs_minNorm_interpolant hγ hker hx z
  refine ⟨α, ⟨hmat, heval, fun p ↦ kernelExpansion_eq_sum_kerFun hker x α p, hnorm, hmin⟩,
    fun α' hα' ↦ huniq α' ⟨hα'.1, hα'.2.1, hα'.2.2.2.1, hα'.2.2.2.2⟩⟩

/-- Quantitative Tikhonov stability bound: for `K = RKHS.gaussianGramMatrix γ x` positive definite
and `μ > 0`, solutions to `(K + μ • 1) *ᵥ α_reg = z` satisfy
`‖toLp 2 (α_reg - α₀)‖ ≤ μ * ‖toLp 2 (K⁻¹ *ᵥ α₀)‖`. -/
theorem norm_kernelInterp_reg_coeff_sub_le {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ) {x : ι → V}
    (hx : Function.Injective x) {z α₀ α_reg : ι → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hα₀ : RKHS.gaussianGramMatrix γ x *ᵥ α₀ = z)
    (hα : (RKHS.gaussianGramMatrix γ x + μ • (1 : Matrix ι ι ℝ)) *ᵥ α_reg = z) :
    ‖WithLp.toLp 2 (α_reg - α₀)‖ ≤
      μ * ‖WithLp.toLp 2 ((RKHS.gaussianGramMatrix γ x)⁻¹ *ᵥ α₀)‖ := by
  let K := RKHS.gaussianGramMatrix γ x
  have hK : K.PosDef := RKHS.posDef_gaussianGramMatrix hγ hx
  have hK_det : IsUnit K.det := (K.isUnit_iff_isUnit_det).mp hK.isUnit
  let d : ι → ℝ := α_reg - α₀
  have hKd : (K + μ • (1 : Matrix ι ι ℝ)) *ᵥ d = -(μ • α₀) := by
    dsimp only [d]; rw [Matrix.mulVec_sub, hα, Matrix.add_mulVec, hα₀, Matrix.smul_mulVec,
      Matrix.one_mulVec]; ext i; simp
  have hinv_eq : d + μ • (K⁻¹ *ᵥ d) = -(μ • (K⁻¹ *ᵥ α₀)) := by
    have hmul := congrArg (K⁻¹ *ᵥ ·) hKd
    rwa [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.nonsing_inv_mul K hK_det, Matrix.mul_smul,
      Matrix.mul_one, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul] at hmul
  let vd : EuclideanSpace ℝ ι := WithLp.toLp 2 d
  let vv : EuclideanSpace ℝ ι := WithLp.toLp 2 (K⁻¹ *ᵥ α₀)
  have hquad_nonneg : 0 ≤ d ⬝ᵥ (K⁻¹ *ᵥ d) := by
    simpa only [star_trivial] using hK.inv.posSemidef.dotProduct_mulVec_nonneg d
  have hdot_eq : d ⬝ᵥ d + μ * (d ⬝ᵥ (K⁻¹ *ᵥ d)) = -μ * (d ⬝ᵥ (K⁻¹ *ᵥ α₀)) := by
    simpa only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, neg_mul] using
      congrArg (d ⬝ᵥ ·) hinv_eq
  have hnorm_d_sq : ‖vd‖ ^ 2 = d ⬝ᵥ d := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [vd, Real.norm_eq_abs, sq_abs, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq (d i)
  have hinner_dv : ⟪vd, vv⟫_ℝ = d ⬝ᵥ (K⁻¹ *ᵥ α₀) := by
    rw [PiLp.inner_apply]; simp only [vd, vv, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsq_le : ‖vd‖ ^ 2 ≤ μ * (‖vd‖ * ‖vv‖) := by
    have hcs : -(d ⬝ᵥ (K⁻¹ *ᵥ α₀)) ≤ ‖vd‖ * ‖vv‖ :=
      hinner_dv ▸ (neg_le_abs _).trans (abs_real_inner_le_norm vd vv)
    have h1 : ‖vd‖ ^ 2 ≤ -μ * (d ⬝ᵥ (K⁻¹ *ᵥ α₀)) := by nlinarith [mul_nonneg hμ.le hquad_nonneg]
    have h2 : -μ * (d ⬝ᵥ (K⁻¹ *ᵥ α₀)) ≤ μ * (‖vd‖ * ‖vv‖) := by
      rw [neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left hcs hμ.le
    exact h1.trans h2
  rcases eq_or_lt_of_le (norm_nonneg vd) with hvd0 | hvd_pos
  · rw [← hvd0]; positivity
  · exact le_of_mul_le_mul_left (by simpa only [sq, mul_left_comm] using hsq_le) hvd_pos

/-- **Vanishing-regularization limit to noise-free interpolation**: as `μ → 0⁺`, regularized KRR
coefficients solving `(K + μ • 1) *ᵥ α μ = z` converge to the interpolant coefficients `α₀`. -/
theorem tendsto_kernelInterp_reg_coeffs {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ) {x : ι → V}
    (hx : Function.Injective x) (z : ι → ℝ) {α₀ : ι → ℝ}
    (hα₀ : RKHS.gaussianGramMatrix γ x *ᵥ α₀ = z) {α : ℝ → ι → ℝ}
    (hα : ∀ μ : ℝ, 0 < μ → (RKHS.gaussianGramMatrix γ x + μ • (1 : Matrix ι ι ℝ)) *ᵥ α μ = z) :
    Tendsto α (𝓝[>] 0) (𝓝 α₀) := by
  let C : ℝ := ‖WithLp.toLp 2 ((RKHS.gaussianGramMatrix γ x)⁻¹ *ᵥ α₀)‖
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun μ : ℝ ↦ μ * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ((continuous_mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  have hcoord : ‖α μ i - α₀ i‖ ≤ ‖WithLp.toLp 2 (α μ - α₀)‖ := by
    simpa only [Pi.sub_apply] using PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (α μ - α₀)) i
  exact hcoord.trans (norm_kernelInterp_reg_coeff_sub_le hγ hx hμ hα₀ (hα μ hμ))

/-- Pointwise convergence of `Dynamics.kernelExpansion γ x (α μ) p` to the noise-free
interpolant as `μ → 0⁺`. -/
theorem tendsto_kernelExpansion_reg_coeffs {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ) {x : ι → V}
    (hx : Function.Injective x) (z : ι → ℝ) {α₀ : ι → ℝ}
    (hα₀ : RKHS.gaussianGramMatrix γ x *ᵥ α₀ = z) {α : ℝ → ι → ℝ}
    (hα : ∀ μ : ℝ, 0 < μ → (RKHS.gaussianGramMatrix γ x + μ • (1 : Matrix ι ι ℝ)) *ᵥ α μ = z)
    (p : V) :
    Tendsto (fun μ ↦ kernelExpansion γ x (α μ) p) (𝓝[>] 0) (𝓝 (kernelExpansion γ x α₀ p)) := by
  classical
  simp_rw [kernelExpansion_def]
  refine Finset.univ.induction_on (by simp) fun n s hn ih ↦ ?_
  simpa only [Finset.sum_insert hn] using
    ((((tendsto_pi_nhds.mp (tendsto_kernelInterp_reg_coeffs hγ hx z hα₀ hα)) n).mul_const
      (RKHS.gaussianLengthScaleKernel γ p (x n))).add ih)

end KernelAndKRR

/-! ### 3. Surrogate Gradient and Box-Projected Gradient Descent -/

section GradientAndPGD

/-- Exact spatial gradient of `Dynamics.kernelExpansion γ x α` at `p`:
`∇_p \widehat{\mathcal{L}}(p) = -γ⁻¹ • ∑ n, (α_n * k_γ(p, x_n)) • (p - x_n)`. -/
noncomputable def kernelExpansionGrad {V ι : Type*} [SeminormedAddCommGroup V]
    [Module ℝ V] [Fintype ι] (γ : ℝ) (x : ι → V) (α : ι → ℝ) (p : V) : V :=
  -γ⁻¹ • ∑ n : ι, (α n * RKHS.gaussianLengthScaleKernel γ p (x n)) • (p - x n)

theorem kernelExpansionGrad_def {V ι : Type*} [SeminormedAddCommGroup V]
    [Module ℝ V] [Fintype ι] (γ : ℝ) (x : ι → V) (α : ι → ℝ) (p : V) :
    kernelExpansionGrad γ x α p =
      -γ⁻¹ • ∑ n : ι, (α n * RKHS.gaussianLengthScaleKernel γ p (x n)) • (p - x n) := by rfl

/-- Exact Fréchet derivative of `Dynamics.kernelExpansion γ x α` on `V` when `γ ≠ 0`. -/
theorem hasFDerivAt_kernelExpansion {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] {γ : ℝ} (hγ : γ ≠ 0) (x : ι → V) (α : ι → ℝ) (p : V) :
    HasFDerivAt (kernelExpansion γ x α) (innerSL ℝ (kernelExpansionGrad γ x α p)) p := by
  have hterm : ∀ n ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun q : V ↦ α n * RKHS.gaussianLengthScaleKernel γ q (x n))
        (innerSL ℝ (-γ⁻¹ • ((α n * RKHS.gaussianLengthScaleKernel γ p (x n)) • (p - x n))))
        p := by
    intro n _
    have hsq : HasFDerivAt (fun q : V ↦ ‖q - x n‖ ^ 2) (2 • innerSL ℝ (p - x n)) p :=
      ((hasFDerivAt_id p).sub_const (x n)).norm_sq
    have hexp := (hsq.const_mul (-(2 * γ)⁻¹)).exp
    have hker_eq : (fun q : V ↦ RKHS.gaussianLengthScaleKernel γ q (x n)) =
        fun q : V ↦ Real.exp (-(2 * γ)⁻¹ * ‖q - x n‖ ^ 2) := by
      ext q; rw [RKHS.gaussianLengthScaleKernel_def]; congr 1; ring
    refine ((hker_eq ▸ hexp).const_mul (α n)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
      RKHS.gaussianLengthScaleKernel_apply]
    have hcongr : Real.exp (-(2 * γ)⁻¹ * ‖p - x n‖ ^ 2) =
        Real.exp (-‖p - x n‖ ^ 2 / (2 * γ)) := by congr 1; ring
    rw [hcongr]; field_simp [hγ]; ring
  have hfn : (fun q : V ↦ ∑ n : ι, α n * RKHS.gaussianLengthScaleKernel γ q (x n)) =
      kernelExpansion γ x α := funext fun q ↦ (kernelExpansion_def γ x α q).symm
  refine (hfn ▸ HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  ext v
  simp only [sum_apply, innerSL_apply_apply, kernelExpansionGrad_def, real_inner_smul_left,
    sum_inner, neg_mul, Finset.mul_sum]

/-- Exact gradient of `Dynamics.kernelExpansion γ x α` on any real Hilbert space `V` when `γ ≠ 0`.
-/
theorem hasGradientAt_kernelExpansion {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype ι] {γ : ℝ} (hγ : γ ≠ 0)
    (x : ι → V) (α : ι → ℝ) (p : V) :
    HasGradientAt (kernelExpansion γ x α) (kernelExpansionGrad γ x α p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ V (kernelExpansionGrad γ x α p) =
      innerSL ℝ (kernelExpansionGrad γ x α p) := ContinuousLinearMap.ext fun _ ↦ rfl
  exact hdual ▸ hasFDerivAt_kernelExpansion hγ x α p

/-- Closed axis-aligned parameter box `[wLo, wHi] × [bLo, bHi]` in `Dynamics.ParamSpace d`. -/
@[ext]
structure ParamBox (d : ℕ) where
  /-- Coordinatewise lower bounds on weights `w`. -/
  wLo : Matrix (Fin d) (Fin d) ℝ
  /-- Coordinatewise upper bounds on weights `w`. -/
  wHi : Matrix (Fin d) (Fin d) ℝ
  /-- Coordinatewise lower bounds on bias `b`. -/
  bLo : Fin d → ℝ
  /-- Coordinatewise upper bounds on bias `b`. -/
  bHi : Fin d → ℝ
  /-- Nonemptiness condition `wLo i j ≤ wHi i j`. -/
  w_le : ∀ i j : Fin d, wLo i j ≤ wHi i j
  /-- Nonemptiness condition `bLo j ≤ bHi j`. -/
  b_le : ∀ j : Fin d, bLo j ≤ bHi j

/-- Scoped box-membership relation `p ∈ box` on `Dynamics.ParamSpace d` for `Dynamics.ParamBox d`.
-/
scoped instance instMembershipParamSpaceParamBox {d : ℕ} :
    Membership (ParamSpace d) (ParamBox d) where
  mem box p :=
    (∀ i j : Fin d, box.wLo i j ≤ paramWeight p i j ∧ paramWeight p i j ≤ box.wHi i j) ∧
      (∀ j : Fin d, box.bLo j ≤ (paramBias p).ofLp j ∧ (paramBias p).ofLp j ≤ box.bHi j)

@[simp, grind =]
theorem mem_paramBox_iff {d : ℕ} (box : ParamBox d) (p : ParamSpace d) :
    p ∈ box ↔
      (∀ i j : Fin d, box.wLo i j ≤ paramWeight p i j ∧ paramWeight p i j ≤ box.wHi i j) ∧
        (∀ j : Fin d, box.bLo j ≤ (paramBias p).ofLp j ∧ (paramBias p).ofLp j ≤ box.bHi j) :=
  Iff.rfl

/-- Coordinatewise Euclidean projection `boxProject box p` onto `box : ParamBox d`. -/
noncomputable def boxProject {d : ℕ} (box : ParamBox d) (p : ParamSpace d) : ParamSpace d :=
  toParamSpace
    (Matrix.of fun i j ↦ max (box.wLo i j) (min (box.wHi i j) (paramWeight p i j)))
    (WithLp.toLp 2 fun j ↦ max (box.bLo j) (min (box.bHi j) ((paramBias p).ofLp j)))

theorem boxProject_def {d : ℕ} (box : ParamBox d) (p : ParamSpace d) :
    boxProject box p = toParamSpace
      (Matrix.of fun i j ↦ max (box.wLo i j) (min (box.wHi i j) (paramWeight p i j)))
      (WithLp.toLp 2 fun j ↦ max (box.bLo j) (min (box.bHi j) ((paramBias p).ofLp j))) := by rfl

private lemma clamp_sub_sq_le {lo hi x y : ℝ} :
    (max lo (min hi x) - max lo (min hi y)) ^ 2 ≤ (x - y) ^ 2 := by
  have hclamp : ∀ {u v : ℝ}, u ≤ v →
      0 ≤ max lo (min hi v) - max lo (min hi u) ∧
        max lo (min hi v) - max lo (min hi u) ≤ v - u := fun {u v} huv ↦ by
    have hmin : min hi v - min hi u ≤ v - u := by
      rcases min_choice hi u with hu | hu <;> rw [hu] <;>
        linarith [min_le_left hi v, min_le_right hi v]
    have hmax : max lo (min hi v) - max lo (min hi u) ≤ min hi v - min hi u := by
      rcases max_choice lo (min hi v) with hv | hv <;> rw [hv] <;>
        linarith [le_max_left lo (min hi u), le_max_right lo (min hi u), min_le_min_left hi huv]
    exact ⟨sub_nonneg.mpr (max_le_max_left lo (min_le_min_left hi huv)), hmax.trans hmin⟩
  have habs : |max lo (min hi x) - max lo (min hi y)| ≤ |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (hclamp hxy).1, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (hclamp hxy).2
    · rw [abs_of_nonneg (hclamp hyx).1, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact (hclamp hyx).2
  rw [← sq_abs (max lo (min hi x) - max lo (min hi y)), ← sq_abs (x - y)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma sub_clamp_mul_nonpos {lo hi x q : ℝ} (h : lo ≤ hi) (hq : lo ≤ q ∧ q ≤ hi) :
    (x - max lo (min hi x)) * (q - max lo (min hi x)) ≤ 0 := by
  by_cases hlo : x < lo
  · rw [min_eq_right (hlo.le.trans h), max_eq_left hlo.le]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo.le) (sub_nonneg.mpr hq.1)
  · push Not at hlo
    by_cases hhi : hi < x
    · rw [min_eq_left hhi.le, max_eq_right h]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi.le) (sub_nonpos.mpr hq.2)
    · push Not at hhi; rw [min_eq_right hhi, max_eq_right hlo, sub_self, zero_mul]

/-- Every output of `Dynamics.boxProject box` lies in `box`. -/
theorem mem_paramBox_boxProject {d : ℕ} (box : ParamBox d) (p : ParamSpace d) :
    boxProject box p ∈ box := by
  rw [mem_paramBox_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simpa only [boxProject_def, paramWeight_toParamSpace, Matrix.of_apply] using
      ⟨le_max_left _ _, max_le (box.w_le i j) (min_le_left _ _)⟩
  · simpa only [boxProject_def, paramBias_toParamSpace, WithLp.ofLp_toLp] using
      ⟨le_max_left _ _, max_le (box.b_le j) (min_le_left _ _)⟩

/-- `Dynamics.boxProject box` fixes every point already in `box`. -/
theorem boxProject_eq_self_of_mem {d : ℕ} {box : ParamBox d} {p : ParamSpace d} (hp : p ∈ box) :
    boxProject box p = p := by
  rw [mem_paramBox_iff] at hp
  refine paramSpace_ext (fun i j ↦ ?_) (fun j ↦ ?_)
  · simp only [boxProject_def, paramWeight_toParamSpace, Matrix.of_apply,
      min_eq_right (hp.1 i j).2, max_eq_right (hp.1 i j).1]
  · simp only [boxProject_def, paramBias_toParamSpace, WithLp.ofLp_toLp,
      min_eq_right (hp.2 j).2, max_eq_right (hp.2 j).1]

/-- Euclidean box projection `Dynamics.boxProject box` is `1`-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_boxProject {d : ℕ} (box : ParamBox d) :
    LipschitzWith 1 (boxProject box) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_paramSpace_sq, norm_paramSpace_sq]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (Finset.sum_le_sum fun j _ ↦ ?_)
  · rw [paramWeight_sub, paramWeight_sub, boxProject_def, paramWeight_toParamSpace, Matrix.of_apply]
    exact clamp_sub_sq_le
  · rw [paramBias_sub, paramBias_sub, boxProject_def, paramBias_toParamSpace, WithLp.ofLp_toLp]
    exact clamp_sub_sq_le

/-- Variational inequality characterizing Euclidean metric projection onto `box`:
`⟪p - boxProject box p, q - boxProject box p⟫_ℝ ≤ 0` for all `q ∈ box`. -/
theorem inner_sub_boxProject_nonpos {d : ℕ} (box : ParamBox d) (p : ParamSpace d)
    {q : ParamSpace d} (hq : q ∈ box) :
    ⟪p - boxProject box p, q - boxProject box p⟫_ℝ ≤ 0 := by
  rw [mem_paramBox_iff] at hq
  rw [inner_paramSpace]
  refine add_nonpos (Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_)
    (Finset.sum_nonpos fun j _ ↦ ?_)
  · rw [paramWeight_sub, paramWeight_sub, boxProject_def, paramWeight_toParamSpace, Matrix.of_apply]
    exact sub_clamp_mul_nonpos (box.w_le i j) (hq.1 i j)
  · rw [paramBias_sub, paramBias_sub, boxProject_def, paramBias_toParamSpace, WithLp.ofLp_toLp]
    exact sub_clamp_mul_nonpos (box.b_le j) (hq.2 j)

/-- Nearest-point projection bound: `‖p - boxProject box p‖ ≤ ‖p - q‖` for all `q ∈ box`. -/
theorem norm_sub_boxProject_le {d : ℕ} (box : ParamBox d) (p : ParamSpace d)
    {q : ParamSpace d} (hq : q ∈ box) : ‖p - boxProject box p‖ ≤ ‖p - q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ‖p - q‖ ^ 2 = ‖p - boxProject box p‖ ^ 2 -
      2 * ⟪p - boxProject box p, q - boxProject box p⟫_ℝ + ‖q - boxProject box p‖ ^ 2 := by
    rw [show p - q = (p - boxProject box p) - (q - boxProject box p) by abel, norm_sub_sq_real]
  have hinner := inner_sub_boxProject_nonpos box p hq
  nlinarith [sq_nonneg ‖q - boxProject box p‖]

/-- Single step of box-projected gradient descent on `Dynamics.kernelExpansion γ x α`. -/
noncomputable def pgdStep {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) (p : ParamSpace d) : ParamSpace d :=
  boxProject box (p - η • kernelExpansionGrad γ x α p)

theorem pgdStep_def {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) (p : ParamSpace d) :
    pgdStep box γ η x α p = boxProject box (p - η • kernelExpansionGrad γ x α p) := by rfl

/-- Sequence of box-projected gradient descent iterates initialized at `p₀`. -/
noncomputable def pgdIterate {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) (p₀ : ParamSpace d) : ℕ → ParamSpace d
  | 0 => p₀
  | k + 1 => pgdStep box γ η x α (pgdIterate box γ η x α p₀ k)

@[simp, grind =]
theorem pgdIterate_zero {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) (p₀ : ParamSpace d) :
    pgdIterate box γ η x α p₀ 0 = p₀ := by rfl

@[simp, grind =]
theorem pgdIterate_succ {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) (p₀ : ParamSpace d) (k : ℕ) :
    pgdIterate box γ η x α p₀ (k + 1) = pgdStep box γ η x α (pgdIterate box γ η x α p₀ k) := by
  rfl

/-- Every positive projected gradient descent step (`k + 1`) is feasible (`∈ box`). -/
theorem mem_paramBox_pgdIterate_succ {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) (p₀ : ParamSpace d) (k : ℕ) :
    pgdIterate box γ η x α p₀ (k + 1) ∈ box := by
  rw [pgdIterate_succ, pgdStep_def]; exact mem_paramBox_boxProject box _

/-- When initialized at `p₀ ∈ box`, all projected gradient descent iterates remain in `box`. -/
theorem mem_paramBox_pgdIterate {d : ℕ} {ι : Type*} [Fintype ι] (box : ParamBox d) (γ η : ℝ)
    (x : ι → ParamSpace d) (α : ι → ℝ) {p₀ : ParamSpace d} (hp₀ : p₀ ∈ box) (k : ℕ) :
    pgdIterate box γ η x α p₀ k ∈ box := by
  cases k with | zero => exact hp₀ | succ k => exact mem_paramBox_pgdIterate_succ box γ η x α p₀ k

/-- Fixed points of `Dynamics.pgdStep` with `η > 0` satisfy the first-order KKT variational
inequality `0 ≤ ⟪kernelExpansionGrad γ x α p, q - p⟫_ℝ` for all `q ∈ box`. -/
theorem pgdStep_eq_self_implies_variational_ineq {d : ℕ} {ι : Type*} [Fintype ι]
    (box : ParamBox d) (γ : ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ParamSpace d) (α : ι → ℝ)
    {p : ParamSpace d} (hfix : pgdStep box γ η x α p = p) :
    ∀ q ∈ box, 0 ≤ ⟪kernelExpansionGrad γ x α p, q - p⟫_ℝ := by
  intro q hq
  have hvi := inner_sub_boxProject_nonpos box (p - η • kernelExpansionGrad γ x α p) hq
  rw [← pgdStep_def, hfix, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at hvi
  exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hvi) hη

end GradientAndPGD

/-! ### 4. Numerical Benchmarks (Subsections 4.1 and 4.2) -/

section Benchmarks

/-- Parameter box `[0, 0.25] × [0, 0.0025]` in `Dynamics.ParamSpace 1` (`Sections/Results.tex`,
lines 91 and 150). -/
noncomputable def paperParamBox : ParamBox 1 where
  wLo := fun _ _ ↦ 0
  wHi := fun _ _ ↦ 1 / 4
  bLo := fun _ ↦ 0
  bHi := fun _ ↦ 1 / 400
  w_le := fun _ _ ↦ by norm_num
  b_le := fun _ ↦ by norm_num

/-- Uniform `26 × 26 = 676` parameter grid (`w_i = i * 10⁻²`, `b_j = j * 10⁻⁴`) for Subsection 4.1.
-/
noncomputable def microParamGrid (idx : Fin 26 × Fin 26) : ParamSpace 1 :=
  toParamSpace (Matrix.of fun _ _ ↦ (idx.1.val : ℝ) * (1 / 100))
    (WithLp.toLp 2 fun _ ↦ (idx.2.val : ℝ) * (1 / 10000))

theorem microParamGrid_def (idx : Fin 26 × Fin 26) :
    microParamGrid idx = toParamSpace (Matrix.of fun _ _ ↦ (idx.1.val : ℝ) * (1 / 100))
      (WithLp.toLp 2 fun _ ↦ (idx.2.val : ℝ) * (1 / 10000)) := by rfl

/-- Uniform `13 × 13 = 169` parameter grid (`w_i = i * 2 * 10⁻²`, `b_j = j * 2 * 10⁻⁴`) for
Subsection 4.2. -/
noncomputable def mesoParamGrid (idx : Fin 13 × Fin 13) : ParamSpace 1 :=
  toParamSpace (Matrix.of fun _ _ ↦ (idx.1.val : ℝ) * (2 / 100))
    (WithLp.toLp 2 fun _ ↦ (idx.2.val : ℝ) * (2 / 10000))

theorem mesoParamGrid_def (idx : Fin 13 × Fin 13) :
    mesoParamGrid idx = toParamSpace (Matrix.of fun _ _ ↦ (idx.1.val : ℝ) * (2 / 100))
      (WithLp.toLp 2 fun _ ↦ (idx.2.val : ℝ) * (2 / 10000)) := by rfl

private lemma uniformGrid_mem_paperParamBox {n : ℕ} {sw sb : ℝ}
    (hsw0 : 0 ≤ sw) (hsb0 : 0 ≤ sb) (hsw : ((n : ℝ) - 1) * sw ≤ 1 / 4)
    (hsb : ((n : ℝ) - 1) * sb ≤ 1 / 400) (idx : Fin n × Fin n) :
    toParamSpace (d := 1) (Matrix.of fun _ _ ↦ (idx.1.val : ℝ) * sw)
      (WithLp.toLp 2 fun _ ↦ (idx.2.val : ℝ) * sb) ∈ paperParamBox := by
  rw [mem_paramBox_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp only [paperParamBox, paramWeight_toParamSpace, paramBias_toParamSpace,
      Matrix.of_apply, WithLp.ofLp_toLp]
  · have hi : (idx.1.val : ℝ) ≤ (n : ℝ) - 1 := by
      have h : (idx.1.val : ℝ) + 1 ≤ n := by exact_mod_cast idx.1.isLt
      linarith
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hsw0, (mul_le_mul_of_nonneg_right hi hsw0).trans hsw⟩
  · have hj : (idx.2.val : ℝ) ≤ (n : ℝ) - 1 := by
      have h : (idx.2.val : ℝ) + 1 ≤ n := by exact_mod_cast idx.2.isLt
      linarith
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hsb0, (mul_le_mul_of_nonneg_right hj hsb0).trans hsb⟩

private lemma uniformGrid_injective {n : ℕ} {sw sb : ℝ} (hsw : sw ≠ 0) (hsb : sb ≠ 0) :
    Function.Injective (fun idx : Fin n × Fin n ↦
      toParamSpace (d := 1) (Matrix.of fun _ _ ↦ (idx.1.val : ℝ) * sw)
        (WithLp.toLp 2 fun _ ↦ (idx.2.val : ℝ) * sb)) := fun p q hpq ↦ by
  have hw := congrArg (fun r : ParamSpace 1 ↦ paramWeight r 0 0) hpq
  have hb := congrArg (fun r : ParamSpace 1 ↦ (paramBias r).ofLp 0) hpq
  simp only [paramWeight_toParamSpace, paramBias_toParamSpace, Matrix.of_apply,
    WithLp.ofLp_toLp] at hw hb
  exact Prod.ext (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hsw hw)))
    (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hsb hb)))

/-- All `676` points of `Dynamics.microParamGrid` lie in `Dynamics.paperParamBox`. -/
theorem mem_paperParamBox_microParamGrid (idx : Fin 26 × Fin 26) :
    microParamGrid idx ∈ paperParamBox := by
  rw [microParamGrid_def]
  exact uniformGrid_mem_paperParamBox (by norm_num) (by norm_num) (by norm_num) (by norm_num) idx

/-- Pairwise distinctness of the `26 × 26 = 676` nodes of `Dynamics.microParamGrid`. -/
theorem injective_microParamGrid : Function.Injective microParamGrid := by
  simpa only [funext microParamGrid_def] using
    uniformGrid_injective (n := 26) (by norm_num) (by norm_num)

/-- All `169` points of `Dynamics.mesoParamGrid` lie in `Dynamics.paperParamBox`. -/
theorem mem_paperParamBox_mesoParamGrid (idx : Fin 13 × Fin 13) :
    mesoParamGrid idx ∈ paperParamBox := by
  rw [mesoParamGrid_def]
  exact uniformGrid_mem_paperParamBox (by norm_num) (by norm_num) (by norm_num) (by norm_num) idx

/-- Pairwise distinctness of the `13 × 13 = 169` nodes of `Dynamics.mesoParamGrid`. -/
theorem injective_mesoParamGrid : Function.Injective mesoParamGrid := by
  simpa only [funext mesoParamGrid_def] using
    uniformGrid_injective (n := 13) (by norm_num) (by norm_num)

private lemma gaussianGramMatrix_mulVec_injective {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] {γ : ℝ} (hγ : 0 < γ)
    {x : ι → V} (hx : Function.Injective x) :
    Function.Injective (fun α : ι → ℝ ↦ RKHS.gaussianGramMatrix γ x *ᵥ α) := by
  classical
  intro α₁ α₂ h; dsimp only at h
  let u := (RKHS.isUnit_gaussianGramMatrix hγ hx).unit
  have hu : (u : Matrix ι ι ℝ) = RKHS.gaussianGramMatrix γ x := IsUnit.unit_spec _
  calc α₁ = (↑u⁻¹ * (u : Matrix ι ι ℝ)) *ᵥ α₁ := by rw [u.inv_mul, Matrix.one_mulVec]
    _ = ↑u⁻¹ *ᵥ (RKHS.gaussianGramMatrix γ x *ᵥ α₁) := by rw [hu, Matrix.mulVec_mulVec]
    _ = ↑u⁻¹ *ᵥ (RKHS.gaussianGramMatrix γ x *ᵥ α₂) := by rw [h]
    _ = (↑u⁻¹ * (u : Matrix ι ι ℝ)) *ᵥ α₂ := by rw [← hu, ← Matrix.mulVec_mulVec]
    _ = α₂ := by rw [u.inv_mul, Matrix.one_mulVec]

/-- **Subsection 4.1 microscopic kernel-learning theorem**: for
`d = 1`, `M = 50`, `N = 20`, `γ = 10⁻²`, ReLU, `T = 10`, `ℓ(u) = ‖u‖ ^ 2`, PGD step `η = 10⁻⁵`,
and any injective `idx : Fin 20 → Fin 26 × Fin 26`, the nodes lie in `paperParamBox`, the
`20 × 20` Gaussian Gram matrix is positive definite and invertible, both `kernelMicroLoss` and
`1000`-step `kernelDiscreteResnetLoss` admit unique kernel/RKHS interpolants, and PGD stays in
`paperParamBox`. -/
theorem microBenchmark_gram_posDef_and_interpolant {idx : Fin 20 → Fin 26 × Fin 26}
    (hidx : Function.Injective idx) (x₀ y : Fin 50 → EuclideanSpace ℝ (Fin 1))
    (p₀ : ParamSpace 1) (hp₀ : p₀ ∈ paperParamBox) :
    let nodes : Fin 20 → ParamSpace 1 := microParamGrid ∘ idx
    let γ : ℝ := 1 / 100
    let z : Fin 20 → ℝ := fun n ↦
      kernelMicroLoss lipschitzWith_reluActivation (by norm_num : (0 : ℝ) ≤ 10)
        (fun u ↦ ‖u‖ ^ 2) x₀ y (nodes n)
    let z_disc : Fin 20 → ℝ := fun n ↦
      kernelDiscreteResnetLoss reluActivation 1000 (1 / 100)
        (fun u ↦ ‖u‖ ^ 2) x₀ y (nodes n)
    (∀ n : Fin 20, nodes n ∈ paperParamBox) ∧ Function.Injective nodes ∧
      (RKHS.gaussianGramMatrix γ nodes).PosDef ∧ IsUnit (RKHS.gaussianGramMatrix γ nodes) ∧
      0 < (RKHS.gaussianGramMatrix γ nodes).det ∧ (∀ n : Fin 20, 0 ≤ z n ∧ 0 ≤ z_disc n) ∧
      (∃! α : Fin 20 → ℝ, RKHS.gaussianGramMatrix γ nodes *ᵥ α = z ∧
        (∀ n : Fin 20, kernelExpansion γ nodes α (nodes n) = z n) ∧
        (∀ p : ParamSpace 1, HasGradientAt (kernelExpansion γ nodes α)
          (kernelExpansionGrad γ nodes α p) p) ∧
        (∀ k : ℕ, pgdIterate paperParamBox γ (1 / 100000) nodes α p₀ k ∈ paperParamBox)) ∧
      (∃! α_disc : Fin 20 → ℝ, RKHS.gaussianGramMatrix γ nodes *ᵥ α_disc = z_disc ∧
        ∀ n : Fin 20, kernelExpansion γ nodes α_disc (nodes n) = z_disc n) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : RKHS ℝ H (ParamSpace 1) ℝ),
        (∀ u v : ParamSpace 1, RKHS.kernel H u v 1 = RKHS.gaussianLengthScaleKernel γ u v) ∧
        ∃! α : Fin 20 → ℝ, RKHS.gaussianGramMatrix γ nodes *ᵥ α = z ∧
          (∀ n : Fin 20, (∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1) (nodes n) = z n) ∧
          ∀ f : H, (∀ n : Fin 20, f (nodes n) = z n) →
            ‖∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1‖ ≤ ‖f‖ ∧
              (‖∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1‖ = ‖f‖ ↔
                f = ∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1)) := by
  intro nodes γ z z_disc
  have hγ : 0 < γ := by norm_num [γ]
  have hnodes_inj : Function.Injective nodes := injective_microParamGrid.comp hidx
  obtain ⟨α, hα, _⟩ := existsUnique_kernelInterp_coeffs hγ hnodes_inj z
  obtain ⟨_, _, _, H, _, _, _, _, hker, _, _⟩ :=
    gaussianKernel_rkhs_realization (V := ParamSpace 1) hγ
  obtain ⟨α_rkhs, hα_rkhs, hα_rkhs_uniq⟩ :=
    existsUnique_kernelInterp_rkhs_minNorm hγ hker hnodes_inj z
  exact ⟨fun n ↦ mem_paperParamBox_microParamGrid (idx n), hnodes_inj,
    RKHS.posDef_gaussianGramMatrix hγ hnodes_inj, RKHS.isUnit_gaussianGramMatrix hγ hnodes_inj,
    RKHS.det_gaussianGramMatrix_pos hγ hnodes_inj,
    fun n ↦ ⟨kernelMicroLoss_nonneg _ _ (fun u ↦ sq_nonneg _) x₀ y (nodes n),
      kernelDiscreteResnetLoss_nonneg _ _ _ (fun u ↦ sq_nonneg _) x₀ y (nodes n)⟩,
    ⟨α, ⟨hα.1, hα.2, fun p ↦ hasGradientAt_kernelExpansion hγ.ne' nodes α p,
        fun k ↦ mem_paramBox_pgdIterate paperParamBox γ (1 / 100000) nodes α hp₀ k⟩,
      fun α' ⟨h1, _⟩ ↦
        gaussianGramMatrix_mulVec_injective hγ hnodes_inj (h1.trans hα.1.symm)⟩,
    existsUnique_kernelInterp_coeffs hγ hnodes_inj z_disc,
    H, inferInstance, inferInstance, inferInstance, inferInstance, hker,
    ⟨α_rkhs, ⟨hα_rkhs.1, hα_rkhs.2.1, hα_rkhs.2.2.2.2⟩, fun α' ⟨h1, h2, h3⟩ ↦
      hα_rkhs_uniq α' ⟨h1, h2, fun p ↦ kernelExpansion_eq_sum_kerFun hker nodes α' p,
        norm_sum_kerFun_gaussianKernel_sq hker nodes α', h3⟩⟩⟩

/-- Concrete non-vacuity witness for Subsection 4.1
(`Dynamics.microBenchmark_gram_posDef_and_interpolant`). -/
theorem microBenchmark_concrete_witness :
    ∃ (idx : Fin 20 → Fin 26 × Fin 26)
      (x₀ y : Fin 50 → EuclideanSpace ℝ (Fin 1)) (p₀ : ParamSpace 1),
      Function.Injective idx ∧ p₀ ∈ paperParamBox ∧
      (∀ i : Fin 50, (x₀ i).ofLp 0 ∈ Set.Icc (1 : ℝ) 2) ∧
      (RKHS.gaussianGramMatrix (1 / 100) (microParamGrid ∘ idx)).PosDef ∧
      (∃! α : Fin 20 → ℝ, RKHS.gaussianGramMatrix (1 / 100) (microParamGrid ∘ idx) *ᵥ α =
        fun n ↦ kernelMicroLoss lipschitzWith_reluActivation (by norm_num : (0 : ℝ) ≤ 10)
          (fun u ↦ ‖u‖ ^ 2) x₀ y (microParamGrid (idx n))) := by
  let idx : Fin 20 → Fin 26 × Fin 26 := fun i ↦ (⟨i.val, by omega⟩, ⟨0, by decide⟩)
  have hidx : Function.Injective idx :=
    fun _ _ h ↦ Fin.ext (congrArg (fun p : Fin 26 × Fin 26 ↦ p.1.val) h)
  let x₀ : Fin 50 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ WithLp.toLp 2 fun _ ↦ 1 + (i.val : ℝ) / 50
  let p_ctr : ParamSpace 1 := microParamGrid (⟨13, by decide⟩, ⟨13, by decide⟩)
  have hw_ctr : ContinuousOn (fun _ : ℝ ↦ paramWeight p_ctr) (Set.Icc (0 : ℝ) 10) :=
    continuousOn_const
  have hb_ctr : ContinuousOn (fun _ : ℝ ↦ paramBias p_ctr) (Set.Icc (0 : ℝ) 10) :=
    continuousOn_const
  let y : Fin 50 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (50 : ℝ)⁻¹ • ∑ i : Fin 50,
    neuralCharFlow lipschitzWith_reluActivation (by norm_num : (0 : ℝ) ≤ 10) hw_ctr hb_ctr (x₀ i) 10
  let p₀ : ParamSpace 1 := microParamGrid (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hp₀ : p₀ ∈ paperParamBox := mem_paperParamBox_microParamGrid _
  have hx₀ : ∀ i : Fin 50, (x₀ i).ofLp 0 ∈ Set.Icc (1 : ℝ) 2 := fun i ↦ by
    have hi : (i.val : ℝ) ≤ 50 := by exact_mod_cast i.isLt.le
    simp only [x₀, Set.mem_Icc]; constructor <;> linarith
  have hbench := microBenchmark_gram_posDef_and_interpolant hidx x₀ y p₀ hp₀
  obtain ⟨α, hα, _⟩ := hbench.2.2.2.2.2.2.1
  refine ⟨idx, x₀, y, p₀, hidx, hp₀, hx₀, hbench.2.2.1, α, hα.1, fun α' hα' ↦
    gaussianGramMatrix_mulVec_injective (by norm_num : (0 : ℝ) < 1 / 100)
      (injective_microParamGrid.comp hidx) (hα'.trans hα.1.symm)⟩

/-- **Subsection 4.2 mean-field kernel-learning theorem**: for `d = 1`,
`N = 20`, `γ = 10⁻²`, ReLU, `T = 1`, `L¹` loss `ℓ(u) = ‖u‖`, and any injective
`idx : Fin 20 → Fin 13 × Fin 13`, the nodes lie in `paperParamBox`, the `20 × 20` Gaussian Gram
matrix is positive definite and invertible, the mean-field observations admit unique kernel and
minimum-norm RKHS interpolants, and PGD iterates remain in `paperParamBox`. -/
theorem mesoBenchmark_gram_posDef_and_interpolant {idx : Fin 20 → Fin 13 × Fin 13}
    (hidx : Function.Injective idx) (μ₀ ν : Measure (EuclideanSpace ℝ (Fin 1)))
    (p₀ : ParamSpace 1) (hp₀ : p₀ ∈ paperParamBox) :
    let nodes : Fin 20 → ParamSpace 1 := mesoParamGrid ∘ idx
    let γ : ℝ := 1 / 100
    let z : Fin 20 → ℝ := fun n ↦
      kernelMesoLoss lipschitzWith_reluActivation (by norm_num : (0 : ℝ) ≤ 1) norm μ₀ ν (nodes n)
    (∀ n : Fin 20, nodes n ∈ paperParamBox) ∧ Function.Injective nodes ∧
      (RKHS.gaussianGramMatrix γ nodes).PosDef ∧ IsUnit (RKHS.gaussianGramMatrix γ nodes) ∧
      0 < (RKHS.gaussianGramMatrix γ nodes).det ∧ (∀ n : Fin 20, 0 ≤ z n) ∧
      (∃! α : Fin 20 → ℝ, RKHS.gaussianGramMatrix γ nodes *ᵥ α = z ∧
        (∀ n : Fin 20, kernelExpansion γ nodes α (nodes n) = z n) ∧
        (∀ p : ParamSpace 1, HasGradientAt (kernelExpansion γ nodes α)
          (kernelExpansionGrad γ nodes α p) p) ∧
        (∀ (η : ℝ) (k : ℕ), pgdIterate paperParamBox γ η nodes α p₀ k ∈ paperParamBox)) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : RKHS ℝ H (ParamSpace 1) ℝ),
        (∀ u v : ParamSpace 1, RKHS.kernel H u v 1 = RKHS.gaussianLengthScaleKernel γ u v) ∧
        ∃! α : Fin 20 → ℝ, RKHS.gaussianGramMatrix γ nodes *ᵥ α = z ∧
          (∀ n : Fin 20, (∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1) (nodes n) = z n) ∧
          ∀ f : H, (∀ n : Fin 20, f (nodes n) = z n) →
            ‖∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1‖ ≤ ‖f‖ ∧
              (‖∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1‖ = ‖f‖ ↔
                f = ∑ j : Fin 20, α j • RKHS.kerFun H (nodes j) 1)) := by
  intro nodes γ z
  have hγ : 0 < γ := by norm_num [γ]
  have hnodes_inj : Function.Injective nodes := injective_mesoParamGrid.comp hidx
  obtain ⟨α, hα, _⟩ := existsUnique_kernelInterp_coeffs hγ hnodes_inj z
  obtain ⟨_, _, _, H, _, _, _, _, hker, _, _⟩ :=
    gaussianKernel_rkhs_realization (V := ParamSpace 1) hγ
  obtain ⟨α_rkhs, hα_rkhs, hα_rkhs_uniq⟩ :=
    existsUnique_kernelInterp_rkhs_minNorm hγ hker hnodes_inj z
  exact ⟨fun n ↦ mem_paperParamBox_mesoParamGrid (idx n), hnodes_inj,
    RKHS.posDef_gaussianGramMatrix hγ hnodes_inj, RKHS.isUnit_gaussianGramMatrix hγ hnodes_inj,
    RKHS.det_gaussianGramMatrix_pos hγ hnodes_inj,
    fun n ↦ kernelMesoLoss_nonneg _ _ norm_nonneg μ₀ ν (nodes n),
    ⟨α, ⟨hα.1, hα.2, fun p ↦ hasGradientAt_kernelExpansion hγ.ne' nodes α p,
        fun η k ↦ mem_paramBox_pgdIterate paperParamBox γ η nodes α hp₀ k⟩,
      fun α' ⟨h1, _⟩ ↦
        gaussianGramMatrix_mulVec_injective hγ hnodes_inj (h1.trans hα.1.symm)⟩,
    H, inferInstance, inferInstance, inferInstance, inferInstance, hker,
    ⟨α_rkhs, ⟨hα_rkhs.1, hα_rkhs.2.1, hα_rkhs.2.2.2.2⟩, fun α' ⟨h1, h2, h3⟩ ↦
      hα_rkhs_uniq α' ⟨h1, h2, fun p ↦ kernelExpansion_eq_sum_kerFun hker nodes α' p,
        norm_sum_kerFun_gaussianKernel_sq hker nodes α', h3⟩⟩⟩

/-- Concrete non-vacuity witness for Subsection 4.2
(`Dynamics.mesoBenchmark_gram_posDef_and_interpolant`). -/
theorem mesoBenchmark_concrete_witness :
    ∃ (idx : Fin 20 → Fin 13 × Fin 13)
      (μ₀ ν : Measure (EuclideanSpace ℝ (Fin 1))) (p₀ : ParamSpace 1),
      Function.Injective idx ∧ p₀ ∈ paperParamBox ∧ IsProbabilityMeasure μ₀ ∧
      IsProbabilityMeasure ν ∧ Integrable norm μ₀ ∧ Integrable norm ν ∧
      (RKHS.gaussianGramMatrix (1 / 100) (mesoParamGrid ∘ idx)).PosDef ∧
      (∃! α : Fin 20 → ℝ, RKHS.gaussianGramMatrix (1 / 100) (mesoParamGrid ∘ idx) *ᵥ α =
        fun n ↦ kernelMesoLoss lipschitzWith_reluActivation (by norm_num : (0 : ℝ) ≤ 1)
          norm μ₀ ν (mesoParamGrid (idx n))) := by
  let idx : Fin 20 → Fin 13 × Fin 13 := fun i ↦ (⟨i.val / 13, by omega⟩, ⟨i.val % 13, by omega⟩)
  have hidx : Function.Injective idx := fun i j hij ↦ by
    have h1 := congrArg (fun p : Fin 13 × Fin 13 ↦ p.1.val) hij
    have h2 := congrArg (fun p : Fin 13 × Fin 13 ↦ p.2.val) hij
    simp only [idx] at h1 h2
    exact Fin.ext (by omega)
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    Measure.dirac (WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ))
  let p_ctr : ParamSpace 1 := mesoParamGrid (⟨6, by decide⟩, ⟨6, by decide⟩)
  have hw_ctr : ContinuousOn (fun _ : ℝ ↦ paramWeight p_ctr) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hb_ctr : ContinuousOn (fun _ : ℝ ↦ paramBias p_ctr) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    μ₀.map fun x ↦ neuralCharFlow lipschitzWith_reluActivation (by norm_num : (0 : ℝ) ≤ 1)
      hw_ctr hb_ctr x 1
  let p₀ : ParamSpace 1 := mesoParamGrid (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hp₀ : p₀ ∈ paperParamBox := mem_paperParamBox_mesoParamGrid _
  have hμ₀_int : Integrable norm μ₀ := integrable_dirac (by simp)
  have hbench := mesoBenchmark_gram_posDef_and_interpolant hidx μ₀ ν p₀ hp₀
  obtain ⟨α, hα, _⟩ := hbench.2.2.2.2.2.2.1
  refine ⟨idx, μ₀, ν, p₀, hidx, hp₀, inferInstance,
    isProbabilityMeasure_map_neuralCharFlow lipschitzWith_reluActivation
      (by norm_num : (0 : ℝ) ≤ 1) _ _ μ₀ 1,
    hμ₀_int,
    integrable_norm_map_neuralCharFlow lipschitzWith_reluActivation
      (by norm_num : (0 : ℝ) ≤ 1) _ _ hμ₀_int 1,
    hbench.2.2.1, α, hα.1, fun α' hα' ↦
      gaussianGramMatrix_mulVec_injective (by norm_num : (0 : ℝ) < 1 / 100)
        (injective_mesoParamGrid.comp hidx) (hα'.trans hα.1.symm)⟩

end Benchmarks

end Papers.arxiv_2403_08690.Dynamics

end

