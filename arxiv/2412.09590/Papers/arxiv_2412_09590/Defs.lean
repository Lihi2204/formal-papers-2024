module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TensorYoungMeasure
public import PaperLib.Analysis.CalculusOfVariations.TightYoungMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2412_09590.FractionalAlignment
public import Papers.arxiv_2412_09590.FractionalKernel
public import Papers.arxiv_2412_09590.PeriodicTorusKernel
public import Papers.arxiv_2412_09590.PressurePotential

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Core Solution Frameworks for the Euler Alignment System

This module defines the state space $U = [0, \infty) \times \mathbb{R}^d$, directional spatial
derivatives, signed Radon measure pairings on $\mathbb{T}^d$, viscous dissipative weak solutions
(Definition 2.1), binary tensor Young measures and their symmetry/consistency properties
(Definition 2.2, Remark 2.1), dissipative measure-valued solutions (Definition 2.3) together with
Remark 2.2 ($L^\infty_t L^2_x$ velocity bound), smooth solutions of the Euler alignment system, and
the relative energy functional $\mathcal{E}_{mv}$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».StateSpace`, `Papers.«arxiv-2412.09590».stateDensity`,
  `Papers.«arxiv-2412.09590».stateVel`, `Papers.«arxiv-2412.09590».energyIntegrand`.
- `Papers.«arxiv-2412.09590».torusConvDeriv`, `Papers.«arxiv-2412.09590».signedIntegral`,
  `Papers.«arxiv-2412.09590».continuityDefectPairing`,
  `Papers.«arxiv-2412.09590».momentumDefectPairing`.
- `Papers.«arxiv-2412.09590».IsC1TimeH2mSpace`,
  `Papers.«arxiv-2412.09590».IsViscousDissipativeWeakSol` (Definition 2.1).
- `Papers.«arxiv-2412.09590».binaryTensorYoungMeasure` (Definition 2.2),
  `Papers.«arxiv-2412.09590».binaryTensorYoungMeasure_symmetry`,
  `Papers.«arxiv-2412.09590».binaryTensorYoungMeasure_consistency` (Remark 2.1).
- `Papers.«arxiv-2412.09590».IsWeakDissipativeMeasureValuedSol`,
  `Papers.«arxiv-2412.09590».IsDissipativeMeasureValuedSol` (Definition 2.3),
  `Papers.«arxiv-2412.09590».IsDissipativeMeasureValuedSol.vel_sq_bdd` (Remark 2.2),
  `Papers.«arxiv-2412.09590».IsDissipativeMeasureValuedSol.support_binaryTensor_subset`.
- `Papers.«arxiv-2412.09590».IsSmoothEulerAlignmentSol`,
  `Papers.«arxiv-2412.09590».relativeEnergyIntegrand`,
  `Papers.«arxiv-2412.09590».relativeEnergy`.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`, `\label{def1}`, `\label{remark1}`, `\label{DD1}`,
  `\eqref{L^2 boundedness}`, `\label{second result}`) and Section 4 (relative energy functional).
  See `README.md` (`## Formalization Notes`, Notes 2 and 5) for the `torusMean` normalization and
  `IsSmoothEulerAlignmentSol` regularity details.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty

/-! ### 1. State space $U = [0, \infty) \times \mathbb{R}^d$ and Young-measure moments -/

/-- Phase state space $U = [0, \infty) \times \mathbb{R}^d$ for density–velocity pairs
$(s, \mathbf{v})$. -/
abbrev StateSpace (d : ℕ) : Type := ℝ≥0 × EuclideanSpace ℝ (Fin d)

/-- Density coordinate $s \in [0, \infty)$ of a state $(s, \mathbf{v}) \in U$. -/
def stateDensity {d : ℕ} (z : StateSpace d) : ℝ := (z.1 : ℝ)

lemma stateDensity_def {d : ℕ} (z : StateSpace d) : stateDensity z = (z.1 : ℝ) := by rfl

@[simp] lemma stateDensity_mk {d : ℕ} (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin d)) :
    stateDensity (s, v) = (s : ℝ) := by rfl

lemma stateDensity_nonneg {d : ℕ} (z : StateSpace d) : 0 ≤ stateDensity z := z.1.coe_nonneg

lemma continuous_stateDensity (d : ℕ) : Continuous (@stateDensity d) :=
  NNReal.continuous_coe.comp continuous_fst

/-- Velocity coordinate $\mathbf{v} \in \mathbb{R}^d$ of a state $(s, \mathbf{v}) \in U$. -/
def stateVel {d : ℕ} (z : StateSpace d) : EuclideanSpace ℝ (Fin d) := z.2

lemma stateVel_def {d : ℕ} (z : StateSpace d) : stateVel z = z.2 := by rfl

@[simp] lemma stateVel_mk {d : ℕ} (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin d)) :
    stateVel (s, v) = v := by rfl

lemma continuous_stateVel (d : ℕ) : Continuous (@stateVel d) := continuous_snd

/-- Constructor embedding $(s, \mathbf{v}) \in \mathbb{R} \times \mathbb{R}^d$ into $U$ via
`Real.toNNReal`. -/
noncomputable def mkState {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) : StateSpace d :=
  (Real.toNNReal s, v)

lemma mkState_def {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mkState s v = (Real.toNNReal s, v) := by rfl

@[simp] lemma stateVel_mkState {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    stateVel (mkState s v) = v := by rfl

lemma stateDensity_mkState_of_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (v : EuclideanSpace ℝ (Fin d)) : stateDensity (mkState s v) = s := by
  simp [mkState_def, stateDensity_def, Real.coe_toNNReal s hs]

lemma continuous_mkState (d : ℕ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ mkState p.1 p.2) :=
  (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd

/-- Total mechanical energy integrand $\frac{1}{2} s |\mathbf{v}|^2 + P(s)$ on $U$. -/
noncomputable def energyIntegrand {d : ℕ} (γ : ℝ) (z : StateSpace d) : ℝ :=
  (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 + pressurePotential γ (stateDensity z)

lemma energyIntegrand_def {d : ℕ} (γ : ℝ) (z : StateSpace d) :
    energyIntegrand γ z =
      (1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2 + pressurePotential γ (stateDensity z) := by
  rfl

lemma energyIntegrand_nonneg {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (z : StateSpace d) :
    0 ≤ energyIntegrand γ z :=
  add_nonneg (mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z)) (sq_nonneg _))
    (pressurePotential_nonneg hγ _)

lemma continuous_energyIntegrand {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (@energyIntegrand d γ) :=
  ((continuous_const.mul (continuous_stateDensity d)).mul
    ((continuous_stateVel d).norm.pow 2)).add
    ((continuous_pressurePotential hγ).comp (continuous_stateDensity d))

/-- Vector-valued Young-measure pairing $\langle \mu; f \rangle = \int_U f(z)\,d\mu(z)$. -/
noncomputable def youngVecPairing {d : ℕ} (μ : Measure (StateSpace d))
    (f : StateSpace d → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, f z ∂μ

lemma youngVecPairing_def {d : ℕ} (μ : Measure (StateSpace d))
    (f : StateSpace d → EuclideanSpace ℝ (Fin d)) :
    youngVecPairing μ f = ∫ z, f z ∂μ := by rfl

@[simp] lemma youngVecPairing_dirac {d : ℕ} (z₀ : StateSpace d)
    (f : StateSpace d → EuclideanSpace ℝ (Fin d)) :
    youngVecPairing (Measure.dirac z₀) f = f z₀ := by
  rw [youngVecPairing_def, integral_dirac]

theorem inner_youngVecPairing {d : ℕ} {μ : Measure (StateSpace d)}
    {f : StateSpace d → EuclideanSpace ℝ (Fin d)} (hf : Integrable f μ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪youngVecPairing μ f, w⟫ = youngPairing μ (fun z ↦ ⟪f z, w⟫) := by
  rw [youngVecPairing_def, youngPairing_apply]
  have h := ((innerSL ℝ w).integral_comp_comm hf).symm
  simpa only [innerSL_apply_apply, real_inner_comm (x := w)] using h

/-- Macroscopic density $\langle \mu; s \rangle$. -/
noncomputable def youngDensity {d : ℕ} (μ : Measure (StateSpace d)) : ℝ :=
  youngPairing μ stateDensity

lemma youngDensity_def {d : ℕ} (μ : Measure (StateSpace d)) :
    youngDensity μ = youngPairing μ stateDensity := by rfl

@[simp] lemma youngDensity_dirac {d : ℕ} (z₀ : StateSpace d) :
    youngDensity (Measure.dirac z₀) = stateDensity z₀ := by
  rw [youngDensity_def, youngPairing_dirac]

/-- Macroscopic momentum $\langle \mu; s \mathbf{v} \rangle$. -/
noncomputable def youngMomentum {d : ℕ} (μ : Measure (StateSpace d)) :
    EuclideanSpace ℝ (Fin d) :=
  youngVecPairing μ (fun z ↦ stateDensity z • stateVel z)

lemma youngMomentum_def {d : ℕ} (μ : Measure (StateSpace d)) :
    youngMomentum μ = youngVecPairing μ (fun z ↦ stateDensity z • stateVel z) := by rfl

@[simp] lemma youngMomentum_dirac {d : ℕ} (z₀ : StateSpace d) :
    youngMomentum (Measure.dirac z₀) = stateDensity z₀ • stateVel z₀ := by
  rw [youngMomentum_def, youngVecPairing_dirac]

/-- Macroscopic mean velocity $\langle \mu; \mathbf{v} \rangle$. -/
noncomputable def youngMeanVel {d : ℕ} (μ : Measure (StateSpace d)) :
    EuclideanSpace ℝ (Fin d) :=
  youngVecPairing μ stateVel

lemma youngMeanVel_def {d : ℕ} (μ : Measure (StateSpace d)) :
    youngMeanVel μ = youngVecPairing μ stateVel := by rfl

@[simp] lemma youngMeanVel_dirac {d : ℕ} (z₀ : StateSpace d) :
    youngMeanVel (Measure.dirac z₀) = stateVel z₀ := by
  rw [youngMeanVel_def, youngVecPairing_dirac]

/-! ### 2. Spatial directional derivative and signed Radon measure pairings -/

/-- Directional derivative $(\mathbf{v} \cdot \nabla)\varphi(x) =
\sum_{j=1}^d v_j \partial_{x_j} \varphi(x)$ of a vector field on $\mathbb{T}^d$. -/
noncomputable def torusConvDeriv {d : ℕ} (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, v j • torusPartDeriv j φ x

lemma torusConvDeriv_def {d : ℕ} (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (v : EuclideanSpace ℝ (Fin d)) :
    torusConvDeriv φ x v = ∑ j : Fin d, v j • torusPartDeriv j φ x := by rfl

@[simp] lemma torusConvDeriv_zero {d : ℕ} (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) : torusConvDeriv φ x 0 = 0 := by
  simp [torusConvDeriv_def]

lemma torusConvDeriv_add {d : ℕ} (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (v w : EuclideanSpace ℝ (Fin d)) :
    torusConvDeriv φ x (v + w) = torusConvDeriv φ x v + torusConvDeriv φ x w := by
  simp only [torusConvDeriv_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

lemma torusConvDeriv_sub {d : ℕ} (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (v w : EuclideanSpace ℝ (Fin d)) :
    torusConvDeriv φ x (v - w) = torusConvDeriv φ x v - torusConvDeriv φ x w := by
  simp only [torusConvDeriv_def, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma torusConvDeriv_smul {d : ℕ} (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    torusConvDeriv φ x (c • v) = c • torusConvDeriv φ x v := by
  simp only [torusConvDeriv_def, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Bound $\|(\mathbf{v}\cdot\nabla)\varphi(x)\| \le \|\varphi\|_{C^1} \|\mathbf{v}\|$. -/
theorem norm_torusConvDeriv_le {d : ℕ} {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsC1Torus φ) (x : PeriodicTorus d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖torusConvDeriv φ x v‖ ≤ torusC1Norm φ * ‖v‖ := by
  rw [torusConvDeriv_def]
  calc ‖∑ j : Fin d, v j • torusPartDeriv j φ x‖
      ≤ ∑ j : Fin d, ‖v j • torusPartDeriv j φ x‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ‖v‖ * ‖torusPartDeriv j φ x‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖torusPartDeriv j φ x‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ torusC1Norm φ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sum_norm_torusPartDeriv_le_torusC1Norm hφ x) (norm_nonneg v)

/-- Identity $\langle (\mathbf{v} \cdot \nabla)\mathbf{U}(x), \mathbf{U}(x) \rangle =
\langle \mathbf{v}, \nabla(\frac{1}{2}|\mathbf{U}|^2)(x) \rangle$. -/
theorem inner_torusConvDeriv_self {d : ℕ} {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hU : IsC1Torus U) (x : PeriodicTorus d) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪torusConvDeriv U x v, U x⟫ = ⟪v, torusGrad (fun y ↦ (1 / 2 : ℝ) * ‖U y‖ ^ 2) x⟫ := by
  rw [torusConvDeriv_def, sum_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, star_trivial, torusGrad_norm_sq_half hU x j, real_inner_comm, mul_comm]

/-- Integral of a real function against a signed Radon measure via its Jordan decomposition. -/
noncomputable def signedIntegral {d : ℕ} (μ : SignedMeasure (PeriodicTorus d))
    (f : PeriodicTorus d → ℝ) : ℝ :=
  (∫ x, f x ∂μ.toJordanDecomposition.posPart) - (∫ x, f x ∂μ.toJordanDecomposition.negPart)

lemma signedIntegral_def {d : ℕ} (μ : SignedMeasure (PeriodicTorus d)) (f : PeriodicTorus d → ℝ) :
    signedIntegral μ f =
      (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
        (∫ x, f x ∂μ.toJordanDecomposition.negPart) := by rfl

@[simp] lemma signedIntegral_zero {d : ℕ} (f : PeriodicTorus d → ℝ) :
    signedIntegral (0 : SignedMeasure (PeriodicTorus d)) f = 0 := by
  rw [signedIntegral_def, SignedMeasure.toJordanDecomposition_zero]; simp

lemma signedIntegral_add_fun {d : ℕ} (μ : SignedMeasure (PeriodicTorus d))
    {f g : PeriodicTorus d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    signedIntegral μ (fun x ↦ f x + g x) = signedIntegral μ f + signedIntegral μ g := by
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def,
    integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  ring

lemma signedIntegral_sub_fun {d : ℕ} (μ : SignedMeasure (PeriodicTorus d))
    {f g : PeriodicTorus d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    signedIntegral μ (fun x ↦ f x - g x) = signedIntegral μ f - signedIntegral μ g := by
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def,
    integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  ring

lemma signedIntegral_const_mul {d : ℕ} (μ : SignedMeasure (PeriodicTorus d)) (c : ℝ)
    (f : PeriodicTorus d → ℝ) :
    signedIntegral μ (fun x ↦ c * f x) = c * signedIntegral μ f := by
  rw [signedIntegral_def, signedIntegral_def, integral_const_mul, integral_const_mul]; ring

/-- Representation of `signedIntegral (μ₁.toSignedMeasure - μ₂.toSignedMeasure) f` as the
difference of Lebesgue integrals against finite positive measures `μ₁` and `μ₂`. -/
theorem signedIntegral_sub_toSignedMeasure {d : ℕ}
    (μ₁ μ₂ : Measure (PeriodicTorus d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : PeriodicTorus d → ℝ} (hf : Continuous f) :
    signedIntegral (μ₁.toSignedMeasure - μ₂.toSignedMeasure) f =
      (∫ x, f x ∂μ₁) - (∫ x, f x ∂μ₂) := by
  set s := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  have := s.toJordanDecomposition.posPart_finite
  have := s.toJordanDecomposition.negPart_finite
  have heq_m : s.toJordanDecomposition.posPart + μ₂ = s.toJordanDecomposition.negPart + μ₁ := by
    ext A hA
    have hs1 : s A = (s.toJordanDecomposition.posPart A).toReal -
        (s.toJordanDecomposition.negPart A).toReal := by
      have := congrArg (fun ν : SignedMeasure (PeriodicTorus d) ↦ ν A)
        s.toSignedMeasure_toJordanDecomposition.symm
      simpa [JordanDecomposition.toSignedMeasure, hA, Measure.real] using this
    have hs2 : s A = (μ₁ A).toReal - (μ₂ A).toReal := by
      simp [s, Measure.toSignedMeasure_apply, hA, Measure.real]
    have hreal : (s.toJordanDecomposition.posPart A).toReal + (μ₂ A).toReal =
        (s.toJordanDecomposition.negPart A).toReal + (μ₁ A).toReal := by linarith
    have h1 : (s.toJordanDecomposition.posPart + μ₂) A ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have h2 : (s.toJordanDecomposition.negPart + μ₁) A ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    rw [← ENNReal.toReal_eq_toReal_iff' h1 h2]
    simp only [FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hreal
  have hint : ∀ (ν : Measure (PeriodicTorus d)) [IsFiniteMeasure ν], Integrable f ν :=
    fun ν _ ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum := congrArg (fun ν : Measure (PeriodicTorus d) ↦ ∫ x, f x ∂ν) heq_m
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at hsum
  rw [signedIntegral_def]; linarith

/-- Total-variation bound on `signedIntegral`. -/
theorem abs_signedIntegral_le {d : ℕ} (μ : SignedMeasure (PeriodicTorus d))
    {f : PeriodicTorus d → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |signedIntegral μ f| ≤ M * μ.totalVariation.real univ := by
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  have h1 : |∫ x, f x ∂μ.toJordanDecomposition.posPart| ≤
      M * μ.toJordanDecomposition.posPart.real univ := by
    calc |∫ x, f x ∂μ.toJordanDecomposition.posPart|
        ≤ ∫ x, |f x| ∂μ.toJordanDecomposition.posPart := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μ.toJordanDecomposition.posPart) f
      _ ≤ ∫ _x, M ∂μ.toJordanDecomposition.posPart :=
          integral_mono
            (hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const M) hM
      _ = M * μ.toJordanDecomposition.posPart.real univ := by simp [mul_comm]
  have h2 : |∫ x, f x ∂μ.toJordanDecomposition.negPart| ≤
      M * μ.toJordanDecomposition.negPart.real univ := by
    calc |∫ x, f x ∂μ.toJordanDecomposition.negPart|
        ≤ ∫ x, |f x| ∂μ.toJordanDecomposition.negPart := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μ.toJordanDecomposition.negPart) f
      _ ≤ ∫ _x, M ∂μ.toJordanDecomposition.negPart :=
          integral_mono
            (hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const M) hM
      _ = M * μ.toJordanDecomposition.negPart.real univ := by simp [mul_comm]
  have htv : μ.totalVariation.real univ =
      μ.toJordanDecomposition.posPart.real univ + μ.toJordanDecomposition.negPart.real univ := by
    rw [SignedMeasure.totalVariation, Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.real, Measure.real]
  rw [signedIntegral_def, htv, mul_add]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Continuity defect pairing $\langle r^C; \nabla\psi \rangle =
\sum_{j=1}^d \int_{\mathbb{T}^d} \partial_{x_j} \psi\, d r^C_j$. -/
noncomputable def continuityDefectPairing {d : ℕ}
    (rC : Fin d → SignedMeasure (PeriodicTorus d)) (ψ : PeriodicTorus d → ℝ) : ℝ :=
  ∑ j : Fin d, signedIntegral (rC j) (torusPartDeriv j ψ)

lemma continuityDefectPairing_def {d : ℕ}
    (rC : Fin d → SignedMeasure (PeriodicTorus d)) (ψ : PeriodicTorus d → ℝ) :
    continuityDefectPairing rC ψ = ∑ j : Fin d, signedIntegral (rC j) (torusPartDeriv j ψ) := by rfl

@[simp] lemma continuityDefectPairing_zero {d : ℕ} (ψ : PeriodicTorus d → ℝ) :
    continuityDefectPairing (0 : Fin d → SignedMeasure (PeriodicTorus d)) ψ = 0 := by
  simp [continuityDefectPairing_def]

lemma continuityDefectPairing_sub {d : ℕ}
    (rC : Fin d → SignedMeasure (PeriodicTorus d)) {ψ₁ ψ₂ : PeriodicTorus d → ℝ}
    (h₁ : IsC1Torus ψ₁) (h₂ : IsC1Torus ψ₂) :
    continuityDefectPairing rC (fun x ↦ ψ₁ x - ψ₂ x) =
      continuityDefectPairing rC ψ₁ - continuityDefectPairing rC ψ₂ := by
  simp only [continuityDefectPairing_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : torusPartDeriv j (fun x ↦ ψ₁ x - ψ₂ x) =
      fun x ↦ torusPartDeriv j ψ₁ x - torusPartDeriv j ψ₂ x := by
    ext x
    have hd1 := (h₁.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt
    have hd2 := (h₂.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt
    have hd := hd1.sub hd2
    have hlift : torusLift (fun x ↦ ψ₁ x - ψ₂ x) = torusLift ψ₁ - torusLift ψ₂ := by
      ext y; simp [torusLift_apply]
    rw [torusPartDeriv_def, hlift, hd.fderiv]; simp [torusPartDeriv_def]
  rw [hsub]
  exact signedIntegral_sub_fun (rC j) (h₁.continuous_torusPartDeriv j)
    (h₂.continuous_torusPartDeriv j)

/-- Momentum defect pairing $\langle r^M; \nabla\varphi \rangle =
\sum_{i,j=1}^d \int_{\mathbb{T}^d} \partial_{x_j}\varphi_i\, d r^M_{i,j}$. -/
noncomputable def momentumDefectPairing {d : ℕ}
    (rM : Fin d → Fin d → SignedMeasure (PeriodicTorus d))
    (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, signedIntegral (rM i j) (fun x ↦ torusPartDeriv j φ x i)

lemma momentumDefectPairing_def {d : ℕ}
    (rM : Fin d → Fin d → SignedMeasure (PeriodicTorus d))
    (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) :
    momentumDefectPairing rM φ =
      ∑ i : Fin d, ∑ j : Fin d, signedIntegral (rM i j) (fun x ↦ torusPartDeriv j φ x i) := by rfl

@[simp] lemma momentumDefectPairing_zero {d : ℕ}
    (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) :
    momentumDefectPairing (0 : Fin d → Fin d → SignedMeasure (PeriodicTorus d)) φ = 0 := by
  simp [momentumDefectPairing_def]

/-! ### 3. Definition 2.1: Viscous dissipative weak solution to the regularized system -/

/-- Test-function regularity class $C^1([0, T]; H^{2m}(\mathbb{T}^d; \mathbb{R}^d))$ for the
regularized momentum equation `\eqref{viscous momentum equation}`. -/
def IsC1TimeH2mSpace {d : ℕ} (T : ℝ) (m : ℕ)
    (φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsC1SpaceTime T φ ∧
  (∀ t ∈ Icc 0 T, MemTorusH2m m (φ t)) ∧
  AEStronglyMeasurable (uncurry fun t x ↦ weakIteratedLaplacian m (φ t) x)
    (volume.restrict (Ioo 0 T ×ˢ univ)) ∧
  ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m (φ t) x‖ ^ 2 ≤ M

lemma isC1TimeH2mSpace_iff {d : ℕ} {T : ℝ} {m : ℕ}
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} :
    IsC1TimeH2mSpace T m φ ↔
      IsC1SpaceTime T φ ∧
      (∀ t ∈ Icc 0 T, MemTorusH2m m (φ t)) ∧
      AEStronglyMeasurable (uncurry fun t x ↦ weakIteratedLaplacian m (φ t) x)
        (volume.restrict (Ioo 0 T ×ˢ univ)) ∧
      ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m (φ t) x‖ ^ 2 ≤ M :=
  Iff.rfl

/-- **Definition 2.1** (`\label{dissipative weak solution}`): Viscous dissipative weak solution
$(\varrho_\varepsilon, \mathbf{u}_\varepsilon)$ to the regularized Euler alignment system
`\eqref{NS1}` with hyperviscosity $-\varepsilon \Delta^{2m} \mathbf{u}_\varepsilon$ on
$[0, T] \times \mathbb{T}^d$. -/
structure IsViscousDissipativeWeakSol {d : ℕ} (T lam γ ε : ℝ) (m : ℕ)
    (ρ₀ε : PeriodicTorus d → ℝ) (u₀ε : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ → PeriodicTorus d → ℝ)
    (u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Joint space-time measurability of the density $\varrho_\varepsilon$. -/
  ρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- Joint space-time measurability of the velocity $\mathbf{u}_\varepsilon$. -/
  u_meas : AEStronglyMeasurable (uncurry u) (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- Nonnegativity of $\varrho_\varepsilon$ on $[0, T] \times \mathbb{T}^d$. -/
  ρ_nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ ρ t x
  /-- Nonnegativity of initial density $\varrho_{0,\varepsilon}$. -/
  ρ₀ε_nonneg : ∀ x, 0 ≤ ρ₀ε x
  /-- Finite initial energy of $(\varrho_{0,\varepsilon}, \mathbf{u}_{0,\varepsilon})$. -/
  init_energy_integrable :
    Integrable (fun x : PeriodicTorus d ↦
      (1 / 2 : ℝ) * ρ₀ε x * ‖u₀ε x‖ ^ 2 + pressurePotential γ (ρ₀ε x)) volume
  /-- Uniform $L^\infty([0, T]; L^\gamma(\mathbb{T}^d))$ density bound. -/
  ρ_bdd : ∃ M ≥ 0, ∀ t ∈ Icc 0 T,
    Integrable (fun x : PeriodicTorus d ↦ |ρ t x| ^ γ) volume ∧
    ∫ x : PeriodicTorus d, |ρ t x| ^ γ ≤ M
  /-- Spatial $H^{2m}(\mathbb{T}^d)$ regularity of $\mathbf{u}_\varepsilon(t)$ for a.e. $t$. -/
  u_h2m : ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemTorusH2m m (u t)
  /-- Joint space-time measurability of $\Delta^m \mathbf{u}_\varepsilon$. -/
  lap_meas : AEStronglyMeasurable (uncurry fun t x ↦ weakIteratedLaplacian m (u t) x)
    (volume.restrict (Ioo 0 T ×ˢ univ))
  /-- Space-time $L^2$ integrability of $\Delta^m \mathbf{u}_\varepsilon$. -/
  lap_L2 : IntegrableOn (uncurry fun t x ↦ ‖weakIteratedLaplacian m (u t) x‖ ^ 2)
    (Ioo 0 T ×ˢ univ) volume
  /-- Space-time integrability of the nonlocal alignment dissipation density. -/
  nonlocal_diss_integrable :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      ρ t p.1 * ρ t p.2 * ‖u t p.1 - u t p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2))
      (Ioo 0 T ×ˢ univ) volume
  /-- Spatial energy integrability for a.e. $\tau \in (0, T)$. -/
  energy_integrable : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
    Integrable (fun x : PeriodicTorus d ↦
      (1 / 2 : ℝ) * ρ τ x * ‖u τ x‖ ^ 2 + pressurePotential γ (ρ τ x)) volume
  /-- Equation of continuity (`\eqref{viscouse continuity equation}`). -/
  continuity_eq : ∀ (ψ : ℝ → PeriodicTorus d → ℝ), IsC1SpaceTime T ψ → ∀ τ ∈ Icc 0 T,
    (∫ x : PeriodicTorus d, ρ τ x * ψ τ x) - (∫ x : PeriodicTorus d, ρ₀ε x * ψ 0 x) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (ρ t x * spaceTimeDt T ψ t x + ρ t x * ⟪u t x, torusGrad (ψ t) x⟫)
  /-- Momentum equation (`\eqref{viscous momentum equation}`). -/
  momentum_eq : ∀ (φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
    IsC1TimeH2mSpace T m φ → ∀ τ ∈ Icc 0 T,
    (∫ x : PeriodicTorus d, ρ τ x * ⟪u τ x, φ τ x⟫) -
      (∫ x : PeriodicTorus d, ρ₀ε x * ⟪u₀ε x, φ 0 x⟫) +
      ε * ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        ⟪weakIteratedLaplacian m (u t) x, weakIteratedLaplacian m (φ t) x⟫ =
    (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
      (ρ t x * ⟪u t x, spaceTimeDt T φ t x⟫ +
        ρ t x * ⟪torusConvDeriv (φ t) x (u t x), u t x⟫ +
        pressure γ (ρ t x) * torusDiv (φ t) x)) -
    (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
      ρ t p.1 * ρ t p.2 * ⟪u t p.1 - u t p.2, φ t p.1 - φ t p.2⟫ *
        periodicFracKernel lam (p.1 - p.2)
  /-- Energy inequality (`\eqref{viscouse energy inequality}`). -/
  energy_ineq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
    (∫ x : PeriodicTorus d, ((1 / 2 : ℝ) * ρ τ x * ‖u τ x‖ ^ 2 + pressurePotential γ (ρ τ x))) +
      ε * (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m (u t) x‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ t p.1 * ρ t p.2 * ‖u t p.1 - u t p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) ≤
    ∫ x : PeriodicTorus d, ((1 / 2 : ℝ) * ρ₀ε x * ‖u₀ε x‖ ^ 2 + pressurePotential γ (ρ₀ε x))

/-! ### 4. Definition 2.2 and Remark 2.1: Binary tensor Young measure -/

/-- **Definition 2.2** (`\label{def1}`): Binary tensor Young measure
$\nu^2_{t, x, y} = \nu_{t, x} \otimes \nu_{t, y}$ on $U \times U$. -/
noncomputable def binaryTensorYoungMeasure {d : ℕ}
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) :
    ℝ × PeriodicTorus d × PeriodicTorus d → Measure (StateSpace d × StateSpace d) :=
  fiberBinaryTensorMeasure ν

lemma binaryTensorYoungMeasure_def {d : ℕ}
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) :
    binaryTensorYoungMeasure ν = fiberBinaryTensorMeasure ν := by rfl

@[simp] lemma binaryTensorYoungMeasure_apply {d : ℕ}
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (t : ℝ) (x y : PeriodicTorus d) :
    binaryTensorYoungMeasure ν (t, x, y) = (ν (t, x)).prod (ν (t, y)) := by
  rw [binaryTensorYoungMeasure_def, fiberBinaryTensorMeasure_apply]

/-- **Remark 2.1 (1)** (`\label{remark1}`, Symmetry): For every $f \in C_0(U^2)$,
$\langle \nu^2_{t, x, y}; f(z_1, z_2) \rangle = \langle \nu^2_{t, y, x}; f(z_2, z_1) \rangle$. -/
theorem binaryTensorYoungMeasure_symmetry {d : ℕ}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν)
    (f : C₀(StateSpace d × StateSpace d, ℝ)) (t : ℝ) (x y : PeriodicTorus d) :
    youngPairing (binaryTensorYoungMeasure ν (t, x, y)) f =
      youngPairing (binaryTensorYoungMeasure ν (t, y, x)) (fun w ↦ f (w.2, w.1)) := by
  simpa [binaryTensorYoungMeasure_def, Prod.swap] using
    youngPairing_fiberBinaryTensorMeasure_swap hν t x y (f : StateSpace d × StateSpace d → ℝ)

/-- **Remark 2.1 (2)** (`\label{remark1}`, Consistency): For every $g \in C_0(U)$,
$\langle \nu^2_{t, x, y}; (z_1, z_2) \mapsto g(z_1) \rangle = \langle \nu_{t, x}; g \rangle$. -/
theorem binaryTensorYoungMeasure_consistency {d : ℕ}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν)
    (g : C₀(StateSpace d, ℝ)) (t : ℝ) (x y : PeriodicTorus d) :
    youngPairing (binaryTensorYoungMeasure ν (t, x, y)) (fun w ↦ g w.1) =
      youngPairing (ν (t, x)) g := by
  simpa [binaryTensorYoungMeasure_def] using
    youngPairing_fiberBinaryTensorMeasure_fst hν t x y (g : StateSpace d → ℝ)

/-! ### 5. Definition 2.3 and Remark 2.2: Dissipative measure-valued solution -/

/-- Core energy-only dissipative measure-valued solution structure (Definition 2.3 without the
compatibility condition and uniform lower density support, used in Remark 3.1). -/
structure IsWeakDissipativeMeasureValuedSol {d : ℕ} (T lam γ : ℝ)
    (ν₀ : PeriodicTorus d → Measure (StateSpace d))
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (D : ℝ → ℝ) : Prop where
  /-- Space-time Young measure $\nu : [0, T] \times \mathbb{T}^d \to \mathcal{P}(U)$. -/
  young_ν : IsYoungMeasure ν
  /-- Initial Young measure $\nu_0 : \mathbb{T}^d \to \mathcal{P}(U)$. -/
  young_ν₀ : IsYoungMeasure ν₀
  /-- Initial energy integrability. -/
  init_energy_integrable :
    (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν₀ x)) ∧
    Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν₀ x) (energyIntegrand γ)) volume
  /-- Uniform $L^\infty$-boundedness (`\eqref{boundedness}`). -/
  energy_bdd : ∃ M ≥ 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    (∀ᵐ x ∂volume, Integrable
      (fun z : StateSpace d ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
      (ν (t, x))) ∧
    Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x))
      (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) volume ∧
    ∫ x : PeriodicTorus d, youngPairing (ν (t, x))
      (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) ≤ M
  /-- Measurability of the dissipation defect $\mathcal{D}$. -/
  D_meas : AEStronglyMeasurable D (volume.restrict (Ioo 0 T))
  /-- Nonnegativity $\mathcal{D} \ge 0$ a.e. on $(0, T)$. -/
  D_nonneg : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), 0 ≤ D τ
  /-- $L^\infty(0, T)$ bound on $\mathcal{D}$. -/
  D_bdd : ∃ M ≥ 0, ∀ᵐ τ ∂volume.restrict (Ioo 0 T), D τ ≤ M
  /-- Equation of continuity with defect measure $r^C$ (`\eqref{dmvB1}`). -/
  continuity_defect :
    ∃ (rC : ℝ → Fin d → SignedMeasure (PeriodicTorus d)) (χ : ℝ → ℝ),
      IntegrableOn χ (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ χ t) ∧
      ∀ (ψ : ℝ → PeriodicTorus d → ℝ), IsC1SpaceTime T ψ →
        IntegrableOn (fun t ↦ continuityDefectPairing (rC t) (ψ t)) (Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          |continuityDefectPairing (rC t) (ψ t)| ≤ χ t * D t * torusC1Norm (ψ t)) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
          (∫ x : PeriodicTorus d, youngDensity (ν (τ, x)) * ψ τ x) -
            (∫ x : PeriodicTorus d, youngDensity (ν₀ x) * ψ 0 x) =
          (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
            (youngDensity (ν (t, x)) * spaceTimeDt T ψ t x +
              ⟪youngMomentum (ν (t, x)), torusGrad (ψ t) x⟫)) +
          ∫ t in Ioo 0 τ, continuityDefectPairing (rC t) (ψ t))
  /-- Momentum equation with defect measure $r^M$ (`\eqref{dmvB2}`). -/
  momentum_defect :
    ∃ (rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)) (ξ : ℝ → ℝ),
      IntegrableOn ξ (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ ξ t) ∧
      ∀ (φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)), IsC1SpaceTime T φ →
        IntegrableOn (fun t ↦ momentumDefectPairing (rM t) (φ t)) (Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          |momentumDefectPairing (rM t) (φ t)| ≤ ξ t * D t * torusC1Norm (φ t)) ∧
        (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
          (∫ x : PeriodicTorus d, ⟪youngMomentum (ν (τ, x)), φ τ x⟫) -
            (∫ x : PeriodicTorus d, ⟪youngMomentum (ν₀ x), φ 0 x⟫) =
          (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
            (⟪youngMomentum (ν (t, x)), spaceTimeDt T φ t x⟫ +
              youngPairing (ν (t, x))
                (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ t) x (stateVel z), stateVel z⟫) +
              youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ t) x)) -
          (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
            youngPairing (binaryTensorYoungMeasure ν (t, p))
              (fun w ↦ stateDensity w.1 * stateDensity w.2 *
                ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
              periodicFracKernel lam (p.1 - p.2)) +
          ∫ t in Ioo 0 τ, momentumDefectPairing (rM t) (φ t))
  /-- Space-time integrability of the nonnegative nonlocal alignment dissipation. -/
  nonlocal_diss_integrable :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume
  /-- Energy inequality (`\eqref{dmvEI}`). -/
  energy_ineq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
    (∫ x : PeriodicTorus d, youngPairing (ν (τ, x)) (energyIntegrand γ)) +
      (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) +
      D τ ≤
    ∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ)

/-- **Definition 2.3** (`\label{DD1}`): Dissipative measure-valued solution $[\nu, \mathcal{D}]$
of the Euler alignment system `\eqref{NS}` on $(0, T) \times \mathbb{T}^d$ with initial data
$\nu_0$ (using the volume-normalized torus mean `torusMean` in the compatibility condition). -/
structure IsDissipativeMeasureValuedSol {d : ℕ} (T lam γ : ℝ)
    (ν₀ : PeriodicTorus d → Measure (StateSpace d))
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (D : ℝ → ℝ) : Prop
    extends IsWeakDissipativeMeasureValuedSol T lam γ ν₀ ν D where
  /-- Compatibility condition (`\eqref{compatibility second}`, normalized torus mean). -/
  compatibility : ∃ C_lam > 0, ∀ (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
    IsC1SpaceTime T U → ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        youngPairing (ν (t, x)) (fun z ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
            (U t x - torusMean (U t))‖ ^ 2)) ≤
      C_lam * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) +
      C_lam * D τ
  /-- Uniform lower density support bound (`\eqref{supp2}`). -/
  support_lower : ∃ c_ρ > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume,
    Measure.support (ν (t, x)) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z}

/-- Binary tensor support inclusion (`\eqref{supp1}`) deduced from `\eqref{supp2}` via
`MeasureTheory.support_fiberBinaryTensorMeasure_subset`. -/
theorem IsDissipativeMeasureValuedSol.support_binaryTensor_subset {d : ℕ} {T lam γ : ℝ}
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D) :
    ∃ c_ρ > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      Measure.support (binaryTensorYoungMeasure ν (t, p)) ⊆
        {w : StateSpace d × StateSpace d | c_ρ ≤ stateDensity w.1 ∧ c_ρ ≤ stateDensity w.2} := by
  obtain ⟨c_ρ, hc_pos, hsupp⟩ := hsol.support_lower
  refine ⟨c_ρ, hc_pos, ?_⟩
  filter_upwards [hsupp] with t ht
  have h1 : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      Measure.support (ν (t, p.1)) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z} :=
    Measure.quasiMeasurePreserving_fst.ae ht
  have h2 : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      Measure.support (ν (t, p.2)) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z} :=
    Measure.quasiMeasurePreserving_snd.ae ht
  filter_upwards [h1, h2] with p hp1 hp2
  rw [binaryTensorYoungMeasure_def]
  exact (support_fiberBinaryTensorMeasure_subset hsol.young_ν hp1 hp2).trans fun _ hw ↦ hw

/-- **Remark 2.2** (`\eqref{L^2 boundedness}`): The energy bound `\eqref{boundedness}` and the
uniform lower density support bound `\eqref{supp2}` imply
$\mathrm{ess\,sup}_{t \in (0, T)} \int_{\mathbb{T}^d}
  \langle \nu_{t,x}; |\mathbf{v}|^2 \rangle\,dx < \infty$. -/
theorem IsDissipativeMeasureValuedSol.vel_sq_bdd {d : ℕ} {T lam γ : ℝ}
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D) :
    ∃ M ≥ 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂volume, Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν (t, x))) ∧
      Integrable (fun x : PeriodicTorus d ↦
        youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) volume ∧
      ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) ≤ M := by
  obtain ⟨M, hM0, hbdd⟩ := hsol.energy_bdd
  obtain ⟨c_ρ, hc_pos, hsupp⟩ := hsol.support_lower
  refine ⟨M / c_ρ, div_nonneg hM0 hc_pos.le, ?_⟩
  filter_upwards [hbdd, hsupp] with t ⟨ht_z, ht_x, ht_le⟩ ht_supp
  have hz_int : ∀ᵐ x ∂volume, Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν (t, x)) := by
    filter_upwards [ht_z, ht_supp] with x hx_int hx_supp
    have hae_s : ∀ᵐ z ∂ν (t, x), c_ρ ≤ stateDensity z := by
      have := hsol.young_ν.isProbabilityMeasure (t, x)
      have h0 : ν (t, x) {z : StateSpace d | c_ρ ≤ stateDensity z}ᶜ = 0 :=
        Measure.measure_compl_support (μ := ν (t, x)) |> fun hcs ↦
          measure_mono_null (Set.compl_subset_compl.mpr hx_supp) hcs
      rwa [ae_iff]
    refine (hx_int.const_mul c_ρ⁻¹).mono'
      (((continuous_stateVel d).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards [hae_s] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : c_ρ * ‖stateVel z‖ ^ 2 ≤ stateDensity z * ‖stateVel z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    have h2 : stateDensity z * ‖stateVel z‖ ^ 2 ≤
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 :=
      le_add_of_nonneg_left (Real.rpow_nonneg (stateDensity_nonneg z) γ)
    have h3 : c_ρ * ‖stateVel z‖ ^ 2 ≤ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 :=
      h1.trans h2
    calc ‖stateVel z‖ ^ 2 = c_ρ⁻¹ * (c_ρ * ‖stateVel z‖ ^ 2) := by field_simp [hc_pos.ne']
      _ ≤ c_ρ⁻¹ * (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc_pos.le)
  have hx_bound : ∀ᵐ x ∂volume,
      youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) ≤
        c_ρ⁻¹ * youngPairing (ν (t, x))
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) := by
    filter_upwards [ht_z, ht_supp, hz_int] with x hx_int hx_supp hv_int
    have hae_s : ∀ᵐ z ∂ν (t, x), c_ρ ≤ stateDensity z := by
      have := hsol.young_ν.isProbabilityMeasure (t, x)
      have h0 : ν (t, x) {z : StateSpace d | c_ρ ≤ stateDensity z}ᶜ = 0 :=
        Measure.measure_compl_support (μ := ν (t, x)) |> fun hcs ↦
          measure_mono_null (Set.compl_subset_compl.mpr hx_supp) hcs
      rwa [ae_iff]
    rw [← youngPairing_const_mul]
    refine youngPairing_mono_ae hv_int (hx_int.const_mul c_ρ⁻¹) ?_
    filter_upwards [hae_s] with z hz
    have h1 : c_ρ * ‖stateVel z‖ ^ 2 ≤ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (stateDensity_nonneg z) γ))
    calc ‖stateVel z‖ ^ 2 = c_ρ⁻¹ * (c_ρ * ‖stateVel z‖ ^ 2) := by field_simp [hc_pos.ne']
      _ ≤ c_ρ⁻¹ * (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
  have hmeas_x : AEStronglyMeasurable
      (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) volume := by
    have hyt : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
      hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
    exact (hyt.stronglyMeasurable_youngPairing
      ((continuous_stateVel d).norm.pow 2).stronglyMeasurable).aestronglyMeasurable
  have hx_int : Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) volume := by
    refine (ht_x.const_mul c_ρ⁻¹).mono' hmeas_x ?_
    filter_upwards [hx_bound] with x hx
    rw [Real.norm_of_nonneg (by
      rw [youngPairing_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hx
  refine ⟨hz_int, hx_int, ?_⟩
  calc ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)
      ≤ ∫ x : PeriodicTorus d, c_ρ⁻¹ * youngPairing (ν (t, x))
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
        integral_mono_ae hx_int (ht_x.const_mul c_ρ⁻¹) hx_bound
    _ = c_ρ⁻¹ * ∫ x : PeriodicTorus d, youngPairing (ν (t, x))
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) := integral_const_mul _ _
    _ ≤ c_ρ⁻¹ * M := mul_le_mul_of_nonneg_left ht_le (inv_nonneg.mpr hc_pos.le)
    _ = M / c_ρ := by ring

/-! ### 6. Smooth solution of the Euler alignment system and relative energy -/

/-- Smooth classical solution $(r, \mathbf{U})$ of the Euler alignment system `\eqref{NS}`
satisfying `\eqref{assumption}`, `\eqref{RE6}`, and `\eqref{expression}` (Theorem 2.2). -/
structure IsSmoothEulerAlignmentSol {d : ℕ} (T lam γ : ℝ)
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Space-time $C^1([0, T] \times \mathbb{T}^d)$ regularity of $r$. -/
  r_c1 : IsC1SpaceTime T r
  /-- Space-time $C^1([0, T] \times \mathbb{T}^d; \mathbb{R}^d)$ regularity of $\mathbf{U}$. -/
  U_c1 : IsC1SpaceTime T U
  /-- Spatial $C^2(\mathbb{T}^d; \mathbb{R}^d)$ regularity of $\mathbf{U}(t)$ on $[0, T]$. -/
  U_c2 : ∀ t ∈ Icc 0 T, IsC2Torus (U t)
  /-- Uniform bound on second spatial derivatives of $\mathbf{U}$ on $[0, T]$. -/
  U_c2_bdd : ∃ M ≥ 0, ∀ t ∈ Icc 0 T, torusC2Bound (U t) ≤ M
  /-- Strict positivity $r > 0$ on $[0, T] \times \mathbb{T}^d$. -/
  r_pos : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, 0 < r t x
  /-- Classical continuity equation $\partial_t r + \mathrm{div}(r \mathbf{U}) = 0$
  (`\eqref{RE6}`). -/
  continuity_eq : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
    spaceTimeDt T r t x + torusDiv (fun y ↦ r t y • U t y) x = 0
  /-- Classical momentum equation
  $\partial_t \mathbf{U} + (\mathbf{U}\cdot\nabla)\mathbf{U} + r^{-1}\nabla p(r) =
  \mathrm{P.V.}\int_{\mathbb{T}^d} (\mathbf{U}(y) - \mathbf{U}(x)) \kappa_\lambda(x - y) r(y)\,dy$
  (`\eqref{expression}`). -/
  momentum_eq : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d,
    spaceTimeDt T U t x + torusConvDeriv (U t) x (U t x) +
      (r t x)⁻¹ • torusGrad (fun y ↦ pressure γ (r t y)) x =
    alignmentForcePV lam (r t) (U t) x

/-- Pointwise relative energy integrand
$\frac{1}{2} s |\mathbf{v} - \mathbf{U}(x)|^2 + P(s) - P'(r(x))(s - r(x)) - P(r(x))$. -/
noncomputable def relativeEnergyIntegrand {d : ℕ} (γ : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (z : StateSpace d) : ℝ :=
  (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U x‖ ^ 2 +
    relativePressurePotential γ (stateDensity z) (r x)

lemma relativeEnergyIntegrand_def {d : ℕ} (γ : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) (z : StateSpace d) :
    relativeEnergyIntegrand γ r U x z =
      (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U x‖ ^ 2 +
        relativePressurePotential γ (stateDensity z) (r x) := by rfl

theorem relativeEnergyIntegrand_nonneg {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {r : PeriodicTorus d → ℝ} {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {x : PeriodicTorus d} (hr : 0 < r x) (z : StateSpace d) :
    0 ≤ relativeEnergyIntegrand γ r U x z :=
  add_nonneg (mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z)) (sq_nonneg _))
    (relativePressurePotential_nonneg hγ (stateDensity_nonneg z) hr)

/-- Relative energy functional $\mathcal{E}_{mv}(\nu \mid r, \mathbf{U}) =
\int_{\mathbb{T}^d} \langle \nu_x; \frac{1}{2} s |\mathbf{v} - \mathbf{U}(x)|^2 +
P(s) - P'(r(x))(s - r(x)) - P(r(x)) \rangle\,dx$. -/
noncomputable def relativeEnergy {d : ℕ} (γ : ℝ)
    (ν : PeriodicTorus d → Measure (StateSpace d))
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x : PeriodicTorus d, youngPairing (ν x) (relativeEnergyIntegrand γ r U x)

lemma relativeEnergy_def {d : ℕ} (γ : ℝ)
    (ν : PeriodicTorus d → Measure (StateSpace d))
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) :
    relativeEnergy γ ν r U =
      ∫ x : PeriodicTorus d, youngPairing (ν x) (relativeEnergyIntegrand γ r U x) := by rfl

theorem relativeEnergy_nonneg {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (ν : PeriodicTorus d → Measure (StateSpace d))
    {r : PeriodicTorus d → ℝ} (hr : ∀ x, 0 < r x)
    (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) :
    0 ≤ relativeEnergy γ ν r U := by
  rw [relativeEnergy_def]
  exact integral_nonneg fun x ↦ by
    rw [youngPairing_apply]
    exact integral_nonneg fun z ↦ relativeEnergyIntegrand_nonneg hγ (hr x) z

/-- Vanishing of the relative energy when $\nu_x = \delta_{(r(x), \mathbf{U}(x))}$ a.e. -/
theorem relativeEnergy_dirac_eq_zero {d : ℕ} {γ : ℝ}
    {ν : PeriodicTorus d → Measure (StateSpace d)}
    {r : PeriodicTorus d → ℝ} (hr : ∀ x, 0 ≤ r x)
    (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (hdirac : ∀ᵐ x ∂volume, ν x = Measure.dirac (mkState (r x) (U x))) :
    relativeEnergy γ ν r U = 0 := by
  rw [relativeEnergy_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hdirac] with x hx
  rw [hx, youngPairing_dirac, relativeEnergyIntegrand_def, stateDensity_mkState_of_nonneg (hr x),
    stateVel_mkState, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
    relativePressurePotential_def, sub_self, mul_zero, sub_zero, sub_self, Pi.zero_apply]

/-- Algebraic expansion of the relative energy integrand (`Section 4`, first display). -/
theorem relativeEnergyIntegrand_expand {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {r : PeriodicTorus d → ℝ} {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {x : PeriodicTorus d} (hr : 0 ≤ r x) (z : StateSpace d) :
    relativeEnergyIntegrand γ r U x z =
      energyIntegrand γ z - ⟪stateDensity z • stateVel z, U x⟫ +
        (1 / 2 : ℝ) * stateDensity z * ‖U x‖ ^ 2 -
        stateDensity z * pressurePotentialDeriv γ (r x) + pressure γ (r x) := by
  rw [relativeEnergyIntegrand_def, energyIntegrand_def,
    relativePressurePotential_eq_sub_add_pressure hγ hr, norm_sub_sq_real, real_inner_smul_left]
  ring

end Papers.arxiv_2412_09590
