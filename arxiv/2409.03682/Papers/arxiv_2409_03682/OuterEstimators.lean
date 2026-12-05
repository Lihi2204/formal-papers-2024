module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MiniBatchVariance
public import PaperLib.Optimization.FirstOrder.SymmetricSmoothness
public import Papers.arxiv_2409_03682.Bias
public import Papers.arxiv_2409_03682.Smoothness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Algorithm 1 Outer Meta-Gradient Estimators, Smoothness Bridges, and Variance Decompositions

This module provides the smoothness bridges, Algorithm 1 (FO-B-MAML) outer meta-gradient
estimators, and finite-population / product-measure bias-variance decompositions supporting
the convergence proofs of `arXiv:2409.03682v1` under standard Lean axioms:

1. **Smoothness bridges**: embedding `bmamlObj` into `Optimization.IsMinL0L1Smooth` (under
   `HasTaskSimilarity` in both the `2 * LHat₁ ≤ lam` and sharp `IsInnerStronglyConvex` regimes)
   and canonical `TauCeti.HasLipschitzGrad`.
2. **Algorithm 1 outer estimators**: finite-population mini-batch forward and symmetric outer
   estimators (`foBmamlBatchForwardEst`, `foBmamlBatchSymmetricEst`) and randomized-inner-solver
   estimators (`foBmamlStochForwardEst`, `foBmamlStochSymmetricEst`).
3. **Bias-variance decompositions and regime helpers**: splitting mini-batch and product-measure
   outer gradient estimates into exact bias plus zero-mean bounded-variance noise, and bounding
   the deterministic complexity terms in the non-vanishing-noise regime.

## Main declarations

* `Papers.arxiv_2409_03682.isMinL0L1Smooth_bmamlObj`,
  `Papers.arxiv_2409_03682.isMinL0L1Smooth_bmamlObj_sharp`,
  `Papers.arxiv_2409_03682.hasLipschitzGrad_bmamlObj`,
  `Papers.arxiv_2409_03682.hasLipschitzGrad_bmamlObj_sharp`.
* `Papers.arxiv_2409_03682.foBmamlBatchForwardEst`,
  `Papers.arxiv_2409_03682.foBmamlBatchSymmetricEst`,
  `Papers.arxiv_2409_03682.foBmamlStochForwardEst`,
  `Papers.arxiv_2409_03682.foBmamlStochSymmetricEst`.
* `Papers.arxiv_2409_03682.batch_metaGrad_decomposition`,
  `Papers.arxiv_2409_03682.stochInner_metaGrad_decomposition`,
  `Papers.arxiv_2409_03682.det_le_stoch_of_nonvanishing_noise`.

## Source correspondence

* `arXiv:2409.03682v1`, Section 4 (`alg:FOBMAML`, `main.tex:319-337`) and Remark (`main.tex:303`):
  `foBmamlBatchForwardEst`, `foBmamlBatchSymmetricEst`, `foBmamlStochForwardEst`,
  `foBmamlStochSymmetricEst`.
* `arXiv:2409.03682v1`, Section 5.2–5.3 (`prop:smooth`, `Th1`, `Th2`, `main.tex:417-439`):
  `isMinL0L1Smooth_bmamlObj`, `isMinL0L1Smooth_bmamlObj_sharp`,
  `hasLipschitzGrad_bmamlObj`, `hasLipschitzGrad_bmamlObj_sharp`,
  `batch_metaGrad_decomposition`, `stochInner_metaGrad_decomposition`,
  `det_le_stoch_of_nonvanishing_noise`.

## Formalization Notes

* Under `HasTaskSimilarity`, empirical `M`-task averaging shifts `smoothConstL0` by
  `smoothConstL1 * ζ`, and `2 * LHat₁ ≤ lam` uses the repaired factor `4` (`Smoothness.lean`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_03682

open MeasureTheory Optimization ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Smoothness Bridges to First-Order Optimization Predicates -/

section SmoothnessBridges
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `TrainRegularity`, `TestRegularity`, `2 * LHat₁ ≤ lam`, and `HasTaskSimilarity`,
`bmamlObj f fHat lam` satisfies `IsMinL0L1Smooth` with constants
`(smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ, smoothConstL1 LHat₂ lam)`. -/
theorem isMinL0L1Smooth_bmamlObj {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam ζ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ) :
    IsMinL0L1Smooth (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
      (smoothConstL1 LHat₂ lam) (bmamlObj f fHat lam) := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).isInnerStronglyConvex_of_lt hlt
  have hζ : 0 ≤ ζ := ((hasTaskSimilarity_iff f fHat lam ζ).mp hsim).1
  have hL₁ := (htest i₀).nonneg_L₁; have hLHat₂ := (htrain i₀).nonneg_LHat₂
  have hc0 : 0 ≤ smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ :=
    add_nonneg (smoothConstL0_nonneg hL₁)
      (mul_nonneg (smoothConstL1_nonneg hLHat₂ hlam_pos.le) hζ)
  have hc1 : 0 ≤ smoothConstL1 LHat₂ lam := smoothConstL1_nonneg hLHat₂ hlam_pos.le
  rw [isMinL0L1Smooth_iff, isMinModulusSmooth_iff]
  refine ⟨hc0, hc1, fun θ ↦ ?_,
    differentiable_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable), fun θ θ' ↦ ?_⟩
  · simpa [outerSmoothModulus_apply] using
      outerSmoothModulus_nonneg f fHat hL₁ hLHat₂ hlam_pos.le hζ θ
  · simpa [outerSmoothModulus_apply] using
      norm_gradient_bmamlObj_sub_le hM htrain htest hlam_pos hlam hsim θ θ'

/-- Sharp `IsMinL0L1Smooth` embedding of `bmamlObj f fHat lam` under per-task
`IsInnerStronglyConvex lam μ (fHat i)` and `HasTaskSimilarity`. -/
theorem isMinL0L1Smooth_bmamlObj_sharp {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ ζ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i)) (hlam_pos : 0 < lam)
    (hsim : HasTaskSimilarity f fHat lam ζ) :
    IsMinL0L1Smooth (sharpSmoothConstL0 L₁ lam μ + sharpSmoothConstL1 LHat₂ lam μ * ζ)
      (sharpSmoothConstL1 LHat₂ lam μ) (bmamlObj f fHat lam) := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hζ : 0 ≤ ζ := ((hasTaskSimilarity_iff f fHat lam ζ).mp hsim).1
  have hL₁ := (htest i₀).nonneg_L₁; have hLHat₂ := (htrain i₀).nonneg_LHat₂
  have hc0 : 0 ≤ sharpSmoothConstL0 L₁ lam μ + sharpSmoothConstL1 LHat₂ lam μ * ζ :=
    add_nonneg (sharpSmoothConstL0_nonneg hL₁ lam μ)
      (mul_nonneg (sharpSmoothConstL1_nonneg hLHat₂ hlam_pos.le μ) hζ)
  have hc1 : 0 ≤ sharpSmoothConstL1 LHat₂ lam μ :=
    sharpSmoothConstL1_nonneg hLHat₂ hlam_pos.le μ
  rw [isMinL0L1Smooth_iff, isMinModulusSmooth_iff]
  refine ⟨hc0, hc1, fun θ ↦ ?_,
    differentiable_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable), fun θ θ' ↦ ?_⟩
  · simpa [sharpOuterSmoothModulus_apply] using
      sharpOuterSmoothModulus_nonneg f fHat hL₁ hLHat₂ hlam_pos.le μ hζ θ
  · simpa [sharpOuterSmoothModulus_apply] using
      norm_gradient_bmamlObj_sub_sharp_le hM htrain htest hinner hlam_pos hsim θ θ'

/-- Classical Lipschitz-gradient smoothness `TauCeti.HasLipschitzGrad` of `bmamlObj f fHat lam`
with constant `classicalSmoothConst L₀ L₁ LHat₂ lam μ` when `2 * LHat₁ ≤ lam`. -/
theorem hasLipschitzGrad_bmamlObj {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) :
    TauCeti.HasLipschitzGrad (classicalSmoothConst L₀ L₁ LHat₂ lam μ)
      (bmamlObj f fHat lam) (gradient (bmamlObj f fHat lam)) := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ (fHat i₀)).mp (hinner i₀)).1
  have hL : 0 ≤ classicalSmoothConst L₀ L₁ LHat₂ lam μ :=
    classicalSmoothConst_nonneg (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
      (htrain i₀).nonneg_LHat₂ hlam_pos.le hμ.le
  rw [hasLipschitzGrad_iff_isMinL0L1Smooth_zero, isMinL0L1Smooth_iff, isMinModulusSmooth_iff]
  simp only [zero_mul, add_zero, min_self]
  refine ⟨hL, le_rfl, fun _ ↦ hL,
    differentiable_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable), fun θ θ' ↦
      norm_gradient_bmamlObj_sub_classical_le hM htrain htest hinner hlam_pos hlam θ θ'⟩

/-- Sharp classical Lipschitz-gradient smoothness `TauCeti.HasLipschitzGrad` of `bmamlObj f fHat
lam` with constant `sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ`. -/
theorem hasLipschitzGrad_bmamlObj_sharp {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i)) (hlam_pos : 0 < lam) :
    TauCeti.HasLipschitzGrad (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ)
      (bmamlObj f fHat lam) (gradient (bmamlObj f fHat lam)) := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ (fHat i₀)).mp (hinner i₀)).1
  have hL : 0 ≤ sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ :=
    sharpClassicalSmoothConst_nonneg (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
      (htrain i₀).nonneg_LHat₂ hlam_pos.le hμ.le
  rw [hasLipschitzGrad_iff_isMinL0L1Smooth_zero, isMinL0L1Smooth_iff, isMinModulusSmooth_iff]
  simp only [zero_mul, add_zero, min_self]
  refine ⟨hL, le_rfl, fun _ ↦ hL,
    differentiable_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable), fun θ θ' ↦
      norm_gradient_bmamlObj_sub_classical_sharp_le hM htrain htest hinner hlam_pos θ θ'⟩

end SmoothnessBridges

/-! ### Algorithm 1 Outer Meta-Gradient Estimators -/

section OuterEstimators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algorithm 1 mini-batch forward meta-gradient estimator built from per-task inner solver
outputs `φNu` and `φZero`. -/
noncomputable def foBmamlBatchForwardEst {B M : ℕ} (lam ν : ℝ) (φNu φZero : Fin M → H)
    (k : Fin B → Fin M) : H :=
  miniBatchGradEst fun b ↦ inexactForwardEst lam ν (φNu (k b)) (φZero (k b))

theorem foBmamlBatchForwardEst_def {B M : ℕ} (lam ν : ℝ) (φNu φZero : Fin M → H) :
    foBmamlBatchForwardEst (B := B) lam ν φNu φZero = fun k ↦
      miniBatchGradEst fun b ↦ inexactForwardEst lam ν (φNu (k b)) (φZero (k b)) := by rfl

@[simp, grind =] theorem foBmamlBatchForwardEst_apply {B M : ℕ} (lam ν : ℝ)
    (φNu φZero : Fin M → H) (k : Fin B → Fin M) :
    foBmamlBatchForwardEst lam ν φNu φZero k =
      miniBatchGradEst fun b ↦ inexactForwardEst lam ν (φNu (k b)) (φZero (k b)) := by rfl

/-- Algorithm 1 mini-batch symmetric meta-gradient estimator built from per-task inner solver
outputs `φPos` and `φNeg`. -/
noncomputable def foBmamlBatchSymmetricEst {B M : ℕ} (lam ν : ℝ) (φPos φNeg : Fin M → H)
    (k : Fin B → Fin M) : H :=
  miniBatchGradEst fun b ↦ inexactSymmetricEst lam ν (φPos (k b)) (φNeg (k b))

theorem foBmamlBatchSymmetricEst_def {B M : ℕ} (lam ν : ℝ) (φPos φNeg : Fin M → H) :
    foBmamlBatchSymmetricEst (B := B) lam ν φPos φNeg = fun k ↦
      miniBatchGradEst fun b ↦ inexactSymmetricEst lam ν (φPos (k b)) (φNeg (k b)) := by rfl

@[simp, grind =] theorem foBmamlBatchSymmetricEst_apply {B M : ℕ} (lam ν : ℝ)
    (φPos φNeg : Fin M → H) (k : Fin B → Fin M) :
    foBmamlBatchSymmetricEst lam ν φPos φNeg k =
      miniBatchGradEst fun b ↦ inexactSymmetricEst lam ν (φPos (k b)) (φNeg (k b)) := by rfl

/-- Algorithm 1 mini-batch forward estimator with independent stochastic inner-solver draws `ω`
on each batch slot `b : Fin B`. -/
noncomputable def foBmamlStochForwardEst {B M : ℕ} {Ω_alg : Type*} (lam ν : ℝ)
    (φNu φZero : Fin M → Ω_alg → H) (p : (Fin B → Fin M) × (Fin B → Ω_alg)) : H :=
  miniBatchGradEst fun b ↦ inexactForwardEst lam ν (φNu (p.1 b) (p.2 b)) (φZero (p.1 b) (p.2 b))

theorem foBmamlStochForwardEst_def {B M : ℕ} {Ω_alg : Type*} (lam ν : ℝ)
    (φNu φZero : Fin M → Ω_alg → H) :
    foBmamlStochForwardEst (B := B) lam ν φNu φZero = fun p ↦
      miniBatchGradEst fun b ↦
        inexactForwardEst lam ν (φNu (p.1 b) (p.2 b)) (φZero (p.1 b) (p.2 b)) := by rfl

@[simp, grind =] theorem foBmamlStochForwardEst_apply {B M : ℕ} {Ω_alg : Type*} (lam ν : ℝ)
    (φNu φZero : Fin M → Ω_alg → H) (p : (Fin B → Fin M) × (Fin B → Ω_alg)) :
    foBmamlStochForwardEst lam ν φNu φZero p =
      miniBatchGradEst fun b ↦
        inexactForwardEst lam ν (φNu (p.1 b) (p.2 b)) (φZero (p.1 b) (p.2 b)) := by rfl

/-- Algorithm 1 mini-batch symmetric estimator with independent stochastic inner-solver draws
`ω` on each batch slot `b : Fin B`. -/
noncomputable def foBmamlStochSymmetricEst {B M : ℕ} {Ω_alg : Type*} (lam ν : ℝ)
    (φPos φNeg : Fin M → Ω_alg → H) (p : (Fin B → Fin M) × (Fin B → Ω_alg)) : H :=
  miniBatchGradEst fun b ↦ inexactSymmetricEst lam ν (φPos (p.1 b) (p.2 b)) (φNeg (p.1 b) (p.2 b))

theorem foBmamlStochSymmetricEst_def {B M : ℕ} {Ω_alg : Type*} (lam ν : ℝ)
    (φPos φNeg : Fin M → Ω_alg → H) :
    foBmamlStochSymmetricEst (B := B) lam ν φPos φNeg = fun p ↦
      miniBatchGradEst fun b ↦
        inexactSymmetricEst lam ν (φPos (p.1 b) (p.2 b)) (φNeg (p.1 b) (p.2 b)) := by rfl

@[simp, grind =] theorem foBmamlStochSymmetricEst_apply {B M : ℕ} {Ω_alg : Type*} (lam ν : ℝ)
    (φPos φNeg : Fin M → Ω_alg → H) (p : (Fin B → Fin M) × (Fin B → Ω_alg)) :
    foBmamlStochSymmetricEst lam ν φPos φNeg p =
      miniBatchGradEst fun b ↦
        inexactSymmetricEst lam ν (φPos (p.1 b) (p.2 b)) (φNeg (p.1 b) (p.2 b)) := by rfl

end OuterEstimators

/-! ### Bias-Variance Decompositions and Parameter Helpers -/

section Helpers

/-- Positivity of the repaired empirical `M`-task zeroth-order smoothness modulus when either
`0 < L₁` or `0 < smoothConstL1 LHat₂ lam * ζ`. -/
theorem outerSmoothL0_pos {L₁ LHat₂ lam ζ : ℝ} (hL₁ : 0 ≤ L₁) (hLHat₂ : 0 ≤ LHat₂)
    (hlam_pos : 0 < lam) (hζ : 0 ≤ ζ)
    (hpos : 0 < L₁ ∨ 0 < LHat₂ * ζ) :
    0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ := by
  rw [smoothConstL0_apply, smoothConstL1_apply]
  have h1 : 0 ≤ (4 * LHat₂) / lam * ζ :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hLHat₂) hlam_pos.le) hζ
  rcases hpos with h1_pos | h2_pos
  · linarith
  · have h2 : 0 < (4 * LHat₂) / lam * ζ := by
      rw [show (4 * LHat₂) / lam * ζ = (4 / lam) * (LHat₂ * ζ) by ring]
      exact mul_pos (div_pos (by norm_num) hlam_pos) h2_pos
    linarith

/-- Nonnegativity of the forward total-bias expression. -/
theorem forwardBias_nonneg {L₀ L₁ LHat₂ lam μ c_ν : ℝ} (δ : ℝ) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hLHat₂ : 0 ≤ LHat₂) (hμ : 0 < μ) (hc_ν : 0 < c_ν) :
    0 ≤ |lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) * Real.sqrt δ := by
  have hC : 0 ≤ forwardBiasConst L₀ L₁ LHat₂ μ := by rw [forwardBiasConst_apply]; positivity
  positivity

/-- Nonnegativity of the symmetric total-bias expression. -/
theorem symmetricBias_nonneg {L₀ L₁ L₂ LHat₂ LHat₃ lam μ δ c_ν : ℝ} (hL₀ : 0 ≤ L₀)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hLHat₂ : 0 ≤ LHat₂) (hLHat₃ : 0 ≤ LHat₃) (hμ : 0 < μ)
    (hδ : 0 ≤ δ) (hc_ν : 0 < c_ν) :
    0 ≤ |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) *
      δ ^ (2 / 3 : ℝ) := by
  have hC : 0 ≤ symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ := by
    rw [symmetricBiasConst_apply]; positivity
  positivity

/-- In the non-vanishing-noise regime `σ ≥ min ε (L₀ / L₁)` (or `ε ≤ σ` when `L₁ = 0`), the
deterministic ClippedGD iteration terms are dominated by `2 * (Δ * σ² * max (L₀ / ε⁴) (L₁⁴ / L₀³))`.
-/
theorem det_le_stoch_of_nonvanishing_noise {L₀ L₁ Δ ε σ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hε : 0 < ε) (hΔ : 0 ≤ Δ)
    (hnoise : L₁ = 0 ∧ ε ≤ σ ∨ ∃ (_ : 0 < L₁), min ε (L₀ / L₁) ≤ σ) :
    L₀ * Δ / ε ^ 2 + L₁ ^ 2 * Δ / L₀ ≤
      2 * (Δ * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3)) := by
  rcases hnoise with ⟨rfl, hε_le⟩ | ⟨hL₁_pos, hmin⟩
  · have hsq : ε ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
    have hle : L₀ * Δ / ε ^ 2 ≤ Δ * σ ^ 2 * (L₀ / ε ^ 4) := by
      have : L₀ * Δ / ε ^ 2 = Δ * ε ^ 2 * (L₀ / ε ^ 4) := by field_simp [hε.ne']
      rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hΔ) (by positivity)
    have hmax : Δ * σ ^ 2 * (L₀ / ε ^ 4) ≤
        Δ * σ ^ 2 * max (L₀ / ε ^ 4) ((0 : ℝ) ^ 4 / L₀ ^ 3) := by gcongr; exact le_max_left _ _
    have hnn : 0 ≤ Δ * σ ^ 2 * max (L₀ / ε ^ 4) ((0 : ℝ) ^ 4 / L₀ ^ 3) := by positivity
    linarith [show (0 : ℝ) ^ 2 * Δ / L₀ = 0 by ring]
  · have hmin_nn : 0 ≤ min ε (L₀ / L₁) := le_min hε.le (div_nonneg hL₀.le hL₁_pos.le)
    have hσ2 : min ε (L₀ / L₁) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hmin_nn hmin 2
    have h1 : L₀ * Δ / ε ^ 2 ≤ Δ * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3) := by
      rcases le_total ε (L₀ / L₁) with hle | hle
      · rw [min_eq_left hle] at hσ2
        have hstep : L₀ * Δ / ε ^ 2 = Δ * ε ^ 2 * (L₀ / ε ^ 4) := by field_simp [hε.ne']
        have : Δ * ε ^ 2 * (L₀ / ε ^ 4) ≤ Δ * σ ^ 2 * (L₀ / ε ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 hΔ) (by positivity)
        exact hstep ▸ this.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      · rw [min_eq_right hle] at hσ2
        have hL₀L₁_pos : 0 < L₀ / L₁ := div_pos hL₀ hL₁_pos
        have hinv : (ε ^ 2)⁻¹ ≤ ((L₀ / L₁) ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hL₀L₁_pos) (pow_le_pow_left₀ hL₀L₁_pos.le hle 2)
        have hstep1 : L₀ * Δ / ε ^ 2 ≤ L₀ * Δ / (L₀ / L₁) ^ 2 := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (mul_nonneg hL₀.le hΔ)
        have hstep2 : L₀ * Δ / (L₀ / L₁) ^ 2 = Δ * (L₀ / L₁) ^ 2 * (L₁ ^ 4 / L₀ ^ 3) := by
          field_simp [hL₀.ne', hL₁_pos.ne']
        have hstep3 : Δ * (L₀ / L₁) ^ 2 * (L₁ ^ 4 / L₀ ^ 3) ≤ Δ * σ ^ 2 * (L₁ ^ 4 / L₀ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 hΔ) (by positivity)
        exact (hstep1.trans_eq hstep2).trans
          (hstep3.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    have h2 : L₁ ^ 2 * Δ / L₀ ≤ Δ * σ ^ 2 * max (L₀ / ε ^ 4) (L₁ ^ 4 / L₀ ^ 3) := by
      rcases le_total ε (L₀ / L₁) with hle | hle
      · rw [min_eq_left hle] at hσ2
        have hL₁_le : L₁ ≤ L₀ / ε :=
          (le_div_iff₀ hε).mpr (by linarith [(le_div_iff₀ hL₁_pos).mp hle])
        have hpow : L₁ ^ 2 ≤ (L₀ / ε) ^ 2 := pow_le_pow_left₀ hL₁_pos.le hL₁_le 2
        have hstep : L₁ ^ 2 * Δ / L₀ ≤ Δ * ε ^ 2 * (L₀ / ε ^ 4) := by
          calc L₁ ^ 2 * Δ / L₀ ≤ (L₀ / ε) ^ 2 * Δ / L₀ := by gcongr
            _ = Δ * ε ^ 2 * (L₀ / ε ^ 4) := by field_simp [hL₀.ne', hε.ne']
        have hstep2 : Δ * ε ^ 2 * (L₀ / ε ^ 4) ≤ Δ * σ ^ 2 * (L₀ / ε ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 hΔ) (by positivity)
        exact (hstep.trans hstep2).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      · rw [min_eq_right hle] at hσ2
        have hstep : L₁ ^ 2 * Δ / L₀ = Δ * (L₀ / L₁) ^ 2 * (L₁ ^ 4 / L₀ ^ 3) := by
          field_simp [hL₀.ne', hL₁_pos.ne']
        have hstep2 : Δ * (L₀ / L₁) ^ 2 * (L₁ ^ 4 / L₀ ^ 3) ≤ Δ * σ ^ 2 * (L₁ ^ 4 / L₀ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 hΔ) (by positivity)
        exact (hstep ▸ hstep2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    linarith

end Helpers

section Decomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_miniBatchGradEst_sub_le {B M : ℕ} (hB : 0 < B) {gTask gBar : Fin M → H}
    {b₀ : ℝ} (hbias : ∀ i, ‖gTask i - gBar i‖ ≤ b₀) (k : Fin B → Fin M) :
    ‖miniBatchGradEst (fun b ↦ gTask (k b) - gBar (k b))‖ ≤ b₀ := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [miniBatchGradEst_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
  calc (B : ℝ)⁻¹ * ‖∑ b : Fin B, (gTask (k b) - gBar (k b))‖
      ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖gTask (k b) - gBar (k b)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hB_pos.le)
    _ ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B, b₀ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hbias (k b))
          (inv_nonneg.mpr hB_pos.le)
    _ = b₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hB_pos.ne']

private lemma integrable_eval_pi {B : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] (b : Fin B)
    {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun ω : Fin B → Ω ↦ f (ω b)) (Measure.pi fun _ : Fin B ↦ μ) := by
  have hmp := measurePreserving_eval (fun _ : Fin B ↦ μ) b
  exact (integrable_map_measure (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
    hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hf)

private lemma memLp_eval_pi {B : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] (b : Fin B)
    {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun ω : Fin B → Ω ↦ f (ω b)) 2 (Measure.pi fun _ : Fin B ↦ μ) := by
  have hmp := measurePreserving_eval (fun _ : Fin B ↦ μ) b
  exact hf.comp_measurePreserving hmp

private lemma integral_eval_pi_eq {B : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Fin B) {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    ∫ ω : Fin B → Ω, f (ω b) ∂(Measure.pi fun _ : Fin B ↦ μ) = ∫ s, f s ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin B ↦ μ) b
  have him := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at him
  exact him.symm

private lemma integral_eval_pair_pi_eq {B : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b₁ b₂ : Fin B} (hb : b₁ ≠ b₂) {f : Ω × Ω → E}
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    ∫ ω : Fin B → Ω, f (ω b₁, ω b₂) ∂(Measure.pi fun _ : Fin B ↦ μ) = ∫ q, f q ∂(μ.prod μ) := by
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin B ↦ μ) hb
  have him := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at him
  exact him.symm

private lemma memLp_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (MemLp.zero : MemLp (fun _ ↦ (0 : E)) p μ)
  | insert i s hi ih =>
    have hf_sub : ∀ j ∈ s, MemLp (f j) p μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun ω ↦ ∑ j ∈ insert i s, f j ω) =
        f i + fun ω ↦ ∑ j ∈ s, f j ω := by
      funext ω; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add (ih hf_sub)

section Complete
variable [CompleteSpace H]

/-- Finite-population bias-variance decomposition for deterministic-inner mini-batch outer
estimators sampled via `withoutReplacementBatchLaw B M`: splits
`miniBatchGradEst (fun b ↦ gTask (k b))` into population mean `G = M⁻¹ • ∑ j, gBar j`,
deterministic per-batch bias `‖e k‖ ≤ b₀`, and zero-mean task-sampling noise `ξ k` with
`𝔼‖ξ‖² ≤ 2 * outerTaskVariance M B ζ`. -/
theorem batch_metaGrad_decomposition {B M : ℕ} (hB : 0 < B) (hBM : B ≤ M) {ζ b₀ : ℝ}
    (gTask gBar : Fin M → H) (hbias : ∀ i, ‖gTask i - gBar i‖ ≤ b₀)
    (hvar : (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gBar i - ((M : ℝ)⁻¹ • ∑ j : Fin M, gBar j)‖ ^ 2 ≤ ζ ^ 2) :
    let G : H := (M : ℝ)⁻¹ • ∑ j : Fin M, gBar j
    let e : (Fin B → Fin M) → H := fun k ↦ miniBatchGradEst fun b ↦ gTask (k b) - gBar (k b)
    let ξ : (Fin B → Fin M) → H := fun k ↦ miniBatchGradEst (fun b ↦ gBar (k b)) - G
    (∀ k : Fin B → Fin M, miniBatchGradEst (fun b ↦ gTask (k b)) = G + e k + ξ k) ∧
      (∀ k : Fin B → Fin M, ‖e k‖ ≤ b₀) ∧
      (∫ k : Fin B → Fin M, ξ k ∂(withoutReplacementBatchLaw B M) = 0) ∧
      (∫ k : Fin B → Fin M, ‖ξ k‖ ^ 2 ∂(withoutReplacementBatchLaw B M) ≤
        (Real.sqrt (2 * outerTaskVariance M B ζ)) ^ 2) := by
  intro G e ξ
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  refine ⟨fun k ↦ ?_, fun k ↦ norm_miniBatchGradEst_sub_le hB hbias k, ?_, ?_⟩
  · simp only [e, ξ, G, miniBatchGradEst_apply]
    have hsum : ∑ b : Fin B, gTask (k b) =
        ∑ b : Fin B, (gTask (k b) - gBar (k b)) + ∑ b : Fin B, gBar (k b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ (sub_add_cancel _ _).symm
    rw [hsum, smul_add]; abel
  · rw [integral_sub (Integrable.of_finite) (integrable_const G), integral_const,
      probReal_univ, one_smul]
    simp only [miniBatchGradEst_apply, G]
    rw [integral_withoutReplacementBatchLaw_mean hB hBM gBar, sub_self]
  · have hMB : 0 ≤ (M : ℝ) - B := sub_nonneg.mpr (Nat.cast_le.mpr hBM)
    have hnn : 0 ≤ 2 * outerTaskVariance M B ζ := by rw [outerTaskVariance_apply]; positivity
    rw [Real.sq_sqrt hnn, outerTaskVariance_apply]
    have hv := integral_withoutReplacementBatchLaw_norm_sub_sq_le hB hBM gBar hvar
    simpa only [ξ, miniBatchGradEst_apply, G] using hv

/-- Product-measure bias-variance decomposition combining without-replacement mini-batch task
sampling (`withoutReplacementBatchLaw B M`) with `B` independent stochastic inner-solver draws
(`Measure.pi (fun _ : Fin B ↦ μ_alg)`) on an arbitrary probability space `(Ω_alg, μ_alg)`,
bounding total variance by `2 * outerTaskVariance M B ζ + σ_in ^ 2 / B`. -/
theorem stochInner_metaGrad_decomposition {B M : ℕ} {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg] (hB : 0 < B) (hBM : B ≤ M)
    {ζ σ_in b₀ : ℝ} (gEst : Fin M → Ω_alg → H) (gBar : Fin M → H)
    (hgEst_mem : ∀ i, MemLp (gEst i) 2 μ_alg)
    (hbias : ∀ i, (∫ s, ‖gEst i s - gBar i‖ ∂μ_alg) ≤ b₀)
    (hvar_in : ∀ i, (∫ s, ‖gEst i s - (∫ u, gEst i u ∂μ_alg)‖ ^ 2 ∂μ_alg) ≤ σ_in ^ 2)
    (hvar_task : (M : ℝ)⁻¹ * ∑ i : Fin M,
      ‖gBar i - ((M : ℝ)⁻¹ • ∑ j : Fin M, gBar j)‖ ^ 2 ≤ ζ ^ 2) :
    let G : H := (M : ℝ)⁻¹ • ∑ j : Fin M, gBar j
    let gMean : Fin M → H := fun i ↦ ∫ u, gEst i u ∂μ_alg
    let e : (Fin B → Fin M) × (Fin B → Ω_alg) → H := fun p ↦
      miniBatchGradEst fun b ↦ gMean (p.1 b) - gBar (p.1 b)
    let ξ : (Fin B → Fin M) × (Fin B → Ω_alg) → H := fun p ↦
      (miniBatchGradEst (fun b ↦ gBar (p.1 b)) - G) +
        miniBatchGradEst fun b ↦ gEst (p.1 b) (p.2 b) - gMean (p.1 b)
    (∀ p, miniBatchGradEst (fun b ↦ gEst (p.1 b) (p.2 b)) = G + e p + ξ p) ∧
      (∀ p, ‖e p‖ ≤ b₀) ∧
      MemLp ξ 2 ((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) ∧
      (∫ p, ξ p ∂((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) = 0) ∧
      (∫ p, ‖ξ p‖ ^ 2 ∂((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) ≤
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) ^ 2) := by
  intro G gMean e ξ
  set ρ_b := withoutReplacementBatchLaw B M
  set ρ_a := Measure.pi fun _ : Fin B ↦ μ_alg
  have : IsProbabilityMeasure ρ_b := isProbabilityMeasure_withoutReplacementBatchLaw hBM
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hgEst_int : ∀ i : Fin M, Integrable (gEst i) μ_alg := fun i ↦
    (hgEst_mem i).integrable one_le_two
  have hu_mem : ∀ (k : Fin B → Fin M) (b : Fin B),
      MemLp (fun ω : Fin B → Ω_alg ↦ gEst (k b) (ω b) - gMean (k b)) 2 ρ_a := fun k b ↦
    (memLp_eval_pi b (hgEst_mem (k b))).sub (memLp_const _)
  have hv_mem : ∀ k : Fin B → Fin M,
      MemLp (fun ω : Fin B → Ω_alg ↦
        miniBatchGradEst fun b ↦ gEst (k b) (ω b) - gMean (k b)) 2 ρ_a := fun k ↦ by
    have hs : MemLp (fun ω : Fin B → Ω_alg ↦ ∑ b : Fin B, (gEst (k b) (ω b) - gMean (k b))) 2 ρ_a :=
      memLp_finset_sum Finset.univ fun b _ ↦ hu_mem k b
    have hfun : (fun ω : Fin B → Ω_alg ↦
        miniBatchGradEst fun b ↦ gEst (k b) (ω b) - gMean (k b)) =
        ((B : ℝ)⁻¹ • fun ω : Fin B → Ω_alg ↦ ∑ b : Fin B, (gEst (k b) (ω b) - gMean (k b))) :=
      funext fun ω ↦ miniBatchGradEst_apply _
    rw [hfun]
    exact hs.const_smul (B : ℝ)⁻¹
  have hξ_slice_mem : ∀ k : Fin B → Fin M,
      MemLp (fun ω : Fin B → Ω_alg ↦ ξ (k, ω)) 2 ρ_a := fun k ↦
    (memLp_const (miniBatchGradEst (fun b ↦ gBar (k b)) - G)).add (hv_mem k)
  have hξ_prod_mem : MemLp ξ 2 (ρ_b.prod ρ_a) := by
    have hsplit : ξ = fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦
        ∑ k : Fin B → Fin M,
          ({q : (Fin B → Fin M) × (Fin B → Ω_alg) | q.1 = k}.indicator
            (fun q ↦ ξ (k, q.2))) p := by
      funext p
      have hite : ∀ k : Fin B → Fin M,
          ({q : (Fin B → Fin M) × (Fin B → Ω_alg) | q.1 = k}.indicator
            (fun q ↦ ξ (k, q.2))) p = if k = p.1 then ξ (k, p.2) else 0 := fun k ↦ by
        simp [Set.indicator, eq_comm]
      simp_rw [hite, Finset.sum_ite_eq' Finset.univ p.1 fun k ↦ ξ (k, p.2)]
      simp
    rw [hsplit]
    refine memLp_finset_sum Finset.univ fun k _ ↦ ?_
    have hs : NullMeasurableSet {q : (Fin B → Fin M) × (Fin B → Ω_alg) | q.1 = k}
        (ρ_b.prod ρ_a) :=
      MeasurableSet.nullMeasurableSet ((MeasurableSet.singleton k).preimage measurable_fst)
    exact ((hξ_slice_mem k).comp_measurePreserving measurePreserving_snd).indicator hs
  have hξ_prod_int : Integrable ξ (ρ_b.prod ρ_a) := hξ_prod_mem.integrable one_le_two
  have hξ_sq_int : Integrable (fun p ↦ ‖ξ p‖ ^ 2) (ρ_b.prod ρ_a) :=
    hξ_prod_mem.norm.integrable_sq
  have he_i : ∀ i : Fin M, ‖gMean i - gBar i‖ ≤ b₀ := fun i ↦ by
    have hsub : gMean i - gBar i = ∫ s, (gEst i s - gBar i) ∂μ_alg := by
      rw [integral_sub (hgEst_int i) (integrable_const (gBar i)),
        integral_const, probReal_univ, one_smul]
    exact (hsub ▸ norm_integral_le_integral_norm _).trans (hbias i)
  have hξ_in_zero : ∀ k : Fin B → Fin M,
      ∫ ω, miniBatchGradEst (fun b ↦ gEst (k b) (ω b) - gMean (k b)) ∂ρ_a = 0 := fun k ↦ by
    simp only [miniBatchGradEst_apply]
    rw [integral_smul, integral_finsetSum _ (fun b _ ↦ (hu_mem k b).integrable one_le_two)]
    have hterm : ∀ b : Fin B, ∫ ω, (gEst (k b) (ω b) - gMean (k b)) ∂ρ_a = 0 := fun b ↦ by
      have hm : AEStronglyMeasurable (fun s ↦ gEst (k b) s - gMean (k b)) μ_alg :=
        ((hgEst_int (k b)).sub (integrable_const (gMean (k b)))).aestronglyMeasurable
      have heq := integral_eval_pi_eq b hm
      rw [heq, integral_sub (hgEst_int (k b)) (integrable_const (gMean (k b))),
        integral_const, probReal_univ, one_smul, sub_self]
    simp_rw [hterm, Finset.sum_const_zero, smul_zero]
  refine ⟨fun p ↦ ?_, fun p ↦ norm_miniBatchGradEst_sub_le hB he_i p.1, hξ_prod_mem, ?_, ?_⟩
  · simp only [e, ξ, G, miniBatchGradEst_apply]
    have hs : ∑ b : Fin B, (gMean (p.1 b) - gBar (p.1 b)) + ∑ b : Fin B, gBar (p.1 b) +
        ∑ b : Fin B, (gEst (p.1 b) (p.2 b) - gMean (p.1 b)) =
        ∑ b : Fin B, gEst (p.1 b) (p.2 b) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by abel
    have halg : G + (B : ℝ)⁻¹ • ∑ b : Fin B, (gMean (p.1 b) - gBar (p.1 b)) +
        (((B : ℝ)⁻¹ • ∑ b : Fin B, gBar (p.1 b) - G) +
          (B : ℝ)⁻¹ • ∑ b : Fin B, (gEst (p.1 b) (p.2 b) - gMean (p.1 b))) =
        (B : ℝ)⁻¹ • (∑ b : Fin B, (gMean (p.1 b) - gBar (p.1 b)) + ∑ b : Fin B, gBar (p.1 b) +
          ∑ b : Fin B, (gEst (p.1 b) (p.2 b) - gMean (p.1 b))) := by
      simp only [smul_add]; abel
    rw [halg, hs]
  · rw [integral_prod _ hξ_prod_int]
    have hinner : ∀ k : Fin B → Fin M,
        ∫ ω, ((miniBatchGradEst (fun b ↦ gBar (k b)) - G) +
          miniBatchGradEst fun b ↦ gEst (k b) (ω b) - gMean (k b)) ∂ρ_a =
          miniBatchGradEst (fun b ↦ gBar (k b)) - G := fun k ↦ by
      rw [integral_add (integrable_const _) ((hv_mem k).integrable one_le_two),
        integral_const, probReal_univ, one_smul, hξ_in_zero k, add_zero]
    simp_rw [ξ, hinner]
    rw [integral_sub (Integrable.of_finite) (integrable_const G), integral_const,
      probReal_univ, one_smul]
    simp only [miniBatchGradEst_apply, G]
    rw [integral_withoutReplacementBatchLaw_mean hB hBM gBar, sub_self]
  · have hMB : 0 ≤ (M : ℝ) - B := sub_nonneg.mpr (Nat.cast_le.mpr hBM)
    have hnn : 0 ≤ 2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ) := by
      rw [outerTaskVariance_apply]; positivity
    rw [Real.sq_sqrt hnn, integral_prod _ hξ_sq_int]
    have hslice : ∀ k : Fin B → Fin M,
        ∫ ω, ‖(miniBatchGradEst (fun b ↦ gBar (k b)) - G) +
            miniBatchGradEst fun b ↦ gEst (k b) (ω b) - gMean (k b)‖ ^ 2 ∂ρ_a ≤
          ‖miniBatchGradEst (fun b ↦ gBar (k b)) - G‖ ^ 2 + σ_in ^ 2 / (B : ℝ) := fun k ↦ by
      set t : H := miniBatchGradEst (fun b ↦ gBar (k b)) - G
      let u : Fin B → Ω_alg → H := fun b s ↦ gEst (k b) s - gMean (k b)
      let v : (Fin B → Ω_alg) → H := fun ω ↦ miniBatchGradEst fun b ↦ u b (ω b)
      have hv_int : Integrable v ρ_a := (hv_mem k).integrable one_le_two
      have hv_sq_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ρ_a := (hv_mem k).norm.integrable_sq
      have htv_base : Integrable (fun ω ↦ ⟪t, v ω⟫) ρ_a :=
        ⟨(aestronglyMeasurable_const (b := t)).inner hv_int.aestronglyMeasurable,
          HasFiniteIntegral.mono' (hv_int.norm.const_mul ‖t‖).hasFiniteIntegral
            (Filter.Eventually.of_forall fun ω ↦ abs_real_inner_le_norm t (v ω))⟩
      have htv_int : Integrable (fun ω ↦ 2 * ⟪t, v ω⟫) ρ_a := htv_base.const_mul 2
      have hadd1 := integral_add ((integrable_const (‖t‖ ^ 2)).add htv_int) hv_sq_int
      have hadd2 := integral_add (integrable_const (‖t‖ ^ 2)) htv_int
      have hlin : ∫ ω, (2 * ⟪t, v ω⟫) ∂ρ_a = 0 := by
        rw [integral_const_mul, integral_inner hv_int t,
          show ∫ ω, v ω ∂ρ_a = 0 from hξ_in_zero k, inner_zero_right, mul_zero]
      have hbase : ∫ ω, ‖t + v ω‖ ^ 2 ∂ρ_a = ‖t‖ ^ 2 + ∫ ω, ‖v ω‖ ^ 2 ∂ρ_a := by
        have hpt : (fun ω ↦ ‖t + v ω‖ ^ 2) =
            (fun ω ↦ (‖t‖ ^ 2 + 2 * ⟪t, v ω⟫) + ‖v ω‖ ^ 2) :=
          funext fun ω ↦ norm_add_sq_real t (v ω)
        rw [hpt]
        have heq1 : ∫ ω, (‖t‖ ^ 2 + 2 * ⟪t, v ω⟫ + ‖v ω‖ ^ 2) ∂ρ_a =
            (∫ ω, (‖t‖ ^ 2 + 2 * ⟪t, v ω⟫) ∂ρ_a) + ∫ ω, ‖v ω‖ ^ 2 ∂ρ_a := hadd1
        have heq2 : ∫ ω, (‖t‖ ^ 2 + 2 * ⟪t, v ω⟫) ∂ρ_a =
            (∫ ω, ‖t‖ ^ 2 ∂ρ_a) + ∫ ω, 2 * ⟪t, v ω⟫ ∂ρ_a := hadd2
        rw [heq1, heq2, integral_const, probReal_univ, smul_eq_mul, one_mul, hlin, add_zero]
      have hv_sq : ∀ ω : Fin B → Ω_alg, ‖v ω‖ ^ 2 =
          ((B : ℝ) ^ 2)⁻¹ * ∑ b₁ : Fin B, ∑ b₂ : Fin B, ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫ := fun ω ↦ by
        rw [show v ω = (B : ℝ)⁻¹ • ∑ b : Fin B, u b (ω b) from miniBatchGradEst_apply _, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le), mul_pow, inv_pow,
          ← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum]
      have hu_s_mem : ∀ b : Fin B, MemLp (u b) 2 μ_alg := fun b ↦
        (hgEst_mem (k b)).sub (memLp_const _)
      have hu_s_int : ∀ b : Fin B, Integrable (u b) μ_alg := fun b ↦
        (hu_s_mem b).integrable one_le_two
      have hu_pair_int : ∀ b₁ b₂ : Fin B,
          Integrable (fun ω : Fin B → Ω_alg ↦ ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫) ρ_a := fun b₁ b₂ ↦ by
        have h1 : MemLp (fun ω : Fin B → Ω_alg ↦ u b₁ (ω b₁)) 2 ρ_a := hu_mem k b₁
        have h2 : MemLp (fun ω : Fin B → Ω_alg ↦ u b₂ (ω b₂)) 2 ρ_a := hu_mem k b₂
        have hm : AEStronglyMeasurable (fun ω : Fin B → Ω_alg ↦ ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫) ρ_a :=
          h1.aestronglyMeasurable.inner h2.aestronglyMeasurable
        refine ⟨hm, ?_⟩
        have hdom : Integrable (fun ω : Fin B → Ω_alg ↦
            1 / 2 * ‖u b₁ (ω b₁)‖ ^ 2 + 1 / 2 * ‖u b₂ (ω b₂)‖ ^ 2) ρ_a :=
          (h1.norm.integrable_sq.const_mul (1 / 2)).add
            (h2.norm.integrable_sq.const_mul (1 / 2))
        refine HasFiniteIntegral.mono' hdom.hasFiniteIntegral
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        have hcs : |⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫| ≤ ‖u b₁ (ω b₁)‖ * ‖u b₂ (ω b₂)‖ :=
          abs_real_inner_le_norm _ _
        nlinarith [sq_nonneg (‖u b₁ (ω b₁)‖ - ‖u b₂ (ω b₂)‖)]
      have hdiag : ∀ b : Fin B, ∫ ω, ⟪u b (ω b), u b (ω b)⟫ ∂ρ_a ≤ σ_in ^ 2 := fun b ↦ by
        have hm : AEStronglyMeasurable (fun s ↦ ⟪u b s, u b s⟫) μ_alg :=
          (hu_s_mem b).aestronglyMeasurable.inner (hu_s_mem b).aestronglyMeasurable
        have heq := integral_eval_pi_eq b hm
        rw [heq]
        simpa only [real_inner_self_eq_norm_sq] using hvar_in (k b)
      have hoff : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
          ∫ ω, ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫ ∂ρ_a = 0 := fun b₁ b₂ hne ↦ by
        have hprod_int : Integrable (fun q : Ω_alg × Ω_alg ↦ ⟪u b₁ q.1, u b₂ q.2⟫)
            (μ_alg.prod μ_alg) := by
          have h1 : MemLp (fun q : Ω_alg × Ω_alg ↦ u b₁ q.1) 2 (μ_alg.prod μ_alg) :=
            (hu_s_mem b₁).comp_measurePreserving measurePreserving_fst
          have h2 : MemLp (fun q : Ω_alg × Ω_alg ↦ u b₂ q.2) 2 (μ_alg.prod μ_alg) :=
            (hu_s_mem b₂).comp_measurePreserving measurePreserving_snd
          have hm : AEStronglyMeasurable (fun q : Ω_alg × Ω_alg ↦ ⟪u b₁ q.1, u b₂ q.2⟫)
              (μ_alg.prod μ_alg) :=
            h1.aestronglyMeasurable.inner h2.aestronglyMeasurable
          refine ⟨hm, ?_⟩
          have hdom : Integrable (fun q : Ω_alg × Ω_alg ↦
              1 / 2 * ‖u b₁ q.1‖ ^ 2 + 1 / 2 * ‖u b₂ q.2‖ ^ 2) (μ_alg.prod μ_alg) :=
            (h1.norm.integrable_sq.const_mul (1 / 2)).add
              (h2.norm.integrable_sq.const_mul (1 / 2))
          refine HasFiniteIntegral.mono' hdom.hasFiniteIntegral
            (Filter.Eventually.of_forall fun q ↦ ?_)
          rw [Real.norm_eq_abs]
          have hcs : |⟪u b₁ q.1, u b₂ q.2⟫| ≤ ‖u b₁ q.1‖ * ‖u b₂ q.2‖ :=
            abs_real_inner_le_norm _ _
          nlinarith [sq_nonneg (‖u b₁ q.1‖ - ‖u b₂ q.2‖)]
        have heq_pair := integral_eval_pair_pi_eq hne hprod_int.aestronglyMeasurable
        dsimp only at heq_pair
        rw [heq_pair, integral_prod _ hprod_int]
        have hu_zero : ∀ s₁ : Ω_alg, ∫ s₂ : Ω_alg, ⟪u b₁ s₁, u b₂ s₂⟫ ∂μ_alg = 0 := fun s₁ ↦ by
          rw [integral_inner (hu_s_int b₂) (u b₁ s₁)]
          have hzero : ∫ s₂ : Ω_alg, u b₂ s₂ ∂μ_alg = 0 := by
            simp only [u]
            rw [integral_sub (hgEst_int (k b₂)) (integrable_const _), integral_const,
              probReal_univ, one_smul, sub_self]
          rw [hzero, inner_zero_right]
        simp_rw [hu_zero, integral_zero]
      have hv_int_sq : ∫ ω, ‖v ω‖ ^ 2 ∂ρ_a ≤ σ_in ^ 2 / (B : ℝ) := by
        simp_rw [hv_sq]
        have hrow_int : ∀ b₁ : Fin B,
            Integrable (fun ω : Fin B → Ω_alg ↦ ∑ b₂ : Fin B, ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫) ρ_a :=
          fun b₁ ↦ (memLp_finset_sum Finset.univ fun b₂ _ ↦
            memLp_one_iff_integrable.mpr (hu_pair_int b₁ b₂)).integrable (le_refl 1)
        rw [integral_const_mul, integral_finsetSum _ (fun b₁ _ ↦ hrow_int b₁)]
        simp_rw [integral_finsetSum _ (fun b₂ _ ↦ hu_pair_int _ b₂)]
        have hrow : ∀ b₁ : Fin B,
            ∑ b₂ : Fin B, ∫ ω, ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫ ∂ρ_a ≤ σ_in ^ 2 := fun b₁ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁)]
          have hrest : ∑ b₂ ∈ (Finset.univ : Finset (Fin B)).erase b₁,
              ∫ ω, ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫ ∂ρ_a = 0 :=
            Finset.sum_eq_zero fun b₂ hb₂ ↦ hoff b₁ b₂ (Finset.mem_erase.mp hb₂).1.symm
          rw [hrest, add_zero]; exact hdiag b₁
        calc ((B : ℝ) ^ 2)⁻¹ * ∑ b₁ : Fin B, ∑ b₂ : Fin B,
                ∫ ω, ⟪u b₁ (ω b₁), u b₂ (ω b₂)⟫ ∂ρ_a
            ≤ ((B : ℝ) ^ 2)⁻¹ * ∑ _b₁ : Fin B, σ_in ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b₁ _ ↦ hrow b₁) (by positivity)
          _ = σ_in ^ 2 / (B : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hB_ne]
      linarith
    have hvar_b := integral_withoutReplacementBatchLaw_norm_sub_sq_le hB hBM gBar hvar_task
    have hadd_b : ∫ k : Fin B → Fin M,
        (‖miniBatchGradEst (fun b ↦ gBar (k b)) - G‖ ^ 2 + σ_in ^ 2 / (B : ℝ)) ∂ρ_b =
        (∫ k : Fin B → Fin M, ‖miniBatchGradEst (fun b ↦ gBar (k b)) - G‖ ^ 2 ∂ρ_b) +
          σ_in ^ 2 / (B : ℝ) := by
      rw [integral_add Integrable.of_finite (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hmono := integral_mono (Integrable.of_finite (μ := ρ_b))
      (Integrable.of_finite (μ := ρ_b)) hslice
    have hvar_b' : ∫ k : Fin B → Fin M, ‖miniBatchGradEst (fun b ↦ gBar (k b)) - G‖ ^ 2 ∂ρ_b ≤
        2 * outerTaskVariance M B ζ := by
      rw [outerTaskVariance_apply]
      simpa only [miniBatchGradEst_apply, G] using hvar_b
    linarith

/-- Joint `IsMinL0L1Smooth` and positive zeroth-order modulus setup for `bmamlObj f fHat lam`
under `TrainRegularity`, `TestRegularity`, `2 * LHat₁ ≤ lam`, `HasTaskSimilarity`, and
`0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ`. -/
theorem bmaml_minL0L1_setup {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam ζ : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) :
    IsMinL0L1Smooth (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
        (smoothConstL1 LHat₂ lam) (bmamlObj f fHat lam) ∧
      0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ :=
  ⟨isMinL0L1Smooth_bmamlObj hM htrain htest hlam_pos hlam hsim, hL₀_sm⟩

/-- Specialization of `batch_metaGrad_decomposition` to `bmamlObj f fHat lam` under
`HasTaskSimilarity`. -/
theorem bmaml_batch_grad_decomp {B M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ ζ b : ℝ}
    {f fHat : Fin M → H → ℝ} (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hsim : HasTaskSimilarity f fHat lam ζ) (gTask : Fin M → H) (θ : H)
    (hbias : ∀ i, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ - gTask i‖ ≤ b) :
    let G := gradient (bmamlObj f fHat lam) θ
    let e := fun k : Fin B → Fin M ↦ miniBatchGradEst fun b' ↦
      gTask (k b') - gradient (bmamlTaskObj (f (k b')) (fHat (k b')) lam) θ
    let ξ := fun k : Fin B → Fin M ↦
      miniBatchGradEst (fun b' ↦ gradient (bmamlTaskObj (f (k b')) (fHat (k b')) lam) θ) - G
    (∀ k, miniBatchGradEst (fun b' ↦ gTask (k b')) = G + e k + ξ k) ∧
      (∀ k, ‖e k‖ ≤ b) ∧
      (∫ k, ξ k ∂(withoutReplacementBatchLaw B M) = 0) ∧
      (∫ k, ‖ξ k‖ ^ 2 ∂(withoutReplacementBatchLaw B M) ≤
        (Real.sqrt (2 * outerTaskVariance M B ζ)) ^ 2) := by
  have hg := gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) θ
  have hvar : (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
      ((M : ℝ)⁻¹ • ∑ j : Fin M, gradient (bmamlTaskObj (f j) (fHat j) lam) θ)‖ ^ 2 ≤ ζ ^ 2 := by
    rw [← hg]; exact ((hasTaskSimilarity_iff f fHat lam ζ).mp hsim).2 θ
  simpa only [hg] using batch_metaGrad_decomposition hB hBM gTask
    (fun i ↦ gradient (bmamlTaskObj (f i) (fHat i) lam) θ)
    (fun i ↦ by rw [norm_sub_rev]; exact hbias i) hvar

/-- Specialization of `stochInner_metaGrad_decomposition` to `bmamlObj f fHat lam` under
`HasTaskSimilarity` on an arbitrary probability space `(Ω_alg, μ_alg)`. -/
theorem bmaml_stochInner_grad_decomp {B M : ℕ} {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam μ ζ σ_in b : ℝ} {f fHat : Fin M → H → ℝ} (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hsim : HasTaskSimilarity f fHat lam ζ) (gEst : Fin M → Ω_alg → H) (θ : H)
    (hgEst_mem : ∀ i, MemLp (gEst i) 2 μ_alg)
    (hbias : ∀ i, (∫ s, ‖gEst i s - gradient (bmamlTaskObj (f i) (fHat i) lam) θ‖ ∂μ_alg) ≤ b)
    (hvar_in : ∀ i, (∫ s, ‖gEst i s - ∫ u, gEst i u ∂μ_alg‖ ^ 2 ∂μ_alg) ≤ σ_in ^ 2) :
    let G := gradient (bmamlObj f fHat lam) θ
    let gMean := fun i : Fin M ↦ ∫ u, gEst i u ∂μ_alg
    let e := fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦
      miniBatchGradEst fun b' ↦ gMean (p.1 b') -
        gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ
    let ξ := fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦
      (miniBatchGradEst (fun b' ↦
          gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ) - G) +
        miniBatchGradEst fun b' ↦ gEst (p.1 b') (p.2 b') - gMean (p.1 b')
    (∀ p, miniBatchGradEst (fun b' ↦ gEst (p.1 b') (p.2 b')) = G + e p + ξ p) ∧
      (∀ p, ‖e p‖ ≤ b) ∧
      MemLp ξ 2 ((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) ∧
      (∫ p, ξ p ∂((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) = 0) ∧
      (∫ p, ‖ξ p‖ ^ 2
          ∂((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) ≤
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) ^ 2) := by
  have hg := gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) θ
  have hvar : (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
      ((M : ℝ)⁻¹ • ∑ j : Fin M, gradient (bmamlTaskObj (f j) (fHat j) lam) θ)‖ ^ 2 ≤ ζ ^ 2 := by
    rw [← hg]; exact ((hasTaskSimilarity_iff f fHat lam ζ).mp hsim).2 θ
  simpa only [hg] using stochInner_metaGrad_decomposition hB hBM (μ_alg := μ_alg) gEst
    (fun i ↦ gradient (bmamlTaskObj (f i) (fHat i) lam) θ) hgEst_mem hbias hvar_in hvar

end Complete
end Decomposition

end Papers.arxiv_2409_03682
