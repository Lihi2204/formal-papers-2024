module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Obuchi, Toshiyuki Tanaka, "When
   resampling/reweighting improves feature learning in imbalanced classification?: A toy-model
   study", arXiv:2409.05598 (v1), https://arxiv.org/abs/2409.05598v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ConsensusBased.WeightedCovariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2409_05598.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Simplified Multiclass Model for `arxiv-2409.05598`

Formalization of Section 3.6 (Eqs. (39)–(48)): one-dimensional multiclass feature model,
weighted variance-maximization loss, weighted sample/noise/cross covariance symmetry and
decomposition, expectation and MSE of diagonal and off-diagonal entries of `weightedNoiseCovMatrix`
and `weightedCrossCovMatrix`, sharp `M ≥ 4` uniform-weight minimization (with `M = 2, 3`
counterexamples), and zero-MSE limits as `∑ μ, s μ ^ 2 → 0`. Spectral eigenvector
characterization and overlap convergence `m^2 → 1` appear in `MulticlassOverlap.lean`.

## Source correspondence

- `paper_ver1_submitarXiv_finalver_20250423.tex`: Section 3.6, lines 1129–1198, Eqs. (39)–(48).

Minimization of `mseWeightPoly s` under `∑ μ, s μ = 1` (even restricted to `∀ μ, 0 ≤ s μ`) fails at
`M = 2` (`s = ![3/4, 1/4]`) and `M = 3` (`s = ![2/3, 1/6, 1/6]`), while holding strictly with
unique uniform minimizer for all `M ≥ 4`; see `Papers/arxiv_2409_05598/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_05598

/-! ### Section 1: Definitions (Eqs. 39–48) -/

/-- Multiclass data sample `x_μ = (t_μ / √N) w_0 + ξ_μ` from Eq. (39). -/
noncomputable def multiclassSample {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := (t / Real.sqrt N) • w₀ + ξ
lemma multiclassSample_def {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    multiclassSample w₀ t ξ = (t / Real.sqrt N) • w₀ + ξ := by rfl
@[simp] lemma multiclassSample_apply {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    multiclassSample w₀ t ξ i = (t / Real.sqrt N) * w₀ i + ξ i := by simp [multiclassSample_def]

/-- Sample-wise weighted mean `f̄ = ∑ μ, s_μ • f_μ` with weights `s`. -/
noncomputable def weightedMean {α : Type*} [AddCommMonoid α] [Module ℝ α] {M : ℕ}
    (s : Fin M → ℝ) (f : Fin M → α) : α := ∑ μ : Fin M, s μ • f μ
lemma weightedMean_def {α : Type*} [AddCommMonoid α] [Module ℝ α] {M : ℕ} (s : Fin M → ℝ)
    (f : Fin M → α) : weightedMean s f = ∑ μ : Fin M, s μ • f μ := by rfl
@[simp] lemma weightedMean_eval {N M : ℕ} (s : Fin M → ℝ)
    (f : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    weightedMean s f i = weightedMean s (fun μ ↦ f μ i) := by
  change (WithLp.ofLp (∑ μ : Fin M, s μ • f μ)) i = ∑ μ : Fin M, s μ * (f μ).ofLp i
  rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl

/-- Unsupervised variance-maximization loss `H(w) = -∑ μ, s_μ (⟨w, x_μ⟩ - h̄)^2` (Eq. 40). -/
noncomputable def multiclassLoss {N M : ℕ} (s : Fin M → ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -∑ μ : Fin M, s μ * (⟪w, x μ⟫_ℝ - weightedMean s (fun ν ↦ ⟪w, x ν⟫_ℝ)) ^ 2
lemma multiclassLoss_def {N M : ℕ} (s : Fin M → ℝ) (x : Fin M → EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) : multiclassLoss s x w =
      -∑ μ : Fin M, s μ * (⟪w, x μ⟫_ℝ - weightedMean s (fun ν ↦ ⟪w, x ν⟫_ℝ)) ^ 2 := by rfl

/-- Weighted sample covariance matrix `A = ∑ μ, s_μ (x_μ - x̄)(x_μ - x̄)^T` (Eq. 41),
defined via `WeightedCovariance.weightedCovariance`. -/
noncomputable abbrev weightedSampleCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  WeightedCovariance.weightedCovariance s x
lemma weightedSampleCovMatrix_def {N M : ℕ} (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    weightedSampleCovMatrix s x = WeightedCovariance.weightedCovariance s x := by rfl
lemma weightedSampleCovMatrix_apply {N M : ℕ} (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    weightedSampleCovMatrix s x i j = ∑ μ : Fin M, s μ * ((x μ i -
      weightedMean s (fun ν ↦ x ν i)) * (x μ j - weightedMean s (fun ν ↦ x ν j))) := by
  simp only [WeightedCovariance.weightedCovariance_apply, WeightedCovariance.weightedMean_apply,
    weightedMean_def, smul_eq_mul, mul_assoc]

/-- Weighted label variance `τ = \overline{t^2} - (\overline{t})^2` from Eq. (44). -/
noncomputable def weightedLabelVar {M : ℕ} (s t : Fin M → ℝ) : ℝ :=
  weightedMean s (fun μ ↦ t μ ^ 2) - weightedMean s t ^ 2
lemma weightedLabelVar_def {M : ℕ} (s t : Fin M → ℝ) :
    weightedLabelVar s t = weightedMean s (fun μ ↦ t μ ^ 2) - weightedMean s t ^ 2 := by rfl

/-- Weighted noise covariance matrix `\hat{Σ} = \overline{ξ ξ^T} - \overline{ξ} \overline{ξ}^T`
from Eq. (45). -/
noncomputable def weightedNoiseCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
  weightedMean s (fun μ ↦ ξ μ i * ξ μ j) -
    weightedMean s (fun μ ↦ ξ μ i) * weightedMean s (fun μ ↦ ξ μ j)
lemma weightedNoiseCovMatrix_def {N M : ℕ} (s : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) : weightedNoiseCovMatrix s ξ = Matrix.of fun i j ↦
      weightedMean s (fun μ ↦ ξ μ i * ξ μ j) -
        weightedMean s (fun μ ↦ ξ μ i) * weightedMean s (fun μ ↦ ξ μ j) := by rfl
@[simp] lemma weightedNoiseCovMatrix_apply {N M : ℕ} (s : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin N) : weightedNoiseCovMatrix s ξ i j =
      weightedMean s (fun μ ↦ ξ μ i * ξ μ j) -
        weightedMean s (fun μ ↦ ξ μ i) * weightedMean s (fun μ ↦ ξ μ j) := by rfl

/-- Weighted cross-covariance matrix `R` between signal and noise from Eq. (46). -/
noncomputable def weightedCrossCovMatrix (N : ℕ) {M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ) (ξ : Fin M → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  let c := weightedMean s (fun μ ↦ t μ • ξ μ) - weightedMean s t • weightedMean s ξ
  Matrix.of fun i j ↦ (c i * w₀ j + w₀ i * c j) / Real.sqrt N
lemma weightedCrossCovMatrix_def (N : ℕ) {M : ℕ} (s : Fin M → ℝ) (w₀ : EuclideanSpace ℝ (Fin N))
    (t : Fin M → ℝ) (ξ : Fin M → EuclideanSpace ℝ (Fin N)) : weightedCrossCovMatrix N s w₀ t ξ =
      let c := weightedMean s (fun μ ↦ t μ • ξ μ) - weightedMean s t • weightedMean s ξ
      Matrix.of fun i j ↦ (c i * w₀ j + w₀ i * c j) / Real.sqrt N := by rfl
@[simp] lemma weightedCrossCovMatrix_apply (N : ℕ) {M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ) (ξ : Fin M → EuclideanSpace ℝ (Fin N))
    (i j : Fin N) : weightedCrossCovMatrix N s w₀ t ξ i j =
      ((weightedMean s (fun μ ↦ t μ * ξ μ i) -
          weightedMean s t * weightedMean s (fun μ ↦ ξ μ i)) * w₀ j +
        w₀ i * (weightedMean s (fun μ ↦ t μ * ξ μ j) -
          weightedMean s t * weightedMean s (fun μ ↦ ξ μ j))) / Real.sqrt N := by
  simp [weightedCrossCovMatrix_def, weightedMean_def]

/-- Weight polynomial appearing in the Eq. (48) MSE formula. -/
noncomputable def mseWeightPoly {M : ℕ} (s : Fin M → ℝ) : ℝ :=
  3 * (∑ μ : Fin M, s μ ^ 2) ^ 2 - 4 * ∑ μ : Fin M, s μ ^ 3 + 2 * ∑ μ : Fin M, s μ ^ 2
lemma mseWeightPoly_def {M : ℕ} (s : Fin M → ℝ) : mseWeightPoly s =
    3 * (∑ μ : Fin M, s μ ^ 2) ^ 2 - 4 * ∑ μ : Fin M, s μ ^ 3 + 2 * ∑ μ : Fin M, s μ ^ 2 := by
  rfl

/-! ### Section 2: Quadratic form and covariance decomposition (Eqs. 40–46) -/

/-- Centered-vs-uncentered covariance identity (Eq. 41): when `∑ μ, s μ = 1`,
`A = \overline{x x^T} - \overline{x} \overline{x}^T`. -/
theorem weightedSampleCovMatrix_eq_uncentered {N M : ℕ} {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    weightedSampleCovMatrix s x = weightedNoiseCovMatrix s x := by
  ext i j; simp only [weightedSampleCovMatrix_apply, weightedNoiseCovMatrix_apply,
    weightedMean_def, smul_eq_mul]
  let mx := ∑ ν : Fin M, s ν * x ν i; let my := ∑ ν : Fin M, s ν * x ν j
  rw [show ∑ μ : Fin M, s μ * ((x μ i - mx) * (x μ j - my)) = (∑ μ, s μ * (x μ i * x μ j)) -
      my * mx - mx * my + (mx * my) * ∑ μ, s μ by
    simp_rw [show ∀ μ, s μ * ((x μ i - mx) * (x μ j - my)) = s μ * (x μ i * x μ j) -
        my * (s μ * x μ i) - mx * (s μ * x μ j) + (mx * my) * s μ from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl, hs]; ring

/-- Eq. (40): `H(w) = -w^T A w` (holds unconditionally for `A = weightedSampleCovMatrix s x`). -/
theorem multiclassLoss_eq_neg_quadForm {N M : ℕ} (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin N)) :
    multiclassLoss s x w = -(w.ofLp ⬝ᵥ (weightedSampleCovMatrix s x *ᵥ w.ofLp)) := by
  rw [multiclassLoss_def]; congr 1
  let d : Fin M → Fin N → ℝ := fun μ i ↦ x μ i - weightedMean s (fun ν ↦ x ν i)
  have hinner (μ : Fin M) : ⟪w, x μ⟫_ℝ - weightedMean s (fun ν ↦ ⟪w, x ν⟫_ℝ) =
      ∑ i : Fin N, w i * d μ i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      weightedMean_def, smul_eq_mul, d, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun ν i ↦ s ν * (x ν i * w i))]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hinner, sq, Finset.sum_mul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, weightedSampleCovMatrix_apply, d,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Eqs. (42)–(46): decomposition `A = (τ / N) w_0 w_0^T + \hat{Σ} + R`. -/
theorem weightedSampleCovMatrix_decomp {N M : ℕ} {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) :
    weightedSampleCovMatrix s (fun μ ↦ multiclassSample w₀ (t μ) (ξ μ)) =
      (weightedLabelVar s t / N) • Matrix.of (fun i j ↦ w₀ i * w₀ j) +
        weightedNoiseCovMatrix s ξ + weightedCrossCovMatrix N s w₀ t ξ := by
  rw [weightedSampleCovMatrix_eq_uncentered hs]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    weightedNoiseCovMatrix_apply, weightedCrossCovMatrix_apply, weightedLabelVar_def,
    multiclassSample_apply, weightedMean_def]
  have hsqrt : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hlin (k : Fin N) : ∑ μ : Fin M, s μ * (t μ / Real.sqrt N * w₀ k + ξ μ k) =
      (∑ μ : Fin M, s μ * t μ) / Real.sqrt N * w₀ k + ∑ μ : Fin M, s μ * ξ μ k := by
    simp_rw [show ∀ μ, s μ * (t μ / Real.sqrt N * w₀ k + ξ μ k) =
      (s μ * t μ) * (w₀ k / Real.sqrt N) + s μ * ξ μ k from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  simp_rw [show ∀ μ, s μ * ((t μ / Real.sqrt N * w₀ i + ξ μ i) *
      (t μ / Real.sqrt N * w₀ j + ξ μ j)) = (s μ * t μ ^ 2) * (w₀ i * w₀ j /
      (Real.sqrt N * Real.sqrt N)) + s μ * (ξ μ i * ξ μ j) + (s μ * (t μ * ξ μ i)) *
      (w₀ j / Real.sqrt N) + (s μ * (t μ * ξ μ j)) * (w₀ i / Real.sqrt N) from fun _ ↦ by
      ring, Finset.sum_add_distrib, ← Finset.sum_mul, hlin, hsqrt]
  rw [show ∀ a b c : ℝ, (a / Real.sqrt N * w₀ i + b) * (a / Real.sqrt N * w₀ j + c) =
    a ^ 2 / (Real.sqrt N * Real.sqrt N) * (w₀ i * w₀ j) + b * c +
      ((a * b) * w₀ j + w₀ i * (a * c)) / Real.sqrt N from fun _ _ _ ↦ by ring, hsqrt]; ring

/-! ### Section 3: Gaussian noise expectations and exact MSE (Eq. 48) -/

private noncomputable abbrev gPi (M : ℕ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
private noncomputable abbrev nPi (N M : ℕ) (σ : ℝ) :=
  Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ

private lemma memLp_two_mul {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 4 ν) (hg : MemLp g 4 ν) : MemLp (fun a ↦ f a * g a) 2 ν := by
  simpa [Pi.mul_def] using hf.mul (hpqr := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩) hg
private lemma integrable_mul_two {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun a ↦ f a * g a) ν := by
  simpa [Pi.mul_def] using memLp_one_iff_integrable.mp
    (hf.mul (hpqr := ⟨by rw [ENNReal.HolderConjugate.inv_add_inv_eq_one, inv_one]⟩) hg)
private lemma memLp_finsetSum {ι α : Type*} [MeasurableSpace α] {ν : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p ν) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) p ν := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_mul_sum {ι₁ ι₂ α : Type*} [MeasurableSpace α] {ν : Measure α}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (a : ι₁ → ℝ) (b : ι₂ → ℝ) (f : ι₁ → α → ℝ)
    (g : ι₂ → α → ℝ) (hf : ∀ i ∈ s₁, MemLp (f i) 2 ν) (hg : ∀ j ∈ s₂, MemLp (g j) 2 ν) :
    ∫ z : α, (∑ i ∈ s₁, a i * f i z) * (∑ j ∈ s₂, b j * g j z) ∂ν =
      ∑ i ∈ s₁, ∑ j ∈ s₂, (a i * b j) * ∫ z : α, f i z * g j z ∂ν := by
  have hint (i) (hi : i ∈ s₁) (j) (hj : j ∈ s₂) :=
    (integrable_mul_two (hf i hi) (hg j hj)).const_mul (a i * b j)
  rw [show (fun z : α ↦ (∑ i ∈ s₁, a i * f i z) * (∑ j ∈ s₂, b j * g j z)) =
      fun z ↦ ∑ i ∈ s₁, ∑ j ∈ s₂, (a i * b j) * (f i z * g j z) from funext fun _ ↦ by
        rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum s₁ fun i hi ↦ MeasureTheory.integrable_finsetSum s₂ (hint i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ (integral_finsetSum s₂ (hint i hi)).trans
    (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _)

private lemma integral_sub_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ z : α, (f z - g z) ^ 2 ∂ν =
      (∫ z, f z ^ 2 ∂ν) - 2 * (∫ z, f z * g z ∂ν) + ∫ z, g z ^ 2 ∂ν := by
  have hf2 : Integrable (fun z ↦ f z ^ 2) ν := by simpa [sq] using integrable_mul_two hf hf
  have hfg : Integrable (fun z ↦ 2 * (f z * g z)) ν := (integrable_mul_two hf hg).const_mul 2
  have h1 : Integrable (fun z ↦ f z ^ 2 - 2 * (f z * g z)) ν := hf2.sub hfg
  rw [show (fun z ↦ (f z - g z) ^ 2) = fun z ↦ (f z ^ 2 - 2 * (f z * g z)) + g z ^ 2 from
    funext fun _ ↦ by ring, integral_add h1 (by simpa [sq] using integrable_mul_two hg hg),
    integral_sub hf2 hfg, integral_const_mul]

private lemma integral_sq_stdGaussianReal : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
private lemma integral_sq_sub_one_stdGaussianReal :
    ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [sq] using integrable_mul_two (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  rw [integral_sub hi2 (integrable_const 1), integral_sq_stdGaussianReal]; simp
private lemma integral_sq_sub_one_sq_stdGaussianReal :
    ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have hm2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
    simpa [sq] using memLp_two_mul (memLp_id_gaussianReal 4) (memLp_id_gaussianReal 4)
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
  rw [integral_sub_sq hm2 (memLp_const 1),
    show (fun x : ℝ ↦ (x ^ 2) ^ 2) = (· ^ 4) from funext fun _ ↦ by ring, h4,
    show (fun x : ℝ ↦ x ^ 2 * 1) = (· ^ 2) from funext fun _ ↦ mul_one _,
    integral_sq_stdGaussianReal]; simp; norm_num

private lemma memLp_eval_gPi {M : ℕ} (μ : Fin M) (p : ℝ≥0) :
    MemLp (fun z : Fin M → ℝ ↦ z μ) p (gPi M) :=
  (memLp_id_gaussianReal p).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) μ)
private lemma memLp_two_eval_mul_gPi {M : ℕ} (μ ρ : Fin M) :
    MemLp (fun z : Fin M → ℝ ↦ z μ * z ρ) 2 (gPi M) :=
  memLp_two_mul (memLp_eval_gPi μ 4) (memLp_eval_gPi ρ 4)
private lemma memLp_two_eval_sq_gPi {M : ℕ} (μ : Fin M) :
    MemLp (fun z : Fin M → ℝ ↦ z μ ^ 2) 2 (gPi M) := by
  simpa [sq] using memLp_two_eval_mul_gPi μ μ

private lemma integral_comp_eval_gPi {M : ℕ} (μ : Fin M) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ z : Fin M → ℝ, f (z μ) ∂gPi M = ∫ x : ℝ, f x ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) μ
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hf.aestronglyMeasurable)]
private lemma integral_update_zero_gPi {M : ℕ} (k : Fin M) (F : (Fin M → ℝ) → ℝ)
    (hF : Integrable F (gPi M)) (c : (Fin M → ℝ) → ℝ) (g : ℝ → ℝ)
    (hg : ∫ y : ℝ, g y ∂gaussianReal 0 1 = 0) (hc : ∀ z y, F (Function.update z k y) = c z * g y) :
    ∫ z : Fin M → ℝ, F z ∂gPi M = 0 := by
  rw [← TauCeti.integral_integral_update_pi _ k hF]
  simp [show ∀ z, (fun y ↦ F (Function.update z k y)) = fun y ↦ c z * g y from fun z ↦
    funext (hc z), integral_const_mul, hg]

private lemma integral_eval_mul_gPi {M : ℕ} (μ ρ : Fin M) :
    ∫ z : Fin M → ℝ, z μ * z ρ ∂gPi M = if μ = ρ then 1 else 0 := by
  by_cases h : μ = ρ
  · subst h; simp only [ite_true, ← sq]
    exact (integral_comp_eval_gPi μ _ (continuous_pow 2)).trans integral_sq_stdGaussianReal
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    exact integral_update_zero_gPi μ _ ((memLp_two_eval_mul_gPi μ ρ).integrable (by simp))
      (fun z ↦ z ρ) id integral_id_gaussianReal fun z y ↦ by simp [Ne.symm h, mul_comm]

private lemma integral_eval_sq_sub_one_mul_gPi {M : ℕ} (α β : Fin M) :
    ∫ z : Fin M → ℝ, (z α ^ 2 - 1) * (z β ^ 2 - 1) ∂gPi M = if α = β then 2 else 0 := by
  have hint := integrable_mul_two
    ((memLp_two_eval_sq_gPi α).sub (memLp_const 1)) ((memLp_two_eval_sq_gPi β).sub (memLp_const 1))
  by_cases h : α = β
  · subst h; simp only [ite_true, ← sq]
    exact (integral_comp_eval_gPi α (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (by fun_prop)).trans
      integral_sq_sub_one_sq_stdGaussianReal
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    exact integral_update_zero_gPi α _ hint (fun z ↦ z β ^ 2 - 1) (fun y : ℝ ↦ y ^ 2 - 1)
      integral_sq_sub_one_stdGaussianReal fun z y ↦ by simp [Ne.symm h, mul_comm]

private lemma integral_eval_sq_sub_one_mul_pair_gPi {M : ℕ} {α μ ρ : Fin M} (hμρ : μ ≠ ρ) :
    ∫ z : Fin M → ℝ, (z α ^ 2 - 1) * (z μ * z ρ) ∂gPi M = 0 := by
  have hint := integrable_mul_two
    ((memLp_two_eval_sq_gPi α).sub (memLp_const 1)) (memLp_two_eval_mul_gPi μ ρ)
  by_cases hμα : μ = α
  · subst hμα; exact integral_update_zero_gPi ρ _ hint (fun z ↦ (z μ ^ 2 - 1) * z μ) id
      integral_id_gaussianReal fun z y ↦ by simp [hμρ]; ring
  · exact integral_update_zero_gPi μ _ hint (fun z ↦ (z α ^ 2 - 1) * z ρ) id
      integral_id_gaussianReal fun z y ↦ by simp [Ne.symm hμα, Ne.symm hμρ]; ring

private lemma integral_eval_four_prod_gPi {M : ℕ} {p q : Fin M × Fin M} (hp : p.1 ≠ p.2) :
    ∫ z : Fin M → ℝ, (z p.1 * z p.2) * (z q.1 * z q.2) ∂gPi M =
      (if q = p then 1 else 0) + (if q = (p.2, p.1) then 1 else 0) := by
  have hint := integrable_mul_two (memLp_two_eval_mul_gPi p.1 p.2) (memLp_two_eval_mul_gPi q.1 q.2)
  have hswap : p ≠ (p.2, p.1) := fun h ↦ hp (congrArg Prod.fst h)
  by_cases hcase : q = p ∨ q = (p.2, p.1)
  · have hsq : (fun z : Fin M → ℝ ↦ (z p.1 * z p.2) * (z q.1 * z q.2)) =
        fun z ↦ z p.1 ^ 2 * z p.2 ^ 2 := by ext z; rcases hcase with rfl | rfl <;> ring
    rw [show (if q = p then (1 : ℝ) else 0) + (if q = (p.2, p.1) then 1 else 0) = 1 by
        rcases hcase with rfl | rfl <;> simp [hswap, hswap.symm],
      hsq, ← TauCeti.integral_integral_update_pi _ p.1 (by simpa [← hsq] using hint)]
    simp_rw [show ∀ z : Fin M → ℝ, (fun y : ℝ ↦ Function.update z p.1 y p.1 ^ 2 *
        Function.update z p.1 y p.2 ^ 2) = fun y ↦ z p.2 ^ 2 * y ^ 2 from fun z ↦
      funext fun _ ↦ by simp [Ne.symm hp, mul_comm], integral_const_mul,
      integral_sq_stdGaussianReal, mul_one]
    simpa [sq] using (integral_eval_mul_gPi p.2 p.2).trans (by simp)
  · push Not at hcase; rw [show (if q = p then (1 : ℝ) else 0) +
      (if q = (p.2, p.1) then 1 else 0) = 0 by simp [hcase.1, hcase.2]]
    by_cases hm : p.1 = q.1 ∨ p.1 = q.2
    · have hne : p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
        rcases hm with h | h <;> refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;> first
          | exact hp (h.trans e.symm) | exact hcase.1 (Prod.ext h.symm e.symm)
          | exact hcase.2 (Prod.ext e.symm h.symm)
      exact integral_update_zero_gPi p.2 _ hint (fun z ↦ z p.1 * (z q.1 * z q.2)) id
        integral_id_gaussianReal fun z y ↦ by simp [hp, hne.1.symm, hne.2.symm]; ring
    · push Not at hm
      exact integral_update_zero_gPi p.1 _ hint (fun z ↦ z p.2 * (z q.1 * z q.2)) id
        integral_id_gaussianReal fun z y ↦ by simp [hp.symm, hm.1.symm, hm.2.symm]; ring

private lemma measurePreserving_pi_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} {μ : Measure α} {ν : Measure β} [SigmaFinite ν] {f : α → β}
    (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (fun (η : Fin M → α) (m : Fin M) ↦ f (η m))
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ ν) :=
  ⟨Measurable.of_eval fun m ↦ hf.measurable.comp (measurable_pi_apply m), by
    have : SigmaFinite (Measure.map f μ) := hf.map_eq ▸ inferInstance
    change (Measure.pi fun _ ↦ μ).map (fun η m ↦ (fun _ ↦ f) m (η m)) = _
    rw [Measure.pi_map_pi fun _ ↦ hf.measurable.aemeasurable]; simp [hf.map_eq]⟩
private lemma mp_pi_smul {N M : ℕ} (σ : ℝ) :
    MeasurePreserving (fun (η : Fin M → EuclideanSpace ℝ (Fin N)) (μ : Fin M) ↦ σ • η μ)
      (Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin N))) (nPi N M σ) :=
  measurePreserving_pi_const
    ⟨(continuous_const_smul σ).measurable, (gaussianNoiseMeasure_def N σ).symm⟩
private lemma mp_pi_coord {N M : ℕ} (i : Fin N) :
    MeasurePreserving (fun (η : Fin M → EuclideanSpace ℝ (Fin N)) (μ : Fin M) ↦ η μ i)
      (Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin N))) (gPi M) :=
  measurePreserving_pi_const ⟨(PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable, by
    simpa [multivariateGaussian_zero_one] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin N))) (S := (1 : Matrix (Fin N) (Fin N) ℝ))
      Matrix.PosSemidef.one (i := i)).map_eq⟩
private lemma integral_gaussianNoise_pi_coord_eq {N M : ℕ} (σ : ℝ) (i : Fin N)
    {F : (Fin M → EuclideanSpace ℝ (Fin N)) → ℝ} {g : (Fin M → ℝ) → ℝ}
    (hF : Continuous F) (hg : Continuous g)
    (hred : ∀ η : Fin M → EuclideanSpace ℝ (Fin N), F (fun μ ↦ σ • η μ) = g (fun μ ↦ η μ i)) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), F ξ ∂nPi N M σ = ∫ z : Fin M → ℝ, g z ∂gPi M := by
  have h1 := mp_pi_smul (N := N) (M := M) σ; have h2 := mp_pi_coord (N := N) (M := M) i
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable (h1.map_eq ▸ hF.aestronglyMeasurable),
    integral_congr_ae (Filter.Eventually.of_forall hred), ← h2.map_eq,
    integral_map h2.measurable.aemeasurable (h2.map_eq ▸ hg.aestronglyMeasurable)]

/-- The cross-covariance matrix `R` has expectation zero entrywise under `ξ_μ ~ N(0, σ^2 I_N)`
(Section 3.6, line 1181). -/
theorem expected_weightedCrossCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ) (σ : ℝ) (i j : Fin N) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), weightedCrossCovMatrix N s w₀ t ξ i j
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) = 0 := by
  have hcoord (μ : Fin M) (k : Fin N) :
      Integrable (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦ ξ μ k) (nPi N M σ) ∧
        ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), ξ μ k ∂nPi N M σ = 0 := by
    have hcont : Continuous fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦ ξ μ k := by fun_prop
    have hg : Integrable (fun z : Fin M → ℝ ↦ σ * z μ) (gPi M) :=
      ((memLp_eval_gPi μ 1).integrable le_rfl).const_mul _
    refine ⟨((mp_pi_smul σ).integrable_comp hcont.aestronglyMeasurable).1
      ((((mp_pi_coord k).integrable_comp hg.aestronglyMeasurable).2 hg).congr
        (Filter.Eventually.of_forall fun η ↦ by simp)), ?_⟩
    rw [integral_gaussianNoise_pi_coord_eq σ k hcont
        (by fun_prop : Continuous fun z : Fin M → ℝ ↦ σ * z μ) (fun η ↦ by simp),
      integral_const_mul]
    simp [show (∫ z : Fin M → ℝ, z μ ∂gPi M) = 0 from by
      simpa using (integral_comp_eval_gPi μ id continuous_id).trans integral_id_gaussianReal]
  let c (μ : Fin M) : ℝ := s μ * (t μ - weightedMean s t) / Real.sqrt N
  have hterm (k : Fin N) (a : ℝ) (ξ : Fin M → EuclideanSpace ℝ (Fin N)) :
      (weightedMean s (fun μ ↦ t μ * ξ μ k) -
        weightedMean s t * weightedMean s (fun μ ↦ ξ μ k)) * a / Real.sqrt N =
      ∑ μ : Fin M, (a * c μ) * ξ μ k := by
    simp only [weightedMean_def, smul_eq_mul, c]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsi (k : Fin N) (a : ℝ) :
      Integrable (fun ξ ↦ ∑ μ : Fin M, (a * c μ) * ξ μ k) (nPi N M σ) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun μ _ ↦ (hcoord μ k).1.const_mul _
  rw [show (fun ξ ↦ weightedCrossCovMatrix N s w₀ t ξ i j) = fun ξ ↦
      (∑ μ : Fin M, (w₀ j * c μ) * ξ μ i) + ∑ μ : Fin M, (w₀ i * c μ) * ξ μ j from
    funext fun ξ ↦ by
      rw [weightedCrossCovMatrix_apply, add_div, hterm i, mul_comm (w₀ i), hterm j],
    integral_add (hsi i (w₀ j)) (hsi j (w₀ i)),
    integral_finsetSum Finset.univ fun μ _ ↦ (hcoord μ i).1.const_mul _,
    integral_finsetSum Finset.univ fun μ _ ↦ (hcoord μ j).1.const_mul _]
  simp [integral_const_mul, fun μ k ↦ (hcoord μ k).2]

private lemma weightedNoiseCovMatrix_diag_smul {N M : ℕ} (s : Fin M → ℝ) (σ : ℝ)
    (η : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    weightedNoiseCovMatrix s (fun μ ↦ σ • η μ) i i =
      σ ^ 2 * (∑ μ : Fin M, s μ * (η μ i) ^ 2 - (∑ μ : Fin M, s μ * η μ i) ^ 2) := by
  simp only [weightedNoiseCovMatrix_apply, PiLp.smul_apply, smul_eq_mul, weightedMean_def]
  rw [show (∑ μ : Fin M, s μ * (σ * η μ i * (σ * η μ i))) = σ ^ 2 * ∑ μ : Fin M, s μ * η μ i ^ 2
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ μ : Fin M, s μ * (σ * η μ i)) = σ * ∑ μ : Fin M, s μ * η μ i
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Expected diagonal entry of the weighted noise covariance matrix `\hat{Σ}_{ii}` under
`ξ_μ ~ N(0, σ^2 I_N)` with `∑ μ, s μ = 1`. -/
theorem expected_diag_weightedNoiseCovMatrix {N M : ℕ} {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) (σ : ℝ) (i : Fin N) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), weightedNoiseCovMatrix s ξ i i
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) =
    σ ^ 2 * (1 - ∑ μ : Fin M, s μ ^ 2) := by
  rw [integral_gaussianNoise_pi_coord_eq σ i (F := fun ξ ↦ weightedNoiseCovMatrix s ξ i i)
    (g := fun z ↦ σ ^ 2 * (∑ μ : Fin M, s μ * z μ ^ 2 - (∑ μ : Fin M, s μ * z μ) ^ 2))
    (by simp only [weightedNoiseCovMatrix_apply, weightedMean_def, smul_eq_mul]; fun_prop)
    (by fun_prop) (weightedNoiseCovMatrix_diag_smul s σ · i), integral_const_mul]; congr 1
  have hlin : MemLp (fun z : Fin M → ℝ ↦ ∑ μ : Fin M, s μ * z μ) 2 (gPi M) :=
    memLp_finsetSum Finset.univ fun μ _ ↦ (memLp_eval_gPi μ 2).const_mul _
  have hsqi (μ : Fin M) : Integrable (fun z : Fin M → ℝ ↦ s μ * z μ ^ 2) (gPi M) :=
    ((memLp_two_eval_sq_gPi μ).integrable (by simp)).const_mul _
  rw [integral_sub (MeasureTheory.integrable_finsetSum Finset.univ fun μ _ ↦ hsqi μ)
      (by simpa [sq] using integrable_mul_two hlin hlin),
    integral_finsetSum Finset.univ fun μ _ ↦ hsqi μ,
    show (fun z : Fin M → ℝ ↦ (∑ μ : Fin M, s μ * z μ) ^ 2) =
      fun z ↦ (∑ μ : Fin M, s μ * z μ) * (∑ ρ : Fin M, s ρ * z ρ) from funext fun _ ↦ sq _,
    integral_sum_mul_sum Finset.univ Finset.univ s s _ _
      (fun μ _ ↦ memLp_eval_gPi μ 2) (fun ρ _ ↦ memLp_eval_gPi ρ 2)]
  simp_rw [integral_const_mul, show ∀ μ (z : Fin M → ℝ), z μ ^ 2 = z μ * z μ from fun _ _ ↦ sq _,
    integral_eval_mul_gPi]; simp [hs]

private lemma sum_offDiag_mul {M : ℕ} (f : Fin M → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, f p.1 * f p.2 =
      (∑ μ : Fin M, f μ) ^ 2 - ∑ μ : Fin M, f μ ^ 2 := by
  have h : (∑ μ : Fin M, f μ) ^ 2 =
      ∑ p ∈ (Finset.univ : Finset (Fin M)) ×ˢ Finset.univ, f p.1 * f p.2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  rw [h, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag]; simp_rw [sq]; ring

/-- Eq. (48): exact mean squared deviation of `\hat{Σ}_{ii}` from `σ^2`. -/
theorem mse_diag_weightedNoiseCovMatrix {N M : ℕ} {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) (σ : ℝ) (i : Fin N) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), (weightedNoiseCovMatrix s ξ i i - σ ^ 2) ^ 2
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) =
    σ ^ 4 * (3 * (∑ μ : Fin M, s μ ^ 2) ^ 2 - 4 * ∑ μ : Fin M, s μ ^ 3 +
      2 * ∑ μ : Fin M, s μ ^ 2) := by
  let P : Finset (Fin M × Fin M) := Finset.univ.offDiag; let C : ℝ := ∑ μ : Fin M, s μ ^ 2
  let A (z : Fin M → ℝ) : ℝ := ∑ μ : Fin M, (s μ - s μ ^ 2) * (z μ ^ 2 - 1)
  let B (z : Fin M → ℝ) : ℝ := ∑ p ∈ P, (s p.1 * s p.2) * (z p.1 * z p.2)
  rw [integral_gaussianNoise_pi_coord_eq σ i
    (F := fun ξ ↦ (weightedNoiseCovMatrix s ξ i i - σ ^ 2) ^ 2)
    (g := fun z ↦ σ ^ 4 * (∑ μ, s μ * z μ ^ 2 - (∑ μ, s μ * z μ) ^ 2 - 1) ^ 2)
    (by simp only [weightedNoiseCovMatrix_apply, weightedMean_def, smul_eq_mul]; fun_prop)
    (by fun_prop) (fun η ↦ by rw [weightedNoiseCovMatrix_diag_smul s σ η i]; ring),
    integral_const_mul]; congr 1
  have hdecomp (z : Fin M → ℝ) :
      ∑ μ : Fin M, s μ * z μ ^ 2 - (∑ μ : Fin M, s μ * z μ) ^ 2 - 1 = A z - B z - C := by
    have hB : B z = (∑ μ : Fin M, s μ * z μ) ^ 2 - ∑ μ : Fin M, s μ ^ 2 * z μ ^ 2 := by
      rw [show B z = ∑ p ∈ P, (s p.1 * z p.1) * (s p.2 * z p.2) from Finset.sum_congr rfl
        fun _ _ ↦ by ring, sum_offDiag_mul (fun μ ↦ s μ * z μ)]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : ∑ μ : Fin M, (s μ * z μ ^ 2 - s μ - s μ ^ 2 * z μ ^ 2) = A z - C := by
      dsimp [A, C]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Finset.sum_sub_distrib, hs] at hsum; linarith
  have hφ (μ : Fin M) : MemLp (fun z : Fin M → ℝ ↦ z μ ^ 2 - 1) 2 (gPi M) :=
    (memLp_two_eval_sq_gPi μ).sub (memLp_const 1)
  have hA_lp : MemLp A 2 (gPi M) := memLp_finsetSum Finset.univ fun μ _ ↦ (hφ μ).const_mul _
  have hB_lp : MemLp B 2 (gPi M) :=
    memLp_finsetSum P fun p _ ↦ (memLp_two_eval_mul_gPi p.1 p.2).const_mul _
  have hIntA : ∫ z : Fin M → ℝ, A z ∂gPi M = 0 := by
    rw [integral_finsetSum Finset.univ fun μ _ ↦ ((hφ μ).integrable (by simp)).const_mul _]
    exact Finset.sum_eq_zero fun μ _ ↦ by
      rw [integral_const_mul, (integral_comp_eval_gPi μ (fun x : ℝ ↦ x ^ 2 - 1)
        (by fun_prop)).trans integral_sq_sub_one_stdGaussianReal, mul_zero]
  have hIntB : ∫ z : Fin M → ℝ, B z ∂gPi M = 0 := by
    rw [integral_finsetSum P fun p _ ↦
      ((memLp_two_eval_mul_gPi p.1 p.2).integrable (by simp)).const_mul _]
    exact Finset.sum_eq_zero fun p hp ↦ by
      simp [integral_const_mul, integral_eval_mul_gPi, (Finset.mem_offDiag.mp hp).2.2]
  have hIntAB : ∫ z : Fin M → ℝ, A z * B z ∂gPi M = 0 := by
    dsimp [A, B]; rw [integral_sum_mul_sum Finset.univ P _ _ _ _
      (fun α _ ↦ hφ α) (fun p _ ↦ memLp_two_eval_mul_gPi p.1 p.2)]
    exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun p hp ↦ by
      rw [integral_eval_sq_sub_one_mul_pair_gPi (Finset.mem_offDiag.mp hp).2.2, mul_zero]
  have hIntA2 : ∫ z : Fin M → ℝ, A z ^ 2 ∂gPi M = 2 * ∑ μ : Fin M, (s μ - s μ ^ 2) ^ 2 := by
    rw [show (fun z ↦ A z ^ 2) = fun z ↦ A z * A z from funext fun _ ↦ sq _]; dsimp [A]
    rw [integral_sum_mul_sum Finset.univ Finset.univ _ _ _ _ (fun α _ ↦ hφ α) (fun β _ ↦ hφ β)]
    simp only [integral_eval_sq_sub_one_mul_gPi]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  have hIntB2 : ∫ z : Fin M → ℝ, B z ^ 2 ∂gPi M =
      2 * ((∑ μ : Fin M, s μ ^ 2) ^ 2 - ∑ μ : Fin M, s μ ^ 4) := by
    rw [show (fun z ↦ B z ^ 2) = fun z ↦ B z * B z from funext fun _ ↦ sq _]; dsimp [B]
    rw [integral_sum_mul_sum P P _ _ _ _
      (fun p _ ↦ memLp_two_eval_mul_gPi p.1 p.2) (fun q _ ↦ memLp_two_eval_mul_gPi q.1 q.2)]
    have hinner (p) (hp : p ∈ P) : (∑ q ∈ P, ((s p.1 * s p.2) * (s q.1 * s q.2)) *
        ∫ z : Fin M → ℝ, (z p.1 * z p.2) * (z q.1 * z q.2) ∂gPi M) =
        2 * (s p.1 ^ 2 * s p.2 ^ 2) := by
      have hpne := (Finset.mem_offDiag.mp hp).2.2
      have hp' : (p.2, p.1) ∈ P :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpne.symm⟩
      simp_rw [integral_eval_four_prod_gPi hpne, mul_add, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', hp, hp', ite_true]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_offDiag_mul (fun μ ↦ s μ ^ 2)]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hAB_lp : MemLp (fun z ↦ A z - B z) 2 (gPi M) := hA_lp.sub hB_lp
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (· ^ 2) (hdecomp z)),
    integral_sub_sq hAB_lp (memLp_const C), integral_sub_sq hA_lp hB_lp,
    integral_mul_const, integral_sub (hA_lp.integrable (by simp)) (hB_lp.integrable (by simp)),
    integral_const, hIntA, hIntB, hIntAB, hIntA2, hIntB2,
    show (∑ μ : Fin M, (s μ - s μ ^ 2) ^ 2) =
        (∑ μ : Fin M, s μ ^ 2) - 2 * ∑ μ : Fin M, s μ ^ 3 + ∑ μ : Fin M, s μ ^ 4 by
      simp_rw [show ∀ μ, (s μ - s μ ^ 2) ^ 2 = s μ ^ 2 - 2 * s μ ^ 3 + s μ ^ 4 from fun _ ↦
        by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]]
  simp; dsimp [C]; ring

/-- Rewritten form of Eq. (48) in terms of `mseWeightPoly`. -/
theorem mse_diag_weightedNoiseCovMatrix_eq_mseWeightPoly {N M : ℕ} {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) (σ : ℝ) (i : Fin N) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), (weightedNoiseCovMatrix s ξ i i - σ ^ 2) ^ 2
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) = σ ^ 4 * mseWeightPoly s := by
  rw [mse_diag_weightedNoiseCovMatrix hs σ i, mseWeightPoly_def]

/-! ### Section 4: Sharp `M ≥ 4` minimization, counterexamples for `M = 2, 3`, and limit -/

/-- Exact value of `mseWeightPoly` at the uniform weights `s_μ = 1 / M` for `M ≥ 1`. -/
theorem mseWeightPoly_uniform {M : ℕ} (hM : 1 ≤ M) :
    mseWeightPoly (fun _ : Fin M ↦ (M : ℝ)⁻¹) = (2 * (M : ℝ) - 1) / (M : ℝ) ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mseWeightPoly_def]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hMne]; ring

private lemma mseWeightPoly_sub_uniform {M : ℕ} (hM : 1 ≤ M) {s : Fin M → ℝ}
    (hs : ∑ μ : Fin M, s μ = 1) : mseWeightPoly s - mseWeightPoly (fun _ : Fin M ↦ (M : ℝ)⁻¹) =
      3 * (∑ μ : Fin M, (s μ - (M : ℝ)⁻¹) ^ 2) ^ 2 - 4 * ∑ μ : Fin M, (s μ - (M : ℝ)⁻¹) ^ 3 +
        (2 - 6 / (M : ℝ)) * ∑ μ : Fin M, (s μ - (M : ℝ)⁻¹) ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let δ (μ : Fin M) : ℝ := s μ - (M : ℝ)⁻¹
  have hδ0 : ∑ μ : Fin M, δ μ = 0 := by
    simp [δ, Finset.sum_sub_distrib, hs, mul_inv_cancel₀ hMne]
  set D₂ := ∑ μ : Fin M, δ μ ^ 2; set D₃ := ∑ μ : Fin M, δ μ ^ 3
  have hS2 : ∑ μ : Fin M, s μ ^ 2 = D₂ + (M : ℝ)⁻¹ := by
    simp_rw [show ∀ μ, s μ ^ 2 = δ μ ^ 2 + 2 * (M : ℝ)⁻¹ * δ μ + (M : ℝ)⁻¹ ^ 2 from fun _ ↦ by
      dsimp [δ]; ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hδ0]; dsimp [D₂]; field_simp [hMne]; ring
  have hS3 : ∑ μ : Fin M, s μ ^ 3 = D₃ + 3 * (M : ℝ)⁻¹ * D₂ + (M : ℝ)⁻¹ ^ 2 := by
    simp_rw [show ∀ μ, s μ ^ 3 = δ μ ^ 3 + 3 * (M : ℝ)⁻¹ * δ μ ^ 2 + 3 * (M : ℝ)⁻¹ ^ 2 * δ μ +
      (M : ℝ)⁻¹ ^ 3 from fun _ ↦ by dsimp [δ]; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hδ0]; dsimp [D₂, D₃]
    field_simp [hMne]; ring
  rw [mseWeightPoly_def, hS2, hS3, mseWeightPoly_uniform hM]; field_simp [hMne]; ring

private lemma sum_cube_le_of_sum_eq_zero_sum_sq_eq_one {M : ℕ} (hM : 2 ≤ M)
    {x : Fin M → ℝ} (hx1 : ∑ μ : Fin M, x μ = 0) (hx2 : ∑ μ : Fin M, x μ ^ 2 = 1) :
    ∑ μ : Fin M, x μ ^ 3 ≤ ((M : ℝ) - 2) / Real.sqrt ((M : ℝ) * ((M : ℝ) - 1)) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  let D : ℝ := Real.sqrt ((M : ℝ) * ((M : ℝ) - 1))
  have hD : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hD2 : D ^ 2 = (M : ℝ) * ((M : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
  let a : ℝ := 1 / D; let b : ℝ := ((M : ℝ) - 1) / D
  have hxi (i : Fin M) : x i ≤ b := by
    let s' := (Finset.univ : Finset (Fin M)).erase i
    have hs1 : ∑ j ∈ s', x j = -x i := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin M)) x (Finset.mem_univ i)
      linarith
    have hs2 : ∑ j ∈ s', x j ^ 2 = 1 - x i ^ 2 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin M)) (fun j ↦ x j ^ 2)
        (Finset.mem_univ i)
      linarith
    have hcard : (s'.card : ℝ) = (M : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hquad : ∑ j ∈ s', (((M : ℝ) - 1) * x j + x i) ^ 2 =
        ((M : ℝ) - 1) * (((M : ℝ) - 1) - (M : ℝ) * x i ^ 2) := by
      simp_rw [show ∀ j, (((M : ℝ) - 1) * x j + x i) ^ 2 = ((M : ℝ) - 1) ^ 2 * x j ^ 2 +
        (2 * ((M : ℝ) - 1) * x i) * x j + x i ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        hs1, hs2, hcard]; ring
    have hMx : (M : ℝ) * x i ^ 2 ≤ (M : ℝ) - 1 := by
      have h0 : 0 ≤ ((M : ℝ) - 1) * (((M : ℝ) - 1) - (M : ℝ) * x i ^ 2) :=
        hquad ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [nonneg_of_mul_nonneg_right h0 (by linarith)]
    have hsqb : x i ^ 2 ≤ b ^ 2 := by
      rw [show b ^ 2 = ((M : ℝ) - 1) / (M : ℝ) from by
        dsimp [b]; rw [div_pow, hD2]; field_simp [(by linarith : (M : ℝ) - 1 ≠ 0)]]
      rw [le_div_iff₀ (by linarith)]; linarith [mul_comm (x i ^ 2) (M : ℝ)]
    exact le_of_sq_le_sq hsqb (div_nonneg (by linarith) hD.le)
  have hpoly : 0 ≤ ∑ i : Fin M, (b - x i) * (x i + a) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hxi i)) (sq_nonneg _)
  have hexp : ∑ i : Fin M, (b - x i) * (x i + a) ^ 2 =
      -(∑ i : Fin M, x i ^ 3) + (b - 2 * a) * (∑ i : Fin M, x i ^ 2) +
        (2 * a * b - a ^ 2) * (∑ i : Fin M, x i) + (M : ℝ) * (a ^ 2 * b) := by
    simp_rw [show ∀ i, (b - x i) * (x i + a) ^ 2 = -(x i ^ 3) + (b - 2 * a) * x i ^ 2 +
      (2 * a * b - a ^ 2) * x i + a ^ 2 * b from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring
  have hMab : (M : ℝ) * (a ^ 2 * b) = a := by
    calc (M : ℝ) * (a ^ 2 * b) = (M : ℝ) * ((M : ℝ) - 1) * (1 / D ^ 3) := by dsimp [a, b]; ring
      _ = D ^ 2 * (1 / D ^ 3) := by rw [hD2]
      _ = a := by dsimp [a]; field_simp [hD.ne']
  rw [hexp, hx1, hx2, mul_one, mul_zero, add_zero, hMab] at hpoly
  have hba : b - a = ((M : ℝ) - 2) / D := by dsimp [a, b]; ring
  linarith

/-- Sharp minimization of `mseWeightPoly` (claim following Eq. (48), lines 1197–1198): for every
`M ≥ 4` and any weights `s : Fin M → ℝ` with `∑ μ, s μ = 1`, uniform weights `s_μ = 1 / M` uniquely
minimize `mseWeightPoly s`. -/
theorem uniformWeights_minimize_mseWeightPoly_of_four_le {M : ℕ} (hM : 4 ≤ M)
    {s : Fin M → ℝ} (hs : ∑ μ : Fin M, s μ = 1) :
    mseWeightPoly (fun _ : Fin M ↦ (M : ℝ)⁻¹) ≤ mseWeightPoly s ∧
      (mseWeightPoly s = mseWeightPoly (fun _ : Fin M ↦ (M : ℝ)⁻¹) ↔
        ∀ μ : Fin M, s μ = (M : ℝ)⁻¹) := by
  let δ (μ : Fin M) : ℝ := s μ - (M : ℝ)⁻¹
  let D₂ := ∑ μ : Fin M, δ μ ^ 2; let D₃ := ∑ μ : Fin M, δ μ ^ 3
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hδ_sum : ∑ μ : Fin M, δ μ = 0 := by
    simp [δ, Finset.sum_sub_distrib, hs, mul_inv_cancel₀ hMne]
  have hdiff := mseWeightPoly_sub_uniform (by omega : 1 ≤ M) hs
  have hstrict : 0 < D₂ → mseWeightPoly (fun _ : Fin M ↦ (M : ℝ)⁻¹) < mseWeightPoly s := by
    intro hD2_pos; let r := Real.sqrt D₂
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hD2_pos
    have hr2 : r ^ 2 = D₂ := Real.sq_sqrt hD2_pos.le
    let x (μ : Fin M) : ℝ := δ μ / r
    have hx1 : ∑ μ : Fin M, x μ = 0 := by simp [x, ← Finset.sum_div, hδ_sum]
    have hx2 : ∑ μ : Fin M, x μ ^ 2 = 1 := by
      simp [x, div_pow, ← Finset.sum_div, show ∑ μ, δ μ ^ 2 = D₂ from rfl, hr2,
        div_self hD2_pos.ne']
    let c := ((M : ℝ) - 2) / Real.sqrt ((M : ℝ) * ((M : ℝ) - 1))
    have hD3_le : D₃ ≤ r ^ 3 * c := by
      rw [show D₃ = r ^ 3 * ∑ μ : Fin M, x μ ^ 3 from by
        simp only [x, div_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by field_simp [hr_pos.ne']]
      exact mul_le_mul_of_nonneg_left
        (sum_cube_le_of_sum_eq_zero_sum_sq_eq_one (by omega) hx1 hx2) (pow_nonneg hr_pos.le 3)
    have hconst_pos : 0 < 2 - 6 / (M : ℝ) - 4 * c ^ 2 / 3 := by
      have hc2 : c ^ 2 = ((M : ℝ) - 2) ^ 2 / ((M : ℝ) * ((M : ℝ) - 1)) := by
        dsimp [c]; rw [div_pow, Real.sq_sqrt (by nlinarith)]
      rw [show 2 - 6 / (M : ℝ) - 4 * c ^ 2 / 3 =
          (2 * (((M : ℝ) - 2) ^ 2 - 3)) / (3 * (M : ℝ) * ((M : ℝ) - 1)) from by
        rw [hc2]; field_simp [hMne, (by linarith : (M : ℝ) - 1 ≠ 0)]; ring]
      exact div_pos (by nlinarith) (by nlinarith)
    have hpos_diff : 0 < 3 * D₂ ^ 2 - 4 * D₃ + (2 - 6 / (M : ℝ)) * D₂ := by
      calc 0 < r ^ 2 * (3 * r ^ 2 - 4 * c * r + (2 - 6 / (M : ℝ))) :=
            mul_pos (sq_pos_of_pos hr_pos) (by linarith [sq_nonneg (r - 2 * c / 3)])
        _ = 3 * (r ^ 2) ^ 2 - 4 * (r ^ 3 * c) + (2 - 6 / (M : ℝ)) * r ^ 2 := by ring
        _ ≤ 3 * D₂ ^ 2 - 4 * D₃ + (2 - 6 / (M : ℝ)) * D₂ := by rw [hr2]; linarith
    linarith
  have hall_zero (h0 : D₂ = 0) (μ : Fin M) : s μ = (M : ℝ)⁻¹ := sub_eq_zero.mp <| sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ sq_nonneg (δ ν)).mp h0 μ (Finset.mem_univ μ))
  refine ⟨?_, ⟨fun heq ↦ ?_, fun h ↦ by rw [show s = fun _ ↦ (M : ℝ)⁻¹ from funext h]⟩⟩ <;>
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun μ _ ↦ sq_nonneg (δ μ)) with h0 | hpos
  · rw [show s = fun _ ↦ (M : ℝ)⁻¹ from funext (hall_zero h0.symm)]
  · exact (hstrict hpos).le
  · exact hall_zero h0.symm
  · exact False.elim ((hstrict hpos).ne' heq)

/-- Explicit counterexample witness for `M = 2` (Eq. 48): `s = ![3/4, 1/4]` satisfies
`0 ≤ s μ`, `∑ μ, s μ = 1`, and `mseWeightPoly s = 43 / 64 < 3 / 4 = mseWeightPoly (fun _ ↦ 1/2)`. -/
theorem mseWeightPoly_fin_two_witness :
    let s : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (∀ μ : Fin 2, 0 ≤ s μ) ∧ (∑ μ : Fin 2, s μ = 1) ∧ mseWeightPoly s = 43 / 64 ∧
      mseWeightPoly (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = 3 / 4 ∧
      mseWeightPoly s < mseWeightPoly (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
  intro s; refine ⟨fun μ ↦ by fin_cases μ <;> norm_num [s],
    by simp [s, Fin.sum_univ_two]; norm_num,
    by simp [mseWeightPoly_def, s, Fin.sum_univ_two]; norm_num,
    by simpa [one_div] using (mseWeightPoly_uniform (M := 2) (by norm_num)).trans (by norm_num),
    by simp [mseWeightPoly_def, s, Fin.sum_univ_two]; norm_num⟩

/-- For `M = 2`, uniform weights `s_μ = 1 / 2` do not minimize `mseWeightPoly` on the simplex. -/
theorem uniformWeights_not_min_fin_two :
    ∃ s : Fin 2 → ℝ, (∀ μ : Fin 2, 0 ≤ s μ) ∧ (∑ μ : Fin 2, s μ = 1) ∧
      mseWeightPoly s < mseWeightPoly (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) :=
  ⟨_, mseWeightPoly_fin_two_witness.1, mseWeightPoly_fin_two_witness.2.1,
    mseWeightPoly_fin_two_witness.2.2.2.2⟩

/-- Explicit counterexample witness for `M = 3` (Eq. 48): `s = ![2/3, 1/6, 1/6]` satisfies
`0 ≤ s μ`, `∑ μ, s μ = 1`, and `mseWeightPoly s = 19 / 36 < 5 / 9 = mseWeightPoly (fun _ ↦ 1/3)`. -/
theorem mseWeightPoly_fin_three_witness :
    let s : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
    (∀ μ : Fin 3, 0 ≤ s μ) ∧ (∑ μ : Fin 3, s μ = 1) ∧ mseWeightPoly s = 19 / 36 ∧
      mseWeightPoly (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) = 5 / 9 ∧
      mseWeightPoly s < mseWeightPoly (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) := by
  intro s; refine ⟨fun μ ↦ by fin_cases μ <;> norm_num [s],
    by simp [s, Fin.sum_univ_three]; norm_num,
    by simp [mseWeightPoly_def, s, Fin.sum_univ_three]; norm_num,
    by simpa [one_div] using (mseWeightPoly_uniform (M := 3) (by norm_num)).trans (by norm_num),
    by simp [mseWeightPoly_def, s, Fin.sum_univ_three]; norm_num⟩

/-- For `M = 3`, uniform weights `s_μ = 1 / 3` do not minimize `mseWeightPoly` on the simplex. -/
theorem uniformWeights_not_min_fin_three :
    ∃ s : Fin 3 → ℝ, (∀ μ : Fin 3, 0 ≤ s μ) ∧ (∑ μ : Fin 3, s μ = 1) ∧
      mseWeightPoly s < mseWeightPoly (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) :=
  ⟨_, mseWeightPoly_fin_three_witness.1, mseWeightPoly_fin_three_witness.2.1,
    mseWeightPoly_fin_three_witness.2.2.2.2⟩

/-- Nonnegativity of `mseWeightPoly s` for any weights summing to `1`. -/
theorem mseWeightPoly_nonneg {M : ℕ} {s : Fin M → ℝ} (hs : ∑ μ : Fin M, s μ = 1) :
    0 ≤ mseWeightPoly s := by
  have heq := mse_diag_weightedNoiseCovMatrix_eq_mseWeightPoly (N := 1) hs 1 (0 : Fin 1)
  simp only [one_pow, one_mul] at heq; rw [← heq]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Asymptotic vanishing of Eq. (48) MSE when `0 ≤ s M μ`, `∑ μ, s M μ = 1`, and
`∑ μ, (s M μ)^2 → 0` as `M → ∞`. -/
theorem tendsto_mse_diag_weightedNoiseCovMatrix_of_sum_sq_tendsto_zero
    (N : ℕ) (σ : ℝ) (i : Fin N) (s : (M : ℕ) → Fin M → ℝ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        (weightedNoiseCovMatrix (s M) ξ i i - σ ^ 2) ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (((htend.pow 2).const_mul 3).add (htend.const_mul 2)).const_mul (σ ^ 4))
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  rw [mse_diag_weightedNoiseCovMatrix_eq_mseWeightPoly (hsum M hM) σ i, mseWeightPoly_def]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Fintype.sum_nonneg fun μ ↦ pow_nonneg (hnonneg M hM μ) 3]) (by positivity)

/-! ### Section 5: Matrix symmetry of `A`, `\hat{Σ}`, and `R` (Eqs. 41–46) -/

/-- The weighted sample covariance matrix `A` (Eq. 41) is symmetric. -/
theorem isSymm_weightedSampleCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    (weightedSampleCovMatrix s x).IsSymm := by
  simpa [Matrix.IsSymm] using (WeightedCovariance.isHermitian_weightedCovariance s x).eq

/-- The weighted noise covariance matrix `\hat{Σ}` (Eq. 45) is symmetric. -/
theorem isSymm_weightedNoiseCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) :
    (weightedNoiseCovMatrix s ξ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightedNoiseCovMatrix_apply]
  rw [show (fun μ ↦ (ξ μ).ofLp j * (ξ μ).ofLp i) = fun μ ↦ (ξ μ).ofLp i * (ξ μ).ofLp j from
    funext fun _ ↦ mul_comm _ _]
  ring

/-- The weighted cross-covariance matrix `R` (Eq. 46) is symmetric. -/
theorem isSymm_weightedCrossCovMatrix (N : ℕ) {M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) :
    (weightedCrossCovMatrix N s w₀ t ξ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightedCrossCovMatrix_apply]
  ring

/-! ### Section 6: Off-diagonal Gaussian noise expectation, MSE, and limit (lines 1185–1187) -/

private noncomputable abbrev gpPi (M : ℕ) :=
  Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)

private lemma mp_pair_coord {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun η : EuclideanSpace ℝ (Fin N) ↦ (η i, η j))
      (stdGaussian (EuclideanSpace ℝ (Fin N)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hmeas : Measurable (fun η : EuclideanSpace ℝ (Fin N) ↦ (η i, η j)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j)).measurable
  refine ⟨hmeas, ?_⟩
  let μN := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin N)) = μN.map (WithLp.toLp 2) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin N)).symm
  have hi_ind : iIndepFun (fun (k : Fin N) (x : Fin N → ℝ) ↦ x k) μN :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hind : IndepFun (fun x : Fin N → ℝ ↦ x i) (fun x : Fin N → ℝ ↦ x j) μN :=
    hi_ind.indepFun hij
  have hmap_prod : μN.map (fun x : Fin N → ℝ ↦ (x i, x j)) =
      (μN.map (fun x : Fin N → ℝ ↦ x i)).prod (μN.map (fun x : Fin N → ℝ ↦ x j)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind
  rw [hstd, Measure.map_map hmeas (WithLp.measurable_toLp (p := 2) (X := Fin N → ℝ))]
  change μN.map (fun x : Fin N → ℝ ↦ (x i, x j)) = _
  rw [hmap_prod, (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq,
    (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j).map_eq]

private lemma mp_pi_pair_coord {N M : ℕ} {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun (η : Fin M → EuclideanSpace ℝ (Fin N)) (μ : Fin M) ↦ (η μ i, η μ j))
      (Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin N))) (gpPi M) :=
  measurePreserving_pi_const (mp_pair_coord hij)

private lemma integral_gaussianNoise_pi_pair_coord_eq {N M : ℕ} (σ : ℝ) {i j : Fin N}
    (hij : i ≠ j) {F : (Fin M → EuclideanSpace ℝ (Fin N)) → ℝ}
    {g : (Fin M → ℝ × ℝ) → ℝ} (hF : Continuous F) (hg : Continuous g)
    (hred : ∀ η : Fin M → EuclideanSpace ℝ (Fin N),
      F (fun μ ↦ σ • η μ) = g (fun μ ↦ (η μ i, η μ j))) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), F ξ ∂nPi N M σ =
      ∫ p : Fin M → ℝ × ℝ, g p ∂gpPi M := by
  have h1 := mp_pi_smul (N := N) (M := M) σ
  have h2 := mp_pi_pair_coord (N := N) (M := M) hij
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable (h1.map_eq ▸ hF.aestronglyMeasurable),
    integral_congr_ae (Filter.Eventually.of_forall hred), ← h2.map_eq,
    integral_map h2.measurable.aemeasurable (h2.map_eq ▸ hg.aestronglyMeasurable)]

private lemma memLp_eval_fst_gpPi {M : ℕ} (μ : Fin M) (p : ℝ≥0) :
    MemLp (fun q : Fin M → ℝ × ℝ ↦ (q μ).1) p (gpPi M) :=
  ((memLp_id_gaussianReal p).comp_measurePreserving
    MeasureTheory.measurePreserving_fst).comp_measurePreserving (measurePreserving_eval _ μ)

private lemma memLp_eval_snd_gpPi {M : ℕ} (μ : Fin M) (p : ℝ≥0) :
    MemLp (fun q : Fin M → ℝ × ℝ ↦ (q μ).2) p (gpPi M) :=
  ((memLp_id_gaussianReal p).comp_measurePreserving
    MeasureTheory.measurePreserving_snd).comp_measurePreserving (measurePreserving_eval _ μ)

private lemma memLp_two_eval_fst_mul_snd_gpPi {M : ℕ} (μ ν : Fin M) :
    MemLp (fun q : Fin M → ℝ × ℝ ↦ (q μ).1 * (q ν).2) 2 (gpPi M) :=
  memLp_two_mul (memLp_eval_fst_gpPi μ 4) (memLp_eval_snd_gpPi ν 4)

private lemma integral_update_zero_gpPi {M : ℕ} (k : Fin M) (F : (Fin M → ℝ × ℝ) → ℝ)
    (hF : Integrable F (gpPi M)) (c : (Fin M → ℝ × ℝ) → ℝ) (f g : ℝ → ℝ)
    (hzero : (∫ x, f x ∂gaussianReal 0 1) * (∫ x, g x ∂gaussianReal 0 1) = 0)
    (hc : ∀ p y, F (Function.update p k y) = c p * (f y.1 * g y.2)) :
    ∫ p : Fin M → ℝ × ℝ, F p ∂gpPi M = 0 := by
  rw [← TauCeti.integral_integral_update_pi _ k hF]
  simp [show ∀ p, (fun y ↦ F (Function.update p k y)) = fun y ↦ c p * (f y.1 * g y.2) from
    fun p ↦ funext (hc p), integral_const_mul, MeasureTheory.integral_prod_mul f g, hzero]

private lemma integral_eval_fst_mul_snd_gpPi {M : ℕ} (μ ν : Fin M) :
    ∫ p : Fin M → ℝ × ℝ, (p μ).1 * (p ν).2 ∂gpPi M = 0 := by
  have hint := (memLp_two_eval_fst_mul_snd_gpPi μ ν).integrable (by simp)
  by_cases h : μ = ν
  · subst h
    exact integral_update_zero_gpPi μ _ hint (fun _ ↦ 1) id id
      (by simp [integral_id_gaussianReal]) fun p y ↦ by simp
  · exact integral_update_zero_gpPi μ _ hint (fun p ↦ (p ν).2) id (fun _ ↦ 1)
      (by simp [integral_id_gaussianReal]) fun p y ↦ by simp [Ne.symm h, mul_comm]

private lemma integral_eval_pair_four_prod_gpPi {M : ℕ} (μ ν μ' ν' : Fin M) :
    ∫ p : Fin M → ℝ × ℝ, ((p μ).1 * (p ν).2) * ((p μ').1 * (p ν').2) ∂gpPi M =
      if μ = μ' ∧ ν = ν' then 1 else 0 := by
  have hint := integrable_mul_two
    (memLp_two_eval_fst_mul_snd_gpPi μ ν) (memLp_two_eval_fst_mul_snd_gpPi μ' ν')
  by_cases h : μ = μ' ∧ ν = ν'
  · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]
    by_cases hμν : μ = ν
    · subst hμν
      rw [← TauCeti.integral_integral_update_pi _ μ hint]
      simp_rw [show ∀ p : Fin M → ℝ × ℝ, (fun y : ℝ × ℝ ↦
          ((Function.update p μ y μ).1 * (Function.update p μ y μ).2) *
            ((Function.update p μ y μ).1 * (Function.update p μ y μ).2)) =
          fun y ↦ y.1 ^ 2 * y.2 ^ 2 from fun _ ↦ funext fun _ ↦ by
            simp only [Function.update_self]; ring,
        MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x ^ 2),
        integral_sq_stdGaussianReal, mul_one, integral_const, probReal_univ, smul_eq_mul]
      norm_num
    · have hνμ : ν ≠ μ := Ne.symm hμν
      rw [← TauCeti.integral_integral_update_pi _ μ hint]
      simp_rw [show ∀ p : Fin M → ℝ × ℝ, (fun y : ℝ × ℝ ↦
          ((Function.update p μ y μ).1 * (Function.update p μ y ν).2) *
            ((Function.update p μ y μ).1 * (Function.update p μ y ν).2)) =
          fun y ↦ (p ν).2 ^ 2 * (y.1 ^ 2 * (1 : ℝ)) from fun p ↦ funext fun _ ↦ by
            simp only [Function.update_self, Function.update_of_ne hνμ]; ring,
        integral_const_mul, MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ 1),
        integral_sq_stdGaussianReal, integral_const, probReal_univ, smul_eq_mul, mul_one]
      have hint2 : Integrable (fun p : Fin M → ℝ × ℝ ↦ (p ν).2 ^ 2) (gpPi M) := by
        simpa [pow_two] using integrable_mul_two (memLp_eval_snd_gpPi ν 2) (memLp_eval_snd_gpPi ν 2)
      rw [← TauCeti.integral_integral_update_pi _ ν hint2]
      simp_rw [show ∀ p : Fin M → ℝ × ℝ, (fun y : ℝ × ℝ ↦ (Function.update p ν y ν).2 ^ 2) =
          fun y ↦ (1 : ℝ) * y.2 ^ 2 from fun _ ↦ funext fun _ ↦ by
            simp only [Function.update_self, one_mul],
        MeasureTheory.integral_prod_mul (fun _ : ℝ ↦ 1) (fun x : ℝ ↦ x ^ 2),
        integral_sq_stdGaussianReal, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun e ↦ absurd e h]
    by_cases hμ : μ = μ'
    · subst hμ
      have hν : ν ≠ ν' := fun e ↦ h ⟨rfl, e⟩
      have hν' : ν' ≠ ν := hν.symm
      by_cases h1 : ν = μ
      · subst h1
        exact integral_update_zero_gpPi ν _ hint (fun p ↦ (p ν').2) (fun x ↦ x ^ 2) (fun x ↦ x)
          (by simp [integral_id_gaussianReal]) fun p y ↦ by
          simp only [Function.update_self, Function.update_of_ne hν']; ring
      · have h1' : μ ≠ ν := Ne.symm h1
        exact integral_update_zero_gpPi ν _ hint (fun p ↦ (p μ).1 ^ 2 * (p ν').2)
          (fun _ ↦ 1) (fun x ↦ x) (by simp [integral_id_gaussianReal]) fun p y ↦ by
          simp only [Function.update_self, Function.update_of_ne h1', Function.update_of_ne hν']
          ring
    · have hμ' : μ' ≠ μ := Ne.symm hμ
      by_cases h1 : μ = ν <;> by_cases h2 : μ = ν'
      · subst h1; subst h2
        exact integral_update_zero_gpPi μ _ hint (fun p ↦ (p μ').1) (fun x ↦ x) (fun x ↦ x ^ 2)
          (by simp [integral_id_gaussianReal]) fun p y ↦ by
          simp only [Function.update_self, Function.update_of_ne hμ']; ring
      · subst h1
        have h2' : ν' ≠ μ := Ne.symm h2
        exact integral_update_zero_gpPi μ _ hint (fun p ↦ (p μ').1 * (p ν').2)
          (fun x ↦ x) (fun x ↦ x) (by simp [integral_id_gaussianReal]) fun p y ↦ by
          simp only [Function.update_self, Function.update_of_ne hμ', Function.update_of_ne h2']
          ring
      · subst h2
        have h1' : ν ≠ μ := Ne.symm h1
        exact integral_update_zero_gpPi μ _ hint (fun p ↦ (p ν).2 * (p μ').1)
          (fun x ↦ x) (fun x ↦ x) (by simp [integral_id_gaussianReal]) fun p y ↦ by
          simp only [Function.update_self, Function.update_of_ne h1', Function.update_of_ne hμ']
          ring
      · have h1' : ν ≠ μ := Ne.symm h1
        have h2' : ν' ≠ μ := Ne.symm h2
        exact integral_update_zero_gpPi μ _ hint (fun p ↦ (p ν).2 * (p μ').1 * (p ν').2)
          (fun x ↦ x) (fun _ ↦ 1) (by simp [integral_id_gaussianReal]) fun p y ↦ by
          simp only [Function.update_self, Function.update_of_ne h1', Function.update_of_ne hμ',
            Function.update_of_ne h2']
          ring

private lemma weightedNoiseCovMatrix_offDiag_smul {N M : ℕ} (s : Fin M → ℝ) (σ : ℝ)
    (η : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    weightedNoiseCovMatrix s (fun μ ↦ σ • η μ) i j =
      σ ^ 2 * ∑ q : Fin M × Fin M, ((if q.1 = q.2 then s q.1 else 0) - s q.1 * s q.2) *
        (η q.1 i * η q.2 j) := by
  simp only [weightedNoiseCovMatrix_apply, PiLp.smul_apply, smul_eq_mul, weightedMean_def]
  have h1 : (∑ μ : Fin M, s μ * ((σ * η μ i) * (σ * η μ j))) =
      σ ^ 2 * ∑ μ : Fin M, s μ * (η μ i * η μ j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ μ : Fin M, s μ * (σ * η μ i)) * (∑ ν : Fin M, s ν * (σ * η ν j)) =
      σ ^ 2 * ∑ μ : Fin M, ∑ ν : Fin M, (s μ * s ν) * (η μ i * η ν j) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← mul_sub, Fintype.sum_prod_type]
  congr 1
  simp_rw [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- Expected off-diagonal entry (`i ≠ j`) of `\hat{Σ}` under `ξ_μ ~ N(0, σ^2 I_N)` is zero. -/
theorem expected_offDiag_weightedNoiseCovMatrix {N M : ℕ} (s : Fin M → ℝ) (σ : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), weightedNoiseCovMatrix s ξ i j
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) = 0 := by
  let c (q : Fin M × Fin M) : ℝ := (if q.1 = q.2 then s q.1 else 0) - s q.1 * s q.2
  rw [integral_gaussianNoise_pi_pair_coord_eq σ hij
    (F := fun ξ ↦ weightedNoiseCovMatrix s ξ i j)
    (g := fun p ↦ σ ^ 2 * ∑ q : Fin M × Fin M, c q * ((p q.1).1 * (p q.2).2))
    (by simp only [weightedNoiseCovMatrix_apply, weightedMean_def, smul_eq_mul]; fun_prop)
    (by fun_prop) (fun η ↦ weightedNoiseCovMatrix_offDiag_smul s σ η i j),
    integral_const_mul,
    integral_finsetSum Finset.univ fun q _ ↦
      ((memLp_two_eval_fst_mul_snd_gpPi q.1 q.2).integrable (by simp)).const_mul _]
  simp [integral_const_mul, integral_eval_fst_mul_snd_gpPi]

/-- Exact mean squared off-diagonal entry (`i ≠ j`) of `\hat{Σ}` under `ξ_μ ~ N(0, σ^2 I_N)`:
`E[(\hat{Σ}_{ij})^2] = σ^4 (∑_μ s_μ^2 - 2 ∑_μ s_μ^3 + (∑_μ s_μ^2)^2)`. -/
theorem mse_offDiag_weightedNoiseCovMatrix {N M : ℕ} (s : Fin M → ℝ) (σ : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), weightedNoiseCovMatrix s ξ i j ^ 2
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) =
    σ ^ 4 * (∑ μ : Fin M, s μ ^ 2 - 2 * ∑ μ : Fin M, s μ ^ 3 +
      (∑ μ : Fin M, s μ ^ 2) ^ 2) := by
  let c (q : Fin M × Fin M) : ℝ := (if q.1 = q.2 then s q.1 else 0) - s q.1 * s q.2
  rw [integral_gaussianNoise_pi_pair_coord_eq σ hij
    (F := fun ξ ↦ weightedNoiseCovMatrix s ξ i j ^ 2)
    (g := fun p ↦ σ ^ 4 * (∑ q : Fin M × Fin M, c q * ((p q.1).1 * (p q.2).2)) ^ 2)
    (by simp only [weightedNoiseCovMatrix_apply, weightedMean_def, smul_eq_mul]; fun_prop)
    (by fun_prop) (fun η ↦ by rw [weightedNoiseCovMatrix_offDiag_smul s σ η i j]; ring),
    integral_const_mul]
  congr 1
  rw [show (fun p : Fin M → ℝ × ℝ ↦ (∑ q : Fin M × Fin M, c q * ((p q.1).1 * (p q.2).2)) ^ 2) =
      fun p ↦ (∑ q : Fin M × Fin M, c q * ((p q.1).1 * (p q.2).2)) *
        ∑ q' : Fin M × Fin M, c q' * ((p q'.1).1 * (p q'.2).2) from funext fun _ ↦ sq _,
    integral_sum_mul_sum Finset.univ Finset.univ c c _ _
      (fun q _ ↦ memLp_two_eval_fst_mul_snd_gpPi q.1 q.2)
      (fun q' _ ↦ memLp_two_eval_fst_mul_snd_gpPi q'.1 q'.2)]
  simp_rw [integral_eval_pair_four_prod_gpPi, ← Prod.ext_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq, Fintype.sum_prod_type]
  have hrow (μ : Fin M) : ∑ ν : Fin M, c (μ, ν) ^ 2 =
      s μ ^ 2 - 2 * s μ ^ 3 + s μ ^ 2 * ∑ ν : Fin M, s ν ^ 2 := by
    simp_rw [c, show ∀ ν : Fin M, ((if μ = ν then s μ else 0) - s μ * s ν) ^ 2 =
        (if μ = ν then s μ ^ 2 - 2 * s μ ^ 2 * s ν else 0) + s μ ^ 2 * s ν ^ 2 from fun ν ↦ by
        split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]

/-- Off-diagonal entries `\hat{Σ}_{ij}` (`i ≠ j`) vanish in mean square when `0 ≤ s_μ` and
`∑_μ s_μ^2 → 0` as `M → ∞` (§3.6, lines 1185–1187). -/
theorem tendsto_mse_offDiag_weightedNoiseCovMatrix_of_sum_sq_tendsto_zero
    (N : ℕ) (σ : ℝ) {i j : Fin N} (hij : i ≠ j) (s : (M : ℕ) → Fin M → ℝ)
    (hnonneg : ∀ M, ∀ μ : Fin M, 0 ≤ s M μ)
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        weightedNoiseCovMatrix (s M) ξ i j ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (htend.add (htend.pow 2)).const_mul (σ ^ 4))
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun M ↦ ?_)
  rw [mse_offDiag_weightedNoiseCovMatrix (s M) σ hij]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Fintype.sum_nonneg fun μ ↦ pow_nonneg (hnonneg M μ) 3]) (by positivity)

/-! ### Section 7: Cross-covariance `R` MSE vanishing and `L²` integrability (line 1181) -/

private lemma integral_sum_mul_eval_gPi_sq {M : ℕ} (c : Fin M → ℝ) :
    ∫ z : Fin M → ℝ, (∑ μ : Fin M, c μ * z μ) ^ 2 ∂gPi M = ∑ μ : Fin M, c μ ^ 2 := by
  have hsq : (fun z : Fin M → ℝ ↦ (∑ μ : Fin M, c μ * z μ) ^ 2) =
      fun z ↦ (∑ μ : Fin M, c μ * z μ) * (∑ ν : Fin M, c ν * z ν) := funext fun _ ↦ sq _
  rw [hsq, integral_sum_mul_sum Finset.univ Finset.univ c c _ _
    (fun μ _ ↦ memLp_eval_gPi μ 2) (fun ν _ ↦ memLp_eval_gPi ν 2)]
  simp [integral_eval_mul_gPi, ← sq]

private lemma mp_gpPi_fst {M : ℕ} :
    MeasurePreserving (fun (p : Fin M → ℝ × ℝ) (μ : Fin M) ↦ (p μ).1) (gpPi M) (gPi M) :=
  measurePreserving_pi_const measurePreserving_fst

private lemma mp_gpPi_snd {M : ℕ} :
    MeasurePreserving (fun (p : Fin M → ℝ × ℝ) (μ : Fin M) ↦ (p μ).2) (gpPi M) (gPi M) :=
  measurePreserving_pi_const measurePreserving_snd

private lemma weightedCrossCovMatrix_eq_sum_c {N M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ)
    (ξ : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    let c : Fin M → ℝ := fun μ ↦ s μ * (t μ - weightedMean s t) / Real.sqrt N
    weightedCrossCovMatrix N s w₀ t ξ i j =
      w₀ j * (∑ μ : Fin M, c μ * ξ μ i) + w₀ i * (∑ μ : Fin M, c μ * ξ μ j) := by
  intro c
  have hlin (k : Fin N) (a : ℝ) :
      (weightedMean s (fun μ ↦ t μ * ξ μ k) -
          weightedMean s t * weightedMean s (fun μ ↦ ξ μ k)) * a / Real.sqrt N =
        a * ∑ μ : Fin M, c μ * ξ μ k := by
    simp only [weightedMean_def, smul_eq_mul, c]
    rw [Finset.mul_sum (a := ∑ ν : Fin M, s ν * t ν), ← Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [weightedCrossCovMatrix_apply, add_div, hlin i (w₀ j), mul_comm (w₀ i), hlin j (w₀ i)]

/-- Exact mean squared cross-covariance entry `E[R_{ij}^2]` under `ξ_μ ~ N(0, σ^2 I_N)`:
`E[R_{ij}^2] = (if i = j then 2 else 1) σ^2 (w_{0,i}^2 + w_{0,j}^2) ∑_μ (s_μ (t_μ - t̄) / √N)^2`
(Section 3.6, line 1181). -/
theorem mse_weightedCrossCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ) (σ : ℝ) (i j : Fin N) :
    ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N), weightedCrossCovMatrix N s w₀ t ξ i j ^ 2
      ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) =
    (if i = j then 2 else 1) * σ ^ 2 * (w₀ i ^ 2 + w₀ j ^ 2) *
      ∑ μ : Fin M, (s μ * (t μ - weightedMean s t) / Real.sqrt N) ^ 2 := by
  let c : Fin M → ℝ := fun μ ↦ s μ * (t μ - weightedMean s t) / Real.sqrt N
  have hsmul (η : Fin M → EuclideanSpace ℝ (Fin N)) (k : Fin N) :
      (∑ μ : Fin M, c μ * (σ • η μ) k) = σ * ∑ μ : Fin M, c μ * η μ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
  by_cases hij : i = j
  · subst hij
    have hF : Continuous fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        weightedCrossCovMatrix N s w₀ t ξ i i ^ 2 := by
      simp_rw [weightedCrossCovMatrix_eq_sum_c]
      fun_prop
    have hg : Continuous fun z : Fin M → ℝ ↦
        4 * w₀ i ^ 2 * σ ^ 2 * (∑ μ : Fin M, c μ * z μ) ^ 2 := by fun_prop
    rw [integral_gaussianNoise_pi_coord_eq σ i hF hg (fun η ↦ by
        rw [weightedCrossCovMatrix_eq_sum_c, hsmul η i]; ring),
      integral_const_mul, integral_sum_mul_eval_gPi_sq c]
    simp only [ite_true]; ring
  · have hF : Continuous fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        weightedCrossCovMatrix N s w₀ t ξ i j ^ 2 := by
      simp_rw [weightedCrossCovMatrix_eq_sum_c]
      fun_prop
    let U : (Fin M → ℝ × ℝ) → ℝ := fun p ↦ ∑ μ : Fin M, c μ * (p μ).1
    let V : (Fin M → ℝ × ℝ) → ℝ := fun p ↦ ∑ μ : Fin M, c μ * (p μ).2
    have hg : Continuous fun p : Fin M → ℝ × ℝ ↦
        σ ^ 2 * (w₀ j ^ 2 * U p ^ 2 + 2 * (w₀ j * w₀ i) * (U p * V p) + w₀ i ^ 2 * V p ^ 2) := by
      dsimp only [U, V]; fun_prop
    have hU : MemLp U 2 (gpPi M) :=
      memLp_finsetSum Finset.univ fun μ _ ↦ (memLp_eval_fst_gpPi μ 2).const_mul (c μ)
    have hV : MemLp V 2 (gpPi M) :=
      memLp_finsetSum Finset.univ fun μ _ ↦ (memLp_eval_snd_gpPi μ 2).const_mul (c μ)
    have hUU : Integrable (fun p ↦ w₀ j ^ 2 * U p ^ 2) (gpPi M) :=
      ((integrable_mul_two hU hU).const_mul (w₀ j ^ 2)).congr
        (Filter.Eventually.of_forall fun p ↦ by simp [sq])
    have hUV : Integrable (fun p ↦ 2 * (w₀ j * w₀ i) * (U p * V p)) (gpPi M) :=
      (integrable_mul_two hU hV).const_mul _
    have hVV : Integrable (fun p ↦ w₀ i ^ 2 * V p ^ 2) (gpPi M) :=
      ((integrable_mul_two hV hV).const_mul (w₀ i ^ 2)).congr
        (Filter.Eventually.of_forall fun p ↦ by simp [sq])
    have hUU_UV : Integrable
        (fun p ↦ w₀ j ^ 2 * U p ^ 2 + 2 * (w₀ j * w₀ i) * (U p * V p)) (gpPi M) := hUU.add hUV
    have hIU : ∫ p, U p ^ 2 ∂gpPi M = ∑ μ : Fin M, c μ ^ 2 := by
      have hcont : Continuous (fun z : Fin M → ℝ ↦ (∑ μ : Fin M, c μ * z μ) ^ 2) := by fun_prop
      rw [← integral_sum_mul_eval_gPi_sq c, ← mp_gpPi_fst.map_eq,
        integral_map mp_gpPi_fst.measurable.aemeasurable
          (mp_gpPi_fst.map_eq ▸ hcont.aestronglyMeasurable)]
    have hIV : ∫ p, V p ^ 2 ∂gpPi M = ∑ μ : Fin M, c μ ^ 2 := by
      have hcont : Continuous (fun z : Fin M → ℝ ↦ (∑ μ : Fin M, c μ * z μ) ^ 2) := by fun_prop
      rw [← integral_sum_mul_eval_gPi_sq c, ← mp_gpPi_snd.map_eq,
        integral_map mp_gpPi_snd.measurable.aemeasurable
          (mp_gpPi_snd.map_eq ▸ hcont.aestronglyMeasurable)]
    have hIUV : ∫ p, U p * V p ∂gpPi M = 0 := by
      rw [show (fun p ↦ U p * V p) = fun p ↦ (∑ μ : Fin M, c μ * (p μ).1) *
          ∑ ν : Fin M, c ν * (p ν).2 from rfl,
        integral_sum_mul_sum Finset.univ Finset.univ c c _ _
          (fun μ _ ↦ memLp_eval_fst_gpPi μ 2) (fun ν _ ↦ memLp_eval_snd_gpPi ν 2)]
      simp [integral_eval_fst_mul_snd_gpPi]
    rw [integral_gaussianNoise_pi_pair_coord_eq σ hij hF hg (fun η ↦ by
        rw [weightedCrossCovMatrix_eq_sum_c, hsmul η i, hsmul η j]; dsimp only [U, V]; ring),
      integral_const_mul, integral_add hUU_UV hVV, integral_add hUU hUV,
      integral_const_mul, integral_const_mul, integral_const_mul, hIU, hIV, hIUV]
    simp only [hij, ite_false]; ring

/-- Cross-covariance entries `R_{ij}` vanish in mean square when `0 < N`, `0 ≤ s_μ`, `∑ s_μ = 1`,
labels `t_μ` are uniformly bounded (`|t_μ| ≤ B`), and `∑_μ s_μ^2 → 0` as `M → ∞`
(Section 3.6, lines 1136, 1181, 1185–1187). -/
theorem tendsto_mse_weightedCrossCovMatrix_of_sum_sq_tendsto_zero
    {N : ℕ} (hN : 0 < N) (σ B : ℝ) (w₀ : EuclideanSpace ℝ (Fin N)) (i j : Fin N)
    (s t : (M : ℕ) → Fin M → ℝ)
    (hnonneg : ∀ M, 1 ≤ M → ∀ μ : Fin M, 0 ≤ s M μ)
    (hsum : ∀ M, 1 ≤ M → ∑ μ : Fin M, s M μ = 1)
    (ht : ∀ M, 1 ≤ M → ∀ μ : Fin M, |t M μ| ≤ B)
    (htend : Tendsto (fun M ↦ ∑ μ : Fin M, s M μ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∫ ξ : Fin M → EuclideanSpace ℝ (Fin N),
        weightedCrossCovMatrix N (s M) w₀ (t M) ξ i j ^ 2
          ∂(Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ))
      atTop (𝓝 0) := by
  let K : ℝ := (if i = j then 2 else 1) * σ ^ 2 * (w₀ i ^ 2 + w₀ j ^ 2) * (4 * B ^ 2 / N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend.const_mul K)
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  rw [mse_weightedCrossCovMatrix (s M) w₀ (t M) σ i j]
  have hmean : |weightedMean (s M) (t M)| ≤ B := by
    calc |weightedMean (s M) (t M)|
        = |∑ μ : Fin M, s M μ * t M μ| := by simp [weightedMean_def]
      _ ≤ ∑ μ : Fin M, |s M μ * t M μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ μ : Fin M, s M μ * B := Finset.sum_le_sum fun μ _ ↦ by
          rw [abs_mul, abs_of_nonneg (hnonneg M hM μ)]
          exact mul_le_mul_of_nonneg_left (ht M hM μ) (hnonneg M hM μ)
      _ = B := by rw [← Finset.sum_mul, hsum M hM, one_mul]
  have hdiff (μ : Fin M) : (t M μ - weightedMean (s M) (t M)) ^ 2 ≤ 4 * B ^ 2 := by
    have habs : |t M μ - weightedMean (s M) (t M)| ≤ 2 * B := by
      calc |t M μ - weightedMean (s M) (t M)|
          ≤ |t M μ| + |weightedMean (s M) (t M)| := abs_sub _ _
        _ ≤ B + B := add_le_add (ht M hM μ) hmean
        _ = 2 * B := by ring
    calc (t M μ - weightedMean (s M) (t M)) ^ 2
        = |t M μ - weightedMean (s M) (t M)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 4 * B ^ 2 := by ring
  have hsum_le :
      ∑ μ : Fin M, (s M μ * (t M μ - weightedMean (s M) (t M)) / Real.sqrt N) ^ 2 ≤
        (4 * B ^ 2 / N) * ∑ μ : Fin M, s M μ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_pow]
    calc s M μ ^ 2 * (t M μ - weightedMean (s M) (t M)) ^ 2 / N
        ≤ s M μ ^ 2 * (4 * B ^ 2) / N := by gcongr; exact hdiff μ
      _ = 4 * B ^ 2 / N * s M μ ^ 2 := by ring
  dsimp only [K]
  rw [mul_assoc ((if i = j then (2 : ℝ) else 1) * σ ^ 2 * (w₀ i ^ 2 + w₀ j ^ 2))]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma memLp_eval_nPi {N M : ℕ} (σ : ℝ) (μ : Fin M) (k : Fin N) (p : ℝ≥0) :
    MemLp (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦ ξ μ k) p (nPi N M σ) := by
  have hmeasF : AEStronglyMeasurable
      (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦ ξ μ k) (nPi N M σ) :=
    (by fun_prop : Continuous fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦ ξ μ k).aestronglyMeasurable
  have hmeasG : AEStronglyMeasurable (fun z : Fin M → ℝ ↦ σ * z μ) (gPi M) :=
    (by fun_prop : Continuous fun z : Fin M → ℝ ↦ σ * z μ).aestronglyMeasurable
  rw [← (mp_pi_smul (N := N) (M := M) σ).map_eq] at hmeasF ⊢
  rw [memLp_map_measure_iff hmeasF (mp_pi_smul σ).measurable.aemeasurable]
  have hcomp : ((fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦ ξ μ k) ∘
      fun (η : Fin M → EuclideanSpace ℝ (Fin N)) (ν : Fin M) ↦ σ • η ν) =
      (fun z : Fin M → ℝ ↦ σ * z μ) ∘
        fun (η : Fin M → EuclideanSpace ℝ (Fin N)) (ν : Fin M) ↦ η ν k := by
    ext η; simp [smul_eq_mul]
  rw [← (mp_pi_coord (N := N) (M := M) k).map_eq] at hmeasG
  rw [hcomp, ← memLp_map_measure_iff hmeasG (mp_pi_coord k).measurable.aemeasurable,
    (mp_pi_coord k).map_eq]
  exact (memLp_eval_gPi μ p).const_mul σ

lemma integrable_sq_weightedNoiseCovMatrix_sub {N M : ℕ} (s : Fin M → ℝ) (σ : ℝ) (i j : Fin N) :
    Integrable (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        (weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) ^ 2)
      (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) := by
  have h1 : MemLp (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      weightedMean s (fun μ ↦ ξ μ i * ξ μ j)) 2 (nPi N M σ) :=
    memLp_finsetSum Finset.univ fun μ _ ↦
      (memLp_two_mul (memLp_eval_nPi σ μ i 4) (memLp_eval_nPi σ μ j 4)).const_mul (s μ)
  have h2i : MemLp (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      weightedMean s (fun μ ↦ ξ μ i)) 4 (nPi N M σ) :=
    memLp_finsetSum Finset.univ fun μ _ ↦ (memLp_eval_nPi σ μ i 4).const_mul (s μ)
  have h2j : MemLp (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      weightedMean s (fun μ ↦ ξ μ j)) 4 (nPi N M σ) :=
    memLp_finsetSum Finset.univ fun μ _ ↦ (memLp_eval_nPi σ μ j 4).const_mul (s μ)
  have hmem : MemLp (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      weightedNoiseCovMatrix s ξ i j - if i = j then σ ^ 2 else 0) 2 (nPi N M σ) :=
    (h1.sub (memLp_two_mul h2i h2j)).sub (memLp_const _)
  simpa [sq] using integrable_mul_two hmem hmem

lemma integrable_sq_weightedCrossCovMatrix {N M : ℕ} (s : Fin M → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (t : Fin M → ℝ) (σ : ℝ) (i j : Fin N) :
    Integrable (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
        weightedCrossCovMatrix N s w₀ t ξ i j ^ 2)
      (Measure.pi fun _ : Fin M ↦ gaussianNoiseMeasure N σ) := by
  let c : Fin M → ℝ := fun μ ↦ s μ * (t μ - weightedMean s t) / Real.sqrt N
  have hmem : MemLp (fun ξ : Fin M → EuclideanSpace ℝ (Fin N) ↦
      weightedCrossCovMatrix N s w₀ t ξ i j) 2 (nPi N M σ) := by
    simp_rw [weightedCrossCovMatrix_eq_sum_c]
    exact (memLp_finsetSum Finset.univ fun μ _ ↦ (memLp_eval_nPi σ μ i 2).const_mul
      (c μ)).const_mul (w₀ j) |>.add ((memLp_finsetSum Finset.univ fun μ _ ↦
        (memLp_eval_nPi σ μ j 2).const_mul (c μ)).const_mul (w₀ i))
  simpa [sq] using integrable_mul_two hmem hmem

end Papers.arxiv_2409_05598
