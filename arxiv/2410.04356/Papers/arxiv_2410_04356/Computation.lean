module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.Defs
public import PaperLib.Statistics.HighDimensional.GroupLassoOracle
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Proximal Gradient Descent, Majorization, and Gradient Lipschitzness

Formalization of Section 5 (`\label{sec:main_computaion}`) of `arXiv:2410.04356v1` under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.04356».frobeniusInnerCLM`,
  `Papers.«arxiv-2410.04356».multinomialUnitLossGrad`,
  `Papers.«arxiv-2410.04356».poissonUnitLossGrad`,
  `Papers.«arxiv-2410.04356».multinomialLossGrad`,
  `Papers.«arxiv-2410.04356».poissonLossGrad`,
  `Papers.«arxiv-2410.04356».reparamMultinomialLossGrad`,
  `Papers.«arxiv-2410.04356».reparamPoissonLossGrad`: exact Fréchet gradients (`HasFDerivAt`)
  and global convexity (`ConvexOn`) of the multinomial and Poisson losses.
* `Papers.«arxiv-2410.04356».quadraticMajorant_of_frobeniusGrad`,
  `Papers.«arxiv-2410.04356».reparam_mm_descent`,
  `Papers.«arxiv-2410.04356».proxGroupLassoStep`,
  `Papers.«arxiv-2410.04356».colBlock_betaSlice_proxGroupLassoStep_of_pos`,
  `Papers.«arxiv-2410.04356».isMinOn_proxGroupLassoStep`: quadratic majorization descent and
  closed-form block soft-thresholding proximal update.
* `Papers.«arxiv-2410.04356».norm_softmaxProb_sub_le`,
  `Papers.«arxiv-2410.04356».lipschitz_reparamMultinomialLossGrad`,
  `Papers.«arxiv-2410.04356».lipschitz_reparamMultinomialLossGrad_unitTrials`,
  `Papers.«arxiv-2410.04356».quadraticMajorant_reparamMultinomialLoss`,
  `Papers.«arxiv-2410.04356».erratum_multinomial_lipschitz_counterexample`,
  `Papers.«arxiv-2410.04356».not_exists_globalQuadraticMajorant_poissonLoss`,
  `Papers.«arxiv-2410.04356».not_exists_globalQuadraticMajorant_reparamPoissonLoss`: softmax `1 / 2`
  Jacobian bound, sharp multinomial gradient Lipschitzness, multi-trial counterexample, and
  non-existence of a global quadratic majorant for the Poisson loss.

## Source correspondence

Corresponds to `arXivDraft_main.tex` (`arXiv:2410.04356v1`) Section 5
(`\label{sec:main_computaion}`, `\label{ineq:majorize-minimization}`, `\label{equ:proximal}`).

## Formalization notes

In `arXivDraft_main.tex:844`, the multinomial gradient Lipschitz bound is written as
`(2n)⁻¹ λ_max(Xᵀ X)` without repeating the single-trial condition `n_i = ∑_k y_{ik} = 1`.
For general trial counts `n_i ≥ 0`, the sharp constant is
`((max_i ∑ k, y i k) / (2 * n)) * λ_max(Xᵀ X)` (`lipschitz_reparamMultinomialLossGrad`),
which specializes to `(2 * n)⁻¹ * λ_max(Xᵀ X)` when `∀ i, ∑ k, y i k = 1`
(`lipschitz_reparamMultinomialLossGrad_unitTrials`), while
`erratum_multinomial_lipschitz_counterexample` demonstrates failure of the unweighted constant
when `n_1 = 2`.
-/

public section

namespace Papers.arxiv_2410_04356

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

/-! ### 1. Explicit gradients, Fréchet differentiability, and global convexity -/

section GradientsAndConvexity

/-- Continuous linear functional `Δ ↦ ⟪G, Δ⟫_ℝ` on `Matrix m n ℝ` under the Frobenius norm. -/
noncomputable def frobeniusInnerCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
      map_add' := fun A B ↦ inner_add_right G A B
      map_smul' := fun c A ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
        rfl }
theorem frobeniusInnerCLM_def {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    frobeniusInnerCLM G = LinearMap.toContinuousLinearMap
      { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
        map_add' := fun A B ↦ inner_add_right G A B
        map_smul' := fun c A ↦ by
          rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
          rfl } := by rfl
@[simp, grind =] theorem frobeniusInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G Δ : Matrix m n ℝ) : frobeniusInnerCLM G Δ = ⟪G, Δ⟫_ℝ := by rfl

/-- Gradient of `multinomialUnitLoss · y` at `η` with respect to the Euclidean dot product. -/
noncomputable def multinomialUnitLossGrad {K : ℕ} (η y : Fin K → ℝ) : Fin K → ℝ :=
  (∑ k : Fin K, y k) • softmaxProb η - y
theorem multinomialUnitLossGrad_def {K : ℕ} :
    @multinomialUnitLossGrad K = fun η y ↦ (∑ k : Fin K, y k) • softmaxProb η - y := by rfl
@[simp, grind =] theorem multinomialUnitLossGrad_apply {K : ℕ} (η y : Fin K → ℝ) (k : Fin K) :
    multinomialUnitLossGrad η y k = (∑ j : Fin K, y j) * softmaxProb η k - y k := by rfl

/-- Gradient of `poissonUnitLoss · y` at `η` with respect to the Euclidean dot product. -/
noncomputable def poissonUnitLossGrad {K : ℕ} (η y : Fin K → ℝ) : Fin K → ℝ := poissonMean η - y
theorem poissonUnitLossGrad_def {K : ℕ} :
    @poissonUnitLossGrad K = fun η y ↦ poissonMean η - y := by rfl
@[simp, grind =] theorem poissonUnitLossGrad_apply {K : ℕ} (η y : Fin K → ℝ) (k : Fin K) :
    poissonUnitLossGrad η y k = poissonMean η k - y k := by rfl

/-- Frobenius gradient of `multinomialLoss x y` at `Θ`. -/
noncomputable def multinomialLossGrad {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ)
    (Θ : Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  Matrix.of fun k j ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialUnitLossGrad (Θ *ᵥ x i) (y i) k * x i j
theorem multinomialLossGrad_def {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ) :
    multinomialLossGrad x y = fun Θ ↦ Matrix.of fun k j ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialUnitLossGrad (Θ *ᵥ x i) (y i) k * x i j := by rfl
@[simp, grind =] theorem multinomialLossGrad_apply {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) (k : Fin K) (j : Fin P) :
    multinomialLossGrad x y Θ k j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialUnitLossGrad (Θ *ᵥ x i) (y i) k * x i j := by rfl

/-- Frobenius gradient of `poissonLoss x y` at `Θ`. -/
noncomputable def poissonLossGrad {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ)
    (Θ : Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  Matrix.of fun k j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, poissonUnitLossGrad (Θ *ᵥ x i) (y i) k * x i j
theorem poissonLossGrad_def {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ) :
    poissonLossGrad x y = fun Θ ↦ Matrix.of fun k j ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, poissonUnitLossGrad (Θ *ᵥ x i) (y i) k * x i j := by rfl
@[simp, grind =] theorem poissonLossGrad_apply {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) (k : Fin K) (j : Fin P) :
    poissonLossGrad x y Θ k j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, poissonUnitLossGrad (Θ *ᵥ x i) (y i) k * x i j := by rfl

section ReparamGrads
variable {q d P n : ℕ} (J : Fin q → ℕ) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
  (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)

/-- Frobenius gradient of `reparamMultinomialLoss J U x y` at `B`. -/
noncomputable def reparamMultinomialLossGrad
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ :=
  (stackedBasis J U d)ᵀ * multinomialLossGrad x y (stackedBasis J U d * B)
theorem reparamMultinomialLossGrad_def :
    reparamMultinomialLossGrad (d := d) J U x y =
      fun B ↦ (stackedBasis J U d)ᵀ * multinomialLossGrad x y (stackedBasis J U d * B) := by rfl
@[simp, grind =] theorem reparamMultinomialLossGrad_apply
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    reparamMultinomialLossGrad J U x y B =
      (stackedBasis J U d)ᵀ * multinomialLossGrad x y (stackedBasis J U d * B) := by rfl

/-- Frobenius gradient of `reparamPoissonLoss J U x y` at `B`. -/
noncomputable def reparamPoissonLossGrad
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ :=
  (stackedBasis J U d)ᵀ * poissonLossGrad x y (stackedBasis J U d * B)
theorem reparamPoissonLossGrad_def :
    reparamPoissonLossGrad (d := d) J U x y =
      fun B ↦ (stackedBasis J U d)ᵀ * poissonLossGrad x y (stackedBasis J U d * B) := by rfl
@[simp, grind =] theorem reparamPoissonLossGrad_apply
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    reparamPoissonLossGrad J U x y B =
      (stackedBasis J U d)ᵀ * poissonLossGrad x y (stackedBasis J U d * B) := by rfl

end ReparamGrads

private noncomputable def mulVecRowLinear {K P : ℕ} (v : Fin P → ℝ) :
    Matrix (Fin K) (Fin P) ℝ →ₗ[ℝ] (Fin K → ℝ) where
  toFun Θ := Θ *ᵥ v
  map_add' A B := Matrix.add_mulVec A B v
  map_smul' c A := Matrix.smul_mulVec c A v

private noncomputable def leftMulLinear {L M N : Type*} [Fintype M] (H : Matrix L M ℝ) :
    Matrix M N ℝ →ₗ[ℝ] Matrix L N ℝ where
  toFun B := H * B
  map_add' := Matrix.mul_add H
  map_smul' c A := Matrix.mul_smul H c A

private lemma inner_leftMul_eq_transpose_mul {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    (H : Matrix L M ℝ) (G : Matrix L N ℝ) (Δ : Matrix M N ℝ) :
    ⟪G, H * Δ⟫_ℝ = ⟪Hᵀ * G, Δ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_neg_dot {K : ℕ} (η y : Fin K → ℝ) :
    HasFDerivAt (fun η' : Fin K → ℝ ↦ -(y ⬝ᵥ η'))
      (-∑ k : Fin K, y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) η := by
  let f' := -∑ k : Fin K, y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  have heq : (fun η' : Fin K → ℝ ↦ -(y ⬝ᵥ η')) = ⇑f' := by ext η'; simp [f', dotProduct]
  exact heq ▸ f'.hasFDerivAt

private lemma hasFDerivAt_euclid_of_proj {K : ℕ} {f : (Fin K → ℝ) → ℝ} {g : Fin K → ℝ}
    (η : EuclideanSpace ℝ (Fin K))
    (hf : HasFDerivAt f (∑ k : Fin K, g k •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) η.ofLp) :
    HasFDerivAt (fun η' : EuclideanSpace ℝ (Fin K) ↦ f η'.ofLp)
      (innerSL ℝ (WithLp.toLp 2 g)) η := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).toContinuousLinearMap
  have heq : (innerSL ℝ (WithLp.toLp 2 g) : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) =
      (∑ k : Fin K, g k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp
        e := by ext Δ; simp [e, PiLp.inner_apply, mul_comm]
  exact heq ▸ hf.comp η e.hasFDerivAt

/-- Fréchet derivative of `multinomialUnitLoss · y` when `0 < K`. -/
theorem hasFDerivAt_multinomialUnitLoss {K : ℕ} (hK : 0 < K) (η y : Fin K → ℝ) :
    HasFDerivAt (fun η' : Fin K → ℝ ↦ multinomialUnitLoss η' y)
      (∑ k : Fin K, multinomialUnitLossGrad η y k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) η := by
  let proj := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  have hS : 0 < ∑ k : Fin K, Real.exp (η k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hsum : HasFDerivAt (fun η' : Fin K → ℝ ↦ ∑ k : Fin K, Real.exp (η' k))
      (∑ k : Fin K, Real.exp (η k) • proj k) η :=
    HasFDerivAt.fun_sum fun k _ ↦ (proj k).hasFDerivAt.exp
  have hf : (fun η' : Fin K → ℝ ↦ multinomialUnitLoss η' y) =
      (fun η' ↦ -(y ⬝ᵥ η')) + (fun η' ↦ (∑ k, y k) * Real.log (∑ k, Real.exp (η' k))) := by
    ext η'; simp [multinomialUnitLoss_apply]
  have hd : (∑ k : Fin K, multinomialUnitLossGrad η y k • proj k) = (-∑ k, y k • proj k) +
      (∑ k, y k) • ((∑ k, Real.exp (η k))⁻¹ • ∑ k, Real.exp (η k) • proj k) := by
    ext Δ; simp [proj, softmaxProb_apply, div_eq_inv_mul, Finset.mul_sum, sub_eq_neg_add,
      add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc]
  rw [hf, hd]; exact (hasFDerivAt_neg_dot η y).add ((hsum.log hS.ne').const_mul (∑ k : Fin K, y k))

/-- Euclidean inner-product form of `hasFDerivAt_multinomialUnitLoss`. -/
theorem hasFDerivAt_multinomialUnitLoss_euclidean {K : ℕ} (hK : 0 < K)
    (η : EuclideanSpace ℝ (Fin K)) (y : Fin K → ℝ) :
    HasFDerivAt (fun η' : EuclideanSpace ℝ (Fin K) ↦ multinomialUnitLoss η'.ofLp y)
      (innerSL ℝ (WithLp.toLp 2 (multinomialUnitLossGrad η.ofLp y))) η :=
  hasFDerivAt_euclid_of_proj η (hasFDerivAt_multinomialUnitLoss hK η.ofLp y)

/-- Fréchet derivative of `poissonUnitLoss · y`. -/
theorem hasFDerivAt_poissonUnitLoss {K : ℕ} (η y : Fin K → ℝ) :
    HasFDerivAt (fun η' : Fin K → ℝ ↦ poissonUnitLoss η' y)
      (∑ k : Fin K, poissonUnitLossGrad η y k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) η := by
  let proj := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  have hf : (fun η' : Fin K → ℝ ↦ poissonUnitLoss η' y) =
      (fun η' ↦ -(y ⬝ᵥ η')) + (fun η' ↦ ∑ k : Fin K, Real.exp (η' k)) := by
    ext η'; simp [poissonUnitLoss_apply]
  have hd : (∑ k : Fin K, poissonUnitLossGrad η y k • proj k) =
      (-∑ k, y k • proj k) + ∑ k, Real.exp (η k) • proj k := by
    ext Δ; simp [proj, sub_eq_neg_add, add_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
  rw [hf, hd]
  exact (hasFDerivAt_neg_dot η y).add (HasFDerivAt.fun_sum fun k _ ↦ (proj k).hasFDerivAt.exp)

/-- Euclidean inner-product form of `hasFDerivAt_poissonUnitLoss`. -/
theorem hasFDerivAt_poissonUnitLoss_euclidean {K : ℕ}
    (η : EuclideanSpace ℝ (Fin K)) (y : Fin K → ℝ) :
    HasFDerivAt (fun η' : EuclideanSpace ℝ (Fin K) ↦ poissonUnitLoss η'.ofLp y)
      (innerSL ℝ (WithLp.toLp 2 (poissonUnitLossGrad η.ofLp y))) η :=
  hasFDerivAt_euclid_of_proj η (hasFDerivAt_poissonUnitLoss η.ofLp y)

private lemma hasFDerivAt_avg_mulVec {K P n : ℕ} (lossUnit : (Fin K → ℝ) → (Fin K → ℝ) → ℝ)
    (gradUnit : (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ))
    (hunit : ∀ η y, HasFDerivAt (fun η' ↦ lossUnit η' y)
      (∑ k : Fin K, gradUnit η y k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) η)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) :
    HasFDerivAt (fun Θ' : Matrix (Fin K) (Fin P) ℝ ↦ (n : ℝ)⁻¹ * ∑ i, lossUnit (Θ' *ᵥ x i) (y i))
      (frobeniusInnerCLM (Matrix.of fun k j ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, gradUnit (Θ *ᵥ x i) (y i) k * x i j)) Θ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun Θ' : Matrix (Fin K) (Fin P) ℝ ↦ lossUnit (Θ' *ᵥ x i) (y i))
        ((∑ k : Fin K, gradUnit (Θ *ᵥ x i) (y i) k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp
          (mulVecRowLinear (K := K) (x i)).toContinuousLinearMap) Θ := fun i _ ↦ by
    change HasFDerivAt ((fun η' ↦ lossUnit η' (y i)) ∘
      ⇑(mulVecRowLinear (K := K) (x i)).toContinuousLinearMap) _ Θ
    exact (hunit (Θ *ᵥ x i) (y i)).comp Θ
      (mulVecRowLinear (K := K) (x i)).toContinuousLinearMap.hasFDerivAt
  have hd : frobeniusInnerCLM (Matrix.of fun k j ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, gradUnit (Θ *ᵥ x i) (y i) k * x i j) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (∑ k : Fin K, gradUnit (Θ *ᵥ x i) (y i) k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp
        (mulVecRowLinear (K := K) (x i)).toContinuousLinearMap := by
    ext Δ
    simp only [frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply,
      smul_apply, sum_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      mulVecRowLinear, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.proj_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hd ▸ (HasFDerivAt.fun_sum hterm).const_mul (n : ℝ)⁻¹

/-- Fréchet derivative of `multinomialLoss x y` under the Frobenius pairing when `0 < K`. -/
theorem hasFDerivAt_multinomialLoss {K P n : ℕ} (hK : 0 < K) (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) :
    HasFDerivAt (multinomialLoss x y) (frobeniusInnerCLM (multinomialLossGrad x y Θ)) Θ := by
  have heq : multinomialLoss x y =
      fun Θ' ↦ (n : ℝ)⁻¹ * ∑ i, multinomialUnitLoss (Θ' *ᵥ x i) (y i) := by
    ext Θ'; simp [multinomialLoss_apply]
  exact heq ▸ hasFDerivAt_avg_mulVec multinomialUnitLoss multinomialUnitLossGrad
    (hasFDerivAt_multinomialUnitLoss hK) x y Θ

/-- Fréchet derivative of `poissonLoss x y` under the Frobenius pairing. -/
theorem hasFDerivAt_poissonLoss {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ)
    (Θ : Matrix (Fin K) (Fin P) ℝ) :
    HasFDerivAt (poissonLoss x y) (frobeniusInnerCLM (poissonLossGrad x y Θ)) Θ := by
  have heq : poissonLoss x y =
      fun Θ' ↦ (n : ℝ)⁻¹ * ∑ i, poissonUnitLoss (Θ' *ᵥ x i) (y i) := by
    ext Θ'; simp [poissonLoss_apply]
  exact heq ▸ hasFDerivAt_avg_mulVec poissonUnitLoss poissonUnitLossGrad
    hasFDerivAt_poissonUnitLoss x y Θ

private lemma hasFDerivAt_leftMul_comp {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    {loss : Matrix L N ℝ → ℝ} {grad : Matrix L N ℝ → Matrix L N ℝ} (H : Matrix L M ℝ)
    (hloss : ∀ Θ, HasFDerivAt loss (frobeniusInnerCLM (grad Θ)) Θ) (B : Matrix M N ℝ) :
    HasFDerivAt (fun B' ↦ loss (H * B')) (frobeniusInnerCLM (Hᵀ * grad (H * B))) B := by
  let LH := (leftMulLinear (N := N) H).toContinuousLinearMap
  have heq : frobeniusInnerCLM (Hᵀ * grad (H * B)) = (frobeniusInnerCLM (grad (H * B))).comp LH :=
    by ext Δ; simp [LH, leftMulLinear, (inner_leftMul_eq_transpose_mul H (grad (H * B)) Δ).symm]
  exact heq ▸ (hloss (H * B)).comp B LH.hasFDerivAt

/-- Fréchet derivative of `reparamMultinomialLoss J U x y` when `0 < ∏ k, J k`. -/
theorem hasFDerivAt_reparamMultinomialLoss {q d P n : ℕ} (J : Fin q → ℕ)
    (hJ : 0 < ∏ k : Fin q, J k) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    HasFDerivAt (reparamMultinomialLoss J U x y)
      (frobeniusInnerCLM (reparamMultinomialLossGrad J U x y B)) B := by
  simpa only [reparamMultinomialLoss_def, reparamMultinomialLossGrad_def] using
    hasFDerivAt_leftMul_comp (stackedBasis J U d) (hasFDerivAt_multinomialLoss hJ x y) B

/-- Fréchet derivative of `reparamPoissonLoss J U x y`. -/
theorem hasFDerivAt_reparamPoissonLoss {q d P n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    HasFDerivAt (reparamPoissonLoss J U x y)
      (frobeniusInnerCLM (reparamPoissonLossGrad J U x y B)) B := by
  simpa only [reparamPoissonLoss_def, reparamPoissonLossGrad_def] using
    hasFDerivAt_leftMul_comp (stackedBasis J U d) (hasFDerivAt_poissonLoss x y) B

/-- Global convexity of `multinomialUnitLoss · y` when `0 < K` and `0 ≤ ∑ k, y k`. -/
theorem convexOn_multinomialUnitLoss {K : ℕ} (hK : 0 < K) {y : Fin K → ℝ}
    (hy : 0 ≤ ∑ k : Fin K, y k) :
    ConvexOn ℝ Set.univ (fun η : Fin K → ℝ ↦ multinomialUnitLoss η y) := by
  refine ⟨convex_univ, fun η₁ _ η₂ _ a b ha hb hab ↦ ?_⟩
  have hlse := (Finset.convexOn_univ_logSumExp ⟨⟨0, hK⟩, Finset.mem_univ _⟩).2
    (Set.mem_univ η₁) (Set.mem_univ η₂) ha hb hab
  simp only [multinomialUnitLoss_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add,
    dotProduct_smul]
  have hlog := mul_le_mul_of_nonneg_left hlse hy
  simp only [Finset.logSumExp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlog
  linarith

/-- Global convexity of `poissonUnitLoss · y`. -/
theorem convexOn_poissonUnitLoss {K : ℕ} (y : Fin K → ℝ) :
    ConvexOn ℝ Set.univ (fun η : Fin K → ℝ ↦ poissonUnitLoss η y) := by
  refine ⟨convex_univ, fun η₁ _ η₂ _ a b ha hb hab ↦ ?_⟩
  simp only [poissonUnitLoss_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add,
    dotProduct_smul]
  have hexp : ∑ k : Fin K, Real.exp (a * η₁ k + b * η₂ k) ≤
      ∑ k : Fin K, (a * Real.exp (η₁ k) + b * Real.exp (η₂ k)) :=
    Finset.sum_le_sum fun k _ ↦ convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hsum : a * ∑ k : Fin K, Real.exp (η₁ k) + b * ∑ k : Fin K, Real.exp (η₂ k) =
      ∑ k : Fin K, (a * Real.exp (η₁ k) + b * Real.exp (η₂ k)) := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  linarith

private lemma convexOn_avg_mulVec {K P n : ℕ} (lossUnit : (Fin K → ℝ) → (Fin K → ℝ) → ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ)
    (hc : ∀ i, ConvexOn ℝ Set.univ (fun η ↦ lossUnit η (y i))) :
    ConvexOn ℝ Set.univ (fun Θ : Matrix (Fin K) (Fin P) ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, lossUnit (Θ *ᵥ x i) (y i)) := by
  refine ⟨convex_univ, fun Θ₁ _ Θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hi : ∀ i, lossUnit ((a • Θ₁ + b • Θ₂) *ᵥ x i) (y i) ≤
      a * lossUnit (Θ₁ *ᵥ x i) (y i) + b * lossUnit (Θ₂ *ᵥ x i) (y i) := fun i ↦ by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_eq_mul] using
      (hc i).2 (Set.mem_univ (Θ₁ *ᵥ x i)) (Set.mem_univ (Θ₂ *ᵥ x i)) ha hb hab
  calc (n : ℝ)⁻¹ * ∑ i, lossUnit ((a • Θ₁ + b • Θ₂) *ᵥ x i) (y i)
      ≤ (n : ℝ)⁻¹ * ∑ i, (a * lossUnit (Θ₁ *ᵥ x i) (y i) + b * lossUnit (Θ₂ *ᵥ x i) (y i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i) (by positivity)
    _ = a * ((n : ℝ)⁻¹ * ∑ i, lossUnit (Θ₁ *ᵥ x i) (y i)) +
          b * ((n : ℝ)⁻¹ * ∑ i, lossUnit (Θ₂ *ᵥ x i) (y i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Global convexity of `multinomialLoss x y` when `0 < K` and all `y i` have nonnegative sum. -/
theorem convexOn_multinomialLoss {K P n : ℕ} (hK : 0 < K) (x : Fin n → Fin P → ℝ)
    {y : Fin n → Fin K → ℝ} (hy : ∀ i, 0 ≤ ∑ k : Fin K, y i k) :
    ConvexOn ℝ Set.univ (multinomialLoss x y) := by
  simpa only [multinomialLoss_def] using
    convexOn_avg_mulVec multinomialUnitLoss x y fun i ↦ convexOn_multinomialUnitLoss hK (hy i)

/-- Global convexity of `poissonLoss x y`. -/
theorem convexOn_poissonLoss {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ) :
    ConvexOn ℝ Set.univ (poissonLoss x y) := by
  simpa only [poissonLoss_def] using
    convexOn_avg_mulVec poissonUnitLoss x y fun i ↦ convexOn_poissonUnitLoss (y i)

/-- Global convexity of `reparamMultinomialLoss J U x y` when `0 < ∏ k, J k`. -/
theorem convexOn_reparamMultinomialLoss {q d P n : ℕ} (J : Fin q → ℕ)
    (hJ : 0 < ∏ k : Fin q, J k) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) {y : Fin n → Fin (∏ k, J k) → ℝ}
    (hy : ∀ i, 0 ≤ ∑ k : Fin (∏ k, J k), y i k) :
    ConvexOn ℝ Set.univ (reparamMultinomialLoss (d := d) J U x y) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ by
    simpa only [reparamMultinomialLoss_apply, Matrix.mul_add, Matrix.mul_smul] using
      (convexOn_multinomialLoss hJ x hy).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩

/-- Global convexity of `reparamPoissonLoss J U x y`. -/
theorem convexOn_reparamPoissonLoss {q d P n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ) :
    ConvexOn ℝ Set.univ (reparamPoissonLoss (d := d) J U x y) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ by
    simpa only [reparamPoissonLoss_apply, Matrix.mul_add, Matrix.mul_smul] using
      (convexOn_poissonLoss x y).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩

end GradientsAndConvexity

/-! ### 2. Quadratic majorization, MM descent, and closed-form group-lasso prox -/

section MajorizationAndProx

private noncomputable def matToLp {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun A := WithLp.toLp 2 fun p ↦ A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]

private lemma matToLp_inner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    inner ℝ (matToLp A) (matToLp B) = ⟪A, B⟫_ℝ := by
  simp [matToLp, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

private noncomputable def lpToMatLinear {m n : Type*} :
    EuclideanSpace ℝ (m × n) →ₗ[ℝ] Matrix m n ℝ where
  toFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Quadratic upper majorant lemma (`descent lemma`): an `L`-smooth function on a real
inner-product space satisfies `f x ≤ f xCurr + ⟪grad xCurr, x - xCurr⟫ + (L / 2) * ‖x - xCurr‖^2`.
-/
theorem quadraticMajorant_of_lipschitzGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {grad : H → H} {L : ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hlip : ∀ z₁ z₂, ‖grad z₁ - grad z₂‖ ≤ L * ‖z₁ - z₂‖) (xCurr x : H) :
    f x ≤ f xCurr + inner ℝ (grad xCurr) (x - xCurr) + (L / 2) * ‖x - xCurr‖ ^ 2 := by
  let d : H := x - xCurr
  let h : ℝ → ℝ := fun t ↦
    f (xCurr + t • d) - inner ℝ (grad xCurr) (t • d) - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  let h' : ℝ → ℝ := fun t ↦ inner ℝ (grad (xCurr + t • d) - grad xCurr) d - L * t * ‖d‖ ^ 2
  have hh : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ f (xCurr + s • d)) (inner ℝ (grad (xCurr + t • d)) d) t := by
      convert (hf (xCurr + t • d)).comp_hasDerivAt t
        (((hasDerivAt_id' t).smul_const d).const_add xCurr) using 1
      · rfl
      · simp
    have h2 : HasDerivAt (fun s : ℝ ↦ inner ℝ (grad xCurr) (s • d))
        (inner ℝ (grad xCurr) d) t := by
      simpa only [real_inner_smul_right, smul_eq_mul, one_mul] using
        (hasDerivAt_id' t).mul_const (inner ℝ (grad xCurr) d)
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)) using 1; ring
    convert (h1.sub h2).sub h3 using 1; simp [h', inner_sub_left]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one
    (fun t _ ↦ (hh t).continuousAt.continuousWithinAt) (fun t _ ↦ hh t)
  have hnonpos : h' c ≤ 0 := by
    have hlip_c : ‖grad (xCurr + c • d) - grad xCurr‖ ≤ L * (c * ‖d‖) := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hc.1] using hlip (xCurr + c • d) xCurr
    linarith [real_inner_le_norm (grad (xCurr + c • d) - grad xCurr) d,
      mul_le_mul_of_nonneg_right hlip_c (norm_nonneg d),
      show L * (c * ‖d‖) * ‖d‖ = L * c * ‖d‖ ^ 2 by ring]
  have hdiff : h 1 - h 0 ≤ 0 := by rw [sub_zero, div_one] at hslope; exact hslope ▸ hnonpos
  simp only [h, zero_smul, add_zero, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, one_smul, one_pow, mul_one,
    d, add_sub_cancel] at hdiff
  linarith

/-- Frobenius matrix version of `quadraticMajorant_of_lipschitzGrad`. -/
theorem quadraticMajorant_of_frobeniusGrad {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {grad : Matrix m n ℝ → Matrix m n ℝ} {L : ℝ}
    (hf : ∀ z, HasFDerivAt f (frobeniusInnerCLM (grad z)) z)
    (hlip : ∀ z₁ z₂, ‖grad z₁ - grad z₂‖ ≤ L * ‖z₁ - z₂‖) (BCurr B : Matrix m n ℝ) :
    f B ≤ f BCurr + ⟪grad BCurr, B - BCurr⟫_ℝ + (L / 2) * ‖B - BCurr‖ ^ 2 := by
  let e := matToLp (m := m) (n := n)
  let lpToMatCLM := (lpToMatLinear (m := m) (n := n)).toContinuousLinearMap
  have hsymm : ∀ z, lpToMatCLM z = e.symm z := fun _ ↦ rfl
  have hf' : ∀ z : EuclideanSpace ℝ (m × n),
      HasFDerivAt (f ∘ lpToMatCLM) (innerSL ℝ (e (grad (e.symm z)))) z := fun z ↦ by
    have heq : (innerSL ℝ (e (grad (e.symm z))) : EuclideanSpace ℝ (m × n) →L[ℝ] ℝ) =
        (frobeniusInnerCLM (grad (e.symm z))).comp lpToMatCLM := by
      ext Δ; change _ = ⟪grad (e.symm z), e.symm Δ⟫_ℝ
      rw [← matToLp_inner (grad (e.symm z)) (e.symm Δ), e.apply_symm_apply]; rfl
    exact heq ▸ (hf (e.symm z)).comp z lpToMatCLM.hasFDerivAt
  have hmaj := quadraticMajorant_of_lipschitzGrad hf' (fun z₁ z₂ ↦ by
    simpa [← map_sub, e.norm_map] using hlip (e.symm z₁) (e.symm z₂)) (e BCurr) (e B)
  simp only [Function.comp_apply, hsymm, e.symm_apply_apply] at hmaj
  rwa [← map_sub, e.norm_map, matToLp_inner] at hmaj

/-- Majorize-minimization monotone descent on Frobenius matrix spaces. -/
theorem reparam_mm_descent {m n : Type*} [Fintype m] [Fintype n]
    {loss pen : Matrix m n ℝ → ℝ} {grad BCurr BNext : Matrix m n ℝ} {L lam : ℝ} (hL : 0 < L)
    (hmaj : ∀ B, loss B ≤ loss BCurr + ⟪grad, B - BCurr⟫_ℝ + (L / 2) * ‖B - BCurr‖ ^ 2)
    (hprox : ∀ B,
      (1 / 2 : ℝ) * ‖BNext - (BCurr - L⁻¹ • grad)‖ ^ 2 + (lam / L) * pen BNext ≤
        (1 / 2 : ℝ) * ‖B - (BCurr - L⁻¹ • grad)‖ ^ 2 + (lam / L) * pen B) :
    loss BNext + lam * pen BNext ≤ loss BCurr + lam * pen BCurr := by
  let e := matToLp (m := m) (n := n)
  have hx : ∀ (A : Matrix m n ℝ) (x : EuclideanSpace ℝ (m × n)), x - e A = e (e.symm x - A) :=
    fun _ _ ↦ by simp [map_sub]
  have hmaj' : ∀ x : EuclideanSpace ℝ (m × n), loss (e.symm x) ≤
      loss (e.symm (e BCurr)) + inner ℝ (e grad) (x - e BCurr) + (L / 2) * ‖x - e BCurr‖ ^ 2 :=
    fun x ↦ by
      have h1 : inner ℝ (e grad) (x - e BCurr) = ⟪grad, e.symm x - BCurr⟫_ℝ := by
        rw [hx]; exact matToLp_inner grad (e.symm x - BCurr)
      have h2 : ‖x - e BCurr‖ = ‖e.symm x - BCurr‖ := by rw [hx, e.norm_map]
      simpa only [e.symm_apply_apply, h1, h2] using hmaj (e.symm x)
  have hprox' : ∀ x : EuclideanSpace ℝ (m × n),
      (1 / 2 : ℝ) * ‖e BNext - (e BCurr - L⁻¹ • e grad)‖ ^ 2 + (lam / L) * pen (e.symm (e BNext)) ≤
        (1 / 2 : ℝ) * ‖x - (e BCurr - L⁻¹ • e grad)‖ ^ 2 + (lam / L) * pen (e.symm x) := fun x ↦ by
    have h1 : ‖e BNext - (e BCurr - L⁻¹ • e grad)‖ = ‖BNext - (BCurr - L⁻¹ • grad)‖ := by
      rw [← map_smul, ← map_sub, ← map_sub, e.norm_map]
    have h2 : ‖x - (e BCurr - L⁻¹ • e grad)‖ = ‖e.symm x - (BCurr - L⁻¹ • grad)‖ := by
      rw [← map_smul, ← map_sub, hx, e.norm_map]
    simpa only [e.symm_apply_apply, h1, h2] using hprox (e.symm x)
  simpa only [e.symm_apply_apply] using Optimization.mm_descent_of_quadratic_majorant
    (loss := fun x ↦ loss (e.symm x)) (pen := fun x ↦ pen (e.symm x)) hL hmaj' hprox'

/-- Closed-form proximal group-lasso update (`\label{equ:proximal}` for `Ω_G`). -/
noncomputable def proxGroupLassoStep {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (lam L : ℝ)
    (Bcurr grad : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ :=
  Matrix.of fun ⟨S, r⟩ col ↦ let ⟨j, c⟩ := finSigmaFinEquiv.symm col
    Optimization.weightedBlockSoftThreshold ((lam * w S.1 j) / L)
      (colBlock pBlk (betaSlice Bcurr S - L⁻¹ • betaSlice grad S) j) r c
theorem proxGroupLassoStep_def {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (lam L : ℝ)
    (Bcurr grad : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    proxGroupLassoStep J pBlk w lam L Bcurr grad = Matrix.of fun ⟨S, r⟩ col ↦
      let ⟨j, c⟩ := finSigmaFinEquiv.symm col
      Optimization.weightedBlockSoftThreshold ((lam * w S.1 j) / L)
        (colBlock pBlk (betaSlice Bcurr S - L⁻¹ • betaSlice grad S) j) r c := by rfl
@[simp, grind =] theorem proxGroupLassoStep_apply {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (lam L : ℝ)
    (Bcurr grad : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    (sc : Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
    (col : Fin (∑ j, pBlk j)) :
    proxGroupLassoStep J pBlk w lam L Bcurr grad sc col =
      Optimization.weightedBlockSoftThreshold ((lam * w sc.1.1 (finSigmaFinEquiv.symm col).1) / L)
        (colBlock pBlk (betaSlice Bcurr sc.1 - L⁻¹ • betaSlice grad sc.1)
          (finSigmaFinEquiv.symm col).1)
        sc.2 (finSigmaFinEquiv.symm col).2 := by rfl

/-- Blockwise extraction of `proxGroupLassoStep`. -/
theorem colBlock_betaSlice_proxGroupLassoStep {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (lam L : ℝ)
    (Bcurr grad : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    colBlock pBlk (betaSlice (proxGroupLassoStep J pBlk w lam L Bcurr grad) S) j =
      Optimization.weightedBlockSoftThreshold ((lam * w S.1 j) / L)
        (colBlock pBlk (betaSlice Bcurr S - L⁻¹ • betaSlice grad S) j) := by
  ext r c; simp only [colBlock_apply, betaSlice_apply, proxGroupLassoStep_apply]
  rw [Equiv.symm_apply_apply]

/-- Explicit paper formula for each `(S, j)` block of `proxGroupLassoStep` when `0 < L`. -/
theorem colBlock_betaSlice_proxGroupLassoStep_of_pos {q d t : ℕ} (J : Fin q → ℕ)
    (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ) (lam : ℝ) {L : ℝ} (hL : 0 < L)
    (Bcurr grad : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ)
    (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    colBlock pBlk (betaSlice (proxGroupLassoStep J pBlk w lam L Bcurr grad) S) j =
      max (1 - (lam * w S.1 j) /
        ‖L • colBlock pBlk (betaSlice Bcurr S) j - colBlock pBlk (betaSlice grad S) j‖) 0 •
        (colBlock pBlk (betaSlice Bcurr S) j - L⁻¹ • colBlock pBlk (betaSlice grad S) j) := by
  rw [colBlock_betaSlice_proxGroupLassoStep, Optimization.weightedBlockSoftThreshold_def]
  set v := colBlock pBlk (betaSlice Bcurr S) j - L⁻¹ • colBlock pBlk (betaSlice grad S) j
  have hLv : L • colBlock pBlk (betaSlice Bcurr S) j - colBlock pBlk (betaSlice grad S) j =
      L • v := by simp [v, smul_sub, smul_smul, mul_inv_cancel₀ hL.ne']
  rw [show colBlock pBlk (betaSlice Bcurr S - L⁻¹ • betaSlice grad S) j = v by simp [v], hLv,
    norm_smul, Real.norm_eq_abs, abs_of_pos hL, div_div, mul_comm L ‖v‖, ← div_div]

private lemma frobenius_norm_sq_eq_sum_blocks {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    (M : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    ‖M‖ ^ 2 = ∑ g : {S // S ∈ assocSpace q d} × Fin t,
      ‖colBlock pBlk (betaSlice M g.1) g.2‖ ^ 2 := by
  conv_lhs => rw [← stackBeta_betaSlice M, frobenius_norm_sq_stackBeta]
  simp_rw [frobenius_norm_sq_eq_sum_colBlock]
  exact (Fintype.sum_prod_type fun g : {S // S ∈ assocSpace q d} × Fin t ↦
    ‖colBlock pBlk (betaSlice M g.1) g.2‖ ^ 2).symm

/-- Global proximal optimality of `proxGroupLassoStep` for the group-lasso proximal subproblem. -/
theorem isMinOn_proxGroupLassoStep {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ)
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S ∈ assocSpace q d, ∀ j : Fin t, 0 ≤ w S j)
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L)
    (Bcurr grad B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin (∑ j, pBlk j)) ℝ) :
    (1 / 2 : ℝ) * ‖proxGroupLassoStep J pBlk w lam L Bcurr grad - (Bcurr - L⁻¹ • grad)‖ ^ 2 +
        (lam / L) * groupLassoPenalty J pBlk w
          (betaSlice (proxGroupLassoStep J pBlk w lam L Bcurr grad)) ≤
      (1 / 2 : ℝ) * ‖B - (Bcurr - L⁻¹ • grad)‖ ^ 2 +
        (lam / L) * groupLassoPenalty J pBlk w (betaSlice B) := by
  let G := {S // S ∈ assocSpace q d} × Fin t
  let v : (g : G) → EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1) × Fin (pBlk g.2)) :=
    fun g ↦ matToLp (colBlock pBlk (betaSlice (Bcurr - L⁻¹ • grad) g.1) g.2)
  let u : (g : G) → EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1) × Fin (pBlk g.2)) :=
    fun g ↦ matToLp (colBlock pBlk (betaSlice B g.1) g.2)
  let w' : G → ℝ := fun g ↦ w g.1.1 g.2
  have hprox := Optimization.isMinOn_groupLasso_prox (div_nonneg hlam hL.le)
    (fun g ↦ hw g.1.1 g.1.2 g.2) v u
  let Bnext := proxGroupLassoStep J pBlk w lam L Bcurr grad
  have hnext : ∀ g : G, matToLp (colBlock pBlk (betaSlice Bnext g.1) g.2) =
      Optimization.weightedBlockSoftThreshold ((lam / L) * w' g) (v g) := fun g ↦ by
    simp only [Bnext, colBlock_betaSlice_proxGroupLassoStep,
      Optimization.weightedBlockSoftThreshold_def, div_mul_eq_mul_div, v, w', map_smul,
      matToLp.norm_map, betaSlice_sub, betaSlice_smul]
  have hnorm1 : ‖Bnext - (Bcurr - L⁻¹ • grad)‖ ^ 2 =
      ∑ g : G, ‖Optimization.weightedBlockSoftThreshold ((lam / L) * w' g) (v g) - v g‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_blocks]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← hnext g, betaSlice_sub, colBlock_sub, ← map_sub, matToLp.norm_map]
  have hnorm2 : ‖B - (Bcurr - L⁻¹ • grad)‖ ^ 2 = ∑ g : G, ‖u g - v g‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_blocks]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [u, v, ← map_sub, matToLp.norm_map]
  have hpen1 : groupLassoPenalty J pBlk w (betaSlice Bnext) = Optimization.groupLassoNorm w'
      (fun g ↦ Optimization.weightedBlockSoftThreshold ((lam / L) * w' g) (v g)) := by
    rw [groupLassoPenalty_apply, Optimization.groupLassoNorm_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [w']; rw [← hnext ⟨S, j⟩, matToLp.norm_map]
  have hpen2 : groupLassoPenalty J pBlk w (betaSlice B) = Optimization.groupLassoNorm w' u := by
    rw [groupLassoPenalty_apply, Optimization.groupLassoNorm_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [u, w', matToLp.norm_map]
  rw [hnorm1, hnorm2, hpen1, hpen2]
  exact hprox

end MajorizationAndProx

/-! ### 3. Softmax Jacobian bound, multinomial gradient Lipschitzness, and Erratum 1 -/

section SoftmaxAndLipschitz

/-- Sharp Popoviciu-type variance bound on the probability simplex:
`∑ k, π k * v k ^ 2 - (∑ k, π k * v k) ^ 2 ≤ (1 / 2) * ∑ k, v k ^ 2`. -/
theorem var_le_half_norm_sq {K : ℕ} {π : Fin K → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k)
    (hπ_sum : (∑ k : Fin K, π k) = 1) (v : Fin K → ℝ) :
    (∑ k : Fin K, π k * v k ^ 2) - (∑ k : Fin K, π k * v k) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ k : Fin K, v k ^ 2 := by
  by_cases hle : ∀ k, π k ≤ 1 / 2
  · calc (∑ k, π k * v k ^ 2) - (∑ k, π k * v k) ^ 2
        ≤ ∑ k, π k * v k ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ ∑ k, (1 / 2 : ℝ) * v k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * ∑ k, v k ^ 2 := by rw [← Finset.mul_sum]
  · push Not at hle; obtain ⟨k₀, hk₀⟩ := hle
    let s := Finset.univ.erase k₀; let p := π k₀; let q := 1 - p
    let S₁ := ∑ k ∈ s, π k * v k; let S₂ := ∑ k ∈ s, π k * v k ^ 2; let R₂ := ∑ k ∈ s, v k ^ 2
    have hq_eq : ∑ k ∈ s, π k = q := by
      linarith [Finset.add_sum_erase Finset.univ π (Finset.mem_univ k₀)]
    have hq_nn : 0 ≤ q := hq_eq ▸ Finset.sum_nonneg fun k _ ↦ hπ_nonneg k
    have hS₂ : ∑ k, π k * v k ^ 2 = p * v k₀ ^ 2 + S₂ :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ π k * v k ^ 2) (Finset.mem_univ k₀)).symm
    have hS₁ : ∑ k, π k * v k = p * v k₀ + S₁ :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ π k * v k) (Finset.mem_univ k₀)).symm
    have hR₂ : ∑ k, v k ^ 2 = v k₀ ^ 2 + R₂ :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ v k ^ 2) (Finset.mem_univ k₀)).symm
    rcases hq_nn.eq_or_lt with hq0 | hq_pos
    · have hπ0 : ∀ k ∈ s, π k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hπ_nonneg j).mp (hq_eq.trans hq0.symm)
      have h10 : S₁ = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [hπ0 k hk]
      have h20 : S₂ = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [hπ0 k hk]
      rw [hS₂, hS₁, show p = 1 by linarith, h10, h20]
      nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (v k)]
    · have hcs : S₁ ^ 2 ≤ q * S₂ := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ Real.sqrt (π k))
          (fun k ↦ Real.sqrt (π k) * v k)
        have h1 : (∑ k ∈ s, Real.sqrt (π k) * (Real.sqrt (π k) * v k)) = S₁ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hπ_nonneg k)]
        have h2 : (∑ k ∈ s, Real.sqrt (π k) ^ 2) = q :=
          hq_eq ▸ Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hπ_nonneg k)
        have h3 : (∑ k ∈ s, (Real.sqrt (π k) * v k) ^ 2) = S₂ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ_nonneg k)]
        rwa [h1, h2, h3] at h
      have hid : q * (2 * p * q * v k₀ ^ 2 + 2 * p * S₂ -
          (p * v k₀ ^ 2 + S₂ - (p * v k₀ + S₁) ^ 2)) =
          p * (q * v k₀ + S₁) ^ 2 + (2 * p - 1) * (q * S₂ - S₁ ^ 2) := by dsimp [q]; ring
      have hb1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right (hid ▸ add_nonneg
        (mul_nonneg (hπ_nonneg k₀) (sq_nonneg _))
        (mul_nonneg (by linarith) (sub_nonneg.mpr hcs))) hq_pos)
      have hS₂_le : S₂ ≤ q * R₂ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (hq_eq ▸ Finset.single_le_sum (fun j _ ↦ hπ_nonneg j) hk) (sq_nonneg _)
      have hpq : 2 * p * q ≤ 1 / 2 := by
        have : 4 * p * q = 1 - (p - q) ^ 2 := by dsimp [q]; ring
        linarith [sq_nonneg (p - q)]
      rw [hS₂, hS₁, hR₂]
      nlinarith [mul_le_mul_of_nonneg_left hS₂_le (by linarith : 0 ≤ 2 * p),
        sq_nonneg (v k₀), Finset.sum_nonneg fun k (_ : k ∈ s) ↦ sq_nonneg (v k)]

/-- Euclidean operator bound `1 / 2` on the Jacobian of `softmaxProb`. -/
theorem norm_softmaxDeriv_le {K : ℕ} (η v : Fin K → ℝ) :
    ‖WithLp.toLp 2 (fun k ↦ softmaxProb η k * (v k - ∑ j : Fin K, softmaxProb η j * v j))‖ ≤
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖ := by
  by_cases hK : K = 0
  · subst hK; simp [EuclideanSpace.norm_eq]
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  let π := softmaxProb η
  have hπ_nn : ∀ k, 0 ≤ π k := softmaxProb_nonneg η
  have hπ_sum : ∑ k : Fin K, π k = 1 := sum_softmaxProb hK_pos η
  let Jv : Fin K → ℝ := fun k ↦ π k * (v k - ∑ j : Fin K, π j * v j)
  let B : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun a b ↦
    (∑ k : Fin K, π k * a k * b k) - (∑ k : Fin K, π k * a k) * (∑ k : Fin K, π k * b k)
  let f : (Fin K → ℝ) → Fin K → ℝ := fun a k ↦ Real.sqrt (π k) * (a k - ∑ j, π j * a j)
  have hf_sum : ∀ a b, ∑ k, f a k * f b k = B a b := fun a b ↦ by
    let μa := ∑ j, π j * a j; let μb := ∑ j, π j * b j
    calc ∑ k, f a k * f b k
        = ∑ k, (π k * a k * b k - μa * (π k * b k) - μb * (π k * a k) + μa * μb * π k) :=
          Finset.sum_congr rfl fun k _ ↦ calc
            f a k * f b k = (Real.sqrt (π k) * Real.sqrt (π k)) * (a k - μa) * (b k - μb) := by
                dsimp [f, μa, μb]; ring
            _ = _ := by rw [Real.mul_self_sqrt (hπ_nn k)]; ring
      _ = B a b := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum]
          dsimp [B, μa, μb]; ring
  have hB_diag : ∀ a, 0 ≤ B a a := fun a ↦
    hf_sum a a ▸ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hB_cs : ∀ a b, B a b ^ 2 ≤ B a a * B b b := fun a b ↦ by
    simpa only [sq, hf_sum] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f a) (f b)
  have hBJv : B Jv v = ‖WithLp.toLp 2 Jv‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [B, Jv, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB_half : ∀ a, B a a ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 a‖ ^ 2 := fun a ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    simpa [B, sq, mul_assoc] using var_le_half_norm_sq hπ_nn hπ_sum a
  have hsq_le := (hBJv ▸ hB_cs Jv v).trans (mul_le_mul (hB_half Jv) (hB_half v)
    (hB_diag v) (by positivity))
  have hgoal_sq : ‖WithLp.toLp 2 Jv‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rcases (norm_nonneg (WithLp.toLp 2 Jv)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have := pow_pos hpos 2; nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hgoal_sq

/-- Global `(1 / 2)`-Lipschitz continuity of `softmaxProb` in the Euclidean `L2` norm. -/
theorem norm_softmaxProb_sub_le {K : ℕ} (hK : 0 < K) (η₁ η₂ : Fin K → ℝ) :
    ‖WithLp.toLp 2 (softmaxProb η₁) - WithLp.toLp 2 (softmaxProb η₂)‖ ≤
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 η₁ - WithLp.toLp 2 η₂‖ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)
  let F : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun η ↦ WithLp.toLp 2 (softmaxProb η.ofLp)
  let Jclm : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    fun η ↦ e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun k ↦
      softmaxProb η.ofLp k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k -
        ∑ j : Fin K, softmaxProb η.ofLp j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j)).comp
      e.toContinuousLinearMap)
  have hF_deriv : ∀ η : EuclideanSpace ℝ (Fin K), HasFDerivAt F (Jclm η) η := fun η ↦ by
    let proj := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
    have hS : 0 < ∑ j : Fin K, Real.exp (η.ofLp j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hsum : HasFDerivAt (fun z : Fin K → ℝ ↦ ∑ j : Fin K, Real.exp (z j))
        (∑ j : Fin K, Real.exp (η.ofLp j) • proj j) η.ofLp :=
      HasFDerivAt.fun_sum fun j _ ↦ (proj j).hasFDerivAt.exp
    have hcoord : ∀ k : Fin K, HasFDerivAt (fun z : Fin K → ℝ ↦ softmaxProb z k)
        (softmaxProb η.ofLp k • (proj k - ∑ j : Fin K, softmaxProb η.ofLp j • proj j))
        η.ofLp := fun k ↦ by
      have hf : (fun z : Fin K → ℝ ↦ softmaxProb z k) =
          (fun z ↦ Real.exp (z k)) * (fun z ↦ (∑ j : Fin K, Real.exp (z j))⁻¹) := by
        ext z; simp [softmaxProb_apply, div_eq_mul_inv]
      have hd : softmaxProb η.ofLp k • (proj k - ∑ j : Fin K, softmaxProb η.ofLp j • proj j) =
          Real.exp (η.ofLp k) • -((∑ j, Real.exp (η.ofLp j)) ^ 2)⁻¹ •
            (∑ j, Real.exp (η.ofLp j) • proj j) +
            (∑ j, Real.exp (η.ofLp j))⁻¹ • (Real.exp (η.ofLp k) • proj k) := by
        ext v
        simp only [proj, softmaxProb_apply, smul_apply, sub_apply, sum_apply,
          ContinuousLinearMap.proj_apply, add_apply, smul_eq_mul, div_eq_mul_inv]
        rw [show (∑ j : Fin K, Real.exp (η.ofLp j) * (∑ j', Real.exp (η.ofLp j'))⁻¹ * v j) =
          (∑ j : Fin K, Real.exp (η.ofLp j) * v j) * (∑ j', Real.exp (η.ofLp j'))⁻¹ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
        field_simp [hS.ne']; ring
      rw [hf, hd]; exact ((proj k).hasFDerivAt.exp).mul
        ((hasDerivAt_inv hS.ne').comp_hasFDerivAt η.ofLp hsum)
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp η
      ((hasFDerivAt_pi.mpr hcoord).comp η e.hasFDerivAt)
  have hbound : ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin K))), ‖fderiv ℝ F η‖ ≤ (1 / 2 : ℝ) :=
    fun η _ ↦ by
      rw [(hF_deriv η).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have heq : Jclm η v = WithLp.toLp 2 (fun k ↦
          softmaxProb η.ofLp k * (v.ofLp k - ∑ j : Fin K, softmaxProb η.ofLp j * v.ofLp j)) := by
        ext k; simp [Jclm, e]
      exact heq ▸ norm_softmaxDeriv_le η.ofLp v.ofLp
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun η _ ↦ (hF_deriv η).differentiableAt)
    hbound (Set.mem_univ (WithLp.toLp 2 η₁)) (Set.mem_univ (WithLp.toLp 2 η₂))

/-- Design matrix `X = [x_1, …, x_n] ∈ ℝ^{P × n}` whose `i`-th column is `x i`. -/
def designMatrix {P n : ℕ} (x : Fin n → Fin P → ℝ) : Matrix (Fin P) (Fin n) ℝ :=
  Matrix.of fun j i ↦ x i j
theorem designMatrix_def {P n : ℕ} (x : Fin n → Fin P → ℝ) :
    designMatrix x = Matrix.of fun j i ↦ x i j := by rfl
@[simp, grind =] theorem designMatrix_apply {P n : ℕ} (x : Fin n → Fin P → ℝ)
    (j : Fin P) (i : Fin n) : designMatrix x j i = x i j := by rfl

/-- Sample Gram matrix `Xᵀ X ∈ ℝ^{n × n}`. -/
def designGram {P n : ℕ} (x : Fin n → Fin P → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (designMatrix x)ᵀ * designMatrix x
theorem designGram_def {P n : ℕ} (x : Fin n → Fin P → ℝ) :
    designGram x = (designMatrix x)ᵀ * designMatrix x := by rfl
@[simp, grind =] theorem designGram_apply {P n : ℕ} (x : Fin n → Fin P → ℝ) (i₁ i₂ : Fin n) :
    designGram x i₁ i₂ = x i₁ ⬝ᵥ x i₂ := by simp [designGram_def, Matrix.mul_apply, dotProduct]

/-- Symmetry of the sample Gram matrix `Xᵀ X`. -/
theorem isHermitian_designGram {P n : ℕ} (x : Fin n → Fin P → ℝ) :
    (designGram x).IsHermitian := by ext i j; simp [dotProduct, mul_comm]

/-- Largest eigenvalue `λ_max(A)` of a real Hermitian `n × n` matrix (`0 < n`). -/
noncomputable def maxEigenvalueHermitian {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ := hA.eigenvalues₀ ⟨0, by simpa using hn⟩
theorem maxEigenvalueHermitian_def {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    maxEigenvalueHermitian hn hA = hA.eigenvalues₀ ⟨0, by simpa using hn⟩ := by rfl

private lemma inner_toEuclideanLin_le_maxEigenvalueHermitian {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ maxEigenvalueHermitian hn hA * ‖v‖ ^ 2 := by
  let : NeZero n := ⟨hn.ne'⟩; let b := hA.eigenvectorBasis
  have hT_apply : ∀ j : Fin n, A.toEuclideanLin (b j) = hA.eigenvalues j • b j := fun j ↦ by
    ext i; simpa [b, Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis j) i
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = ∑ j : Fin n, hA.eigenvalues j * (b.repr v j) ^ 2 := by
    conv_lhs => rw [(b.sum_repr v).symm]
    rw [map_sum]; simp_rw [map_smul, hT_apply, smul_smul]; rw [b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq, mul_comm, mul_left_comm]
  have hparseval : ‖v‖ ^ 2 = ∑ j : Fin n, (b.repr v j) ^ 2 := by
    have hs := b.sum_sq_norm_inner_right v
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hs; exact hs.symm
  rw [hinner, hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (by rw [Matrix.IsHermitian.eigenvalues, maxEigenvalueHermitian_def]
        exact hA.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)

/-- Nonnegativity of `maxEigenvalueHermitian` for `designGram x`. -/
theorem maxEigenvalueHermitian_designGram_nonneg {P n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin P → ℝ) :
    0 ≤ maxEigenvalueHermitian hn (isHermitian_designGram x) := by
  let hA := isHermitian_designGram x
  let u : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis ⟨0, hn⟩
  have h2 : ‖(designMatrix x).toEuclideanLin u‖ ^ 2 = ⟪u, (designGram x).toEuclideanLin u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply, designGram_def, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 := inner_toEuclideanLin_le_maxEigenvalueHermitian hn hA u
  rw [hA.eigenvectorBasis.orthonormal.1 ⟨0, hn⟩, one_pow, mul_one] at h3
  linarith [sq_nonneg ‖(designMatrix x).toEuclideanLin u‖]

/-- Spectral design bound: `∑ i, ‖M *ᵥ x i‖₂² ≤ λ_max(Xᵀ X) * ‖M‖_F²`. -/
theorem sum_norm_sq_mulVec_le_maxEig {K P n : ℕ} (hn : 0 < n) (x : Fin n → Fin P → ℝ)
    (M : Matrix (Fin K) (Fin P) ℝ) :
    ∑ i : Fin n, ‖WithLp.toLp 2 (M *ᵥ x i)‖ ^ 2 ≤
      maxEigenvalueHermitian hn (isHermitian_designGram x) * ‖M‖ ^ 2 := by
  let X := designMatrix x; let lamMax := maxEigenvalueHermitian hn (isHermitian_designGram x)
  have hLam_nn := maxEigenvalueHermitian_designGram_nonneg hn x
  have hrow : ∀ r : Fin K,
      ‖WithLp.toLp 2 (Xᵀ *ᵥ M r)‖ ^ 2 ≤ lamMax * ‖WithLp.toLp 2 (M r)‖ ^ 2 := fun r ↦ by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Xᵀ *ᵥ M r)
    let w : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 (M r)
    have hv_sq : ‖v‖ ^ 2 = ⟪X.toEuclideanLin v, w⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, Matrix.toLpLin_apply, v, w]
      conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hcs : (‖v‖ ^ 2) ^ 2 ≤ ‖X.toEuclideanLin v‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [hv_sq, ← mul_pow]; exact pow_le_pow_left₀ (hv_sq ▸ sq_nonneg _) (real_inner_le_norm _ _) 2
    have hspec : ‖X.toEuclideanLin v‖ ^ 2 ≤ lamMax * ‖v‖ ^ 2 := by
      have hsq : ‖X.toEuclideanLin v‖ ^ 2 = ⟪v, (designGram x).toEuclideanLin v⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, Matrix.toLpLin_apply, designGram_def, ← Matrix.mulVec_mulVec]
        conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact hsq ▸ inner_toEuclideanLin_le_maxEigenvalueHermitian hn (isHermitian_designGram x) v
    rcases (norm_nonneg v).eq_or_lt with h0 | hv_pos
    · rw [← h0, zero_pow two_ne_zero]; exact mul_nonneg hLam_nn (sq_nonneg _)
    · rw [sq] at hcs; exact le_of_mul_le_mul_right (hcs.trans ((mul_le_mul_of_nonneg_right hspec
        (sq_nonneg _)).trans_eq (by ring))) (pow_pos hv_pos 2)
  have hL : ∑ i : Fin n, ‖WithLp.toLp 2 (M *ᵥ x i)‖ ^ 2 =
      ∑ r : Fin K, ‖WithLp.toLp 2 (Xᵀ *ᵥ M r)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [X, Matrix.mulVec, dotProduct, mul_comm]
  have hR : ‖M‖ ^ 2 = ∑ r : Fin K, ‖WithLp.toLp 2 (M r)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  rw [hL, hR, Finset.mul_sum]; exact Finset.sum_le_sum fun r _ ↦ hrow r

/-- Sharp global gradient Lipschitz bound for `multinomialLoss`:
`((max_i ∑ k, y i k) / (2 * n)) * λ_max(Xᵀ X)`. -/
theorem lipschitz_multinomialLossGrad {K P n : ℕ} (hn : 0 < n) (hK : 0 < K)
    (x : Fin n → Fin P → ℝ) {y : Fin n → Fin K → ℝ} (hy : ∀ i, 0 ≤ ∑ k : Fin K, y i k)
    (Θ₁ Θ₂ : Matrix (Fin K) (Fin P) ℝ) :
    ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖ ≤
      ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          fun i : Fin n ↦ ∑ k : Fin K, y i k) / (2 * (n : ℝ))) *
        maxEigenvalueHermitian hn (isHermitian_designGram x) * ‖Θ₁ - Θ₂‖ := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let nMax : ℝ := Finset.univ.sup' hne fun i : Fin n ↦ ∑ k : Fin K, y i k
  let lamMax := maxEigenvalueHermitian hn (isHermitian_designGram x)
  let Δ := multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnMax_nn : 0 ≤ nMax :=
    (hy ⟨0, hn⟩).trans (Finset.le_sup' (fun i : Fin n ↦ ∑ k : Fin K, y i k) (Finset.mem_univ _))
  have hLam_nn := maxEigenvalueHermitian_designGram_nonneg hn x
  let d : Fin n → Fin K → ℝ := fun i k ↦
    (∑ k' : Fin K, y i k') * (softmaxProb (Θ₁ *ᵥ x i) k - softmaxProb (Θ₂ *ᵥ x i) k)
  have hd_norm : ∀ i : Fin n,
      ‖WithLp.toLp 2 (d i)‖ ≤ (nMax / 2) * ‖WithLp.toLp 2 ((Θ₁ - Θ₂) *ᵥ x i)‖ := fun i ↦ by
    have hsmul : WithLp.toLp 2 (d i) = (∑ k' : Fin K, y i k') •
        (WithLp.toLp 2 (softmaxProb (Θ₁ *ᵥ x i)) - WithLp.toLp 2 (softmaxProb (Θ₂ *ᵥ x i))) := by
      ext k; simp [d]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy i)]
    have hsm := norm_softmaxProb_sub_le hK (Θ₁ *ᵥ x i) (Θ₂ *ᵥ x i)
    rw [show WithLp.toLp 2 (Θ₁ *ᵥ x i) - WithLp.toLp 2 (Θ₂ *ᵥ x i) =
      WithLp.toLp 2 ((Θ₁ - Θ₂) *ᵥ x i) by ext k; simp [Matrix.sub_mulVec]] at hsm
    simpa only [nMax, div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul (Finset.le_sup' (fun i' : Fin n ↦ ∑ k' : Fin K, y i' k') (Finset.mem_univ i))
        hsm (norm_nonneg _) hnMax_nn
  have hinner : ⟪Δ, Δ⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪WithLp.toLp 2 (d i), WithLp.toLp 2 (Δ *ᵥ x i)⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    have hfirst : ∀ k j, Δ k j = (n : ℝ)⁻¹ * ∑ i : Fin n, d i k * x i j := fun k j ↦ by
      simp only [Δ, Matrix.sub_apply, multinomialLossGrad_apply, multinomialUnitLossGrad_apply, d]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    conv_lhs =>
      arg 2; ext k; arg 2; ext j; arg 1; rw [hfirst k j]
    simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_sum : ∑ i : Fin n, ‖WithLp.toLp 2 (d i)‖ ^ 2 ≤
      ((nMax / 2) ^ 2 * lamMax) * ‖Θ₁ - Θ₂‖ ^ 2 := by
    calc ∑ i : Fin n, ‖WithLp.toLp 2 (d i)‖ ^ 2
        ≤ ∑ i : Fin n, ((nMax / 2) * ‖WithLp.toLp 2 ((Θ₁ - Θ₂) *ᵥ x i)‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hd_norm i) 2
      _ = (nMax / 2) ^ 2 * ∑ i : Fin n, ‖WithLp.toLp 2 ((Θ₁ - Θ₂) *ᵥ x i)‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ ((nMax / 2) ^ 2 * lamMax) * ‖Θ₁ - Θ₂‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left (sum_norm_sq_mulVec_le_maxEig hn x (Θ₁ - Θ₂))
            (sq_nonneg _)).trans_eq (by ring)
  have hsqrt1 : Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (d i)‖ ^ 2) ≤
      (nMax / 2) * Real.sqrt lamMax * ‖Θ₁ - Θ₂‖ := by
    refine (Real.sqrt_le_sqrt hd_sum).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hLam_nn), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith), Real.sqrt_sq (norm_nonneg _)]
  have hsqrt2 : Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (Δ *ᵥ x i)‖ ^ 2) ≤ Real.sqrt lamMax * ‖Δ‖ :=
    (Real.sqrt_le_sqrt (sum_norm_sq_mulVec_le_maxEig hn x Δ)).trans_eq (by
      rw [Real.sqrt_mul hLam_nn, Real.sqrt_sq (norm_nonneg _)])
  have hsq_Δ : ‖Δ‖ ^ 2 ≤ ((nMax / (2 * (n : ℝ))) * lamMax * ‖Θ₁ - Θ₂‖) * ‖Δ‖ := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    have hcs := (Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _).trans
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖WithLp.toLp 2 (d i)‖)
        (fun i ↦ ‖WithLp.toLp 2 (Δ *ᵥ x i)‖))
    refine (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hsqrt1 hsqrt2
      (Real.sqrt_nonneg _) (by positivity))) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    have hsq := Real.mul_self_sqrt hLam_nn
    calc (n : ℝ)⁻¹ * (((nMax / 2) * Real.sqrt lamMax * ‖Θ₁ - Θ₂‖) * (Real.sqrt lamMax * ‖Δ‖))
        = (n : ℝ)⁻¹ * (nMax / 2) * (Real.sqrt lamMax * Real.sqrt lamMax) * ‖Θ₁ - Θ₂‖ * ‖Δ‖ := by
          ring
      _ = ((nMax / (2 * (n : ℝ))) * lamMax * ‖Θ₁ - Θ₂‖) * ‖Δ‖ := by rw [hsq]; ring
  rcases (norm_nonneg Δ).eq_or_lt with h0 | hΔ_pos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (hsq_Δ.trans_eq' (sq ‖Δ‖)) hΔ_pos

private lemma frobenius_norm_sq_eq_trace_transpose_mul {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

private lemma frobenius_norm_mul_left_eq_of_isOrthonormalCols {m r c : Type*}
    [Fintype m] [Fintype r] [DecidableEq r] [Fintype c]
    {H : Matrix m r ℝ} (hH : H.IsOrthonormalCols) (M : Matrix r c ℝ) : ‖H * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ H M,
    Matrix.isOrthonormalCols_iff.mp hH, Matrix.one_mul]

private lemma frobenius_norm_transpose_mul_le_of_isOrthonormalCols {m r c : Type*}
    [Fintype m] [Fintype r] [DecidableEq r] [Fintype c]
    {H : Matrix m r ℝ} (hH : H.IsOrthonormalCols) (M : Matrix m c ℝ) : ‖Hᵀ * M‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hnonneg : 0 ≤ ‖M - H * (Hᵀ * M)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_leftMul_eq_transpose_mul, real_inner_self_eq_norm_sq,
    frobenius_norm_mul_left_eq_of_isOrthonormalCols hH] at hnonneg
  linarith

/-- Sharp global gradient Lipschitz bound for `reparamMultinomialLoss` when `stackedBasis J U d`
has orthonormal columns. -/
theorem lipschitz_reparamMultinomialLossGrad {q d P n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hH : (stackedBasis J U d).IsOrthonormalCols)
    (hn : 0 < n) (hJ : 0 < ∏ k : Fin q, J k)
    (x : Fin n → Fin P → ℝ) {y : Fin n → Fin (∏ k, J k) → ℝ}
    (hy : ∀ i, 0 ≤ ∑ k : Fin (∏ k, J k), y i k)
    (B₁ B₂ : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ) :
    ‖reparamMultinomialLossGrad J U x y B₁ - reparamMultinomialLossGrad J U x y B₂‖ ≤
      ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          fun i : Fin n ↦ ∑ k : Fin (∏ k, J k), y i k) / (2 * (n : ℝ))) *
        maxEigenvalueHermitian hn (isHermitian_designGram x) * ‖B₁ - B₂‖ := by
  let H := stackedBasis J U d
  have hsub : reparamMultinomialLossGrad J U x y B₁ - reparamMultinomialLossGrad J U x y B₂ =
      Hᵀ * (multinomialLossGrad x y (H * B₁) - multinomialLossGrad x y (H * B₂)) := by
    simp only [reparamMultinomialLossGrad_apply, Matrix.mul_sub]; rfl
  have h2 := lipschitz_multinomialLossGrad hn hJ x hy (H * B₁) (H * B₂)
  rw [← Matrix.mul_sub, frobenius_norm_mul_left_eq_of_isOrthonormalCols hH] at h2
  exact hsub ▸ (frobenius_norm_transpose_mul_le_of_isOrthonormalCols hH _).trans h2

/-- Unit-trial specialization (`∑ k, y i k = 1`) matching `arXivDraft_main.tex` line 844:
`(2 * n)⁻¹ * λ_max(Xᵀ X)`. -/
theorem lipschitz_reparamMultinomialLossGrad_unitTrials {q d P n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hH : (stackedBasis J U d).IsOrthonormalCols)
    (hn : 0 < n) (hJ : 0 < ∏ k : Fin q, J k)
    (x : Fin n → Fin P → ℝ) {y : Fin n → Fin (∏ k, J k) → ℝ}
    (hy : ∀ i, (∑ k : Fin (∏ k, J k), y i k) = 1)
    (B₁ B₂ : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ) :
    ‖reparamMultinomialLossGrad J U x y B₁ - reparamMultinomialLossGrad J U x y B₂‖ ≤
      (2 * (n : ℝ))⁻¹ * maxEigenvalueHermitian hn (isHermitian_designGram x) * ‖B₁ - B₂‖ := by
  have hsup : (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      fun i : Fin n ↦ ∑ k : Fin (∏ k, J k), y i k) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hy i).le)
      ((hy ⟨0, hn⟩).symm.trans_le (Finset.le_sup' (fun i : Fin n ↦ ∑ k, y i k)
        (Finset.mem_univ ⟨0, hn⟩)))
  have hres := lipschitz_reparamMultinomialLossGrad hH hn hJ x
    (fun i ↦ by rw [hy i]; norm_num) B₁ B₂
  rwa [hsup, one_div] at hres

/-- Global quadratic upper majorant (`\label{ineq:majorize-minimization}`) for
`reparamMultinomialLoss` whenever `L` dominates the Lipschitz constant. -/
theorem quadraticMajorant_reparamMultinomialLoss {q d P n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hH : (stackedBasis J U d).IsOrthonormalCols) (hn : 0 < n) (hJ : 0 < ∏ k : Fin q, J k)
    (x : Fin n → Fin P → ℝ) {y : Fin n → Fin (∏ k, J k) → ℝ}
    (hy : ∀ i, 0 ≤ ∑ k : Fin (∏ k, J k), y i k) {L : ℝ}
    (hL : ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        fun i : Fin n ↦ ∑ k : Fin (∏ k, J k), y i k) / (2 * (n : ℝ))) *
      maxEigenvalueHermitian hn (isHermitian_designGram x) ≤ L)
    (BCurr B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ) :
    reparamMultinomialLoss J U x y B ≤
      reparamMultinomialLoss J U x y BCurr +
        ⟪reparamMultinomialLossGrad J U x y BCurr, B - BCurr⟫_ℝ + (L / 2) * ‖B - BCurr‖ ^ 2 :=
  quadraticMajorant_of_frobeniusGrad (hasFDerivAt_reparamMultinomialLoss J hJ U x y)
    (fun B₁ B₂ ↦ (lipschitz_reparamMultinomialLossGrad hH hn hJ x hy B₁ B₂).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) BCurr B

private lemma isOrthonormalCols_stackedBasis_of_isContrastBasis {q d : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k)) :
    (stackedBasis J U d).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext ⟨S₁, c₁⟩ ⟨S₂, c₂⟩
  have hprod : ((stackedBasis J U d)ᵀ * stackedBasis J U d) ⟨S₁, c₁⟩ ⟨S₂, c₂⟩ =
      ((colMajorKron (interactionFactor J U S₁.1))ᵀ * colMajorKron (interactionFactor J U S₂.1))
        (finCongr (interactionParamCount_def J S₁.1) c₁)
        (finCongr (interactionParamCount_def J S₂.1) c₂) := by
    simp [Matrix.mul_apply, interactionBasis_apply]
  rw [hprod, colMajorKron_transpose, colMajorKron_mul, colMajorKron_apply]
  have hcol_sum : ∀ k, (∑ r : Fin (J k), (Real.sqrt (J k : ℝ))⁻¹ * (Real.sqrt (J k : ℝ))⁻¹) =
      if J k = 0 then 0 else 1 := fun k ↦ by
    by_cases hJk : J k = 0
    · simp [hJk]
    · have hp : (0 : ℝ) < J k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJk)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hJk), Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  by_cases hS : S₁ = S₂
  · subst hS
    let i₁ := (Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J S₁.1) c₁)
    let i₂ := (Matrix.colMajorEquiv _).symm (finCongr (interactionParamCount_def J S₁.1) c₂)
    have hdiag : ∀ k : Fin q,
        ((interactionFactor J U S₁.1 k)ᵀ * interactionFactor J U S₁.1 k) (i₁ k) (i₂ k) =
          if i₁ k = i₂ k then 1 else 0 := fun k ↦ by
      by_cases hk : k ∈ S₁.1
      · have hUk := Matrix.isOrthonormalCols_iff.mp (isContrastBasis_iff.mp (hU k)).1
        have heq : ((interactionFactor J U S₁.1 k)ᵀ * interactionFactor J U S₁.1 k)
              (i₁ k) (i₂ k) = ((U k)ᵀ * U k) (finCongr (by simp [hk]) (i₁ k))
              (finCongr (by simp [hk]) (i₂ k)) := by simp [Matrix.mul_apply, hk]
        rw [heq, hUk, Matrix.one_apply]; simp [Fin.ext_iff]
      · have hJpos : J k ≠ 0 := by have := (isContrastBasis_iff.mp (hU k)).2.2; omega
        have hieq : i₁ k = i₂ k := Fin.ext (by
          have h1 := (i₁ k).isLt; have h2 := (i₂ k).isLt
          simp only [hk, ↓reduceIte] at h1 h2; omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hieq h), Matrix.mul_apply]
        simp only [Matrix.transpose_apply, interactionFactor_of_notMem J U hk, Matrix.of_apply]
        rw [hcol_sum k, ite_eq_right_iff.mpr (fun h ↦ absurd h hJpos)]
    rw [Finset.prod_congr rfl fun k _ ↦ hdiag k]
    by_cases hc : c₁ = c₂
    · subst hc; rw [Matrix.one_apply_eq]; exact Finset.prod_eq_one fun k _ ↦ by dsimp [i₁, i₂]; simp
    · have hne : (⟨S₁, c₁⟩ : Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) ≠
          ⟨S₁, c₂⟩ := fun h ↦ hc (eq_of_heq (Sigma.ext_iff.mp h).2)
      rw [Matrix.one_apply_ne hne]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ hc ((finCongr _).injective
        ((Matrix.colMajorEquiv _).symm.injective h)) : i₁ ≠ i₂)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr fun h ↦ absurd h hk)
  · have hne : (⟨S₁, c₁⟩ : Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) ≠
        ⟨S₂, c₂⟩ := fun h ↦ hS (Sigma.ext_iff.mp h).1
    rw [Matrix.one_apply_ne hne]
    have hdiff : ∃ k : Fin q, (k ∈ S₁.1 ∧ k ∉ S₂.1) ∨ (k ∉ S₁.1 ∧ k ∈ S₂.1) := by
      by_contra hall; push Not at hall; apply hS; apply Subtype.ext; ext k
      exact ⟨fun h1 ↦ (hall k).1 h1, fun h2 ↦ by_contra fun h1 ↦ (hall k).2 h1 h2⟩
    obtain ⟨k, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩ := hdiff
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (by
        simp [Matrix.mul_apply, hk1, hk2, ← Finset.sum_mul, (isContrastBasis_iff.mp (hU k)).2.1])
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (by
        simp [Matrix.mul_apply, hk1, hk2, ← Finset.mul_sum, (isContrastBasis_iff.mp (hU k)).2.1])

/-- **Erratum 1 counterexample**: `arXiv:2410.04356v1` Section 5 (L844) claims
`‖∇ L_n^Mult(β) - ∇ L_n^Mult(β')‖ ≤ (2n)⁻¹ λ_max(Xᵀ X) ‖β - β'‖` without requiring unit trial
counts `n_i = 1`. With `q = 2, J = (2, 2), n = 1, P = 1, x_1 = 1, y_1 = (2, 0, 0, 0)` (so
`∑ y_1 = 2`) and `U_k = helmertContrast 2`, both `L_n^Mult` and `mathcalL_n^Mult` strictly
violate the claimed `(2n)⁻¹ λ_max(Xᵀ X)` bound (reducing to `log 2 < 1`). -/
theorem erratum_multinomial_lipschitz_counterexample :
    let J : Fin 2 → ℕ := fun _ ↦ 2
    let U : (k : Fin 2) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ := fun _ ↦ helmertContrast 2
    let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let y : Fin 1 → Fin (∏ k, J k) → ℝ := fun _ k ↦ if (k : ℕ) = 0 then 2 else 0
    let Θ₁ : Matrix (Fin (∏ k, J k)) (Fin 1) ℝ := Matrix.of fun k _ ↦
      if (k : ℕ) = 0 then Real.log 4 else if (k : ℕ) = 1 then Real.log 2 else 0
    let Θ₂ : Matrix (Fin (∏ k, J k)) (Fin 1) ℝ := Matrix.of fun k _ ↦
      if (k : ℕ) = 0 then Real.log 2 else if (k : ℕ) = 1 then Real.log 4 else 0
    let B₁ := (stackedBasis J U 2)ᵀ * Θ₁
    let B₂ := (stackedBasis J U 2)ᵀ * Θ₂
    (∀ k, IsContrastBasis (U k)) ∧ (stackedBasis J U 2).IsOrthonormalCols ∧
    (∀ i k, 0 ≤ y i k) ∧ (∑ k, y 0 k = 2) ∧
    ((2 * (1 : ℝ))⁻¹ * maxEigenvalueHermitian Nat.zero_lt_one (isHermitian_designGram x) *
        ‖Θ₁ - Θ₂‖ < ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖) ∧
    ((2 * (1 : ℝ))⁻¹ * maxEigenvalueHermitian Nat.zero_lt_one (isHermitian_designGram x) *
        ‖B₁ - B₂‖ < ‖reparamMultinomialLossGrad J U x y B₁ -
          reparamMultinomialLossGrad J U x y B₂‖) := by
  intro J U x y Θ₁ Θ₂ B₁ B₂
  have hU : ∀ k, IsContrastBasis (U k) := fun k ↦ by
    dsimp only [U, J]; refine isContrastBasis_iff.mpr ⟨?_, fun j ↦ ?_, rfl⟩
    · rw [Matrix.isOrthonormalCols_iff]; ext i j
      obtain rfl : i = 0 := Fin.ext (by omega)
      obtain rfl : j = 0 := Fin.ext (by omega)
      have hrow0 : helmertContrast 2 0 0 = 1 / Real.sqrt 2 := by simp [helmertContrast_apply]
      have hrow1 : helmertContrast 2 1 0 = -1 / Real.sqrt 2 := by simp [helmertContrast_apply]
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.one_apply_eq, hrow0, hrow1]
      linarith [show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ by
        ring, show (-1 / Real.sqrt 2) * (-1 / Real.sqrt 2) =
        (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ by ring]
    · fin_cases j; simp [helmertContrast_apply, Fin.sum_univ_two]; ring
  have hH := isOrthonormalCols_stackedBasis_of_isContrastBasis (d := 2) hU
  have hy_nn : ∀ i k, 0 ≤ y i k := fun i k ↦ by dsimp [y]; split_ifs <;> norm_num
  have hprodJ : ∏ k : Fin 2, J k = 4 := by simp [J]
  let eJ : Fin (∏ k, J k) ≃ Fin 4 := finCongr hprodJ
  have hy_sum : ∑ k : Fin (∏ k, J k), y 0 k = 2 := by rw [← eJ.symm.sum_comp]; simp [y, eJ]
  have hGram1 : designGram x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [x, dotProduct]
  have hLam : maxEigenvalueHermitian Nat.zero_lt_one (isHermitian_designGram x) = 1 := by
    let hA := isHermitian_designGram x
    have htr : (designGram x).trace = hA.eigenvalues 0 := by simpa using hA.trace_eq_sum_eigenvalues
    have htr1 : (designGram x).trace = 1 := by rw [hGram1]; simp
    have heig0 : hA.eigenvalues 0 = maxEigenvalueHermitian Nat.zero_lt_one hA := by
      rw [Matrix.IsHermitian.eigenvalues, maxEigenvalueHermitian_def]; congr 1
      have : Subsingleton (Fin (Fintype.card (Fin 1))) := ⟨fun x y ↦ Fin.ext (by
        have hx := x.isLt; have hy := y.isLt; simp only [Fintype.card_fin] at hx hy; omega)⟩
      exact Subsingleton.elim _ _
    linarith
  have hη₁ : ∀ k, (Θ₁ *ᵥ x 0) (eJ.symm k) = ![Real.log 4, Real.log 2, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [Θ₁, x, eJ, Matrix.mulVec, dotProduct]
  have hη₂ : ∀ k, (Θ₂ *ᵥ x 0) (eJ.symm k) = ![Real.log 2, Real.log 4, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [Θ₂, x, eJ, Matrix.mulVec, dotProduct]
  have hη10 : (Θ₁ *ᵥ x 0) (eJ.symm 0) = Real.log 4 := hη₁ 0
  have hη11 : (Θ₁ *ᵥ x 0) (eJ.symm 1) = Real.log 2 := hη₁ 1
  have hη12 : (Θ₁ *ᵥ x 0) (eJ.symm 2) = 0 := hη₁ 2
  have hη13 : (Θ₁ *ᵥ x 0) (eJ.symm 3) = 0 := hη₁ 3
  have hη20 : (Θ₂ *ᵥ x 0) (eJ.symm 0) = Real.log 2 := hη₂ 0
  have hη21 : (Θ₂ *ᵥ x 0) (eJ.symm 1) = Real.log 4 := hη₂ 1
  have hη22 : (Θ₂ *ᵥ x 0) (eJ.symm 2) = 0 := hη₂ 2
  have hη23 : (Θ₂ *ᵥ x 0) (eJ.symm 3) = 0 := hη₂ 3
  have hS1 : (∑ k : Fin (∏ k, J k), Real.exp ((Θ₁ *ᵥ x 0) k)) = 8 := by
    rw [← eJ.symm.sum_comp, Fin.sum_univ_four, hη10, hη11, hη12, hη13, Real.exp_zero,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hS2 : (∑ k : Fin (∏ k, J k), Real.exp ((Θ₂ *ᵥ x 0) k)) = 8 := by
    rw [← eJ.symm.sum_comp, Fin.sum_univ_four, hη20, hη21, hη22, hη23, Real.exp_zero,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hgrad_norm :
      ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖ = 1 / Real.sqrt 2 := by
    have hsq : ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖ ^ 2 = 1 / 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fin.sum_univ_one, Matrix.sub_apply, multinomialLossGrad_apply,
        multinomialUnitLossGrad_apply, Nat.cast_one, inv_one, one_mul, hy_sum,
        softmaxProb_apply, hS1, hS2]
      rw [← eJ.symm.sum_comp, Fin.sum_univ_four, hη10, hη11, hη12, hη13, hη20, hη21, hη22, hη23,
        Real.exp_zero, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      have hx0 : x 0 0 = 1 := rfl
      rw [hx0]; ring_nf
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hΘ_norm : ‖Θ₁ - Θ₂‖ = Real.sqrt 2 * Real.log 2 := by
    have hlog42 : Real.log 4 - Real.log 2 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    have hsq : ‖Θ₁ - Θ₂‖ ^ 2 = 2 * Real.log 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fin.sum_univ_one, Matrix.sub_apply]; rw [← eJ.symm.sum_comp, Fin.sum_univ_four]
      have h0 : Θ₁ (eJ.symm 0) 0 - Θ₂ (eJ.symm 0) 0 = Real.log 2 := by
        simpa [Θ₁, Θ₂, eJ] using hlog42
      have h1 : Θ₁ (eJ.symm 1) 0 - Θ₂ (eJ.symm 1) 0 = -Real.log 2 := by
        simp [Θ₁, Θ₂, eJ]; linarith [hlog42]
      have h2 : Θ₁ (eJ.symm 2) 0 - Θ₂ (eJ.symm 2) 0 = 0 := by simp [Θ₁, Θ₂, eJ]
      have h3 : Θ₁ (eJ.symm 3) 0 - Θ₂ (eJ.symm 3) 0 = 0 := by simp [Θ₁, Θ₂, eJ]
      rw [h0, h1, h2, h3]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (Real.log_nonneg (by norm_num))]
  have hineq1 :
      (2 * (1 : ℝ))⁻¹ * maxEigenvalueHermitian Nat.zero_lt_one (isHermitian_designGram x) *
      ‖Θ₁ - Θ₂‖ < ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖ := by
    rw [hLam, hΘ_norm, hgrad_norm]
    have hrew :
        (2 * (1 : ℝ))⁻¹ * 1 * (Real.sqrt 2 * Real.log 2) = (1 / Real.sqrt 2) * Real.log 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp; linarith [h2]
    rw [hrew]; exact mul_lt_of_lt_one_right (by positivity) (Real.log_two_lt_d9.trans (by norm_num))
  let H := stackedBasis J U 2
  have hcard : Fintype.card (Σ S : {S // S ∈ assocSpace 2 2}, Fin (interactionParamCount J S.1)) =
      Fintype.card (Fin (∏ k, J k)) := by
    have h1 : ∀ S : Finset (Fin 2), interactionParamCount J S = 1 := fun S ↦ by
      rw [interactionParamCount_def]
      exact Finset.prod_eq_one fun k _ ↦ by dsimp [J]; split_ifs <;> rfl
    simp [Fintype.card_sigma, hprodJ, h1, assocSpace_self_eq_powerset]
  have hHHt : H * Hᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp
    (Matrix.isOrthonormalCols_iff.mp hH)
  have hHB₁ : H * B₁ = Θ₁ := by dsimp [B₁]; rw [← Matrix.mul_assoc, hHHt, Matrix.one_mul]
  have hHB₂ : H * B₂ = Θ₂ := by dsimp [B₂]; rw [← Matrix.mul_assoc, hHHt, Matrix.one_mul]
  have hB_norm : ‖B₁ - B₂‖ = ‖Θ₁ - Θ₂‖ := by
    rw [show Θ₁ - Θ₂ = H * (B₁ - B₂) by rw [Matrix.mul_sub, hHB₁, hHB₂],
      frobenius_norm_mul_left_eq_of_isOrthonormalCols hH]
  have hreparam_norm :
      ‖reparamMultinomialLossGrad J U x y B₁ - reparamMultinomialLossGrad J U x y B₂‖ =
      ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖ := by
    change ‖Hᵀ * multinomialLossGrad x y (H * B₁) - Hᵀ * multinomialLossGrad x y (H * B₂)‖ = _
    rw [hHB₁, hHB₂, ← Matrix.mul_sub]
    refine le_antisymm (frobenius_norm_transpose_mul_le_of_isOrthonormalCols hH _) (le_of_eq ?_)
    calc ‖multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂‖
        = ‖H * (Hᵀ * (multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂))‖ := by
          rw [← Matrix.mul_assoc, hHHt, Matrix.one_mul]
      _ = ‖Hᵀ * (multinomialLossGrad x y Θ₁ - multinomialLossGrad x y Θ₂)‖ :=
          frobenius_norm_mul_left_eq_of_isOrthonormalCols hH _
  refine ⟨hU, hH, hy_nn, hy_sum, hineq1, ?_⟩; rwa [hB_norm, hreparam_norm]

private lemma exists_gt_quadratic_poissonLoss {K P n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ)
    (Θ₀ E : Matrix (Fin K) (Fin P) ℝ) (i₀ : Fin n) (k₀ : Fin K)
    (hpos : 0 < (E *ᵥ x i₀) k₀) (a₁ a₂ : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧
      poissonLoss x y Θ₀ + a₁ * t + a₂ * t ^ 2 < poissonLoss x y (Θ₀ + t • E) := by
  let c := (E *ᵥ x i₀) k₀; let b₀ := (Θ₀ *ᵥ x i₀) k₀
  let b₁ := -(n : ℝ)⁻¹ * ∑ i : Fin n, y i ⬝ᵥ (Θ₀ *ᵥ x i)
  let c₁ := -(n : ℝ)⁻¹ * ∑ i : Fin n, y i ⬝ᵥ (E *ᵥ x i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlower : ∀ t : ℝ, b₁ + c₁ * t + (n : ℝ)⁻¹ * Real.exp b₀ * Real.exp (t * c) ≤
      poissonLoss x y (Θ₀ + t • E) := fun t ↦ by
    rw [poissonLoss_apply]
    simp only [poissonUnitLoss_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, neg_add, Finset.sum_add_distrib]
    have hexp_k : Real.exp b₀ * Real.exp (t * c) ≤
        ∑ k : Fin K, Real.exp ((Θ₀ *ᵥ x i₀ + t • (E *ᵥ x i₀)) k) := by
      rw [← Real.exp_add, show b₀ + t * c = (Θ₀ *ᵥ x i₀ + t • (E *ᵥ x i₀)) k₀ from rfl]
      exact Finset.single_le_sum
        (fun k _ ↦ Real.exp_nonneg ((Θ₀ *ᵥ x i₀ + t • (E *ᵥ x i₀)) k)) (Finset.mem_univ k₀)
    have hexp : Real.exp b₀ * Real.exp (t * c) ≤
        ∑ i : Fin n, ∑ k : Fin K, Real.exp ((Θ₀ *ᵥ x i + t • (E *ᵥ x i)) k) :=
      hexp_k.trans (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ Real.exp_nonneg ((Θ₀ *ᵥ x i + t • (E *ᵥ x i)) k))
        (Finset.mem_univ i₀))
    have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n, -(y i ⬝ᵥ (Θ₀ *ᵥ x i)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, -(t * (y i ⬝ᵥ (E *ᵥ x i))) = b₁ + c₁ * t := by
      dsimp [b₁, c₁]; simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    linarith [mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hn_pos.le)]
  let α := (n : ℝ)⁻¹ * Real.exp b₀ * c ^ 3 / 6; have hα_pos : 0 < α := by positivity
  let A₀ := poissonLoss x y Θ₀ - b₁; let A₁ := a₁ - c₁
  let t := max 1 ((|A₀| + |A₁| + |a₂| + 1) / α)
  have ht_ge1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hpoly : A₀ + A₁ * t + a₂ * t ^ 2 < α * t ^ 3 := by
    have h1 : A₀ ≤ |A₀| * t ^ 2 :=
      (le_abs_self A₀).trans (le_mul_of_one_le_right (abs_nonneg A₀) (one_le_pow₀ ht_ge1))
    have h2 : A₁ * t ≤ |A₁| * t ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self A₁) ht_pos.le).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [ht_ge1]) (abs_nonneg A₁))
    have h3 : a₂ * t ^ 2 ≤ |a₂| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg t)
    have h4 : (|A₀| + |A₁| + |a₂| + 1) ≤ α * t :=
      (div_le_iff₀' hα_pos).mp (le_max_right 1 ((|A₀| + |A₁| + |a₂| + 1) / α))
    nlinarith [sq_pos_of_pos ht_pos]
  have hexp_cub : α * t ^ 3 ≤ (n : ℝ)⁻¹ * Real.exp b₀ * Real.exp (t * c) := by
    have htaylor := Real.pow_div_factorial_le_exp (t * c) (mul_nonneg ht_pos.le hpos.le) 3
    rw [show (t * c) ^ 3 / (Nat.factorial 3 : ℝ) = (c ^ 3 / 6) * t ^ 3 by
      norm_num [Nat.factorial]; ring] at htaylor
    exact (show α * t ^ 3 = (n : ℝ)⁻¹ * Real.exp b₀ * ((c ^ 3 / 6) * t ^ 3) by
      dsimp [α]; ring).trans_le (mul_le_mul_of_nonneg_left htaylor (by positivity))
  exact ⟨t, ht_pos.le, by linarith [hlower t]⟩

private lemma frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (G E : Matrix m n ℝ) (s : ℝ) : ⟪G, s • E⟫_ℝ = s * ⟪G, E⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-- No global quadratic upper majorant (`L`) exists for `poissonLoss` whenever `0 < n`, `0 < K`,
and some covariate `x i₀ ≠ 0`. -/
theorem not_exists_globalQuadraticMajorant_poissonLoss {K P n : ℕ} (hn : 0 < n) (hK : 0 < K)
    {x : Fin n → Fin P → ℝ} (hx : ∃ i₀ : Fin n, x i₀ ≠ 0) (y : Fin n → Fin K → ℝ)
    (Θ₀ : Matrix (Fin K) (Fin P) ℝ) :
    ¬ ∃ L : ℝ, ∀ Θ : Matrix (Fin K) (Fin P) ℝ,
      poissonLoss x y Θ ≤ poissonLoss x y Θ₀ + ⟪poissonLossGrad x y Θ₀, Θ - Θ₀⟫_ℝ +
        (L / 2) * ‖Θ - Θ₀‖ ^ 2 := by
  rintro ⟨L, hL⟩; obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin P, x i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hi₀ (funext hall)
  let k₀ : Fin K := ⟨0, hK⟩
  let E : Matrix (Fin K) (Fin P) ℝ := Matrix.of fun k j ↦ if k = k₀ then x i₀ j else 0
  have hpos : 0 < (E *ᵥ x i₀) k₀ := by
    rw [show (E *ᵥ x i₀) k₀ = ∑ j : Fin P, x i₀ j ^ 2 by simp [E, Matrix.mulVec, dotProduct, sq]]
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  obtain ⟨t, ht, hgt⟩ := exists_gt_quadratic_poissonLoss hn x y Θ₀ E i₀ k₀ hpos
    ⟪poissonLossGrad x y Θ₀, E⟫_ℝ ((L / 2) * ‖E‖ ^ 2)
  have hmaj := hL (Θ₀ + t • E)
  rw [add_sub_cancel_left, frobenius_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht, mul_pow] at hmaj
  linarith

/-- No global quadratic upper majorant (`L`) exists for `reparamPoissonLoss` whenever `0 < n`,
`0 < ∏ k, J k`, and some covariate `x i₀ ≠ 0`. -/
theorem not_exists_globalQuadraticMajorant_reparamPoissonLoss {q d P n : ℕ}
    (hn : 0 < n) {J : Fin q → ℕ} (hJ : 0 < ∏ k : Fin q, J k)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    {x : Fin n → Fin P → ℝ} (hx : ∃ i₀ : Fin n, x i₀ ≠ 0)
    (y : Fin n → Fin (∏ k, J k) → ℝ)
    (B₀ : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ) :
    ¬ ∃ L : ℝ, ∀ B : Matrix (Σ S : {S // S ∈ assocSpace q d},
        Fin (interactionParamCount J S.1)) (Fin P) ℝ,
      reparamPoissonLoss J U x y B ≤
        reparamPoissonLoss J U x y B₀ + ⟪reparamPoissonLossGrad J U x y B₀, B - B₀⟫_ℝ +
          (L / 2) * ‖B - B₀‖ ^ 2 := by
  rintro ⟨L, hL⟩; obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin P, x i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hi₀ (funext hall)
  let S₀ : {S // S ∈ assocSpace q d} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
  let c₀ : Fin (interactionParamCount J S₀.1) := ⟨0, by simp [S₀]⟩
  let E_B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1))
      (Fin P) ℝ := Matrix.of fun sc j ↦ if sc = ⟨S₀, c₀⟩ then x i₀ j else 0
  let H := stackedBasis J U d; let k₀ : Fin (∏ k, J k) := ⟨0, hJ⟩
  have hpos : 0 < ((H * E_B) *ᵥ x i₀) k₀ := by
    have hentry : ∀ j : Fin P, (H * E_B) k₀ j =
        (Real.sqrt ((∏ k, J k : ℕ) : ℝ))⁻¹ * x i₀ j := fun j ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨S₀, c₀⟩]
      · simp [H, E_B, S₀]
      · intro sc _ hne; simp [E_B, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [show ((H * E_B) *ᵥ x i₀) k₀ = (Real.sqrt ((∏ k, J k : ℕ) : ℝ))⁻¹ * ∑ j : Fin P, x i₀ j ^ 2
      by simp only [Matrix.mulVec, dotProduct, hentry, mul_assoc, ← Finset.mul_sum, sq]]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJ)))
      (Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩)
  obtain ⟨t, ht, hgt⟩ := exists_gt_quadratic_poissonLoss hn x y (H * B₀) (H * E_B) i₀ k₀ hpos
    ⟪reparamPoissonLossGrad J U x y B₀, E_B⟫_ℝ ((L / 2) * ‖E_B‖ ^ 2)
  have hmaj := hL (B₀ + t • E_B)
  simp only [reparamPoissonLoss_apply, Matrix.mul_add, Matrix.mul_smul] at hmaj
  rw [add_sub_cancel_left, frobenius_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht, mul_pow] at hmaj
  linarith

end SoftmaxAndLipschitz

end Papers.arxiv_2410_04356
