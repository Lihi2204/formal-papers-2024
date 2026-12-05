module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.RidgeRegression.Basic
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Regression, Minimum-Norm OLS, and Ridge Estimators under Noise Sequences

This module formalizes in Lean under standard Lean axioms the deterministic linear-algebraic and
least-squares estimator framework of Ullah and Welsh (*On the effect of noise on fitting linear
regression models*, `arXiv:2408.07914v1`, Sections 1.1, 3.1, 3.2, 3.5, and 3.6):

1. **Response vector and parameter partitions**: the linear-model response
   `responseVec X β₀ e = X *ᵥ β₀ + e` and active/omitted/zero-padded coefficient partitions
   `betaActive`, `betaOmitted`, `betaPad` with exact Euclidean norm decompositions.
2. **Sequence I (adding predictors)**: augmented/truncated design matrices `designSeq1` and
   `designOmittedSeq1`, linear estimators `estimatorMatrixSeq1` and `estimatorSeq1`, signal/noise
   coordinate splits `estimatorSeq1Signal` and `estimatorSeq1Noise`, agreement with the
   Moore–Penrose pseudoinverse `(designSeq1 X Z).pinv` and `Matrix.IsLeastSquaresSol`, and
   exact overparameterized formulas.
3. **Sequence II (adding zero-response observations)**: augmented/truncated design matrices
   `designSeq2`, row-projection matrix `rowProjectSeq2`, Schur complement blocks `schurA11` and
   `schurA21`, linear estimators `estimatorMatrixSeq2` and `estimatorSeq2`, agreement with
   `(designSeq2 X W).pinv * rowProjectSeq2 n₀ n`, block-inverse Schur identities, and Gram-matrix
   identities.
4. **Ridge estimators and resolvent difference identities**: `ridgeEstimator`, dual ridge identity,
   Sequence II ridge estimator `ridgeEstimatorSeq2`, and exact resolvent-difference matrix
   factorizations `resolventDiffSeq1`, `resolventDiffSeq2`, and `resolventDiffNegRidge`.

## Main declarations

* `Papers.«arxiv-2408.07914».responseVec`, `betaActive`, `betaOmitted`, `betaPad`.
* `Papers.«arxiv-2408.07914».designSeq1`, `designOmittedSeq1`, `estimatorMatrixSeq1`,
  `estimatorSeq1`, `estimatorSeq1Signal`, `estimatorSeq1Noise`.
* `Papers.«arxiv-2408.07914».designSeq2`, `rowProjectSeq2`, `schurA11`, `schurA21`,
  `estimatorMatrixSeq2`, `estimatorSeq2`.
* `Papers.«arxiv-2408.07914».ridgeEstimator`, `ridgeEstimatorSeq2`, `resolventDiffSeq1`,
  `resolventDiffSeq2`, `resolventDiffNegRidge`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Sections 1.1 (line 220),
  3.1 (`\label{subsec:estimators}`, lines 391–445), 3.2 (lines 484–557), 3.5 (lines 654–663), and
  3.6 (lines 683–688).
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2408_07914

/-! ### 1. Response vector and parameter partitions -/

section ResponseAndPartitions

/-- Linear-model response vector `X β₀ + e` in `EuclideanSpace ℝ (Fin n₀)`. -/
def responseVec {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (e : EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin n₀) := X.toEuclideanLin β₀ + e

/-- Definitional unfolding of `responseVec`. -/
theorem responseVec_def {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (e : EuclideanSpace ℝ (Fin n₀)) :
    responseVec X β₀ e = X.toEuclideanLin β₀ + e := by rfl

/-- Underlying coordinate function of `responseVec`. -/
@[simp, grind =] theorem ofLp_responseVec {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (e : EuclideanSpace ℝ (Fin n₀)) :
    (responseVec X β₀ e).ofLp = X *ᵥ β₀.ofLp + e.ofLp := by rfl

/-- Coordinate evaluation of `responseVec`. -/
@[simp, grind =] theorem responseVec_apply {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (e : EuclideanSpace ℝ (Fin n₀)) (i : Fin n₀) :
    (responseVec X β₀ e) i = (X *ᵥ β₀.ofLp) i + e i := by rfl

/-- First `min d d₀` coordinates of `β₀` (active parameter vector `β₀^{(d)}`). -/
def betaActive {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    EuclideanSpace ℝ (Fin (min d d₀)) :=
  WithLp.toLp 2 fun j ↦ β₀.ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right d d₀)⟩

/-- Definitional unfolding of `betaActive`. -/
theorem betaActive_def {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    betaActive β₀ d = WithLp.toLp 2 fun j : Fin (min d d₀) ↦
      β₀.ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right d d₀)⟩ := by rfl

/-- Underlying coordinate function of `betaActive`. -/
@[simp, grind =] theorem ofLp_betaActive {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    (betaActive β₀ d).ofLp = fun j : Fin (min d d₀) ↦
      β₀.ofLp ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right d d₀)⟩ := by rfl

/-- Coordinate evaluation of `betaActive`. -/
@[simp, grind =] theorem betaActive_apply {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ)
    (j : Fin (min d d₀)) :
    betaActive β₀ d j = β₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right d d₀)⟩ := by rfl

/-- Omitted tail coordinates `d, …, d₀ - 1` of `β₀` (`β̃₀^{(d)}`). -/
def betaOmitted {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    EuclideanSpace ℝ (Fin (d₀ - d)) :=
  WithLp.toLp 2 fun j ↦ β₀.ofLp ⟨d + j.1, by omega⟩

/-- Definitional unfolding of `betaOmitted`. -/
theorem betaOmitted_def {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    betaOmitted β₀ d = WithLp.toLp 2 fun j : Fin (d₀ - d) ↦ β₀.ofLp ⟨d + j.1, by omega⟩ := by rfl

/-- Underlying coordinate function of `betaOmitted`. -/
@[simp, grind =] theorem ofLp_betaOmitted {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    (betaOmitted β₀ d).ofLp = fun j : Fin (d₀ - d) ↦ β₀.ofLp ⟨d + j.1, by omega⟩ := by rfl

/-- Coordinate evaluation of `betaOmitted`. -/
@[simp, grind =] theorem betaOmitted_apply {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ)
    (j : Fin (d₀ - d)) : betaOmitted β₀ d j = β₀ ⟨d + j.1, by omega⟩ := by rfl

/-- `β₀` truncated or zero-padded to dimension `d`. -/
def betaPad {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if h : j.1 < d₀ then β₀.ofLp ⟨j.1, h⟩ else 0

/-- Definitional unfolding of `betaPad`. -/
theorem betaPad_def {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    betaPad β₀ d = WithLp.toLp 2 fun j : Fin d ↦ if h : j.1 < d₀ then β₀.ofLp ⟨j.1, h⟩ else 0 :=
  by rfl

/-- Underlying coordinate function of `betaPad`. -/
@[simp, grind =] theorem ofLp_betaPad {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    (betaPad β₀ d).ofLp = fun j : Fin d ↦ if h : j.1 < d₀ then β₀.ofLp ⟨j.1, h⟩ else 0 := by rfl

/-- Coordinate evaluation of `betaPad`. -/
@[simp, grind =] theorem betaPad_apply {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ)
    (j : Fin d) : betaPad β₀ d j = if h : j.1 < d₀ then β₀ ⟨j.1, h⟩ else 0 := by rfl

/-- Pythagorean partition of the squared Euclidean norm of `β₀` into active and omitted parts. -/
theorem norm_sq_betaActive_add_norm_sq_betaOmitted {d₀ : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    ‖betaActive β₀ d‖ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2 = ‖β₀‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, betaActive_apply, betaOmitted_apply]
  have hsum := Fin.sum_univ_add (fun k : Fin (min d d₀ + (d₀ - d)) ↦ (β₀ ⟨k.1, by omega⟩) ^ 2)
  have hsplit : ∑ j : Fin d₀, (β₀ j) ^ 2 =
      ∑ k : Fin (min d d₀ + (d₀ - d)), (β₀ ⟨k.1, by omega⟩) ^ 2 :=
    Fintype.sum_equiv (finCongr (by omega : d₀ = min d d₀ + (d₀ - d))) _ _ fun i ↦ by simp
  rw [hsplit, hsum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
    simp [show min d d₀ + j.1 = d + j.1 by omega])

/-- `betaPad β₀ d` has the same Euclidean norm as `betaActive β₀ d`. -/
theorem norm_betaPad_eq_norm_betaActive {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    ‖betaPad β₀ d‖ = ‖betaActive β₀ d‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, betaPad_apply, betaActive_apply]
  let f : Fin d → ℝ := fun j ↦ (if h : j.1 < d₀ then β₀ ⟨j.1, h⟩ else 0) ^ 2
  let g : Fin (min d d₀) → ℝ :=
    fun j ↦ (β₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right d d₀)⟩) ^ 2
  change ∑ j : Fin d, f j = ∑ j : Fin (min d d₀), g j
  rcases le_or_gt d d₀ with hd | hd
  · have hmin : min d d₀ = d := Nat.min_eq_left hd
    refine (Fintype.sum_equiv (finCongr hmin) g f fun j ↦ ?_).symm
    have hj : j.1 < d₀ := lt_of_lt_of_le (j.2.trans_eq hmin) hd
    simp [g, f, hj]
  · have hd_eq : d = d₀ + (d - d₀) := by omega
    have hreindex : ∑ j : Fin d, f j = ∑ k : Fin (d₀ + (d - d₀)), f (Fin.cast hd_eq.symm k) :=
      Fintype.sum_equiv (finCongr hd_eq) _ _ fun j ↦ by simp [f]
    rw [hreindex, Fin.sum_univ_add]
    have htail : ∑ k : Fin (d - d₀), f (Fin.cast hd_eq.symm (Fin.natAdd d₀ k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [f, show ¬ (d₀ + k.1 < d₀) by omega]
    rw [htail, add_zero]
    refine (Fintype.sum_equiv (finCongr (Nat.min_eq_right hd.le)) g
      (fun k : Fin d₀ ↦ f (Fin.cast hd_eq.symm (Fin.castAdd (d - d₀) k))) fun j ↦ ?_).symm
    have hj : j.1 < d₀ := j.2.trans_eq (Nat.min_eq_right hd.le)
    simp [g, f, hj]

/-- Pythagorean partition in terms of `betaPad` and `betaOmitted`. -/
theorem norm_sq_betaPad_add_norm_sq_betaOmitted {d₀ : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (d : ℕ) :
    ‖betaPad β₀ d‖ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2 = ‖β₀‖ ^ 2 := by
  rw [norm_betaPad_eq_norm_betaActive, norm_sq_betaActive_add_norm_sq_betaOmitted]

/-- When `d₀ ≤ d`, `betaActive β₀ d` has the full norm `‖β₀‖`. -/
theorem norm_betaActive_of_ge {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (hd : d₀ ≤ d) :
    ‖betaActive β₀ d‖ = ‖β₀‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, betaActive_apply]
  refine Fintype.sum_equiv (finCongr (Nat.min_eq_right hd)) _ _ fun j ↦ ?_
  exact congrArg (fun k ↦ (β₀ k) ^ 2) (Fin.ext (by simp))

/-- When `d₀ ≤ d`, `betaPad β₀ d` has the full norm `‖β₀‖`. -/
theorem norm_betaPad_of_ge {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (hd : d₀ ≤ d) :
    ‖betaPad β₀ d‖ = ‖β₀‖ := by
  rw [norm_betaPad_eq_norm_betaActive, norm_betaActive_of_ge β₀ hd]

/-- When `d₀ ≤ d`, `betaOmitted β₀ d` lives on an empty index type and is zero. -/
theorem betaOmitted_eq_zero_of_ge {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (hd : d₀ ≤ d) :
    betaOmitted β₀ d = 0 := by ext j; have := j.2; omega

/-- At `d = 0`, `betaActive β₀ 0` has norm `0`. -/
@[simp] theorem norm_betaActive_zero {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) :
    ‖betaActive β₀ 0‖ = 0 := by
  have h : betaActive β₀ 0 = 0 := by ext j; have := j.2; omega
  rw [h, norm_zero]

/-- At `d = 0`, `betaOmitted β₀ 0` has norm `‖β₀‖`. -/
@[simp] theorem norm_betaOmitted_zero {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) :
    ‖betaOmitted β₀ 0‖ = ‖β₀‖ := by
  have hsq := norm_sq_betaActive_add_norm_sq_betaOmitted β₀ 0
  rw [norm_betaActive_zero, zero_pow two_ne_zero, zero_add] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end ResponseAndPartitions

/-! ### 2. Sequence I design matrix, estimators, and pseudoinverse identities -/

section Sequence1

/-- Sequence I working design matrix: the first `d` columns of `X` when `d ≤ d₀`, or `[X, Z]`
when `d > d₀`. -/
def designSeq1 {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) : Matrix (Fin n₀) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if h : j.1 < d₀ then X i ⟨j.1, h⟩ else Z i ⟨j.1 - d₀, by omega⟩

/-- Definitional unfolding of `designSeq1`. -/
theorem designSeq1_def {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) :
    designSeq1 X Z =
      Matrix.of fun i j ↦ if h : j.1 < d₀ then X i ⟨j.1, h⟩ else Z i ⟨j.1 - d₀, by omega⟩ := by rfl

/-- Entrywise evaluation of `designSeq1`. -/
@[simp, grind =] theorem designSeq1_apply {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (i : Fin n₀) (j : Fin d) :
    designSeq1 X Z i j = if h : j.1 < d₀ then X i ⟨j.1, h⟩ else Z i ⟨j.1 - d₀, by omega⟩ := by rfl

/-- Omitted columns of `X` in Sequence I when `d < d₀`. -/
def designOmittedSeq1 {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ) (d : ℕ) :
    Matrix (Fin n₀) (Fin (d₀ - d)) ℝ :=
  Matrix.of fun i j ↦ X i ⟨d + j.1, by omega⟩

/-- Definitional unfolding of `designOmittedSeq1`. -/
theorem designOmittedSeq1_def {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ) (d : ℕ) :
    designOmittedSeq1 X d = Matrix.of fun i j ↦ X i ⟨d + j.1, by omega⟩ := by rfl

/-- Entrywise evaluation of `designOmittedSeq1`. -/
@[simp, grind =] theorem designOmittedSeq1_apply {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (d : ℕ) (i : Fin n₀) (j : Fin (d₀ - d)) :
    designOmittedSeq1 X d i j = X i ⟨d + j.1, by omega⟩ := by rfl

/-- For `d₀ ≤ d`, the row Gram matrix of `designSeq1 X Z` splits as `X * Xᵀ + Z * Zᵀ`. -/
theorem designSeq1_mul_transpose_of_ge {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (hd : d₀ ≤ d) :
    designSeq1 X Z * (designSeq1 X Z)ᵀ = X * Xᵀ + Z * Zᵀ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, designSeq1_apply]
  have hd_eq : d = d₀ + (d - d₀) := by omega
  let f : Fin d → ℝ := fun j ↦
    (if h : j.1 < d₀ then X i ⟨j.1, h⟩ else Z i ⟨j.1 - d₀, by omega⟩) *
      (if h : j.1 < d₀ then X k ⟨j.1, h⟩ else Z k ⟨j.1 - d₀, by omega⟩)
  change ∑ j : Fin d, f j = (∑ j : Fin d₀, X i j * X k j) + ∑ j : Fin (d - d₀), Z i j * Z k j
  have hreindex : ∑ j : Fin d, f j = ∑ j : Fin (d₀ + (d - d₀)), f (Fin.cast hd_eq.symm j) :=
    Fintype.sum_equiv (finCongr hd_eq) _ _ fun j ↦ by simp [f]
  rw [hreindex, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (d₀ + j.1 < d₀) := by omega
    simp [f, hnot]

/-- Exact signal-plus-omitted decomposition of `X *ᵥ β₀` along `designSeq1` for every `d : ℕ`. -/
theorem X_toEuclideanLin_eq_designSeq1_add {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (β₀ : EuclideanSpace ℝ (Fin d₀)) :
    X.toEuclideanLin β₀ =
      (designSeq1 X Z).toEuclideanLin (betaPad β₀ d) +
        (designOmittedSeq1 X d).toEuclideanLin (betaOmitted β₀ d) := by
  ext i
  change (X *ᵥ β₀.ofLp) i =
    (designSeq1 X Z *ᵥ (betaPad β₀ d).ofLp) i +
      (designOmittedSeq1 X d *ᵥ (betaOmitted β₀ d).ofLp) i
  simp only [Matrix.mulVec, dotProduct, designSeq1_apply, ofLp_betaPad,
    designOmittedSeq1_apply, ofLp_betaOmitted]
  rcases le_or_gt d d₀ with hd | hd
  · have hd0 : d₀ = d + (d₀ - d) := by omega
    have hreindex : ∑ j : Fin d₀, X i j * β₀ j =
        ∑ j : Fin (d + (d₀ - d)), X i ⟨j.1, by omega⟩ * β₀ ⟨j.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hd0) _ _ fun j ↦ by simp
    rw [hreindex, Fin.sum_univ_add]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by simp [lt_of_lt_of_le j.2 hd])
  · have hzero : ∑ j : Fin (d₀ - d), X i ⟨d + j.1, by omega⟩ * β₀.ofLp ⟨d + j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by have := j.2; omega
    rw [hzero, add_zero]
    have hdd0 : d = d₀ + (d - d₀) := by omega
    let f : Fin d → ℝ := fun j ↦
      (if h : j.1 < d₀ then X i ⟨j.1, h⟩ else Z i ⟨j.1 - d₀, by omega⟩) *
        (if h : j.1 < d₀ then β₀.ofLp ⟨j.1, h⟩ else 0)
    change ∑ j : Fin d₀, X i j * β₀.ofLp j = ∑ j : Fin d, f j
    have hreindex : ∑ j : Fin d, f j = ∑ j : Fin (d₀ + (d - d₀)), f (Fin.cast hdd0.symm j) :=
      Fintype.sum_equiv (finCongr hdd0) _ _ fun j ↦ by simp [f]
    rw [hreindex, Fin.sum_univ_add]
    have htail : ∑ j : Fin (d - d₀), f (Fin.cast hdd0.symm (Fin.natAdd d₀ j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [f, show ¬ (d₀ + j.1 < d₀) by omega]
    rw [htail, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.2]

/-- Sequence I estimator matrix `M^{(d)}`: OLS `(Dᵀ D)⁻¹ Dᵀ` for `d ≤ n₀`, and minimum-norm OLS
`Dᵀ (D Dᵀ)⁻¹` for `n₀ < d`. -/
def estimatorMatrixSeq1 {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) : Matrix (Fin d) (Fin n₀) ℝ :=
  let D := designSeq1 X Z; if d ≤ n₀ then (Dᵀ * D)⁻¹ * Dᵀ else Dᵀ * (D * Dᵀ)⁻¹

/-- Definitional unfolding of `estimatorMatrixSeq1`. -/
theorem estimatorMatrixSeq1_def {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) :
    estimatorMatrixSeq1 X Z =
      let D := designSeq1 X Z; if d ≤ n₀ then (Dᵀ * D)⁻¹ * Dᵀ else Dᵀ * (D * Dᵀ)⁻¹ := by rfl

/-- Underparameterized / square branch (`d ≤ n₀`) of `estimatorMatrixSeq1`. -/
theorem estimatorMatrixSeq1_of_le {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (hd : d ≤ n₀) :
    estimatorMatrixSeq1 X Z = ((designSeq1 X Z)ᵀ * designSeq1 X Z)⁻¹ * (designSeq1 X Z)ᵀ := by
  simp [estimatorMatrixSeq1_def, hd]

/-- Overparameterized branch (`n₀ < d`) of `estimatorMatrixSeq1`. -/
theorem estimatorMatrixSeq1_of_gt {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (hd : n₀ < d) :
    estimatorMatrixSeq1 X Z = (designSeq1 X Z)ᵀ * (designSeq1 X Z * (designSeq1 X Z)ᵀ)⁻¹ := by
  simp [estimatorMatrixSeq1_def, not_le.mpr hd]

private lemma mulVec_injective_of_posDef_transpose_mul {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hD : (Dᵀ * D).PosDef) : Function.Injective D.mulVec := by
  intro x y hxy; by_contra hne
  have hpos := hD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial] at hpos
  have hzero : (x - y) ⬝ᵥ ((Dᵀ * D) *ᵥ (x - y)) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero,
      dotProduct_zero]
  linarith

private lemma vecMul_injective_of_posDef_mul_transpose {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hD : (D * Dᵀ).PosDef) : Function.Injective D.vecMul := by
  have hmul : Function.Injective Dᵀ.mulVec :=
    mulVec_injective_of_posDef_transpose_mul (by simpa [Matrix.transpose_transpose] using hD)
  exact fun _ _ hxy ↦ hmul (by simpa [Matrix.mulVec_transpose] using hxy)

/-- In the underparameterized or square regime `d ≤ n₀` with positive-definite Gram matrix `Dᵀ D`,
`estimatorMatrixSeq1 X Z` coincides with `(designSeq1 X Z).pinv`. -/
theorem estimatorMatrixSeq1_of_le_eq_pinv {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (hd : d ≤ n₀)
    (hD : ((designSeq1 X Z)ᵀ * designSeq1 X Z).PosDef) :
    estimatorMatrixSeq1 X Z = (designSeq1 X Z).pinv := by
  rw [estimatorMatrixSeq1_of_le X Z hd,
    Matrix.pinv_eq_of_mulVec_injective (mulVec_injective_of_posDef_transpose_mul hD)]; rfl

/-- In the square or overparameterized regime `n₀ ≤ d` with positive-definite row Gram matrix
`D Dᵀ`, `estimatorMatrixSeq1 X Z` coincides with `(designSeq1 X Z).pinv` (including `d = n₀`). -/
theorem estimatorMatrixSeq1_of_ge_eq_pinv {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (hd : n₀ ≤ d)
    (hD : (designSeq1 X Z * (designSeq1 X Z)ᵀ).PosDef) :
    estimatorMatrixSeq1 X Z = (designSeq1 X Z).pinv := by
  rw [Matrix.pinv_eq_of_vecMul_injective (vecMul_injective_of_posDef_mul_transpose hD)]
  rcases eq_or_lt_of_le hd with rfl | hlt
  · rw [estimatorMatrixSeq1_of_le X Z le_rfl]
    let D := designSeq1 X Z
    have hDD : IsUnit (D.det * D.det) := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
      rwa [Matrix.det_mul, Matrix.det_transpose] at hu
    have hdetDt : IsUnit Dᵀ.det := by
      simpa [Matrix.det_transpose] using isUnit_of_mul_isUnit_left hDD
    change (Dᵀ * D)⁻¹ * Dᵀ = Dᵀ * (D * Dᵀ)⁻¹
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdetDt, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetDt, Matrix.one_mul]
  · rw [estimatorMatrixSeq1_of_gt X Z hlt]; rfl

/-- Sequence I linear estimator `β̂^{(d)} = M^{(d)} y`. -/
def estimatorSeq1 {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin d) := (estimatorMatrixSeq1 X Z).toEuclideanLin y

/-- Definitional unfolding of `estimatorSeq1`. -/
theorem estimatorSeq1_def {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    estimatorSeq1 X Z y = (estimatorMatrixSeq1 X Z).toEuclideanLin y := by rfl

/-- Under full column rank (`d ≤ n₀` and `(Dᵀ D).PosDef`) or full row rank (`n₀ ≤ d` and
`(D Dᵀ).PosDef`), `estimatorSeq1 X Z y` is the unique minimum-norm Euclidean least-squares
solution for `(designSeq1 X Z, y)`. -/
theorem isLeastSquaresSol_estimatorSeq1_of_posDef {n₀ d₀ d : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀))
    (hreg : (d ≤ n₀ ∧ ((designSeq1 X Z)ᵀ * designSeq1 X Z).PosDef) ∨
      (n₀ ≤ d ∧ (designSeq1 X Z * (designSeq1 X Z)ᵀ).PosDef)) :
    (designSeq1 X Z).IsLeastSquaresSol y (estimatorSeq1 X Z y) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        (designSeq1 X Z).IsLeastSquaresSol y v → ‖estimatorSeq1 X Z y‖ ≤ ‖v‖ := by
  have hpinv : estimatorMatrixSeq1 X Z = (designSeq1 X Z).pinv :=
    hreg.elim (fun ⟨hd, hD⟩ ↦ estimatorMatrixSeq1_of_le_eq_pinv X Z hd hD)
      (fun ⟨hd, hD⟩ ↦ estimatorMatrixSeq1_of_ge_eq_pinv X Z hd hD)
  rw [estimatorSeq1_def, hpinv]
  exact ⟨Matrix.isLeastSquaresSol_pinv _ y, fun v hv ↦ Matrix.norm_pinv_toEuclideanLin_le hv⟩

/-- First `d₀` (signal) components of `estimatorSeq1 X Z y`, zero-padded if `d < d₀`. -/
def estimatorSeq1Signal {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin d₀) :=
  WithLp.toLp 2 fun j ↦ if h : j.1 < d then (estimatorSeq1 X Z y).ofLp ⟨j.1, h⟩ else 0

/-- Definitional unfolding of `estimatorSeq1Signal`. -/
theorem estimatorSeq1Signal_def {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    estimatorSeq1Signal X Z y = WithLp.toLp 2 fun j : Fin d₀ ↦
      if h : j.1 < d then (estimatorSeq1 X Z y).ofLp ⟨j.1, h⟩ else 0 := by rfl

/-- Coordinate evaluation of `estimatorSeq1Signal`. -/
@[simp, grind =] theorem estimatorSeq1Signal_apply {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (j : Fin d₀) :
    estimatorSeq1Signal X Z y j =
      if h : j.1 < d then (estimatorSeq1 X Z y) ⟨j.1, h⟩ else 0 := by rfl

/-- Remaining `d - d₀` (noise) components of `estimatorSeq1 X Z y`. -/
def estimatorSeq1Noise {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin (d - d₀)) :=
  WithLp.toLp 2 fun j ↦ if h : d₀ + j.1 < d then (estimatorSeq1 X Z y).ofLp ⟨d₀ + j.1, h⟩ else 0

/-- Definitional unfolding of `estimatorSeq1Noise`. -/
theorem estimatorSeq1Noise_def {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    estimatorSeq1Noise X Z y = WithLp.toLp 2 fun j : Fin (d - d₀) ↦
      if h : d₀ + j.1 < d then (estimatorSeq1 X Z y).ofLp ⟨d₀ + j.1, h⟩ else 0 := by rfl

/-- Coordinate evaluation of `estimatorSeq1Noise`. -/
@[simp, grind =] theorem estimatorSeq1Noise_apply {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (j : Fin (d - d₀)) :
    estimatorSeq1Noise X Z y j =
      if h : d₀ + j.1 < d then (estimatorSeq1 X Z y) ⟨d₀ + j.1, h⟩ else 0 := by rfl

/-- For `d₀ ≤ d`, the squared norm of `estimatorSeq1` splits orthogonally into its signal and
noise parts. -/
theorem norm_sq_estimatorSeq1_eq {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (hd : d₀ ≤ d) :
    ‖estimatorSeq1 X Z y‖ ^ 2 =
      ‖estimatorSeq1Signal X Z y‖ ^ 2 + ‖estimatorSeq1Noise X Z y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, estimatorSeq1Signal_apply, estimatorSeq1Noise_apply]
  have hd_eq : d = d₀ + (d - d₀) := by omega
  have hreindex : ∑ j : Fin d, (estimatorSeq1 X Z y j) ^ 2 =
      ∑ j : Fin (d₀ + (d - d₀)), (estimatorSeq1 X Z y (Fin.cast hd_eq.symm j)) ^ 2 :=
    Fintype.sum_equiv (finCongr hd_eq) _ _ fun j ↦ by simp
  rw [hreindex, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < d := lt_of_lt_of_le j.2 hd
    simp only [hj, ↓reduceDIte]
    exact congrArg (fun k ↦ (estimatorSeq1 X Z y k) ^ 2) (Fin.ext (by simp))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : d₀ + j.1 < d := by omega
    simp only [hj, ↓reduceDIte]
    exact congrArg (fun k ↦ (estimatorSeq1 X Z y k) ^ 2) (Fin.ext (by simp))

/-- For `d₀ ≤ d`, the squared estimation error of `estimatorSeq1` around `betaPad β₀ d` splits into
signal estimation error and noise coefficient energy. -/
theorem norm_sq_betaPad_sub_estimatorSeq1_eq {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (β₀ : EuclideanSpace ℝ (Fin d₀))
    (y : EuclideanSpace ℝ (Fin n₀)) (hd : d₀ ≤ d) :
    ‖betaPad β₀ d - estimatorSeq1 X Z y‖ ^ 2 =
      ‖β₀ - estimatorSeq1Signal X Z y‖ ^ 2 + ‖estimatorSeq1Noise X Z y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, betaPad_apply,
    estimatorSeq1Signal_apply, estimatorSeq1Noise_apply]
  have hd_eq : d = d₀ + (d - d₀) := by omega
  let f : Fin d → ℝ := fun j ↦
    ((if h : j.1 < d₀ then β₀ ⟨j.1, h⟩ else 0) - estimatorSeq1 X Z y j) ^ 2
  change ∑ j : Fin d, f j = _
  have hreindex : ∑ j : Fin d, f j = ∑ j : Fin (d₀ + (d - d₀)), f (Fin.cast hd_eq.symm j) :=
    Fintype.sum_equiv (finCongr hd_eq) _ _ fun j ↦ by simp [f]
  rw [hreindex, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < d := lt_of_lt_of_le j.2 hd
    have hidx : Fin.cast hd_eq.symm (Fin.castAdd (d - d₀) j) = ⟨j.1, hj⟩ := Fin.ext (by simp)
    rw [hidx]
    simp [f, j.2, hj]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (d₀ + j.1 < d₀) := by omega
    have hj : d₀ + j.1 < d := by omega
    have hidx : Fin.cast hd_eq.symm (Fin.natAdd d₀ j) = ⟨d₀ + j.1, hj⟩ := Fin.ext (by simp)
    rw [hidx]
    simp [f, hnot, hj]

/-- Explicit overparameterized formula for `estimatorSeq1Signal` when `max d₀ n₀ < d`:
`β̂_{d₀}^{(d)} = Xᵀ (X Xᵀ + Z Zᵀ)⁻¹ y`. -/
theorem estimatorSeq1Signal_eq_of_gt {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (hd : max d₀ n₀ < d) :
    estimatorSeq1Signal X Z y = (Xᵀ * (X * Xᵀ + Z * Zᵀ)⁻¹).toEuclideanLin y := by
  have hd₀ : d₀ ≤ d := (le_max_left d₀ n₀).trans hd.le
  have hn₀ : n₀ < d := (le_max_right d₀ n₀).trans_lt hd
  ext j
  have hj : j.1 < d := lt_of_lt_of_le j.2 hd₀
  simp only [estimatorSeq1Signal_apply, hj, ↓reduceDIte, estimatorSeq1_def]
  change (estimatorMatrixSeq1 X Z *ᵥ y.ofLp) ⟨j.1, hj⟩ = ((Xᵀ * (X * Xᵀ + Z * Zᵀ)⁻¹) *ᵥ y.ofLp) j
  rw [estimatorMatrixSeq1_of_gt X Z hn₀, designSeq1_mul_transpose_of_ge X Z hd₀]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    designSeq1_apply, j.2, ↓reduceDIte]

/-- Explicit overparameterized formula for `estimatorSeq1Noise` when `max d₀ n₀ < d`:
`β̂_{-d₀}^{(d)} = Zᵀ (X Xᵀ + Z Zᵀ)⁻¹ y`. -/
theorem estimatorSeq1Noise_eq_of_gt {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (hd : max d₀ n₀ < d) :
    estimatorSeq1Noise X Z y = (Zᵀ * (X * Xᵀ + Z * Zᵀ)⁻¹).toEuclideanLin y := by
  have hd₀ : d₀ ≤ d := (le_max_left d₀ n₀).trans hd.le
  have hn₀ : n₀ < d := (le_max_right d₀ n₀).trans_lt hd
  ext j
  have hj : d₀ + j.1 < d := by omega
  have hnot : ¬ (d₀ + j.1 < d₀) := by omega
  simp only [estimatorSeq1Noise_apply, hj, ↓reduceDIte, estimatorSeq1_def]
  change (estimatorMatrixSeq1 X Z *ᵥ y.ofLp) ⟨d₀ + j.1, hj⟩ =
    ((Zᵀ * (X * Xᵀ + Z * Zᵀ)⁻¹) *ᵥ y.ofLp) j
  rw [estimatorMatrixSeq1_of_gt X Z hn₀, designSeq1_mul_transpose_of_ge X Z hd₀]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    designSeq1_apply, hnot, ↓reduceDIte]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ ?_)
  exact congrArg (fun idx ↦ Z l idx * (X * Xᵀ + Z * Zᵀ)⁻¹ l k) (Fin.ext (by dsimp; omega))

/-- Exact quadratic form identity for the squared Euclidean norm of `estimatorSeq1Noise` when
`max d₀ n₀ < d`. -/
theorem norm_sq_estimatorSeq1Noise_eq {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (hd : max d₀ n₀ < d) :
    ‖estimatorSeq1Noise X Z y‖ ^ 2 =
      ⟪(X * Xᵀ + Z * Zᵀ)⁻¹.toEuclideanLin y,
        (Z * Zᵀ).toEuclideanLin ((X * Xᵀ + Z * Zᵀ)⁻¹.toEuclideanLin y)⟫_ℝ := by
  rw [estimatorSeq1Noise_eq_of_gt X Z y hd, ← real_inner_self_eq_norm_sq]
  set v : EuclideanSpace ℝ (Fin n₀) := (X * Xᵀ + Z * Zᵀ)⁻¹.toEuclideanLin y
  have hv : (Zᵀ * (X * Xᵀ + Z * Zᵀ)⁻¹).toEuclideanLin y = Zᵀ.toEuclideanLin v := by
    simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hv]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, Matrix.toLpLin_mul_same] using
    Matrix.inner_toEuclideanLin_toEuclideanLin Zᵀ 1 v

end Sequence1

/-! ### 3. Sequence II design matrix, Schur complement, and estimators -/

section Sequence2

/-- Sequence II working design matrix: the first `n` rows of `X` when `n ≤ n₀`, or `[Xᵀ, Wᵀ]ᵀ`
when `n > n₀`. -/
def designSeq2 {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) : Matrix (Fin n) (Fin d₀) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 < n₀ then X ⟨i.1, h⟩ j else W ⟨i.1 - n₀, by omega⟩ j

/-- Definitional unfolding of `designSeq2`. -/
theorem designSeq2_def {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) : designSeq2 X W =
      Matrix.of fun i j ↦ if h : i.1 < n₀ then X ⟨i.1, h⟩ j else W ⟨i.1 - n₀, by omega⟩ j := by rfl

/-- Entrywise evaluation of `designSeq2`. -/
@[simp, grind =] theorem designSeq2_apply {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (i : Fin n) (j : Fin d₀) :
    designSeq2 X W i j = if h : i.1 < n₀ then X ⟨i.1, h⟩ j else W ⟨i.1 - n₀, by omega⟩ j := by rfl

/-- Zero-padding / truncation matrix mapping `y ∈ ℝ^{n₀}` to `[yᵀ, 0ᵀ]ᵀ ∈ ℝ^n` (or its first
`n` entries when `n ≤ n₀`). -/
def rowProjectSeq2 (n₀ n : ℕ) : Matrix (Fin n) (Fin n₀) ℝ :=
  Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0

/-- Definitional unfolding of `rowProjectSeq2`. -/
theorem rowProjectSeq2_def (n₀ n : ℕ) :
    rowProjectSeq2 n₀ n = Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `rowProjectSeq2`. -/
@[simp, grind =] theorem rowProjectSeq2_apply (n₀ n : ℕ) (i : Fin n) (k : Fin n₀) :
    rowProjectSeq2 n₀ n i k = if i.1 = k.1 then 1 else 0 := by rfl

/-- Top-left Schur complement block `A^{11} = (X Xᵀ - X Wᵀ (W Wᵀ)⁻¹ W Xᵀ)⁻¹`. -/
def schurA11 {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin m) (Fin d₀) ℝ) :
    Matrix (Fin n₀) (Fin n₀) ℝ :=
  (Matrix.schurComplement (X * Xᵀ) (X * Wᵀ) (W * Wᵀ))⁻¹

/-- Definitional unfolding of `schurA11`. -/
theorem schurA11_def {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) : schurA11 X W = (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ)⁻¹ := by
  change (Matrix.schurComplement (X * Xᵀ) (X * Wᵀ) (W * Wᵀ))⁻¹ = _
  rw [Matrix.schurComplement_eq_sub_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Bottom-left Schur complement block `A^{21} = -(W Wᵀ)⁻¹ W Xᵀ A^{11}`. -/
def schurA21 {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin m) (Fin d₀) ℝ) :
    Matrix (Fin m) (Fin n₀) ℝ := -(W * Wᵀ)⁻¹ * W * Xᵀ * schurA11 X W

/-- Definitional unfolding of `schurA21`. -/
theorem schurA21_def {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) : schurA21 X W = -(W * Wᵀ)⁻¹ * W * Xᵀ * schurA11 X W := by rfl

/-- Sequence II estimator matrix `M_{(n)}`: minimum-norm OLS `Dᵀ (D Dᵀ)⁻¹ [I_n, 0]` for `n ≤ d₀`,
and OLS `(Dᵀ D)⁻¹ Dᵀ [I_n, 0]` for `d₀ < n`. -/
def estimatorMatrixSeq2 {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) : Matrix (Fin d₀) (Fin n₀) ℝ :=
  let D := designSeq2 X W
  if n ≤ d₀ then Dᵀ * (D * Dᵀ)⁻¹ * rowProjectSeq2 n₀ n else (Dᵀ * D)⁻¹ * Dᵀ * rowProjectSeq2 n₀ n

/-- Definitional unfolding of `estimatorMatrixSeq2`. -/
theorem estimatorMatrixSeq2_def {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) : estimatorMatrixSeq2 X W =
      let D := designSeq2 X W
      if n ≤ d₀ then Dᵀ * (D * Dᵀ)⁻¹ * rowProjectSeq2 n₀ n
      else (Dᵀ * D)⁻¹ * Dᵀ * rowProjectSeq2 n₀ n := by rfl

/-- Sequence II linear estimator `β̂_{(n)} = M_{(n)} y`. -/
def estimatorSeq2 {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin d₀) := (estimatorMatrixSeq2 X W).toEuclideanLin y

/-- Definitional unfolding of `estimatorSeq2`. -/
theorem estimatorSeq2_def {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) :
    estimatorSeq2 X W y = (estimatorMatrixSeq2 X W).toEuclideanLin y := by rfl

/-- Overparameterized branch (`n ≤ d₀`) of `estimatorMatrixSeq2`. -/
theorem estimatorMatrixSeq2_of_le {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n ≤ d₀) : estimatorMatrixSeq2 X W =
      (designSeq2 X W)ᵀ * (designSeq2 X W * (designSeq2 X W)ᵀ)⁻¹ * rowProjectSeq2 n₀ n := by
  simp [estimatorMatrixSeq2_def, hn]

/-- Underparameterized branch (`d₀ < n`) of `estimatorMatrixSeq2`. -/
theorem estimatorMatrixSeq2_of_gt' {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : d₀ < n) : estimatorMatrixSeq2 X W =
      ((designSeq2 X W)ᵀ * designSeq2 X W)⁻¹ * (designSeq2 X W)ᵀ * rowProjectSeq2 n₀ n := by
  simp [estimatorMatrixSeq2_def, not_le.mpr hn]

/-- For `n₀ ≤ n`, the column Gram matrix of `designSeq2 X W` splits as `Xᵀ * X + Wᵀ * W`. -/
theorem transpose_designSeq2_mul_self_of_ge {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n₀ ≤ n) :
    (designSeq2 X W)ᵀ * designSeq2 X W = Xᵀ * X + Wᵀ * W := by
  ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, designSeq2_apply]
  have hn_eq : n = n₀ + (n - n₀) := by omega
  let f : Fin n → ℝ := fun i ↦
    (if h : i.1 < n₀ then X ⟨i.1, h⟩ j else W ⟨i.1 - n₀, by omega⟩ j) *
      (if h : i.1 < n₀ then X ⟨i.1, h⟩ k else W ⟨i.1 - n₀, by omega⟩ k)
  change ∑ i : Fin n, f i = (∑ i : Fin n₀, X i j * X i k) + ∑ i : Fin (n - n₀), W i j * W i k
  have hreindex : ∑ i : Fin n, f i = ∑ i : Fin (n₀ + (n - n₀)), f (Fin.cast hn_eq.symm i) :=
    Fintype.sum_equiv (finCongr hn_eq) _ _ fun i ↦ by simp [f]
  rw [hreindex, Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (n₀ + i.1 < n₀) := by omega
    simp [f, hnot]

/-- For `n₀ ≤ n`, projecting `designSeq2 X W` onto the first `n₀` rows recovers `Xᵀ`. -/
theorem transpose_designSeq2_mul_rowProjectSeq2_of_ge {n₀ d₀ n : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n₀ ≤ n) :
    (designSeq2 X W)ᵀ * rowProjectSeq2 n₀ n = Xᵀ := by
  ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, rowProjectSeq2_apply,
    designSeq2_apply]
  rw [Finset.sum_eq_single ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩]
  · simp [k.2]
  · exact fun i _ hi ↦ by simp [show i.1 ≠ k.1 from fun h ↦ hi (Fin.ext h)]
  · simp

/-- Explicit OLS formula for Sequence II when `n₀ ≤ n` and `d₀ < n`:
`M_{(n)} = (Xᵀ X + Wᵀ W)⁻¹ Xᵀ`. -/
theorem estimatorMatrixSeq2_of_gt {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ < n) :
    estimatorMatrixSeq2 X W = (Xᵀ * X + Wᵀ * W)⁻¹ * Xᵀ := by
  rw [estimatorMatrixSeq2_of_gt' X W hd₀, Matrix.mul_assoc,
    transpose_designSeq2_mul_rowProjectSeq2_of_ge X W hn₀,
    transpose_designSeq2_mul_self_of_ge X W hn₀]

/-- Explicit OLS vector formula for `estimatorSeq2` when `n₀ ≤ n` and `d₀ < n`. -/
theorem estimatorSeq2_of_gt {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀))
    (hn₀ : n₀ ≤ n) (hd₀ : d₀ < n) :
    estimatorSeq2 X W y = ((Xᵀ * X + Wᵀ * W)⁻¹ * Xᵀ).toEuclideanLin y := by
  rw [estimatorSeq2_def, estimatorMatrixSeq2_of_gt X W hn₀ hd₀]

private def designSeq2SplitEquiv (n₀ n : ℕ) (hn : n₀ ≤ n) : Fin n ≃ Fin n₀ ⊕ Fin (n - n₀) :=
  (finCongr (by omega : n = n₀ + (n - n₀))).trans finSumFinEquiv.symm

private lemma designSeq2SplitEquiv_symm_inl {n₀ n : ℕ} (hn : n₀ ≤ n) (i : Fin n₀) :
    ((designSeq2SplitEquiv n₀ n hn).symm (Sum.inl i)).1 = i.1 := by
  simp [designSeq2SplitEquiv]

private lemma designSeq2SplitEquiv_symm_inr {n₀ n : ℕ} (hn : n₀ ≤ n) (i : Fin (n - n₀)) :
    ((designSeq2SplitEquiv n₀ n hn).symm (Sum.inr i)).1 = n₀ + i.1 := by
  simp [designSeq2SplitEquiv]

private lemma designSeq2_split_inl {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n₀ ≤ n) (i : Fin n₀) (j : Fin d₀) :
    designSeq2 X W ((designSeq2SplitEquiv n₀ n hn).symm (Sum.inl i)) j = X i j := by
  simp [designSeq2_apply, designSeq2SplitEquiv_symm_inl, i.2]

private lemma designSeq2_split_inr {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n₀ ≤ n) (i : Fin (n - n₀)) (j : Fin d₀) :
    designSeq2 X W ((designSeq2SplitEquiv n₀ n hn).symm (Sum.inr i)) j = W i j := by
  have hnot : ¬ (n₀ + i.1 < n₀) := by omega
  rw [designSeq2_apply]
  simp only [designSeq2SplitEquiv_symm_inr, hnot, ↓reduceDIte]
  exact congrArg (fun idx ↦ W idx j) (Fin.ext (by dsimp; omega))

private lemma designSeq2_mul_transpose_submatrix_equiv {n₀ d₀ n : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n₀ ≤ n) :
    (designSeq2 X W * (designSeq2 X W)ᵀ).submatrix
        (designSeq2SplitEquiv n₀ n hn).symm (designSeq2SplitEquiv n₀ n hn).symm =
      Matrix.fromBlocks (X * Xᵀ) (X * Wᵀ) (W * Xᵀ) (W * Wᵀ) := by
  ext (i | i) (k | k)
  · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁, designSeq2_split_inl]
  · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₂, designSeq2_split_inl, designSeq2_split_inr]
  · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₂₁, designSeq2_split_inl, designSeq2_split_inr]
  · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₂₂, designSeq2_split_inr]

/-- Schur-complement representation of `estimatorMatrixSeq2 X W` in the augmented
overparameterized regime `n₀ ≤ n ≤ d₀`: `M_{(n)} = Xᵀ A^{11} + Wᵀ A^{21}`. -/
theorem estimatorMatrixSeq2_eq_schur {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn₀ : n₀ ≤ n) (hd₀ : n ≤ d₀)
    (hWW : IsUnit (W * Wᵀ).det) (hS : IsUnit (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ).det) :
    estimatorMatrixSeq2 X W = Xᵀ * schurA11 X W + Wᵀ * schurA21 X W := by
  rw [estimatorMatrixSeq2_of_le X W hd₀, Matrix.mul_assoc]
  let e := designSeq2SplitEquiv n₀ n hn₀
  set D := designSeq2 X W
  have hinv_sub : ∃ B₁₂ B₂₂, (D * Dᵀ)⁻¹.submatrix e.symm e.symm =
      Matrix.fromBlocks (schurA11 X W) B₁₂ (schurA21 X W) B₂₂ := by
    rw [← Matrix.inv_submatrix_equiv (D * Dᵀ) e.symm e.symm,
      designSeq2_mul_transpose_submatrix_equiv X W hn₀]
    let : Invertible (W * Wᵀ) := Matrix.invertibleOfIsUnitDet _ hWW
    have hS' : IsUnit (X * Xᵀ - X * Wᵀ * ⅟(W * Wᵀ) * (W * Xᵀ)).det := by
      simpa [Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc] using hS
    let : Invertible (X * Xᵀ - X * Wᵀ * ⅟(W * Wᵀ) * (W * Xᵀ)) :=
      Matrix.invertibleOfIsUnitDet _ hS'
    let := Matrix.fromBlocks₂₂Invertible (X * Xᵀ) (X * Wᵀ) (W * Xᵀ) (W * Wᵀ)
    rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
    have h11 : ⅟(X * Xᵀ - X * Wᵀ * ⅟(W * Wᵀ) * (W * Xᵀ)) = schurA11 X W := by
      simp [Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc, schurA11_def]
    have h21 : -(⅟(W * Wᵀ) * (W * Xᵀ) * schurA11 X W) = schurA21 X W := by
      simp [Matrix.invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.mul_assoc, schurA21_def]
    exact ⟨_, _, by rw [h11, h21]⟩
  rcases hinv_sub with ⟨B₁₂, B₂₂, hB⟩
  ext j k
  have hcol : ∀ r : Fin n, ((D * Dᵀ)⁻¹ * rowProjectSeq2 n₀ n) r k =
      (D * Dᵀ)⁻¹ r (e.symm (Sum.inl k)) := fun r ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (Sum.inl k))]
    · simp [e, rowProjectSeq2_apply, designSeq2SplitEquiv_symm_inl]
    · intro s _ hs
      have hne : s.1 ≠ k.1 := fun hsk ↦ hs <| Fin.ext <| by
        simpa [e, designSeq2SplitEquiv_symm_inl] using hsk
      simp [rowProjectSeq2_apply, hne]
    · simp
  rw [Matrix.mul_apply]
  have hsum : ∑ r : Fin n, Dᵀ j r * ((D * Dᵀ)⁻¹ * rowProjectSeq2 n₀ n) r k =
      ∑ r : Fin n, D r j * (D * Dᵀ)⁻¹ r (e.symm (Sum.inl k)) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply, hcol]
  rw [hsum, ← e.symm.sum_comp (fun r ↦ D r j * (D * Dᵀ)⁻¹ r (e.symm (Sum.inl k))),
    Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB₁₁ := congrArg (fun M ↦ M (Sum.inl i) (Sum.inl k)) hB
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁] at hB₁₁
    rw [hB₁₁, Matrix.transpose_apply]
    dsimp only [D, e]
    rw [designSeq2_split_inl X W hn₀ i j]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB₂₁ := congrArg (fun M ↦ M (Sum.inr i) (Sum.inl k)) hB
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁] at hB₂₁
    rw [hB₂₁, Matrix.transpose_apply]
    dsimp only [D, e]
    rw [designSeq2_split_inr X W hn₀ i j]

/-- Exact Gram expansion and cancellation identity for `Xᵀ A^{11} + Wᵀ A^{21}`: expanding the
quadratic product yields the four-term block sum and simplifies directly to `A^{11}`. -/
theorem schur_gram_eq {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) (hWW : IsUnit (W * Wᵀ).det)
    (hS : IsUnit (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ).det) :
    (Xᵀ * schurA11 X W + Wᵀ * schurA21 X W)ᵀ * (Xᵀ * schurA11 X W + Wᵀ * schurA21 X W) =
        schurA11 X W * X * Xᵀ * schurA11 X W + (schurA21 X W)ᵀ * W * Xᵀ * schurA11 X W +
          schurA11 X W * X * Wᵀ * schurA21 X W + (schurA21 X W)ᵀ * W * Wᵀ * schurA21 X W ∧
      (Xᵀ * schurA11 X W + Wᵀ * schurA21 X W)ᵀ * (Xᵀ * schurA11 X W + Wᵀ * schurA21 X W) =
        schurA11 X W := by
  have hWWt : (W * Wᵀ)⁻¹ᵀ = (W * Wᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hS_symm : (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ)ᵀ =
      X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hWWt,
      Matrix.mul_assoc]
  have hA11t : (schurA11 X W)ᵀ = schurA11 X W := by
    rw [schurA11_def, Matrix.transpose_nonsing_inv, hS_symm]
  have hA21t : (schurA21 X W)ᵀ = -(schurA11 X W * X * Wᵀ * (W * Wᵀ)⁻¹) := by
    have h21 : schurA21 X W = -((W * Wᵀ)⁻¹ * W * Xᵀ * schurA11 X W) := by
      simp [schurA21_def, Matrix.neg_mul, Matrix.mul_assoc]
    rw [h21, Matrix.transpose_neg]
    congr 1; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA11t, hWWt,
      Matrix.mul_assoc]
  have hexpand : (Xᵀ * schurA11 X W + Wᵀ * schurA21 X W)ᵀ *
      (Xᵀ * schurA11 X W + Wᵀ * schurA21 X W) =
      schurA11 X W * X * Xᵀ * schurA11 X W + (schurA21 X W)ᵀ * W * Xᵀ * schurA11 X W +
        schurA11 X W * X * Wᵀ * schurA21 X W + (schurA21 X W)ᵀ * W * Wᵀ * schurA21 X W := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hA11t,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.mul_assoc]; abel
  refine ⟨hexpand, hexpand.trans ?_⟩
  have hWWinv' : (W * Wᵀ)⁻¹ * (W * Wᵀ) = 1 := Matrix.nonsing_inv_mul _ hWW
  have hSinv : (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ) * schurA11 X W = 1 := by
    rw [schurA11_def]
    exact Matrix.mul_nonsing_inv _ hS
  have h34 : schurA11 X W * X * Wᵀ * schurA21 X W +
      (schurA21 X W)ᵀ * W * Wᵀ * schurA21 X W = 0 := by
    rw [hA21t, schurA21_def]
    have hmid : -(schurA11 X W * X * Wᵀ * (W * Wᵀ)⁻¹) * W * Wᵀ *
          (-(W * Wᵀ)⁻¹ * W * Xᵀ * schurA11 X W) =
        schurA11 X W * X * Wᵀ * (((W * Wᵀ)⁻¹ * (W * Wᵀ)) *
          ((W * Wᵀ)⁻¹ * W * Xᵀ * schurA11 X W)) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hmid, hWWinv', Matrix.one_mul]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]
  calc schurA11 X W * X * Xᵀ * schurA11 X W + (schurA21 X W)ᵀ * W * Xᵀ * schurA11 X W +
        schurA11 X W * X * Wᵀ * schurA21 X W + (schurA21 X W)ᵀ * W * Wᵀ * schurA21 X W
      = schurA11 X W * X * Xᵀ * schurA11 X W + (schurA21 X W)ᵀ * W * Xᵀ * schurA11 X W +
          (schurA11 X W * X * Wᵀ * schurA21 X W + (schurA21 X W)ᵀ * W * Wᵀ * schurA21 X W) := by
          abel
    _ = schurA11 X W * ((X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ) * schurA11 X W) := by
          rw [h34, add_zero, hA21t]
          simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = schurA11 X W := by rw [hSinv, Matrix.mul_one]

/-- Under full row rank (`n ≤ d₀` and `(D Dᵀ).PosDef`), `estimatorMatrixSeq2 X W` equals
`(designSeq2 X W).pinv * rowProjectSeq2 n₀ n`. -/
theorem estimatorMatrixSeq2_of_le_eq_pinv {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : n ≤ d₀)
    (hD : (designSeq2 X W * (designSeq2 X W)ᵀ).PosDef) :
    estimatorMatrixSeq2 X W = (designSeq2 X W).pinv * rowProjectSeq2 n₀ n := by
  rw [estimatorMatrixSeq2_of_le X W hn,
    Matrix.pinv_eq_of_vecMul_injective (vecMul_injective_of_posDef_mul_transpose hD)]; rfl

/-- Under full column rank (`d₀ ≤ n` and `(Dᵀ D).PosDef`), `estimatorMatrixSeq2 X W` equals
`(designSeq2 X W).pinv * rowProjectSeq2 n₀ n` (including `n = d₀`). -/
theorem estimatorMatrixSeq2_of_ge_eq_pinv {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn : d₀ ≤ n)
    (hD : ((designSeq2 X W)ᵀ * designSeq2 X W).PosDef) :
    estimatorMatrixSeq2 X W = (designSeq2 X W).pinv * rowProjectSeq2 n₀ n := by
  rw [Matrix.pinv_eq_of_mulVec_injective (mulVec_injective_of_posDef_transpose_mul hD)]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [estimatorMatrixSeq2_of_le X W le_rfl]
    let D := designSeq2 X W
    have hDD : IsUnit (D.det * D.det) := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
      rwa [Matrix.det_mul, Matrix.det_transpose] at hu
    have hdetDt : IsUnit Dᵀ.det := by
      simpa [Matrix.det_transpose] using isUnit_of_mul_isUnit_left hDD
    congr 1
    change Dᵀ * (D * Dᵀ)⁻¹ = (Dᵀ * D)⁻¹ * Dᵀ
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdetDt, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetDt, Matrix.one_mul]
  · rw [estimatorMatrixSeq2_of_gt' X W hlt]; rfl

/-- Under full row rank (`n ≤ d₀` and `(D Dᵀ).PosDef`) or full column rank (`d₀ ≤ n` and
`(Dᵀ D).PosDef`), `estimatorSeq2 X W y` is the unique minimum-norm Euclidean least-squares
solution for `(designSeq2 X W, (rowProjectSeq2 n₀ n).toEuclideanLin y)`. -/
theorem isLeastSquaresSol_estimatorSeq2_of_posDef {n₀ d₀ n : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀))
    (hreg : (n ≤ d₀ ∧ (designSeq2 X W * (designSeq2 X W)ᵀ).PosDef) ∨
      (d₀ ≤ n ∧ ((designSeq2 X W)ᵀ * designSeq2 X W).PosDef)) :
    let y_pad := (rowProjectSeq2 n₀ n).toEuclideanLin y
    (designSeq2 X W).IsLeastSquaresSol y_pad (estimatorSeq2 X W y) ∧
      ∀ v : EuclideanSpace ℝ (Fin d₀),
        (designSeq2 X W).IsLeastSquaresSol y_pad v → ‖estimatorSeq2 X W y‖ ≤ ‖v‖ := by
  intro y_pad
  have hpinv : estimatorMatrixSeq2 X W = (designSeq2 X W).pinv * rowProjectSeq2 n₀ n := by
    rcases hreg with ⟨hn, hD⟩ | ⟨hn, hD⟩
    · exact estimatorMatrixSeq2_of_le_eq_pinv X W hn hD
    · exact estimatorMatrixSeq2_of_ge_eq_pinv X W hn hD
  have hvec : estimatorSeq2 X W y = (designSeq2 X W).pinv.toEuclideanLin y_pad := by
    rw [estimatorSeq2_def, hpinv]; simp [y_pad, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hvec]
  exact ⟨Matrix.isLeastSquaresSol_pinv _ y_pad, fun v hv ↦ Matrix.norm_pinv_toEuclideanLin_le hv⟩

end Sequence2

/-! ### 4. Ridge estimators and resolvent difference identities -/

section RidgeAndResolvents

/-- Ridge regression estimator `β̂_λ = (Xᵀ X + λ I)⁻¹ Xᵀ y`. -/
def ridgeEstimator {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) : EuclideanSpace ℝ (Fin d₀) :=
  (X.tikhonovMatrix lam).toEuclideanLin y

/-- Definitional unfolding of `ridgeEstimator`. -/
theorem ridgeEstimator_def {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    ridgeEstimator X y lam = ((Xᵀ * X + lam • 1)⁻¹ * Xᵀ).toEuclideanLin y := by
  change (X.tikhonovMatrix lam).toEuclideanLin y = _
  rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Expression of `ridgeEstimator` in terms of `Matrix.tikhonovMatrix`. -/
theorem ridgeEstimator_eq_tikhonovMatrix {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    ridgeEstimator X y lam = (X.tikhonovMatrix lam).toEuclideanLin y := by rfl

/-- Coordinate function of `ridgeEstimator` agrees with `ProbabilityTheory.ridgeEstimate`. -/
theorem ridgeEstimator_ofLp_eq_ridgeEstimate {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    (ridgeEstimator X y lam).ofLp = ProbabilityTheory.ridgeEstimate X y.ofLp lam := by
  rw [ridgeEstimator_def, ProbabilityTheory.ridgeEstimate_def, ProbabilityTheory.ridgeMatrix_def,
    ProbabilityTheory.gramMatrix_def]
  change ((Xᵀ * X + lam • 1)⁻¹ * Xᵀ) *ᵥ y.ofLp = (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp)
  rw [Matrix.mulVec_mulVec]

/-- Push-through dual identity for ridge regression when `0 < lam`: `β̂_λ = Xᵀ (X Xᵀ + λ I)⁻¹ y`. -/
theorem ridgeEstimator_eq_dual {n₀ d₀ : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (y : EuclideanSpace ℝ (Fin n₀)) {lam : ℝ} (hlam : 0 < lam) :
    ridgeEstimator X y lam = (Xᵀ * (X * Xᵀ + lam • 1)⁻¹).toEuclideanLin y := by
  have hmat : (Xᵀ * X + lam • 1)⁻¹ * Xᵀ = Xᵀ * (X * Xᵀ + lam • 1)⁻¹ := by
    simpa [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv X hlam
  rw [ridgeEstimator_def, hmat]

/-- Ridge regression estimator applied to the Sequence II augmented data `([yᵀ, 0ᵀ]ᵀ, D_{(n)})`. -/
def ridgeEstimatorSeq2 {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin d₀) :=
  ((designSeq2 X W).tikhonovMatrix lam * rowProjectSeq2 n₀ n).toEuclideanLin y

/-- Definitional unfolding of `ridgeEstimatorSeq2`. -/
theorem ridgeEstimatorSeq2_def {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    ridgeEstimatorSeq2 X W y lam = let D := designSeq2 X W
      ((Dᵀ * D + lam • 1)⁻¹ * Dᵀ * rowProjectSeq2 n₀ n).toEuclideanLin y := by
  change ((designSeq2 X W).tikhonovMatrix lam * rowProjectSeq2 n₀ n).toEuclideanLin y = _
  rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Coordinate function of `ridgeEstimatorSeq2` agrees with `ProbabilityTheory.ridgeEstimate` on
the zero-padded design `designSeq2 X W` and zero-padded response `rowProjectSeq2 n₀ n *ᵥ y.ofLp`. -/
theorem ridgeEstimatorSeq2_ofLp_eq_ridgeEstimate {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ) :
    (ridgeEstimatorSeq2 X W y lam).ofLp =
      ProbabilityTheory.ridgeEstimate (designSeq2 X W) (rowProjectSeq2 n₀ n *ᵥ y.ofLp) lam := by
  rw [ridgeEstimatorSeq2_def, ProbabilityTheory.ridgeEstimate_def,
    ProbabilityTheory.ridgeMatrix_def, ProbabilityTheory.gramMatrix_def]
  dsimp only
  set D := designSeq2 X W
  change ((Dᵀ * D + lam • 1)⁻¹ * Dᵀ * rowProjectSeq2 n₀ n) *ᵥ y.ofLp =
    (Dᵀ * D + lam • 1)⁻¹ *ᵥ (Dᵀ *ᵥ (rowProjectSeq2 n₀ n *ᵥ y.ofLp))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- For `n₀ ≤ n`, `ridgeEstimatorSeq2 X W y lam` simplifies to `(Xᵀ X + Wᵀ W + λ I)⁻¹ Xᵀ y`. -/
theorem ridgeEstimatorSeq2_of_ge {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (lam : ℝ)
    (hn : n₀ ≤ n) :
    ridgeEstimatorSeq2 X W y lam = ((Xᵀ * X + Wᵀ * W + lam • 1)⁻¹ * Xᵀ).toEuclideanLin y := by
  rw [ridgeEstimatorSeq2_def]
  dsimp only
  rw [Matrix.mul_assoc, transpose_designSeq2_mul_rowProjectSeq2_of_ge X W hn,
    transpose_designSeq2_mul_self_of_ge X W hn]

/-- Resolvent difference `L^{(d)}(λ) = (X Xᵀ + Z Zᵀ)⁻¹ (λ I - Z Zᵀ) (X Xᵀ + λ I)⁻¹` (Sequence I). -/
def resolventDiffSeq1 {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin m) ℝ) (lam : ℝ) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  (X * Xᵀ + Z * Zᵀ)⁻¹ * (lam • 1 - Z * Zᵀ) * (X * Xᵀ + lam • 1)⁻¹

/-- Definitional unfolding of `resolventDiffSeq1`. -/
theorem resolventDiffSeq1_def {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin m) ℝ) (lam : ℝ) : resolventDiffSeq1 X Z lam =
      (X * Xᵀ + Z * Zᵀ)⁻¹ * (lam • 1 - Z * Zᵀ) * (X * Xᵀ + lam • 1)⁻¹ := by rfl

/-- Resolvent difference `L_{(n)}(λ) = (Xᵀ X + Wᵀ W)⁻¹ (λ I - Wᵀ W) (Xᵀ X + λ I)⁻¹`
(Sequence II). -/
def resolventDiffSeq2 {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) (lam : ℝ) : Matrix (Fin d₀) (Fin d₀) ℝ :=
  (Xᵀ * X + Wᵀ * W)⁻¹ * (lam • 1 - Wᵀ * W) * (Xᵀ * X + lam • 1)⁻¹

/-- Definitional unfolding of `resolventDiffSeq2`. -/
theorem resolventDiffSeq2_def {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) (lam : ℝ) : resolventDiffSeq2 X W lam =
      (Xᵀ * X + Wᵀ * W)⁻¹ * (lam • 1 - Wᵀ * W) * (Xᵀ * X + lam • 1)⁻¹ := by rfl

/-- Negative-ridge resolvent difference
`(Xᵀ X + Wᵀ W + λ I)⁻¹ ((μ - λ) I - Wᵀ W) (Xᵀ X + μ I)⁻¹`. -/
def resolventDiffNegRidge {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) (lam μ : ℝ) : Matrix (Fin d₀) (Fin d₀) ℝ :=
  (Xᵀ * X + Wᵀ * W + lam • 1)⁻¹ * ((μ - lam) • 1 - Wᵀ * W) * (Xᵀ * X + μ • 1)⁻¹

/-- Definitional unfolding of `resolventDiffNegRidge`. -/
theorem resolventDiffNegRidge_def {n₀ d₀ m : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin m) (Fin d₀) ℝ) (lam μ : ℝ) : resolventDiffNegRidge X W lam μ =
      (Xᵀ * X + Wᵀ * W + lam • 1)⁻¹ * ((μ - lam) • 1 - Wᵀ * W) * (Xᵀ * X + μ • 1)⁻¹ := by rfl

private lemma inv_sub_inv_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  calc A⁻¹ - B⁻¹ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hB, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one,
            Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Exact Sequence I ridge approximation identity (`max d₀ n₀ < d`, `0 < lam`):
`β̂_{d₀}^{(d)} - β̂_λ = Xᵀ L^{(d)}(λ) y`. -/
theorem estimatorSeq1Signal_sub_ridgeEstimator {n₀ d₀ d : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) {lam : ℝ}
    (hd : max d₀ n₀ < d) (hlam : 0 < lam) (hXZ : IsUnit (X * Xᵀ + Z * Zᵀ).det) :
    estimatorSeq1Signal X Z y - ridgeEstimator X y lam =
      (Xᵀ * resolventDiffSeq1 X Z lam).toEuclideanLin y := by
  rw [estimatorSeq1Signal_eq_of_gt X Z y hd, ridgeEstimator_eq_dual X y hlam,
    ← LinearMap.sub_apply, ← map_sub]
  have hQ : IsUnit (X * Xᵀ + lam • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_self_mul_conjTranspose_add_smul_one X hlam
  have hinv := inv_sub_inv_eq hXZ hQ
  have hdiff : (X * Xᵀ + lam • 1) - (X * Xᵀ + Z * Zᵀ) = lam • 1 - Z * Zᵀ := by abel
  rw [hdiff, ← resolventDiffSeq1_def] at hinv; rw [← Matrix.mul_sub, hinv]

/-- Exact Sequence II ridge approximation identity (`max n₀ d₀ < n`, `0 < lam`):
`β̂_{(n)} - β̂_λ = L_{(n)}(λ) Xᵀ y`. -/
theorem estimatorSeq2_sub_ridgeEstimator {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) {lam : ℝ}
    (hn : max n₀ d₀ < n) (hlam : 0 < lam) (hXW : IsUnit (Xᵀ * X + Wᵀ * W).det) :
    estimatorSeq2 X W y - ridgeEstimator X y lam =
      (resolventDiffSeq2 X W lam * Xᵀ).toEuclideanLin y := by
  have hn₀ : n₀ ≤ n := (le_max_left n₀ d₀).trans hn.le
  have hd₀ : d₀ < n := (le_max_right n₀ d₀).trans_lt hn
  rw [estimatorSeq2_of_gt X W y hn₀ hd₀, ridgeEstimator_def, ← LinearMap.sub_apply, ← map_sub]
  have hQ : IsUnit (Xᵀ * X + lam • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one X hlam
  have hinv := inv_sub_inv_eq hXW hQ
  have hdiff : (Xᵀ * X + lam • 1) - (Xᵀ * X + Wᵀ * W) = lam • 1 - Wᵀ * W := by abel
  rw [hdiff] at hinv; rw [← Matrix.sub_mul, hinv, ← resolventDiffSeq2_def]

/-- Exact negative-ridge approximation identity for Sequence II (`n₀ ≤ n`):
`β̂_{(n), λ} - β̂_μ = L_{(n)}(λ, μ) Xᵀ y`. -/
theorem ridgeEstimatorSeq2_sub_ridgeEstimator {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀)) (lam μ : ℝ)
    (hn : n₀ ≤ n) (hXW : IsUnit (Xᵀ * X + Wᵀ * W + lam • 1).det)
    (hQ : IsUnit (Xᵀ * X + μ • 1).det) :
    ridgeEstimatorSeq2 X W y lam - ridgeEstimator X y μ =
      (resolventDiffNegRidge X W lam μ * Xᵀ).toEuclideanLin y := by
  rw [ridgeEstimatorSeq2_of_ge X W y lam hn, ridgeEstimator_def, ← LinearMap.sub_apply, ← map_sub]
  have hinv := inv_sub_inv_eq hXW hQ
  have hdiff : (Xᵀ * X + μ • 1) - (Xᵀ * X + Wᵀ * W + lam • 1) = (μ - lam) • 1 - Wᵀ * W := by
    rw [sub_smul]; abel
  rw [hdiff] at hinv; rw [← Matrix.sub_mul, hinv, ← resolventDiffNegRidge_def]

end RidgeAndResolvents

end Papers.arxiv_2408_07914
