module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02489.AuxiliaryTools
public import Papers.arxiv_2412_02489.MercerBasis

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.arxiv_2412_02489.DiscreteOrthogonality

/-!
# D-Optimal Sampling Design and Factored Recovery Operator `S^{k,μ}_{n,N}`

This module builds on `Papers.arxiv_2412_02489.MercerBasis` and
`Papers.arxiv_2412_02489.DiscreteOrthogonality` to formalize the sampling design, system matrix,
and factored linear recovery operator of Section 7 ("Guaranteed and verifiable recovery in
$L_2(\mu)$", lines 1382--1413) of Bartel, Kämmerer, Pozharska, Schäfer, and Ullrich
(`arXiv:2412.02489v1`):

1. **$D$-optimal recovery design and system matrix $\bm A$**:
   `Papers.arxiv_2412_02489.recoveryDesign` with $N \le n^2 + 1$ points
   (`Papers.arxiv_2412_02489.recoveryDesignNodeCount_le`) and the system matrix
   `Papers.arxiv_2412_02489.recoverySystemMatrix` satisfying
   $\bm A^{\mathsf{H}} \bm A = \bm I_n$
   (`Papers.arxiv_2412_02489.conjTranspose_mul_recoverySystemMatrix_eq_one`).
2. **Factored linear sampling recovery operator $S^{k,\mu}_{n,N}$**:
   `Papers.arxiv_2412_02489.samplingMap`, `Papers.arxiv_2412_02489.weightedRescaleMap`,
   `Papers.arxiv_2412_02489.adjointSystemMulMap` (with contraction bound
   `Papers.arxiv_2412_02489.norm_adjointSystemMulMap_le`),
   `Papers.arxiv_2412_02489.eigenSynthesisContinuous`,
   `Papers.arxiv_2412_02489.eigenSynthesisMap` (isometry
   `Papers.arxiv_2412_02489.norm_eigenSynthesisMap`),
   `Papers.arxiv_2412_02489.samplingRecoveryContinuous` (with explicit $O(n \cdot N)$ formula
   `Papers.arxiv_2412_02489.samplingRecoveryContinuous_apply`), and
   `Papers.arxiv_2412_02489.samplingRecoveryOp`
   ($S^{k,\mu}_{n,N} = E_n \circ \bm A^{\ast} \circ \bm D_{\bm\lambda}^{1/2} \circ
   \bm D_{\bm\omega}^{-1/2} \circ N$).

## Main declarations

* `Papers.arxiv_2412_02489.recoveryDesignNodeCount`,
  `Papers.arxiv_2412_02489.recoveryDesignNodeCount_def`,
  `Papers.arxiv_2412_02489.one_le_recoveryDesignNodeCount`,
  `Papers.arxiv_2412_02489.recoveryDesignNodeCount_le`,
  `Papers.arxiv_2412_02489.recoveryDesign`,
  `Papers.arxiv_2412_02489.recoveryDesign_spec`,
  `Papers.arxiv_2412_02489.recoverySystemMatrix`,
  `Papers.arxiv_2412_02489.recoverySystemMatrix_def`,
  `Papers.arxiv_2412_02489.recoverySystemMatrix_apply`,
  `Papers.arxiv_2412_02489.conjTranspose_mul_recoverySystemMatrix_eq_one`.
* `Papers.arxiv_2412_02489.samplingMap`,
  `Papers.arxiv_2412_02489.samplingMap_apply`,
  `Papers.arxiv_2412_02489.weightedRescaleMap`,
  `Papers.arxiv_2412_02489.weightedRescaleMap_apply`,
  `Papers.arxiv_2412_02489.adjointSystemMulMap`,
  `Papers.arxiv_2412_02489.adjointSystemMulMap_apply`,
  `Papers.arxiv_2412_02489.norm_adjointSystemMulMap_le`,
  `Papers.arxiv_2412_02489.eigenSynthesisContinuous`,
  `Papers.arxiv_2412_02489.eigenSynthesisContinuous_apply`,
  `Papers.arxiv_2412_02489.eigenSynthesisMap`,
  `Papers.arxiv_2412_02489.eigenSynthesisMap_def`,
  `Papers.arxiv_2412_02489.norm_eigenSynthesisMap`,
  `Papers.arxiv_2412_02489.samplingRecoveryContinuous`,
  `Papers.arxiv_2412_02489.samplingRecoveryContinuous_def`,
  `Papers.arxiv_2412_02489.samplingRecoveryContinuous_apply`,
  `Papers.arxiv_2412_02489.samplingRecoveryOp`,
  `Papers.arxiv_2412_02489.samplingRecoveryOp_def`.

## Source correspondence

`arXiv:2412.02489v1`, Section 7 (lines 1382--1413; see `MercerBasis.lean` for lines 1366--1386,
and `RKHSRecovery.lean` for Theorem 7.1, lines 1424--1456):
* Weighted Parseval design `(x_i, λ_i)_{i=1}^N` with `N ≤ n^2 + 1` (lines 1382--1387):
  `Papers.arxiv_2412_02489.recoveryDesignNodeCount`,
  `Papers.arxiv_2412_02489.recoveryDesignNodeCount_le`,
  `Papers.arxiv_2412_02489.recoveryDesign`,
  `Papers.arxiv_2412_02489.recoveryDesign_spec`.
* System matrix $\bm A$ with orthonormal columns and factored operator $S^{k,\mu}_{n,N}$
  (lines 1387--1413):
  `Papers.arxiv_2412_02489.recoverySystemMatrix`,
  `Papers.arxiv_2412_02489.conjTranspose_mul_recoverySystemMatrix_eq_one`,
  `Papers.arxiv_2412_02489.samplingRecoveryContinuous`,
  `Papers.arxiv_2412_02489.samplingRecoveryOp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace NNReal

namespace Papers.arxiv_2412_02489

/-! ### Recovery Design and System Matrix `A` -/

section RecoveryDesign

/-- Sample count `N ≤ n ^ 2 + 1` produced by applying Algorithm 2 to the rescaled
eigenfunctions. -/
noncomputable def recoveryDesignNodeCount (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ
    (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦
      rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n p.1 y *
        star (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n p.2 y))) + 1

/-- Definitional expansion of `recoveryDesignNodeCount`. -/
theorem recoveryDesignNodeCount_def (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) :
    recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n =
      Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦
          rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n p.1 y *
            star (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n p.2 y))) +
        1 := by
  rfl

/-- Positivity `1 ≤ N` of the recovery design node count. -/
theorem one_le_recoveryDesignNodeCount (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) :
    1 ≤ recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n :=
  Nat.le_add_left 1 _

/-- Quadratic upper bound `N ≤ n ^ 2 + 1` on the recovery design node count. -/
theorem recoveryDesignNodeCount_le (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) :
    recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n ≤ n ^ 2 + 1 := by
  classical
  rw [recoveryDesignNodeCount_def]
  refine Nat.add_le_add_right ?_ 1
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans_eq
    (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq])

/-- Sample nodes `(x_i)_{i=1}^N` and probability weights `(λ_i)_{i=1}^N` constructed via
Algorithm 2 (`frobeniusParsevalDesign`) applied to the rescaled eigenfunctions `φ_0, ..., φ_{n-1}`
under the weighted probability measure `ν = ω_n dμ`. -/
noncomputable def recoveryDesign (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    (Fin (recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n) → Ω) ×
    (Fin (recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n) → ℝ) :=
  let _ : IsProbabilityMeasure (recoveryMeasure H μ σ ψ n) :=
    isProbabilityMeasure_recoveryMeasure hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer
      hn
  frobeniusParsevalDesign (recoveryMeasure H μ σ ψ n)
    (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n)
    (orthonormal_rescaledEigenfunction hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n)

/-- Correctness specification for `recoveryDesign`: nonnegative probability weights summing to `1`
and exact discrete Gramian `discreteGramian = 1` for the rescaled eigenfunctions. -/
theorem recoveryDesign_spec (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    let d := recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
    (∀ i, 0 ≤ d.2 i) ∧ ∑ i, d.2 i = 1 ∧
      discreteGramian (fun (k : Fin n) y ↦
        rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n k y)
        d.2 d.1 = 1 := by
  have : IsProbabilityMeasure (recoveryMeasure H μ σ ψ n) :=
    isProbabilityMeasure_recoveryMeasure hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer
      hn
  have hspec := frobeniusParsevalDesign_spec (recoveryMeasure H μ σ ψ n)
    (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n)
    (orthonormal_rescaledEigenfunction hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n)
  exact ⟨hspec.1.1, hspec.1.2, hspec.2.2.2.1⟩

end RecoveryDesign

section SystemMatrixAndMaps

/-- The `N × n` rescaled system matrix `A` with entries
`A_{i,j} = √(w_i / ω(x_i)) * ψ_j(x_i)`. -/
noncomputable def recoverySystemMatrix {Ω : Type*} [TopologicalSpace Ω] {N : ℕ} (n : ℕ)
    (x : Fin N → Ω) (w : Fin N → ℝ) (ω : Ω → ℝ) (ψ : ℕ → C(Ω, ℂ)) :
    Matrix (Fin N) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * ψ j.1 (x i)

/-- Definitional formula for `recoverySystemMatrix`. -/
theorem recoverySystemMatrix_def {Ω : Type*} [TopologicalSpace Ω] {N : ℕ} (n : ℕ)
    (x : Fin N → Ω) (w : Fin N → ℝ) (ω : Ω → ℝ) (ψ : ℕ → C(Ω, ℂ)) :
    recoverySystemMatrix n x w ω ψ =
      Matrix.of fun i j ↦ ((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * ψ j.1 (x i) := by
  rfl

@[simp, grind =]
theorem recoverySystemMatrix_apply {Ω : Type*} [TopologicalSpace Ω] {N : ℕ} (n : ℕ)
    (x : Fin N → Ω) (w : Fin N → ℝ) (ω : Ω → ℝ) (ψ : ℕ → C(Ω, ℂ))
    (i : Fin N) (j : Fin n) :
    recoverySystemMatrix n x w ω ψ i j =
      ((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * ψ j.1 (x i) := by
  rfl

/-- Column orthonormality `Aᴴ * A = 1` of the recovery system matrix `A`. -/
theorem conjTranspose_mul_recoverySystemMatrix_eq_one {Ω H : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    let d := recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
    let A := recoverySystemMatrix n d.1 d.2 (recoveryDensity H μ σ ψ n) ψ
    Aᴴ * A = 1 := by
  intro d A
  have hspec := recoveryDesign_spec H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ Complex.conj_ofReal r
  ext j l
  rw [Matrix.mul_apply]
  have hentry :
      ∑ i : Fin (recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n),
          Aᴴ j i * A i l =
        star (discreteGramian (fun (k : Fin n) y ↦
          rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n k y)
          d.2 d.1 j l) := by
    rw [discreteGramian_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hω_pos : 0 < recoveryDensity H μ σ ψ n (d.1 i) :=
      recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n (d.1 i)
    have hw_nn : 0 ≤ d.2 i := hspec.1 i
    have hsq1 : Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) *
        Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) =
        d.2 i / recoveryDensity H μ σ ψ n (d.1 i) :=
      Real.mul_self_sqrt (div_nonneg hw_nn hω_pos.le)
    have hsq2 : Real.sqrt (recoveryDensity H μ σ ψ n (d.1 i)) *
        Real.sqrt (recoveryDensity H μ σ ψ n (d.1 i)) =
        recoveryDensity H μ σ ψ n (d.1 i) :=
      Real.mul_self_sqrt hω_pos.le
    have hcoeff : ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
        ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) =
        (d.2 i : ℂ) / ((Real.sqrt (recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) /
          ((Real.sqrt (recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) := by
      norm_cast
      rw [hsq1, div_div, hsq2]
    have hlhs_i : Aᴴ j i * A i l =
        (((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
          ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ)) *
          (star ((ψ j.1) (d.1 i)) * (ψ l.1) (d.1 i)) := by
      simp only [A, Matrix.conjTranspose_apply, recoverySystemMatrix_apply, star_mul',
        hstar_real]
      ring
    have hrhs_i : star ((d.2 i : ℂ) *
        (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n j (d.1 i) *
          star (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n l (d.1 i)))) =
        (d.2 i : ℂ) *
          (star ((ψ j.1) (d.1 i)) /
            ((Real.sqrt (recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
            ((ψ l.1) (d.1 i) /
              ((Real.sqrt (recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ))) := by
      simp only [rescaledEigenfunction_apply, star_mul', star_div₀, star_star, hstar_real]
    rw [hlhs_i, hcoeff, hrhs_i]
    ring
  rw [hentry, hspec.2.2]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl]

/-- Point sampling map `N : C(Ω, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N)`. -/
noncomputable def samplingMap {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {N : ℕ} (x : Fin N → Ω) : C(Ω, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun i ↦ f (x i))
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
    (Real.sqrt N)
    fun f ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin N, ‖f (x i)‖ ^ 2 ≤ (N : ℝ) * ‖f‖ ^ 2 := by
        calc
          ∑ i : Fin N, ‖f (x i)‖ ^ 2 ≤ ∑ _i : Fin N, ‖f‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg (f (x i)))
                (ContinuousMap.norm_coe_le_norm f (x i)) 2
          _ = (N : ℝ) * ‖f‖ ^ 2 := by simp
      calc
        Real.sqrt (∑ i : Fin N, ‖f (x i)‖ ^ 2)
            ≤ Real.sqrt ((N : ℝ) * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt N * ‖f‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg f)]

@[simp, grind =]
theorem samplingMap_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {N : ℕ} (x : Fin N → Ω) (f : C(Ω, ℂ)) (i : Fin N) :
    samplingMap x f i = f (x i) := by
  rfl

/-- Diagonal rescaling operator `D_w^{1/2} ∘ D_ω^{-1/2}` on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def weightedRescaleMap {Ω : Type*} {N : ℕ}
    (w : Fin N → ℝ) (ω : Ω → ℝ) (x : Fin N → Ω) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ ((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp; ring }
    (∑ i : Fin N, Real.sqrt (w i / ω (x i)))
    fun v ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      let M := ∑ i : Fin N, Real.sqrt (w i / ω (x i))
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have hterm : ∀ i : Fin N, ‖((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * v i‖ ^ 2 ≤
          M ^ 2 * ‖v i‖ ^ 2 := fun i ↦ by
        have hle : Real.sqrt (w i / ω (x i)) ≤ M :=
          Finset.single_le_sum (fun j _ ↦ Real.sqrt_nonneg (w j / ω (x j))) (Finset.mem_univ i)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2) (sq_nonneg _)
      have hsum : ∑ i : Fin N, ‖((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * v i‖ ^ 2 ≤
          M ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hterm i
      calc
        Real.sqrt (∑ i : Fin N, ‖((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * v i‖ ^ 2)
            ≤ Real.sqrt (M ^ 2 * ∑ i : Fin N, ‖v i‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = M * Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nn]

@[simp, grind =]
theorem weightedRescaleMap_apply {Ω : Type*} {N : ℕ}
    (w : Fin N → ℝ) (ω : Ω → ℝ) (x : Fin N → Ω)
    (v : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    weightedRescaleMap w ω x v i = ((Real.sqrt (w i / ω (x i)) : ℝ) : ℂ) * v i := by
  rfl

/-- Adjoint system-matrix multiplication
`A* : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin n)`. -/
noncomputable def adjointSystemMulMap {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanLin Aᴴ).toContinuousLinearMap

@[simp, grind =]
theorem adjointSystemMulMap_apply {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (j : Fin n) :
    adjointSystemMulMap A v j = ∑ i : Fin N, star (A i j) * v i := by
  simp [adjointSystemMulMap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma norm_toEuclideanLin_mulVec_of_conjTranspose_mul_eq_one {N n : ℕ}
    {A : Matrix (Fin N) (Fin n) ℂ} (hA : Aᴴ * A = 1) (u : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin A u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner : @inner ℂ (EuclideanSpace ℂ (Fin N)) _
      (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin A u) =
      @inner ℂ (EuclideanSpace ℂ (Fin n)) _ u u := by
    rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A),
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    ext j
    change (Aᴴ *ᵥ (A *ᵥ u.ofLp)) j = u j
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hC : (‖Matrix.toEuclideanLin A u‖ ^ 2 : ℂ) = (‖u‖ ^ 2 : ℂ) := by
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow] using hinner
  exact_mod_cast hC

/-- Contraction bound `‖A* v‖ ≤ ‖v‖` whenever `Aᴴ * A = 1`. -/
theorem norm_adjointSystemMulMap_le {N n : ℕ} {A : Matrix (Fin N) (Fin n) ℂ}
    (hA : Aᴴ * A = 1) (v : EuclideanSpace ℂ (Fin N)) :
    ‖adjointSystemMulMap A v‖ ≤ ‖v‖ := by
  set u := adjointSystemMulMap A v
  have hinner : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ u u =
      @inner ℂ (EuclideanSpace ℂ (Fin N)) _ (Matrix.toEuclideanLin A u) v := by
    have hu : u = A.toEuclideanLin.adjoint v := by
      simp only [u, adjointSystemMulMap, LinearMap.coe_toContinuousLinearMap',
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    nth_rw 2 [hu]
    rw [LinearMap.adjoint_inner_right]
  have hnorm_sq : ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A u‖ * ‖v‖ := by
    have hle := norm_inner_le_norm (𝕜 := ℂ) (Matrix.toEuclideanLin A u) v
    rw [← hinner, inner_self_eq_norm_sq_to_K] at hle
    simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖u‖)] using hle
  rw [norm_toEuclideanLin_mulVec_of_conjTranspose_mul_eq_one hA u] at hnorm_sq
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · rw [← hu0]; exact norm_nonneg v
  · exact le_of_mul_le_mul_left (by simpa [sq] using hnorm_sq) hu_pos

/-- Continuous eigenfunction synthesis `E_n^C : EuclideanSpace ℂ (Fin n) →L[ℂ] C(Ω, ℂ)` mapping
`c ↦ ∑ j : Fin n, c j • ψ j.1`. -/
noncomputable def eigenSynthesisContinuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (n : ℕ) (ψ : ℕ → C(Ω, ℂ)) : EuclideanSpace ℂ (Fin n) →L[ℂ] C(Ω, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑ j : Fin n, c j • ψ j.1
      map_add' := fun a b ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
    (Real.sqrt (∑ j : Fin n, ‖ψ j.1‖ ^ 2))
    fun c ↦ by
      have hbound : ∀ x : Ω, ‖(∑ j : Fin n, c j • ψ j.1) x‖ ≤
          Real.sqrt (∑ j : Fin n, ‖ψ j.1‖ ^ 2) * ‖c‖ := by
        intro x
        rw [ContinuousMap.coe_sum, Finset.sum_apply]
        have htri : ‖∑ j : Fin n, (c j • ψ j.1) x‖ ≤ ∑ j : Fin n, ‖c j‖ * ‖ψ j.1‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [ContinuousMap.smul_apply, smul_eq_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (ψ j.1) x)
            (norm_nonneg _)
        have hcs : ∑ j : Fin n, ‖c j‖ * ‖ψ j.1‖ ≤
            Real.sqrt (∑ j : Fin n, ‖c j‖ ^ 2) * Real.sqrt (∑ j : Fin n, ‖ψ j.1‖ ^ 2) := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j : Fin n ↦ ‖c j‖) (fun j : Fin n ↦ ‖ψ j.1‖)
          have hsq' : (∑ j : Fin n, ‖c j‖ * ‖ψ j.1‖) ^ 2 ≤
              (Real.sqrt (∑ j : Fin n, ‖c j‖ ^ 2) *
                Real.sqrt (∑ j : Fin n, ‖ψ j.1‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact hsq
          exact (abs_le_of_sq_le_sq' hsq'
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
        rw [← EuclideanSpace.norm_eq c, mul_comm] at hcs
        exact htri.trans hcs
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      exact hbound

@[simp, grind =]
theorem eigenSynthesisContinuous_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (n : ℕ) (ψ : ℕ → C(Ω, ℂ)) (c : EuclideanSpace ℂ (Fin n)) (x : Ω) :
    eigenSynthesisContinuous n ψ c x = ∑ j : Fin n, c j * ψ j.1 x := by
  simp [eigenSynthesisContinuous, smul_eq_mul]

/-- The `L_2(μ)` synthesis operator `E_n : EuclideanSpace ℂ (Fin n) →L[ℂ] Lp ℂ 2 μ`. -/
noncomputable def eigenSynthesisMap {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (n : ℕ) (ψ : ℕ → C(Ω, ℂ)) : EuclideanSpace ℂ (Fin n) →L[ℂ] Lp ℂ 2 μ :=
  (continuousToLpMap μ).comp (eigenSynthesisContinuous n ψ)

/-- Definitional formula for `eigenSynthesisMap`. -/
theorem eigenSynthesisMap_def {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (n : ℕ) (ψ : ℕ → C(Ω, ℂ)) :
    eigenSynthesisMap μ n ψ = (continuousToLpMap μ).comp (eigenSynthesisContinuous n ψ) := by
  rfl

/-- Isometry `‖E_n c‖ = ‖c‖` when `(ψ j)` are orthonormal in `L_2(μ)`. -/
theorem norm_eigenSynthesisMap {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (n : ℕ) (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (c : EuclideanSpace ℂ (Fin n)) :
    ‖eigenSynthesisMap μ n ψ c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [eigenSynthesisMap_def, ContinuousLinearMap.comp_apply,
    ← integral_norm_sq_eq_norm_sq_continuousToLpMap]
  have hcast : ((∫ x, ‖eigenSynthesisContinuous n ψ c x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ j : Fin n, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hpt : ∫ x, ((‖eigenSynthesisContinuous n ψ c x‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ∫ x, ∑ j : Fin n, ∑ l : Fin n, (c j * star (c l)) * (ψ j.1 x * star (ψ l.1 x)) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        eigenSynthesisContinuous_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul']
      ring
    have hint_j : ∀ j : Fin n, Integrable
        (fun x : Ω ↦ ∑ l : Fin n, (c j * star (c l)) * (ψ j.1 x * star (ψ l.1 x))) μ :=
      fun j ↦ (continuous_finsetSum Finset.univ fun l _ ↦
        continuous_const.mul ((ψ j.1).continuous.mul
          (ψ l.1).continuous.star)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint_jl : ∀ j l : Fin n,
        Integrable (fun x : Ω ↦ (c j * star (c l)) * (ψ j.1 x * star (ψ l.1 x))) μ := fun j l ↦
      (continuous_const.mul
        ((ψ j.1).continuous.mul (ψ l.1).continuous.star)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_jl j l]
    have hterm : ∀ l : Fin n,
        ∫ x, (c j * star (c l)) * (ψ j.1 x * star (ψ l.1 x)) ∂μ =
          if j = l then ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := fun l ↦ by
      rw [integral_const_mul, hψ_orth j.1 l.1]
      by_cases hjl : j = l
      · subst hjl
        simp [Complex.mul_conj', Complex.ofReal_pow]
      · have hval : j.1 ≠ l.1 := Fin.val_ne_of_ne hjl
        simp [hjl, hval]
    simp_rw [hterm]
    simp
  have hre := congrArg Complex.re hcast
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre, EuclideanSpace.norm_sq_eq]

end SystemMatrixAndMaps

/-! ### Factored Sampling Recovery Operator `S^{k,μ}_{n,N}` -/

section RecoveryOperator

/-- Continuous-function version of the factored sampling recovery operator `S^{k,μ}_{n,N}`:
`E_n^C ∘ A* ∘ D_λ^{1/2} ∘ D_ω^{-1/2} ∘ N : H(k) →L[ℂ] C(Ω, ℂ)`. -/
noncomputable def samplingRecoveryContinuous (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) : H →L[ℂ] C(Ω, ℂ) :=
  let d := recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  let A := recoverySystemMatrix n d.1 d.2 (recoveryDensity H μ σ ψ n) ψ
  (eigenSynthesisContinuous n ψ).comp
    ((adjointSystemMulMap A).comp
      ((weightedRescaleMap d.2 (recoveryDensity H μ σ ψ n) d.1).comp
        ((samplingMap d.1).comp (rkhsToContinuousMap H hk_cont))))

/-- Definitional factorization of `samplingRecoveryContinuous`. -/
theorem samplingRecoveryContinuous_def (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn =
      (eigenSynthesisContinuous n ψ).comp
        ((adjointSystemMulMap (recoverySystemMatrix n
          (recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn).1
          (recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn).2
          (recoveryDensity H μ σ ψ n) ψ)).comp
          ((weightedRescaleMap
            (recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn).2
            (recoveryDensity H μ σ ψ n)
            (recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
              hψ_orth hk_mercer hn).1).comp
            ((samplingMap
              (recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
                hψ_orth hk_mercer hn).1).comp
              (rkhsToContinuousMap H hk_cont)))) := by
  rfl

/-- Explicit `O(n * N)` pointwise formula for `samplingRecoveryContinuous`. -/
theorem samplingRecoveryContinuous_apply (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) (f : H) (x : Ω) :
    samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f x =
      ∑ j : Fin n,
        (∑ i : Fin (recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n),
          (recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn).2 i /
            (recoveryDensity H μ σ ψ n
              ((recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
                hψ_orth hk_mercer hn).1 i) : ℂ) *
            star (ψ j.1 ((recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
              hψ_orth hk_mercer hn).1 i)) *
            f ((recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
              hψ_orth hk_mercer hn).1 i)) *
          ψ j.1 x := by
  let d := recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  have hspec := recoveryDesign_spec H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ Complex.conj_ofReal r
  rw [samplingRecoveryContinuous_def]
  simp only [ContinuousLinearMap.comp_apply, eigenSynthesisContinuous_apply,
    adjointSystemMulMap_apply, weightedRescaleMap_apply, samplingMap_apply,
    rkhsToContinuousMap_apply, recoverySystemMatrix_apply, star_mul', hstar_real]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hω_pos : 0 < recoveryDensity H μ σ ψ n (d.1 i) :=
    recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n (d.1 i)
  have hsq : Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) *
      Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) =
      d.2 i / recoveryDensity H μ σ ψ n (d.1 i) :=
    Real.mul_self_sqrt (div_nonneg (hspec.1 i) hω_pos.le)
  have hsqC : ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
      ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) =
      (d.2 i : ℂ) / (recoveryDensity H μ σ ψ n (d.1 i) : ℂ) := by
    rw [← Complex.ofReal_mul, hsq, Complex.ofReal_div]
  change ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
      star ((ψ j.1) (d.1 i)) *
      (((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) * f (d.1 i)) =
    (d.2 i : ℂ) / (recoveryDensity H μ σ ψ n (d.1 i) : ℂ) *
      star ((ψ j.1) (d.1 i)) * f (d.1 i)
  calc
    _ = (((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
          ((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ)) *
          star ((ψ j.1) (d.1 i)) * f (d.1 i) := by ring
    _ = (d.2 i : ℂ) / (recoveryDensity H μ σ ψ n (d.1 i) : ℂ) *
          star ((ψ j.1) (d.1 i)) * f (d.1 i) := by rw [hsqC]

/-- The factored linear sampling recovery operator `S^{k,μ}_{n,N} : H(k) →L[ℂ] Lp ℂ 2 μ`:
`E_n ∘ A* ∘ D_λ^{1/2} ∘ D_ω^{-1/2} ∘ N`. -/
noncomputable def samplingRecoveryOp (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) : H →L[ℂ] Lp ℂ 2 μ :=
  (continuousToLpMap μ).comp
    (samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn)

/-- Definitional formula for `samplingRecoveryOp`. -/
theorem samplingRecoveryOp_def (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    samplingRecoveryOp H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn =
      (continuousToLpMap μ).comp
        (samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
          hψ_orth hk_mercer hn) := by
  rfl

end RecoveryOperator

end Papers.arxiv_2412_02489
