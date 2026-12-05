module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.LinearProcessMoments
public import Papers.arxiv_2405_07294.MatrixRates

/-!
# Consistency and Improved Convergence Rates for Matrix Factor Strength Estimation

This module formalizes Section 3.2 (Lemma 1 and Theorem 3) and its connections to literal
Assumptions `(M1)`--`(M5)`, identifiability `(IC)`, and causal linear factor processes
(`MatrixFactorModelSeq.ofCausal`) in Weilin Chen and Clifford Lam, *Factor Strength Estimation in
Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».MatrixFactorModelSeq.ofCausal`,
  `Papers.«arxiv-2405.07294».MatrixFactorModelSeq.ofCausal_loadingA1_eq`,
  `Papers.«arxiv-2405.07294».MatrixFactorModelSeq.ofCausal_loadingA2_eq`,
  `Papers.«arxiv-2405.07294».HasMatrixIC.of_causal_assumption`,
  `Papers.«arxiv-2405.07294».HasMatrixM4.of_causal_assumption`,
  `Papers.«arxiv-2405.07294».HasMatrixM5.of_causal_assumption`,
  `Papers.«arxiv-2405.07294».HasMatrixFactorSqRate.of_causal_summable_sq_autocov`: causal linear
  process constructor and assumption bridges.
* `Papers.«arxiv-2405.07294».MatrixFactorModelSeq.projS1_trace_diag_sub_eq`,
  `Papers.«arxiv-2405.07294».isLittleOInProb_matrix_trace_diag`,
  `Papers.«arxiv-2405.07294».isBigOInProb_matrix_trace_diag_of_sq_rate`,
  `Papers.«arxiv-2405.07294».isLittleOInProb_matrix_entry_diag`,
  `Papers.«arxiv-2405.07294».isBigOInProb_matrix_entry_diag_of_sq_rate`,
  `Papers.«arxiv-2405.07294».isBigOInProb_matrix_cross_and_noise_trace`,
  `Papers.«arxiv-2405.07294».isBigOInProb_matrix_cross_and_noise_entry`,
  `Papers.«arxiv-2405.07294».isLittleOInProb_matrix_alignment_trace`,
  `Papers.«arxiv-2405.07294».isLittleOInProb_matrix_alignment_entry`: trace and diagonal bounds.
* `Papers.«arxiv-2405.07294».lem_trace_ratio_consistency`,
  `Papers.«arxiv-2405.07294».lem_g_ratio_consistency`,
  `Papers.«arxiv-2405.07294».lem_g2_ratio_decomposition`: Lemma 1 trace/scale consistency and
  sharp square-root decomposition.
* `Papers.«arxiv-2405.07294».thm_matrix_consistency_mode1`,
  `Papers.«arxiv-2405.07294».thm_matrix_consistency_mode2`,
  `Papers.«arxiv-2405.07294».thm_matrix_consistency`: Theorem 3 Part 1 ($O_{\mathbb{P}}(1 /
  \log d_{k,n})$ consistency for general unknown $C_{k,j} > 0$).
* `Papers.«arxiv-2405.07294».thm_matrix_improved_rate_mode1`,
  `Papers.«arxiv-2405.07294».thm_matrix_improved_rate_mode2`: Theorem 3 Part 2 sharp improved
  rate bounds under `HasMatrixFactorSqRate`.

## Source correspondence

* Section 3.2 (`main.tex` lines 584--647) and Section 5 (`main.tex` lines 1200--1360).

## Formalization notes

* In `main.tex` lines 624--631, the stated rate $c_{k,j}$ fails $c_{k,j} = o(1)$ when
  $\alpha_{k,1} < 1$ (`MatrixSharpness.lean`), and `eqn:improved_rate_matrix` also omits
  $T_n^{-1/2}$ and mode-$(3-k)$ trace-estimator errors (`MatrixRateCounterexamples.lean`,
  `Papers/arxiv-2405.07294/README.md#formalization-notes`).
  `thm_matrix_improved_rate_mode1`/`_mode2` hold unconditionally under `(M1)`--`(M5)`, `(IC)`, and
  `HasMatrixFactorSqRate` using `matrixSharpRateC{1,2}`, $T_n^{-1/2}$, and quadratic
  mode-$(3-k)$ alignment remainders $d_{3-k,n}^{2(\alpha_{3-k,r_{3-k}}-\alpha_{3-k,1})}$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Causal Constructors and Assumption Bridges -/

/-- Construct a `MatrixFactorModelSeq` from literal `MatrixAssumptionM1`, `MatrixAssumptionM3`,
and causal linear factor processes `(M2)` as $T_n \to \infty$. -/
@[expose] noncomputable def MatrixFactorModelSeq.ofCausal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    {M₄ : ℝ} {d1 d2 T : ℕ → ℕ} {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ}
    {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E)
    (hQ1_hat : ∀ n ω, (Q1_hat n ω)ᵀ * Q1_hat n ω = 1)
    (hQ2_hat : ∀ n ω, (Q2_hat n ω)ᵀ * Q2_hat n ω = 1) :
    MatrixFactorModelSeq Ω μ r1 r2 where
  d1 := d1; d2 := d2; T := T; hr1_pos := hr1; hr2_pos := hr2
  hd1_gt_one := hM1.mode1.hd_gt_one; hd2_gt_one := hM1.mode2.hd_gt_one; hT_pos := hT_pos
  α1 := α1; α2 := α2; i1_max := vecStrongIdx hr1; i1_min := vecWeakIdx hr1
  i2_max := vecStrongIdx hr2; i2_min := vecWeakIdx hr2
  hα1_pos := hM1.mode1.hα_pos; hα1_le_one := hM1.mode1.hα_le_one
  hα1_min := α_vecWeakIdx_le hr1 hM1.mode1.hα_antitone
  hα1_max := le_α_vecStrongIdx hr1 hM1.mode1.hα_antitone
  hα2_pos := hM1.mode2.hα_pos; hα2_le_one := hM1.mode2.hα_le_one
  hα2_min := α_vecWeakIdx_le hr2 hM1.mode2.hα_antitone
  hα2_max := le_α_vecStrongIdx hr2 hM1.mode2.hα_antitone
  C1_const := C1; C2_const := C2; hC1_pos := hM1.mode1.hC_pos; hC2_pos := hM1.mode2.hC_pos
  Q1 := fun n _ ↦ Q1 n; Q1_hat := Q1_hat; Q2 := fun n _ ↦ Q2 n; Q2_hat := Q2_hat
  F := fun n ω t ↦ Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω; E := E
  hQ1_orth := fun n _ ↦ hM1.mode1.hQ_ortho n; hQ1_hat_orth := hQ1_hat
  hQ2_orth := fun n _ ↦ hM1.mode2.hQ_ortho n; hQ2_hat_orth := hQ2_hat
  hFD2F_opNorm := isBigOInProb_causal_weighted_gram_opNorm (C := ∑ i : Fin r2, C2 i) hT_pos hz hf
    (fun n i ↦ mul_nonneg (hM1.mode2.hC_pos i).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Finset.sum_nonneg fun i _ ↦ (hM1.mode2.hC_pos i).le)
    (fun n ↦ by
      have hd : (1 : ℝ) ≤ (d2 n : ℝ) := by exact_mod_cast (hM1.mode2.hd_gt_one n).le
      rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd (le_α_vecStrongIdx hr2 hM1.mode2.hα_antitone i))
        (hM1.mode2.hC_pos i).le)
  hFD1F_opNorm := isBigOInProb_causal_weighted_gram_transpose_opNorm (C := ∑ j : Fin r1, C1 j)
    hT_pos hz hf
    (fun n j ↦ mul_nonneg (hM1.mode1.hC_pos j).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Finset.sum_nonneg fun j _ ↦ (hM1.mode1.hC_pos j).le)
    (fun n ↦ by
      have hd : (1 : ℝ) ≤ (d1 n : ℝ) := by exact_mod_cast (hM1.mode1.hd_gt_one n).le
      rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd (le_α_vecStrongIdx hr1 hM1.mode1.hα_antitone j))
        (hM1.mode1.hC_pos j).le)
  hF_sq_little := fun j i ↦ isLittleOInProb_causal_sample_sq_sub_one hT_pos hT_top hz hf (j, i)
  hE1_opNorm := ((matrixAssumptionM3_iff μ d1 d2 T E).mp hM3).1
  hE2_opNorm := ((matrixAssumptionM3_iff μ d1 d2 T E).mp hM3).2

/-- True mode-1 loading matrix of `MatrixFactorModelSeq.ofCausal` equals `A1 n`. -/
theorem MatrixFactorModelSeq.ofCausal_loadingA1_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) {M₄ : ℝ} {d1 d2 T : ℕ → ℕ}
    {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ} {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ} (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E) (hQ1_hat : ∀ n ω, (Q1_hat n ω)ᵀ * Q1_hat n ω = 1)
    (hQ2_hat : ∀ n ω, (Q2_hat n ω)ᵀ * Q2_hat n ω = 1) (n : ℕ) (ω : Ω) :
    (MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top hM1 hz hf hM3 hQ1_hat hQ2_hat).loadingA1
      n ω = A1 n := by
  rw [MatrixFactorModelSeq.loadingA1_def]; exact (hM1.mode1.hA_eq n).symm

/-- True mode-2 loading matrix of `MatrixFactorModelSeq.ofCausal` equals `A2 n`. -/
theorem MatrixFactorModelSeq.ofCausal_loadingA2_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) {M₄ : ℝ} {d1 d2 T : ℕ → ℕ}
    {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ} {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ} (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E) (hQ1_hat : ∀ n ω, (Q1_hat n ω)ᵀ * Q1_hat n ω = 1)
    (hQ2_hat : ∀ n ω, (Q2_hat n ω)ᵀ * Q2_hat n ω = 1) (n : ℕ) (ω : Ω) :
    (MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top hM1 hz hf hM3 hQ1_hat hQ2_hat).loadingA2
      n ω = A2 n := by
  rw [MatrixFactorModelSeq.loadingA2_def]; exact (hM1.mode2.hA_eq n).symm

/-- Bridge from identifiability on `A1ᵀ * A1` and `A2ᵀ * A2` to `HasMatrixIC`. -/
theorem HasMatrixIC.of_causal_assumption {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) {M₄ : ℝ} {d1 d2 T : ℕ → ℕ}
    {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ} {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ} (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E) (hQ1_hat : ∀ n ω, (Q1_hat n ω)ᵀ * Q1_hat n ω = 1)
    (hQ2_hat : ∀ n ω, (Q2_hat n ω)ᵀ * Q2_hat n ω = 1)
    (hIC : ∀ n, HoldsIdentifiabilityCondition r1 (d1 n) r2 (d2 n)
      ((A1 n)ᵀ * A1 n) ((A2 n)ᵀ * A2 n)) :
    HasMatrixIC
      (MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top hM1 hz hf hM3 hQ1_hat hQ2_hat) := by
  intro n
  have h1 : Matrix.diagonal ((MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top
      hM1 hz hf hM3 hQ1_hat hQ2_hat).dDiag1 n) = (A1 n)ᵀ * A1 n := by
    rw [hM1.mode1.transpose_mul_self n]; rfl
  have h2 : Matrix.diagonal ((MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top
      hM1 hz hf hM3 hQ1_hat hQ2_hat).dDiag2 n) = (A2 n)ᵀ * A2 n := by
    rw [hM1.mode2.transpose_mul_self n]; rfl
  change HoldsIdentifiabilityCondition r1 (d1 n) r2 (d2 n) _ _; rw [h1, h2]; exact hIC n

/-- Bridge from literal `MatrixAssumptionM4` to `HasMatrixM4`. -/
theorem HasMatrixM4.of_causal_assumption {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) {M₄ : ℝ} {d1 d2 T : ℕ → ℕ}
    {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ} {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ} (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E)
    (hM4 : MatrixAssumptionM4 μ hr1 hr2 d1 d2 α1 α2 Q1 Q1_hat Q2 Q2_hat) :
    HasMatrixM4 (MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top hM1 hz hf hM3
      hM4.mode1.hQ_hat_ortho hM4.mode2.hQ_hat_ortho) :=
  ⟨hM4.mode1.hQ_hat_rate, hM4.mode2.hQ_hat_rate⟩

/-- Bridge from literal `MatrixAssumptionM5` to `HasMatrixM5`. -/
theorem HasMatrixM5.of_causal_assumption {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) {M₄ : ℝ} {d1 d2 T : ℕ → ℕ}
    {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ} {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ} (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E) (hQ1_hat : ∀ n ω, (Q1_hat n ω)ᵀ * Q1_hat n ω = 1)
    (hQ2_hat : ∀ n ω, (Q2_hat n ω)ᵀ * Q2_hat n ω = 1)
    (hM5 : MatrixAssumptionM5 hr1 hr2 d1 d2 T α1 α2) :
    HasMatrixM5
      (MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top hM1 hz hf hM3 hQ1_hat hQ2_hat) :=
  ⟨hM5.hα1_half, hM5.hα2_half, hM5.hα1_ge_half, hM5.hα2_ge_half,
    hM5.hrate1, hM5.hrate2, hM5.hcross1, hM5.hcross2⟩

/-- Bridge from square-summable autocovariances to `HasMatrixFactorSqRate`. -/
theorem HasMatrixFactorSqRate.of_causal_summable_sq_autocov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) {M₄ : ℝ}
    {d1 d2 T : ℕ → ℕ} {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ}
    {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    {a : ℕ → ℝ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ} (hT_pos : ∀ n, 0 < T n)
    (hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n)) (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n))
    (hγ_sum : Summable (fun h ↦ (linearFilterAutocov a h) ^ 2))
    (hM3 : MatrixAssumptionM3 μ d1 d2 T E) (hQ1_hat : ∀ n ω, (Q1_hat n ω)ᵀ * Q1_hat n ω = 1)
    (hQ2_hat : ∀ n ω, (Q2_hat n ω)ᵀ * Q2_hat n ω = 1) :
    HasMatrixFactorSqRate
      (MatrixFactorModelSeq.ofCausal hr1 hr2 hT_pos hT_top hM1 hz hf hM3 hQ1_hat hQ2_hat) :=
  fun j i ↦ isBigOInProb_causal_sample_sq_sub_one_of_summable_sq_autocov
    (a := fun _ ↦ a) hT_pos hz hf (fun _ ↦ hγ_sum) (fun _ ↦ le_rfl) (j, i)

/-! ### Section 2: Trace and Diagonal Decomposition Bounds (Mode 1) -/

section TraceAndDiagonal

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem IsBigOInProb.sqrt_abs {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r) :
    IsBigOInProb μ (fun n ω ↦ Real.sqrt |X n ω|) (fun n ↦ Real.sqrt |r n|) := by
  rw [isBigOInProb_iff]; intro ε hε
  obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp hX ε hε
  refine ⟨Real.sqrt M + 1, by positivity, hMe.mono fun n hn ↦ (measureReal_mono fun ω hω ↦ ?_).trans
    hn⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hω
  by_contra! hle
  have hsq : Real.sqrt |X n ω| ≤ Real.sqrt M * Real.sqrt |r n| :=
    (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul hM.le _)
  linarith [mul_le_mul_of_nonneg_right (show Real.sqrt M ≤ Real.sqrt M + 1 by linarith)
    (Real.sqrt_nonneg |r n|)]

private theorem IsBigOInProb.mono_rate_nonneg {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsBigOInProb μ X r)
    (hrs : ∀ᶠ n in Filter.atTop, 0 ≤ r n ∧ r n ≤ s n) : IsBigOInProb μ X s :=
  hX.mono_rate zero_le_one (hrs.mono fun _ ⟨h0, hle⟩ ↦ by
    rw [one_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]; exact hle)

private theorem IsLittleOInProb.mono_rate_nonneg {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsLittleOInProb μ X r)
    (hrs : ∀ᶠ n in Filter.atTop, 0 ≤ r n ∧ r n ≤ s n) : IsLittleOInProb μ X s :=
  hX.mono_rate zero_le_one (hrs.mono fun _ ⟨h0, hle⟩ ↦ by
    rw [one_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]; exact hle)

private theorem IsBigOInProb.mono_abs_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r)
    (hle : ∀ n ω, |Y n ω| ≤ X n ω) : IsBigOInProb μ Y r :=
  hX.mono_bound (Eventually.of_forall fun n ω ↦ (hle n ω).trans (le_abs_self _))

private theorem IsBigOInProb.eq_of {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r)
    (heq : ∀ n ω, Y n ω = X n ω) : IsBigOInProb μ Y r :=
  hX.mono_bound (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg (fun x : ℝ ↦ |x|) (heq n ω)))

private theorem IsLittleOInProb.eq_of {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsLittleOInProb μ X r)
    (heq : ∀ n ω, Y n ω = X n ω) : IsLittleOInProb μ Y r :=
  hX.mono_bound (Eventually.of_forall fun n ω ↦ le_of_eq (congrArg (fun x : ℝ ↦ |x|) (heq n ω)))

private theorem hd1_pos {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) :
    (0 : ℝ) < (M.d1 n : ℝ) := by exact_mod_cast zero_lt_one.trans (M.hd1_gt_one n)

private theorem hd2_pos {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) :
    (0 : ℝ) < (M.d2 n : ℝ) := by exact_mod_cast zero_lt_one.trans (M.hd2_gt_one n)

private noncomputable def mFD2F {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) : Matrix (Fin r1) (Fin r1) ℝ :=
  (1 / (M.T n : ℝ)) • ∑ t : Fin (M.T n),
    M.F n ω t * Matrix.diagonal (M.dDiag2 n) * (M.F n ω t)ᵀ

private noncomputable def mEEt {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) :
    Matrix (Fin (M.d1 n)) (Fin (M.d1 n)) ℝ :=
  (1 / (M.T n : ℝ)) • ∑ t : Fin (M.T n), M.E n ω t * (M.E n ω t)ᵀ

private noncomputable def mCross {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) :
    Matrix (Fin r1) (Fin (M.d1 n)) ℝ :=
  (1 / (M.T n : ℝ)) • ∑ t : Fin (M.T n),
    M.F n ω t * diagSqrt (M.dDiag2 n) * (M.Q2 n ω)ᵀ * (M.E n ω t)ᵀ

private noncomputable def mS12_21 {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) : Matrix (Fin r1) (Fin r1) ℝ :=
  matrixS12_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.Q2 n ω) (M.dDiag1 n) (M.dDiag2 n)
      (M.F n ω) (M.E n ω) +
    matrixS21_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.Q2 n ω) (M.dDiag1 n) (M.dDiag2 n)
      (M.F n ω) (M.E n ω)

private noncomputable def mS22 {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) : Matrix (Fin r1) (Fin r1) ℝ :=
  matrixS22_mode1 (M.Q1_hat n ω) (M.E n ω)

private noncomputable def mAlign23 {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) : Matrix (Fin r1) (Fin r1) ℝ :=
  matrixS11_2_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
    matrixS11_3_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)

private noncomputable def mAlign4 {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) : Matrix (Fin r1) (Fin r1) ℝ :=
  matrixS11_4_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)

private theorem d1_rpow_div_g1_le {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (c : ℝ) (n : ℕ) :
    (M.d1 n : ℝ) ^ c / M.g1 n ≤
      (M.C1_const M.i1_max)⁻¹ * (M.d1 n : ℝ) ^ (c - M.α1 M.i1_max) := by
  have h1 := hd1_pos M n; have hC1 := M.hC1_pos M.i1_max
  have hC_le : M.C1_const M.i1_max * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) ≤ M.g1 n := by
    have h := M.swap.C2_max_pow_le_g2 n; rwa [MatrixFactorModelSeq.swap_g2] at h
  have hpow : (M.d1 n : ℝ) ^ c =
      (M.d1 n : ℝ) ^ (c - M.α1 M.i1_max) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) := by
    rw [← Real.rpow_add h1, sub_add_cancel]
  rw [div_le_iff₀ (M.g1_pos n)]
  calc (M.d1 n : ℝ) ^ c
      = (M.C1_const M.i1_max)⁻¹ * (M.d1 n : ℝ) ^ (c - M.α1 M.i1_max) *
          (M.C1_const M.i1_max * (M.d1 n : ℝ) ^ (M.α1 M.i1_max)) := by
        rw [hpow]; field_simp [hC1.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hC_le (by positivity)

private theorem abs_diagWeight_mul_le {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (j : Fin r1) (i : Fin r2) (x : ℝ) :
    |(M.dDiag1 n j / M.g1 n) * (M.dDiag2 n i / M.g2 n) * x| ≤ |x| := by
  have h1 := div_nonneg (M.dDiag1_nonneg n j) (M.g1_pos n).le
  have h2 := div_nonneg (M.dDiag2_nonneg n i) (M.g2_pos n).le
  have h1le : M.dDiag1 n j / M.g1 n ≤ 1 := by
    rw [div_le_one (M.g1_pos n), M.g1_def]
    exact Finset.single_le_sum (fun k _ ↦ M.dDiag1_nonneg n k) (Finset.mem_univ j)
  have h2le : M.dDiag2 n i / M.g2 n ≤ 1 := by
    rw [div_le_one (M.g2_pos n), M.g2_def]
    exact Finset.single_le_sum (fun k _ ↦ M.dDiag2_nonneg n k) (Finset.mem_univ i)
  rw [abs_mul, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_mul h1le h2le h2 zero_le_one).trans_eq (one_mul 1))

private theorem abs_dDiag2_div_g2_mul_le {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (i : Fin r2) (x : ℝ) :
    |(M.dDiag2 n i / M.g2 n) * x| ≤ |x| := by
  have h2le : M.dDiag2 n i / M.g2 n ≤ 1 := by
    rw [div_le_one (M.g2_pos n), M.g2_def]
    exact Finset.single_le_sum (fun k _ ↦ M.dDiag2_nonneg n k) (Finset.mem_univ i)
  rw [abs_mul, abs_of_nonneg (div_nonneg (M.dDiag2_nonneg n i) (M.g2_pos n).le)]
  exact mul_le_of_le_one_left (abs_nonneg _) h2le

private theorem sharpRateC1_cross_le {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ) (α1 : Fin r1 → ℝ)
    (α2 : Fin r2 → ℝ) (i2_max : Fin r2) (j : Fin r1) (n : ℕ) :
    (d1 n : ℝ) ^ (-α1 j / 2) * ((d2 n : ℝ) ^ ((1 - α2 i2_max) / 2) *
        Real.sqrt (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ)))) ≤
      matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n := by
  rw [matrixSharpRateC1_def, ← mul_assoc]; exact le_add_of_nonneg_right (by positivity)

private theorem sharpRateC1_noise_le {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ) (α1 : Fin r1 → ℝ)
    (α2 : Fin r2 → ℝ) (i2_max : Fin r2) (j : Fin r1) (n : ℕ) :
    (d1 n : ℝ) ^ (-α1 j) * ((d2 n : ℝ) ^ (1 - α2 i2_max) *
        (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ)))) ≤
      matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n := by
  rw [matrixSharpRateC1_def, ← mul_assoc]; exact le_add_of_nonneg_left (by positivity)

private theorem matrix_dDiag1_opNorm_le {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) :
    ‖Matrix.diagonal (M.dDiag1 n)‖ ≤
        (∑ j : Fin r1, M.C1_const j) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) ∧
      ‖diagSqrt (M.dDiag1 n)‖ ≤
        Real.sqrt (∑ j : Fin r1, M.C1_const j) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2) := by
  let C_sum : ℝ := ∑ j : Fin r1, M.C1_const j
  have hC_nn : 0 ≤ C_sum := Finset.sum_nonneg fun j _ ↦ (M.hC1_pos j).le
  have hd1 : (1 : ℝ) ≤ (M.d1 n : ℝ) := by exact_mod_cast (M.hd1_gt_one n).le
  have h_entry (j : Fin r1) : M.dDiag1 n j ≤ C_sum * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) := by
    rw [MatrixFactorModelSeq.dDiag1_def]
    exact mul_le_mul (Finset.single_le_sum (fun k _ ↦ (M.hC1_pos k).le) (Finset.mem_univ j))
      (Real.rpow_le_rpow_of_exponent_le hd1 (M.hα1_max j))
      (Real.rpow_nonneg (hd1_pos M n).le _) hC_nn
  refine ⟨l2_opNorm_diagonal_le (by positivity) (M.dDiag1_nonneg n) h_entry, ?_⟩
  have hsqrt := l2_opNorm_diagSqrt_le (by positivity) (M.dDiag1_nonneg n) h_entry
  rwa [Real.sqrt_mul hC_nn, Real.sqrt_eq_rpow ((M.d1 n : ℝ) ^ (M.α1 M.i1_max)),
    ← Real.rpow_mul (hd1_pos M n).le, ← div_eq_mul_one_div] at hsqrt

private theorem matrix_FD2F_div_g2_isBigO {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsBigOInProb μ (fun n ω ↦ ‖mFD2F M n ω‖ / M.g2 n) (fun _ ↦ 1) := by
  refine (M.hFD2F_opNorm.div_seq M.g2
      (Eventually.of_forall fun n ↦ (M.g2_pos n).ne')).mono_rate
    (inv_nonneg.mpr (M.hC2_pos M.i2_max).le) (Eventually.of_forall fun n ↦ ?_)
  have h2 := hd2_pos M n; have hC2 := M.hC2_pos M.i2_max
  rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg h2.le _) (M.g2_pos n).le), abs_one, mul_one,
    div_le_iff₀ (M.g2_pos n)]
  calc (M.d2 n : ℝ) ^ (M.α2 M.i2_max)
      = (M.C2_const M.i2_max)⁻¹ * (M.C2_const M.i2_max * (M.d2 n : ℝ) ^ (M.α2 M.i2_max)) := by
        field_simp [hC2.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (M.C2_max_pow_le_g2 n) (inv_nonneg.mpr hC2.le)

private theorem matrix_E1_norm_div_g2_isBigO {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsBigOInProb μ (fun n ω ↦ ‖mEEt M n ω‖ / M.g2 n)
      (fun n ↦ (M.d2 n : ℝ) ^ (1 - M.α2 M.i2_max) *
        (1 + (M.d1 n : ℝ) / ((M.d2 n : ℝ) * (M.T n : ℝ)))) := by
  have h_det : IsBigOInProb μ (fun n (_ : Ω) ↦ (M.d2 n : ℝ) / M.g2 n)
      (fun n ↦ (M.d2 n : ℝ) ^ (1 - M.α2 M.i2_max)) := by
    refine isBigOInProb_const μ (inv_nonneg.mpr (M.hC2_pos M.i2_max).le)
      (Eventually.of_forall fun n ↦ ?_)
    have h2 := hd2_pos M n; have hC2 := M.hC2_pos M.i2_max
    rw [abs_of_nonneg (div_nonneg h2.le (M.g2_pos n).le),
      abs_of_nonneg (Real.rpow_nonneg h2.le _), div_le_iff₀ (M.g2_pos n), Real.rpow_sub h2,
      Real.rpow_one]
    calc (M.d2 n : ℝ)
        = (M.C2_const M.i2_max)⁻¹ * ((M.d2 n : ℝ) / (M.d2 n : ℝ) ^ (M.α2 M.i2_max)) *
            (M.C2_const M.i2_max * (M.d2 n : ℝ) ^ (M.α2 M.i2_max)) := by
          field_simp [hC2.ne', (Real.rpow_pos_of_pos h2 _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.C2_max_pow_le_g2 n) (by positivity)
  refine (h_det.mul M.hE1_opNorm).eq_of fun n ω ↦ ?_
  have h2 := hd2_pos M n
  have hsmul : mEEt M n ω = (M.d2 n : ℝ) • ((1 / ((M.d2 n : ℝ) * (M.T n : ℝ))) •
      ∑ t : Fin (M.T n), M.E n ω t * (M.E n ω t)ᵀ) := by
    dsimp [mEEt]; rw [smul_smul]; congr 1; field_simp [h2.ne']
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos h2]; ring

private theorem matrix_cross_cov_norm_div_g2_isBigO {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsBigOInProb μ (fun n ω ↦ ‖mCross M n ω‖ / M.g2 n)
      (fun n ↦ (M.d2 n : ℝ) ^ ((1 - M.α2 M.i2_max) / 2) *
        Real.sqrt (1 + (M.d1 n : ℝ) / ((M.d2 n : ℝ) * (M.T n : ℝ)))) := by
  have hF_sqrt : IsBigOInProb μ (fun n ω ↦ Real.sqrt (‖mFD2F M n ω‖ / M.g2 n)) (fun _ ↦ 1) := by
    refine ((matrix_FD2F_div_g2_isBigO M).sqrt_abs.eq_of fun n ω ↦ ?_).mono_rate zero_le_one
      (Eventually.of_forall fun _ ↦ by simp)
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (M.g2_pos n).le)]
  have hE_sqrt : IsBigOInProb μ (fun n ω ↦ Real.sqrt (‖mEEt M n ω‖ / M.g2 n))
      (fun n ↦ (M.d2 n : ℝ) ^ ((1 - M.α2 M.i2_max) / 2) *
        Real.sqrt (1 + (M.d1 n : ℝ) / ((M.d2 n : ℝ) * (M.T n : ℝ)))) := by
    refine ((matrix_E1_norm_div_g2_isBigO M).sqrt_abs.eq_of fun n ω ↦ ?_).mono_rate zero_le_one ?_
    · rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (M.g2_pos n).le)]
    · refine Eventually.of_forall fun n ↦ le_of_eq ?_
      have hd2_nn : (0 : ℝ) ≤ (M.d2 n : ℝ) := Nat.cast_nonneg _
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity), one_mul,
        abs_of_nonneg (by positivity), Real.sqrt_mul (Real.rpow_nonneg hd2_nn _),
        Real.sqrt_eq_rpow ((M.d2 n : ℝ) ^ (1 - M.α2 M.i2_max)), ← Real.rpow_mul hd2_nn,
        ← div_eq_mul_one_div]
  refine ((hF_sqrt.mul hE_sqrt).mono_rate zero_le_one (Eventually.of_forall fun _ ↦ by
    rw [one_mul, one_mul])).mono_abs_le fun n ω ↦ ?_
  have hg2 := M.g2_pos n
  have hcs := matrix_cross_cov_opNorm_le (M.F n ω) (M.E n ω) (M.hT_pos n) (M.hQ2_orth n ω)
    (M.dDiag2_nonneg n)
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hg2.le)]
  calc ‖mCross M n ω‖ / M.g2 n
      ≤ (Real.sqrt ‖mFD2F M n ω‖ * Real.sqrt ‖mEEt M n ω‖) /
          (Real.sqrt (M.g2 n) * Real.sqrt (M.g2 n)) := by
        rw [Real.mul_self_sqrt hg2.le]; exact div_le_div_of_nonneg_right hcs hg2.le
    _ = _ := by rw [Real.sqrt_div (norm_nonneg _), Real.sqrt_div (norm_nonneg _)]; ring

private theorem matrix_alignment_opNorm_le {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) :
    ‖mAlign23 M n ω‖ + ‖mAlign4 M n ω‖ ≤
      4 * (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) *
        ‖mFD2F M n ω‖ * ‖M.Q1_hat n ω - M.Q1 n ω‖ := by
  have hC_nn : 0 ≤ ∑ k : Fin r1, M.C1_const k := Finset.sum_nonneg fun k _ ↦ (M.hC1_pos k).le
  have ⟨_, hQh2⟩ := l2_opNorm_of_orthonormalCols (M.hQ1_hat_orth n ω)
  have ⟨hQ1, _⟩ := l2_opNorm_of_orthonormalCols (M.hQ1_orth n ω)
  have hM_le : ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hQh2 hQ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hM_sub := l2_opNorm_sub_one_le (Q := M.Q1 n ω) (M.hQ1_hat_orth n ω)
  have hM_two : ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω - 1‖ ≤ 2 :=
    hM_sub.trans ((norm_sub_le _ _).trans (by linarith))
  have hS11_1 : ‖matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)‖ ≤
      (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) * ‖mFD2F M n ω‖ :=
    (matrixS11_1_mode1_opNorm_le (M.dDiag2 n) (M.F n ω) (M.dDiag1_nonneg n)).trans
      (mul_le_mul_of_nonneg_right (matrix_dDiag1_opNorm_le M n).1 (norm_nonneg _))
  have h23 : ‖mAlign23 M n ω‖ ≤
      2 * (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) * ‖mFD2F M n ω‖ *
        ‖M.Q1_hat n ω - M.Q1 n ω‖ := by
    calc ‖mAlign23 M n ω‖
        ≤ 2 * ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω‖ *
            ‖matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)‖ *
            ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω - 1‖ :=
          matrixS11_2_add_matrixS11_3_mode1_opNorm_le _ _ _ _ _
      _ ≤ 2 * 1 * ((∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) *
            ‖mFD2F M n ω‖) * ‖M.Q1_hat n ω - M.Q1 n ω‖ := by gcongr
      _ = _ := by ring
  have h4 : ‖mAlign4 M n ω‖ ≤
      2 * (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) * ‖mFD2F M n ω‖ *
        ‖M.Q1_hat n ω - M.Q1 n ω‖ := by
    calc ‖mAlign4 M n ω‖
        ≤ ‖matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)‖ *
            ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω - 1‖ ^ 2 := matrixS11_4_mode1_opNorm_le _ _ _ _ _
      _ ≤ ((∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) * ‖mFD2F M n ω‖) *
            (2 * ‖M.Q1_hat n ω - M.Q1 n ω‖) := by
          refine mul_le_mul hS11_1 ?_ (sq_nonneg _) (by positivity)
          rw [sq]; exact mul_le_mul hM_two hM_sub (norm_nonneg _) zero_le_two
      _ = _ := by ring
  linarith

/-- Exact convex-combination identity for the trace fluctuation of $\mathbf{S}_{11,1}^{(1)}$. -/
theorem MatrixFactorModelSeq.projS1_trace_diag_sub_eq {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) :
    (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace / (M.g1 n * M.g2 n) - 1 =
      ∑ j : Fin r1, ∑ i : Fin r2, (M.dDiag1 n j / M.g1 n) * (M.dDiag2 n i / M.g2 n) *
        (((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) - 1) := by
  have htr : (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace =
      ∑ j : Fin r1, M.dDiag1 n j * ∑ i : Fin r2, M.dDiag2 n i *
        ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matrixS11_1_mode1_diag (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j (M.dDiag1_nonneg n j)]
    congr 1; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
  have hsum1 : ∑ j : Fin r1, M.dDiag1 n j / M.g1 n = 1 := by
    rw [← Finset.sum_div, ← M.g1_def, div_self (M.g1_pos n).ne']
  have hsum2 : ∑ i : Fin r2, M.dDiag2 n i / M.g2 n = 1 := by
    rw [← Finset.sum_div, ← M.g2_def, div_self (M.g2_pos n).ne']
  have hfirst : (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace /
        (M.g1 n * M.g2 n) =
      ∑ j : Fin r1, ∑ i : Fin r2, (M.dDiag1 n j / M.g1 n) * (M.dDiag2 n i / M.g2 n) *
        ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) := by
    rw [htr, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hone : (1 : ℝ) = ∑ j : Fin r1, ∑ i : Fin r2,
      (M.dDiag1 n j / M.g1 n) * (M.dDiag2 n i / M.g2 n) * 1 := by
    simp_rw [mul_one, ← Finset.mul_sum, hsum2, mul_one, hsum1]
  rw [hfirst]; conv_lhs => rhs; rw [hone]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

/-- Unconditional $o_{\mathbb{P}}(1)$ trace fluctuation of $\mathbf{S}_{11,1}^{(1)}$. -/
theorem isLittleOInProb_matrix_trace_diag {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsLittleOInProb μ
      (fun n ω ↦ (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace /
        (M.g1 n * M.g2 n) - 1) (fun _ ↦ 1) :=
  (isLittleOInProb_finset_sum (Finset.univ : Finset (Fin r1)) fun j _ ↦
    isLittleOInProb_finset_sum (Finset.univ : Finset (Fin r2)) fun i _ ↦
      (M.hF_sq_little j i).mono_bound (Eventually.of_forall fun n _ ↦
        abs_diagWeight_mul_le M n j i _)).eq_of fun n ω ↦ M.projS1_trace_diag_sub_eq n ω

/-- Under `HasMatrixFactorSqRate`, the trace fluctuation of $\mathbf{S}_{11,1}^{(1)}$ is
$O_{\mathbb{P}}(T_n^{-1/2})$. -/
theorem isBigOInProb_matrix_trace_diag_of_sq_rate {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (hF_rate : HasMatrixFactorSqRate M) :
    IsBigOInProb μ
      (fun n ω ↦ (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace /
        (M.g1 n * M.g2 n) - 1) (fun n ↦ (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) :=
  (isBigOInProb_finset_sum (Finset.univ : Finset (Fin r1)) fun j _ ↦
    isBigOInProb_finset_sum (Finset.univ : Finset (Fin r2)) fun i _ ↦
      (hF_rate j i).mono_bound (Eventually.of_forall fun n _ ↦
        abs_diagWeight_mul_le M n j i _)).eq_of fun n ω ↦ M.projS1_trace_diag_sub_eq n ω

private theorem projS1_diag_signal_sub_eq {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) (n : ℕ) (ω : Ω) :
    matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j /
        (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j =
      M.C1_const j * ∑ i : Fin r2, (M.dDiag2 n i / M.g2 n) *
        (((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) - 1) := by
  have hr_ne : (M.d1 n : ℝ) ^ (M.α1 j) ≠ 0 := (Real.rpow_pos_of_pos (hd1_pos M n) _).ne'
  have hg2_ne : M.g2 n ≠ 0 := (M.g2_pos n).ne'
  have hsum2 : ∑ i : Fin r2, M.dDiag2 n i / M.g2 n = 1 := by
    rw [← Finset.sum_div, ← M.g2_def, div_self hg2_ne]
  rw [matrixS11_1_mode1_diag (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j (M.dDiag1_nonneg n j),
    MatrixFactorModelSeq.dDiag1_def]
  have hinner : (1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), ∑ i : Fin r2,
        M.dDiag2 n i * (M.F n ω t j i) ^ 2 =
      ∑ i : Fin r2, M.dDiag2 n i *
        ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
  have hfirst : M.C1_const j * (M.d1 n : ℝ) ^ (M.α1 j) *
        (∑ i : Fin r2, M.dDiag2 n i *
          ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2)) /
        (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) =
      M.C1_const j * ∑ i : Fin r2, (M.dDiag2 n i / M.g2 n) *
        ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hr_ne, hg2_ne]
  rw [hinner, hfirst]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum2, mul_sub, mul_one]

/-- Unconditional $o_{\mathbb{P}}(1)$ diagonal signal fluctuation of $\mathbf{S}_{11,1}^{(1)}$. -/
theorem isLittleOInProb_matrix_entry_diag {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) :
    IsLittleOInProb μ
      (fun n ω ↦ matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j /
        (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j) (fun _ ↦ 1) :=
  ((isLittleOInProb_finset_sum (Finset.univ : Finset (Fin r2)) fun i _ ↦
    (M.hF_sq_little j i).mono_bound (Eventually.of_forall fun n _ ↦
      abs_dDiag2_div_g2_mul_le M n i _)).const_mul (M.C1_const j)).eq_of fun n ω ↦
    projS1_diag_signal_sub_eq M j n ω

/-- Under `HasMatrixFactorSqRate`, the diagonal signal fluctuation of $\mathbf{S}_{11,1}^{(1)}$
is $O_{\mathbb{P}}(T_n^{-1/2})$. -/
theorem isBigOInProb_matrix_entry_diag_of_sq_rate {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (hF_rate : HasMatrixFactorSqRate M)
    (j : Fin r1) :
    IsBigOInProb μ
      (fun n ω ↦ matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j /
        (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j)
      (fun n ↦ (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) :=
  ((isBigOInProb_finset_sum (Finset.univ : Finset (Fin r2)) fun i _ ↦
    (hF_rate j i).mono_bound (Eventually.of_forall fun n _ ↦
      abs_dDiag2_div_g2_mul_le M n i _)).const_mul (M.C1_const j)).eq_of fun n ω ↦
    projS1_diag_signal_sub_eq M j n ω

private theorem isBigOInProb_matrix_cross_trace {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsBigOInProb μ (fun n ω ↦ (mS12_21 M n ω).trace / (M.g1 n * M.g2 n))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n) := by
  let K : ℝ := 2 * (r1 : ℝ) * Real.sqrt (∑ k : Fin r1, M.C1_const k) / M.C1_const M.i1_max
  have hK_nn : 0 ≤ K := div_nonneg (by positivity) (M.hC1_pos M.i1_max).le
  have h_det := isBigOInProb_const μ hK_nn
    (c := fun n ↦ K * (M.d1 n : ℝ) ^ (-M.α1 M.i1_max / 2))
    (r := fun n ↦ (M.d1 n : ℝ) ^ (-M.α1 M.i1_max / 2))
    (Eventually.of_forall fun n ↦ le_of_eq (by rw [abs_mul, abs_of_nonneg hK_nn]))
  refine ((h_det.mul (matrix_cross_cov_norm_div_g2_isBigO M)).mono_rate_nonneg
    (Eventually.of_forall fun n ↦
      ⟨by positivity, sharpRateC1_cross_le _ _ _ _ _ _ _ _⟩)).mono_abs_le fun n ω ↦ ?_
  have hg1 := M.g1_pos n; have hg2 := M.g2_pos n
  have hQh1 := (l2_opNorm_of_orthonormalCols (M.hQ1_hat_orth n ω)).1
  have hQh2 := (l2_opNorm_of_orthonormalCols (M.hQ1_hat_orth n ω)).2
  have hQ1 := (l2_opNorm_of_orthonormalCols (M.hQ1_orth n ω)).1
  have hM_le : ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hQh2 hQ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h_op : ‖mS12_21 M n ω‖ ≤ 2 * ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω‖ *
      ‖diagSqrt (M.dDiag1 n)‖ * ‖mCross M n ω‖ * ‖M.Q1_hat n ω‖ :=
    matrixS12_add_matrixS21_mode1_opNorm_le _ _ _ _ _ _ _
  have h_d1 := (matrix_dDiag1_opNorm_le M n).2
  have htr : |(mS12_21 M n ω).trace| ≤ (r1 : ℝ) * (2 * 1 *
      (Real.sqrt (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2)) *
      ‖mCross M n ω‖ * 1) :=
    (matrixEntry_and_trace_le_opNorm (mS12_21 M n ω) M.i1_max).2.trans
      (mul_le_mul_of_nonneg_left (h_op.trans (by gcongr)) (Nat.cast_nonneg _))
  have h_pow : (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2) / M.g1 n ≤
      (M.C1_const M.i1_max)⁻¹ * (M.d1 n : ℝ) ^ (-M.α1 M.i1_max / 2) := by
    simpa only [show M.α1 M.i1_max / 2 - M.α1 M.i1_max = -M.α1 M.i1_max / 2 by ring] using
      d1_rpow_div_g1_le M (M.α1 M.i1_max / 2) n
  rw [abs_div, abs_of_pos (mul_pos hg1 hg2)]
  calc |(mS12_21 M n ω).trace| / (M.g1 n * M.g2 n)
      ≤ ((r1 : ℝ) * (2 * 1 * (Real.sqrt (∑ k : Fin r1, M.C1_const k) *
          (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2)) * ‖mCross M n ω‖ * 1)) / (M.g1 n * M.g2 n) :=
        div_le_div_of_nonneg_right htr (mul_pos hg1 hg2).le
    _ = (2 * (r1 : ℝ) * Real.sqrt (∑ k : Fin r1, M.C1_const k)) *
          ((M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2) / M.g1 n) * (‖mCross M n ω‖ / M.g2 n) := by ring
    _ ≤ (2 * (r1 : ℝ) * Real.sqrt (∑ k : Fin r1, M.C1_const k)) *
          ((M.C1_const M.i1_max)⁻¹ * (M.d1 n : ℝ) ^ (-M.α1 M.i1_max / 2)) *
          (‖mCross M n ω‖ / M.g2 n) := by gcongr
    _ = _ := by dsimp [K]; ring

private theorem isBigOInProb_matrix_noise_trace {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsBigOInProb μ (fun n ω ↦ (mS22 M n ω).trace / (M.g1 n * M.g2 n))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n) := by
  let K2 : ℝ := (r1 : ℝ) / M.C1_const M.i1_max
  have hK2_nn : 0 ≤ K2 := div_nonneg (Nat.cast_nonneg _) (M.hC1_pos M.i1_max).le
  have h_det := isBigOInProb_const μ hK2_nn (c := fun n ↦ K2 * (M.d1 n : ℝ) ^ (-M.α1 M.i1_max))
    (r := fun n ↦ (M.d1 n : ℝ) ^ (-M.α1 M.i1_max))
    (Eventually.of_forall fun n ↦ le_of_eq (by rw [abs_mul, abs_of_nonneg hK2_nn]))
  refine ((h_det.mul (matrix_E1_norm_div_g2_isBigO M)).mono_rate_nonneg
    (Eventually.of_forall fun n ↦
      ⟨by positivity, sharpRateC1_noise_le _ _ _ _ _ _ _ _⟩)).mono_abs_le fun n ω ↦ ?_
  have hg1 := M.g1_pos n; have hg2 := M.g2_pos n
  have ⟨hQh1, _⟩ := l2_opNorm_of_orthonormalCols (M.hQ1_hat_orth n ω)
  have h_op : ‖mS22 M n ω‖ ≤ 1 ^ 2 * ‖mEEt M n ω‖ := by
    dsimp [mS22, mEEt]
    exact (matrixS22_mode1_opNorm_le _ _).trans (by gcongr)
  have htr : |(mS22 M n ω).trace| ≤ (r1 : ℝ) * (1 ^ 2 * ‖mEEt M n ω‖) :=
    (matrixEntry_and_trace_le_opNorm (mS22 M n ω) M.i1_max).2.trans
      (mul_le_mul_of_nonneg_left h_op (Nat.cast_nonneg _))
  have h_pow : 1 / M.g1 n ≤ (M.C1_const M.i1_max)⁻¹ * (M.d1 n : ℝ) ^ (-M.α1 M.i1_max) := by
    simpa only [Real.rpow_zero, zero_sub] using d1_rpow_div_g1_le M 0 n
  rw [abs_div, abs_of_pos (mul_pos hg1 hg2)]
  calc |(mS22 M n ω).trace| / (M.g1 n * M.g2 n)
      ≤ ((r1 : ℝ) * (1 ^ 2 * ‖mEEt M n ω‖)) / (M.g1 n * M.g2 n) :=
        div_le_div_of_nonneg_right htr (mul_pos hg1 hg2).le
    _ = (r1 : ℝ) * (1 / M.g1 n) * (‖mEEt M n ω‖ / M.g2 n) := by ring
    _ ≤ (r1 : ℝ) * ((M.C1_const M.i1_max)⁻¹ * (M.d1 n : ℝ) ^ (-M.α1 M.i1_max)) *
          (‖mEEt M n ω‖ / M.g2 n) := by gcongr
    _ = _ := by dsimp [K2]; ring

/-- Unconditional sharp trace bound on cross and noise terms
$(\mathbf{S}_{12}^{(1)} + \mathbf{S}_{21}^{(1)} + \mathbf{S}_{22}^{(1)})$. -/
theorem isBigOInProb_matrix_cross_and_noise_trace {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    IsBigOInProb μ
      (fun n ω ↦
        (matrixS12_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.Q2 n ω) (M.dDiag1 n) (M.dDiag2 n)
            (M.F n ω) (M.E n ω) +
          matrixS21_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.Q2 n ω) (M.dDiag1 n) (M.dDiag2 n)
            (M.F n ω) (M.E n ω) +
          matrixS22_mode1 (M.Q1_hat n ω) (M.E n ω)).trace / (M.g1 n * M.g2 n))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n) :=
  ((isBigOInProb_matrix_cross_trace M).add (isBigOInProb_matrix_noise_trace M)).eq_of fun n ω ↦ by
    dsimp [mS12_21, mS22]; rw [Matrix.trace_add, add_div]

private theorem isBigOInProb_matrix_cross_entry {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hM4 : HasMatrixM4 M) (j : Fin r1) :
    IsBigOInProb μ (fun n ω ↦ (mS12_21 M n ω) j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n) := by
  have h_a1 : IsBigOInProb μ (fun n (_ : Ω) ↦ Real.sqrt (M.dDiag1 n j) / (M.d1 n : ℝ) ^ (M.α1 j))
      (fun n ↦ (M.d1 n : ℝ) ^ (-M.α1 j / 2)) := by
    refine isBigOInProb_const μ (Real.sqrt_nonneg (M.C1_const j))
      (Eventually.of_forall fun n ↦ le_of_eq ?_)
    have h1 := hd1_pos M n
    rw [MatrixFactorModelSeq.dDiag1_def, Real.sqrt_mul (M.hC1_pos j).le,
      Real.sqrt_eq_rpow ((M.d1 n : ℝ) ^ (M.α1 j)), ← Real.rpow_mul h1.le, ← div_eq_mul_one_div,
      mul_div_assoc, ← Real.rpow_sub h1, show M.α1 j / 2 - M.α1 j = -M.α1 j / 2 by ring,
      abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg h1.le _)]
  have h_a2 : IsBigOInProb μ
      (fun n ω ↦ Real.sqrt (∑ k : Fin r1, M.C1_const k) *
        (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2 - M.α1 j) * ‖M.Q1_hat n ω - M.Q1 n ω‖)
      (fun n ↦ (M.d1 n : ℝ) ^ (-M.α1 j / 2)) := by
    have hC_nn : 0 ≤ Real.sqrt (∑ k : Fin r1, M.C1_const k) := Real.sqrt_nonneg _
    have h_det : IsBigOInProb μ
        (fun n (_ : Ω) ↦ Real.sqrt (∑ k : Fin r1, M.C1_const k) *
          (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2 - M.α1 j))
        (fun n ↦ (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2 - M.α1 j)) :=
      isBigOInProb_const μ hC_nn (Eventually.of_forall fun n ↦
        le_of_eq (by rw [abs_mul, abs_of_nonneg hC_nn]))
    refine (h_det.mul hM4.1.isBigOInProb).mono_rate zero_le_one (Eventually.of_forall fun n ↦ ?_)
    have hd1_ge : (1 : ℝ) ≤ (M.d1 n : ℝ) := by exact_mod_cast (M.hd1_gt_one n).le
    have h1 := hd1_pos M n
    rw [one_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1.le _),
      abs_of_nonneg (Real.rpow_nonneg h1.le _), abs_of_nonneg (Real.rpow_nonneg h1.le _),
      ← Real.rpow_add h1]
    exact Real.rpow_le_rpow_of_exponent_le hd1_ge (by linarith [M.hα1_min j, M.hα1_max j])
  have h_prod := (((h_a1.add h_a2).const_mul 2).mul
    (matrix_cross_cov_norm_div_g2_isBigO M)).mono_rate_nonneg (Eventually.of_forall fun n ↦
      ⟨by positivity, sharpRateC1_cross_le _ _ _ _ _ _ _ _⟩)
  refine h_prod.mono_abs_le fun n ω ↦ ?_
  have h1 := hd1_pos M n; have hr := Real.rpow_pos_of_pos h1 (M.α1 j); have hg2 := M.g2_pos n
  have hsharp := matrixS12_add_matrixS21_mode1_diag_sharp_le (Q1 := M.Q1 n ω) (M.Q2 n ω)
    (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) (M.E n ω) (M.hQ1_hat_orth n ω) j
  have h_div_d1 : (Real.sqrt (M.dDiag1 n j) +
        ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω - 1‖ * ‖diagSqrt (M.dDiag1 n)‖) /
        (M.d1 n : ℝ) ^ (M.α1 j) ≤
      Real.sqrt (M.dDiag1 n j) / (M.d1 n : ℝ) ^ (M.α1 j) +
        Real.sqrt (∑ k : Fin r1, M.C1_const k) *
          (M.d1 n : ℝ) ^ (M.α1 M.i1_max / 2 - M.α1 j) * ‖M.Q1_hat n ω - M.Q1 n ω‖ := by
    rw [add_div]; refine add_le_add le_rfl ?_
    have hprod_le := mul_le_mul (l2_opNorm_sub_one_le (Q := M.Q1 n ω) (M.hQ1_hat_orth n ω))
      (matrix_dDiag1_opNorm_le M n).2 (norm_nonneg _) (norm_nonneg _)
    exact (div_le_div_of_nonneg_right hprod_le hr.le).trans_eq (by rw [Real.rpow_sub h1]; ring)
  rw [abs_div, abs_of_pos (mul_pos hg2 hr)]
  calc |(mS12_21 M n ω) j j| / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j))
      ≤ (2 * (Real.sqrt (M.dDiag1 n j) +
          ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω - 1‖ * ‖diagSqrt (M.dDiag1 n)‖) * ‖mCross M n ω‖) /
          (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) := div_le_div_of_nonneg_right hsharp (by positivity)
    _ = 2 * ((Real.sqrt (M.dDiag1 n j) +
          ‖(M.Q1_hat n ω)ᵀ * M.Q1 n ω - 1‖ * ‖diagSqrt (M.dDiag1 n)‖) /
          (M.d1 n : ℝ) ^ (M.α1 j)) * (‖mCross M n ω‖ / M.g2 n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_div_d1 zero_le_two)
        (div_nonneg (norm_nonneg _) hg2.le)

private theorem isBigOInProb_matrix_noise_entry {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) :
    IsBigOInProb μ (fun n ω ↦ (mS22 M n ω) j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n) := by
  have h_prod : IsBigOInProb μ
      (fun n ω ↦ (‖mEEt M n ω‖ / M.g2 n) / (M.d1 n : ℝ) ^ (M.α1 j))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n) := by
    refine ((matrix_E1_norm_div_g2_isBigO M).div_seq (fun n ↦ (M.d1 n : ℝ) ^ (M.α1 j))
        (Eventually.of_forall fun n ↦
          (Real.rpow_pos_of_pos (hd1_pos M n) (M.α1 j)).ne')).mono_rate
      zero_le_one (Eventually.of_forall fun n ↦ ?_)
    have h1 := hd1_pos M n
    rw [one_mul, abs_of_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg h1.le _)),
      abs_of_nonneg (matrixSharpRateC1_nonneg _ _ _ _ _ _ _ _), div_eq_mul_inv,
      ← Real.rpow_neg h1.le]
    exact (sharpRateC1_noise_le M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n).trans_eq' (by ring)
  refine h_prod.mono_abs_le fun n ω ↦ ?_
  have hr := Real.rpow_pos_of_pos (hd1_pos M n) (M.α1 j); have hg2 := M.g2_pos n
  have ⟨hQh1, _⟩ := l2_opNorm_of_orthonormalCols (M.hQ1_hat_orth n ω)
  have h_op : ‖mS22 M n ω‖ ≤ 1 ^ 2 * ‖mEEt M n ω‖ := by
    dsimp [mS22, mEEt]
    exact (matrixS22_mode1_opNorm_le _ _).trans (by gcongr)
  rw [abs_div, abs_of_pos (mul_pos hg2 hr), div_div]
  exact div_le_div_of_nonneg_right
    ((matrixEntry_and_trace_le_opNorm (mS22 M n ω) j).1.trans (h_op.trans_eq (by ring)))
    (by positivity)

/-- Sharp diagonal cross-and-noise bound under `HasMatrixM4` at coordinate `j`. -/
theorem isBigOInProb_matrix_cross_and_noise_entry {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (hM4 : HasMatrixM4 M) (j : Fin r1) :
    IsBigOInProb μ
      (fun n ω ↦
        ((matrixS12_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.Q2 n ω) (M.dDiag1 n) (M.dDiag2 n)
            (M.F n ω) (M.E n ω) +
          matrixS21_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.Q2 n ω) (M.dDiag1 n) (M.dDiag2 n)
            (M.F n ω) (M.E n ω)) j j +
          matrixS22_mode1 (M.Q1_hat n ω) (M.E n ω) j j) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)))
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n) :=
  ((isBigOInProb_matrix_cross_entry M hM4 j).add (isBigOInProb_matrix_noise_entry M j)).eq_of
    fun n ω ↦ by dsimp [mS12_21, mS22]; exact add_div _ _ _

/-- Under `HasMatrixM4`, the trace subspace alignment error is quadratic:
$o_{\mathbb{P}}(d_{1,n}^{2(\alpha_{1,r_1} - \alpha_{1,1})})$. -/
theorem isLittleOInProb_matrix_alignment_trace {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (hM4 : HasMatrixM4 M) :
    IsLittleOInProb μ
      (fun n ω ↦
        (matrixS11_2_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
          matrixS11_3_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
          matrixS11_4_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace /
          (M.g1 n * M.g2 n))
      (fun n ↦ (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max))) := by
  let K : ℝ := 2 * (r1 : ℝ) * (∑ k : Fin r1, M.C1_const k) / M.C1_const M.i1_max
  have hC_sum : 0 ≤ ∑ k : Fin r1, M.C1_const k := Finset.sum_nonneg fun k _ ↦ (M.hC1_pos k).le
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (by positivity) hC_sum) (M.hC1_pos M.i1_max).le
  have hM4_sq : IsLittleOInProb μ (fun n ω ↦ ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2)
      (fun n ↦ (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max))) := by
    refine ((hM4.1.isBigOInProb.mul_isLittleOInProb hM4.1).eq_of fun n ω ↦
      sq _).mono_rate zero_le_one (Eventually.of_forall fun n ↦ le_of_eq ?_)
    have h1 := hd1_pos M n
    rw [one_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h1.le _)),
      abs_of_nonneg (Real.rpow_nonneg h1.le _), ← Real.rpow_add h1]
    ring_nf
  have h_prod : IsLittleOInProb μ
      (fun n ω ↦ K * (‖mFD2F M n ω‖ / M.g2 n * ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2))
      (fun n ↦ (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max))) := by
    simpa only [one_mul] using
      ((matrix_FD2F_div_g2_isBigO M).mul_isLittleOInProb hM4_sq).const_mul K
  refine h_prod.mono_bound (Eventually.of_forall fun n ω ↦ ?_)
  have hg1 := M.g1_pos n; have hg2 := M.g2_pos n
  have hS11_1 : ‖matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)‖ ≤
      (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) * ‖mFD2F M n ω‖ :=
    (matrixS11_1_mode1_opNorm_le (M.dDiag2 n) (M.F n ω) (M.dDiag1_nonneg n)).trans
      (mul_le_mul_of_nonneg_right (matrix_dDiag1_opNorm_le M n).1 (norm_nonneg _))
  have htr_le : |(matrixS11_2_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n)
        (M.F n ω) +
      matrixS11_3_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
      matrixS11_4_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace| ≤
      2 * (r1 : ℝ) * ((∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) *
        ‖mFD2F M n ω‖) * ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2 :=
    (trace_matrixS11_align_abs_le (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)
      (M.hQ1_hat_orth n ω) (M.hQ1_orth n ω)).trans (by gcongr)
  have h_pow : (M.d1 n : ℝ) ^ (M.α1 M.i1_max) / M.g1 n ≤ (M.C1_const M.i1_max)⁻¹ := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using d1_rpow_div_g1_le M (M.α1 M.i1_max) n
  rw [abs_div, abs_of_pos (mul_pos hg1 hg2)]
  refine (le_trans ?_ (le_abs_self _))
  calc |(matrixS11_2_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
          matrixS11_3_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
          matrixS11_4_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace| /
          (M.g1 n * M.g2 n)
      ≤ (2 * (r1 : ℝ) * ((∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) *
          ‖mFD2F M n ω‖) * ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2) / (M.g1 n * M.g2 n) :=
        div_le_div_of_nonneg_right htr_le (mul_pos hg1 hg2).le
    _ = 2 * (r1 : ℝ) * (∑ k : Fin r1, M.C1_const k) * ((M.d1 n : ℝ) ^ (M.α1 M.i1_max) / M.g1 n) *
          (‖mFD2F M n ω‖ / M.g2 n * ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2) := by ring
    _ ≤ 2 * (r1 : ℝ) * (∑ k : Fin r1, M.C1_const k) * (M.C1_const M.i1_max)⁻¹ *
          (‖mFD2F M n ω‖ / M.g2 n * ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pow (mul_nonneg (by positivity)
          hC_sum)) (mul_nonneg (div_nonneg (norm_nonneg _) hg2.le) (sq_nonneg _))
    _ = K * (‖mFD2F M n ω‖ / M.g2 n * ‖M.Q1_hat n ω - M.Q1 n ω‖ ^ 2) := by dsimp [K]; ring

/-- Under `HasMatrixM4`, the diagonal subspace alignment error at coordinate `j` is
$o_{\mathbb{P}}(d_{1,n}^{\alpha_{1,r_1} - \alpha_{1,j}})$. -/
theorem isLittleOInProb_matrix_alignment_entry {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) (hM4 : HasMatrixM4 M) (j : Fin r1) :
    IsLittleOInProb μ
      (fun n ω ↦
        ((matrixS11_2_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) +
          matrixS11_3_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)) j j +
          matrixS11_4_mode1 (M.Q1_hat n ω) (M.Q1 n ω) (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j) /
          (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)))
      (fun n ↦ (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j)) := by
  have h_scaled : IsLittleOInProb μ
      (fun n ω ↦ (M.d1 n : ℝ) ^ (M.α1 M.i1_max - M.α1 j) * ‖M.Q1_hat n ω - M.Q1 n ω‖)
      (fun n ↦ (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j)) := by
    rw [isLittleOInProb_iff]; intro δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((isLittleOInProb_iff _ _ _).mp hM4.1 δ hδ)
    have h1 := hd1_pos M n
    have h_rpow : (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j) =
        (M.d1 n : ℝ) ^ (M.α1 M.i1_max - M.α1 j) *
          (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 M.i1_max) := by rw [← Real.rpow_add h1]; ring_nf
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, h_rpow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _)]
      at hω ⊢
    exact lt_of_mul_lt_mul_left (a := (M.d1 n : ℝ) ^ (M.α1 M.i1_max - M.α1 j)) (by linarith)
      (Real.rpow_pos_of_pos h1 _).le
  have h_prod : IsLittleOInProb μ
      (fun n ω ↦ (4 * ∑ k : Fin r1, M.C1_const k) * (‖mFD2F M n ω‖ / M.g2 n *
        ((M.d1 n : ℝ) ^ (M.α1 M.i1_max - M.α1 j) * ‖M.Q1_hat n ω - M.Q1 n ω‖)))
      (fun n ↦ (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j)) := by
    simpa only [one_mul] using
      ((matrix_FD2F_div_g2_isBigO M).mul_isLittleOInProb h_scaled).const_mul
        (4 * ∑ k : Fin r1, M.C1_const k)
  refine h_prod.mono_bound (Eventually.of_forall fun n ω ↦ ?_)
  have h1 := hd1_pos M n; have hr := Real.rpow_pos_of_pos h1 (M.α1 j); have hg2 := M.g2_pos n
  have h_entry : |(mAlign23 M n ω) j j + (mAlign4 M n ω) j j| ≤
      ‖mAlign23 M n ω‖ + ‖mAlign4 M n ω‖ :=
    (abs_add_le _ _).trans (add_le_add (matrixEntry_and_trace_le_opNorm (mAlign23 M n ω) j).1
      (matrixEntry_and_trace_le_opNorm (mAlign4 M n ω) j).1)
  rw [abs_div, abs_of_pos (mul_pos hg2 hr)]
  refine (le_trans ?_ (le_abs_self _))
  calc |(mAlign23 M n ω) j j + (mAlign4 M n ω) j j| / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j))
      ≤ (4 * (∑ k : Fin r1, M.C1_const k) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) * ‖mFD2F M n ω‖ *
          ‖M.Q1_hat n ω - M.Q1 n ω‖) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) :=
        div_le_div_of_nonneg_right (h_entry.trans (matrix_alignment_opNorm_le M n ω))
          (mul_pos hg2 hr).le
    _ = (4 * ∑ k : Fin r1, M.C1_const k) * (‖mFD2F M n ω‖ / M.g2 n *
          (((M.d1 n : ℝ) ^ (M.α1 M.i1_max) / (M.d1 n : ℝ) ^ (M.α1 j)) *
            ‖M.Q1_hat n ω - M.Q1 n ω‖)) := by ring
    _ = _ := by rw [← Real.rpow_sub h1]

private theorem projS1_trace_sub_one_eq {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (n : ℕ) (ω : Ω) :
    (M.projS1 n ω).trace / (M.g1 n * M.g2 n) - 1 =
      ((matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace / (M.g1 n * M.g2 n) - 1) +
      ((mS12_21 M n ω + mS22 M n ω).trace / (M.g1 n * M.g2 n)) +
      (mAlign23 M n ω + mAlign4 M n ω).trace / (M.g1 n * M.g2 n) := by
  have htr := trace_matrixProjectedCov1_eq (M.hQ2_orth n ω) (M.dDiag2_nonneg n)
    (M.loadingA1_def n ω) (M.loadingA2_def n ω) (M.obsX_def n ω) (Q1_hat := M.Q1_hat n ω)
  rw [← M.projS1_def n ω] at htr; dsimp [mS12_21, mS22, mAlign23, mAlign4]
  rw [htr]; simp only [Matrix.trace_add]; ring

private theorem projS1_diag_sub_C_eq {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) (n : ℕ) (ω : Ω) :
    M.projS1 n ω j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j =
      (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j /
          (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j) +
      ((mS12_21 M n ω) j j + (mS22 M n ω) j j) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) +
      ((mAlign23 M n ω) j j + (mAlign4 M n ω) j j) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) := by
  have hdiag := matrixProjectedCov1_diag_eq (M.hQ2_orth n ω) (M.dDiag2_nonneg n)
    (M.loadingA1_def n ω) (M.loadingA2_def n ω) (M.obsX_def n ω) j (Q1_hat := M.Q1_hat n ω)
  rw [← M.projS1_def n ω] at hdiag; dsimp [mS12_21, mS22, mAlign23, mAlign4]
  rw [hdiag]; simp only [Matrix.add_apply]; ring

end TraceAndDiagonal

/-! ### Section 3: Lemma 1, Theorem 3 Part 1, and Theorem 3 Part 2 -/

section MainResults

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem swap_d1 {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.d1 = M.d2 := rfl

private theorem swap_d2 {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.d2 = M.d1 := rfl

private theorem swap_T {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.T = M.T := rfl

private theorem swap_α1 {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.α1 = M.α2 := rfl

private theorem swap_α2 {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.α2 = M.α1 := rfl

private theorem swap_i1_max {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.i1_max = M.i2_max := rfl

private theorem swap_i1_min {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.i1_min = M.i2_min := rfl

private theorem swap_i2_max {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.i2_max = M.i1_max := rfl

private theorem swap_i2_min {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) :
    M.swap.i2_min = M.i1_min := rfl

private theorem rpow_diff_le_one {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) (n : ℕ) :
    (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (M.hd1_gt_one n).le)
    (by linarith [M.hα1_min j])

private theorem rpow_two_diff_le_one {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) (n : ℕ) :
    (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 j)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (M.hd1_gt_one n).le)
    (by linarith [M.hα1_min j])

private theorem inv_sqrt_T_tendsto_zero {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hM5 : HasMatrixM5 M) :
    Filter.Tendsto (fun n ↦ (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (M.tendsto_dims_of_M5 hM5).2.2

private theorem matrix_trace_sub_one_decomp {μ : Measure Ω} [IsFiniteMeasure μ]
    {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2)
    (hF_rate : HasMatrixFactorSqRate M) (hM4 : HasMatrixM4 M) :
    ∃ U V : ℕ → Ω → ℝ,
      (∀ n ω, (M.projS1 n ω).trace / (M.g1 n * M.g2 n) - 1 = U n ω + V n ω) ∧
      IsBigOInProb μ U
        (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n +
          (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      IsLittleOInProb μ V (fun n ↦ (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max))) := by
  let u : ℕ → ℝ := fun n ↦
    matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n + (M.T n : ℝ) ^ (-(1 / 2 : ℝ))
  let U : ℕ → Ω → ℝ := fun n ω ↦
    ((matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace / (M.g1 n * M.g2 n) - 1) +
    (mS12_21 M n ω + mS22 M n ω).trace / (M.g1 n * M.g2 n)
  let V : ℕ → Ω → ℝ := fun n ω ↦ (mAlign23 M n ω + mAlign4 M n ω).trace / (M.g1 n * M.g2 n)
  have h1 : IsBigOInProb μ (fun n ω ↦
      (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω)).trace / (M.g1 n * M.g2 n) - 1)
      u :=
    (isBigOInProb_matrix_trace_diag_of_sq_rate M hF_rate).mono_rate_nonneg
      (Eventually.of_forall fun n ↦ ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        le_add_of_nonneg_left
          (matrixSharpRateC1_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n)⟩)
  have h2 : IsBigOInProb μ (fun n ω ↦ (mS12_21 M n ω + mS22 M n ω).trace / (M.g1 n * M.g2 n))
      u :=
    (isBigOInProb_matrix_cross_and_noise_trace M).mono_rate_nonneg
      (Eventually.of_forall fun n ↦
        ⟨matrixSharpRateC1_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n,
          le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩)
  exact ⟨U, V, fun n ω ↦ projS1_trace_sub_one_eq M n ω, h1.add h2,
    isLittleOInProb_matrix_alignment_trace M hM4⟩

/-- **Lemma 1 (trace ratio consistency)**: under `(M1)`--`(M5)`,
$\mathrm{tr}(\hat{\mathbf{S}}_k) / (g_1 g_2) - 1 = o_{\mathbb{P}}(1)$ for $k = 1, 2$. -/
theorem lem_trace_ratio_consistency {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M) :
    IsLittleOInProb μ (fun n ω ↦ (M.projS1 n ω).trace / (M.g1 n * M.g2 n) - 1) (fun _ ↦ 1) ∧
      IsLittleOInProb μ (fun n ω ↦ (M.projS2 n ω).trace / (M.g1 n * M.g2 n) - 1) (fun _ ↦ 1) := by
  have mode1 : ∀ {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2),
      HasMatrixM4 M → HasMatrixM5 M →
      IsLittleOInProb μ (fun n ω ↦ (M.projS1 n ω).trace / (M.g1 n * M.g2 n) - 1) (fun _ ↦ 1) := by
    intro r1 r2 M hM4 hM5
    have h_cross := (isBigOInProb_matrix_cross_and_noise_trace M).isLittleOInProb_of_tendsto_zero
      (M.sharpRateC1_tendsto_zero hM5 M.i1_max)
    have h_align := (isLittleOInProb_matrix_alignment_trace M hM4).mono_rate_nonneg
      (Eventually.of_forall fun n ↦
        ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, rpow_two_diff_le_one M M.i1_max n⟩)
    exact (((isLittleOInProb_matrix_trace_diag M).add h_cross).add h_align).eq_of
      fun n ω ↦ projS1_trace_sub_one_eq M n ω
  refine ⟨mode1 M hM4 hM5, ?_⟩
  simpa only [MatrixFactorModelSeq.swap_projS1, MatrixFactorModelSeq.swap_g1,
    MatrixFactorModelSeq.swap_g2, mul_comm (M.g2 _) (M.g1 _)] using mode1 M.swap hM4.swap hM5.swap

/-- **Lemma 1 (scale-estimator ratio consistency)**: under `(M1)`--`(M5)` and `(IC)`,
$\hat{g}_k / g_k - 1 = o_{\mathbb{P}}(1)$ for $k = 1, 2$. -/
theorem lem_g_ratio_consistency {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M) :
    IsLittleOInProb μ (fun n ω ↦ M.g1Hat n ω / M.g1 n - 1) (fun _ ↦ 1) ∧
      IsLittleOInProb μ (fun n ω ↦ M.g2Hat n ω / M.g2 n - 1) (fun _ ↦ 1) := by
  have mode1 : ∀ {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2),
      HasMatrixIC M → HasMatrixM4 M → HasMatrixM5 M →
      IsLittleOInProb μ (fun n ω ↦ M.g1Hat n ω / M.g1 n - 1) (fun _ ↦ 1) := by
    intro r1 r2 M hIC hM4 hM5
    have ⟨hS1, hS2⟩ := lem_trace_ratio_consistency M hM4 hM5
    have ha : ∀ n, 0 < (r1 : ℝ) * (M.d1 n : ℝ) := fun n ↦
      mul_pos (Nat.cast_pos.mpr M.hr1_pos) (hd1_pos M n)
    have hb : ∀ n, 0 < (r2 : ℝ) * (M.d2 n : ℝ) := fun n ↦
      mul_pos (Nat.cast_pos.mpr M.hr2_pos) (hd2_pos M n)
    have hic : ∀ n, M.g1 n / ((r1 : ℝ) * (M.d1 n : ℝ)) = M.g2 n / ((r2 : ℝ) * (M.d2 n : ℝ)) :=
      fun n ↦ by simpa only [holdsIdentifiabilityCondition_iff, ← M.trace_diagonal_dDiag1 n,
        ← M.trace_diagonal_dDiag2 n] using hIC n
    simpa only [MatrixFactorModelSeq.g1Hat_def, matrixTraceEst1_def] using
      isLittleOInProb_sqrt_ratio_of_ic M.g1_pos M.g2_pos ha hb hic hS1 hS2
  refine ⟨mode1 M hIC hM4 hM5, ?_⟩
  simpa only [MatrixFactorModelSeq.swap_g1Hat, MatrixFactorModelSeq.swap_g1] using
    mode1 M.swap hIC.swap hM4.swap hM5.swap

/-- Sharp square-root decomposition of $\hat{g}_2 / g_2 - 1$ for Theorem 3 Part 2. -/
theorem lem_g2_ratio_decomposition {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hF_rate : HasMatrixFactorSqRate M)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M) :
    ∃ U V : ℕ → Ω → ℝ,
      (∀ n ω, M.g2Hat n ω / M.g2 n - 1 = U n ω + V n ω) ∧
      IsBigOInProb μ U (fun n ↦
        matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n +
        matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n +
        (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      IsLittleOInProb μ V (fun n ↦
        (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max)) +
        (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max))) := by
  obtain ⟨U1, V1, h_eq1, hU1, hV1⟩ := matrix_trace_sub_one_decomp M hF_rate hM4
  obtain ⟨U2, V2, h_eq2, hU2_raw, hV2_raw⟩ :=
    matrix_trace_sub_one_decomp M.swap hF_rate.swap hM4.swap
  have hU2 : IsBigOInProb μ U2 (fun n ↦
      matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n +
        (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [← matrixSharpRateC2_def, swap_d1, swap_d2, swap_T, swap_α1, swap_α2,
      swap_i1_max, swap_i2_max] using hU2_raw
  have hV2 : IsLittleOInProb μ V2
      (fun n ↦ (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max))) := by
    simpa only [swap_d1, swap_α1, swap_i1_min, swap_i1_max] using hV2_raw
  let u : ℕ → ℝ := fun n ↦
    matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n +
    matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n + (M.T n : ℝ) ^ (-(1 / 2 : ℝ))
  let v : ℕ → ℝ := fun n ↦
    (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max)) +
    (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max))
  have hU_avg : IsBigOInProb μ (fun n ω ↦ (U1 n ω + U2 n ω) / 2) u := by
    have h1 : IsBigOInProb μ U1 u := hU1.mono_rate_nonneg (Eventually.of_forall fun n ↦
      ⟨add_nonneg (matrixSharpRateC1_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        by
          dsimp [u]
          linarith [matrixSharpRateC2_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n]⟩)
    have h2 : IsBigOInProb μ U2 u := hU2.mono_rate_nonneg (Eventually.of_forall fun n ↦
      ⟨add_nonneg (matrixSharpRateC2_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        by
          dsimp [u]
          linarith [matrixSharpRateC1_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n]⟩)
    exact ((h1.add h2).const_mul (1 / 2 : ℝ)).eq_of fun n ω ↦ by ring
  have hV_avg : IsLittleOInProb μ (fun n ω ↦ (V1 n ω + V2 n ω) / 2) v := by
    have h1 : IsLittleOInProb μ V1 v := hV1.mono_rate_nonneg (Eventually.of_forall fun n ↦
      ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩)
    have h2 : IsLittleOInProb μ V2 v := hV2.mono_rate_nonneg (Eventually.of_forall fun n ↦
      ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩)
    exact ((h1.add h2).const_mul (1 / 2 : ℝ)).eq_of fun n ω ↦ by ring
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa only [u, add_zero] using ((M.sharpRateC1_tendsto_zero hM5 M.i1_max).add
      (M.sharpRateC2_tendsto_zero hM5 M.i2_max)).add (inv_sqrt_T_tendsto_zero M hM5)
  have hR_little : IsLittleOInProb μ
      (fun n ω ↦ (U1 n ω + U2 n ω) / 2 + (V1 n ω + V2 n ω) / 2) (fun _ ↦ 1) := by
    refine (hU_avg.isLittleOInProb_of_tendsto_zero hu_zero).add
      (hV_avg.mono_rate zero_le_two (Eventually.of_forall fun n ↦ ?_))
    rw [abs_one, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    have h1 := rpow_two_diff_le_one M M.i1_max n
    have h2 : (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max)) ≤ 1 :=
      rpow_two_diff_le_one M.swap M.i2_max n
    linarith
  obtain ⟨U', V', h_sqrt_eq, hU', hV'⟩ :=
    isBigOInProb_add_isLittleOInProb_sqrt_one_add hU_avg hV_avg hR_little
  let R_avg : ℕ → Ω → ℝ := fun n ω ↦ (U1 n ω + U2 n ω) / 2 + (V1 n ω + V2 n ω) / 2
  let U : ℕ → Ω → ℝ := fun n ω ↦
    if |R_avg n ω| ≤ 1 / 2 then U' n ω else M.g2Hat n ω / M.g2 n - 1
  let V : ℕ → Ω → ℝ := fun n ω ↦ if |R_avg n ω| ≤ 1 / 2 then V' n ω else 0
  have h_eq : ∀ n ω, M.g2Hat n ω / M.g2 n - 1 = U n ω + V n ω := by
    intro n ω; dsimp [U, V]
    by_cases hhalf : |R_avg n ω| ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hhalf h, ite_eq_left_iff.mpr fun h ↦ absurd hhalf h]
      have h1 := h_eq1 n ω; have h2 := h_eq2 n ω
      rw [M.swap_projS1, M.swap_g1, M.swap_g2] at h2
      have h1_plus : 1 + R_avg n ω =
          ((M.projS1 n ω).trace + (M.projS2 n ω).trace) / (2 * M.g1 n * M.g2 n) := by
        calc 1 + R_avg n ω = ((1 + (U1 n ω + V1 n ω)) + (1 + (U2 n ω + V2 n ω))) / 2 := by
              dsimp [R_avg]; ring
          _ = ((M.projS1 n ω).trace / (M.g1 n * M.g2 n) +
                (M.projS2 n ω).trace / (M.g2 n * M.g1 n)) / 2 := by rw [← h1, ← h2]; ring
          _ = _ := by field_simp [(M.g1_pos n).ne', (M.g2_pos n).ne']
      have hg_pos : 0 < 2 * M.g1 n * M.g2 n := mul_pos (mul_pos two_pos (M.g1_pos n)) (M.g2_pos n)
      have htr_pos : 0 < (M.projS1 n ω).trace + (M.projS2 n ω).trace :=
        (div_pos_iff_of_pos_right hg_pos).mp (h1_plus ▸ (by linarith [(abs_le.mp hhalf).1]))
      have htr_swap : 0 ≤ (M.swap.projS1 n ω).trace + (M.swap.projS2 n ω).trace := by
        rw [M.swap_projS1, M.swap_projS2]; linarith
      have hsq := matrixTraceEst1_div_sq_of_ic M.hr2_pos (zero_lt_one.trans (M.hd2_gt_one n))
        M.hr1_pos (zero_lt_one.trans (M.hd1_gt_one n))
        (by rw [M.swap.trace_diagonal_dDiag1 n]; exact M.swap.g1_pos n)
        (by rw [M.swap.trace_diagonal_dDiag2 n]; exact M.swap.g2_pos n) htr_swap (hIC.swap n)
      rw [M.swap.trace_diagonal_dDiag1 n, M.swap.trace_diagonal_dDiag2 n, M.swap_g1, M.swap_g2,
        M.swap_projS1, M.swap_projS2, ← matrixTraceEst2_eq_mode1_swap, ← M.g2Hat_def n ω] at hsq
      have hg2Hat_nn : 0 ≤ M.g2Hat n ω := by
        rw [M.g2Hat_def, matrixTraceEst2_def]; exact Real.sqrt_nonneg _
      have h_sqrt : M.g2Hat n ω / M.g2 n = Real.sqrt (1 + R_avg n ω) := by
        rw [← Real.sqrt_sq (div_nonneg hg2Hat_nn (M.g2_pos n).le), hsq, h1_plus]; congr 1; ring
      rw [h_sqrt, ← h_sqrt_eq n ω]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhalf,
        ite_eq_right_iff.mpr fun h ↦ absurd h hhalf, add_zero]
  refine ⟨U, V, h_eq, hU'.of_tendsto_measure_ne_zero ?_,
    hV'.mono_bound (Eventually.of_forall fun n ω ↦ by dsimp [V]; split_ifs <;> simp)⟩
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    ((isLittleOInProb_iff _ _ _).mp hR_little (1 / 2) (by norm_num))
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra! hle
  exact hω (by dsimp [U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h])

private theorem estAlpha1_sub_eq_of_rel_err {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (j : Fin r1) (n : ℕ) (ω : Ω) {R1 R2 : ℝ}
    (hR1 : |R1| ≤ 1 / 2) (hR2 : |R2| ≤ 1 / 2)
    (h1 : M.projS1 n ω j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) = M.C1_const j * (1 + R1))
    (h2 : M.g2Hat n ω / M.g2 n = 1 + R2) :
    M.estAlpha1 n ω j - M.α1 j =
      (Real.log (M.C1_const j) + Real.log (1 + R1) - Real.log (1 + R2)) /
        Real.log (M.d1 n : ℝ) := by
  have h1_pos := hd1_pos M n
  have hlogd : 0 < Real.log (M.d1 n : ℝ) := Real.log_pos (by exact_mod_cast M.hd1_gt_one n)
  have hg2 := M.g2_pos n; have hr := Real.rpow_pos_of_pos h1_pos (M.α1 j)
  have h1R1 : 0 < 1 + R1 := by linarith [(abs_le.mp hR1).1]
  have h1R2 : 0 < 1 + R2 := by linarith [(abs_le.mp hR2).1]
  have hS_eq : M.projS1 n ω j j = M.C1_const j * (1 + R1) * (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) :=
    (div_eq_iff (mul_ne_zero hg2.ne' hr.ne')).mp h1
  have hg_eq : M.g2Hat n ω = (1 + R2) * M.g2 n := (div_eq_iff hg2.ne').mp h2
  have hratio : M.projS1 n ω j j / M.g2Hat n ω =
      M.C1_const j * (M.d1 n : ℝ) ^ (M.α1 j) * ((1 + R1) / (1 + R2)) := by
    rw [hS_eq, hg_eq]; field_simp [hg2.ne', h1R2.ne']
  rw [MatrixFactorModelSeq.estAlpha1_def, matrixEstStrength1_def, matrixEstDiagEntry1_def,
    ← M.g2Hat_def n ω, hratio,
    Real.log_mul (mul_ne_zero (M.hC1_pos j).ne' hr.ne') (div_pos h1R1 h1R2).ne',
    Real.log_mul (M.hC1_pos j).ne' hr.ne', Real.log_rpow h1_pos, Real.log_div h1R1.ne' h1R2.ne']
  field_simp [hlogd.ne']; ring

/-- **Theorem 3 Part 1 (Mode 1 consistency)**: under `(M1)`--`(M5)` and `(IC)`, for every
unknown $C_{1,j} > 0$, $|\hat{\alpha}_{1,j} - \alpha_{1,j}| = O_{\mathbb{P}}(1 / \log d_{1,n})$. -/
theorem thm_matrix_consistency_mode1 {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M) (j : Fin r1) :
    IsBigOInProb μ (fun n ω ↦ |M.estAlpha1 n ω j - M.α1 j|)
      (fun n ↦ 1 / Real.log (M.d1 n : ℝ)) := by
  have h_diff_little : IsLittleOInProb μ
      (fun n ω ↦ M.projS1 n ω j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j)
      (fun _ ↦ 1) := by
    have h2 := (isBigOInProb_matrix_cross_and_noise_entry M hM4 j).isLittleOInProb_of_tendsto_zero
      (M.sharpRateC1_tendsto_zero hM5 j)
    have h3 := (isLittleOInProb_matrix_alignment_entry M hM4 j).mono_rate_nonneg
      (Eventually.of_forall fun n ↦
        ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, rpow_diff_le_one M j n⟩)
    exact (((isLittleOInProb_matrix_entry_diag M j).add h2).add h3).eq_of fun n ω ↦
      projS1_diag_sub_C_eq M j n ω
  let R1 : ℕ → Ω → ℝ := fun n ω ↦
    (M.projS1 n ω j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j) / M.C1_const j
  let R2 : ℕ → Ω → ℝ := fun n ω ↦ M.g2Hat n ω / M.g2 n - 1
  have hR1 : IsLittleOInProb μ R1 (fun _ ↦ 1) := by
    simpa only [R1, div_eq_inv_mul] using h_diff_little.const_mul (M.C1_const j)⁻¹
  have hR2 : IsLittleOInProb μ R2 (fun _ ↦ 1) := (lem_g_ratio_consistency M hIC hM4 hM5).2
  rw [isBigOInProb_iff]; intro ε hε
  have h_ev1 := ((isLittleOInProb_iff _ _ _).mp hR1 (1 / 2) (by norm_num)).eventually
    (ge_mem_nhds (half_pos hε))
  have h_ev2 := ((isLittleOInProb_iff _ _ _).mp hR2 (1 / 2) (by norm_num)).eventually
    (ge_mem_nhds (half_pos hε))
  let K : ℝ := |Real.log (M.C1_const j)| + 2
  refine ⟨K, by positivity, (h_ev1.and h_ev2).mono fun n ⟨hn1, hn2⟩ ↦ ?_⟩
  have hlogd : 0 < Real.log (M.d1 n : ℝ) := Real.log_pos (by exact_mod_cast M.hd1_gt_one n)
  have hsub : {ω | K * |1 / Real.log (M.d1 n : ℝ)| < |(|M.estAlpha1 n ω j - M.α1 j|)|} ⊆
      {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R1 n ω|} ∪ {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R2 n ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, abs_one, mul_one, abs_abs] at hω ⊢
    by_contra hnot; push Not at hnot
    have h1 : M.projS1 n ω j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) =
        M.C1_const j * (1 + R1 n ω) := by
      dsimp [R1]; have hC_ne : M.C1_const j ≠ 0 := (M.hC1_pos j).ne'; field_simp [hC_ne]; ring
    have h_est := estAlpha1_sub_eq_of_rel_err M j n ω hnot.1 hnot.2 h1 (by dsimp [R2]; ring)
    have h_log1 : |Real.log (1 + R1 n ω)| ≤ 1 :=
      (abs_log_one_add_le_two_mul_abs hnot.1).trans (by linarith)
    have h_log2 : |Real.log (1 + R2 n ω)| ≤ 1 :=
      (abs_log_one_add_le_two_mul_abs hnot.2).trans (by linarith)
    have h_abs : |M.estAlpha1 n ω j - M.α1 j| ≤ K * |1 / Real.log (M.d1 n : ℝ)| := by
      rw [h_est, abs_div, abs_of_pos hlogd, abs_of_pos (div_pos one_pos hlogd), mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hlogd.le
      have h12 : |Real.log (M.C1_const j) + Real.log (1 + R1 n ω) - Real.log (1 + R2 n ω)| ≤
          |Real.log (M.C1_const j)| + |Real.log (1 + R1 n ω)| + |Real.log (1 + R2 n ω)| := by
        refine (abs_sub_le _ 0 _).trans ?_
        rw [sub_zero, zero_sub, abs_neg]; exact add_le_add (abs_add_le _ _) le_rfl
      dsimp [K]; linarith
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hn1 hn2).trans_eq (add_halves ε))

/-- **Theorem 3 Part 1 (Mode 2 consistency)**: under `(M1)`--`(M5)` and `(IC)`, for every
unknown $C_{2,i} > 0$, $|\hat{\alpha}_{2,i} - \alpha_{2,i}| = O_{\mathbb{P}}(1 / \log d_{2,n})$. -/
theorem thm_matrix_consistency_mode2 {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M) (i : Fin r2) :
    IsBigOInProb μ (fun n ω ↦ |M.estAlpha2 n ω i - M.α2 i|)
      (fun n ↦ 1 / Real.log (M.d2 n : ℝ)) := by
  simpa only [MatrixFactorModelSeq.swap_estAlpha1, swap_α1, swap_d1] using
    thm_matrix_consistency_mode1 M.swap hIC.swap hM4.swap hM5.swap i

/-- **Theorem 3 Part 1 (combined consistency)** across both modes. -/
theorem thm_matrix_consistency {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M) :
    (∀ j : Fin r1, IsBigOInProb μ (fun n ω ↦ |M.estAlpha1 n ω j - M.α1 j|)
        (fun n ↦ 1 / Real.log (M.d1 n : ℝ))) ∧
      (∀ i : Fin r2, IsBigOInProb μ (fun n ω ↦ |M.estAlpha2 n ω i - M.α2 i|)
        (fun n ↦ 1 / Real.log (M.d2 n : ℝ))) :=
  ⟨thm_matrix_consistency_mode1 M hIC hM4 hM5, thm_matrix_consistency_mode2 M hIC hM4 hM5⟩

/-- **Theorem 3 Part 2 (sharp mode-1 improved rate)**: under `(M1)`--`(M5)`, `(IC)`,
$C_{1,j} = 1$, and `HasMatrixFactorSqRate`,
$\hat{\alpha}_{1,j} - \alpha_{1,j} = O_{\mathbb{P}}((\tilde{c}_{1,j}(n) + \tilde{c}_{2,1}(n) +
T_n^{-1/2}) / \log d_{1,n}) + o_{\mathbb{P}}((d_{1,n}^{\alpha_{1,r_1} - \alpha_{1,j}} +
d_{2,n}^{2(\alpha_{2,r_2} - \alpha_{2,1})}) / \log d_{1,n})$. -/
theorem thm_matrix_improved_rate_mode1 {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hF_rate : HasMatrixFactorSqRate M)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M)
    (j : Fin r1) (hC1 : M.C1_const j = 1) :
    ∃ U V : ℕ → Ω → ℝ,
      (∀ n ω, M.estAlpha1 n ω j - M.α1 j = U n ω + V n ω) ∧
      (∀ n ω, |M.estAlpha1 n ω j - M.α1 j| ≤ |U n ω| + |V n ω|) ∧
      IsBigOInProb μ U (fun n ↦
        (matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n +
          matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n +
          (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) / Real.log (M.d1 n : ℝ)) ∧
      IsLittleOInProb μ V (fun n ↦
        ((M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j) +
          (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max))) / Real.log (M.d1 n : ℝ)) := by
  let u : ℕ → ℝ := fun n ↦
    matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n +
    matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n + (M.T n : ℝ) ^ (-(1 / 2 : ℝ))
  let v : ℕ → ℝ := fun n ↦
    (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j) +
    (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max))
  let UA : ℕ → Ω → ℝ := fun n ω ↦
    (matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j /
        (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j) +
    ((mS12_21 M n ω) j j + (mS22 M n ω) j j) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j))
  let VA : ℕ → Ω → ℝ := fun n ω ↦
    ((mAlign23 M n ω) j j + (mAlign4 M n ω) j j) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j))
  have hUA : IsBigOInProb μ UA u := by
    have h1 : IsBigOInProb μ (fun n ω ↦
        matrixS11_1_mode1 (M.dDiag1 n) (M.dDiag2 n) (M.F n ω) j j /
          (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) - M.C1_const j) u :=
      (isBigOInProb_matrix_entry_diag_of_sq_rate M hF_rate j).mono_rate_nonneg
        (Eventually.of_forall fun n ↦ ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, by
          dsimp [u]; linarith [matrixSharpRateC1_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n,
            matrixSharpRateC2_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n]⟩)
    have h2 : IsBigOInProb μ (fun n ω ↦
        ((mS12_21 M n ω) j j + (mS22 M n ω) j j) / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j))) u :=
      (isBigOInProb_matrix_cross_and_noise_entry M hM4 j).mono_rate_nonneg
        (Eventually.of_forall fun n ↦
          ⟨matrixSharpRateC1_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n, by
            dsimp [u]
            linarith [matrixSharpRateC2_nonneg M.d1 M.d2 M.T M.α1 M.α2 M.i1_max M.i2_max n,
              Real.rpow_nonneg (Nat.cast_nonneg (M.T n)) (-(1 / 2 : ℝ))]⟩)
    exact h1.add h2
  have hVA : IsLittleOInProb μ VA v :=
    (isLittleOInProb_matrix_alignment_entry M hM4 j).mono_rate_nonneg (Eventually.of_forall fun n ↦
      ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩)
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa only [u, add_zero] using ((M.sharpRateC1_tendsto_zero hM5 j).add
      (M.sharpRateC2_tendsto_zero hM5 M.i2_max)).add (inv_sqrt_T_tendsto_zero M hM5)
  have hRA_little : IsLittleOInProb μ (fun n ω ↦ UA n ω + VA n ω) (fun _ ↦ 1) := by
    refine (hUA.isLittleOInProb_of_tendsto_zero hu_zero).add
      (hVA.mono_rate zero_le_two (Eventually.of_forall fun n ↦ ?_))
    rw [abs_one, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    have h1 := rpow_diff_le_one M j n
    have h2 : (M.d2 n : ℝ) ^ (2 * (M.α2 M.i2_min - M.α2 M.i2_max)) ≤ 1 :=
      rpow_two_diff_le_one M.swap M.i2_max n
    linarith
  obtain ⟨UA', VA', h_logA, hUA', hVA'⟩ :=
    isBigOInProb_add_isLittleOInProb_log_one_add M.hd1_gt_one hUA hVA hRA_little
  obtain ⟨UB, VB, h_eqB, hUB_raw, hVB_raw⟩ := lem_g2_ratio_decomposition M hF_rate hIC hM4 hM5
  have hUB : IsBigOInProb μ UB u := hUB_raw.mono_rate_nonneg (Eventually.of_forall fun n ↦
    ⟨add_nonneg (add_nonneg (matrixSharpRateC1_nonneg _ _ _ _ _ _ _ _)
        (matrixSharpRateC2_nonneg _ _ _ _ _ _ _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _), by
      have hmono := matrixSharpRateC1_strongest_le (d2 := M.d2) (T := M.T) (α2 := M.α2)
        (i2_max := M.i2_max) (M.hd1_gt_one n).le (M.hα1_max j)
      dsimp [u]; linarith⟩)
  have hVB : IsLittleOInProb μ VB v := hVB_raw.mono_rate_nonneg (Eventually.of_forall fun n ↦
    ⟨by positivity, by
      have hmono : (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max)) ≤
          (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 j) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (M.hd1_gt_one n).le)
          (by linarith [M.hα1_min M.i1_max, M.hα1_max j])
      dsimp [v]; linarith⟩)
  have hRB_little : IsLittleOInProb μ (fun n ω ↦ UB n ω + VB n ω) (fun _ ↦ 1) := by
    simpa only [← h_eqB] using (lem_g_ratio_consistency M hIC hM4 hM5).2
  obtain ⟨UB', VB', h_logB, hUB', hVB'⟩ :=
    isBigOInProb_add_isLittleOInProb_log_one_add M.hd1_gt_one hUB hVB hRB_little
  let U : ℕ → Ω → ℝ := fun n ω ↦
    if |UA n ω + VA n ω| ≤ 1 / 2 ∧ |UB n ω + VB n ω| ≤ 1 / 2 then UA' n ω - UB' n ω
    else M.estAlpha1 n ω j - M.α1 j
  let V : ℕ → Ω → ℝ := fun n ω ↦
    if |UA n ω + VA n ω| ≤ 1 / 2 ∧ |UB n ω + VB n ω| ≤ 1 / 2 then VA' n ω - VB' n ω else 0
  have h_eq : ∀ n ω, M.estAlpha1 n ω j - M.α1 j = U n ω + V n ω := by
    intro n ω; dsimp [U, V]
    by_cases hgood : |UA n ω + VA n ω| ≤ 1 / 2 ∧ |UB n ω + VB n ω| ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h, ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
      have h1 : M.projS1 n ω j j / (M.g2 n * (M.d1 n : ℝ) ^ (M.α1 j)) =
          M.C1_const j * (1 + (UA n ω + VA n ω)) := by
        have hsub := projS1_diag_sub_C_eq M j n ω; rw [hC1] at hsub ⊢; linarith
      have h_est := estAlpha1_sub_eq_of_rel_err M j n ω hgood.1 hgood.2 h1 (by linarith [h_eqB n ω])
      rw [hC1, Real.log_one, zero_add, sub_div, h_logA n ω, h_logB n ω] at h_est
      rw [h_est]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgood,
        ite_eq_right_iff.mpr fun h ↦ absurd h hgood, add_zero]
  refine ⟨U, V, h_eq, fun n ω ↦ by rw [h_eq n ω]; exact abs_add_le _ _,
    (hUA'.sub hUB').of_tendsto_measure_ne_zero ?_,
    (hVA'.sub hVB').mono_bound (Eventually.of_forall fun n ω ↦ by dsimp [V]; split_ifs <;> simp)⟩
  have hsum : Filter.Tendsto (fun n ↦ μ.real {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |UA n ω + VA n ω|} +
      μ.real {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |UB n ω + VB n ω|}) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using
      ((isLittleOInProb_iff _ _ _).mp hRA_little (1 / 2) (by norm_num)).add
        ((isLittleOInProb_iff _ _ _).mp hRB_little (1 / 2) (by norm_num))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | U n ω ≠ UA' n ω - UB' n ω} ⊆
      {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |UA n ω + VA n ω|} ∪
        {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |UB n ω + VB n ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, abs_one, mul_one] at hω ⊢
    by_contra hnot; push Not at hnot
    exact hω (by dsimp [U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h])
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Theorem 3 Part 2 (sharp mode-2 improved rate)**: mode-swap dual of
`thm_matrix_improved_rate_mode1`. -/
theorem thm_matrix_improved_rate_mode2 {μ : Measure Ω} [IsFiniteMeasure μ] {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hF_rate : HasMatrixFactorSqRate M)
    (hIC : HasMatrixIC M) (hM4 : HasMatrixM4 M) (hM5 : HasMatrixM5 M)
    (i : Fin r2) (hC2 : M.C2_const i = 1) :
    ∃ U V : ℕ → Ω → ℝ,
      (∀ n ω, M.estAlpha2 n ω i - M.α2 i = U n ω + V n ω) ∧
      (∀ n ω, |M.estAlpha2 n ω i - M.α2 i| ≤ |U n ω| + |V n ω|) ∧
      IsBigOInProb μ U (fun n ↦
        (matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max i n +
          matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max M.i1_max n +
          (M.T n : ℝ) ^ (-(1 / 2 : ℝ))) / Real.log (M.d2 n : ℝ)) ∧
      IsLittleOInProb μ V (fun n ↦
        ((M.d2 n : ℝ) ^ (M.α2 M.i2_min - M.α2 i) +
          (M.d1 n : ℝ) ^ (2 * (M.α1 M.i1_min - M.α1 M.i1_max))) / Real.log (M.d2 n : ℝ)) := by
  simpa only [MatrixFactorModelSeq.swap_estAlpha1, ← matrixSharpRateC2_def, swap_d1, swap_d2,
    swap_T, swap_α1, swap_α2, swap_i1_max, swap_i1_min, swap_i2_max, swap_i2_min] using
    thm_matrix_improved_rate_mode1 M.swap hF_rate.swap hIC.swap hM4.swap hM5.swap i hC2

end MainResults

end Papers.arxiv_2405_07294

end
