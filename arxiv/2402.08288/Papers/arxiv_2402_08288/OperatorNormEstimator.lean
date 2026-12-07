module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Papers.arxiv_2402_08288.CatoniPacBayes
public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.SmallBall

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Statistics.Clustering.Standardization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Adaptive Operator-Norm Covariance Estimator and Estimation on `Eᗮ`

Formalization of Theorem `abdalla_nikita_estimator`
(`abdalla_zhivotovskiy_covariance_estimator`) and Proposition `prop:estimation_E_Eperp`
Part (1) (`estimation_on_E_perp`) from Pedro Abdalla & Shahar Mendelson, "Covariance estimation
with direction dependence accuracy" (`arXiv:2402.08288`, `main.tex:876-948`), completely under
standard Lean axioms.

## Main declarations

* `traceMoMEst`, `measurable_traceMoMEst`, `traceMoMEst_compl`: Median-of-Means trace estimator
  concentrating in `[Tr(Σ) / 2, 2 * Tr(Σ)]` with failure probability at most `(1 / 4) * exp (-n)`.
* `opNormTrimmedProxy`, `measurable_opNormTrimmedProxy`, `opNormTrimmedProxy_compl`: trimmed-oracle
  operator-norm proxy concentrating between `(θ / 2) * ‖Σ‖_{2→2}` and
  `(16 / θ²) * max ‖Σ‖_{2→2} (32 * Tr(Σ) / N₁)` with failure probability at most
  `(1 / 4) * exp (-n)`.
* `covOpNormConst`, `covOpNormEst`, `posSemidef_covOpNormEst`, `measurable_covOpNormEst`,
  `isCovEstimator_covOpNormEst`, `abdalla_zhivotovskiy_covariance_estimator`: sample-split
  adaptive 2-point Gaussian-smoothed Catoni PAC-Bayes PSD covariance estimator (Theorem
  `abdalla_nikita_estimator`).
* `projCovEstEPerp`, `posSemidef_projCovEstEPerp`, `measurable_projCovEstEPerp`,
  `isCovEstimator_projCovEstEPerp`, `estimationEPerpConst`, `estimation_on_E_perp`,
  `estimation_on_E_perp_quadForm`: projected covariance estimator on `Eᗮ` and Proposition
  `prop:estimation_E_Eperp` Part (1).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_08288

/-! ### 0. Shared Private Helpers -/

private lemma l4l2_cov_data {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) :
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
      (TauCeti.covMatrix μ).PosSemidef := by
  have : IsProbabilityMeasure μ := hL4.1
  exact ⟨this, hL4.memLp_two, hL4.2.2.1, TauCeti.posSemidef_covMatrix μ hL4.memLp_two⟩

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
      rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
      norm_num
    exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩

private lemma memLp_inner_sq_two {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h4 : MemLp id 4 μ) (u : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 2) 2 μ := by
  have hlin : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) 4 μ := by
    simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' h4
  have := holderTriple_four_four_two
  simpa [sq] using hlin.fun_mul hlin

private lemma memLp_norm_sq_two {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h4 : MemLp id 4 μ) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) 2 μ := by
  have := holderTriple_four_four_two
  simpa [sq] using h4.norm.fun_mul h4.norm

private lemma quadForm_single {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    quadForm S (EuclideanSpace.single j (1 : ℝ)) = S j j := by
  rw [quadForm_eq_dotProduct]
  simp [Matrix.mulVec, dotProduct]

private lemma eq_zero_of_opNorm_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (h : opNorm A = 0) : A = 0 := by
  have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) A = 0 := norm_eq_zero.mp (by rw [← opNorm_def]; exact h)
  have h1 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm h0
  simpa using h1

private lemma continuous_opNorm_sub {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ opNorm (M - S)) := by
  simp_rw [opNorm_def]
  let Llin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ), map_add' := map_add _, map_smul' := map_smul _ }
  exact continuous_norm.comp
    (Llin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl

private lemma inner_starProjection {d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : ⟪W.starProjection x, y⟫ = ⟪x, W.starProjection y⟫ :=
  W.starProjection_isSymmetric x y

private lemma opNorm_le_trace {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : opNorm S ≤ S.trace := by
  rw [← orderedEigenvalue_one_eq_opNorm hd hS, ← sum_orderedEigenvalue_eq_trace hS.isHermitian]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ orderedEigenvalue S (i.1 + 1))
    (fun i _ ↦ orderedEigenvalue_nonneg hS _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))

private lemma exp_neg_nat_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) h2e k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
  rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hpow

/-! ### 1. Median-of-Means Trace Estimator (`Tr(Σ)`) -/

/-- Number of Median-of-Means blocks `max 1 ⌈8 (n + 2)⌉` achieving failure probability
`≤ exp (-K / 8) ≤ (1 / 4) * exp (-n)`. -/
@[expose] noncomputable def traceMoMBlocks (n : ℝ) : ℕ := max 1 (Nat.ceil (8 * (n + 2)))

lemma traceMoMBlocks_def (n : ℝ) : traceMoMBlocks n = max 1 (Nat.ceil (8 * (n + 2))) := rfl

lemma traceMoMBlocks_pos (n : ℝ) : 0 < traceMoMBlocks n := by
  rw [traceMoMBlocks_def]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Block size `N / traceMoMBlocks n` for the Median-of-Means trace estimator. -/
@[expose] noncomputable def traceMoMBlockSize (N : ℕ) (n : ℝ) : ℕ := N / traceMoMBlocks n

lemma traceMoMBlockSize_def (N : ℕ) (n : ℝ) : traceMoMBlockSize N n = N / traceMoMBlocks n := rfl

lemma blockIdx_lt {K N : ℕ} (j : Fin K) (i : Fin (N / K)) : j.1 * (N / K) + i.1 < N := by
  have h1 : j.1 * (N / K) + i.1 < (j.1 + 1) * (N / K) := by
    rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left i.2 _
  exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_right _ j.2).trans (Nat.mul_div_le N K))

/-- Median-of-Means trace estimator `T̂(x)` applied to squared Euclidean norms `‖x i‖²`. -/
@[expose] noncomputable def traceMoMEst {d N : ℕ} (n : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let K := traceMoMBlocks n
  let b := traceMoMBlockSize N n
  have : NeZero K := ⟨(traceMoMBlocks_pos n).ne'⟩
  ProbabilityTheory.medianOfMeans (K := K) (b := b)
    (fun (j : Fin K) (i : Fin b) ↦ ‖x ⟨j.1 * b + i.1, blockIdx_lt j i⟩‖ ^ 2)

lemma traceMoMEst_def {d N : ℕ} (n : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    traceMoMEst n x =
      let K := traceMoMBlocks n
      let b := traceMoMBlockSize N n
      have : NeZero K := ⟨(traceMoMBlocks_pos n).ne'⟩
      ProbabilityTheory.medianOfMeans (K := K) (b := b)
        (fun (j : Fin K) (i : Fin b) ↦ ‖x ⟨j.1 * b + i.1, blockIdx_lt j i⟩‖ ^ 2) := rfl

@[fun_prop]
lemma measurable_traceMoMEst {d N : ℕ} (n : ℝ) :
    Measurable (traceMoMEst (d := d) (N := N) n) := by
  let K := traceMoMBlocks n
  let b := traceMoMBlockSize N n
  have : NeZero K := ⟨(traceMoMBlocks_pos n).ne'⟩
  have hmap : Measurable (fun (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin K) (i : Fin b) ↦
      ‖x ⟨j.1 * b + i.1, blockIdx_lt j i⟩‖ ^ 2) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (continuous_norm.pow 2).measurable.comp (measurable_pi_apply _)
  rw [show traceMoMEst (d := d) (N := N) n = fun x ↦ ProbabilityTheory.medianOfMeans (K := K)
    (b := b) (fun (j : Fin K) (i : Fin b) ↦ ‖x ⟨j.1 * b + i.1, blockIdx_lt j i⟩‖ ^ 2) from
    funext fun x ↦ traceMoMEst_def n x]
  exact ProbabilityTheory.measurable_medianOfMeans.comp hmap

private lemma norm_sq_eq_sum_inner_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ j : Fin d, ⟪x, EuclideanSpace.single j (1 : ℝ)⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]

private lemma trace_eq_integral_norm_sq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) :
    ∫ x, ‖x‖ ^ 2 ∂μ = (TauCeti.covMatrix μ).trace := by
  have hint : ∀ j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪x, EuclideanSpace.single j (1 : ℝ)⟫ ^ 2) μ := fun j ↦
    (by simpa [real_inner_comm] using (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp' hμ2
      : MemLp (fun x ↦ ⟪x, EuclideanSpace.single j (1 : ℝ)⟫) 2 μ).integrable_sq
  simp_rw [norm_sq_eq_sum_inner_single]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← marginalVar_def, marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_single,
    Matrix.diag_apply]

private lemma integral_norm_pow_four_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ) :
    ∫ x, ‖x‖ ^ 4 ∂μ ≤ κ ^ 4 * (TauCeti.covMatrix μ).trace ^ 2 := by
  obtain ⟨_, hμ2, hmean, _⟩ := l4l2_cov_data hL4
  set Smat := TauCeti.covMatrix μ
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hpow4 : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 4 = ∑ j : Fin d, ∑ k : Fin d, ⟪x, e j⟫ ^ 2 * ⟪x, e k⟫ ^ 2 := fun x ↦ by
    calc ‖x‖ ^ 4 = (‖x‖ ^ 2) * (‖x‖ ^ 2) := by ring
      _ = (∑ j : Fin d, ⟪x, e j⟫ ^ 2) * (∑ k : Fin d, ⟪x, e k⟫ ^ 2) := by
          simp_rw [norm_sq_eq_sum_inner_single]; rfl
      _ = ∑ j : Fin d, ∑ k : Fin d, ⟪x, e j⟫ ^ 2 * ⟪x, e k⟫ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have h4u := memLp_inner_sq_two hL4.2.1
  have hint_jk : ∀ j k : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, e j⟫ ^ 2 * ⟪x, e k⟫ ^ 2) μ := fun j k ↦
    (h4u (e j)).integrable_mul (h4u (e k))
  have hcross : ∀ j k : Fin d,
      ∫ x, ⟪x, e j⟫ ^ 2 * ⟪x, e k⟫ ^ 2 ∂μ ≤ κ ^ 4 * Smat j j * Smat k k := fun j k ↦ by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two (ae_of_all μ fun x ↦ sq_nonneg ⟪x, e j⟫)
      (ae_of_all μ fun x ↦ sq_nonneg ⟪x, e k⟫) (by simpa using h4u (e j)) (by simpa using h4u (e k))
    have hsimp : ∀ u : EuclideanSpace ℝ (Fin d),
        (∫ x, (⟪x, u⟫ ^ 2) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ κ ^ 2 * marginalVar μ u := fun u ↦ by
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪x, u⟫ ^ 2) ^ (2 : ℝ)) = fun x ↦ ⟪x, u⟫ ^ 4 by
        ext x; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
        ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt (hL4.fourth_moment_le u)).trans_eq <| by
        rw [show κ ^ 4 * marginalVar μ u ^ 2 = (κ ^ 2 * marginalVar μ u) ^ 2 by ring,
          Real.sqrt_sq (mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ u))]
    have hdiag : ∀ i : Fin d, marginalVar μ (e i) = Smat i i := fun i ↦ by
      rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_single]
    exact hcs.trans ((mul_le_mul (hsimp (e j)) (hsimp (e k))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
      (mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ _))).trans_eq
      (by rw [hdiag j, hdiag k]; ring))
  simp_rw [hpow4]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
  calc ∑ j : Fin d, ∫ x, ∑ k : Fin d, ⟪x, e j⟫ ^ 2 * ⟪x, e k⟫ ^ 2 ∂μ
      = ∑ j : Fin d, ∑ k : Fin d, ∫ x, ⟪x, e j⟫ ^ 2 * ⟪x, e k⟫ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k
    _ ≤ ∑ j : Fin d, ∑ k : Fin d, κ ^ 4 * Smat j j * Smat k k :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcross j k
    _ = κ ^ 4 * Smat.trace ^ 2 := by
        rw [Matrix.trace, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.diag_apply]; ring

private lemma block_mean_norm_sq_chebyshev {d b : ℕ} (hb : 0 < b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (htr_pos : 0 < (TauCeti.covMatrix μ).trace) (hb_ge : 16 * κ ^ 4 ≤ (b : ℝ)) :
    (Measure.pi (fun _ : Fin b ↦ μ)).real
      {z : Fin b → EuclideanSpace ℝ (Fin d) |
        (TauCeti.covMatrix μ).trace / 2 <
          |ProbabilityTheory.sampleMean (fun i ↦ ‖z i‖ ^ 2) - (TauCeti.covMatrix μ).trace|} ≤
      1 / 4 := by
  obtain ⟨_, hμ2, hmean, _⟩ := l4l2_cov_data hL4
  set tr := (TauCeti.covMatrix μ).trace; set πb := Measure.pi (fun _ : Fin b ↦ μ)
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2 - tr
  have hf_cont : Continuous f := (continuous_norm.pow 2).sub continuous_const
  have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μ := hμ2.norm.integrable_sq
  have hf_mem2 : MemLp f 2 μ := (memLp_norm_sq_two hL4.2.1).sub (memLp_const tr)
  have hf_zero : ∫ y, f y ∂μ = 0 := by
    simp only [f]
    rw [integral_sub hsq_int (integrable_const tr), trace_eq_integral_norm_sq hμ2 hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hf_var : ∫ y, f y ^ 2 ∂μ ≤ κ ^ 4 * tr ^ 2 := by
    have h4_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 4) μ :=
      (memLp_norm_sq_two hL4.2.1).integrable_sq.congr (ae_of_all _ fun y ↦ by ring)
    have hsub_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y‖ ^ 4 - 2 * tr * ‖y‖ ^ 2) μ := h4_int.sub (hsq_int.const_mul _)
    have hexp : ∫ y, f y ^ 2 ∂μ = (∫ y, ‖y‖ ^ 4 ∂μ) - tr ^ 2 := by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ f y ^ 2) =
            fun y ↦ (‖y‖ ^ 4 - 2 * tr * ‖y‖ ^ 2) + tr ^ 2 by ext y; simp only [f]; ring,
        integral_add hsub_int (integrable_const _), integral_sub h4_int (hsq_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul,
        trace_eq_integral_norm_sq hμ2 hmean]; ring
    rw [hexp]; linarith [integral_norm_pow_four_le hL4, sq_nonneg tr]
  set Y : (Fin b → EuclideanSpace ℝ (Fin d)) → ℝ := fun z ↦
    |ProbabilityTheory.sampleMean (fun i ↦ ‖z i‖ ^ 2) - tr|
  have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hY_sq : ∀ z, Y z ^ 2 = (b : ℝ)⁻¹ ^ 2 * ∑ i : Fin b, ∑ k : Fin b, f (z i) * f (z k) := by
    intro z
    have hdiff : ProbabilityTheory.sampleMean (fun i ↦ ‖z i‖ ^ 2) - tr =
        (b : ℝ)⁻¹ * ∑ i : Fin b, f (z i) := by
      rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hb_rpos.ne']
    simp only [Y, sq_abs, hdiff, mul_pow]; congr 1
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hterm_int : ∀ i k : Fin b,
      Integrable (fun z : Fin b → EuclideanSpace ℝ (Fin d) ↦ f (z i) * f (z k)) πb := fun i k ↦
    (hf_mem2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin b ↦ μ) i)).integrable_mul
      (hf_mem2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin b ↦ μ) k))
  have hY_sq_int : Integrable (fun z ↦ Y z ^ 2) πb := by
    simp_rw [hY_sq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k).const_mul _
  have hindep : iIndepFun (fun (i : Fin b) (z : Fin b → EuclideanSpace ℝ (Fin d)) ↦ f (z i)) πb :=
    iIndepFun_pi (μ := fun _ : Fin b ↦ μ) (X := fun _ y ↦ f y) fun _ ↦
      hf_cont.measurable.aemeasurable
  have hterm_val : ∀ i k : Fin b,
      ∫ z, f (z i) * f (z k) ∂πb = if i = k then ∫ y, f y ^ 2 ∂μ else 0 := fun i k ↦ by
    by_cases hik : i = k
    · subst hik; simp only [ite_true, ← sq]
      have h1 : ∫ y, f y ^ 2 ∂μ = ∫ z, f (z i) ^ 2 ∂πb := by
        rw [← (measurePreserving_eval (fun _ : Fin b ↦ μ) i).map_eq]
        exact integral_map (measurable_pi_apply i).aemeasurable
          ((hf_cont.pow 2).aestronglyMeasurable (μ := πb.map (Function.eval i)))
      exact h1.symm
    · simp only [hik, ite_false]
      have hmul := (hindep.indepFun hik).integral_fun_mul_eq_mul_integral
        (hf_cont.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hf_cont.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable
      have h1 : ∫ y, f y ∂μ = ∫ z, f (z i) ∂πb := by
        rw [← (measurePreserving_eval (fun _ : Fin b ↦ μ) i).map_eq]
        exact integral_map (measurable_pi_apply i).aemeasurable
          (hf_cont.aestronglyMeasurable (μ := πb.map (Function.eval i)))
      rw [hmul, ← h1, hf_zero, zero_mul]
  have hY_sq_le : ∫ z, Y z ^ 2 ∂πb ≤ (b : ℝ)⁻¹ * (κ ^ 4 * tr ^ 2) := by
    simp_rw [hY_sq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k]
    have hsum : (∑ i : Fin b, ∫ z, ∑ k : Fin b, f (z i) * f (z k) ∂πb) =
        (b : ℝ) * ∫ y, f y ^ 2 ∂μ := by
      simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int _ k, hterm_val]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    calc (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * ∫ y, f y ^ 2 ∂μ)
        = (b : ℝ)⁻¹ * ∫ y, f y ^ 2 ∂μ := by field_simp [hb_rpos.ne']
      _ ≤ (b : ℝ)⁻¹ * (κ ^ 4 * tr ^ 2) := mul_le_mul_of_nonneg_left hf_var (by positivity)
  have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hY_sq_int hY_sq_le (half_pos htr_pos)
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb).trans ?_
  rw [show (b : ℝ)⁻¹ * (κ ^ 4 * tr ^ 2) / (tr / 2) ^ 2 = 4 * κ ^ 4 / (b : ℝ) by
    field_simp [hb_rpos.ne', htr_pos.ne']; ring, div_le_iff₀ hb_rpos]; linarith

/-- Concentration of `traceMoMEst`: whenever `N ≥ (16 * κ^4 + 1) * traceMoMBlocks n` and
`Tr(Σ) > 0`, `traceMoMEst n x ∈ [Tr(Σ) / 2, 2 * Tr(Σ)]` holds with failure probability at most
`(1 / 4) * exp (-n)`. -/
theorem traceMoMEst_compl {d N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ n : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (htr_pos : 0 < (TauCeti.covMatrix μ).trace)
    (hN_ge : (16 * κ ^ 4 + 1) * (traceMoMBlocks n : ℝ) ≤ (N : ℝ)) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ((TauCeti.covMatrix μ).trace / 2 ≤ traceMoMEst n x ∧
          traceMoMEst n x ≤ 2 * (TauCeti.covMatrix μ).trace)} ≤
      (1 / 4 : ℝ) * Real.exp (-n) := by
  have : IsProbabilityMeasure μ := hL4.1
  set K := traceMoMBlocks n; set b := traceMoMBlockSize N n
  have hK_pos : 0 < K := traceMoMBlocks_pos n
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hb_ge : 16 * κ ^ 4 ≤ (b : ℝ) := by
    have hK_rpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hmod : (N : ℝ) < ((b : ℝ) + 1) * (K : ℝ) := by
      have hnat : N < (N / K + 1) * K := by
        have := Nat.div_add_mod N K; have := Nat.mod_lt N hK_pos
        rw [Nat.add_mul, one_mul, mul_comm (N / K) K]; omega
      exact_mod_cast hnat
    linarith [lt_of_mul_lt_mul_right (lt_of_le_of_lt hN_ge hmod) hK_rpos.le]
  have hb_pos : 0 < b := by
    by_cases hκ0 : κ = 0
    · simp only [hκ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, one_mul] at hN_ge
      exact Nat.div_pos (by exact_mod_cast hN_ge) hK_pos
    · have hκ_pos : 0 < κ := lt_of_le_of_ne hL4.2.2.2.1 (Ne.symm hκ0)
      exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * κ ^ 4) hb_ge)
  let emb : (Σ _ : Fin K, Fin b) ↪ Fin N :=
    ⟨fun p ↦ ⟨p.1.1 * b + p.2.1, blockIdx_lt p.1 p.2⟩, fun p q hpq ↦ by
      have hval : p.1.1 * b + p.2.1 = q.1.1 * b + q.2.1 := congrArg Fin.val hpq
      have hp2 := p.2.2; have hq2 := q.2.2
      have h1 : p.1.1 = q.1.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_right b hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right b hgt; rw [Nat.succ_mul] at this; omega
      exact Sigma.ext (Fin.ext h1) (heq_of_eq (Fin.ext (by rw [h1] at hval; omega)))⟩
  let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin b → EuclideanSpace ℝ (Fin d)) :=
    fun x j i ↦ x ⟨j.1 * b + i.1, blockIdx_lt j i⟩
  set πN := Measure.pi (fun _ : Fin N ↦ μ); set πb := Measure.pi (fun _ : Fin b ↦ μ)
  set πKb := Measure.pi (fun _ : Fin K ↦ πb); set tr := (TauCeti.covMatrix μ).trace
  have hmp : MeasurePreserving φ πN πKb :=
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin K) (_ : Fin b) ↦ μ)).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ) emb)
  set S_bad : Set (Fin K → Fin b → EuclideanSpace ℝ (Fin d)) :=
    {ω | tr / 2 < |ProbabilityTheory.medianOfMeans (fun j i ↦ ‖ω j i‖ ^ 2) - tr|}
  have hS_meas : MeasurableSet S_bad := measurableSet_lt measurable_const <|
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (ProbabilityTheory.measurable_medianOfMeans.comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
          (continuous_norm.pow 2).measurable.comp
            ((measurable_pi_apply i).comp (measurable_pi_apply j))))
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ (tr / 2 ≤ traceMoMEst n x ∧ traceMoMEst n x ≤ 2 * tr)} ⊆ φ ⁻¹' S_bad := by
    intro x hx; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_bad] at hx ⊢
    by_contra hle; push Not at hle; have habs := abs_le.mp hle
    apply hx; rw [traceMoMEst_def]; dsimp only; exact ⟨by linarith, by linarith⟩
  have hmom : πKb.real S_bad ≤ Real.exp (-(K : ℝ) / 8) := by
    let X : Fin K → (Fin K → Fin b → EuclideanSpace ℝ (Fin d)) → Fin b → ℝ :=
      fun j ω i ↦ ‖ω j i‖ ^ 2
    have hblock_meas : Measurable (fun z : Fin b → EuclideanSpace ℝ (Fin d) ↦
        ProbabilityTheory.sampleMean (fun i : Fin b ↦ ‖z i‖ ^ 2)) :=
      ProbabilityTheory.measurable_sampleMean_fin.comp
        (measurable_pi_iff.mpr fun i ↦
          (continuous_norm.pow 2).measurable.comp (measurable_pi_apply i))
    have hIndep := iIndepFun_pi (μ := fun _ : Fin K ↦ πb)
      (X := fun _ (z : Fin b → EuclideanSpace ℝ (Fin d)) ↦
        ProbabilityTheory.sampleMean (fun i ↦ ‖z i‖ ^ 2)) fun _ ↦ hblock_meas.aemeasurable
    have hp₀ : ∀ j : Fin K,
        πKb.real {ω | tr / 2 < |ProbabilityTheory.sampleMean (X j ω) - tr|} ≤ 1 / 4 := fun j ↦ by
      set B : Set (Fin b → EuclideanSpace ℝ (Fin d)) :=
        {z | tr / 2 < |ProbabilityTheory.sampleMean (fun i ↦ ‖z i‖ ^ 2) - tr|}
      have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
        ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp hblock_meas)
      rw [show {ω | tr / 2 < |ProbabilityTheory.sampleMean (X j ω) - tr|} =
        Function.eval j ⁻¹' B from rfl,
        (measurePreserving_eval (fun _ : Fin K ↦ πb) j).measureReal_preimage
          hB_meas.nullMeasurableSet]
      exact block_mean_norm_sq_chebyshev hb_pos hL4 htr_pos hb_ge
    exact ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le (p₀ := 1 / 4)
      hIndep (fun j ↦ (hblock_meas.comp (measurable_pi_apply j)).aemeasurable) hp₀ le_rfl
  have hexp_le : Real.exp (-(K : ℝ) / 8) ≤ (1 / 4 : ℝ) * Real.exp (-n) := by
    have hK_ge : 8 * (n + 2) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (8 * (n + 2))))
    have h2 : Real.exp (-2) ≤ 1 / 4 :=
      (by simpa using exp_neg_nat_le 2 : Real.exp (-2) ≤ ((2 : ℝ) ^ 2)⁻¹).trans_eq (by norm_num)
    calc Real.exp (-(K : ℝ) / 8) ≤ Real.exp (-(n + 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-2) * Real.exp (-n) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 / 4 : ℝ) * Real.exp (-n) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  calc πN.real _ ≤ πN.real (φ ⁻¹' S_bad) := measureReal_mono hsub (measure_ne_top πN _)
    _ = πKb.real S_bad := hmp.measureReal_preimage hS_meas.nullMeasurableSet
    _ ≤ Real.exp (-(K : ℝ) / 8) := hmom
    _ ≤ (1 / 4 : ℝ) * Real.exp (-n) := hexp_le

/-! ### 2. Trimmed-Oracle Operator-Norm Proxy (`‖Σ‖_{2→2}`) -/

/-- Trimmed-oracle proxy `λ̂₁(x) = sup_{u ∈ sphereDense d} trimmedOracle (oracleTheta κ) x u` for
the operator norm `‖Σ‖_{2→2}`. -/
@[expose] noncomputable def opNormTrimmedProxy {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((trimmedOracle (oracleTheta κ) x) '' sphereDense d)

lemma opNormTrimmedProxy_def {d N : ℕ} (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    opNormTrimmedProxy κ x = sSup ((trimmedOracle (oracleTheta κ) x) '' sphereDense d) := rfl

@[fun_prop]
lemma measurable_opNormTrimmedProxy {d N : ℕ} (κ : ℝ) :
    Measurable (opNormTrimmedProxy (d := d) (N := N) κ) := by
  rw [show opNormTrimmedProxy (d := d) (N := N) κ =
    fun x ↦ sSup ((trimmedOracle (oracleTheta κ) x) '' sphereDense d) from
    funext fun x ↦ opNormTrimmedProxy_def κ x]
  exact Measurable.sSup (sphereDense_countable d) fun u _ ↦
    measurable_trimmedOracle (oracleTheta κ) u

lemma opNormTrimmedProxy_eq_sSup_unitSphere {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    opNormTrimmedProxy κ x = sSup ((trimmedOracle (oracleTheta κ) x) '' unitSphere d) := by
  rw [opNormTrimmedProxy_def]
  have hcomp : IsCompact (unitSphere d) := by rw [unitSphere_def]; exact isCompact_sphere 0 1
  have hbdd : BddAbove ((trimmedOracle (oracleTheta κ) x) '' unitSphere d) :=
    (hcomp.image (continuous_trimmedOracle (oracleTheta κ) x)).bddAbove
  exact (sSup_image_eq_of_dense (sphereDense_subset d) (sphereDense_dense d)
    (continuous_trimmedOracle (oracleTheta κ) x) hbdd).symm

/-- Concentration of `opNormTrimmedProxy`: whenever `0 < opNorm (covMatrix μ)` and
`N ≥ 512 * κ^8 * (n + 3)`, with failure probability at most `(1 / 4) * exp (-n)`,
`(θ / 2) * ‖Σ‖ ≤ λ̂₁(x) ≤ (16 / θ²) * max ‖Σ‖ (32 * Tr(Σ) / N)`. -/
theorem opNormTrimmedProxy_compl {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ n : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (hop_pos : 0 < opNorm (TauCeti.covMatrix μ))
    (hN_ge : 512 * κ ^ 8 * (n + 3) ≤ (N : ℝ)) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ((oracleTheta κ / 2) * opNorm (TauCeti.covMatrix μ) ≤ opNormTrimmedProxy κ x ∧
          opNormTrimmedProxy κ x ≤ (16 / oracleTheta κ ^ 2) *
            max (opNorm (TauCeti.covMatrix μ))
              (32 * (TauCeti.covMatrix μ).trace / (N : ℝ)))} ≤
      (1 / 4 : ℝ) * Real.exp (-n) := by
  obtain ⟨_, hμ2, hmean, hS_psd⟩ := l4l2_cov_data hL4
  set Smat := TauCeti.covMatrix μ
  have hS_herm : Smat.IsHermitian := hS_psd.isHermitian
  let j₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simp [Fintype.card_fin]; omega⟩
  let i₀ : Fin d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) j₀
  set v₁ : EuclideanSpace ℝ (Fin d) := hS_herm.eigenvectorBasis i₀
  have hv₁_norm : ‖v₁‖ = 1 := hS_herm.eigenvectorBasis.orthonormal.1 i₀
  have hv₁_sph : v₁ ∈ unitSphere d := mem_unitSphere_iff.mpr hv₁_norm
  have hv₁_var : marginalVar μ v₁ = opNorm Smat := by
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_def,
      hS_herm.toEuclideanLin_eigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq,
      hv₁_norm, one_pow, mul_one, ← orderedEigenvalue_one_eq_opNorm hd hS_psd,
      orderedEigenvalue_of_mem hS_herm le_rfl hd]
    simp [i₀, j₀, Matrix.IsHermitian.eigenvalues]
  have hκ1 : 1 ≤ κ := one_le_of_satisfiesL4L2Equiv hL4 (hv₁_var.symm ▸ hop_pos)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set θ := oracleTheta κ
  have hθ0 : 0 < θ := oracleTheta_pos hκ_pos
  have hθ1 : θ < 1 := oracleTheta_lt_one hκ1
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hexp_le : Real.exp (-θ ^ 2 * (N : ℝ) / 2) ≤ (1 / 8 : ℝ) * Real.exp (-n) := by
    have hθ2N : n + 3 ≤ θ ^ 2 * (N : ℝ) / 2 := by
      have h1 : θ ^ 2 * (N : ℝ) / 2 = (N : ℝ) / (512 * κ ^ 8) := by
        simp only [θ, oracleTheta_def, inv_pow, mul_pow]; field_simp [hκ_pos.ne']; ring
      rw [h1, le_div_iff₀ (by positivity)]; linarith
    have h3 : Real.exp (-3) ≤ 1 / 8 :=
      (by simpa using exp_neg_nat_le 3 : Real.exp (-3) ≤ ((2 : ℝ) ^ 3)⁻¹).trans_eq (by norm_num)
    calc Real.exp (-θ ^ 2 * (N : ℝ) / 2) ≤ Real.exp (-(n + 3)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-3) * Real.exp (-n) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 / 8 : ℝ) * Real.exp (-n) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  set M : ℝ := max (opNorm Smat) (32 * Smat.trace / (N : ℝ))
  have hsum_le : ∑ i : Fin d, min (orderedEigenvalue Smat (i.1 + 1)) M ≤
      (1 / 32 : ℝ) * (N : ℝ) * M := by
    have h1 : ∑ i : Fin d, min (orderedEigenvalue Smat (i.1 + 1)) M ≤ Smat.trace := by
      rw [← sum_orderedEigenvalue_eq_trace hS_herm]
      exact Finset.sum_le_sum fun i _ ↦ min_le_left _ _
    have := (div_le_iff₀ hN_rpos).mp (le_max_right (opNorm Smat) (32 * Smat.trace / (N : ℝ)))
    linarith
  have hup := distance_oracle_upper_general_compl hN hμ2 hmean hθ0 hθ1
    (lt_of_lt_of_le hop_pos (le_max_left _ _)) hsum_le
  set πN := Measure.pi (fun _ : Fin N ↦ μ)
  have hlo : πN.real {x | ¬ (θ / 2) * opNorm Smat ≤ trimmedOracle θ x v₁} ≤
      Real.exp (-θ ^ 2 * (N : ℝ) / 2) := by
    set B : ℝ := opNorm Smat / 2; have hB_nn : 0 ≤ B := by positivity
    have hB_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | B ≤ ⟪y, v₁⟫ ^ 2} :=
      measurableSet_le measurable_const ((continuous_id.inner continuous_const).pow 2).measurable
    set ind : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if B ≤ ⟪y, v₁⟫ ^ 2 then 1 else 0
    have hind_meas : Measurable ind := Measurable.ite hB_meas measurable_const measurable_const
    have hind_Icc : ∀ y, 0 ≤ ind y ∧ ind y ≤ 1 := fun y ↦ by simp only [ind]; split_ifs <;> norm_num
    set f : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ind (x i)
    have hf_meas : Measurable f := measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ hind_meas.comp (measurable_pi_apply i))
    have hbd : HasBoundedDifferences f (fun _ : Fin N ↦ (N : ℝ)⁻¹) :=
      hasBoundedDifferences_iff.mpr fun i x x' hagree ↦ by
        simp only [f, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_rpos.le),
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hagree j hji, sub_self])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        have h1 : |ind (x i) - ind (x' i)| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [(hind_Icc (x i)).2, (hind_Icc (x' i)).1],
           by linarith [(hind_Icc (x' i)).2, (hind_Icc (x i)).1]⟩
        simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_rpos.le)
    have hEf : 4 * θ ≤ ∫ x, f x ∂πN := by
      have hpz_val : 4 * θ ≤ μ.real {y | B ≤ ⟪y, v₁⟫ ^ 2} := by
        rw [show 4 * θ = (1 - (1 / 2 : ℝ)) ^ 2 / κ ^ 4 by
            simp only [θ, oracleTheta_def]; field_simp [hκ_pos.ne']; ring,
          show {y : EuclideanSpace ℝ (Fin d) | B ≤ ⟪y, v₁⟫ ^ 2} =
            {y | (1 / 2 : ℝ) * marginalVar μ v₁ ≤ ⟪y, v₁⟫ ^ 2} by
            ext y; simp only [Set.mem_ofPred_eq, B, hv₁_var]; ring_nf]
        exact paley_zygmund_l4_l2 hL4 (hv₁_var.symm ▸ hop_pos) (by norm_num) (by norm_num)
      have hEind : ∫ y, ind y ∂μ = μ.real {y | B ≤ ⟪y, v₁⟫ ^ 2} := by
        rw [show ind = {y | B ≤ ⟪y, v₁⟫ ^ 2}.indicator (fun _ ↦ (1 : ℝ)) by
          ext y; simp [ind, Set.indicator_apply],
          integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hcoord : ∀ i : Fin N, ∫ x, ind (x i) ∂πN = ∫ y, ind y ∂μ := fun i ↦ by
        rw [← (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable hind_meas.aestronglyMeasurable]
      have hcoord_int : ∀ i : Fin N, Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
          ind (x i)) πN := fun i ↦
        Integrable.of_bound (hind_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hind_Icc _).1]; exact (hind_Icc _).2)
      have hEf_eq : ∫ x, f x ∂πN = ∫ y, ind y ∂μ := by
        simp only [f]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
        simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hN_rpos.ne']
      rw [hEf_eq, hEind]; exact hpz_val
    have hmcd := hbd.measureReal_sub_integral_le_neg_le (fun _ : Fin N ↦ μ) hf_meas
      (ε := 2 * θ) (by positivity)
    have hsub_lo : {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ¬ (θ / 2) * opNorm Smat ≤ trimmedOracle θ x v₁} ⊆
        {x | f x - ∫ y, f y ∂πN ≤ -(2 * θ)} := by
      intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
      by_contra hgt; push Not at hgt
      have hcard_eq : f x = (N : ℝ)⁻¹ *
          ((Finset.univ.filter fun j : Fin N ↦ B ≤ ⟪x j, v₁⟫ ^ 2).card : ℝ) := by
        simp only [f, ind, Finset.card_filter, Nat.cast_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      have hge := trimmedOracle_ge_of_card_ge hN hθ0.le hθ1 x v₁ hB_nn
      rw [← hcard_eq] at hge; apply hx
      calc (θ / 2) * opNorm Smat = B * (2 * θ - θ) := by simp only [B]; ring
        _ ≤ B * (f x - θ) := mul_le_mul_of_nonneg_left (by linarith) hB_nn
        _ ≤ trimmedOracle θ x v₁ := hge
    have hexp_mcd : Real.exp (-2 * (2 * θ) ^ 2 / ∑ _i : Fin N, ((N : ℝ)⁻¹) ^ 2) ≤
        Real.exp (-θ ^ 2 * (N : ℝ) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        show -2 * (2 * θ) ^ 2 / ((N : ℝ) * ((N : ℝ)⁻¹) ^ 2) = -8 * θ ^ 2 * (N : ℝ) by
          field_simp [hN_rpos.ne']; ring]
      nlinarith [sq_nonneg θ]
    exact ((measureReal_mono hsub_lo (measure_ne_top πN _)).trans hmcd).trans hexp_mcd
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ((θ / 2) * opNorm Smat ≤ opNormTrimmedProxy κ x ∧
          opNormTrimmedProxy κ x ≤ (16 / θ ^ 2) * M)} ⊆
      {x | ¬ ∀ u ∈ unitBall d, marginalVar μ u ≤ M →
          trimmedOracle θ x u ≤ (16 / θ ^ 2) * M} ∪
      {x | ¬ (θ / 2) * opNorm Smat ≤ trimmedOracle θ x v₁} := by
    intro x hx; simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra hboth; push Not at hboth; obtain ⟨hgood_up, hgood_lo⟩ := hboth; apply hx
    have hbdd : BddAbove ((trimmedOracle θ x) '' unitSphere d) :=
      ((by rw [unitSphere_def]; exact isCompact_sphere 0 1 : IsCompact (unitSphere d)).image
        (continuous_trimmedOracle θ x)).bddAbove
    rw [opNormTrimmedProxy_eq_sSup_unitSphere]
    refine ⟨hgood_lo.trans (le_csSup hbdd ⟨v₁, hv₁_sph, rfl⟩),
      csSup_le (Set.Nonempty.image _ ⟨v₁, hv₁_sph⟩) fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_⟩
    have hu_var : marginalVar μ u ≤ M := by
      rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]
      have h1 := abs_inner_toEuclideanLin_le_opNorm Smat u u
      rw [mem_unitSphere_iff.mp hu, mul_one, mul_one, ← quadForm_def] at h1
      exact ((le_abs_self _).trans h1).trans (le_max_left _ _)
    exact hgood_up u (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hu).le) hu_var
  calc πN.real _ ≤ πN.real (_ ∪ _) := measureReal_mono hsub (measure_ne_top πN _)
    _ ≤ πN.real _ + πN.real _ := measureReal_union_le _ _
    _ ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 2) + Real.exp (-θ ^ 2 * (N : ℝ) / 2) := add_le_add hup hlo
    _ ≤ (1 / 8 : ℝ) * Real.exp (-n) + (1 / 8 : ℝ) * Real.exp (-n) := add_le_add hexp_le hexp_le
    _ = (1 / 4 : ℝ) * Real.exp (-n) := by ring

/-! ### 3. Adaptive Operator-Norm Covariance Estimator (`abdalla_nikita_estimator`) -/

/-- First half of an `N`-sample (`N₁ = N / 2`). -/
@[expose] def firstHalfSample {α : Type*} {N : ℕ} (x : Fin N → α) : Fin (N / 2) → α :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Second half of an `N`-sample (`N₂ = N - N / 2`). -/
@[expose] def secondHalfSample {α : Type*} {N : ℕ} (x : Fin N → α) : Fin (N - N / 2) → α :=
  fun i ↦ x ⟨N / 2 + i.1, by omega⟩

lemma firstHalfSample_def {α : Type*} {N : ℕ} (x : Fin N → α) :
    firstHalfSample x = fun i ↦ x ⟨i.1, by omega⟩ := rfl

lemma secondHalfSample_def {α : Type*} {N : ℕ} (x : Fin N → α) :
    secondHalfSample x = fun i ↦ x ⟨N / 2 + i.1, by omega⟩ := rfl

private lemma measurePreserving_splitSample {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (N : ℕ) :
    MeasurePreserving (fun x : Fin N → α ↦ (firstHalfSample x, secondHalfSample x))
      (Measure.pi (fun _ : Fin N ↦ μ))
      ((Measure.pi (fun _ : Fin (N / 2) ↦ μ)).prod
        (Measure.pi (fun _ : Fin (N - N / 2) ↦ μ))) := by
  let p : Fin N → Prop := fun i ↦ i.1 < N / 2
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ μ) p
  let e1 : Fin (N / 2) ↪ {i : Fin N // p i} :=
    ⟨fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩, fun a b h ↦ Fin.ext (by
      have := congrArg (fun z : {i : Fin N // p i} ↦ z.1.1) h; simpa using this)⟩
  let e2 : Fin (N - N / 2) ↪ {i : Fin N // ¬ p i} :=
    ⟨fun i ↦ ⟨⟨N / 2 + i.1, by omega⟩, by simp [p]⟩, fun a b h ↦ Fin.ext (by
      have := congrArg (fun z : {i : Fin N // ¬ p i} ↦ z.1.1) h; dsimp at this; omega)⟩
  exact ((TauCeti.measurePreserving_pi_comp_embedding (fun _ : {i : Fin N // p i} ↦ μ) e1).prod
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : {i : Fin N // ¬ p i} ↦ μ) e2)).comp h1

/-- Explicit constant `C(κ) = 10000 * (16 * (max κ 1)^4)^6` in Theorem
`abdalla_nikita_estimator`. -/
@[expose] noncomputable def covOpNormConst (κ : ℝ) : ℝ := 10000 * (16 * (max κ 1) ^ 4) ^ 6

lemma covOpNormConst_def (κ : ℝ) : covOpNormConst κ = 10000 * (16 * (max κ 1) ^ 4) ^ 6 := rfl

lemma covOpNormConst_pos (κ : ℝ) : 0 < covOpNormConst κ := by
  rw [covOpNormConst_def]
  have : (0 : ℝ) < max κ 1 := lt_of_lt_of_le zero_lt_one (le_max_right κ 1); positivity

/-- Sample-size threshold `4096 * (max κ 1)^8 * (n + 3)` for engaging the 2-point Catoni PAC-Bayes
stage of `covOpNormEst`. -/
@[expose] noncomputable def covOpNormMinSamples (κ n : ℝ) : ℝ := 4096 * (max κ 1) ^ 8 * (n + 3)

lemma covOpNormMinSamples_def (κ n : ℝ) :
    covOpNormMinSamples κ n = 4096 * (max κ 1) ^ 8 * (n + 3) := rfl

/-- Split-sample helper for `covOpNormEst` taking the first-half and second-half samples. -/
@[expose] noncomputable def covOpNormEstSplit {d N : ℕ} (κ n : ℝ)
    (p : (Fin (N / 2) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N - N / 2) → EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  let κ' := max κ 1; let θ := oracleTheta κ'; let N₁ := N / 2; let N₂ := N - N₁
  let T := traceMoMEst n p.1; let L := opNormTrimmedProxy κ' p.1
  if covOpNormMinSamples κ n ≤ (N : ℝ) ∧ 0 < T ∧ 0 < L ∧ T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧
      0 < n then
    let β := Real.sqrt (L / T)
    let α := (κ' ^ 2 * L)⁻¹ * Real.sqrt ((T / L + n) / (N₂ : ℝ))
    psdMatrixProject (fun u ↦ catoniTwoPointEst α β p.2 u u) (α * (N₂ : ℝ))⁻¹
  else 0

lemma covOpNormEstSplit_def {d N : ℕ} (κ n : ℝ)
    (p : (Fin (N / 2) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N - N / 2) → EuclideanSpace ℝ (Fin d))) :
    covOpNormEstSplit κ n p =
      let κ' := max κ 1; let θ := oracleTheta κ'; let N₁ := N / 2; let N₂ := N - N₁
      let T := traceMoMEst n p.1; let L := opNormTrimmedProxy κ' p.1
      if covOpNormMinSamples κ n ≤ (N : ℝ) ∧ 0 < T ∧ 0 < L ∧
          T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧ 0 < n then
        let β := Real.sqrt (L / T)
        let α := (κ' ^ 2 * L)⁻¹ * Real.sqrt ((T / L + n) / (N₂ : ℝ))
        psdMatrixProject (fun u ↦ catoniTwoPointEst α β p.2 u u) (α * (N₂ : ℝ))⁻¹
      else 0 := rfl

/-- Adaptive 2-point Gaussian-smoothed Catoni PAC-Bayes PSD covariance estimator (Theorem
`abdalla_nikita_estimator`, `main.tex:892-898`). Splits the `N` observations into two halves:
estimates `Tr(Σ)` (via Median-of-Means) and `‖Σ‖_{2→2}` (via `trimmedOracle`) on the first half,
gates out high-effective-rank / small-sample regimes where `0` already achieves the minimax rate,
and otherwise runs `catoniTwoPointEst` on the second half followed by measurable PSD projection. -/
@[expose] noncomputable def covOpNormEst {d N : ℕ} (κ n : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  covOpNormEstSplit κ n (firstHalfSample x, secondHalfSample x)

lemma covOpNormEst_def {d N : ℕ} (κ n : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    covOpNormEst κ n x = covOpNormEstSplit κ n (firstHalfSample x, secondHalfSample x) := rfl

private lemma measurable_covOpNormEstSplit {d N : ℕ} (κ n : ℝ) :
    Measurable (covOpNormEstSplit (d := d) (N := N) κ n) := by
  set κ' := max κ 1; set θ := oracleTheta κ'; set N₁ := N / 2; set N₂ := N - N₁
  let Ω := (Fin N₁ → EuclideanSpace ℝ (Fin d)) × (Fin N₂ → EuclideanSpace ℝ (Fin d))
  have hT : Measurable (fun p : Ω ↦ traceMoMEst n p.1) :=
    (measurable_traceMoMEst n).comp measurable_fst
  have hL : Measurable (fun p : Ω ↦ opNormTrimmedProxy κ' p.1) :=
    (measurable_opNormTrimmedProxy κ').comp measurable_fst
  have hβ : Measurable (fun p : Ω ↦ Real.sqrt (opNormTrimmedProxy κ' p.1 / traceMoMEst n p.1)) :=
    Real.continuous_sqrt.measurable.comp (hL.div hT)
  have hα : Measurable (fun p : Ω ↦ (κ' ^ 2 * opNormTrimmedProxy κ' p.1)⁻¹ *
      Real.sqrt ((traceMoMEst n p.1 / opNormTrimmedProxy κ' p.1 + n) / (N₂ : ℝ))) :=
    ((measurable_const.mul hL).inv).mul
      (Real.continuous_sqrt.measurable.comp (((hT.div hL).add measurable_const).div_const _))
  have hproj : Measurable (fun p : Ω ↦
      psdMatrixProject (fun u ↦ catoniTwoPointEst
          ((κ' ^ 2 * opNormTrimmedProxy κ' p.1)⁻¹ *
            Real.sqrt ((traceMoMEst n p.1 / opNormTrimmedProxy κ' p.1 + n) / (N₂ : ℝ)))
          (Real.sqrt (opNormTrimmedProxy κ' p.1 / traceMoMEst n p.1)) p.2 u u)
        ((((κ' ^ 2 * opNormTrimmedProxy κ' p.1)⁻¹ *
          Real.sqrt ((traceMoMEst n p.1 / opNormTrimmedProxy κ' p.1 + n) / (N₂ : ℝ))) *
            (N₂ : ℝ))⁻¹)) :=
    measurable_psdMatrixProject (fun u _ ↦ (measurable_catoniTwoPointEst_uncurry u u).comp
        (measurable_snd.prodMk (hα.prodMk hβ))) (hα.mul_const (N₂ : ℝ)).inv
  have hcond : MeasurableSet {p : Ω | covOpNormMinSamples κ n ≤ (N : ℝ) ∧
      0 < traceMoMEst n p.1 ∧ 0 < opNormTrimmedProxy κ' p.1 ∧
      traceMoMEst n p.1 / opNormTrimmedProxy κ' p.1 ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧ 0 < n} :=
    (MeasurableSet.const _).inter ((measurableSet_lt measurable_const hT).inter
      ((measurableSet_lt measurable_const hL).inter
        ((measurableSet_le (hT.div hL) measurable_const).inter (MeasurableSet.const _))))
  exact Measurable.ite hcond hproj measurable_const

lemma posSemidef_covOpNormEst {d N : ℕ} (κ n : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (covOpNormEst κ n x).PosSemidef := by
  rw [covOpNormEst_def, covOpNormEstSplit_def]; dsimp only
  split_ifs
  · exact posSemidef_psdMatrixProject _ _
  · exact Matrix.PosSemidef.zero

lemma isCovEstimator_covOpNormEst {d N : ℕ} (κ : ℝ) :
    IsCovEstimator (fun (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) ↦
      covOpNormEst κ (Real.log δ⁻¹) x) := fun x δ _ _ ↦
  posSemidef_covOpNormEst κ (Real.log δ⁻¹) x

@[fun_prop]
lemma measurable_covOpNormEst {d N : ℕ} (κ n : ℝ) :
    Measurable (covOpNormEst (d := d) (N := N) κ n) := by
  have heq : covOpNormEst (d := d) (N := N) κ n =
      covOpNormEstSplit κ n ∘ fun x ↦ (firstHalfSample x, secondHalfSample x) :=
    funext fun x ↦ covOpNormEst_def κ n x
  rw [heq]
  exact (measurable_covOpNormEstSplit κ n).comp
    ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))

private lemma pacBayes_adaptive_error_le {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS_psd : S.PosSemidef) (hop_pos : 0 < opNorm S)
    {κ n T L : ℝ} (hκ1 : 1 ≤ κ) (hn1 : 1 ≤ n)
    (hT_lo : S.trace / 2 ≤ T) (hT_hi : T ≤ 2 * S.trace)
    (hL_lo : (oracleTheta κ / 2) * opNorm S ≤ L)
    (hL_hi : L ≤ (16 / oracleTheta κ ^ 2) * opNorm S)
    (hN₂_ge : (N : ℝ) / 2 ≤ ((N - N / 2 : ℕ) : ℝ)) :
    let N₂ := N - N / 2
    let β := Real.sqrt (L / T)
    let α := (κ ^ 2 * L)⁻¹ * Real.sqrt ((T / L + n) / (N₂ : ℝ))
    2 * ((α / 2) * κ ^ 4 * (opNorm S + β ^ 2 * S.trace) ^ 2 +
          (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N₂ : ℝ))) + (α * (N₂ : ℝ))⁻¹ ≤
      covOpNormConst κ * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by
  intro N₂ β α
  set θ := oracleTheta κ
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hθ0 : 0 < θ := oracleTheta_pos hκ_pos
  have htr_pos : 0 < S.trace := lt_of_lt_of_le hop_pos (opNorm_le_trace hd hS_psd)
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hTL_nn : 0 ≤ T / L := div_nonneg hT_pos.le hL_pos.le
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN₂_rpos : (0 : ℝ) < N₂ := lt_of_lt_of_le (half_pos hN_rpos) hN₂_ge
  have hrank_nn : 0 ≤ effectiveRank S := effectiveRank_nonneg hS_psd
  set Mθ : ℝ := 16 * κ ^ 4
  have hMθ_eq : Mθ = θ⁻¹ := by simp only [Mθ, θ, oracleTheta_def, inv_inv]
  have hMθ_ge16 : 16 ≤ Mθ := by have := one_le_pow₀ (n := 4) hκ1; simp only [Mθ]; linarith
  have hMθ_ge1 : 1 ≤ Mθ := by linarith
  have hMθ_pos : 0 < Mθ := by linarith
  have hβ2 : β ^ 2 = L / T := Real.sq_sqrt (div_nonneg hL_pos.le hT_pos.le)
  have hβinv2 : β⁻¹ ^ 2 = T / L := by rw [inv_pow, hβ2, inv_div]
  have hL_hi' : L ≤ 16 * Mθ ^ 2 * opNorm S := by
    simpa [div_eq_mul_inv, hMθ_eq, inv_pow] using hL_hi
  have hβ_tr : β ^ 2 * S.trace ≤ 32 * Mθ ^ 2 * opNorm S := by
    rw [hβ2]
    have hdiv := div_le_div₀ (by positivity) hL_hi' (half_pos htr_pos) hT_lo
    calc L / T * S.trace ≤ (16 * Mθ ^ 2 * opNorm S) / (S.trace / 2) * S.trace :=
          mul_le_mul_of_nonneg_right hdiv htr_pos.le
      _ = 32 * Mθ ^ 2 * opNorm S := by field_simp [htr_pos.ne']; ring
  have hsum_op : opNorm S + β ^ 2 * S.trace ≤ 33 * Mθ ^ 2 * opNorm S := by
    nlinarith [one_le_pow₀ (n := 2) hMθ_ge1]
  have hTL_le : T / L ≤ 4 * Mθ * effectiveRank S := by
    have hdiv := div_le_div₀ (by positivity) hT_hi (by positivity) hL_lo
    have hrhs : (2 * S.trace) / ((θ / 2) * opNorm S) = 4 * Mθ * effectiveRank S := by
      rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hd hS_psd, hMθ_eq]
      field_simp [hθ0.ne', hop_pos.ne']; ring
    exact hdiv.trans_eq hrhs
  have hTLn_le : T / L + n ≤ 4 * Mθ * (n + effectiveRank S) := by nlinarith
  have hsqrt_ratio : Real.sqrt ((T / L + n) / (N₂ : ℝ)) ≤
      Real.sqrt (8 * Mθ) * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by
    have hratio : (T / L + n) / (N₂ : ℝ) ≤ (8 * Mθ) * ((n + effectiveRank S) / (N : ℝ)) := by
      have h1 := div_le_div₀ (by positivity) hTLn_le (half_pos hN_rpos) hN₂_ge
      calc (T / L + n) / (N₂ : ℝ) ≤ (4 * Mθ * (n + effectiveRank S)) / ((N : ℝ) / 2) := h1
        _ = (8 * Mθ) * ((n + effectiveRank S) / (N : ℝ)) := by field_simp [hN_rpos.ne']; ring
    exact (Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_mul (by positivity) _)
  have hκ2_sqrt : κ ^ 2 * Real.sqrt (8 * Mθ) ≤ Mθ := by
    refine le_of_sq_le_sq ?_ hMθ_pos.le
    rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [Mθ]
    nlinarith [pow_nonneg hκ_pos.le 8]
  have hR_nn : 0 ≤ Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := Real.sqrt_nonneg _
  have hterm1 : α * κ ^ 4 * (opNorm S + β ^ 2 * S.trace) ^ 2 ≤
      2178 * Mθ ^ 6 * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by
    have hα_simp : α * κ ^ 4 = κ ^ 2 * L⁻¹ * Real.sqrt ((T / L + n) / (N₂ : ℝ)) := by
      simp only [α, mul_inv]; field_simp [hκ_pos.ne', hL_pos.ne']
    have hLinv : L⁻¹ ≤ 2 * Mθ * (opNorm S)⁻¹ :=
      (inv_anti₀ (by positivity) hL_lo).trans_eq (by
        rw [hMθ_eq]; change ((θ / 2) * opNorm S)⁻¹ = _; field_simp [hθ0.ne', hop_pos.ne'])
    have hsum_sq := pow_le_pow_left₀ (by positivity) hsum_op 2
    rw [hα_simp]
    calc κ ^ 2 * L⁻¹ * Real.sqrt ((T / L + n) / (N₂ : ℝ)) * (opNorm S + β ^ 2 * S.trace) ^ 2
        ≤ κ ^ 2 * (2 * Mθ * (opNorm S)⁻¹) *
            (Real.sqrt (8 * Mθ) * Real.sqrt ((n + effectiveRank S) / (N : ℝ))) *
            (33 * Mθ ^ 2 * opNorm S) ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hLinv (sq_nonneg _)) hsqrt_ratio
            (Real.sqrt_nonneg _) (by positivity)) hsum_sq (sq_nonneg _) (by positivity)
      _ = 2178 * Mθ ^ 5 * (κ ^ 2 * Real.sqrt (8 * Mθ)) * opNorm S *
            Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by field_simp [hop_pos.ne']; ring
      _ ≤ 2178 * Mθ ^ 5 * Mθ * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hκ2_sqrt (by positivity)) hop_pos.le) hR_nn
      _ = 2178 * Mθ ^ 6 * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by ring
  have hterm2 : 2 * ((β⁻¹ ^ 2 + n + Real.log 4) / (α * (N₂ : ℝ))) + (α * (N₂ : ℝ))⁻¹ ≤
      112 * Mθ ^ 6 * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h := exp_neg_nat_le 2; rw [Real.exp_neg] at h
        have h2 := (inv_le_inv₀ (Real.exp_pos 2) (by norm_num)).mp h; linarith
      exact (Real.log_le_log (by norm_num) h4e2).trans_eq (Real.log_exp 2)
    have hnum_le : 2 * (β⁻¹ ^ 2 + n + Real.log 4) + 1 ≤ 7 * (T / L + n) := by
      rw [hβinv2]; linarith
    have hα_pos : 0 < α := by simp only [α]; positivity
    have hdiv_eq : (T / L + n) / (α * (N₂ : ℝ)) =
        κ ^ 2 * L * Real.sqrt ((T / L + n) / (N₂ : ℝ)) := by
      set s := Real.sqrt ((T / L + n) / (N₂ : ℝ))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs2 : (T / L + n) / (N₂ : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
      calc (T / L + n) / (α * (N₂ : ℝ)) = ((T / L + n) / (N₂ : ℝ)) / α := by ring
        _ = s ^ 2 / ((κ ^ 2 * L)⁻¹ * s) := by rw [hs2]
        _ = κ ^ 2 * L * s := by field_simp [hκ_pos.ne', hL_pos.ne', hs_pos.ne']
    have hM3_le : Mθ ^ 3 ≤ Mθ ^ 6 := pow_le_pow_right₀ hMθ_ge1 (by norm_num)
    have hSR_nn : 0 ≤ opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by positivity
    calc 2 * ((β⁻¹ ^ 2 + n + Real.log 4) / (α * (N₂ : ℝ))) + (α * (N₂ : ℝ))⁻¹
        = (2 * (β⁻¹ ^ 2 + n + Real.log 4) + 1) / (α * (N₂ : ℝ)) := by
          field_simp [hα_pos.ne', hN₂_rpos.ne']
      _ ≤ (7 * (T / L + n)) / (α * (N₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 7 * (κ ^ 2 * L * Real.sqrt ((T / L + n) / (N₂ : ℝ))) := by rw [mul_div_assoc, hdiv_eq]
      _ ≤ 7 * (κ ^ 2 * (16 * Mθ ^ 2 * opNorm S) *
            (Real.sqrt (8 * Mθ) * Real.sqrt ((n + effectiveRank S) / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hL_hi' (sq_nonneg _))
            hsqrt_ratio (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
      _ = 112 * Mθ ^ 2 * (κ ^ 2 * Real.sqrt (8 * Mθ)) * opNorm S *
            Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by ring
      _ ≤ 112 * Mθ ^ 2 * Mθ * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hκ2_sqrt (by positivity)) hop_pos.le) hR_nn
      _ = 112 * Mθ ^ 3 * (opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ))) := by ring
      _ ≤ 112 * Mθ ^ 6 * (opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3_le (by norm_num)) hSR_nn
      _ = 112 * Mθ ^ 6 * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by ring
  rw [covOpNormConst_def, max_eq_left hκ1]
  have h1 : 2 * ((α / 2) * κ ^ 4 * (opNorm S + β ^ 2 * S.trace) ^ 2 +
        (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N₂ : ℝ))) + (α * (N₂ : ℝ))⁻¹ =
      α * κ ^ 4 * (opNorm S + β ^ 2 * S.trace) ^ 2 +
        (2 * ((β⁻¹ ^ 2 + n + Real.log 4) / (α * (N₂ : ℝ))) + (α * (N₂ : ℝ))⁻¹) := by ring
  rw [h1]
  have hnn : 0 ≤ Mθ ^ 6 * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ)) := by positivity
  change _ ≤ 10000 * Mθ ^ 6 * opNorm S * Real.sqrt ((n + effectiveRank S) / (N : ℝ))
  linarith only [hterm1, hterm2, hnn]

/-- Theorem `abdalla_nikita_estimator` (`main.tex:892-898`, Abdalla–Zhivotovskiy 2022):
for every `d ≥ 1`, `N ≥ 1`, `n ≥ 1`, and centred distribution `μ` with `SatisfiesL4L2Equiv μ κ`,
the measurable PSD estimator `covOpNormEst κ n` achieves the minimax operator-norm rate
`opNorm (covOpNormEst κ n x - Σ) ≤ covOpNormConst κ * opNorm Σ * √((n + effectiveRank Σ) / N)`
with probability at least `1 - exp (-n)`. -/
theorem abdalla_zhivotovskiy_covariance_estimator {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ n : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (hn : 1 ≤ n) :
    1 - Real.exp (-n) ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          opNorm (covOpNormEst κ n x - TauCeti.covMatrix μ) ≤
            covOpNormConst κ * opNorm (TauCeti.covMatrix μ) *
              Real.sqrt ((n + effectiveRank (TauCeti.covMatrix μ)) / (N : ℝ))} := by
  obtain ⟨_, hμ2, hmean, hS_psd⟩ := l4l2_cov_data hL4
  set Smat := TauCeti.covMatrix μ
  set πN := Measure.pi (fun _ : Fin N ↦ μ)
  set R_err : ℝ := covOpNormConst κ * opNorm Smat *
    Real.sqrt ((n + effectiveRank Smat) / (N : ℝ))
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Case 1: degenerate zero covariance (`opNorm Smat = 0`).
  rcases eq_or_lt_of_le (opNorm_nonneg Smat) with hop0 | hop_pos
  · have hS0 : Smat = 0 := eq_zero_of_opNorm_eq_zero hop0.symm
    have hae_zero : ∀ᵐ y ∂μ, y = 0 := by
      have hint0 : ∫ y, ‖y‖ ^ 2 ∂μ = 0 := by
        rw [trace_eq_integral_norm_sq hμ2 hmean]
        change Smat.trace = 0; rw [hS0, Matrix.trace_zero]
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        hμ2.norm.integrable_sq).mp hint0
      filter_upwards [hae_sq] with y hy
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
    have hae_pi : ∀ᵐ x ∂πN, ∀ i : Fin N, x i = 0 :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin N ↦ μ) i).quasiMeasurePreserving.ae_eq_comp hae_zero
    have hae_good : ∀ᵐ x ∂πN, opNorm (covOpNormEst κ n x - Smat) ≤ R_err := by
      filter_upwards [hae_pi] with x hx
      have hT0 : traceMoMEst n (firstHalfSample x) = 0 := by
        rw [traceMoMEst_def]; dsimp only
        have hzero : (fun (j : Fin (traceMoMBlocks n)) (i : Fin (traceMoMBlockSize (N / 2) n)) ↦
            ‖firstHalfSample x ⟨j.1 * traceMoMBlockSize (N / 2) n + i.1, blockIdx_lt j i⟩‖ ^ 2) =
            fun _ _ ↦ (0 : ℝ) := by ext j i; simp [firstHalfSample_def, hx]
        rw [hzero]
        have : NeZero (traceMoMBlocks n) := ⟨(traceMoMBlocks_pos n).ne'⟩
        have hconst : ∀ m : ℕ, ProbabilityTheory.medianOfMeans (K := traceMoMBlocks n) (b := m)
            (fun _ _ ↦ (0 : ℝ)) = 0 := fun m ↦ by
          cases m with
          | zero => exact ProbabilityTheory.medianOfMeans_zero_right _
          | succ m' => exact ProbabilityTheory.medianOfMeans_const 0
        exact hconst _
      have hest0 : covOpNormEst κ n x = 0 := by
        rw [covOpNormEst_def, covOpNormEstSplit_def]; dsimp only; simp [hT0]
      rw [hest0, hS0, sub_zero, opNorm_zero]
      simp only [R_err, ← hop0, mul_zero, zero_mul, le_refl]
    rw [show πN.real {x | opNorm (covOpNormEst κ n x - Smat) ≤ R_err} = 1 by
      rw [measureReal_def, measure_congr (Filter.eventuallyEqSet_univ.mpr hae_good), measure_univ]
      simp]
    linarith [Real.exp_pos (-n)]
  -- Case 2: non-degenerate `opNorm Smat > 0`, whence `1 ≤ κ`.
  have hκ1 : 1 ≤ κ := by
    have hlam1_pos : 0 < sSup ((fun u ↦ |quadForm Smat u|) '' unitSphere d) := by
      rwa [← opNorm_eq_sSup_quadForm hd hS_psd.isHermitian]
    have hne : ((fun u ↦ |quadForm Smat u|) '' unitSphere d).Nonempty :=
      ⟨_, ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [mem_unitSphere_iff], rfl⟩⟩
    obtain ⟨_, ⟨u, _, rfl⟩, hu_pos⟩ := exists_lt_of_lt_csSup hne hlam1_pos
    dsimp only at hu_pos
    have hv_pos : 0 < marginalVar μ u := by
      rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]
      rwa [abs_of_nonneg (quadForm_nonneg_of_posSemidef hS_psd u)] at hu_pos
    exact one_le_of_satisfiesL4L2Equiv hL4 hv_pos
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hmaxκ : max κ 1 = κ := max_eq_left hκ1
  set Mθ : ℝ := 16 * κ ^ 4
  have hMθ_ge16 : 16 ≤ Mθ := by have := one_le_pow₀ (n := 4) hκ1; simp only [Mθ]; linarith
  have hMθ_pos : 0 < Mθ := by linarith
  -- Subcase 2a: small sample size `N < covOpNormMinSamples κ n`.
  by_cases hN_large : covOpNormMinSamples κ n ≤ (N : ℝ)
  swap
  · push Not at hN_large
    have hN_lt : (N : ℝ) < 16384 * κ ^ 8 * n := by
      rw [covOpNormMinSamples_def, hmaxκ] at hN_large; nlinarith [pow_nonneg hκ_pos.le 8]
    have hR_ge : opNorm Smat ≤ R_err := by
      have hrank_nn := effectiveRank_nonneg hS_psd
      have hrat : (128 * κ ^ 4)⁻¹ ^ 2 ≤ (n + effectiveRank Smat) / (N : ℝ) := by
        rw [inv_pow, mul_pow, ← pow_mul, le_div_iff₀ hN_rpos]
        have h1 : (128 ^ 2 * κ ^ (4 * 2))⁻¹ * (N : ℝ) < n := by
          rw [show (128 : ℝ) ^ 2 * κ ^ (4 * 2) = 16384 * κ ^ 8 by ring, ← div_eq_inv_mul,
            div_lt_iff₀ (by positivity)]; linarith
        linarith
      have hsqrt := (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hrat)
      have hC_ge : 128 * κ ^ 4 ≤ covOpNormConst κ := by
        rw [covOpNormConst_def, hmaxκ]
        have hM6 : Mθ ≤ Mθ ^ 6 :=
          (pow_one Mθ).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num))
        rw [show 128 * κ ^ 4 = 8 * Mθ by simp only [Mθ]; ring]; change 8 * Mθ ≤ 10000 * Mθ ^ 6
        nlinarith
      have hprod : 1 ≤ covOpNormConst κ * Real.sqrt ((n + effectiveRank Smat) / (N : ℝ)) :=
        (by field_simp [hκ_pos.ne'] : (1 : ℝ) = (128 * κ ^ 4) * (128 * κ ^ 4)⁻¹).trans_le
          (mul_le_mul hC_ge hsqrt (by positivity) (covOpNormConst_pos κ).le)
      calc opNorm Smat = 1 * opNorm Smat := (one_mul _).symm
        _ ≤ (covOpNormConst κ * Real.sqrt ((n + effectiveRank Smat) / (N : ℝ))) * opNorm Smat :=
            mul_le_mul_of_nonneg_right hprod hop_pos.le
        _ = R_err := by simp only [R_err]; ring
    have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        opNorm (covOpNormEst κ n x - Smat) ≤ R_err} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 : covOpNormEst κ n x = 0 := by
        rw [covOpNormEst_def, covOpNormEstSplit_def]; dsimp only; simp [not_le.mpr hN_large]
      rw [h0, zero_sub, opNorm_neg]; exact hR_ge
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-n)]
  -- Subcase 2b: large sample size `N ≥ 4096 * κ^8 * (n + 3)`.
  refine measureReal_compl_le_imp ?_
  set N₁ := N / 2; set N₂ := N - N₁
  have hN_ge_real : 4096 * κ ^ 8 * (n + 3) ≤ (N : ℝ) := by
    rwa [covOpNormMinSamples_def, hmaxκ] at hN_large
  have hN_ge_4096 : 4096 ≤ N := by
    exact_mod_cast (by nlinarith [one_le_pow₀ (n := 8) hκ1] : (4096 : ℝ) ≤ (N : ℝ))
  have hN₁_pos : 0 < N₁ := by omega
  have hN₂_pos : 0 < N₂ := by omega
  have hN₁_ge_half : (N : ℝ) / 3 ≤ (N₁ : ℝ) := by
    linarith [show (N : ℝ) ≤ 3 * (N₁ : ℝ) by exact_mod_cast (by omega : N ≤ 3 * (N / 2))]
  have hN₂_ge_half : (N : ℝ) / 2 ≤ (N₂ : ℝ) := by
    linarith [show (N : ℝ) ≤ 2 * (N₂ : ℝ) by exact_mod_cast (by omega : N ≤ 2 * (N - N / 2))]
  have hN₁_ge_op : 512 * κ ^ 8 * (n + 3) ≤ (N₁ : ℝ) := by nlinarith [pow_nonneg hκ_pos.le 8]
  have hN₁_ge_mom : (16 * κ ^ 4 + 1) * (traceMoMBlocks n : ℝ) ≤ (N₁ : ℝ) := by
    have hK_le : (traceMoMBlocks n : ℝ) ≤ 9 * (n + 3) := by
      rw [traceMoMBlocks_def]
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * (n + 2) by linarith)
      simp only [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
    have hκ4_le : 16 * κ ^ 4 + 1 ≤ 17 * κ ^ 8 := by
      linarith [one_le_pow₀ (n := 4) hκ1, pow_le_pow_right₀ hκ1 (show 4 ≤ 8 by norm_num)]
    linarith [mul_le_mul hκ4_le hK_le (Nat.cast_nonneg _) (by positivity)]
  set θ := oracleTheta κ; have hθ0 : 0 < θ := oracleTheta_pos hκ_pos
  have htr_pos : 0 < Smat.trace := lt_of_lt_of_le hop_pos (opNorm_le_trace hd hS_psd)
  set π₁ := Measure.pi (fun _ : Fin N₁ ↦ μ); set π₂ := Measure.pi (fun _ : Fin N₂ ↦ μ)
  set G₁ : Set (Fin N₁ → EuclideanSpace ℝ (Fin d)) :=
    {x₁ | (Smat.trace / 2 ≤ traceMoMEst n x₁ ∧ traceMoMEst n x₁ ≤ 2 * Smat.trace) ∧
      ((θ / 2) * opNorm Smat ≤ opNormTrimmedProxy κ x₁ ∧
        opNormTrimmedProxy κ x₁ ≤ (16 / θ ^ 2) *
          max (opNorm Smat) (32 * Smat.trace / (N₁ : ℝ)))}
  have hG₁_compl : π₁.real G₁ᶜ ≤ (1 / 2 : ℝ) * Real.exp (-n) := by
    have hsub : G₁ᶜ ⊆
        {x₁ | ¬ (Smat.trace / 2 ≤ traceMoMEst n x₁ ∧ traceMoMEst n x₁ ≤ 2 * Smat.trace)} ∪
        {x₁ | ¬ ((θ / 2) * opNorm Smat ≤ opNormTrimmedProxy κ x₁ ∧
          opNormTrimmedProxy κ x₁ ≤ (16 / θ ^ 2) *
            max (opNorm Smat) (32 * Smat.trace / (N₁ : ℝ)))} := by
      intro x₁ hx₁; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, G₁] at hx₁ ⊢
      by_contra hboth; push Not at hboth; exact hx₁ hboth
    calc π₁.real G₁ᶜ ≤ π₁.real (_ ∪ _) := measureReal_mono hsub (measure_ne_top π₁ _)
      _ ≤ π₁.real _ + π₁.real _ := measureReal_union_le _ _
      _ ≤ (1 / 4 : ℝ) * Real.exp (-n) + (1 / 4 : ℝ) * Real.exp (-n) :=
          add_le_add (traceMoMEst_compl hL4 htr_pos hN₁_ge_mom)
            (opNormTrimmedProxy_compl hd hN₁_pos hL4 hop_pos hN₁_ge_op)
      _ = (1 / 2 : ℝ) * Real.exp (-n) := by ring
  set Bad : Set ((Fin N₁ → EuclideanSpace ℝ (Fin d)) × (Fin N₂ → EuclideanSpace ℝ (Fin d))) :=
    {p | R_err < opNorm (covOpNormEstSplit κ n p - Smat)}
  have hBad_meas : MeasurableSet Bad := measurableSet_lt measurable_const
    ((continuous_opNorm_sub Smat).measurable.comp (measurable_covOpNormEstSplit κ n))
  have hpre_eq : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        opNorm (covOpNormEst κ n x - Smat) ≤ R_err}ᶜ =
      (fun x ↦ (firstHalfSample x, secondHalfSample x)) ⁻¹' Bad := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le,
      covOpNormEst_def]; rfl
  have hslice : ∀ x₁ ∈ G₁, π₂ (Prod.mk x₁ ⁻¹' Bad) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-n)) :=
    by
    intro x₁ ⟨⟨hT_lo, hT_hi⟩, ⟨hL_lo, hL_hi⟩⟩
    set T := traceMoMEst n x₁; set L := opNormTrimmedProxy κ x₁
    have hT_pos : 0 < T := by linarith
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
    by_cases hgate : T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ)
    · have htr_N₁ : 32 * Smat.trace / (N₁ : ℝ) ≤ opNorm Smat := by
        by_contra hgt; push Not at hgt
        have hL_tr : L ≤ (16 / θ ^ 2) * (32 * Smat.trace / (N₁ : ℝ)) := by
          rwa [max_eq_right hgt.le] at hL_hi
        have hN₁_rpos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_pos
        have h1 := div_le_div₀ (by positivity) hT_lo hL_pos hL_tr
        have h2 : (Smat.trace / 2) / ((16 / θ ^ 2) * (32 * Smat.trace / (N₁ : ℝ))) =
            (θ ^ 2 / 1024) * (N₁ : ℝ) := by field_simp [hθ0.ne', htr_pos.ne', hN₁_rpos.ne']; ring
        have hpos : 0 < (θ ^ 2 / 2048) * (N₁ : ℝ) := by positivity
        linarith
      have hL_hi_op : L ≤ (16 / θ ^ 2) * opNorm Smat := by rwa [max_eq_left htr_N₁] at hL_hi
      set β := Real.sqrt (L / T); set α := (κ ^ 2 * L)⁻¹ * Real.sqrt ((T / L + n) / (N₂ : ℝ))
      have hN₂_rpos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂_pos
      have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hL_pos hT_pos)
      have hα_pos : 0 < α := by positivity
      have hpb := catoniTwoPointEst_pacBayes_compl (n := n) hN₂_pos hL4 hα_pos hβ_pos
      have herr := pacBayes_adaptive_error_le hd hN hS_psd hop_pos hκ1 hn hT_lo hT_hi hL_lo
        hL_hi_op hN₂_ge_half
      have hsub_slice : Prod.mk x₁ ⁻¹' Bad ⊆
          {x₂ : Fin N₂ → EuclideanSpace ℝ (Fin d) |
            ¬ ∀ u ∈ unitSphere d,
              |catoniTwoPointEst α β x₂ u u - quadForm Smat u| ≤
                (α / 2) * κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2 +
                  (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N₂ : ℝ))} := by
        intro x₂ hx₂ hgood
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad, covOpNormEstSplit, hmaxκ] at hx₂
        have hcond_t : covOpNormMinSamples κ n ≤ (N : ℝ) ∧ 0 < T ∧ 0 < L ∧
            T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧ 0 < n :=
          ⟨hN_large, hT_pos, hL_pos, hgate, by linarith⟩
        change R_err < opNorm ((if covOpNormMinSamples κ n ≤ (N : ℝ) ∧ 0 < T ∧ 0 < L ∧
            T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧ 0 < n then
          psdMatrixProject (fun u ↦ catoniTwoPointEst α β x₂ u u) (α * (N₂ : ℝ))⁻¹ else 0) - Smat)
          at hx₂
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)] at hx₂
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hproj_err := opNorm_psdMatrixProject_sub_le
          (continuous_catoniTwoPointEst_diag α β x₂) hS_psd
          (by have := htr_pos.le; positivity) (inv_pos.mpr (mul_pos hα_pos hN₂_rpos)) hgood
        exact not_lt.mpr (hproj_err.trans herr) hx₂
      rw [← ENNReal.ofReal_toReal (measure_ne_top π₂ _)]
      exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub_slice (measure_ne_top π₂ _)).trans hpb)
    · push Not at hgate
      have hrank_gt : (θ ^ 3 / 24576) * (N : ℝ) ≤ effectiveRank Smat := by
        have hTL_le : T / L ≤ (4 / θ) * effectiveRank Smat := by
          have h1 := div_le_div₀ (by positivity) hT_hi (by positivity) hL_lo
          have h2 : (2 * Smat.trace) / ((θ / 2) * opNorm Smat) = (4 / θ) * effectiveRank Smat := by
            rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hd hS_psd]
            field_simp [hθ0.ne', hop_pos.ne']; ring
          linarith
        have h1 : (θ ^ 2 / 2048) * ((N : ℝ) / 3) ≤ (4 / θ) * effectiveRank Smat := by
          linarith [mul_le_mul_of_nonneg_left hN₁_ge_half (by positivity : 0 ≤ θ ^ 2 / 2048)]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ / 4)
        have hL_eq : (θ / 4) * ((θ ^ 2 / 2048) * ((N : ℝ) / 3)) = (θ ^ 3 / 24576) * (N : ℝ) := by
          ring
        have hR_eq : (θ / 4) * ((4 / θ) * effectiveRank Smat) = effectiveRank Smat := by
          field_simp [hθ0.ne']
        linarith
      have hR_ge : opNorm Smat ≤ R_err := by
        have hsqrt := Real.sqrt_le_sqrt (show θ ^ 3 / 24576 ≤ (n + effectiveRank Smat) / (N : ℝ) by
          rw [le_div_iff₀ hN_rpos]; linarith)
        have hprod1 : 1 ≤ covOpNormConst κ * Real.sqrt (θ ^ 3 / 24576) := by
          refine le_of_sq_le_sq ?_ (mul_nonneg (covOpNormConst_pos κ).le (Real.sqrt_nonneg _))
          rw [one_pow, mul_pow, Real.sq_sqrt (by positivity), covOpNormConst_def, hmaxκ]
          have hθ3 : θ ^ 3 = (Mθ ^ 3)⁻¹ := by simp only [θ, Mθ, oracleTheta_def, inv_pow]
          rw [hθ3]
          have hsimp : (10000 * Mθ ^ 6) ^ 2 * ((Mθ ^ 3)⁻¹ / 24576) =
              (10000 ^ 2 / 24576) * Mθ ^ 9 := by field_simp [hMθ_pos.ne']
          change (1 : ℝ) ≤ (10000 * Mθ ^ 6) ^ 2 * ((Mθ ^ 3)⁻¹ / 24576)
          rw [hsimp]; nlinarith [one_le_pow₀ (n := 9) (show (1 : ℝ) ≤ Mθ by linarith)]
        have hprod := hprod1.trans (mul_le_mul_of_nonneg_left hsqrt (covOpNormConst_pos κ).le)
        calc opNorm Smat = 1 * opNorm Smat := (one_mul _).symm
          _ ≤ (covOpNormConst κ * Real.sqrt ((n + effectiveRank Smat) / (N : ℝ))) * opNorm Smat :=
              mul_le_mul_of_nonneg_right hprod hop_pos.le
          _ = R_err := by simp only [R_err]; ring
      have hempty : Prod.mk x₁ ⁻¹' Bad = ∅ := by
        ext x₂
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Bad,
          covOpNormEstSplit, hmaxκ]
        have hnot : ¬ (covOpNormMinSamples κ n ≤ (N : ℝ) ∧ 0 < T ∧ 0 < L ∧
            T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧ 0 < n) :=
          fun h ↦ absurd h.2.2.2.1 (not_le.mpr hgate)
        change ¬ R_err < opNorm ((if covOpNormMinSamples κ n ≤ (N : ℝ) ∧ 0 < T ∧ 0 < L ∧
            T / L ≤ (θ ^ 2 / 2048) * (N₁ : ℝ) ∧ 0 < n then _ else 0) - Smat)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_sub, opNorm_neg]
        exact not_lt.mpr hR_ge
      rw [hempty, measure_empty]; exact zero_le
  have hBad_le : (π₁.prod π₂) Bad ≤ ENNReal.ofReal (Real.exp (-n)) := by
    rw [Measure.prod_apply hBad_meas]
    have hpt : ∀ x₁, π₂ (Prod.mk x₁ ⁻¹' Bad) ≤
        G₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₁ + ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-n)) := by
      intro x₁; by_cases hx₁ : x₁ ∈ G₁
      · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₁), zero_add]
        exact hslice x₁ hx₁
      · simp only [Set.indicator_of_mem (Set.mem_compl hx₁)]
        exact (prob_le_one (μ := π₂)).trans le_self_add
    have hG₁_meas : MeasurableSet G₁ := by
      have hT := measurable_traceMoMEst (d := d) (N := N₁) n
      have hL := measurable_opNormTrimmedProxy (d := d) (N := N₁) κ
      exact ((measurableSet_le measurable_const hT).inter
        (measurableSet_le hT measurable_const)).inter
        ((measurableSet_le measurable_const hL).inter (measurableSet_le hL measurable_const))
    calc ∫⁻ x₁, π₂ (Prod.mk x₁ ⁻¹' Bad) ∂π₁
        ≤ ∫⁻ x₁, (G₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₁ +
            ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-n))) ∂π₁ := lintegral_mono hpt
      _ = π₁ G₁ᶜ + ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-n)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator hG₁_meas.compl,
            setLIntegral_one, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-n)) +
            ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-n)) := by
          gcongr; rw [← ENNReal.ofReal_toReal (measure_ne_top π₁ _)]
          exact ENNReal.ofReal_le_ofReal hG₁_compl
      _ = ENNReal.ofReal (Real.exp (-n)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [hpre_eq, (measurePreserving_splitSample (μ := μ) N).measureReal_preimage
    hBad_meas.nullMeasurableSet, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hBad_le

/-! ### 4. Projected Covariance Estimation on `Eᗮ` (`prop:estimation_E_Eperp` Part 1) -/

/-- Explicit PSD covariance estimator on `Eᗮ`: applies `covOpNormEst` with `n = log (1 / δ)` to
the projected sample `i ↦ P_{E^⊥} (x i)` (`main.tex:899-948`). -/
@[expose] noncomputable def projCovEstEPerp {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  covOpNormEst κ (Real.log δ⁻¹) (fun i ↦ Eᗮ.starProjection (x i))

lemma projCovEstEPerp_def {d N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    projCovEstEPerp E κ x δ =
      covOpNormEst κ (Real.log δ⁻¹) (fun i ↦ Eᗮ.starProjection (x i)) := rfl

lemma posSemidef_projCovEstEPerp {d N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    (projCovEstEPerp E κ x δ).PosSemidef := by
  rw [projCovEstEPerp_def]; exact posSemidef_covOpNormEst _ _ _

lemma isCovEstimator_projCovEstEPerp {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) :
    IsCovEstimator (projCovEstEPerp (N := N) E κ) := fun x δ _ _ ↦
  posSemidef_projCovEstEPerp E κ x δ

@[fun_prop]
lemma measurable_projCovEstEPerp {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ δ : ℝ) :
    Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ projCovEstEPerp E κ x δ) := by
  rw [show (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ projCovEstEPerp E κ x δ) =
    fun x ↦ covOpNormEst κ (Real.log δ⁻¹) (fun i ↦ Eᗮ.starProjection (x i)) from
    funext fun x ↦ projCovEstEPerp_def E κ x δ]
  exact (measurable_covOpNormEst κ (Real.log δ⁻¹)).comp
    (measurable_pi_iff.mpr fun i ↦
      Eᗮ.starProjection.continuous.measurable.comp (measurable_pi_apply i))

/-- Explicit constant `κ₅(κ, κ₄, κ_E) = covOpNormConst κ * κ₄ * √(2 / κ_E + 3)` for Proposition
`prop:estimation_E_Eperp` Part (1). -/
@[expose] noncomputable def estimationEPerpConst (κ κ₄ κE : ℝ) : ℝ :=
  covOpNormConst κ * κ₄ * Real.sqrt (2 / κE + 3)

lemma estimationEPerpConst_def (κ κ₄ κE : ℝ) :
    estimationEPerpConst κ κ₄ κE = covOpNormConst κ * κ₄ * Real.sqrt (2 / κE + 3) := rfl

private lemma eq_of_isHermitian_quadForm_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hq : ∀ u : EuclideanSpace ℝ (Fin d), quadForm A u = quadForm B u) : A = B := by
  refine sub_eq_zero.mp (eq_zero_of_opNorm_eq_zero (le_antisymm ?_ (opNorm_nonneg _)))
  refine opNorm_le_of_forall_quadForm (hA.sub hB) le_rfl fun u _ ↦ ?_
  have : quadForm (A - B) u = quadForm A u - quadForm B u := by
    simp [quadForm_def, map_sub, inner_sub_right]
  rw [this, hq u, sub_self, abs_zero]

private lemma mean_zero_map_starProjection {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 0)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∫ y, y ∂(μ.map W.starProjection) = 0 := by
  change ∫ y, id y ∂(μ.map W.starProjection) = 0
  rw [integral_map W.starProjection.continuous.measurable.aemeasurable aestronglyMeasurable_id]
  simpa [hmean] using W.starProjection.integral_comp_comm hμ1

private lemma satisfiesL4L2Equiv_map_starProjection {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    SatisfiesL4L2Equiv (μ.map W.starProjection) κ := by
  have : IsProbabilityMeasure μ := hL4.1
  have hW_meas : Measurable (W.starProjection : EuclideanSpace ℝ (Fin d) → _) :=
    W.starProjection.continuous.measurable
  have : IsProbabilityMeasure (μ.map W.starProjection) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hmem4 : MemLp id 4 (μ.map W.starProjection) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hW_meas.aemeasurable]
    exact W.starProjection.comp_memLp' hL4.2.1
  refine ⟨inferInstance, hmem4,
    mean_zero_map_starProjection (hL4.memLp_two.integrable (by norm_num)) hL4.2.2.1 W,
    hL4.2.2.2.1, fun u _ ↦ ?_⟩
  have h4_eq : ∫ y, ⟪y, u⟫ ^ 4 ∂(μ.map W.starProjection) =
      ∫ x, ⟪x, W.starProjection u⟫ ^ 4 ∂μ := by
    rw [integral_map hW_meas.aemeasurable
      ((continuous_id.inner continuous_const).pow 4).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inner_starProjection])
  have h2_eq : marginalVar (μ.map W.starProjection) u = marginalVar μ (W.starProjection u) := by
    rw [marginalVar_def, marginalVar_def, integral_map hW_meas.aemeasurable
      ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inner_starProjection])
  rw [h4_eq, marginalStd_def, h2_eq]
  have hnn : 0 ≤ κ * Real.sqrt (marginalVar μ (W.starProjection u)) :=
    mul_nonneg hL4.2.2.2.1 (Real.sqrt_nonneg _)
  have hpow : (∫ x, ⟪x, W.starProjection u⟫ ^ 4 ∂μ) ^ (1 / 4 : ℝ) ≤
      (κ ^ 4 * marginalVar μ (W.starProjection u) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (hL4.fourth_moment_le (W.starProjection u)) (by norm_num)
  refine hpow.trans_eq ?_
  have heq : κ ^ 4 * marginalVar μ (W.starProjection u) ^ 2 =
      (κ * Real.sqrt (marginalVar μ (W.starProjection u))) ^ (4 : ℕ) := by
    rw [mul_pow, show Real.sqrt (marginalVar μ (W.starProjection u)) ^ 4 =
      (Real.sqrt (marginalVar μ (W.starProjection u)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (marginalVar_nonneg μ _)]
  rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

private lemma covMatrix_map_starProjection {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    TauCeti.covMatrix (μ.map W.starProjection) =
      orthProjMatrix W * TauCeti.covMatrix μ * orthProjMatrix W := by
  have hW_meas : Measurable (W.starProjection : EuclideanSpace ℝ (Fin d) → _) :=
    W.starProjection.continuous.measurable
  have : IsProbabilityMeasure (μ.map W.starProjection) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hν2 : MemLp id 2 (μ.map W.starProjection) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hW_meas.aemeasurable]
    exact W.starProjection.comp_memLp' hμ2
  have hν_mean := mean_zero_map_starProjection (hμ2.integrable (by norm_num)) hmean W
  set P := orthProjMatrix W; set S := TauCeti.covMatrix μ
  have hPSP_herm : (P * S * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (orthProjMatrix_isHermitian W).eq, (TauCeti.posSemidef_covMatrix μ hμ2).isHermitian.eq,
      Matrix.mul_assoc]
  refine eq_of_isHermitian_quadForm_eq (TauCeti.posSemidef_covMatrix _ hν2).isHermitian hPSP_herm
    fun u ↦ ?_
  rw [← marginalVar_eq_quadForm_covMatrix hν2 hν_mean u, marginalVar_def,
    integral_map hW_meas.aemeasurable
      ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
  simp_rw [inner_starProjection]
  rw [← marginalVar_def, marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_def, quadForm_def,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, orthProjMatrix_toEuclideanLin,
    orthProjMatrix_toEuclideanLin, ← inner_starProjection]

/-- Proposition `prop:estimation_E_Eperp` Part (1) (`main.tex:876-948`): given a subspace `E`
such that `∀ u ∈ Eᗮ ∩ S^{d-1}, marginalVar μ u ≤ κ₄ * λ_r` (with `1 ≤ κ₄`, `1 ≤ r ≤ d`,
`0 < κE`, `κE * log (1 / δ) ≤ r`, `0 < δ ≤ exp (-1)`), the explicit measurable PSD estimator
`projCovEstEPerp E κ x δ` satisfies
`opNorm (projCovEstEPerp E κ x δ - orthProjMatrix Eᗮ * Σ * orthProjMatrix Eᗮ) ≤
  estimationEPerpConst κ κ₄ κE * √(λ_r * tailEigenSum Σ ((r + 1) / 2) / N)`
with probability at least `1 - δ`. -/
theorem estimation_on_E_perp {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {κ₄ κE δ : ℝ}
    (hκ₄ : 1 ≤ κ₄) (hκE : 0 < κE) (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    (hr_ge : κE * Real.log δ⁻¹ ≤ (r : ℝ))
    (hE : ∀ u ∈ subspaceUnitSphere Eᗮ,
      marginalVar μ u ≤ κ₄ * orderedEigenvalue (TauCeti.covMatrix μ) r) :
    1 - δ ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          opNorm (projCovEstEPerp E κ x δ -
              orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ) ≤
            estimationEPerpConst κ κ₄ κE *
              Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) r *
                (tailEigenSum (TauCeti.covMatrix μ) ((r + 1) / 2) / (N : ℝ)))} := by
  obtain ⟨_, hμ2, hmean, hS_psd⟩ := l4l2_cov_data hL4
  set Smat := TauCeti.covMatrix μ; set n := Real.log δ⁻¹
  have hn1 : 1 ≤ n := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
    ((le_inv_comm₀ (Real.exp_pos 1) hδ0).mpr (by rwa [← Real.exp_neg])))
  have hexp_n : Real.exp (-n) = δ := by rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hδ0), inv_inv]
  set ν := μ.map Eᗮ.starProjection
  have hL4_ν := satisfiesL4L2Equiv_map_starProjection hL4 Eᗮ
  have hcov_ν := covMatrix_map_starProjection hμ2 hmean Eᗮ
  set Sperp := TauCeti.covMatrix ν
  have hSp_psd : Sperp.PosSemidef := TauCeti.posSemidef_covMatrix ν hL4_ν.memLp_two
  set lam_r := orderedEigenvalue Smat r; have hlam_r_nn := orderedEigenvalue_nonneg hS_psd r
  have hop_perp : opNorm Sperp ≤ κ₄ * lam_r := by
    refine opNorm_le_of_forall_quadForm hSp_psd.isHermitian (by positivity) fun u hu ↦ ?_
    rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hSp_psd u)]
    have hq_eq : quadForm Sperp u = marginalVar μ (Eᗮ.starProjection u) := by
      rw [← marginalVar_eq_quadForm_covMatrix hL4_ν.memLp_two hL4_ν.2.2.1 u, marginalVar_def,
        marginalVar_def, integral_map Eᗮ.starProjection.continuous.measurable.aemeasurable
          ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inner_starProjection])
    rw [hq_eq]; set w := Eᗮ.starProjection u
    by_cases hw : w = 0
    · rw [hw, marginalVar_def]
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      positivity
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_le1 : ‖w‖ ≤ 1 := (ContinuousLinearMap.le_opNorm _ _).trans <| by
      simpa using mul_le_mul Eᗮ.starProjection_norm_le (mem_unitSphere_iff.mp hu).le
        (norm_nonneg _) zero_le_one
    set v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hv_sph : v ∈ subspaceUnitSphere Eᗮ := mem_subspaceUnitSphere_iff.mpr
      ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'],
        Eᗮ.smul_mem _ (Eᗮ.starProjection_apply_mem u)⟩
    have hmv_w : marginalVar μ w = ‖w‖ ^ 2 * marginalVar μ v := by
      conv_lhs => rw [show w = ‖w‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hwn.ne']]
      simp only [marginalVar_def, inner_smul_right, mul_pow, integral_const_mul]
    rw [hmv_w]
    simpa [one_mul] using mul_le_mul (by nlinarith [norm_nonneg w] : ‖w‖ ^ 2 ≤ 1) (hE v hv_sph)
      (marginalVar_nonneg μ v) zero_le_one
  set tail_half := tailEigenSum Smat ((r + 1) / 2)
  have htail_nn := tailEigenSum_nonneg hS_psd ((r + 1) / 2)
  have hr_lam := mul_orderedEigenvalue_le_two_mul_tailEigenSum hS_psd hr1 hrd
  have htr_perp : Sperp.trace ≤ 3 * κ₄ * tail_half := by
    have h1 : Sperp.trace ≤ (r : ℝ) * opNorm Sperp + tailEigenSum Smat (r + 1) := by
      simpa only [Sperp, hcov_ν] using trace_proj_cov_le hS_psd E r
    have h2 : (r : ℝ) * opNorm Sperp ≤ 2 * κ₄ * tail_half := by
      calc (r : ℝ) * opNorm Sperp ≤ (r : ℝ) * (κ₄ * lam_r) :=
            mul_le_mul_of_nonneg_left hop_perp (Nat.cast_nonneg r)
        _ = κ₄ * ((r : ℝ) * lam_r) := by ring
        _ ≤ κ₄ * (2 * tail_half) := mul_le_mul_of_nonneg_left hr_lam (by linarith)
        _ = 2 * κ₄ * tail_half := by ring
    have h3 : tailEigenSum Smat (r + 1) ≤ κ₄ * tail_half :=
      (tailEigenSum_antitone hS_psd (j := (r + 1) / 2) (k := r + 1) (by omega)).trans
        (by simpa [one_mul] using mul_le_mul_of_nonneg_right hκ₄ htail_nn)
    linarith
  have hrate : covOpNormConst κ * opNorm Sperp *
        Real.sqrt ((n + effectiveRank Sperp) / (N : ℝ)) ≤
      estimationEPerpConst κ κ₄ κE * Real.sqrt (lam_r * (tail_half / (N : ℝ))) := by
    rw [estimationEPerpConst_def]
    rcases eq_or_lt_of_le (opNorm_nonneg Sperp) with h0 | hop_p
    · rw [← h0, mul_zero, zero_mul]; have := (covOpNormConst_pos κ).le; positivity
    · have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hmul_sq : opNorm Sperp * Real.sqrt ((n + effectiveRank Sperp) / (N : ℝ)) =
          Real.sqrt (opNorm Sperp * (n * opNorm Sperp + Sperp.trace) / (N : ℝ)) := by
        conv_lhs => rw [← Real.sqrt_sq hop_p.le]
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1
        have heff := opNorm_mul_effectiveRank_eq_trace hd hSp_psd hop_p
        field_simp [hN_rpos.ne']; nlinarith [heff]
      have hn_op : n * opNorm Sperp ≤ (2 / κE) * κ₄ * tail_half := by
        calc n * opNorm Sperp ≤ ((r : ℝ) / κE) * (κ₄ * lam_r) :=
              mul_le_mul ((le_div_iff₀' hκE).mpr hr_ge) hop_perp (opNorm_nonneg _) (by positivity)
          _ = (1 / κE) * κ₄ * ((r : ℝ) * lam_r) := by ring
          _ ≤ (1 / κE) * κ₄ * (2 * tail_half) := by gcongr
          _ = (2 / κE) * κ₄ * tail_half := by ring
      have hinner : opNorm Sperp * (n * opNorm Sperp + Sperp.trace) / (N : ℝ) ≤
          (κ₄ * Real.sqrt (2 / κE + 3)) ^ 2 * (lam_r * (tail_half / (N : ℝ))) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have htr_sp_nn : 0 ≤ Sperp.trace := by
          rw [← sum_orderedEigenvalue_eq_trace hSp_psd.isHermitian]
          exact Finset.sum_nonneg fun i _ ↦ orderedEigenvalue_nonneg hSp_psd _
        have hprod := mul_le_mul hop_perp (by linarith :
          n * opNorm Sperp + Sperp.trace ≤ (2 / κE + 3) * κ₄ * tail_half)
          (add_nonneg (mul_nonneg (by linarith) (opNorm_nonneg _)) htr_sp_nn) (by positivity)
        exact (div_le_div_of_nonneg_right hprod hN_rpos.le).trans_eq (by ring)
      rw [mul_assoc, hmul_sq]
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner)
        (covOpNormConst_pos κ).le).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  set projSample : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun x i ↦ Eᗮ.starProjection (x i)
  have hmp_proj : MeasurePreserving projSample
      (Measure.pi (fun _ : Fin N ↦ μ)) (Measure.pi (fun _ : Fin N ↦ ν)) :=
    ⟨measurable_pi_iff.mpr fun i ↦
      Eᗮ.starProjection.continuous.measurable.comp (measurable_pi_apply i),
      Measure.pi_map_pi (μ := fun _ : Fin N ↦ μ) fun _ ↦
        Eᗮ.starProjection.continuous.measurable.aemeasurable⟩
  set E_ν : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {y | opNorm (covOpNormEst κ n y - Sperp) ≤
      covOpNormConst κ * opNorm Sperp * Real.sqrt ((n + effectiveRank Sperp) / (N : ℝ))}
  have hE_ν_meas : MeasurableSet E_ν := measurableSet_le
    ((continuous_opNorm_sub Sperp).measurable.comp (measurable_covOpNormEst κ n)) measurable_const
  have hsub : projSample ⁻¹' E_ν ⊆
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        opNorm (projCovEstEPerp E κ x δ - orthProjMatrix Eᗮ * Smat * orthProjMatrix Eᗮ) ≤
          estimationEPerpConst κ κ₄ κE * Real.sqrt (lam_r * (tail_half / (N : ℝ)))} := fun x hx ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_ν] at hx ⊢
    rw [projCovEstEPerp_def, ← hcov_ν]; exact hx.trans hrate
  calc 1 - δ = 1 - Real.exp (-n) := by rw [hexp_n]
    _ ≤ (Measure.pi (fun _ : Fin N ↦ ν)).real E_ν :=
        abdalla_zhivotovskiy_covariance_estimator hd hN hL4_ν hn1
    _ = (Measure.pi (fun _ : Fin N ↦ μ)).real (projSample ⁻¹' E_ν) :=
        (hmp_proj.measureReal_preimage hE_ν_meas.nullMeasurableSet).symm
    _ ≤ (Measure.pi (fun _ : Fin N ↦ μ)).real _ := measureReal_mono hsub (measure_ne_top _ _)

/-- Pointwise quadratic-form corollary of Proposition `prop:estimation_E_Eperp` Part (1)
for every unit vector `u ∈ Eᗮ ∩ S^{d-1}`. -/
theorem estimation_on_E_perp_quadForm {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) {κ₄ κE δ : ℝ}
    (hκ₄ : 1 ≤ κ₄) (hκE : 0 < κE) (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    (hr_ge : κE * Real.log δ⁻¹ ≤ (r : ℝ))
    (hE : ∀ u ∈ subspaceUnitSphere Eᗮ,
      marginalVar μ u ≤ κ₄ * orderedEigenvalue (TauCeti.covMatrix μ) r) :
    1 - δ ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ subspaceUnitSphere Eᗮ,
            |quadForm (projCovEstEPerp E κ x δ) u - marginalVar μ u| ≤
              estimationEPerpConst κ κ₄ κE *
                Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) r *
                  (tailEigenSum (TauCeti.covMatrix μ) ((r + 1) / 2) / (N : ℝ)))} := by
  obtain ⟨_, hμ2, hmean, _⟩ := l4l2_cov_data hL4
  refine (estimation_on_E_perp hd hN hL4 E hr1 hrd hκ₄ hκE hδ0 hδ1 hr_ge hE).trans
    (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _))
  obtain ⟨hu_norm, hu_mem⟩ := mem_subspaceUnitSphere_iff.mp hu
  have hPu : (orthProjMatrix Eᗮ).toEuclideanLin u = u := by
    rw [orthProjMatrix_toEuclideanLin]
    exact Submodule.starProjection_mem_subspace_eq_self ⟨u, hu_mem⟩
  have hq_eq : quadForm (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ) u =
      marginalVar μ u := by
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_def, quadForm_def,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hPu, orthProjMatrix_toEuclideanLin,
      ← inner_starProjection, Submodule.starProjection_mem_subspace_eq_self ⟨u, hu_mem⟩]
  rw [show quadForm (projCovEstEPerp E κ x δ) u - marginalVar μ u =
      ⟪u, (projCovEstEPerp E κ x δ -
        orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ).toEuclideanLin u⟫ by
    rw [← hq_eq, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]]
  have h1 := abs_inner_toEuclideanLin_le_opNorm
    (projCovEstEPerp E κ x δ - orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ) u u
  rw [hu_norm, mul_one, mul_one] at h1; exact h1.trans hx

end Papers.arxiv_2402_08288
