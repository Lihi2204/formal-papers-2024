module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Chen, Johannes Schmidt-Hieber,
   Claire Donnat, Olga Klopp, "Understanding the Effect of GCN Convolutions in Regression
   Tasks", arXiv:2410.20068 (v2), https://arxiv.org/abs/2410.20068v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2410_20068.Defs

/-!
# Bias-Variance Risk Bounds for Deep Linear GCNs and Local Averaging

This module formalizes Section 4 and Appendix A of Chen, Schmidt-Hieber, Donnat, and Klopp
(`arXiv:2410.20068v2`), including second-moment identities for the fixed-design noise model,
the exact bias-variance decomposition for linear graph estimators, the MSE risk upper bounds for
deep linear GraphSAGE and GCN estimators (Theorem 1), open-space and closed existential
counterexamples showing that the literal exponent sign in equation (7) violates the $P = T$ bound
on `SimpleGraph.pathGraph 3`, variance and MSE bounds for the $L$-hop uniform local average
estimator $\mathbf{\overline{f}}_L$ (Theorem 2), and a canonical concrete noise process on
$V \times \mathrm{Bool}$.

## Main declarations

- `Papers.arxiv_2410_20068.expected_normSq_matrix_mul_noise`,
  `expected_normSq_matrix_mul_noise_eq_trace`, `var_matrix_mul_noise_coord_eq_integral_sq`:
  noise variance identity $\mathbb{E}[\|P\bm{\varepsilon}\|_2^2] = \|P\|_F^2 =
  \mathrm{Tr}(P^\top P)$ and coordinate variance link
  $\mathrm{Var}((P\bm{\varepsilon})_i) = \mathbb{E}[(P\bm{\varepsilon})_i^2]$.
- `Papers.arxiv_2410_20068.mse_linear_decomp`, `mse_linear_le`: bias-variance decomposition and
  triangle-inequality bound for $\mathbb{E}[\|W P \mathbf{Y} - \mathbf{f}^*\|_2^2]$.
- `Papers.arxiv_2410_20068.piNorm_graphSageOp_pow_sub_self_le`,
  `euclideanNorm_graphSageOp_pow_sub_self_le`, `euclideanNorm_gcnOp_pow_sub_self_le`: multi-layer
  bias bounds for $S^L$ and $T^L$.
- `Papers.arxiv_2410_20068.biasS`, `biasT`, `thm_main_graphSage`, `thm_main_gcn`: main mean
  squared error bounds for $W S^L \mathbf{Y}$ and $W T^L \mathbf{Y}$.
- `Papers.arxiv_2410_20068.path3Signal`, `counterexample_thm_main_gcn_literal`,
  `counterexample_thm_main_gcn_literal_closed`: explicit counterexamples on
  `SimpleGraph.pathGraph 3` showing that the literal sign in equation (7) fails when
  $\tilde{D}^{1/2}$ is written in place of $\tilde{D}^{-1/2}$.
- `Papers.arxiv_2410_20068.localAvgWeight`, `localAvgCoord`, `localAvgEstimator`,
  `var_localAvgCoord`, `mse_localAvgCoord_le`, `thm_main2`: variance (`Var[...; μ]`) and MSE bound
  for the $L$-hop local average estimator $\mathbf{\overline{f}}_L$.
- `Papers.arxiv_2410_20068.canonicalNoiseMeasure`, `canonicalNoiseVec`,
  `isCenteredUnitUncorrelatedNoise_canonical`: concrete probability space $V \times \mathrm{Bool}$
  witnessing `IsCenteredUnitUncorrelatedNoise`.

## Source correspondence

- `\label{decom-equa}`, `\label{P-inq}` (`camera-ready.tex:153-159`, `379-381`) ->
  `mse_linear_decomp`, `mse_linear_le`
- `\label{thm.main}` (`camera-ready.tex:175-187`) -> `biasS`, `biasT`, `thm_main_graphSage`,
  `thm_main_gcn`, `counterexample_thm_main_gcn_literal`,
  `counterexample_thm_main_gcn_literal_closed`
- `\label{eq.loc_mean}` (`camera-ready.tex:192-199`) -> `localAvgCoord`, `localAvgEstimator`
- `\label{thm.main2}` (`camera-ready.tex:201-207`) -> `var_localAvgCoord`, `thm_main2`
- `\label{induc-bias}`, `\label{var-T}`
  (`camera-ready.tex:383-460`) -> `piNorm_graphSageOp_pow_sub_self_le`,
  `euclideanNorm_graphSageOp_pow_sub_self_le`, `expected_normSq_matrix_mul_noise`,
  `euclideanNorm_gcnOp_pow_sub_self_le`
- `\label{neighbor-L-dis}`, `\label{i-mse}` (`camera-ready.tex:482-491`) ->
  `abs_sub_le_of_mem_closedBallFinset`, `mse_localAvgCoord_le`

## Formalization Notes

See `README.md#formalization-notes` for the degree-normalization discrepancy in equation (7)
(`\label{eq.fiw2}`, `camera-ready.tex:171`) versus Appendix A.1 (`camera-ready.tex:449`).
-/

public section

namespace Papers.arxiv_2410_20068

open Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Matrix.Norms.Frobenius

variable {V Ω : Type*}

section NoiseModel

variable [DecidableEq V] [MeasurableSpace Ω] [Fintype V]

theorem integrable_dotProduct_noise {μ : Measure Ω} [IsFiniteMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (c : V → ℝ) :
    Integrable (fun ω ↦ ∑ j : V, c j * ε ω j) μ :=
  integrable_finsetSum univ fun j _ ↦ (hε.integrable j).const_mul (c j)

theorem integral_dotProduct_noise_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (c : V → ℝ) :
    ∫ ω, (∑ j : V, c j * ε ω j) ∂μ = 0 := by
  rw [integral_finsetSum univ fun j _ ↦ (hε.integrable j).const_mul (c j)]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, hε.mean_zero j, mul_zero]

theorem integrable_mul_dotProduct_noise {μ : Measure Ω} {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (c d : V → ℝ) :
    Integrable (fun ω ↦ (∑ j : V, c j * ε ω j) * (∑ k : V, d k * ε ω k)) μ := by
  have hfun : (fun ω ↦ (∑ j : V, c j * ε ω j) * (∑ k : V, d k * ε ω k)) =
      fun ω ↦ ∑ j : V, ∑ k : V, (c j * d k) * (ε ω j * ε ω k) := by
    ext ω
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun]
  refine integrable_finsetSum univ fun j _ ↦ ?_
  refine integrable_finsetSum univ fun k _ ↦ ?_
  exact (hε.integrable_mul j k).const_mul (c j * d k)

theorem integral_mul_dotProduct_noise {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (c d : V → ℝ) :
    ∫ ω, (∑ j : V, c j * ε ω j) * (∑ k : V, d k * ε ω k) ∂μ = ∑ j : V, c j * d j := by
  have hfun : (fun ω ↦ (∑ j : V, c j * ε ω j) * (∑ k : V, d k * ε ω k)) =
      fun ω ↦ ∑ j : V, ∑ k : V, (c j * d k) * (ε ω j * ε ω k) := by
    ext ω
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum univ fun j _ ↦
    integrable_finsetSum univ fun k _ ↦ (hε.integrable_mul j k).const_mul (c j * d k)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum univ fun k _ ↦ (hε.integrable_mul j k).const_mul (c j * d k)]
  have hinner : ∑ k : V, ∫ ω, c j * d k * (ε ω j * ε ω k) ∂μ =
      ∑ k : V, if j = k then c j * d k else 0 := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hε.cov_eq j k]
    split_ifs <;> ring
  rw [hinner]
  simp

theorem integrable_add_dotProduct_noise_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε) (a : ℝ) (c : V → ℝ) :
    Integrable (fun ω ↦ (a + ∑ j : V, c j * ε ω j) ^ 2) μ := by
  have hfun : (fun ω ↦ (a + ∑ j : V, c j * ε ω j) ^ 2) =
      fun ω ↦ (a ^ 2 + 2 * a * ∑ j : V, c j * ε ω j) +
        (∑ j : V, c j * ε ω j) * (∑ k : V, c k * ε ω k) := by
    ext ω
    ring
  rw [hfun]
  exact ((integrable_const (a ^ 2)).add
    ((integrable_dotProduct_noise hε c).const_mul (2 * a))).add
    (integrable_mul_dotProduct_noise hε c c)

/-- Second-moment decomposition for an affine functional of centered, uncorrelated, unit-variance
noise: $\mathbb{E}[(a + \sum_j c_j \varepsilon_j)^2] = a^2 + \sum_j c_j^2$. -/
theorem integral_add_dotProduct_noise_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε) (a : ℝ) (c : V → ℝ) :
    ∫ ω, (a + ∑ j : V, c j * ε ω j) ^ 2 ∂μ = a ^ 2 + ∑ j : V, (c j) ^ 2 := by
  have hfun : (fun ω ↦ (a + ∑ j : V, c j * ε ω j) ^ 2) =
      fun ω ↦ (a ^ 2 + 2 * a * ∑ j : V, c j * ε ω j) +
        (∑ j : V, c j * ε ω j) * (∑ k : V, c k * ε ω k) := by
    ext ω
    ring
  have hint1 : Integrable (fun _ : Ω ↦ a ^ 2) μ := integrable_const (a ^ 2)
  have hint2 : Integrable (fun ω ↦ 2 * a * ∑ j : V, c j * ε ω j) μ :=
    (integrable_dotProduct_noise hε c).const_mul (2 * a)
  have hint12 : Integrable (fun ω ↦ a ^ 2 + 2 * a * ∑ j : V, c j * ε ω j) μ :=
    hint1.add hint2
  have hint3 : Integrable (fun ω ↦ (∑ j : V, c j * ε ω j) * (∑ k : V, c k * ε ω k)) μ :=
    integrable_mul_dotProduct_noise hε c c
  rw [hfun, integral_add hint12 hint3, integral_add hint1 hint2, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_dotProduct_noise_eq_zero hε c, mul_zero,
    add_zero, integral_mul_dotProduct_noise hε c c]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  ring

theorem integral_dotProduct_noise_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε) (c : V → ℝ) :
    ∫ ω, (∑ j : V, c j * ε ω j) ^ 2 ∂μ = ∑ j : V, (c j) ^ 2 := by
  simpa using integral_add_dotProduct_noise_sq hε 0 c

/-- Node-level variance identity $\mathbb{E}[(P\bm{\varepsilon})_i^2] = \sum_j P_{ij}^2$ for any
matrix $P \in \mathbb{R}^{V \times V}$. -/
theorem expected_matrix_mul_noise_coord_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε)
    (P : Matrix V V ℝ) (i : V) :
    ∫ ω, ((P *ᵥ ε ω) i) ^ 2 ∂μ = ∑ j : V, (P i j) ^ 2 := by
  simpa [mulVec, dotProduct] using integral_dotProduct_noise_sq hε (fun j ↦ P i j)

theorem integrable_matrix_mul_noise_coord_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε)
    (P : Matrix V V ℝ) (i : V) :
    Integrable (fun ω ↦ ((P *ᵥ ε ω) i) ^ 2) μ := by
  simpa [mulVec, dotProduct] using integrable_add_dotProduct_noise_sq hε 0 (fun j ↦ P i j)

/-- Since $\bm{\varepsilon}$ is centered, $\mathrm{Var}((P\bm{\varepsilon})_i) =
\mathbb{E}[(P\bm{\varepsilon})_i^2]$. -/
theorem var_matrix_mul_noise_coord_eq_integral_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε)
    (P : Matrix V V ℝ) (i : V) :
    Var[fun ω ↦ (P *ᵥ ε ω) i; μ] = ∫ ω, ((P *ᵥ ε ω) i) ^ 2 ∂μ := by
  refine variance_of_integral_eq_zero
    (memLp_mulVec P hε.memLp i).aestronglyMeasurable.aemeasurable ?_
  simpa [mulVec, dotProduct] using integral_dotProduct_noise_eq_zero hε (fun j ↦ P i j)

/-- Expected squared norm identity
$\mathbb{E}[\|P\bm{\varepsilon}\|_2^2] = \|P\|_F^2$. -/
theorem expected_normSq_matrix_mul_noise {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε) (P : Matrix V V ℝ) :
    ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ = ‖P‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum univ fun i _ ↦ integrable_matrix_mul_noise_coord_sq hε P i,
    frob_norm_sq_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  exact expected_matrix_mul_noise_coord_sq hε P i

/-- Trace form of the expected squared norm identity
$\mathbb{E}[\|P\bm{\varepsilon}\|_2^2] = \mathrm{Tr}(P^\top P)$.
-/
theorem expected_normSq_matrix_mul_noise_eq_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε) (P : Matrix V V ℝ) :
    ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ = trace (Pᵀ * P) := by
  rw [expected_normSq_matrix_mul_noise hε P, frob_norm_sq_eq_trace]

/-- Exact bias-variance decomposition for a linear matrix estimator $W P \mathbf{Y}$:
$\mathbb{E}[\|W P \mathbf{Y} - \mathbf{f}^*\|_2^2] =
\|(W P - I_n)\mathbf{f}^*\|_2^2 + W^2 \mathbb{E}[\|P\bm{\varepsilon}\|_2^2]$. -/
theorem mse_linear_decomp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε)
    (P : Matrix V V ℝ) (W : ℝ) (fStar : V → ℝ) :
    ∫ ω, ‖WithLp.toLp 2 (W • (P *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2 ∂μ =
      ‖WithLp.toLp 2 ((W • P - 1) *ᵥ fStar)‖ ^ 2 +
        W ^ 2 * ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ := by
  have hcoord : ∀ (ω : Ω) (i : V),
      (W • (P *ᵥ responseVec fStar ε ω) - fStar) i =
        ((W • P - 1) *ᵥ fStar) i + ∑ j : V, (W * P i j) * ε ω j := by
    intro ω i
    have hresp : responseVec fStar ε ω = fStar + ε ω := by rw [responseVec_def]
    rw [hresp, mulVec_add, smul_add, sub_mulVec, smul_mulVec, one_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      mul_sum]
    ring_nf
  have hint : ∀ i : V,
      Integrable (fun ω ↦ ((W • (P *ᵥ responseVec fStar ε ω) - fStar) i) ^ 2) μ := by
    intro i
    simp_rw [hcoord _ i]
    exact integrable_add_dotProduct_noise_sq hε (((W • P - 1) *ᵥ fStar) i) (fun j ↦ W * P i j)
  rw [expected_normSq_matrix_mul_noise hε P, frob_norm_sq_eq_sum]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum univ fun i _ ↦ hint i]
  have hsum : ∑ i : V, ∫ ω, ((W • (P *ᵥ responseVec fStar ε ω) - fStar) i) ^ 2 ∂μ =
      ∑ i : V, ((((W • P - 1) *ᵥ fStar) i) ^ 2 + W ^ 2 * ∑ j : V, (P i j) ^ 2) := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp_rw [hcoord _ i]
    rw [integral_add_dotProduct_noise_sq hε (((W • P - 1) *ᵥ fStar) i) (fun j ↦ W * P i j)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, sum_add_distrib, ← mul_sum]

/-- Triangle-inequality upper bound on the mean squared error of $W P \mathbf{Y}$:
$\mathbb{E}[\|W P \mathbf{Y} - \mathbf{f}^*\|_2^2] \le
(|W| \cdot \|(P - I_n)\mathbf{f}^*\|_2 + |1 - W| \cdot \|\mathbf{f}^*\|_2)^2 +
W^2 \mathbb{E}[\|P\bm{\varepsilon}\|_2^2]$. -/
theorem mse_linear_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → V → ℝ} (hε : IsCenteredUnitUncorrelatedNoise μ ε)
    (P : Matrix V V ℝ) (W : ℝ) (fStar : V → ℝ) :
    ∫ ω, ‖WithLp.toLp 2 (W • (P *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2 ∂μ ≤
      (|W| * ‖WithLp.toLp 2 ((P - 1) *ᵥ fStar)‖ + |1 - W| * ‖WithLp.toLp 2 fStar‖) ^ 2 +
        W ^ 2 * ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ := by
  rw [mse_linear_decomp hε P W fStar]
  refine add_le_add_left ?_ _
  have hsplit : (W • P - 1) *ᵥ fStar = W • ((P - 1) *ᵥ fStar) + (W - 1) • fStar := by
    ext i
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, one_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htri : ‖WithLp.toLp 2 ((W • P - 1) *ᵥ fStar)‖ ≤
      |W| * ‖WithLp.toLp 2 ((P - 1) *ᵥ fStar)‖ + |1 - W| * ‖WithLp.toLp 2 fStar‖ := by
    have htolp : WithLp.toLp 2 ((W • P - 1) *ᵥ fStar) =
        W • WithLp.toLp 2 ((P - 1) *ᵥ fStar) + (W - 1) • WithLp.toLp 2 fStar := by
      ext i
      exact congrFun hsplit i
    rw [htolp]
    calc
      ‖W • WithLp.toLp 2 ((P - 1) *ᵥ fStar) + (W - 1) • WithLp.toLp 2 fStar‖
        ≤ ‖W • WithLp.toLp 2 ((P - 1) *ᵥ fStar)‖ + ‖(W - 1) • WithLp.toLp 2 fStar‖ :=
          norm_add_le _ _
      _ = |W| * ‖WithLp.toLp 2 ((P - 1) *ᵥ fStar)‖ + |1 - W| * ‖WithLp.toLp 2 fStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

end NoiseModel

section MainTheorem1

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum of augmented node degrees $\sum_{i \in V} (d_i + 1) = 2|\mathcal{E}| + |V|$
(`camera-ready.tex:454-456`). -/
theorem sum_deg_add_one_eq_twice_card_edges_add_card :
    ∑ i : V, ((G.degree i : ℝ) + 1) =
      2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) := by
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The GraphSAGE bias proxy
$\mathrm{Bias}_S(L, W) = |W| \cdot L\Delta + \frac{|1 - W|}{\sqrt{n}} \|\mathbf{f}^*\|_2$. -/
noncomputable def biasS (fStar : V → ℝ) (Δ : ℝ) (L : ℕ) (W : ℝ) : ℝ :=
  |W| * (L : ℝ) * Δ + |1 - W| / Real.sqrt (Fintype.card V) * ‖WithLp.toLp 2 fStar‖

theorem biasS_def (fStar : V → ℝ) (Δ : ℝ) (L : ℕ) (W : ℝ) :
    biasS fStar Δ L W =
      |W| * (L : ℝ) * Δ + |1 - W| / Real.sqrt (Fintype.card V) * ‖WithLp.toLp 2 fStar‖ := by
  rfl

/-- The GCN bias proxy
$\mathrm{Bias}_T(L, W) = |W| \cdot L\Delta \sqrt{\frac{2|\mathcal{E}|}{n} + 1} +
\frac{|1 - W|}{\sqrt{n}} \|\mathbf{f}^*\|_2$. -/
noncomputable def biasT (fStar : V → ℝ) (Δ : ℝ) (L : ℕ) (W : ℝ) : ℝ :=
  |W| * (L : ℝ) * Δ *
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1) +
    |1 - W| / Real.sqrt (Fintype.card V) * ‖WithLp.toLp 2 fStar‖

theorem biasT_def (fStar : V → ℝ) (Δ : ℝ) (L : ℕ) (W : ℝ) :
    biasT G fStar Δ L W =
      |W| * (L : ℝ) * Δ *
          Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1) +
        |1 - W| / Real.sqrt (Fintype.card V) * ‖WithLp.toLp 2 fStar‖ := by
  rfl

variable [DecidableEq V]

/-- Single-layer GraphSAGE supremum bias bound $\|S\mathbf{f}^* - \mathbf{f}^*\|_\infty \le \Delta$
(`camera-ready.tex:411-415`). -/
theorem piNorm_graphSageOp_sub_self_le {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) :
    ‖graphSageOp G *ᵥ fStar - fStar‖ ≤ Δ := by
  rw [pi_norm_le_iff_of_nonneg hΔ]
  intro i
  rw [Real.norm_eq_abs, graphSageOp_mulVec_sub_self]
  have hpos : (0 : ℝ) < (G.degree i : ℝ) + 1 := by positivity
  calc
    |∑ j ∈ G.neighborFinset i, (fStar j - fStar i) / ((G.degree i : ℝ) + 1)|
      ≤ ∑ j ∈ G.neighborFinset i, |(fStar j - fStar i) / ((G.degree i : ℝ) + 1)| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ G.neighborFinset i, |fStar i - fStar j| / ((G.degree i : ℝ) + 1) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [abs_div, abs_sub_comm, abs_of_pos hpos]
    _ ≤ ∑ _j ∈ G.neighborFinset i, Δ / ((G.degree i : ℝ) + 1) := by
        refine sum_le_sum fun j hj ↦ ?_
        exact div_le_div_of_nonneg_right
          ((isGraphSageSmooth_def G fStar Δ).mp hsmooth i j ((G.mem_neighborFinset i j).mp hj))
          (le_of_lt hpos)
    _ = (G.degree i : ℝ) * (Δ / ((G.degree i : ℝ) + 1)) := by
        simp [G.card_neighborFinset_eq_degree]
    _ ≤ Δ := by
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith

/-- Multi-layer GraphSAGE supremum bias bound
$\|S^L \mathbf{f}^* - \mathbf{f}^*\|_\infty \le L\Delta$. -/
theorem piNorm_graphSageOp_pow_sub_self_le {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) :
    ‖(graphSageOp G ^ L) *ᵥ fStar - fStar‖ ≤ (L : ℝ) * Δ := by
  induction L with
  | zero =>
    have hzero : (graphSageOp G ^ 0) *ᵥ fStar - fStar = 0 := by simp
    rw [hzero, Nat.cast_zero, zero_mul, norm_zero]
  | succ L ih =>
    have hsplit : (graphSageOp G ^ (L + 1)) *ᵥ fStar - fStar =
        graphSageOp G *ᵥ ((graphSageOp G ^ L) *ᵥ fStar - fStar) +
          (graphSageOp G *ᵥ fStar - fStar) := by
      rw [pow_succ', ← mulVec_mulVec, mulVec_sub, sub_add_sub_cancel]
    rw [hsplit, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (norm_add_le _ _).trans
      (add_le_add ((pi_norm_graphSageOp_mulVec_le G _).trans ih)
        (piNorm_graphSageOp_sub_self_le G hsmooth hΔ))

/-- Multi-layer GraphSAGE Euclidean bias bound
$\|S^L \mathbf{f}^* - \mathbf{f}^*\|_2 \le \sqrt{n}\, L\Delta$. -/
theorem euclideanNorm_graphSageOp_pow_sub_self_le {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) :
    ‖WithLp.toLp 2 ((graphSageOp G ^ L) *ᵥ fStar - fStar)‖ ≤
      Real.sqrt (Fintype.card V) * ((L : ℝ) * Δ) :=
  (euclidean_norm_le_sqrt_card_mul_pi_norm _).trans
    (mul_le_mul_of_nonneg_left (piNorm_graphSageOp_pow_sub_self_le G hsmooth hΔ L)
      (Real.sqrt_nonneg _))

/-- Multi-layer GCN Euclidean bias bound
$\|T^L \mathbf{f}^* - \mathbf{f}^*\|_2 \le \sqrt{2|\mathcal{E}| + n}\, L\Delta$.
-/
theorem euclideanNorm_gcnOp_pow_sub_self_le {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGCNSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) :
    ‖WithLp.toLp 2 ((gcnOp G ^ L) *ᵥ fStar - fStar)‖ ≤
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) * ((L : ℝ) * Δ) := by
  set g := augDegInvSqrt G *ᵥ fStar
  set u := ((graphSageOp G ^ L) - 1) *ᵥ g
  have hu : u = (graphSageOp G ^ L) *ᵥ g - g := by
    change (graphSageOp G ^ L - 1) *ᵥ g = _
    rw [sub_mulVec, one_mulVec]
  have hgsmooth : IsGraphSageSmooth G g Δ :=
    (isGCNSmooth_iff_isGraphSageSmooth_augDegInvSqrt G fStar Δ).mp hsmooth
  have hu_inf : ‖u‖ ≤ (L : ℝ) * Δ := by
    rw [hu]
    exact piNorm_graphSageOp_pow_sub_self_le G hgsmooth hΔ L
  have hsq : ‖WithLp.toLp 2 ((gcnOp G ^ L) *ᵥ fStar - fStar)‖ ^ 2 ≤
      (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) * ((L : ℝ) * Δ) ^ 2 := by
    rw [gcnOp_pow_mulVec_sub_self]
    calc
      ‖WithLp.toLp 2 (augDegSqrt G *ᵥ u)‖ ^ 2
        = ∑ i : V, (Real.sqrt ((G.degree i : ℝ) + 1) * u i) ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq]
      _ = ∑ i : V, ((G.degree i : ℝ) + 1) * (u i) ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ ∑ i : V, ((G.degree i : ℝ) + 1) * ((L : ℝ) * Δ) ^ 2 := by
          refine sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sq_abs (u i), ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u i).trans hu_inf) 2
      _ = (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) * ((L : ℝ) * Δ) ^ 2 := by
          rw [← sum_mul, sum_deg_add_one_eq_twice_card_edges_add_card]
  have hLΔ : 0 ≤ (L : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg L) hΔ
  have hdeg : 0 ≤ 2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 ((gcnOp G ^ L) *ᵥ fStar - fStar))),
    ← Real.sqrt_sq hLΔ, ← Real.sqrt_mul hdeg]
  exact Real.sqrt_le_sqrt hsq

/-- Mean squared error bound for the depth-$L$ linear GraphSAGE estimator $W S^L \mathbf{Y}$:
$\frac{1}{n}\mathbb{E}[\|W S^L \mathbf{Y} - \mathbf{f}^*\|_2^2] \le
\mathrm{Bias}_S^2(L, W) + W^2 \frac{\|S^L\|_F^2}{n}$ (`\label{thm.main}`, Part 1). -/
theorem thm_main_graphSage [Nonempty V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) (W : ℝ) :
    (1 / (Fintype.card V : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (W • ((graphSageOp G ^ L) *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2
          ∂μ ≤
      (biasS fStar Δ L W) ^ 2 +
        W ^ 2 * (‖graphSageOp G ^ L‖ ^ 2 / (Fintype.card V : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnsqrt : Real.sqrt (Fintype.card V) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  have hmse := mse_linear_le hε (graphSageOp G ^ L) W fStar
  rw [expected_normSq_matrix_mul_noise hε (graphSageOp G ^ L)] at hmse
  have hbias : ‖WithLp.toLp 2 ((graphSageOp G ^ L - 1) *ᵥ fStar)‖ ≤
      Real.sqrt (Fintype.card V) * ((L : ℝ) * Δ) := by
    rw [sub_mulVec, one_mulVec]
    exact euclideanNorm_graphSageOp_pow_sub_self_le G hsmooth hΔ L
  have hterm : |W| * ‖WithLp.toLp 2 ((graphSageOp G ^ L - 1) *ᵥ fStar)‖ +
        |1 - W| * ‖WithLp.toLp 2 fStar‖ ≤
      Real.sqrt (Fintype.card V) * biasS fStar Δ L W := by
    have hmul : |W| * ‖WithLp.toLp 2 ((graphSageOp G ^ L - 1) *ᵥ fStar)‖ ≤
        |W| * (Real.sqrt (Fintype.card V) * ((L : ℝ) * Δ)) :=
      mul_le_mul_of_nonneg_left hbias (abs_nonneg W)
    have heq : |W| * (Real.sqrt (Fintype.card V) * ((L : ℝ) * Δ)) +
          |1 - W| * ‖WithLp.toLp 2 fStar‖ =
        Real.sqrt (Fintype.card V) * biasS fStar Δ L W := by
      rw [biasS_def]
      field_simp [hnsqrt]
    linarith
  have hpos : 0 ≤ |W| * ‖WithLp.toLp 2 ((graphSageOp G ^ L - 1) *ᵥ fStar)‖ +
      |1 - W| * ‖WithLp.toLp 2 fStar‖ :=
    add_nonneg (mul_nonneg (abs_nonneg W) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hsq : (|W| * ‖WithLp.toLp 2 ((graphSageOp G ^ L - 1) *ᵥ fStar)‖ +
        |1 - W| * ‖WithLp.toLp 2 fStar‖) ^ 2 ≤
      (Fintype.card V : ℝ) * (biasS fStar Δ L W) ^ 2 := by
    calc
      (|W| * ‖WithLp.toLp 2 ((graphSageOp G ^ L - 1) *ᵥ fStar)‖ +
          |1 - W| * ‖WithLp.toLp 2 fStar‖) ^ 2
        ≤ (Real.sqrt (Fintype.card V) * biasS fStar Δ L W) ^ 2 :=
          pow_le_pow_left₀ hpos hterm 2
      _ = (Fintype.card V : ℝ) * (biasS fStar Δ L W) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hn)]
  calc
    (1 / (Fintype.card V : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (W • ((graphSageOp G ^ L) *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2 ∂μ
      ≤ (1 / (Fintype.card V : ℝ)) *
          (((Fintype.card V : ℝ) * (biasS fStar Δ L W) ^ 2) +
            W ^ 2 * ‖graphSageOp G ^ L‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (by linarith [hmse, hsq]) (by positivity)
    _ = (biasS fStar Δ L W) ^ 2 +
          W ^ 2 * (‖graphSageOp G ^ L‖ ^ 2 / (Fintype.card V : ℝ)) := by
        field_simp [ne_of_gt hn]

/-- Mean squared error bound for the depth-$L$ linear GCN estimator $W T^L \mathbf{Y}$:
$\frac{1}{n}\mathbb{E}[\|W T^L \mathbf{Y} - \mathbf{f}^*\|_2^2] \le
\mathrm{Bias}_T^2(L, W) + W^2 \frac{\|T^L\|_F^2}{n}$ (`\label{thm.main}`, Part 2). -/
theorem thm_main_gcn [Nonempty V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGCNSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) (W : ℝ) :
    (1 / (Fintype.card V : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (W • ((gcnOp G ^ L) *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2 ∂μ ≤
      (biasT G fStar Δ L W) ^ 2 +
        W ^ 2 * (‖gcnOp G ^ L‖ ^ 2 / (Fintype.card V : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnsqrt : Real.sqrt (Fintype.card V) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  have hmse := mse_linear_le hε (gcnOp G ^ L) W fStar
  rw [expected_normSq_matrix_mul_noise hε (gcnOp G ^ L)] at hmse
  have hbias : ‖WithLp.toLp 2 ((gcnOp G ^ L - 1) *ᵥ fStar)‖ ≤
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) * ((L : ℝ) * Δ) := by
    rw [sub_mulVec, one_mulVec]
    exact euclideanNorm_gcnOp_pow_sub_self_le G hsmooth hΔ L
  have hsqrt_split : Real.sqrt (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) =
      Real.sqrt (Fintype.card V) *
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) + 1) := by
    rw [← Real.sqrt_mul (le_of_lt hn)]
    congr 1
    field_simp [ne_of_gt hn]
  have hterm : |W| * ‖WithLp.toLp 2 ((gcnOp G ^ L - 1) *ᵥ fStar)‖ +
        |1 - W| * ‖WithLp.toLp 2 fStar‖ ≤
      Real.sqrt (Fintype.card V) * biasT G fStar Δ L W := by
    have hmul : |W| * ‖WithLp.toLp 2 ((gcnOp G ^ L - 1) *ᵥ fStar)‖ ≤
        |W| * (Real.sqrt (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) *
          ((L : ℝ) * Δ)) :=
      mul_le_mul_of_nonneg_left hbias (abs_nonneg W)
    have heq : |W| * (Real.sqrt (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) *
          ((L : ℝ) * Δ)) + |1 - W| * ‖WithLp.toLp 2 fStar‖ =
        Real.sqrt (Fintype.card V) * biasT G fStar Δ L W := by
      rw [hsqrt_split, biasT_def]
      field_simp [hnsqrt]
    linarith
  have hpos : 0 ≤ |W| * ‖WithLp.toLp 2 ((gcnOp G ^ L - 1) *ᵥ fStar)‖ +
      |1 - W| * ‖WithLp.toLp 2 fStar‖ :=
    add_nonneg (mul_nonneg (abs_nonneg W) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hsq : (|W| * ‖WithLp.toLp 2 ((gcnOp G ^ L - 1) *ᵥ fStar)‖ +
        |1 - W| * ‖WithLp.toLp 2 fStar‖) ^ 2 ≤
      (Fintype.card V : ℝ) * (biasT G fStar Δ L W) ^ 2 := by
    calc
      (|W| * ‖WithLp.toLp 2 ((gcnOp G ^ L - 1) *ᵥ fStar)‖ +
          |1 - W| * ‖WithLp.toLp 2 fStar‖) ^ 2
        ≤ (Real.sqrt (Fintype.card V) * biasT G fStar Δ L W) ^ 2 :=
          pow_le_pow_left₀ hpos hterm 2
      _ = (Fintype.card V : ℝ) * (biasT G fStar Δ L W) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hn)]
  calc
    (1 / (Fintype.card V : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (W • ((gcnOp G ^ L) *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2 ∂μ
      ≤ (1 / (Fintype.card V : ℝ)) *
          (((Fintype.card V : ℝ) * (biasT G fStar Δ L W) ^ 2) +
            W ^ 2 * ‖gcnOp G ^ L‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (by linarith [hmse, hsq]) (by positivity)
    _ = (biasT G fStar Δ L W) ^ 2 +
          W ^ 2 * (‖gcnOp G ^ L‖ ^ 2 / (Fintype.card V : ℝ)) := by
        field_simp [ne_of_gt hn]

end MainTheorem1

section CounterexampleLiteralSmoothness

private theorem path3Graph_degree_zero : (pathGraph 3).degree 0 = 1 := by
  decide

private theorem path3Graph_degree_one : (pathGraph 3).degree 1 = 2 := by
  decide

private theorem path3Graph_degree_two : (pathGraph 3).degree 2 = 1 := by
  decide

private theorem path3Graph_card_edgeFinset : (pathGraph 3).edgeFinset.card = 2 := by
  decide

private theorem path3Graph_augAdj_zero_zero :
    (pathGraph 3 |>.withLoops Set.univ).adjMatrix ℝ 0 0 = 1 := by
  simp

private theorem path3Graph_augAdj_zero_one :
    (pathGraph 3 |>.withLoops Set.univ).adjMatrix ℝ 0 1 = 1 := by
  have hadj : (pathGraph 3).Adj 0 1 := by decide
  rw [augAdjMatrix_of_ne (pathGraph 3) (by decide : (0 : Fin 3) ≠ 1)]
  simp [hadj]

private theorem path3Graph_augAdj_zero_two :
    (pathGraph 3 |>.withLoops Set.univ).adjMatrix ℝ 0 2 = 0 := by
  have hnotadj : ¬(pathGraph 3).Adj 0 2 := by decide
  rw [augAdjMatrix_of_ne (pathGraph 3) (by decide : (0 : Fin 3) ≠ 2)]
  simp [hnotadj]

/-- The signal $f_i^* = (d_i + 1)^{-1/2}$ on `SimpleGraph.pathGraph 3`, satisfying
$\sqrt{d_i + 1}\, f_i^* = 1$ for every vertex $i \in \mathrm{Fin}\, 3$. -/
noncomputable def path3Signal (i : Fin 3) : ℝ :=
  (Real.sqrt (((pathGraph 3).degree i : ℝ) + 1))⁻¹

theorem path3Signal_def (i : Fin 3) :
    path3Signal i = (Real.sqrt (((pathGraph 3).degree i : ℝ) + 1))⁻¹ := by
  rfl

theorem sqrt_mul_path3Signal (i : Fin 3) :
    Real.sqrt (((pathGraph 3).degree i : ℝ) + 1) * path3Signal i = 1 := by
  rw [path3Signal_def]
  exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

/-- The signal `path3Signal` satisfies the literal equation for every
$\Delta \ge 0$ since $\sqrt{d_i + 1}\, f_i^* - \sqrt{d_j + 1}\, f_j^* = 1 - 1 = 0$. -/
theorem isGCNSmoothLiteral_path3Signal {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsGCNSmoothLiteral (pathGraph 3) path3Signal Δ := by
  rw [isGCNSmoothLiteral_def]
  intro i j _
  rw [sqrt_mul_path3Signal, sqrt_mul_path3Signal, sub_self, abs_zero]
  exact hΔ

/-- Counterexample showing that under the literal condition `IsGCNSmoothLiteral` from equation,
the $P = T$ inequality in Theorem 1 fails on `SimpleGraph.pathGraph 3` for $L = 1$, $W = 1$, and
$\Delta = 1 / 30 > 0$. -/
theorem counterexample_thm_main_gcn_literal [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → Fin 3 → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) :
    IsGCNSmoothLiteral (pathGraph 3) path3Signal (1 / 30 : ℝ) ∧ (0 : ℝ) < 1 / 30 ∧
      ¬((1 / (Fintype.card (Fin 3) : ℝ)) *
          ∫ ω, ‖WithLp.toLp 2 ((1 : ℝ) • ((gcnOp (pathGraph 3) ^ 1) *ᵥ
            responseVec path3Signal ε ω) - path3Signal)‖ ^ 2 ∂μ ≤
        (biasT (pathGraph 3) path3Signal (1 / 30 : ℝ) 1 1) ^ 2 +
          (1 : ℝ) ^ 2 * (‖gcnOp (pathGraph 3) ^ 1‖ ^ 2 / (Fintype.card (Fin 3) : ℝ))) := by
  refine ⟨isGCNSmoothLiteral_path3Signal (by norm_num), by norm_num, ?_⟩
  rw [mse_linear_decomp hε (gcnOp (pathGraph 3) ^ 1) 1 path3Signal,
    expected_normSq_matrix_mul_noise hε (gcnOp (pathGraph 3) ^ 1)]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hbiasT_sq : (biasT (pathGraph 3) path3Signal (1 / 30 : ℝ) 1 1) ^ 2 = 7 / 2700 := by
    rw [biasT_def, path3Graph_card_edgeFinset, hcard]
    have hpos : (0 : ℝ) ≤ 2 * (2 : ℝ) / 3 + 1 := by norm_num
    simp only [Nat.cast_one, Nat.cast_ofNat, sub_self, abs_zero, abs_one, zero_div, zero_mul,
      add_zero]
    rw [mul_pow, Real.sq_sqrt hpos]
    norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcoord0 : (((1 : ℝ) • (gcnOp (pathGraph 3) ^ 1) - 1) *ᵥ path3Signal) 0 =
      -(1 / (6 * Real.sqrt 2)) := by
    rw [pow_one, one_smul, sub_mulVec, one_mulVec]
    change (gcnOp (pathGraph 3) *ᵥ path3Signal) 0 - path3Signal 0 = -(1 / (6 * Real.sqrt 2))
    rw [mulVec, dotProduct, Fin.sum_univ_three, gcnOp_apply, gcnOp_apply, gcnOp_apply,
      path3Graph_augAdj_zero_zero, path3Graph_augAdj_zero_one, path3Graph_augAdj_zero_two,
      path3Signal_def, path3Signal_def, path3Signal_def,
      path3Graph_degree_zero, path3Graph_degree_one, path3Graph_degree_two]
    have hnum1 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    have hnum2 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [hnum1, hnum2, hsq2]
    have hterm2 : 1 / (Real.sqrt 2 * Real.sqrt 3) * (Real.sqrt 3)⁻¹ = 1 / (3 * Real.sqrt 2) := by
      calc
        1 / (Real.sqrt 2 * Real.sqrt 3) * (Real.sqrt 3)⁻¹
          = (Real.sqrt 2)⁻¹ * ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) := by ring
        _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 3 * Real.sqrt 3)⁻¹ := by rw [← mul_inv]
        _ = 1 / (3 * Real.sqrt 2) := by
            rw [hsq3]
            ring
    rw [hterm2]
    ring
  have hnorm_ge :
      1 / 72 ≤ ‖WithLp.toLp 2 (((1 : ℝ) • (gcnOp (pathGraph 3) ^ 1) - 1) *ᵥ path3Signal)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0sq :
        ((((1 : ℝ) • (gcnOp (pathGraph 3) ^ 1) - 1) *ᵥ path3Signal) 0) ^ 2 = 1 / 72 := by
      rw [hcoord0]
      have h6sq : (6 * Real.sqrt 2) ^ 2 = 72 := by
        calc
          (6 * Real.sqrt 2) ^ 2 = 36 * (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = 72 := by rw [hsq2]; norm_num
      rw [neg_sq, div_pow, one_pow, h6sq]
    have h1nonneg :
        0 ≤ ((((1 : ℝ) • (gcnOp (pathGraph 3) ^ 1) - 1) *ᵥ path3Signal) 1) ^ 2 := sq_nonneg _
    have h2nonneg :
        0 ≤ ((((1 : ℝ) • (gcnOp (pathGraph 3) ^ 1) - 1) *ᵥ path3Signal) 2) ^ 2 := sq_nonneg _
    linarith
  rw [hcard, hbiasT_sq]
  linarith

end CounterexampleLiteralSmoothness

section LocalAverageAndMainTheorem2

variable [Fintype V] (G : SimpleGraph V)

/-- Path-distance signal difference bound: if $|f_u^* - f_v^*| \le \Delta$ along every edge, then
for any $j \in \mathcal{N}^L(i)$, $|f_i^* - f_j^*| \le L\Delta$. -/
theorem abs_sub_le_of_mem_closedBallFinset {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) :
    ∀ (L : ℕ) {i j : V}, j ∈ G.closedBallFinset i L → |fStar i - fStar j| ≤ (L : ℝ) * Δ
  | 0, i, j, hj => by
    rw [SimpleGraph.closedBallFinset_zero, mem_singleton] at hj
    subst hj
    simp
  | L + 1, i, j, hj => by
    rcases (mem_closedBallFinset_succ_iff G).mp hj with ⟨u, hu, hadj⟩
    rw [SimpleGraph.withLoops_adj] at hadj
    rcases hadj with ⟨rfl, _⟩ | hadj
    · calc
        |fStar i - fStar u| ≤ (L : ℝ) * Δ :=
          abs_sub_le_of_mem_closedBallFinset hsmooth hΔ L hu
        _ ≤ ((L + 1 : ℕ) : ℝ) * Δ := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith
    · calc
        |fStar i - fStar j| = |(fStar i - fStar u) + (fStar u - fStar j)| := by ring_nf
        _ ≤ |fStar i - fStar u| + |fStar u - fStar j| := abs_add_le _ _
        _ ≤ (L : ℝ) * Δ + Δ :=
          add_le_add (abs_sub_le_of_mem_closedBallFinset hsmooth hΔ L hu)
            ((isGraphSageSmooth_def G fStar Δ).mp hsmooth u j hadj)
        _ = ((L + 1 : ℕ) : ℝ) * Δ := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The uniform $L$-hop local averaging weight
$|\mathcal{N}^L(i)|^{-1} \mathbf{1}_{j \in \mathcal{N}^L(i)}$. -/
noncomputable def localAvgWeight (L : ℕ) (i j : V) : ℝ := by
  classical exact if j ∈ G.closedBallFinset i L then ((G.closedBallFinset i L).card : ℝ)⁻¹ else 0

theorem localAvgWeight_def (L : ℕ) (i j : V) :
    localAvgWeight G L i j =
      by classical exact if j ∈ G.closedBallFinset i L then
        ((G.closedBallFinset i L).card : ℝ)⁻¹ else 0 := by
  rfl

theorem sum_localAvgWeight (L : ℕ) (i : V) : ∑ j : V, localAvgWeight G L i j = 1 := by
  classical
  simp only [localAvgWeight_def]
  rw [← sum_subset (subset_univ (G.closedBallFinset i L))]
  · have hcongr : ∑ j ∈ G.closedBallFinset i L,
        (if j ∈ G.closedBallFinset i L then ((G.closedBallFinset i L).card : ℝ)⁻¹ else 0) =
        ∑ _j ∈ G.closedBallFinset i L, ((G.closedBallFinset i L).card : ℝ)⁻¹ := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp [hj]
    rw [hcongr, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (card_closedBallFinset_cast_ne_zero G L i)
  · intro j _ hj
    simp [hj]

theorem sum_localAvgWeight_sq (L : ℕ) (i : V) :
    ∑ j : V, (localAvgWeight G L i j) ^ 2 = ((G.closedBallFinset i L).card : ℝ)⁻¹ := by
  classical
  simp only [localAvgWeight_def]
  rw [← sum_subset (subset_univ (G.closedBallFinset i L))]
  · have hcongr : ∑ j ∈ G.closedBallFinset i L,
        (if j ∈ G.closedBallFinset i L then ((G.closedBallFinset i L).card : ℝ)⁻¹ else 0) ^ 2 =
        ∑ _j ∈ G.closedBallFinset i L, (((G.closedBallFinset i L).card : ℝ)⁻¹) ^ 2 := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp [hj]
    rw [hcongr, sum_const, nsmul_eq_mul, sq, ← mul_assoc,
      mul_inv_cancel₀ (card_closedBallFinset_cast_ne_zero G L i), one_mul]
  · intro j _ hj
    simp [hj]

/-- Coordinate $\overline{f}_{L, i} = |\mathcal{N}^L(i)|^{-1} \sum_{j \in \mathcal{N}^L(i)} Y_j$ of
the $L$-hop local average estimator. -/
noncomputable def localAvgCoord (L : ℕ) (y : V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ G.closedBallFinset i L, y j) / ((G.closedBallFinset i L).card : ℝ)

theorem localAvgCoord_def (L : ℕ) (y : V → ℝ) (i : V) :
    localAvgCoord G L y i =
      (∑ j ∈ G.closedBallFinset i L, y j) / ((G.closedBallFinset i L).card : ℝ) := by
  rfl

theorem localAvgCoord_eq_sum_weight (L : ℕ) (y : V → ℝ) (i : V) :
    localAvgCoord G L y i = ∑ j : V, localAvgWeight G L i j * y j := by
  classical
  rw [localAvgCoord_def, div_eq_inv_mul, mul_sum]
  rw [← sum_subset (subset_univ (G.closedBallFinset i L))]
  · refine sum_congr rfl fun j hj ↦ ?_
    simp [localAvgWeight_def, hj]
  · intro j _ hj
    simp [localAvgWeight_def, hj]

/-- The $L$-hop local average estimator
$\mathbf{\overline{f}}_L = (\overline{f}_{L, 1}, \ldots, \overline{f}_{L, n})^\top$. -/
noncomputable def localAvgEstimator (L : ℕ) (y : V → ℝ) : V → ℝ :=
  fun i ↦ localAvgCoord G L y i

theorem localAvgEstimator_def (L : ℕ) (y : V → ℝ) :
    localAvgEstimator G L y = fun i ↦ localAvgCoord G L y i := by
  rfl

@[simp]
theorem localAvgEstimator_apply (L : ℕ) (y : V → ℝ) (i : V) :
    localAvgEstimator G L y i = localAvgCoord G L y i := by
  rfl

theorem localAvgCoord_responseVec (L : ℕ) (fStar : V → ℝ) (ε : Ω → V → ℝ) (ω : Ω) (i : V) :
    localAvgCoord G L (responseVec fStar ε ω) i =
      localAvgCoord G L fStar i + ∑ j : V, localAvgWeight G L i j * ε ω j := by
  simp_rw [localAvgCoord_eq_sum_weight, responseVec_apply, mul_add, sum_add_distrib]

/-- Expected value of the local average coordinate:
$\mathbb{E}[\overline{f}_{L, i}] = |\mathcal{N}^L(i)|^{-1} \sum_{j \in \mathcal{N}^L(i)} f_j^*$. -/
theorem expected_localAvgCoord [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) (fStar : V → ℝ) (i : V) :
    ∫ ω, localAvgCoord G L (responseVec fStar ε ω) i ∂μ = localAvgCoord G L fStar i := by
  simp_rw [localAvgCoord_responseVec]
  rw [integral_add (integrable_const _) (integrable_dotProduct_noise hε _),
    integral_const, probReal_univ, one_smul, integral_dotProduct_noise_eq_zero hε _, add_zero]

/-- Variance formula $\mathrm{Var}(\overline{f}_{L, i}) = |\mathcal{N}^L(i)|^{-1}$ for each node's
$L$-hop local average estimator (`\label{thm.main2}`, Part 1). -/
theorem var_localAvgCoord [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) (fStar : V → ℝ) (i : V) :
    Var[fun ω ↦ localAvgCoord G L (responseVec fStar ε ω) i; μ] =
      ((G.closedBallFinset i L).card : ℝ)⁻¹ := by
  have hfun : (fun ω ↦ localAvgCoord G L (responseVec fStar ε ω) i) =
      fun ω ↦ localAvgCoord G L fStar i + ∑ j : V, localAvgWeight G L i j * ε ω j := by
    ext ω
    exact localAvgCoord_responseVec G L fStar ε ω i
  have hmem : MemLp (fun ω ↦ ∑ j : V, localAvgWeight G L i j * ε ω j) 2 μ :=
    memLp_finsetSum univ fun j _ ↦ (hε.memLp j).const_mul (localAvgWeight G L i j)
  rw [hfun, variance_const_add hmem.aestronglyMeasurable,
    variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable
      (integral_dotProduct_noise_eq_zero hε _),
    integral_dotProduct_noise_sq hε, sum_localAvgWeight_sq]

/-- Pointwise bias bound $|\overline{f}_{L, i}^* - f_i^*| \le L\Delta$ for the $L$-hop local
average of a smooth signal. -/
theorem abs_localAvgCoord_sub_self_le {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) (i : V) :
    |localAvgCoord G L fStar i - fStar i| ≤ (L : ℝ) * Δ := by
  have hpos : (0 : ℝ) < ((G.closedBallFinset i L).card : ℝ) :=
    card_closedBallFinset_cast_pos G L i
  have hne : ((G.closedBallFinset i L).card : ℝ) ≠ 0 := ne_of_gt hpos
  have hdiff : localAvgCoord G L fStar i - fStar i =
      (∑ j ∈ G.closedBallFinset i L, (fStar j - fStar i)) /
        ((G.closedBallFinset i L).card : ℝ) := by
    rw [localAvgCoord_def, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ (fStar i) hne]
  rw [hdiff, abs_div, abs_of_pos hpos]
  calc
    |∑ j ∈ G.closedBallFinset i L, (fStar j - fStar i)| / ((G.closedBallFinset i L).card : ℝ)
      ≤ (∑ j ∈ G.closedBallFinset i L, |fStar i - fStar j|) /
          ((G.closedBallFinset i L).card : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun j _ ↦ abs_sub_comm (fStar j) (fStar i)
    _ ≤ (∑ _j ∈ G.closedBallFinset i L, (L : ℝ) * Δ) / ((G.closedBallFinset i L).card : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
        refine sum_le_sum fun j hj ↦ abs_sub_le_of_mem_closedBallFinset G hsmooth hΔ L hj
    _ = (L : ℝ) * Δ := by
        rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- Node-wise mean squared error bound
$\mathbb{E}[|\overline{f}_{L, i} - f_i^*|^2] \le L^2 \Delta^2 + |\mathcal{N}^L(i)|^{-1}$. -/
theorem mse_localAvgCoord_le [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) (i : V) :
    ∫ ω, (localAvgCoord G L (responseVec fStar ε ω) i - fStar i) ^ 2 ∂μ ≤
      (L : ℝ) ^ 2 * Δ ^ 2 + ((G.closedBallFinset i L).card : ℝ)⁻¹ := by
  have hdecomp : ∀ ω : Ω,
      localAvgCoord G L (responseVec fStar ε ω) i - fStar i =
        (localAvgCoord G L fStar i - fStar i) + ∑ j : V, localAvgWeight G L i j * ε ω j := by
    intro ω
    rw [localAvgCoord_responseVec]
    ring
  simp_rw [hdecomp]
  rw [integral_add_dotProduct_noise_sq hε (localAvgCoord G L fStar i - fStar i)
    (localAvgWeight G L i), sum_localAvgWeight_sq]
  have hsq : (localAvgCoord G L fStar i - fStar i) ^ 2 ≤ (L : ℝ) ^ 2 * Δ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_localAvgCoord_sub_self_le G hsmooth hΔ L i) 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  linarith

/-- Mean squared error bound for the $L$-hop local average estimator $\mathbf{\overline{f}}_L$:
$\frac{1}{n}\mathbb{E}[\|\mathbf{\overline{f}}_L - \mathbf{f}^*\|_2^2] \le
L^2 \Delta^2 + \frac{1}{n} \sum_{i \in V} |\mathcal{N}^L(i)|^{-1}$
(`\label{thm.main2}`, Part 2). -/
theorem thm_main2 [Nonempty V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {fStar : V → ℝ} {Δ : ℝ}
    (hsmooth : IsGraphSageSmooth G fStar Δ) (hΔ : 0 ≤ Δ) (L : ℕ) :
    (1 / (Fintype.card V : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (localAvgEstimator G L (responseVec fStar ε ω) - fStar)‖ ^ 2 ∂μ ≤
      (L : ℝ) ^ 2 * Δ ^ 2 +
        (1 / (Fintype.card V : ℝ)) *
          ∑ i : V, (1 / ((G.closedBallFinset i L).card : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hint : ∀ i : V,
      Integrable (fun ω ↦ (localAvgCoord G L (responseVec fStar ε ω) i - fStar i) ^ 2) μ := by
    intro i
    have hdecomp : (fun ω ↦ (localAvgCoord G L (responseVec fStar ε ω) i - fStar i) ^ 2) =
        fun ω ↦ ((localAvgCoord G L fStar i - fStar i) +
          ∑ j : V, localAvgWeight G L i j * ε ω j) ^ 2 := by
      ext ω
      rw [localAvgCoord_responseVec]
      ring_nf
    rw [hdecomp]
    exact integrable_add_dotProduct_noise_sq hε _ _
  simp_rw [EuclideanSpace.real_norm_sq_eq, Pi.sub_apply, localAvgEstimator_apply]
  rw [integral_finsetSum univ fun i _ ↦ hint i]
  have hsum : ∑ i : V, ∫ ω, (localAvgCoord G L (responseVec fStar ε ω) i - fStar i) ^ 2 ∂μ ≤
      ∑ i : V, ((L : ℝ) ^ 2 * Δ ^ 2 + ((G.closedBallFinset i L).card : ℝ)⁻¹) :=
    sum_le_sum fun i _ ↦ mse_localAvgCoord_le G hε hsmooth hΔ L i
  calc
    (1 / (Fintype.card V : ℝ)) *
        ∑ i : V, ∫ ω, (localAvgCoord G L (responseVec fStar ε ω) i - fStar i) ^ 2 ∂μ
      ≤ (1 / (Fintype.card V : ℝ)) *
          ∑ i : V, ((L : ℝ) ^ 2 * Δ ^ 2 + ((G.closedBallFinset i L).card : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (L : ℝ) ^ 2 * Δ ^ 2 +
          (1 / (Fintype.card V : ℝ)) *
            ∑ i : V, (1 / ((G.closedBallFinset i L).card : ℝ)) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        simp only [one_div]
        field_simp [ne_of_gt hn]

end LocalAverageAndMainTheorem2

section NonVacuity

/-- Uniform probability measure on $V \times \mathrm{Bool}$. -/
noncomputable def canonicalNoiseMeasure (V : Type*) [Fintype V] [MeasurableSpace V] :
    Measure (V × Bool) :=
  ((2 * (Fintype.card V : ℝ≥0∞))⁻¹) • Measure.count

theorem canonicalNoiseMeasure_def (V : Type*) [Fintype V] [MeasurableSpace V] :
    canonicalNoiseMeasure V = ((2 * (Fintype.card V : ℝ≥0∞))⁻¹) • Measure.count := by
  rfl

theorem isProbabilityMeasure_canonicalNoiseMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] :
    IsProbabilityMeasure (canonicalNoiseMeasure V) where
  measure_univ := by
    simp only [canonicalNoiseMeasure_def, smul_apply, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
    rw [mul_comm (Fintype.card V) 2]
    push_cast
    have hne : (2 * (Fintype.card V : ℝ≥0∞)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact ENNReal.inv_mul_cancel hne (by finiteness)

theorem integral_canonicalNoiseMeasure (V : Type*) [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (g : V × Bool → ℝ) :
    ∫ ω, g ω ∂(canonicalNoiseMeasure V) =
      (2 * (Fintype.card V : ℝ))⁻¹ * ∑ v : V, (g (v, true) + g (v, false)) := by
  simp only [canonicalNoiseMeasure_def, integral_smul_measure, integral_count, smul_eq_mul]
  have htoReal : ((2 * (Fintype.card V : ℝ≥0∞))⁻¹).toReal = (2 * (Fintype.card V : ℝ))⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [htoReal, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool]

/-- Concrete noise vector $\varepsilon(\omega)_i = \pm\sqrt{|V|} \mathbf{1}_{\omega_1 = i}$ on
$V \times \mathrm{Bool}$. -/
noncomputable def canonicalNoiseVec (V : Type*) [Fintype V] [DecidableEq V]
    (ω : V × Bool) (i : V) : ℝ :=
  if ω.1 = i then
    (if ω.2 then Real.sqrt (Fintype.card V) else -Real.sqrt (Fintype.card V))
  else 0

theorem canonicalNoiseVec_def (V : Type*) [Fintype V] [DecidableEq V]
    (ω : V × Bool) (i : V) :
    canonicalNoiseVec V ω i =
      if ω.1 = i then
        (if ω.2 then Real.sqrt (Fintype.card V) else -Real.sqrt (Fintype.card V))
      else 0 := by
  rfl

/-- The concrete noise process `canonicalNoiseVec V` under `canonicalNoiseMeasure V` satisfies
`IsCenteredUnitUncorrelatedNoise` for every nonempty finite vertex type $V$. -/
theorem isCenteredUnitUncorrelatedNoise_canonical (V : Type*)
    [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    IsCenteredUnitUncorrelatedNoise (canonicalNoiseMeasure V) (canonicalNoiseVec V) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure V) :=
    isProbabilityMeasure_canonicalNoiseMeasure V
  have hmean : ∀ i : V, ∫ ω, canonicalNoiseVec V ω i ∂(canonicalNoiseMeasure V) = 0 := by
    intro i
    rw [integral_canonicalNoiseMeasure]
    have hsum : ∑ v : V,
        (canonicalNoiseVec V (v, true) i + canonicalNoiseVec V (v, false) i) = 0 := by
      refine sum_eq_zero fun v _ ↦ ?_
      by_cases hvi : v = i
      · simp [canonicalNoiseVec_def, hvi]
      · simp [canonicalNoiseVec_def, hvi]
    rw [hsum, mul_zero]
  have hmem : ∀ i : V, MemLp (fun ω ↦ canonicalNoiseVec V ω i) 2 (canonicalNoiseMeasure V) := by
    intro i
    refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) (Real.sqrt (Fintype.card V))
      (ae_of_all _ fun ω ↦ ?_)
    rw [canonicalNoiseVec_def, Real.norm_eq_abs]
    by_cases h1 : ω.1 = i
    · cases ω.2
      · simp only [h1, ↓reduceIte, Bool.false_eq_true, abs_neg,
          abs_of_nonneg (Real.sqrt_nonneg _), le_refl]
      · simp only [h1, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _), le_refl]
    · simp only [h1, ↓reduceIte, abs_zero, Real.sqrt_nonneg]
  refine ⟨hmem, ?_, ?_⟩
  · ext i
    rw [vecMean_apply, hmean i, Pi.zero_apply]
  · ext i j
    rw [vecCov_apply, covariance_eq_sub (hmem i) (hmem j), hmean i, hmean j, mul_zero, sub_zero,
      Matrix.one_apply]
    change ∫ ω, canonicalNoiseVec V ω i * canonicalNoiseVec V ω j ∂(canonicalNoiseMeasure V) = _
    rw [integral_canonicalNoiseMeasure]
    by_cases hij : i = j
    · subst hij
      have hsq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) =
          (Fintype.card V : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hsum : ∑ v : V,
          (canonicalNoiseVec V (v, true) i * canonicalNoiseVec V (v, true) i +
            canonicalNoiseVec V (v, false) i * canonicalNoiseVec V (v, false) i) =
          ∑ v : V, if v = i then 2 * (Fintype.card V : ℝ) else 0 := by
        refine sum_congr rfl fun v _ ↦ ?_
        by_cases hvi : v = i
        · simp only [canonicalNoiseVec_def, hvi, ↓reduceIte, Bool.false_eq_true, mul_neg, neg_mul,
            neg_neg]
          linarith [hsq]
        · simp [canonicalNoiseVec_def, hvi]
      have hne : (2 * (Fintype.card V : ℝ)) ≠ 0 := by
        have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        linarith
      have hite : (∑ v : V, if v = i then 2 * (Fintype.card V : ℝ) else 0) =
          2 * (Fintype.card V : ℝ) := by
        simp
      rw [hsum, hite, inv_mul_cancel₀ hne]
      simp
    · have hsum : ∑ v : V,
          (canonicalNoiseVec V (v, true) i * canonicalNoiseVec V (v, true) j +
            canonicalNoiseVec V (v, false) i * canonicalNoiseVec V (v, false) j) = 0 := by
        refine sum_eq_zero fun v _ ↦ ?_
        by_cases hvi : v = i
        · have hvj : v ≠ j := fun h ↦ hij (hvi.symm.trans h)
          have h1 : canonicalNoiseVec V (v, true) j = 0 := by simp [canonicalNoiseVec_def, hvj]
          have h2 : canonicalNoiseVec V (v, false) j = 0 := by simp [canonicalNoiseVec_def, hvj]
          rw [h1, h2, mul_zero, mul_zero, add_zero]
        · have h1 : canonicalNoiseVec V (v, true) i = 0 := by simp [canonicalNoiseVec_def, hvi]
          have h2 : canonicalNoiseVec V (v, false) i = 0 := by simp [canonicalNoiseVec_def, hvi]
          rw [h1, h2, zero_mul, zero_mul, add_zero]
      rw [hsum, mul_zero]
      simp [hij]

/-- Closed non-parametric counterexample witness to the literal condition:
there exists a finite graph (`SimpleGraph.pathGraph 3`), probability space (`Fin 3 × Bool`),
centered uncorrelated unit-variance noise, signal `path3Signal`, and threshold $\Delta = 1 / 30 > 0$
violating the $P = T$ inequality in Theorem 1. -/
theorem counterexample_thm_main_gcn_literal_closed :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ε : Ω → V → ℝ) (fStar : V → ℝ) (Δ : ℝ) (L : ℕ) (W : ℝ),
      IsCenteredUnitUncorrelatedNoise μ ε ∧
        IsGCNSmoothLiteral G fStar Δ ∧ 0 < Δ ∧
        ¬((1 / (Fintype.card V : ℝ)) *
            ∫ ω, ‖WithLp.toLp 2 (W • ((gcnOp G ^ L) *ᵥ responseVec fStar ε ω) - fStar)‖ ^ 2
              ∂μ ≤
          (biasT G fStar Δ L W) ^ 2 + W ^ 2 * (‖gcnOp G ^ L‖ ^ 2 / (Fintype.card V : ℝ))) := by
  have : IsProbabilityMeasure (canonicalNoiseMeasure (Fin 3)) :=
    isProbabilityMeasure_canonicalNoiseMeasure (Fin 3)
  have hε := isCenteredUnitUncorrelatedNoise_canonical (Fin 3)
  have hce := counterexample_thm_main_gcn_literal hε
  exact ⟨Fin 3, inferInstance, inferInstance, inferInstance,
    pathGraph 3, inferInstance, Fin 3 × Bool, inferInstance,
    canonicalNoiseMeasure (Fin 3), isProbabilityMeasure_canonicalNoiseMeasure (Fin 3),
    canonicalNoiseVec (Fin 3), path3Signal, (1 / 30 : ℝ), 1, 1, hε, hce⟩

end NonVacuity

end Papers.arxiv_2410_20068
