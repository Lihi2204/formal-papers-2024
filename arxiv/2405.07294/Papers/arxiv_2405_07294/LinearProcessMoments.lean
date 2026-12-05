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

public import Papers.arxiv_2405_07294.LinearProcess
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Causal Linear Process Fourth Moments, Sample Variances, and Gram Bounds

This module proves $L^4(\mu)$ regularity via Fatou's lemma (`IsCausalLinearProcess.memLp_sq_two`),
the sharp sample second-moment variance bound (`IsCausalLinearProcess.variance_sample_sq_le`),
stochastic convergence rates (`o_{\mathbb{P}}(1)` and `O_{\mathbb{P}}(T_n^{-1/2})`) for sample
second moments, and Euclidean operator-norm $O_{\mathbb{P}}$ bounds for sample factor Gram
matrices and weighted matrix factor Gram matrices in Weilin Chen and Clifford Lam, *Factor Strength
Estimation in Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».IsCausalLinearProcess.memLp_sq_two`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess.memLp_sample_sq_two`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess.integral_sample_sq_eq_one`,
  `Papers.«arxiv-2405.07294».IsCausalLinearProcess.variance_sample_sq_le`: $L^4(\mu)$ regularity,
  unit sample expectation, and sharp sample second-moment variance bound.
* `Papers.«arxiv-2405.07294».isLittleOInProb_causal_sample_sq_sub_one`,
  `Papers.«arxiv-2405.07294».isBigOInProb_causal_sample_sq_sub_one_of_summable_sq_autocov`:
  unconditional $o_{\mathbb{P}}(1)$ consistency and $O_{\mathbb{P}}(T_n^{-1/2})$ rate under
  square-summable autocovariances.
* `Papers.«arxiv-2405.07294».isBigOInProb_causal_gram_opNorm`,
  `Papers.«arxiv-2405.07294».isBigOInProb_causal_weighted_gram_opNorm`,
  `Papers.«arxiv-2405.07294».isBigOInProb_causal_weighted_gram_transpose_opNorm`: Euclidean
  operator-norm $O_{\mathbb{P}}$ bounds for vector and matrix causal sample Gram matrices.

## Source correspondence

* Section 2, Assumption (V2) (`main.tex` lines 327, 359), Section 3, Assumption (M2) (`main.tex`
  line 494), and Section 5 Appendix (`main.tex` lines 1131--1166).

## Formalization notes

In `main.tex` lines 1138--1155 (`arXiv:2405.07294v1`), the expansion of
$\mathbb{E}[(\mathbf{f}_j^\top \mathbf{f}_j)^2]$ omits the cross-lag autocovariance term
$2 \sum_{t=1}^T \sum_{s=1}^T \gamma_a(|t - s|)^2$ where $\gamma_a(h) = \sum_{q=0}^\infty a_q
a_{q+h}$. For general square-summable filters ($\sum_{q=0}^\infty a_q^2 = 1$),
`tendsto_avg_sq_linearFilterAutocov_zero` yields `isLittleOInProb_causal_sample_sq_sub_one`
($\mathbf{f}_j^\top \mathbf{f}_j / T - 1 = o_{\mathbb{P}}(1)$) unconditionally, while
`isBigOInProb_causal_sample_sq_sub_one_of_summable_sq_autocov` recovers the
$O_{\mathbb{P}}(T^{-1/2})$ rate under square-summable autocovariances
$\sum_{h=0}^\infty \gamma_a(h)^2 < \infty$ (in particular whenever $\sum_{q=0}^\infty |a_q| <
\infty$ by `summable_sq_linearFilterAutocov_of_summable_abs`). See
`Papers/arxiv-2405.07294/README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Fourth-Moment Regularity and Sample Second-Moment Variance Bound -/

/-- Squared factor coordinates $f_{t,j}^2$ belong to $L^2(\mu)$ (equivalently
$f_{t,j} \in L^4(\mu)$) via Fatou's lemma and the fourth-moment identity on finite causal
partial sums. -/
theorem IsCausalLinearProcess.memLp_sq_two {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {z f : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) (hf : IsCausalLinearProcess μ a z f)
    (t : ℤ) (j : ι) : MemLp (fun ω ↦ (f t j ω) ^ 2) 2 μ := by
  rw [memLp_two_iff_integrable_sq (f := fun ω ↦ (f t j ω) ^ 2)
    ((hf.memLp_two t j).aestronglyMeasurable.pow 2)]
  let S (N : ℕ) (ω : Ω) : ℝ := ∑ q ∈ Finset.range N, a q * z (t - (q : ℤ)) j ω
  have h_ind_shift : ProbabilityTheory.iIndepFun (fun q : ℕ ↦ z (t - (q : ℤ)) j) μ :=
    hz.indep.precomp (g := fun q : ℕ ↦ (t - (q : ℤ), j)) fun q₁ q₂ h ↦ by
      have h1 := Prod.mk.inj h; omega
  have hS_L4_bdd (N : ℕ) : ∫ ω, ((S N ω) ^ 2) ^ 2 ∂μ ≤ max M₄ 0 + 3 := by
    have h_id := integral_sq_mul_sq_sub_eq (Finset.range N) a a h_ind_shift
      (fun q _ ↦ hz.memLp_four _ j) (fun q _ ↦ hz.mean_zero _ j) (fun q _ ↦ hz.sq_mean_one _ j)
    have hsum_le : ∑ q ∈ Finset.range N, (a q) ^ 2 ≤ 1 := by
      rw [← hf.tsum_sq_eq_one]
      exact hf.summable_sq.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.range N, (a q) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hkurt_le : ∑ q ∈ Finset.range N,
          ((∫ ω, (z (t - (q : ℤ)) j ω) ^ 4 ∂μ) - 3) * (a q) ^ 2 * (a q) ^ 2 ≤ max M₄ 0 := by
      calc ∑ q ∈ Finset.range N,
            ((∫ ω, (z (t - (q : ℤ)) j ω) ^ 4 ∂μ) - 3) * (a q) ^ 2 * (a q) ^ 2
          ≤ ∑ q ∈ Finset.range N, max M₄ 0 * (a q) ^ 2 := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have ha_le : (a q) ^ 2 ≤ 1 := by
              rw [← hf.tsum_sq_eq_one]
              exact hf.summable_sq.le_tsum q (fun _ _ ↦ sq_nonneg _)
            have hm4 : (∫ ω, (z (t - (q : ℤ)) j ω) ^ 4 ∂μ) - 3 ≤ max M₄ 0 := by
              linarith [hz.fourth_moment_le (t - (q : ℤ)) j, le_max_left M₄ 0]
            have h1 : ((∫ ω, (z (t - (q : ℤ)) j ω) ^ 4 ∂μ) - 3) * ((a q) ^ 2 * (a q) ^ 2) ≤
                max M₄ 0 * ((a q) ^ 2 * (a q) ^ 2) :=
              mul_le_mul_of_nonneg_right hm4 (by positivity)
            have h2 : max M₄ 0 * ((a q) ^ 2 * (a q) ^ 2) ≤ max M₄ 0 * (a q) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (sq_nonneg _) ha_le) (le_max_right M₄ 0)
            linarith
        _ = max M₄ 0 * ∑ q ∈ Finset.range N, (a q) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ max M₄ 0 * 1 := mul_le_mul_of_nonneg_left hsum_le (le_max_right M₄ 0)
        _ = max M₄ 0 := mul_one _
    have hsq_prod : (∑ q ∈ Finset.range N, (a q) ^ 2) * (∑ q ∈ Finset.range N, (a q) ^ 2) ≤ 1 := by
      nlinarith
    have h2_le : 2 * (∑ q ∈ Finset.range N, a q * a q) ^ 2 ≤ 2 := by
      simp_rw [← sq]; nlinarith
    have heq : (∫ ω, ((S N ω) ^ 2) ^ 2 ∂μ) =
        ∫ ω, (S N ω) ^ 2 * (S N ω) ^ 2 ∂μ := by congr 1; ext ω; ring
    rw [heq]; dsimp [S] at h_id ⊢; linarith
  have hΔ_int (N : ℕ) : Integrable (fun ω ↦ (f t j ω - S N ω) ^ 2) μ :=
    ((hf.memLp_two t j).sub (memLp_finsetSum _ fun q _ ↦
      ((hz.memLp_four _ j).mono_exponent (by norm_num)).const_mul (a q))).integrable_sq
  have h_inm := tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
    (fun _ _ ↦ sq_nonneg _) hΔ_int (hf.l2_tendsto t j)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := h_inm.exists_seq_tendsto_ae
  have hae_lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k ↦ ((S (φ k) ω) ^ 2) ^ 2)
      Filter.atTop (nhds (((f t j ω) ^ 2) ^ 2)) := by
    filter_upwards [hφ_ae] with ω hω
    have hsub_zero : Filter.Tendsto (fun k ↦ f t j ω - S (φ k) ω) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hω ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hω (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 := hK k hk
      rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      nlinarith [sq_abs (f t j ω - S (φ k) ω), abs_nonneg (f t j ω - S (φ k) ω)]
    have hS_lim : Filter.Tendsto (fun k ↦ S (φ k) ω) Filter.atTop (nhds (f t j ω)) := by
      simpa using (tendsto_const_nhds (x := f t j ω)).sub hsub_zero
    exact (hS_lim.pow 2).pow 2
  have hS4_meas (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (((S (φ k) ω) ^ 2) ^ 2)) μ := by
    have hS_L4 : MemLp (S (φ k)) 4 μ :=
      memLp_finsetSum _ fun q _ ↦ (hz.memLp_four _ j).const_mul (a q)
    exact ((hS_L4.aestronglyMeasurable.pow 2).pow 2).aemeasurable.ennreal_ofReal
  have h_fatou : ∫⁻ ω, ENNReal.ofReal (((f t j ω) ^ 2) ^ 2) ∂μ ≤
      ENNReal.ofReal (max M₄ 0 + 3) := by
    have hae_eq : (fun ω ↦ ENNReal.ofReal (((f t j ω) ^ 2) ^ 2)) =ᵐ[μ]
        fun ω ↦ Filter.liminf (fun k ↦ ENNReal.ofReal (((S (φ k) ω) ^ 2) ^ 2)) Filter.atTop := by
      filter_upwards [hae_lim] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    refine (lintegral_liminf_le' hS4_meas).trans ?_
    have h_le_const (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (((S (φ k) ω) ^ 2) ^ 2) ∂μ ≤
        ENNReal.ofReal (max M₄ 0 + 3) := by
      have hS2_L2 : MemLp (fun ω ↦ (S (φ k) ω) ^ 2) 2 μ :=
        memLp_sq_two_of_memLp_four
          (memLp_finsetSum _ fun q _ ↦ (hz.memLp_four _ j).const_mul (a q))
      rw [← ofReal_integral_eq_lintegral_ofReal hS2_L2.integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hS_L4_bdd (φ k))
    exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall h_le_const)).trans_eq
      (Filter.liminf_const _)
  exact ⟨((hf.memLp_two t j).aestronglyMeasurable.pow 2).pow 2,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top)⟩

/-- Sample second moments $T^{-1} \sum_{t=0}^{T-1} f_{t,j}^2$ belong to $L^2(\mu)$. -/
theorem IsCausalLinearProcess.memLp_sample_sq_two {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {z f : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) (hf : IsCausalLinearProcess μ a z f)
    (T : ℕ) (j : ι) :
    MemLp (fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (f (t : ℤ) j ω) ^ 2) 2 μ :=
  ((memLp_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
    hf.memLp_sq_two hz (t : ℤ) j).const_mul (1 / (T : ℝ)))

/-- For $T > 0$, the sample second moment $T^{-1} \sum_{t=0}^{T-1} f_{t,j}^2$ has
expectation $1$. -/
theorem IsCausalLinearProcess.integral_sample_sq_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {z f : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) (hf : IsCausalLinearProcess μ a z f)
    {T : ℕ} (hT : 0 < T) (j : ι) :
    ∫ ω, (1 / (T : ℝ)) * ∑ t : Fin T, (f (t : ℤ) j ω) ^ 2 ∂μ = 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
    (hf.memLp_two (t : ℤ) j).integrable_sq]
  simp_rw [hf.integral_sq_eq_one hz _ j]
  simp [hT_pos.ne']

private def cCoeff (a : ℕ → ℝ) (N : ℕ) (t u : ℤ) : ℝ :=
  if 0 ≤ t - u ∧ t - u < (N : ℤ) then a (t - u).toNat else 0

private theorem sum_cCoeff_mul_eq {T N : ℕ} (a : ℕ → ℝ) (t : Fin T) (g : ℤ → ℝ) :
    ∑ u ∈ Finset.Icc (-(N : ℤ)) (T : ℤ), cCoeff a N (t : ℤ) u * g u =
      ∑ q ∈ Finset.range N, a q * g ((t : ℤ) - (q : ℤ)) := by
  let emb : ℕ ↪ ℤ := ⟨fun q ↦ (t : ℤ) - (q : ℤ), fun q₁ q₂ h ↦ by dsimp at h; omega⟩
  have hemb (q : ℕ) : emb q = (t : ℤ) - (q : ℤ) := rfl
  have hsub : (Finset.range N).map emb ⊆ Finset.Icc (-(N : ℤ)) (T : ℤ) := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq; rw [Finset.mem_Icc, hemb]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    rw [hemb]
    dsimp [cCoeff]
    have hcond : 0 ≤ (t : ℤ) - ((t : ℤ) - (q : ℤ)) ∧
        (t : ℤ) - ((t : ℤ) - (q : ℤ)) < (N : ℤ) := by omega
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
    have hnat : ((t : ℤ) - ((t : ℤ) - (q : ℤ))).toNat = q := by omega
    rw [hnat]
  · intro u _ hnot
    dsimp [cCoeff]
    split_ifs with hcond
    · exfalso; apply hnot; rw [Finset.mem_map]
      refine ⟨((t : ℤ) - u).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · rw [hemb]; omega
    · simp

private theorem sum_cCoeff_symm_eq {T N : ℕ} (a : ℕ → ℝ) (t s : Fin T) (F : ℝ → ℝ → ℝ)
    (hF0l : ∀ y, F 0 y = 0) (hF0r : ∀ x, F x 0 = 0) (hFsymm : ∀ x y, F x y = F y x) :
    ∑ u ∈ Finset.Icc (-(N : ℤ)) (T : ℤ), F (cCoeff a N (t : ℤ) u) (cCoeff a N (s : ℤ) u) =
      ∑ q ∈ Finset.range (N - Int.natAbs ((t : ℤ) - (s : ℤ))),
        F (a q) (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) := by
  let h : ℕ := Int.natAbs ((t : ℤ) - (s : ℤ))
  let m : ℤ := min (t : ℤ) (s : ℤ)
  let emb : ℕ ↪ ℤ := ⟨fun q ↦ m - (q : ℤ), fun q₁ q₂ hq ↦ by dsimp at hq; omega⟩
  have hemb (q : ℕ) : emb q = m - (q : ℤ) := rfl
  have hsub : (Finset.range (N - h)).map emb ⊆ Finset.Icc (-(N : ℤ)) (T : ℤ) := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq; rw [Finset.mem_Icc, hemb]; dsimp [m, h] at hq ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    rw [hemb]
    dsimp [cCoeff]
    by_cases hts : (t : ℤ) ≤ (s : ℤ)
    · have hm : m = (t : ℤ) := min_eq_left hts
      have hct : 0 ≤ (t : ℤ) - (m - (q : ℤ)) ∧ (t : ℤ) - (m - (q : ℤ)) < (N : ℤ) := by
        dsimp [h] at *; omega
      have hcs : 0 ≤ (s : ℤ) - (m - (q : ℤ)) ∧ (s : ℤ) - (m - (q : ℤ)) < (N : ℤ) := by
        dsimp [h] at *; omega
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hct hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hcs hc]
      have hnt : ((t : ℤ) - (m - (q : ℤ))).toNat = q := by omega
      have hns : ((s : ℤ) - (m - (q : ℤ))).toNat = q + h := by dsimp [h]; omega
      rw [hnt, hns]
    · push Not at hts
      have hm : m = (s : ℤ) := min_eq_right hts.le
      have hct : 0 ≤ (t : ℤ) - (m - (q : ℤ)) ∧ (t : ℤ) - (m - (q : ℤ)) < (N : ℤ) := by
        dsimp [h] at *; omega
      have hcs : 0 ≤ (s : ℤ) - (m - (q : ℤ)) ∧ (s : ℤ) - (m - (q : ℤ)) < (N : ℤ) := by
        dsimp [h] at *; omega
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hct hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hcs hc]
      have hnt : ((t : ℤ) - (m - (q : ℤ))).toNat = q + h := by dsimp [h]; omega
      have hns : ((s : ℤ) - (m - (q : ℤ))).toNat = q := by omega
      rw [hnt, hns, hFsymm]
  · intro u _ hnot
    dsimp [cCoeff]
    split_ifs with hct hcs
    · exfalso; apply hnot; rw [Finset.mem_map]
      refine ⟨(m - u).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; dsimp [m, h]; omega
      · rw [hemb]; dsimp [m]; omega
    · exact hF0r _
    · exact hF0l _
    · exact hF0l _

/-- Sharp sample second-moment variance bound for causal linear processes:
$\mathrm{Var}(T^{-1} \sum_{t=0}^{T-1} f_{t,j}^2) \le \frac{2 \max(M_4, 0)}{T} +
\frac{2}{T^2} \sum_{t,s=0}^{T-1} \gamma_a(|t - s|)^2$. -/
theorem IsCausalLinearProcess.variance_sample_sq_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {z f : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) (hf : IsCausalLinearProcess μ a z f)
    {T : ℕ} (hT : 0 < T) (j : ι) :
    ProbabilityTheory.variance (fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (f (t : ℤ) j ω) ^ 2) μ ≤
      (2 * max M₄ 0) / (T : ℝ) +
      (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let W : Ω → ℝ := fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (f (t : ℤ) j ω) ^ 2
  let S (N : ℕ) (t : Fin T) (ω : Ω) : ℝ :=
    ∑ q ∈ Finset.range N, a q * z ((t : ℤ) - (q : ℤ)) j ω
  let W_seq (N : ℕ) (ω : Ω) : ℝ := (1 / (T : ℝ)) * ∑ t : Fin T, (S N t ω) ^ 2
  let μ_seq (N : ℕ) : ℝ := ∑ q ∈ Finset.range N, (a q) ^ 2
  let γ_part (N h : ℕ) : ℝ := ∑ q ∈ Finset.range (N - h), a q * a (q + h)
  let B_seq (N : ℕ) : ℝ :=
    (2 * max M₄ 0) / (T : ℝ) +
      (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 + (μ_seq N - 1) ^ 2
  let B_lim : ℝ :=
    (2 * max M₄ 0) / (T : ℝ) +
      (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2
  have h_ind_z : ProbabilityTheory.iIndepFun (fun u : ℤ ↦ z u j) μ :=
    hz.indep.precomp (g := fun u : ℤ ↦ (u, j)) fun u₁ u₂ h ↦ (Prod.mk.inj h).1
  have hS_L4 (N : ℕ) (t : Fin T) : MemLp (S N t) 4 μ :=
    memLp_finsetSum _ fun q _ ↦ (hz.memLp_four _ j).const_mul (a q)
  have hS_sq_int (N : ℕ) (t : Fin T) : ∫ ω, (S N t ω) ^ 2 ∂μ = μ_seq N := by
    let I_N := Finset.Icc (-(N : ℤ)) (T : ℤ)
    have h_eq (ω : Ω) : S N t ω = ∑ u ∈ I_N, cCoeff a N (t : ℤ) u * z u j ω :=
      (sum_cCoeff_mul_eq a t (fun u ↦ z u j ω)).symm
    simp_rw [h_eq, sq]
    rw [integral_sum_mul_sum_eq I_N (cCoeff a N (t : ℤ)) (cCoeff a N (t : ℤ)) h_ind_z
      (fun u _ ↦ (hz.memLp_four u j).mono_exponent (by norm_num))
      (fun u _ ↦ hz.mean_zero u j) (fun u _ ↦ hz.sq_mean_one u j)]
    simpa [μ_seq, Nat.sub_zero, sq] using
      sum_cCoeff_symm_eq a t t (fun x y ↦ x * y) zero_mul mul_zero mul_comm
  have hW_seq_bound (N : ℕ) : ∫ ω, (W_seq N ω - 1) ^ 2 ∂μ ≤ B_seq N := by
    let I_N := Finset.Icc (-(N : ℤ)) (T : ℤ)
    have hW_L2 : MemLp (W_seq N) 2 μ :=
      (memLp_finsetSum Finset.univ fun t _ ↦
        memLp_sq_two_of_memLp_four (hS_L4 N t)).const_mul (1 / (T : ℝ))
    have hW_mean : ∫ ω, W_seq N ω ∂μ = μ_seq N := by
      dsimp [W_seq]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦
        ((hS_L4 N t).mono_exponent (by norm_num)).integrable_sq]
      simp_rw [hS_sq_int N]; simp [hT_pos.ne']
    have h_bias : ∫ ω, (W_seq N ω - 1) ^ 2 ∂μ =
        (∫ ω, (W_seq N ω - μ_seq N) ^ 2 ∂μ) + (μ_seq N - 1) ^ 2 := by
      let g : Ω → ℝ := fun ω ↦ W_seq N ω - μ_seq N
      have hg_L2 : MemLp g 2 μ := hW_L2.sub (memLp_const (μ_seq N))
      have hg_int : Integrable g μ := hg_L2.integrable one_le_two
      have hg_mean : ∫ ω, g ω ∂μ = 0 := by
        dsimp [g]
        rw [integral_sub (hW_L2.integrable one_le_two) (integrable_const _), integral_const,
          hW_mean]
        simp
      have hexp : (fun ω ↦ (W_seq N ω - 1) ^ 2) =
          fun ω ↦ ((g ω) ^ 2 + 2 * (μ_seq N - 1) * g ω) + (μ_seq N - 1) ^ 2 := by
        ext ω; dsimp [g]; ring
      rw [hexp, integral_add (hg_L2.integrable_sq.fun_add (hg_int.const_mul _))
          (integrable_const _),
        integral_add hg_L2.integrable_sq (hg_int.const_mul _), integral_const_mul, hg_mean,
        integral_const]
      simp [g]
    have h_pair_le (t s : Fin T) :
        ∫ ω, ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N) ∂μ ≤
          max M₄ 0 * linearFilterSqMatrix a T t s +
            2 * (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
      have hSt2 : MemLp (fun ω ↦ (S N t ω) ^ 2) 2 μ := memLp_sq_two_of_memLp_four (hS_L4 N t)
      have hSs2 : MemLp (fun ω ↦ (S N s ω) ^ 2) 2 μ := memLp_sq_two_of_memLp_four (hS_L4 N s)
      have hprod_int := integrable_mul_of_memLp_two hSt2 hSs2
      have hcov_eq : ∫ ω, ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N) ∂μ =
          (∫ ω, (S N t ω) ^ 2 * (S N s ω) ^ 2 ∂μ) - (μ_seq N) ^ 2 := by
        have hexp : (fun ω ↦ ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N)) =
            fun ω ↦ (((S N t ω) ^ 2 * (S N s ω) ^ 2 - μ_seq N * (S N t ω) ^ 2) -
              μ_seq N * (S N s ω) ^ 2) + (μ_seq N) ^ 2 := by ext ω; ring
        rw [hexp, integral_add
            ((hprod_int.sub' ((hSt2.integrable one_le_two).const_mul _)).sub'
              ((hSs2.integrable one_le_two).const_mul _)) (integrable_const _),
          integral_sub (hprod_int.sub' ((hSt2.integrable one_le_two).const_mul _))
            ((hSs2.integrable one_le_two).const_mul _),
          integral_sub hprod_int ((hSt2.integrable one_le_two).const_mul _),
          integral_const_mul, integral_const_mul, integral_const, hS_sq_int N t, hS_sq_int N s]
        simp; ring
      rw [hcov_eq]
      have hct_sq : ∑ u ∈ I_N, (cCoeff a N (t : ℤ) u) ^ 2 = μ_seq N := by
        simpa [μ_seq, Nat.sub_zero, sq] using
          sum_cCoeff_symm_eq a t t (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      have hcs_sq : ∑ u ∈ I_N, (cCoeff a N (s : ℤ) u) ^ 2 = μ_seq N := by
        simpa [μ_seq, Nat.sub_zero, sq] using
          sum_cCoeff_symm_eq a s s (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      have h_id := integral_sq_mul_sq_sub_eq I_N (cCoeff a N (t : ℤ)) (cCoeff a N (s : ℤ))
        h_ind_z (fun u _ ↦ hz.memLp_four u j) (fun u _ ↦ hz.mean_zero u j)
        (fun u _ ↦ hz.sq_mean_one u j)
      have hSt_eq (ω : Ω) : ∑ u ∈ I_N, cCoeff a N (t : ℤ) u * z u j ω = S N t ω :=
        sum_cCoeff_mul_eq a t (fun u ↦ z u j ω)
      have hSs_eq (ω : Ω) : ∑ u ∈ I_N, cCoeff a N (s : ℤ) u * z u j ω = S N s ω :=
        sum_cCoeff_mul_eq a s (fun u ↦ z u j ω)
      simp only [hSt_eq, hSs_eq] at h_id
      rw [hct_sq, hcs_sq, ← sq] at h_id
      rw [h_id]
      have hcross_eq : ∑ u ∈ I_N, cCoeff a N (t : ℤ) u * cCoeff a N (s : ℤ) u =
          γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ))) :=
        sum_cCoeff_symm_eq a t s (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      rw [hcross_eq]
      have hkurt_le : ∑ u ∈ I_N, ((∫ ω, (z u j ω) ^ 4 ∂μ) - 3) *
            (cCoeff a N (t : ℤ) u) ^ 2 * (cCoeff a N (s : ℤ) u) ^ 2 ≤
          max M₄ 0 * linearFilterSqMatrix a T t s := by
        let h := Int.natAbs ((t : ℤ) - (s : ℤ))
        have h_entry_summable : Summable (fun q : ℕ ↦ (a q) ^ 2 * (a (q + h)) ^ 2) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
            (hf.summable_sq.mul_right 1)
          rw [← hf.tsum_sq_eq_one]
          exact mul_le_mul_of_nonneg_left
            (hf.summable_sq.le_tsum (q + h) (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
        calc ∑ u ∈ I_N, ((∫ ω, (z u j ω) ^ 4 ∂μ) - 3) *
              (cCoeff a N (t : ℤ) u) ^ 2 * (cCoeff a N (s : ℤ) u) ^ 2
            ≤ ∑ u ∈ I_N, max M₄ 0 * ((cCoeff a N (t : ℤ) u) ^ 2 * (cCoeff a N (s : ℤ) u) ^ 2) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (by linarith [hz.fourth_moment_le u j, le_max_left M₄ 0]) (by positivity)
          _ = max M₄ 0 * ∑ q ∈ Finset.range (N - h), (a q) ^ 2 * (a (q + h)) ^ 2 := by
              rw [← Finset.mul_sum]
              congr 1
              exact sum_cCoeff_symm_eq a t s (fun x y ↦ x ^ 2 * y ^ 2)
                (fun _ ↦ by simp) (fun _ ↦ by simp) (fun x y ↦ mul_comm _ _)
          _ ≤ max M₄ 0 * linearFilterSqMatrix a T t s := by
              rw [linearFilterSqMatrix_apply]
              exact mul_le_mul_of_nonneg_left
                (h_entry_summable.sum_le_tsum _ (fun _ _ ↦ by positivity)) (le_max_right M₄ 0)
      linarith
    have h_var_eq : ∫ ω, (W_seq N ω - μ_seq N) ^ 2 ∂μ =
        (1 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
          ∫ ω, ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N) ∂μ := by
      have hw_diff (ω : Ω) : W_seq N ω - μ_seq N =
          (1 / (T : ℝ)) * ∑ t : Fin T, ((S N t ω) ^ 2 - μ_seq N) := by
        dsimp [W_seq]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hT_pos.ne']
      have hsq_expand (ω : Ω) : (W_seq N ω - μ_seq N) ^ 2 =
          (1 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
            ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N) := by
        rw [hw_diff ω, mul_pow, _root_.one_div_pow, sq (∑ t : Fin T, _), Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      have h_int_ts (t s : Fin T) :
          Integrable (fun ω ↦ ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N)) μ :=
        integrable_mul_of_memLp_two
          ((memLp_sq_two_of_memLp_four (hS_L4 N t)).sub (memLp_const _))
          ((memLp_sq_two_of_memLp_four (hS_L4 N s)).sub (memLp_const _))
      simp_rw [hsq_expand]
      rw [integral_const_mul,
        integral_finsetSum (Finset.univ : Finset (Fin T)) (f := fun t ω ↦
          ∑ s : Fin T, ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N))
          (fun t _ ↦ integrable_finsetSum (Finset.univ : Finset (Fin T)) fun s _ ↦ h_int_ts t s)]
      refine congrArg ((1 / (T : ℝ) ^ 2) * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      exact integral_finsetSum (Finset.univ : Finset (Fin T)) (f := fun s ω ↦
        ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N)) (fun s _ ↦ h_int_ts t s)
    rw [h_bias, h_var_eq]
    have h_sum_le : ∑ t : Fin T, ∑ s : Fin T,
          ∫ ω, ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N) ∂μ ≤
        max M₄ 0 * (2 * (T : ℝ)) + 2 * ∑ t : Fin T, ∑ s : Fin T,
          (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
      calc ∑ t : Fin T, ∑ s : Fin T,
            ∫ ω, ((S N t ω) ^ 2 - μ_seq N) * ((S N s ω) ^ 2 - μ_seq N) ∂μ
          ≤ ∑ t : Fin T, ∑ s : Fin T, (max M₄ 0 * linearFilterSqMatrix a T t s +
              2 * (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ h_pair_le t s
        _ = max M₄ 0 * (∑ t : Fin T, ∑ s : Fin T, linearFilterSqMatrix a T t s) +
              2 * ∑ t : Fin T, ∑ s : Fin T,
                (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ max M₄ 0 * (2 * (T : ℝ)) + 2 * ∑ t : Fin T, ∑ s : Fin T,
              (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left
              (sum_linearFilterSqMatrix_le_two_mul T hf.summable_sq hf.tsum_sq_eq_one.le)
              (le_max_right M₄ 0)]
    have h_div : (1 / (T : ℝ) ^ 2) * (max M₄ 0 * (2 * (T : ℝ)) +
          2 * ∑ t : Fin T, ∑ s : Fin T, (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) =
        (2 * max M₄ 0) / (T : ℝ) + (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
          (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by
      field_simp [hT_pos.ne']
    dsimp [B_seq]
    linarith [mul_le_mul_of_nonneg_left h_sum_le (show 0 ≤ 1 / (T : ℝ) ^ 2 by positivity)]
  have hB_tendsto : Filter.Tendsto B_seq Filter.atTop (nhds B_lim) := by
    have hγ_tendsto (h : ℕ) :
        Filter.Tendsto (fun N ↦ (γ_part N h) ^ 2) Filter.atTop
          (nhds ((linearFilterAutocov a h) ^ 2)) := by
      have hsub_atTop : Filter.Tendsto (fun N : ℕ ↦ N - h) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦
          Filter.eventually_atTop.mpr ⟨b + h, fun N hN ↦ by omega⟩
      rw [linearFilterAutocov_def]
      simpa only [Function.comp_apply] using
        (((summable_mul_shift hf.summable_sq h).hasSum.tendsto_sum_nat).comp hsub_atTop).pow 2
    have hdouble_tendsto : Filter.Tendsto
        (fun N ↦ ∑ t : Fin T, ∑ s : Fin T, (γ_part N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2)
        Filter.atTop
        (nhds (∑ t : Fin T, ∑ s : Fin T,
          (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2)) :=
      tendsto_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
        tendsto_finsetSum (Finset.univ : Finset (Fin T)) fun s _ ↦ hγ_tendsto _
    have hμ_tendsto : Filter.Tendsto (fun N ↦ (μ_seq N - 1) ^ 2) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto μ_seq Filter.atTop (nhds 1) := by
        rw [← hf.tsum_sq_eq_one]; exact hf.summable_sq.hasSum.tendsto_sum_nat
      simpa using (h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    dsimp [B_seq, B_lim]
    simpa using ((tendsto_const_nhds (x := (2 * max M₄ 0) / (T : ℝ))).add
      (hdouble_tendsto.const_mul (2 / (T : ℝ) ^ 2))).add hμ_tendsto
  let Δ (N : ℕ) (ω : Ω) : ℝ := ∑ t : Fin T, (f (t : ℤ) j ω - S N t ω) ^ 2
  have hΔ_int (N : ℕ) : Integrable (Δ N) μ :=
    integrable_finsetSum Finset.univ fun t _ ↦
      ((hf.memLp_two (t : ℤ) j).sub ((hS_L4 N t).mono_exponent (by norm_num))).integrable_sq
  have hΔ_tendsto : Filter.Tendsto (fun N ↦ ∫ ω, Δ N ω ∂μ) Filter.atTop (nhds 0) := by
    have heq (N : ℕ) : ∫ ω, Δ N ω ∂μ =
        ∑ t : Fin T, ∫ ω, (f (t : ℤ) j ω - S N t ω) ^ 2 ∂μ :=
      integral_finsetSum Finset.univ fun t _ ↦
        ((hf.memLp_two (t : ℤ) j).sub ((hS_L4 N t).mono_exponent (by norm_num))).integrable_sq
    simp_rw [heq]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin T)) (a := fun _ ↦ (0 : ℝ)) fun t _ ↦
      hf.l2_tendsto (t : ℤ) j
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΔ_int hΔ_tendsto).exists_seq_tendsto_ae
  have hW_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k ↦ (W_seq (φ k) ω - 1) ^ 2)
      Filter.atTop (nhds ((W ω - 1) ^ 2)) := by
    filter_upwards [hφ_ae] with ω hω
    have ht_lim (t : Fin T) : Filter.Tendsto (fun k ↦ (S (φ k) t ω) ^ 2)
        Filter.atTop (nhds ((f (t : ℤ) j ω) ^ 2)) := by
      have hsq0 : Filter.Tendsto (fun k ↦ (f (t : ℤ) j ω - S (φ k) t ω) ^ 2)
          Filter.atTop (nhds 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun k ↦ Finset.single_le_sum (f := fun s : Fin T ↦ (f (s : ℤ) j ω - S (φ k) s ω) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)) hω
      have hdiff0 : Filter.Tendsto (fun k ↦ f (t : ℤ) j ω - S (φ k) t ω)
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at hsq0 ⊢
        intro ε hε
        obtain ⟨K, hK⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨K, fun k hk ↦ ?_⟩
        have h1 := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
        rw [Real.dist_eq, sub_zero]
        nlinarith [sq_abs (f (t : ℤ) j ω - S (φ k) t ω), abs_nonneg (f (t : ℤ) j ω - S (φ k) t ω)]
      exact (by simpa using (tendsto_const_nhds (x := f (t : ℤ) j ω)).sub hdiff0 :
        Filter.Tendsto (fun k ↦ S (φ k) t ω) Filter.atTop (nhds (f (t : ℤ) j ω))).pow 2
    exact (((tendsto_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦ ht_lim t).const_mul
      (1 / (T : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
  have hW_L2 : MemLp W 2 μ := hf.memLp_sample_sq_two hz T j
  have h_var_eq : ProbabilityTheory.variance W μ = ∫ ω, (W ω - 1) ^ 2 ∂μ := by
    rw [ProbabilityTheory.variance_eq_integral hW_L2.aestronglyMeasurable.aemeasurable,
      hf.integral_sample_sq_eq_one hz hT j]
  have h_lint : ∫⁻ ω, ENNReal.ofReal ((W ω - 1) ^ 2) ∂μ ≤ ENNReal.ofReal B_lim := by
    have hae_eq : (fun ω ↦ ENNReal.ofReal ((W ω - 1) ^ 2)) =ᵐ[μ]
        fun ω ↦ Filter.liminf (fun k ↦ ENNReal.ofReal ((W_seq (φ k) ω - 1) ^ 2))
          Filter.atTop := by
      filter_upwards [hW_ae] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    have hmeas (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((W_seq (φ k) ω - 1) ^ 2)) μ := by
      have hw_meas : AEStronglyMeasurable (W_seq (φ k)) μ :=
        ((memLp_finsetSum Finset.univ fun t _ ↦
          memLp_sq_two_of_memLp_four (hS_L4 (φ k) t)).const_mul
            (1 / (T : ℝ))).aestronglyMeasurable
      exact ((hw_meas.sub aestronglyMeasurable_const).pow 2).aemeasurable.ennreal_ofReal
    refine (lintegral_liminf_le' hmeas).trans ?_
    have h_step (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((W_seq (φ k) ω - 1) ^ 2) ∂μ ≤
        ENNReal.ofReal (B_seq (φ k)) := by
      have hw_sub_int : Integrable (fun ω ↦ (W_seq (φ k) ω - 1) ^ 2) μ :=
        (((memLp_finsetSum Finset.univ fun t _ ↦
          memLp_sq_two_of_memLp_four (hS_L4 (φ k) t)).const_mul
            (1 / (T : ℝ))).sub (memLp_const 1)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hw_sub_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hW_seq_bound (φ k))
    have h_rhs_tendsto : Filter.Tendsto (fun k ↦ ENNReal.ofReal (B_seq (φ k)))
        Filter.atTop (nhds (ENNReal.ofReal B_lim)) :=
      (ENNReal.continuous_ofReal.tendsto B_lim).comp (hB_tendsto.comp hφ_mono.tendsto_atTop)
    exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall h_step)).trans_eq
      h_rhs_tendsto.liminf_eq
  have hB_lim_nn : 0 ≤ B_lim := by
    dsimp [B_lim]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hw_sub_int : Integrable (fun ω ↦ (W ω - 1) ^ 2) μ :=
    (hW_L2.sub (memLp_const 1)).integrable_sq
  rw [h_var_eq]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint
  rw [← ofReal_integral_eq_lintegral_ofReal hw_sub_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal hB_lim_nn] at htr
  exact htr

/-! ### Section 2: Stochastic Order Rates for Sample Second Moments and Sample Gram Matrices -/

/-- Unconditional $o_{\mathbb{P}}(1)$ consistency of causal linear process sample second moments
under a fixed square-summable filter $a$ as $T_n \to \infty$. -/
theorem isLittleOInProb_causal_sample_sq_sub_one {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {z f : ℕ → ℤ → ι → Ω → ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ a (z n) (f n)) (j : ι) :
    IsLittleOInProb μ
      (fun n ω ↦ ((1 / (T n : ℝ)) * ∑ t : Fin (T n), (f n (t : ℤ) j ω) ^ 2) - 1)
      (fun _ ↦ 1) := by
  refine isLittleOInProb_of_variance_tendsto_zero
    (fun n ↦ (hf n).memLp_sample_sq_two (hz n) (T n) j)
    (fun n ↦ (hf n).integral_sample_sq_eq_one (hz n) (hT_pos n) j) ?_
  have h1 : Filter.Tendsto (fun n ↦ (2 * max M₄ 0) / (T n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hT
  have h2 : Filter.Tendsto (fun n ↦ (2 / (T n : ℝ) ^ 2) *
      ∑ t : Fin (T n), ∑ s : Fin (T n),
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) Filter.atTop (nhds 0) := by
    have havg := tendsto_avg_sq_linearFilterAutocov_zero (hf 0).summable_sq (hf 0).tsum_sq_eq_one hT
    have heq (n : ℕ) : (2 / (T n : ℝ) ^ 2) *
        (∑ t : Fin (T n), ∑ s : Fin (T n),
          (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) =
        2 * ((1 / (T n : ℝ) ^ 2) * ∑ t : Fin (T n), ∑ s : Fin (T n),
          (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) := by ring
    simp_rw [heq]; simpa using havg.const_mul 2
  refine squeeze_zero (fun n ↦ ProbabilityTheory.variance_nonneg _ _)
    (fun n ↦ (hf n).variance_sample_sq_le (hz n) (hT_pos n) j) ?_
  simpa using h1.add h2

/-- Under uniformly bounded square-summable autocovariances $\sum_{h=0}^\infty \gamma_{a_n}(h)^2 \le
B_\gamma$, the causal linear process sample second moment achieves the $O_{\mathbb{P}}(T_n^{-1/2})$
rate. -/
theorem isBigOInProb_causal_sample_sq_sub_one_of_summable_sq_autocov
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M₄ B_γ : ℝ} {a : ℕ → ℕ → ℝ} {T : ℕ → ℕ} {z f : ℕ → ℤ → ι → Ω → ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ (a n) (z n) (f n))
    (hγ_sum : ∀ n, Summable (fun h ↦ (linearFilterAutocov (a n) h) ^ 2))
    (hγ_le : ∀ n, (∑' h, (linearFilterAutocov (a n) h) ^ 2) ≤ B_γ) (j : ι) :
    IsBigOInProb μ
      (fun n ω ↦ ((1 / (T n : ℝ)) * ∑ t : Fin (T n), (f n (t : ℤ) j ω) ^ 2) - 1)
      (fun n ↦ (T n : ℝ) ^ (- (1 / 2 : ℝ))) := by
  have hBγ_nn : 0 ≤ B_γ := (tsum_nonneg fun _ ↦ sq_nonneg _).trans (hγ_le 0)
  refine isBigOInProb_sample_second_moment_sub_one
    (C := 2 * max M₄ 0 + 4 * B_γ) (by positivity) hT_pos
    (fun n ↦ (hf n).memLp_sample_sq_two (hz n) (T n) j)
    (fun n ↦ (hf n).integral_sample_sq_eq_one (hz n) (hT_pos n) j) fun n ↦ ?_
  have hTn_pos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT_pos n
  refine ((hf n).variance_sample_sq_le (hz n) (hT_pos n) j).trans ?_
  have h_toep : ∑ t : Fin (T n), ∑ s : Fin (T n),
        (linearFilterAutocov (a n) (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤
      2 * (T n : ℝ) * B_γ :=
    (sum_sq_linearFilterAutocov_le (T n) (hγ_sum n)).trans
      (mul_le_mul_of_nonneg_left (hγ_le n) (by positivity))
  calc (2 * max M₄ 0) / (T n : ℝ) + (2 / (T n : ℝ) ^ 2) * ∑ t : Fin (T n), ∑ s : Fin (T n),
          (linearFilterAutocov (a n) (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2
      ≤ (2 * max M₄ 0) / (T n : ℝ) + (2 / (T n : ℝ) ^ 2) * (2 * (T n : ℝ) * B_γ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h_toep (by positivity))
    _ = (2 * max M₄ 0 + 4 * B_γ) / (T n : ℝ) := by field_simp [hTn_pos.ne']; ring

private theorem abs_mul_le_half_sq_add_sq (x y : ℝ) : |x * y| ≤ ((x ^ 2) + (y ^ 2)) / 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

private theorem causal_gram_opNorm_le {T r : ℕ} (M : Fin T → Fin r → ℝ) :
    ‖(1 / (T : ℝ)) • ((Matrix.of M)ᵀ * Matrix.of M)‖ ≤
      (r : ℝ) * ∑ j : Fin r, (1 / (T : ℝ)) * ∑ t : Fin T, (M t j) ^ 2 := by
  let G : Matrix (Fin r) (Fin r) ℝ := (1 / (T : ℝ)) • ((Matrix.of M)ᵀ * Matrix.of M)
  have hdom (i j : Fin r) : |G i j| ≤ (G i i + G j j) / 2 := by
    simp only [G, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (T : ℝ)), ← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    simpa only [← sq] using abs_mul_le_half_sq_add_sq (M t i) (M t j)
  have hnorm := l2_opNorm_le_card_mul_trace_of_symm_diag_dom G hdom
  have htrace : (Fintype.card (Fin r) : ℝ) * G.trace =
      (r : ℝ) * ∑ j : Fin r, (1 / (T : ℝ)) * ∑ t : Fin T, (M t j) ^ 2 := by
    simp only [Fintype.card_fin, Matrix.trace, Matrix.diag, G, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← sq]
  exact hnorm.trans_eq htrace

/-- Euclidean operator-norm bound $\|\mathbf{F}_n^\top \mathbf{F}_n / T_n\| = O_{\mathbb{P}}(1)$
for vector causal linear factor processes under Assumption (V2). -/
theorem isBigOInProb_causal_gram_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} {M₄ : ℝ}
    {a : ℕ → ℕ → ℝ} {T : ℕ → ℕ} {z f : ℕ → ℤ → Fin r → Ω → ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ (a n) (z n) (f n)) :
    IsBigOInProb μ
      (fun n ω ↦ ‖(1 / (T n : ℝ)) •
        ((Matrix.of fun (t : Fin (T n)) (j : Fin r) ↦ f n (t : ℤ) j ω)ᵀ *
          Matrix.of fun (t : Fin (T n)) (j : Fin r) ↦ f n (t : ℤ) j ω)‖)
      (fun _ ↦ 1) := by
  let Y (n : ℕ) (ω : Ω) : ℝ :=
    (r : ℝ) * ∑ j : Fin r, (1 / (T n : ℝ)) * ∑ t : Fin (T n), (f n (t : ℤ) j ω) ^ 2
  have hY_nn (n : ℕ) (ω : Ω) : 0 ≤ Y n ω :=
    mul_nonneg (Nat.cast_nonneg r)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hY_int (n : ℕ) : Integrable (Y n) μ := by
    dsimp [Y]
    exact (integrable_finsetSum (Finset.univ : Finset (Fin r)) fun j _ ↦
      (integrable_finsetSum (Finset.univ : Finset (Fin (T n))) fun t _ ↦
        ((hf n).memLp_two (t : ℤ) j).integrable_sq).const_mul (1 / (T n : ℝ))).const_mul (r : ℝ)
  have hXY : ∀ᶠ n in Filter.atTop, ∀ ω,
      |‖(1 / (T n : ℝ)) •
        ((Matrix.of fun (t : Fin (T n)) (j : Fin r) ↦ f n (t : ℤ) j ω)ᵀ *
          Matrix.of fun (t : Fin (T n)) (j : Fin r) ↦ f n (t : ℤ) j ω)‖| ≤ Y n ω :=
    Filter.Eventually.of_forall fun n ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact causal_gram_opNorm_le (fun (t : Fin (T n)) (j : Fin r) ↦ f n (t : ℤ) j ω)
  have hint : ∀ᶠ n in Filter.atTop, ∫ ω, Y n ω ∂μ ≤ (r : ℝ) ^ 2 * |(1 : ℝ)| :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp [Y]
      rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin r)) fun j _ ↦
        (integrable_finsetSum (Finset.univ : Finset (Fin (T n))) fun t _ ↦
          ((hf n).memLp_two (t : ℤ) j).integrable_sq).const_mul (1 / (T n : ℝ))]
      simp_rw [(hf n).integral_sample_sq_eq_one (hz n) (hT_pos n)]
      simp [sq]
  exact isBigOInProb_of_nonneg_integral_le (sq_nonneg (r : ℝ)) hY_nn hY_int hXY hint

private theorem causal_weighted_gram_opNorm_le {T r1 r2 : ℕ}
    {d_diag : Fin r2 → ℝ} (hd : ∀ i, 0 ≤ d_diag i) (F_val : Fin T → Fin r1 → Fin r2 → ℝ) :
    ‖(1 / (T : ℝ)) • ∑ t : Fin T,
        (Matrix.of (F_val t)) * Matrix.diagonal d_diag * (Matrix.of (F_val t))ᵀ‖ ≤
      (r1 : ℝ) * ∑ j : Fin r1, ∑ i : Fin r2,
        d_diag i * ((1 / (T : ℝ)) * ∑ t : Fin T, (F_val t j i) ^ 2) := by
  let B : Matrix (Fin r1) (Fin r1) ℝ :=
    (1 / (T : ℝ)) • ∑ t : Fin T,
      (Matrix.of (F_val t)) * Matrix.diagonal d_diag * (Matrix.of (F_val t))ᵀ
  have hentry (t : Fin T) (j₁ j₂ : Fin r1) :
      ((Matrix.of (F_val t)) * Matrix.diagonal d_diag * (Matrix.of (F_val t))ᵀ) j₁ j₂ =
        ∑ i : Fin r2, d_diag i * (F_val t j₁ i * F_val t j₂ i) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
    ring
  have hdom (j₁ j₂ : Fin r1) : |B j₁ j₂| ≤ (B j₁ j₁ + B j₂ j₂) / 2 := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hentry]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (T : ℝ)), ← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hd i), ← sq, ← sq, ← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_half_sq_add_sq _ _) (hd i)
  have hnorm := l2_opNorm_le_card_mul_trace_of_symm_diag_dom B hdom
  have htrace : (Fintype.card (Fin r1) : ℝ) * B.trace =
      (r1 : ℝ) * ∑ j : Fin r1, ∑ i : Fin r2,
        d_diag i * ((1 / (T : ℝ)) * ∑ t : Fin T, (F_val t j i) ^ 2) := by
    simp only [Fintype.card_fin, Matrix.trace, Matrix.diag, B, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, hentry, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  exact hnorm.trans_eq htrace

/-- Euclidean operator-norm bound $\|T_n^{-1} \sum_{t=1}^{T_n} \mathbf{F}_t \mathbf{D}
\mathbf{F}_t^\top\| = O_{\mathbb{P}}(s_n)$ for matrix causal linear factor processes under
Assumption (M2) whenever $\mathrm{tr}(\mathbf{D}) \le C |s_n|$. -/
theorem isBigOInProb_causal_weighted_gram_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r1 r2 : ℕ} {M₄ C : ℝ}
    {a : ℕ → ℕ → ℝ} {T : ℕ → ℕ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {d_diag : ℕ → Fin r2 → ℝ} {s : ℕ → ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ (a n) (z n) (f n))
    (hd_nonneg : ∀ n i, 0 ≤ d_diag n i) (hC : 0 ≤ C)
    (hd_sum : ∀ n, (∑ i : Fin r2, d_diag n i) ≤ C * |s n|) :
    IsBigOInProb μ
      (fun n ω ↦ ‖(1 / (T n : ℝ)) • ∑ t : Fin (T n),
        (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω) *
          Matrix.diagonal (d_diag n) *
          (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)ᵀ‖) s := by
  let Y (n : ℕ) (ω : Ω) : ℝ :=
    (r1 : ℝ) * ∑ j : Fin r1, ∑ i : Fin r2,
      d_diag n i * ((1 / (T n : ℝ)) * ∑ t : Fin (T n), (f n (t : ℤ) (j, i) ω) ^ 2)
  have hY_nn (n : ℕ) (ω : Ω) : 0 ≤ Y n ω :=
    mul_nonneg (Nat.cast_nonneg r1)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hd_nonneg n i) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hY_int (n : ℕ) : Integrable (Y n) μ := by
    dsimp [Y]
    exact (integrable_finsetSum (Finset.univ : Finset (Fin r1)) fun j _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin r2)) fun i _ ↦
        ((integrable_finsetSum (Finset.univ : Finset (Fin (T n))) fun t _ ↦
          ((hf n).memLp_two (t : ℤ) (j, i)).integrable_sq).const_mul
            (1 / (T n : ℝ))).const_mul (d_diag n i)).const_mul (r1 : ℝ)
  have hXY : ∀ᶠ n in Filter.atTop, ∀ ω,
      |‖(1 / (T n : ℝ)) • ∑ t : Fin (T n),
        (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω) *
          Matrix.diagonal (d_diag n) *
          (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)ᵀ‖| ≤ Y n ω :=
    Filter.Eventually.of_forall fun n ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact causal_weighted_gram_opNorm_le (hd_nonneg n)
        (fun (t : Fin (T n)) (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)
  have hint : ∀ᶠ n in Filter.atTop, ∫ ω, Y n ω ∂μ ≤ ((r1 : ℝ) ^ 2 * C) * |s n| :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp [Y]
      rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin r1)) fun j _ ↦
        integrable_finsetSum (Finset.univ : Finset (Fin r2)) fun i _ ↦
          ((integrable_finsetSum (Finset.univ : Finset (Fin (T n))) fun t _ ↦
            ((hf n).memLp_two (t : ℤ) (j, i)).integrable_sq).const_mul
              (1 / (T n : ℝ))).const_mul (d_diag n i)]
      have hinner (j : Fin r1) : ∫ ω, ∑ i : Fin r2,
            d_diag n i * ((1 / (T n : ℝ)) * ∑ t : Fin (T n), (f n (t : ℤ) (j, i) ω) ^ 2) ∂μ =
          ∑ i : Fin r2, d_diag n i := by
        rw [integral_finsetSum (Finset.univ : Finset (Fin r2)) fun i _ ↦
          ((integrable_finsetSum (Finset.univ : Finset (Fin (T n))) fun t _ ↦
            ((hf n).memLp_two (t : ℤ) (j, i)).integrable_sq).const_mul
              (1 / (T n : ℝ))).const_mul (d_diag n i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, (hf n).integral_sample_sq_eq_one (hz n) (hT_pos n) (j, i), mul_one]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (r1 : ℝ) * ((r1 : ℝ) * ∑ i : Fin r2, d_diag n i)
          = (r1 : ℝ) ^ 2 * ∑ i : Fin r2, d_diag n i := by ring
        _ ≤ (r1 : ℝ) ^ 2 * (C * |s n|) := mul_le_mul_of_nonneg_left (hd_sum n) (sq_nonneg _)
        _ = ((r1 : ℝ) ^ 2 * C) * |s n| := by ring
  exact isBigOInProb_of_nonneg_integral_le (mul_nonneg (sq_nonneg _) hC) hY_nn hY_int hXY hint

/-- Transpose dual of `isBigOInProb_causal_weighted_gram_opNorm`:
$\|T_n^{-1} \sum_{t=1}^{T_n} \mathbf{F}_t^\top \mathbf{D} \mathbf{F}_t\| = O_{\mathbb{P}}(s_n)$
whenever $\mathrm{tr}(\mathbf{D}) \le C |s_n|$. -/
theorem isBigOInProb_causal_weighted_gram_transpose_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r1 r2 : ℕ} {M₄ C : ℝ}
    {a : ℕ → ℕ → ℝ} {T : ℕ → ℕ} {z f : ℕ → ℤ → Fin r1 × Fin r2 → Ω → ℝ}
    {d_diag : ℕ → Fin r1 → ℝ} {s : ℕ → ℝ}
    (hT_pos : ∀ n, 0 < T n)
    (hz : ∀ n, IsIidStdInnovation μ M₄ (z n))
    (hf : ∀ n, IsCausalLinearProcess μ (a n) (z n) (f n))
    (hd_nonneg : ∀ n j, 0 ≤ d_diag n j) (hC : 0 ≤ C)
    (hd_sum : ∀ n, (∑ j : Fin r1, d_diag n j) ≤ C * |s n|) :
    IsBigOInProb μ
      (fun n ω ↦ ‖(1 / (T n : ℝ)) • ∑ t : Fin (T n),
        (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)ᵀ *
          Matrix.diagonal (d_diag n) *
          (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)‖) s := by
  have hbase := isBigOInProb_causal_weighted_gram_opNorm hT_pos
    (fun n ↦ (hz n).prodComm) (fun n ↦ (hf n).prodComm) hd_nonneg hC hd_sum
  refine hbase.mono_bound (Filter.Eventually.of_forall fun n ω ↦ le_of_eq ?_)
  have hsum :
      (∑ t : Fin (T n),
        (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)ᵀ *
          Matrix.diagonal (d_diag n) *
          (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)) =
      ∑ t : Fin (T n),
        (Matrix.of fun (j : Fin r2) (i : Fin r1) ↦ f n (t : ℤ) (i, j) ω) *
          Matrix.diagonal (d_diag n) *
          (Matrix.of fun (j : Fin r2) (i : Fin r1) ↦ f n (t : ℤ) (i, j) ω)ᵀ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htr : (Matrix.of fun (j : Fin r2) (i : Fin r1) ↦ f n (t : ℤ) (i, j) ω) =
        (Matrix.of fun (j : Fin r1) (i : Fin r2) ↦ f n (t : ℤ) (j, i) ω)ᵀ := by
      ext j i; rfl
    rw [htr, Matrix.transpose_transpose]
  rw [hsum]

end Papers.arxiv_2405_07294

end
