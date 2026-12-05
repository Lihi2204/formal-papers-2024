module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v1), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01100.SemiInfiniteExtension

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Stochastic and Deterministic Transients and Periodic Input Energy

This module establishes the series and Bartlett-window representations of the filtered noise
autocovariance and aliased power spectral density, the stochastic and deterministic finite-horizon
transient bounds, and the periodic excitation spectral lower bound and inverse norm estimate:

1. **Autocovariance series and Bartlett periodogram identity**: series formula `autocorr_eq_tsum`
   for $R_t = \sum_{s=0}^\infty \sigma_e^2 h_{s+t} h_s^\top$ and Fejér/Bartlett identity
   `aliasedPSD_eq_sum_autocorr` expressing $\Phi_{v,N}(k)$ as a Bartlett-weighted sum of two-sided
   autocovariances.
2. **Stochastic transient bound** (`\label{lem:stochastic_transient}`): uniform operator-norm
   estimate `norm_powerSpec_sub_aliasedPSD_le` bounding $\|\Phi_v(k) - \Phi_{v,N}(k)\|_{\mathrm{op}}
   \le 2 \|R\|_\star / N$.
3. **Deterministic transient bound** (`\label{lem:deterministic_transient}`): finite-horizon
   leakage/aliasing estimate `norm_transientMatrix_le` bounding
   $\|T_{k,N}\|_{\mathrm{op}} \le 2 \|G\|_\star D_u \sqrt{d_u} / \sqrt{N}$.
4. **Periodic input energy** (`\label{lem:PE}`): multi-period DFT scaling
   `stackedRealDft_periodic_eq`, Loewner lower bound `stackedRealDft_periodic_mul_conjTranspose_ge`,
   invertibility `invertible_stackedRealDft_periodic`, and inverse operator-norm bound
   `l2_opNorm_stackedRealDft_periodic_inv_le`.

## Main declarations

* `Papers.«arxiv-2404.01100».autocorr_eq_tsum`,
  `Papers.«arxiv-2404.01100».aliasedPSD_eq_sum_autocorr`.
* `Papers.«arxiv-2404.01100».norm_powerSpec_sub_aliasedPSD_le`.
* `Papers.«arxiv-2404.01100».norm_transientMatrix_le`.
* `Papers.«arxiv-2404.01100».stackedRealDft_periodic_eq`,
  `Papers.«arxiv-2404.01100».stackedRealDft_periodic_mul_conjTranspose_ge`,
  `Papers.«arxiv-2404.01100».invertible_stackedRealDft_periodic`,
  `Papers.«arxiv-2404.01100».l2_opNorm_stackedRealDft_periodic_inv_le`.

## Source correspondence

From `arXiv:2404.01100v1` (`sections/analysis.tex`, `sections/appendix.tex`):

* `\label{lem:stochastic_transient}`: `aliasedPSD_eq_sum_autocorr`,
  `norm_powerSpec_sub_aliasedPSD_le`.
* `\label{lem:deterministic_transient}`: `norm_transientMatrix_le`.
* `\label{lem:PE}`: `stackedRealDft_periodic_eq`, `stackedRealDft_periodic_mul_conjTranspose_ge`,
  `invertible_stackedRealDft_periodic`, `l2_opNorm_stackedRealDft_periodic_inv_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace Papers.arxiv_2404_01100

/-! ### 1. Autocorrelation Series and Bartlett Periodogram Identity -/

section AutocorrAndAliasedPSD

private lemma tendsto_integral_mul_of_tendsto_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} {fSeq gSeq : ℕ → Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfSeq : ∀ M, MemLp (fSeq M) 2 P) (hgSeq : ∀ M, MemLp (gSeq M) 2 P)
    (htf : Tendsto (fun M ↦ eLpNorm (fun ω ↦ fSeq M ω - f ω) 2 P) atTop (𝓝 0))
    (htg : Tendsto (fun M ↦ eLpNorm (fun ω ↦ gSeq M ω - g ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∫ ω, fSeq M ω * gSeq M ω ∂P) atTop (𝓝 (∫ ω, f ω * g ω ∂P)) := by
  have hLp_f : Tendsto (fun M ↦ (hfSeq M).toLp (fSeq M)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp, Pi.sub_def] using htf
  have hLp_g : Tendsto (fun M ↦ (hgSeq M).toLp (gSeq M)) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp, Pi.sub_def] using htg
  have heq_M : ∀ M, ⟪(hgSeq M).toLp (gSeq M), (hfSeq M).toLp (fSeq M)⟫_ℝ =
      ∫ ω, fSeq M ω * gSeq M ω ∂P := fun M ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hgSeq M).coeFn_toLp, (hfSeq M).coeFn_toLp] with ω hωg hωf
    simp [hωg, hωf]
  have heq_lim : ⟪hg.toLp g, hf.toLp f⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with ω hωg hωf
    simp [hωg, hωf]
  simpa only [heq_M, heq_lim] using Tendsto.inner (𝕜 := ℝ) hLp_g hLp_f

private noncomputable def truncNoise {Ω : Type*} {d_u d_y d_e : ℕ}
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (i : Fin d_u) (t : ℤ) (M : ℕ) (r : Fin d_y) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range M, (h s *ᵥ fun q ↦ e i (t - (s : ℤ)) q ω) r

private lemma memLp_truncNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t : ℤ) (M : ℕ) (r : Fin d_y) :
    MemLp (truncNoise h e i t M r) 2 P := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).1 he
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  have hexp : truncNoise h e i t M r =
      ∑ s ∈ Finset.range M, ∑ q : Fin d_e, fun ω ↦ h s r q * e i (t - (s : ℤ)) q ω := by
    ext ω; simp [truncNoise, Matrix.mulVec, dotProduct]
  rw [hexp]
  refine memLp_finsetSum' (Finset.range M) fun s _ ↦ memLp_finsetSum' Finset.univ fun q _ ↦ ?_
  exact ((he'.2.2.2.2.2 i (t - (s : ℤ)) q).memLp 2).const_mul (h s r q)

private lemma integral_noise_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_e : ℕ} {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ}
    (he : IsSubgaussianNoise P e σ_e K) (i : Fin d_u) (z₁ z₂ : ℤ) (q₁ q₂ : Fin d_e) :
    ∫ ω, e i z₁ q₁ ω * e i z₂ q₂ ω ∂P = if z₁ = z₂ ∧ q₁ = q₂ then σ_e ^ 2 else 0 := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).1 he
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  by_cases hzq : z₁ = z₂ ∧ q₁ = q₂
  · rcases hzq with ⟨rfl, rfl⟩
    simpa only [and_self, ↓reduceIte, sq] using he'.2.2.2.2.1 i z₁ q₁
  · simp only [hzq, ↓reduceIte]
    have hne : (i, z₁, q₁) ≠ (i, z₂, q₂) := fun heq ↦
      hzq ⟨congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩
    rw [(he'.2.2.1.indepFun hne).integral_fun_mul_eq_mul_integral
      ((he'.2.2.2.2.2 i z₁ q₁).memLp 2).aestronglyMeasurable
      ((he'.2.2.2.2.2 i z₂ q₂).memLp 2).aestronglyMeasurable,
      he'.2.2.2.1 i z₁ q₁, zero_mul]

private lemma integral_truncNoise_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t₀ : ℤ) (d M : ℕ) (r₁ r₂ : Fin d_y) :
    ∫ ω, truncNoise h e i (t₀ + (d : ℤ)) (M + d) r₁ ω * truncNoise h e i t₀ M r₂ ω ∂P =
      ∑ s ∈ Finset.range M, (σ_e ^ 2 • (h (s + d) * (h s)ᵀ)) r₁ r₂ := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).1 he
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  have hm : ∀ z q, MemLp (e i z q) 2 P := fun z q ↦ (he'.2.2.2.2.2 i z q).memLp 2
  let term (s₂ s₁ : ℕ) (q₂ q₁ : Fin d_e) (ω : Ω) : ℝ :=
    (h s₁ r₁ q₁ * h s₂ r₂ q₂) * (e i (t₀ + (d : ℤ) - (s₁ : ℤ)) q₁ ω * e i (t₀ - (s₂ : ℤ)) q₂ ω)
  have hint0 : ∀ s₂ s₁ q₂ q₁, Integrable (term s₂ s₁ q₂ q₁) P := fun s₂ s₁ q₂ q₁ ↦
    ((hm _ q₁).integrable_mul (hm _ q₂)).const_mul _
  have hint1 : ∀ s₂ s₁ q₂, Integrable (fun ω ↦ ∑ q₁ : Fin d_e, term s₂ s₁ q₂ q₁ ω) P :=
    fun s₂ s₁ q₂ ↦ integrable_finsetSum Finset.univ fun q₁ _ ↦ hint0 s₂ s₁ q₂ q₁
  have hint2 : ∀ s₂ s₁, Integrable (fun ω ↦ ∑ q₂ : Fin d_e, ∑ q₁ : Fin d_e, term s₂ s₁ q₂ q₁ ω) P :=
    fun s₂ s₁ ↦ integrable_finsetSum Finset.univ fun q₂ _ ↦ hint1 s₂ s₁ q₂
  have hint3 : ∀ s₂, Integrable
      (fun ω ↦ ∑ s₁ ∈ Finset.range (M + d), ∑ q₂ : Fin d_e, ∑ q₁ : Fin d_e, term s₂ s₁ q₂ q₁ ω) P :=
    fun s₂ ↦ integrable_finsetSum (Finset.range (M + d)) fun s₁ _ ↦ hint2 s₂ s₁
  have hexp : ∀ ω, truncNoise h e i (t₀ + (d : ℤ)) (M + d) r₁ ω * truncNoise h e i t₀ M r₂ ω =
      ∑ s₂ ∈ Finset.range M, ∑ s₁ ∈ Finset.range (M + d),
        ∑ q₂ : Fin d_e, ∑ q₁ : Fin d_e, term s₂ s₁ q₂ q₁ ω := fun ω ↦ by
    dsimp only [truncNoise, term, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q₁ _ ↦ by ring
  simp_rw [hexp]
  refine (integral_finsetSum (Finset.range M) fun s₂ _ ↦ hint3 s₂).trans ?_
  refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
  refine (integral_finsetSum (Finset.range (M + d)) fun s₁ _ ↦ hint2 s₂ s₁).trans ?_
  rw [Finset.sum_eq_single (s₂ + d)]
  · refine (integral_finsetSum Finset.univ fun q₂ _ ↦ hint1 s₂ (s₂ + d) q₂).trans ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    refine (integral_finsetSum Finset.univ fun q₁ _ ↦ hint0 s₂ (s₂ + d) q₂ q₁).trans ?_
    rw [Finset.sum_eq_single q₂]
    · dsimp [term]
      rw [integral_const_mul, integral_noise_mul_eq he]
      split_ifs with hcond
      · ring
      · exact False.elim (hcond ⟨by omega, rfl⟩)
    · intro q₁ _ hq₁
      dsimp [term]
      rw [integral_const_mul, integral_noise_mul_eq he]
      simp [hq₁]
    · intro hq₂; exact absurd (Finset.mem_univ q₂) hq₂
  · intro s₁ _ hs₁
    refine (integral_finsetSum Finset.univ fun q₂ _ ↦ hint1 s₂ s₁ q₂).trans ?_
    refine Finset.sum_eq_zero fun q₂ _ ↦ ?_
    refine (integral_finsetSum Finset.univ fun q₁ _ ↦ hint0 s₂ s₁ q₂ q₁).trans ?_
    refine Finset.sum_eq_zero fun q₁ _ ↦ ?_
    dsimp [term]
    rw [integral_const_mul, integral_noise_mul_eq he]
    have hz : t₀ + (d : ℤ) - (s₁ : ℤ) ≠ t₀ - (s₂ : ℤ) := by omega
    simp [hz]
  · intro hs₂d
    exact absurd (Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hs₂) d)) hs₂d

private lemma tendsto_sum_cov_filteredNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t₀ : ℤ) (d : ℕ) (r₁ r₂ : Fin d_y) :
    Tendsto (fun M ↦ ∑ s ∈ Finset.range M, (σ_e ^ 2 • (h (s + d) * (h s)ᵀ)) r₁ r₂) atTop
      (𝓝 (∫ ω, filteredNoise h e i (t₀ + (d : ℤ)) ω r₁ * filteredNoise h e i t₀ ω r₂ ∂P)) := by
  simp_rw [← integral_truncNoise_mul_eq h he i t₀ d _ r₁ r₂]
  exact tendsto_integral_mul_of_tendsto_eLpNorm
    (memLp_filteredNoise hh he i (t₀ + (d : ℤ)) r₁)
    (memLp_filteredNoise hh he i t₀ r₂)
    (fun M ↦ memLp_truncNoise h he i (t₀ + (d : ℤ)) (M + d) r₁)
    (fun M ↦ memLp_truncNoise h he i t₀ M r₂)
    ((tendsto_eLpNorm_filteredNoise hh he i (t₀ + (d : ℤ)) r₁).comp (tendsto_add_atTop_nat d))
    (tendsto_eLpNorm_filteredNoise hh he i t₀ r₂)

private lemma sq_l2_opNorm_le_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ r : Fin m, ∑ q : Fin n, A r q ^ 2 := by
  let S : ℝ := ∑ r : Fin m, ∑ q : Fin n, A r q ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖A‖ ≤ Real.sqrt S := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ x.ofLp)
    change ‖y‖ ≤ Real.sqrt S * ‖x‖
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
      calc ‖y‖ ^ 2
          = ∑ r : Fin m, (∑ q : Fin n, A r q * x.ofLp q) ^ 2 := by
            simp only [y, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.mulVec,
              dotProduct]
        _ ≤ ∑ r : Fin m, (∑ q : Fin n, A r q ^ 2) * ∑ q : Fin n, x.ofLp q ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = S * ‖x‖ ^ 2 := by
            rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
            congr 1
            exact Finset.sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ = (Real.sqrt S * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x))
  calc ‖A‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hle 2
    _ = S := Real.sq_sqrt hS

private lemma summable_autocorr_series {d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (σ_e : ℝ) (t : ℕ) :
    Summable fun s : ℕ ↦ σ_e ^ 2 • (h (s + t) * (h s)ᵀ) := by
  have hh0 := (isSquareSummableFilter_iff h).1 hh
  have hht := (summable_nat_add_iff t).2 hh0
  refine Summable.of_norm_bounded ((hht.add hh0).mul_left (σ_e ^ 2)) fun s ↦ ?_
  have htr : ‖(h s)ᵀ‖ = ‖h s‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hmul : ‖h (s + t)‖ * ‖h s‖ ≤ ‖h (s + t)‖ ^ 2 + ‖h s‖ ^ 2 := by
    nlinarith [sq_nonneg (‖h (s + t)‖ - ‖h s‖), norm_nonneg (h (s + t)), norm_nonneg (h s)]
  calc ‖σ_e ^ 2 • (h (s + t) * (h s)ᵀ)‖
      = σ_e ^ 2 * ‖h (s + t) * (h s)ᵀ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg σ_e)]
    _ ≤ σ_e ^ 2 * (‖h (s + t)‖ * ‖(h s)ᵀ‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (sq_nonneg σ_e)
    _ ≤ σ_e ^ 2 * (‖h (s + t)‖ ^ 2 + ‖h s‖ ^ 2) := by
        rw [htr]; exact mul_le_mul_of_nonneg_left hmul (sq_nonneg σ_e)
    _ ≤ σ_e ^ 2 * ((∑ r : Fin d_y, ∑ q : Fin d_e, h (s + t) r q ^ 2) +
          ∑ r : Fin d_y, ∑ q : Fin d_e, h s r q ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (sq_l2_opNorm_le_sum_sq _) (sq_l2_opNorm_le_sum_sq _)) (sq_nonneg σ_e)

/-- Series representation $R_t = \sum_{s=0}^\infty \sigma_e^2 h_{s+t} h_s^\top$ of the filtered
noise autocovariance at lag $t \in \mathbb{N}$ under `IsSquareSummableFilter` and
`IsSubgaussianNoise`. -/
theorem autocorr_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (t : ℕ) :
    autocorr P h e t = ∑' s : ℕ, σ_e ^ 2 • (h (s + t) * (h s)ᵀ) := by
  have hs := summable_autocorr_series hh σ_e t
  ext r₁ r₂
  rw [autocorr_apply]
  have ht1 : Tendsto (fun M ↦ ∑ s ∈ Finset.range M, (σ_e ^ 2 • (h (s + t) * (h s)ᵀ)) r₁ r₂)
      atTop (𝓝 (∫ ω, filteredNoise h e 0 (t : ℤ) ω r₁ * filteredNoise h e 0 0 ω r₂ ∂P)) := by
    simpa only [zero_add] using tendsto_sum_cov_filteredNoise hh he 0 0 t r₁ r₂
  have heval_cont : Continuous fun A : Matrix (Fin d_y) (Fin d_y) ℝ ↦ A r₁ r₂ :=
    (continuous_apply r₂).comp (continuous_apply r₁)
  have ht2 : Tendsto (fun M ↦ ∑ s ∈ Finset.range M, (σ_e ^ 2 • (h (s + t) * (h s)ᵀ)) r₁ r₂)
      atTop (𝓝 ((∑' s : ℕ, σ_e ^ 2 • (h (s + t) * (h s)ᵀ)) r₁ r₂)) := by
    simpa only [Function.comp_def, Matrix.sum_apply] using
      (heval_cont.tendsto _).comp hs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

private lemma integral_filteredNoise_mul_eq_signedAutocorr
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (t₁ t₂ : ℤ) (r₁ r₂ : Fin d_y) :
    ∫ ω, filteredNoise h e 0 t₁ ω r₁ * filteredNoise h e 0 t₂ ω r₂ ∂P =
      signedAutocorr (autocorr P h e) (t₁ - t₂) r₁ r₂ := by
  let d : ℕ := (t₁ - t₂).natAbs
  rw [signedAutocorr_def]
  by_cases h0 : 0 ≤ t₁ - t₂
  · rw [ite_eq_left h0, autocorr_apply]
    change ∫ ω, filteredNoise h e 0 t₁ ω r₁ * filteredNoise h e 0 t₂ ω r₂ ∂P =
      ∫ ω, filteredNoise h e 0 (d : ℤ) ω r₁ * filteredNoise h e 0 0 ω r₂ ∂P
    have ht₁ : t₁ = t₂ + (d : ℤ) := by dsimp [d]; omega
    conv_lhs => rw [ht₁]
    have hlim2 : Tendsto (fun M ↦ ∑ s ∈ Finset.range M, (σ_e ^ 2 • (h (s + d) * (h s)ᵀ)) r₁ r₂)
        atTop (𝓝 (∫ ω, filteredNoise h e 0 (d : ℤ) ω r₁ * filteredNoise h e 0 0 ω r₂ ∂P)) := by
      simpa only [zero_add] using tendsto_sum_cov_filteredNoise hh he 0 0 d r₁ r₂
    exact tendsto_nhds_unique (tendsto_sum_cov_filteredNoise hh he 0 t₂ d r₁ r₂) hlim2
  · rw [ite_eq_right h0, Matrix.transpose_apply, autocorr_apply]
    change ∫ ω, filteredNoise h e 0 t₁ ω r₁ * filteredNoise h e 0 t₂ ω r₂ ∂P =
      ∫ ω, filteredNoise h e 0 (d : ℤ) ω r₂ * filteredNoise h e 0 0 ω r₁ ∂P
    have ht₂ : t₂ = t₁ + (d : ℤ) := by dsimp [d]; omega
    have hcomm : (∫ ω, filteredNoise h e 0 t₁ ω r₁ * filteredNoise h e 0 t₂ ω r₂ ∂P) =
        ∫ ω, filteredNoise h e 0 t₂ ω r₂ * filteredNoise h e 0 t₁ ω r₁ ∂P :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hcomm]
    conv_lhs => rw [ht₂]
    have hlim2 : Tendsto (fun M ↦ ∑ s ∈ Finset.range M, (σ_e ^ 2 • (h (s + d) * (h s)ᵀ)) r₂ r₁)
        atTop (𝓝 (∫ ω, filteredNoise h e 0 (d : ℤ) ω r₂ * filteredNoise h e 0 0 ω r₁ ∂P)) := by
      simpa only [zero_add] using tendsto_sum_cov_filteredNoise hh he 0 0 d r₂ r₁
    exact tendsto_nhds_unique (tendsto_sum_cov_filteredNoise hh he 0 t₁ d r₂ r₁) hlim2

private lemma card_lag_fiber {N : ℕ} {t : ℤ}
    (ht : t ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ)) :
    ((Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = t)).card = N - t.natAbs := by
  rw [Finset.mem_Icc] at ht
  by_cases h0 : 0 ≤ t
  · symm
    rw [← Finset.card_range (N - t.natAbs)]
    refine Finset.card_bij (fun m _ ↦ (m + t.natAbs, m))
      (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.snd h) (fun p hp ↦ ?_)
    · rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
  · symm
    rw [← Finset.card_range (N - t.natAbs)]
    refine Finset.card_bij (fun m _ ↦ (m, m + t.natAbs))
      (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ congrArg Prod.fst h) (fun p hp ↦ ?_)
    · rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩

private lemma sum_range_mul_range_lag (N : ℕ) (F : ℤ → ℂ) :
    (∑ t₁ ∈ Finset.range N, ∑ t₂ ∈ Finset.range N, F ((t₁ : ℤ) - (t₂ : ℤ))) =
      ∑ t ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), ((N - t.natAbs : ℕ) : ℂ) * F t := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ))
    (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hcongr : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = t), F ((p.1 : ℤ) - (p.2 : ℤ)) =
        ∑ _p ∈ (Finset.range N ×ˢ Finset.range N).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = t), F t :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, card_lag_fiber ht, nsmul_eq_mul]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Icc]; omega

private lemma natAbs_cast_eq_intCast_abs (t : ℤ) : (t.natAbs : ℝ) = (|t| : ℝ) :=
  ((Int.cast_natCast t.natAbs).symm.trans
    (congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs t))).trans (Int.cast_abs (R := ℝ))

/-- Bartlett-window identity $\Phi_{v,N}(k) = \sum_{t=-(N-1)}^{N-1} (1 - |t|/N) e^{-j(2\pi k/N)t}
R_t$ expressing the aliased noise power spectral density in terms of two-sided autocovariances. -/
theorem aliasedPSD_eq_sum_autocorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    aliasedPSD P h e N k =
      ∑ t ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
        ((1 - (|t| : ℝ) / (N : ℝ)) : ℂ) •
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) •
          (signedAutocorr (autocorr P h e) t).map Complex.ofReal := by
  let ωC : ℂ := 2 * Real.pi * (k : ℂ) / (N : ℂ)
  ext r₁ r₂
  rw [aliasedPSD_apply]
  have hstar_ωC : star ωC = ωC := by
    have hre : ωC = ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) := by dsimp [ωC]; push_cast; rfl
    rw [hre]; exact Complex.conj_ofReal _
  have hsqrt : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv]
    have hmul : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [hmul]
  have hexpand : ∀ ω,
      vecNormDft N (fun t r ↦ (filteredNoise h e 0 (t : ℤ) ω r : ℂ)) k r₁ *
        star (vecNormDft N (fun t r ↦ (filteredNoise h e 0 (t : ℤ) ω r : ℂ)) k r₂) =
        ∑ t₁ ∈ Finset.range N, ∑ t₂ ∈ Finset.range N,
          ((filteredNoise h e 0 (t₁ : ℤ) ω r₁ * filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℝ) : ℂ) *
            ((N : ℂ)⁻¹ *
              Complex.exp (-Complex.I * ωC * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ))) := by
    intro ω
    rw [vecNormDft_def, vecNormDft_def, normDft_def, normDft_def]
    change ((Real.sqrt N : ℂ)⁻¹ *
        ∑ t₁ ∈ Finset.range N,
          (filteredNoise h e 0 (t₁ : ℤ) ω r₁ : ℂ) * Complex.exp (-Complex.I * ωC * (t₁ : ℂ))) *
      star ((Real.sqrt N : ℂ)⁻¹ *
        ∑ t₂ ∈ Finset.range N,
          (filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℂ) * Complex.exp (-Complex.I * ωC * (t₂ : ℂ))) = _
    rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, mul_mul_mul_comm,
      hsqrt, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal]
    have hstar_exp : (starRingEnd ℂ) (Complex.exp (-Complex.I * ωC * (t₂ : ℂ))) =
        Complex.exp (Complex.I * ωC * (t₂ : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      change star (-Complex.I * ωC * (t₂ : ℂ)) = Complex.I * ωC * (t₂ : ℂ)
      simp [hstar_ωC]
    rw [hstar_exp]
    have hexp_mul : Complex.exp (-Complex.I * ωC * (t₁ : ℂ)) *
        Complex.exp (Complex.I * ωC * (t₂ : ℂ)) =
        Complex.exp (-Complex.I * ωC * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (N : ℂ)⁻¹ * (((filteredNoise h e 0 (t₁ : ℤ) ω r₁ : ℂ) *
            Complex.exp (-Complex.I * ωC * (t₁ : ℂ))) *
          ((filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℂ) *
            Complex.exp (Complex.I * ωC * (t₂ : ℂ))))
        = ((filteredNoise h e 0 (t₁ : ℤ) ω r₁ : ℂ) *
            (filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℂ)) *
          ((N : ℂ)⁻¹ * (Complex.exp (-Complex.I * ωC * (t₁ : ℂ)) *
            Complex.exp (Complex.I * ωC * (t₂ : ℂ)))) := by ring
      _ = ((filteredNoise h e 0 (t₁ : ℤ) ω r₁ *
            filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℝ) : ℂ) *
          ((N : ℂ)⁻¹ *
            Complex.exp (-Complex.I * ωC * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ))) := by
        rw [hexp_mul, Complex.ofReal_mul]
  simp_rw [hexpand]
  have hint : ∀ t₁ t₂ : ℕ,
      Integrable (fun ω ↦
        ((filteredNoise h e 0 (t₁ : ℤ) ω r₁ *
          filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℝ) : ℂ)) P := fun t₁ t₂ ↦
    ((memLp_filteredNoise hh he 0 (t₁ : ℤ) r₁).integrable_mul
      (memLp_filteredNoise hh he 0 (t₂ : ℤ) r₂)).ofReal
  refine (integral_finsetSum (Finset.range N) fun t₁ _ ↦
    integrable_finsetSum (Finset.range N) fun t₂ _ ↦ (hint t₁ t₂).mul_const _).trans ?_
  have hterm : ∀ t₁ ∈ Finset.range N,
      (∫ ω, ∑ t₂ ∈ Finset.range N,
        ((filteredNoise h e 0 (t₁ : ℤ) ω r₁ *
          filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℝ) : ℂ) *
          ((N : ℂ)⁻¹ *
            Complex.exp (-Complex.I * ωC * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ))) ∂P) =
      ∑ t₂ ∈ Finset.range N,
        (N : ℂ)⁻¹ *
          Complex.exp (-Complex.I * ωC * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℂ)) *
          (signedAutocorr (autocorr P h e) ((t₁ : ℤ) - (t₂ : ℤ)) r₁ r₂ : ℂ) := by
    intro t₁ _
    refine (integral_finsetSum (Finset.range N) fun t₂ _ ↦ (hint t₁ t₂).mul_const _).trans ?_
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    refine (integral_mul_const _ _).trans ?_
    have hcov : (∫ ω, ((filteredNoise h e 0 (t₁ : ℤ) ω r₁ *
          filteredNoise h e 0 (t₂ : ℤ) ω r₂ : ℝ) : ℂ) ∂P) =
        (signedAutocorr (autocorr P h e) ((t₁ : ℤ) - (t₂ : ℤ)) r₁ r₂ : ℂ) :=
      integral_ofReal.trans (congrArg Complex.ofReal
        (integral_filteredNoise_mul_eq_signedAutocorr hh he (t₁ : ℤ) (t₂ : ℤ) r₁ r₂))
    rw [hcov]; ring
  rw [Finset.sum_congr rfl hterm, sum_range_mul_range_lag N
    (fun t : ℤ ↦ (N : ℂ)⁻¹ * Complex.exp (-Complex.I * ωC * (t : ℂ)) *
      (signedAutocorr (autocorr P h e) t r₁ r₂ : ℂ)),
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have ht_le : t.natAbs ≤ N := by rw [Finset.mem_Icc] at ht; omega
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hweight_real : ((N - t.natAbs : ℕ) : ℝ) * (N : ℝ)⁻¹ = 1 - (|t| : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub ht_le, natAbs_cast_eq_intCast_abs]
    field_simp
  have hweight : ((N - t.natAbs : ℕ) : ℂ) * (N : ℂ)⁻¹ = ((1 - (|t| : ℝ) / (N : ℝ)) : ℂ) := by
    have hc := congrArg Complex.ofReal hweight_real
    push_cast at hc ⊢
    exact hc
  calc ((N - t.natAbs : ℕ) : ℂ) *
        ((N : ℂ)⁻¹ * Complex.exp (-Complex.I * ωC * (t : ℂ)) *
          (signedAutocorr (autocorr P h e) t r₁ r₂ : ℂ))
      = (((N - t.natAbs : ℕ) : ℂ) * (N : ℂ)⁻¹) *
        (Complex.exp (-Complex.I * ωC * (t : ℂ)) *
          (signedAutocorr (autocorr P h e) t r₁ r₂ : ℂ)) := by ring
    _ = ((1 - (|t| : ℝ) / (N : ℝ)) : ℂ) *
        (Complex.exp (-Complex.I * ωC * (t : ℂ)) *
          (signedAutocorr (autocorr P h e) t r₁ r₂ : ℂ)) := by rw [hweight]

end AutocorrAndAliasedPSD

/-! ### 2. Stochastic Transient Bound -/

section StochasticTransient

private lemma l2_opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma l2_opNorm_signedAutocorr {d_y : ℕ} (R : ℕ → Matrix (Fin d_y) (Fin d_y) ℝ) (t : ℤ) :
    ‖signedAutocorr R t‖ = ‖R t.natAbs‖ := by
  rw [signedAutocorr_def]
  split_ifs
  · rfl
  · exact l2_opNorm_transpose (R t.natAbs)

private lemma norm_exp_neg_I_mul_real (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-θ)

/-- **Stochastic transient bound** (`\label{lem:stochastic_transient}`): when the noise
autocovariance $R_t$ is strictly stable, the operator-norm discrepancy between the true noise power
spectrum $\Phi_v(k)$ and the finite-sample aliased power spectral density $\Phi_{v,N}(k)$ satisfies
$\|\Phi_v(k) - \Phi_{v,N}(k)\|_{\mathrm{op}} \le 2 \|R\|_\star / N$ uniformly in $k$. -/
theorem norm_powerSpec_sub_aliasedPSD_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (hR : IsStrictlyStable (autocorr P h e))
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ‖powerSpec (autocorr P h e) N k - aliasedPSD P h e N k‖ ≤
      2 * strictStabilityNorm (autocorr P h e) / (N : ℝ) := by
  let R := autocorr P h e
  let S : Finset ℤ := Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ)
  let A : ℤ → Matrix (Fin d_y) (Fin d_y) ℂ := fun t ↦
    Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) •
      (signedAutocorr R t).map Complex.ofReal
  let B : ℤ → Matrix (Fin d_y) (Fin d_y) ℂ := fun t ↦
    if t ∈ S then ((1 - (|t| : ℝ) / (N : ℝ)) : ℂ) • A t else 0
  have hnorm_A : ∀ t : ℤ, ‖A t‖ = ‖R t.natAbs‖ := fun t ↦ by
    dsimp [A]
    rw [norm_smul, l2_opNorm_map_ofReal, l2_opNorm_signedAutocorr]
    have hexp : -Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ) =
        -Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) * (t : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, norm_exp_neg_I_mul_real, one_mul]
  have hR_l1 : Summable fun s : ℕ ↦ ‖R s‖ := summable_l2_opNorm_of_isStrictlyStable hR
  have hsum_A : Summable A := by
    refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
    · simpa only [hnorm_A, Int.natAbs_natCast] using hR_l1
    · have hneg : (fun n : ℕ ↦ ‖A (-(n + 1 : ℤ))‖) = fun n : ℕ ↦ ‖R (n + 1)‖ := by
        ext n; rw [hnorm_A]; rfl
      rw [hneg]; exact (summable_nat_add_iff 1).2 hR_l1
  have hB_hasSum : HasSum B (∑ t ∈ S, B t) :=
    hasSum_sum_of_ne_finset_zero fun t ht ↦ by simp [B, ht]
  have haliased : aliasedPSD P h e N k = ∑' t : ℤ, B t := by
    rw [hB_hasSum.tsum_eq, aliasedPSD_eq_sum_autocorr hh he hN k]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    dsimp only [B, A, R]
    rw [ite_eq_left ht]
  rw [powerSpec_def, haliased]
  change ‖(∑' t : ℤ, A t) - ∑' t : ℤ, B t‖ ≤ 2 * strictStabilityNorm R / (N : ℝ)
  rw [← hsum_A.tsum_sub hB_hasSum.summable]
  let g : ℤ → ℝ := fun t ↦ (t.natAbs : ℝ) * ‖R t.natAbs‖ / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ t : ℤ, ‖A t - B t‖ ≤ g t := fun t ↦ by
    by_cases ht : t ∈ S
    · have habs_nonneg : (0 : ℝ) ≤ (|t| : ℝ) := by
        rw [← natAbs_cast_eq_intCast_abs]; positivity
      have hdiff : A t - B t = (((|t| : ℝ) / (N : ℝ) : ℝ) : ℂ) • A t := by
        dsimp only [B]
        rw [ite_eq_left ht]
        conv_lhs => lhs; rw [← one_smul ℂ (A t)]
        rw [← sub_smul]
        congr 1; push_cast; ring
      rw [hdiff, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg habs_nonneg hN_pos.le), hnorm_A,
        ← natAbs_cast_eq_intCast_abs]
      dsimp [g]; exact le_of_eq (by ring)
    · have ht_ge : N ≤ t.natAbs := by
        have ht' : t ∉ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ) := ht
        rw [Finset.mem_Icc] at ht'; omega
      have h1 : (1 : ℝ) ≤ (t.natAbs : ℝ) / (N : ℝ) :=
        (one_le_div hN_pos).mpr (by exact_mod_cast ht_ge)
      dsimp only [B]
      rw [ite_eq_right ht, sub_zero, hnorm_A]
      calc ‖R t.natAbs‖ = 1 * ‖R t.natAbs‖ := (one_mul _).symm
        _ ≤ ((t.natAbs : ℝ) / (N : ℝ)) * ‖R t.natAbs‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = g t := by dsimp [g]; ring
  have hg_nat : Summable fun n : ℕ ↦ g (n : ℤ) := by
    simpa only [g, Int.natAbs_natCast] using ((isStrictlyStable_iff R).1 hR).div_const (N : ℝ)
  have heq_neg : (fun n : ℕ ↦ g (-(n + 1 : ℤ))) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖R (n + 1)‖ / (N : ℝ) := by
    ext n; dsimp [g]; have habs : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    rw [habs]
  have hg_neg : Summable fun n : ℕ ↦ g (-(n + 1 : ℤ)) := by
    rw [heq_neg]
    exact (summable_nat_add_iff 1).2 (((isStrictlyStable_iff R).1 hR).div_const (N : ℝ))
  have hg_sum : Summable g := Summable.of_nat_of_neg_add_one hg_nat hg_neg
  have hdiff_norm_sum : Summable fun t : ℤ ↦ ‖A t - B t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hg_sum
  have htsum_nat : (∑' n : ℕ, g (n : ℤ)) = strictStabilityNorm R / (N : ℝ) := by
    simp only [g, Int.natAbs_natCast, tsum_div_const, strictStabilityNorm_def]
  have htsum_neg : (∑' n : ℕ, g (-(n + 1 : ℤ))) = strictStabilityNorm R / (N : ℝ) := by
    have hsplit := (((isStrictlyStable_iff R).1 hR).div_const (N : ℝ)).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, zero_add] at hsplit
    rw [heq_neg, hsplit, tsum_div_const, strictStabilityNorm_def]
  calc ‖∑' t : ℤ, (A t - B t)‖
      ≤ ∑' t : ℤ, ‖A t - B t‖ := norm_tsum_le_tsum_norm hdiff_norm_sum
    _ ≤ ∑' t : ℤ, g t := hdiff_norm_sum.tsum_le_tsum hterm hg_sum
    _ = (∑' n : ℕ, g (n : ℤ)) + ∑' n : ℕ, g (-(n + 1 : ℤ)) :=
      tsum_of_nat_of_neg_add_one hg_nat hg_neg
    _ = 2 * strictStabilityNorm R / (N : ℝ) := by rw [htsum_nat, htsum_neg]; ring

end StochasticTransient

/-! ### 3. Deterministic Transient Bound -/

section DeterministicTransient

private lemma l2_opNorm_le_of_col_norm_le {d_y d_u : ℕ}
    (M : Matrix (Fin d_y) (Fin d_u) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hcol : ∀ i : Fin d_u, ‖WithLp.toLp 2 (fun r ↦ M r i)‖ ≤ B) :
    ‖M‖ ≤ B * Real.sqrt (d_u : ℝ) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (Real.sqrt_nonneg _)) fun x ↦ ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  let y : EuclideanSpace ℂ (Fin d_y) := WithLp.toLp 2 (M *ᵥ x.ofLp)
  change ‖y‖ ≤ (B * Real.sqrt (d_u : ℝ)) * ‖x‖
  have hy_eq : y = ∑ i : Fin d_u, x.ofLp i • WithLp.toLp 2 (fun r ↦ M r i) := by
    ext r
    simp only [y, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum_x : ∑ i : Fin d_u, ‖x.ofLp i‖ ≤ Real.sqrt (d_u : ℝ) * ‖x‖ := by
    have hsq : (∑ i : Fin d_u, ‖x.ofLp i‖ * (1 : ℝ)) ^ 2 ≤ (Real.sqrt (d_u : ℝ) * ‖x‖) ^ 2 := by
      calc (∑ i : Fin d_u, ‖x.ofLp i‖ * (1 : ℝ)) ^ 2
          ≤ (∑ i : Fin d_u, ‖x.ofLp i‖ ^ 2) * ∑ _i : Fin d_u, (1 : ℝ) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ‖x‖ ^ 2 * (d_u : ℝ) := by
            rw [← EuclideanSpace.norm_sq_eq]; simp [Finset.sum_const, Finset.card_univ]
        _ = (Real.sqrt (d_u : ℝ) * ‖x‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d_u), mul_comm]
    simp only [mul_one] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  calc ‖y‖ = ‖∑ i : Fin d_u, x.ofLp i • WithLp.toLp 2 (fun r ↦ M r i)‖ := by rw [hy_eq]
    _ ≤ ∑ i : Fin d_u, ‖x.ofLp i • WithLp.toLp 2 (fun r ↦ M r i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d_u, ‖x.ofLp i‖ * B := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _)
    _ = B * ∑ i : Fin d_u, ‖x.ofLp i‖ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ B * (Real.sqrt (d_u : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hsum_x hB
    _ = (B * Real.sqrt (d_u : ℝ)) * ‖x‖ := by ring

private noncomputable def transientTermVec {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (ω_k : ℝ) (i : Fin d_u) (s : ℕ) (z : ℤ) : EuclideanSpace ℂ (Fin d_y) :=
  WithLp.toLp 2 fun r ↦
    (((g s *ᵥ u i z) r : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω_k : ℂ) * ((z + (s : ℤ) : ℤ) : ℂ))

private lemma norm_transientTermVec_le {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu : IsBoundedInput u D_u)
    (ω_k : ℝ) (i : Fin d_u) (s : ℕ) (z : ℤ) :
    ‖transientTermVec g u ω_k i s z‖ ≤ ‖g s‖ * D_u := by
  have hu' := (isBoundedInput_iff u D_u).1 hu
  let w : EuclideanSpace ℝ (Fin d_y) := WithLp.toLp 2 (g s *ᵥ u i z)
  have hnorm_eq : ‖transientTermVec g u ω_k i s z‖ = ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [transientTermVec, w, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : -Complex.I * (ω_k : ℂ) * ((z + (s : ℤ) : ℤ) : ℂ) =
        -Complex.I * ((ω_k * ((z + (s : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    change ‖(((g s *ᵥ u i z) r : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω_k : ℂ) * ((z + (s : ℤ) : ℤ) : ℂ))‖ ^ 2 = ‖(g s *ᵥ u i z) r‖ ^ 2
    rw [norm_mul, hexp, norm_exp_neg_I_mul_real, mul_one, Complex.norm_real]
  rw [hnorm_eq]
  exact ((g s).l2_opNorm_mulVec (WithLp.toLp 2 (u i z))).trans
    (mul_le_mul_of_nonneg_left (hu'.2 i z) (norm_nonneg _))

private lemma norm_sum_range_transientTermVec_le {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu : IsBoundedInput u D_u)
    (ω_k : ℝ) (i : Fin d_u) (s m : ℕ) (f : ℕ → ℤ) :
    ‖∑ j ∈ Finset.range m, transientTermVec g u ω_k i s (f j)‖ ≤ (m : ℝ) * (‖g s‖ * D_u) := by
  calc ‖∑ j ∈ Finset.range m, transientTermVec g u ω_k i s (f j)‖
      ≤ ∑ j ∈ Finset.range m, ‖transientTermVec g u ω_k i s (f j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range m, (‖g s‖ * D_u) :=
        Finset.sum_le_sum fun j _ ↦ norm_transientTermVec_le g hu ω_k i s (f j)
    _ = (m : ℝ) * (‖g s‖ * D_u) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma norm_sum_transientTermVec_sub_le {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu : IsBoundedInput u D_u)
    (ω_k : ℝ) (i : Fin d_u) (N s : ℕ) :
    ‖(∑ t ∈ Finset.range N, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) -
      ∑ m ∈ Finset.range N, transientTermVec g u ω_k i s (m : ℤ)‖ ≤
      2 * (s : ℝ) * ‖g s‖ * D_u := by
  have hu' := (isBoundedInput_iff u D_u).1 hu
  by_cases hs : s < N
  · have h1 : (∑ t ∈ Finset.range N, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) =
        (∑ t ∈ Finset.range s, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) +
          ∑ m ∈ Finset.range (N - s), transientTermVec g u ω_k i s (m : ℤ) := by
      conv_lhs => rw [(Nat.add_sub_of_le hs.le).symm]
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsub : ((s + m : ℕ) : ℤ) - (s : ℤ) = (m : ℤ) := by omega
      rw [hsub]
    have h2 : (∑ m ∈ Finset.range N, transientTermVec g u ω_k i s (m : ℤ)) =
        (∑ m ∈ Finset.range (N - s), transientTermVec g u ω_k i s (m : ℤ)) +
          ∑ j ∈ Finset.range s, transientTermVec g u ω_k i s ((N - s + j : ℕ) : ℤ) := by
      conv_lhs => rw [(Nat.sub_add_cancel hs.le).symm]
      exact Finset.sum_range_add _ (N - s) s
    rw [h1, h2]
    have hcancel :
        ((∑ t ∈ Finset.range s, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) +
          ∑ m ∈ Finset.range (N - s), transientTermVec g u ω_k i s (m : ℤ)) -
        ((∑ m ∈ Finset.range (N - s), transientTermVec g u ω_k i s (m : ℤ)) +
          ∑ j ∈ Finset.range s, transientTermVec g u ω_k i s ((N - s + j : ℕ) : ℤ)) =
        (∑ t ∈ Finset.range s, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) -
          ∑ j ∈ Finset.range s, transientTermVec g u ω_k i s ((N - s + j : ℕ) : ℤ) := by abel
    rw [hcancel]
    calc ‖(∑ t ∈ Finset.range s, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) -
            ∑ j ∈ Finset.range s, transientTermVec g u ω_k i s ((N - s + j : ℕ) : ℤ)‖
        ≤ (s : ℝ) * (‖g s‖ * D_u) + (s : ℝ) * (‖g s‖ * D_u) :=
          (norm_sub_le _ _).trans (add_le_add
            (norm_sum_range_transientTermVec_le g hu ω_k i s s _)
            (norm_sum_range_transientTermVec_le g hu ω_k i s s _))
      _ = 2 * (s : ℝ) * ‖g s‖ * D_u := by ring
  · have hNs : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_of_not_gt hs
    calc ‖(∑ t ∈ Finset.range N, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) -
            ∑ m ∈ Finset.range N, transientTermVec g u ω_k i s (m : ℤ)‖
        ≤ (N : ℝ) * (‖g s‖ * D_u) + (N : ℝ) * (‖g s‖ * D_u) :=
          (norm_sub_le _ _).trans (add_le_add
            (norm_sum_range_transientTermVec_le g hu ω_k i s N _)
            (norm_sum_range_transientTermVec_le g hu ω_k i s N _))
      _ = 2 * (N : ℝ) * (‖g s‖ * D_u) := by ring
      _ ≤ 2 * (s : ℝ) * (‖g s‖ * D_u) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) hu'.1.le)
      _ = 2 * (s : ℝ) * ‖g s‖ * D_u := by ring

private lemma summable_exp_mul_entry {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    (ω_k : ℝ) (r : Fin d_y) (q : Fin d_u) :
    Summable fun s : ℕ ↦ Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) * (g s r q : ℂ) := by
  refine Summable.of_norm_bounded (summable_l2_opNorm_of_isStrictlyStable hg) fun s ↦ ?_
  have hexp : -Complex.I * (ω_k : ℂ) * (s : ℂ) = -Complex.I * ((ω_k * (s : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [norm_mul, hexp, norm_exp_neg_I_mul_real, one_mul, Complex.norm_real]
  exact Matrix.norm_apply_le_l2_opNorm (g s) r q

/-- **Deterministic transient bound** (`\label{lem:deterministic_transient}`): for a strictly
stable LTI impulse response $g$ and bounded input family $u$ with $\|u^{(i)}_t\|_2 \le D_u$, the
finite-horizon transient and time-aliasing matrix $T_{k,N}$ satisfies
$\|T_{k,N}\|_{\mathrm{op}} \le 2 \|G\|_\star D_u \sqrt{d_u} / \sqrt{N}$ for every $N > 0$ and DFT
bin $k$. -/
theorem norm_transientMatrix_le {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu : IsBoundedInput u D_u)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ‖transientMatrix g u N k‖ ≤
      2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / Real.sqrt (N : ℝ) := by
  have hu' := (isBoundedInput_iff u D_u).1 hu
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hB_nonneg : 0 ≤ 2 * strictStabilityNorm g * D_u / Real.sqrt (N : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (strictStabilityNorm_nonneg g)) hu'.1.le)
      hsqrtN_pos.le
  refine (l2_opNorm_le_of_col_norm_le (transientMatrix g u N k) hB_nonneg fun i ↦ ?_).trans_eq
    (by ring)
  let ω_k : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  let Δ : ℕ → EuclideanSpace ℂ (Fin d_y) := fun s ↦
    (Real.sqrt N : ℂ)⁻¹ •
      ((∑ t ∈ Finset.range N, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) -
        ∑ m ∈ Finset.range N, transientTermVec g u ω_k i s (m : ℤ))
  have hΔ_norm : ∀ s : ℕ, ‖Δ s‖ ≤ ((s : ℝ) * ‖g s‖) * (2 * D_u / Real.sqrt (N : ℝ)) := fun s ↦ by
    dsimp [Δ]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrtN_pos.le]
    calc (Real.sqrt (N : ℝ))⁻¹ *
          ‖(∑ t ∈ Finset.range N, transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))) -
            ∑ m ∈ Finset.range N, transientTermVec g u ω_k i s (m : ℤ)‖
        ≤ (Real.sqrt (N : ℝ))⁻¹ * (2 * (s : ℝ) * ‖g s‖ * D_u) :=
          mul_le_mul_of_nonneg_left (norm_sum_transientTermVec_sub_le g hu ω_k i N s)
            (inv_nonneg.mpr hsqrtN_pos.le)
      _ = ((s : ℝ) * ‖g s‖) * (2 * D_u / Real.sqrt (N : ℝ)) := by ring
  have hmaj : Summable fun s : ℕ ↦ ((s : ℝ) * ‖g s‖) * (2 * D_u / Real.sqrt (N : ℝ)) :=
    ((isStrictlyStable_iff g).1 hg).mul_right (2 * D_u / Real.sqrt (N : ℝ))
  have hΔ_sum_norm : Summable fun s : ℕ ↦ ‖Δ s‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hΔ_norm hmaj
  have hΔ_sum : Summable Δ := Summable.of_norm hΔ_sum_norm
  have hcol_eq : WithLp.toLp 2 (fun r ↦ transientMatrix g u N k r i) = ∑' s : ℕ, Δ s := by
    ext r
    have hproj : ((∑' s : ℕ, Δ s).ofLp r) = ∑' s : ℕ, (Δ s).ofLp r :=
      (EuclideanSpace.proj (𝕜 := ℂ) r).map_tsum hΔ_sum
    rw [hproj]
    change transientMatrix g u N k r i = ∑' s : ℕ, (Δ s).ofLp r
    rw [transientMatrix_def, Matrix.sub_apply, stackedRealDft_apply, normDft_def]
    have hωC : (2 * Real.pi * (k : ℂ) / (N : ℂ)) = (ω_k : ℂ) := by dsimp [ω_k]; push_cast; rfl
    have hs_t : ∀ t : ℕ,
        Summable fun s : ℕ ↦ (transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))).ofLp r :=
      fun t ↦ by
        refine ((Complex.summable_ofReal.2 (summable_noiselessOutput hg hu i (t : ℤ) r)).mul_right
          (Complex.exp (-Complex.I * (ω_k : ℂ) * (t : ℂ)))).congr fun s ↦ ?_
        dsimp [transientTermVec]; rw [sub_add_cancel]; push_cast; rfl
    have hterm1 : (Real.sqrt N : ℂ)⁻¹ *
        (∑ t ∈ Finset.range N,
          (noiselessOutput g u i (t : ℤ) r : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))) =
        ∑' s : ℕ, (Real.sqrt N : ℂ)⁻¹ *
          ∑ t ∈ Finset.range N,
            (transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))).ofLp r := by
      have h_t : ∀ t : ℕ,
          (noiselessOutput g u i (t : ℤ) r : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) =
          ∑' s : ℕ, (transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))).ofLp r := fun t ↦ by
        rw [noiselessOutput_def, Complex.ofReal_tsum, ← tsum_mul_right]
        refine tsum_congr fun s ↦ ?_
        rw [hωC]; dsimp [transientTermVec]; rw [sub_add_cancel]; push_cast; rfl
      simp_rw [h_t]
      rw [← Summable.tsum_finsetSum (fun t _ ↦ hs_t t), ← tsum_mul_left]
    have hfreq_sum := summable_freqResp (summable_l2_opNorm_of_isStrictlyStable hg) ω_k
    have hterm2 : (freqResp g ω_k * stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k) r i =
        ∑' s : ℕ, (Real.sqrt N : ℂ)⁻¹ *
          ∑ m ∈ Finset.range N, (transientTermVec g u ω_k i s (m : ℤ)).ofLp r := by
      rw [Matrix.mul_apply]
      have hq_entry : ∀ q : Fin d_u, freqResp g ω_k r q =
          ∑' s : ℕ, Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) * (g s r q : ℂ) := fun q ↦ by
        rw [freqResp_def]
        have heval_cont : Continuous fun A : Matrix (Fin d_y) (Fin d_u) ℂ ↦ A r q :=
          (continuous_apply q).comp (continuous_apply r)
        refine tendsto_nhds_unique ?_ (summable_exp_mul_entry hg ω_k r q).hasSum.tendsto_sum_nat
        simpa only [Function.comp_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul] using (heval_cont.tendsto _).comp hfreq_sum.hasSum.tendsto_sum_nat
      have hprod : ∀ q : Fin d_u,
          freqResp g ω_k r q * stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k q i =
          ∑' s : ℕ, (Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) * (g s r q : ℂ)) *
            stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k q i := fun q ↦ by
        rw [hq_entry q, ← tsum_mul_right]
      simp_rw [hprod]
      rw [← Summable.tsum_finsetSum
        (fun q _ ↦ (summable_exp_mul_entry hg ω_k r q).mul_right _)]
      refine tsum_congr fun s ↦ ?_
      simp only [stackedRealDft_apply, normDft_def, hωC]
      have hswap : (∑ q : Fin d_u,
          (Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) * (g s r q : ℂ)) *
            ((Real.sqrt N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
              (u i (m : ℤ) q : ℂ) * Complex.exp (-Complex.I * (ω_k : ℂ) * (m : ℂ)))) =
          (Real.sqrt N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
            (transientTermVec g u ω_k i s (m : ℤ)).ofLp r := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [transientTermVec]
        simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hexp_add : Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) *
            Complex.exp (-Complex.I * (ω_k : ℂ) * (m : ℂ)) =
            Complex.exp (-Complex.I * (ω_k : ℂ) * (((m : ℤ) + (s : ℤ) : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc (Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) * (g s r q : ℂ)) *
              ((Real.sqrt N : ℂ)⁻¹ *
                ((u i (m : ℤ) q : ℂ) * Complex.exp (-Complex.I * (ω_k : ℂ) * (m : ℂ))))
            = (Real.sqrt N : ℂ)⁻¹ * ((g s r q : ℂ) * (u i (m : ℤ) q : ℂ) *
                (Complex.exp (-Complex.I * (ω_k : ℂ) * (s : ℂ)) *
                  Complex.exp (-Complex.I * (ω_k : ℂ) * (m : ℂ)))) := by ring
          _ = (Real.sqrt N : ℂ)⁻¹ * (((g s r q : ℂ) * (u i (m : ℤ) q : ℂ)) *
                Complex.exp (-Complex.I * (ω_k : ℂ) * (((m : ℤ) + (s : ℤ) : ℤ) : ℂ))) := by
              rw [hexp_add]
      exact hswap
    change (Real.sqrt N : ℂ)⁻¹ *
        (∑ t ∈ Finset.range N,
          (noiselessOutput g u i (t : ℤ) r : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))) -
        (freqResp g ω_k * stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k) r i = _
    rw [hterm1, hterm2]
    have hs1 : Summable fun s : ℕ ↦ (Real.sqrt N : ℂ)⁻¹ *
        ∑ t ∈ Finset.range N,
          (transientTermVec g u ω_k i s ((t : ℤ) - (s : ℤ))).ofLp r :=
      Summable.mul_left _ (summable_sum fun t _ ↦ hs_t t)
    have hs2 : Summable fun s : ℕ ↦ (Real.sqrt N : ℂ)⁻¹ *
        ∑ m ∈ Finset.range N, (transientTermVec g u ω_k i s (m : ℤ)).ofLp r := by
      refine Summable.mul_left _ (summable_sum fun m _ ↦ ?_)
      refine Summable.of_norm_bounded
        ((summable_l2_opNorm_of_isStrictlyStable hg).mul_right D_u) fun s ↦
        (PiLp.norm_apply_le _ r).trans (norm_transientTermVec_le g hu ω_k i s (m : ℤ))
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun s ↦ ?_
    simp only [Δ, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_sum, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
  rw [hcol_eq]
  calc ‖∑' s : ℕ, Δ s‖
      ≤ ∑' s : ℕ, ‖Δ s‖ := norm_tsum_le_tsum_norm hΔ_sum_norm
    _ ≤ ∑' s : ℕ, ((s : ℝ) * ‖g s‖) * (2 * D_u / Real.sqrt (N : ℝ)) :=
        hΔ_sum_norm.tsum_le_tsum hΔ_norm hmaj
    _ = 2 * strictStabilityNorm g * D_u / Real.sqrt (N : ℝ) := by
        rw [tsum_mul_right, strictStabilityNorm_def]; ring

end DeterministicTransient

/-! ### 4. Periodic Excitation and Input Energy -/

section PeriodicExcitation

private lemma periodic_add_mul {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u)
    (i : Fin d_u) (r : Fin d_u) (τ t : ℕ) :
    u i ((t + τ * M : ℕ) : ℤ) r = u i (t : ℤ) r := by
  have hper := ((isPeriodicExcitation_iff u M N σ_u).1 hu).2.2.2.1
  induction τ with
  | zero => simp
  | succ τ ih =>
    have hadd : t + (τ + 1) * M = (t + τ * M) + M := by ring
    rw [hadd, hper i (t + τ * M) r, ih]

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (k M : ℕ) :
    ∑ t ∈ Finset.range (k * M), f t =
      ∑ τ ∈ Finset.range k, ∑ s ∈ Finset.range M, f (s + τ * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]

/-- Under `IsPeriodicExcitation`, the $N$-point stacked DFT $U_{\ell N_p}$ at grid bin
$k = \ell (N / M)$ equals $\sqrt{N / M}$ times the one-period $M$-point stacked DFT
$\tilde{U}_\ell$. -/
theorem stackedRealDft_periodic_eq {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u) (l : Fin M) :
    stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M)) =
      (Real.sqrt ((N / M : ℕ) : ℝ) : ℂ) •
        stackedDft M (fun i t r ↦ (u i (t : ℤ) r : ℂ)) l.val := by
  obtain ⟨hM, hMN, hdvd, -, -, -⟩ := (isPeriodicExcitation_iff u M N σ_u).1 hu
  let N_p : ℕ := N / M
  have hNp_mul : N_p * M = N := Nat.div_mul_cancel hdvd
  have hNp_pos : 0 < N_p := Nat.div_pos hMN.le hM
  have hM_ne_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNp_ne_c : (N_p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNp_pos.ne'
  ext r i
  rw [stackedRealDft_apply, Matrix.smul_apply, stackedDft_apply, vecNormDft_def, normDft_def,
    normDft_def, smul_eq_mul]
  change (Real.sqrt N : ℂ)⁻¹ *
      (∑ t ∈ Finset.range N,
        (u i (t : ℤ) r : ℂ) *
          Complex.exp (-Complex.I *
            (2 * Real.pi * ((l.val * N_p : ℕ) : ℂ) / (N : ℂ)) * (t : ℂ))) =
    (Real.sqrt (N_p : ℝ) : ℂ) *
      ((Real.sqrt M : ℂ)⁻¹ *
        ∑ s ∈ Finset.range M,
          (u i (s : ℤ) r : ℂ) *
            Complex.exp (-Complex.I * (2 * Real.pi * (l.val : ℂ) / (M : ℂ)) * (s : ℂ)))
  have hfreq : 2 * Real.pi * ((l.val * N_p : ℕ) : ℂ) / (N : ℂ) =
      2 * Real.pi * (l.val : ℂ) / (M : ℂ) := by
    rw [← hNp_mul]; push_cast; field_simp
  rw [hfreq]
  conv_lhs => rw [← hNp_mul]
  rw [sum_range_mul_eq _ N_p M]
  have hinner : ∀ τ ∈ Finset.range N_p,
      (∑ s ∈ Finset.range M,
        (u i ((s + τ * M : ℕ) : ℤ) r : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * (l.val : ℂ) / (M : ℂ)) *
            ((s + τ * M : ℕ) : ℂ))) =
      ∑ s ∈ Finset.range M,
        (u i (s : ℤ) r : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * (l.val : ℂ) / (M : ℂ)) * (s : ℂ)) := by
    intro τ _
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [periodic_add_mul hu i r τ s]
    congr 1
    have hexp_split : -Complex.I * (2 * Real.pi * (l.val : ℂ) / (M : ℂ)) *
        ((s + τ * M : ℕ) : ℂ) =
        (-Complex.I * (2 * Real.pi * (l.val : ℂ) / (M : ℂ)) * (s : ℂ)) +
          ((-(l.val * τ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp; ring
    rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hscale_real : (Real.sqrt ((N_p * M : ℕ) : ℝ))⁻¹ * (N_p : ℝ) =
      Real.sqrt (N_p : ℝ) * (Real.sqrt (M : ℝ))⁻¹ := by
    have h1 : Real.sqrt ((N_p * M : ℕ) : ℝ) = Real.sqrt (N_p : ℝ) * Real.sqrt (M : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg N_p)]
    have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'
    have hsqrtNp_ne : Real.sqrt (N_p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNp_pos)).ne'
    calc (Real.sqrt ((N_p * M : ℕ) : ℝ))⁻¹ * (N_p : ℝ)
        = (Real.sqrt (N_p : ℝ) * Real.sqrt (M : ℝ))⁻¹ *
            (Real.sqrt (N_p : ℝ) * Real.sqrt (N_p : ℝ)) := by
            rw [h1, Real.mul_self_sqrt (Nat.cast_nonneg N_p)]
      _ = Real.sqrt (N_p : ℝ) * (Real.sqrt (M : ℝ))⁻¹ := by field_simp
  have hscale : (Real.sqrt ((N_p * M : ℕ) : ℝ) : ℂ)⁻¹ * (N_p : ℂ) =
      (Real.sqrt (N_p : ℝ) : ℂ) * (Real.sqrt (M : ℝ) : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hscale_real
  rw [← mul_assoc, hscale, mul_assoc]

/-- **Input energy lower bound** (`\label{lem:PE}`): under `IsPeriodicExcitation`, the stacked
input DFT $U_k$ at $k = \ell (N / M)$ satisfies
$U_k U_k^* \succeq (N / M) \sigma_{u,\ell}^2 I_{d_u}$. -/
theorem stackedRealDft_periodic_mul_conjTranspose_ge {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u) (l : Fin M) :
    let U_k := stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M))
    Matrix.PosSemidef
      (U_k * U_kᴴ - ((((N / M : ℕ) : ℝ) * σ_u l ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin d_u) (Fin d_u) ℂ)) := by
  dsimp only
  have hpsd_tilde := ((isPeriodicExcitation_iff u M N σ_u).1 hu).2.2.2.2.2 l
  dsimp only at hpsd_tilde
  let U_tilde := stackedDft M (fun i t r ↦ (u i (t : ℤ) r : ℂ)) l.val
  let N_p : ℕ := N / M
  have hUk : stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * N_p) =
      (Real.sqrt (N_p : ℝ) : ℂ) • U_tilde := stackedRealDft_periodic_eq hu l
  have hrewrite :
      stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * N_p) *
        (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * N_p))ᴴ -
        (((N_p : ℝ) * σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ) =
      (N_p : ℝ) •
        (U_tilde * U_tildeᴴ - ((σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ)) := by
    rw [hUk, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hconj : star (Real.sqrt (N_p : ℝ) : ℂ) = (Real.sqrt (N_p : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hsq : (Real.sqrt (N_p : ℝ) : ℂ) * (Real.sqrt (N_p : ℝ) : ℂ) = ((N_p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N_p)
    rw [hconj, hsq]
    ext r₁ r₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  change Matrix.PosSemidef
    (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * N_p) *
      (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * N_p))ᴴ -
      (((N_p : ℝ) * σ_u l ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ))
  rw [hrewrite]
  exact hpsd_tilde.smul (Nat.cast_nonneg N_p)

private lemma norm_sq_le_norm_conjTranspose_mulVec_sq {d_u : ℕ}
    {U : Matrix (Fin d_u) (Fin d_u) ℂ} {c : ℝ}
    (hpsd : Matrix.PosSemidef (U * Uᴴ - (c : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ)))
    (x : EuclideanSpace ℂ (Fin d_u)) :
    c * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (Uᴴ *ᵥ x.ofLp)‖ ^ 2 := by
  have hre := hpsd.re_dotProduct_nonneg x.ofLp
  change 0 ≤ (star x.ofLp ⬝ᵥ ((U * Uᴴ - (c : ℂ) • 1) *ᵥ x.ofLp)).re at hre
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
  have h1 : (star x.ofLp ⬝ᵥ ((U * Uᴴ) *ᵥ x.ofLp)).re =
      ‖WithLp.toLp 2 (Uᴴ *ᵥ x.ofLp)‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvec : star x.ofLp ᵥ* U = star (Uᴴ *ᵥ x.ofLp) := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hvec, dotProduct, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (star ((Uᴴ *ᵥ x.ofLp) i) * (Uᴴ *ᵥ x.ofLp) i).re = ‖(Uᴴ *ᵥ x.ofLp) i‖ ^ 2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  have h2 : (star x.ofLp ⬝ᵥ (((c : ℂ) • (1 : Matrix (Fin d_u) (Fin d_u) ℂ)) *ᵥ x.ofLp)).re =
      c * ‖x‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      dotProduct, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (star (x.ofLp i) * x.ofLp i).re = ‖x.ofLp i‖ ^ 2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  linarith

private lemma isUnit_stackedRealDft_periodic {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u) (l : Fin M) :
    IsUnit (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M))) := by
  obtain ⟨hM, hMN, -, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).1 hu
  let U_k := stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M))
  let c : ℝ := ((N / M : ℕ) : ℝ) * σ_u l ^ 2
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr (Nat.div_pos hMN.le hM)) (sq_pos_of_pos (hσ l))
  have hpsd := stackedRealDft_periodic_mul_conjTranspose_ge hu l
  have hinj : Function.Injective U_kᴴ.mulVec := by
    intro v₁ v₂ hv
    have hsub : U_kᴴ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    let x : EuclideanSpace ℂ (Fin d_u) := WithLp.toLp 2 (v₁ - v₂)
    have hle : c * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (U_kᴴ *ᵥ x.ofLp)‖ ^ 2 :=
      norm_sq_le_norm_conjTranspose_mulVec_sq hpsd x
    have hx_rhs : WithLp.toLp 2 (U_kᴴ *ᵥ x.ofLp) = 0 := by ext i; exact congrFun hsub i
    rw [hx_rhs, norm_zero, sq (0 : ℝ), mul_zero] at hle
    have hx_sq : ‖x‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hc_pos) (sq_nonneg ‖x‖)
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx_sq)))
  have hunit_conj : IsUnit U_kᴴ := Matrix.mulVec_injective_iff_isUnit.mp hinj
  rw [Matrix.isUnit_iff_isUnit_det] at hunit_conj ⊢
  rw [Matrix.det_conjTranspose] at hunit_conj
  exact isUnit_star.mp hunit_conj

/-- Invertibility of the stacked input DFT $U_{\ell N_p}$ at grid bin $k = \ell (N / M)$ under
`IsPeriodicExcitation`. -/
@[instance_reducible]
noncomputable def invertible_stackedRealDft_periodic {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u) (l : Fin M) :
    Invertible (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M))) :=
  (isUnit_stackedRealDft_periodic hu l).invertible

/-- Operator-norm bound $\|U_{\ell N_p}^{-1}\|_{\mathrm{op}} \le
\sqrt{M} / (\sigma_{u,\ell} \sqrt{N})$ on the inverse stacked input DFT at grid bin
$k = \ell (N / M)$ under `IsPeriodicExcitation`. -/
theorem l2_opNorm_stackedRealDft_periodic_inv_le {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u) (l : Fin M) :
    ‖(stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M)))⁻¹‖ ≤
      Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ)) := by
  obtain ⟨hM, hMN, hdvd, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).1 hu
  let U_k := stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M))
  let c : ℝ := ((N / M : ℕ) : ℝ) * σ_u l ^ 2
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr (Nat.div_pos hMN.le hM)) (sq_pos_of_pos (hσ l))
  have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hpsd := stackedRealDft_periodic_mul_conjTranspose_ge hu l
  have hdet_conj : IsUnit U_kᴴ.det := by
    rw [Matrix.det_conjTranspose, isUnit_star]
    exact (Matrix.isUnit_iff_isUnit_det U_k).mp (isUnit_stackedRealDft_periodic hu l)
  have hnorm_inv : ‖U_k⁻¹‖ ≤ (Real.sqrt c)⁻¹ := by
    rw [← Matrix.l2_opNorm_conjTranspose U_k⁻¹, Matrix.conjTranspose_nonsing_inv,
      Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsqrt_c_pos.le) fun y ↦ ?_
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    let x : EuclideanSpace ℂ (Fin d_u) := WithLp.toLp 2 (U_kᴴ⁻¹ *ᵥ y.ofLp)
    change ‖x‖ ≤ (Real.sqrt c)⁻¹ * ‖y‖
    have hx_mul : WithLp.toLp 2 (U_kᴴ *ᵥ x.ofLp) = y := by
      ext i
      change (U_kᴴ *ᵥ (U_kᴴ⁻¹ *ᵥ y.ofLp)) i = y.ofLp i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_conj, Matrix.one_mulVec]
    have hsq := norm_sq_le_norm_conjTranspose_mulVec_sq hpsd x
    rw [hx_mul] at hsq
    have hsq' : (Real.sqrt c * ‖x‖) ^ 2 ≤ ‖y‖ ^ 2 := by rwa [mul_pow, Real.sq_sqrt hc_pos.le]
    exact (le_inv_mul_iff₀ hsqrt_c_pos).mpr (le_of_sq_le_sq hsq' (norm_nonneg y))
  have hinv_eq : (Real.sqrt c)⁻¹ = Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ)) := by
    have hM_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'
    have hN_ne : Real.sqrt (N : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_trans hM hMN))).ne'
    have hσ_ne : σ_u l ≠ 0 := (hσ l).ne'
    have hNp_eq : ((N / M : ℕ) : ℝ) = (N : ℝ) / (M : ℝ) :=
      eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hM.ne') (by exact_mod_cast Nat.div_mul_cancel hdvd)
    have hsqrt_c : Real.sqrt c = (Real.sqrt (N : ℝ) / Real.sqrt (M : ℝ)) * σ_u l := by
      dsimp [c]
      rw [hNp_eq, Real.sqrt_mul (by positivity), Real.sqrt_div (Nat.cast_nonneg N),
        Real.sqrt_sq (hσ l).le]
    rw [hsqrt_c]; field_simp
  exact hnorm_inv.trans_eq hinv_eq

end PeriodicExcitation

end Papers.arxiv_2404_01100
