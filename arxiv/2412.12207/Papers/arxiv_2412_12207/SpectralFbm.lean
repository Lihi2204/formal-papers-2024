module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v2),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2412_12207.FbmCovariance
public import Papers.arxiv_2412_12207.OperatorSpectral

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance

/-!
# Spectral Representation of Fractional Brownian Motion, Theorem 1, and Liouville fBm

Formalizes the finite-horizon Wiener-integral representation of fractional Brownian motion
(`\label{eqDefFBMFinite}`), the Hilbert–Schmidt Volterra operator $\mathcal{K}_H$ and its spectral
characteristic $K^H$, **Theorem 1** (`\label{thmSpFBMFinite}`, `\label{eqSpFBMFinite}`), the
stochastic Fubini identification of pathwise spectral coordinates with $L^2(P)$ Wiener integrals,
the four-matrix spectral factorization of $K^H$ relative to the Legendre polynomial basis
(`\label{eqSpFBMFiniteOper}`), and the spectral representation of Liouville fractional Brownian
motion (`\label{eqDefLFBMFinite}`, `\label{eqSpLFBMFinite}`) from Konstantin A. Rybakov,
*Spectral Representation and Simulation of Fractional Brownian Motion* (`arXiv:2412.12207v2`,
*Computation* 2025, 13(1), 19). All results are proved under standard Lean axioms.

## Main declarations

* Wiener-integral fBm (`\label{eqDefFBMFinite}`): `fbmWienerProcess`, `fbmWienerProcess_def`,
  `fbmWienerProcess_zero`, `fbmWienerProcess_integral_eq_zero`, `fbmWienerProcess_covariance`,
  `fbmWienerProcess_variance`, `fbmWienerProcess_hasLaw`, `fbmWienerProcess_isGaussianProcess`,
  `fbmWienerProcess_half`.
* Hilbert–Schmidt Volterra operator $\mathcal{K}_H$: `fbmKernelCLM`, `fbmKernelCLM_def`,
  `clmSpectralChar_fbmKernelCLM`, `fbmKernelCLM_half`, `fbmKernelSpectralChar_half`,
  `fbmKernelSpectralChar_half_scaledLegendreBasis`, `inner_fbmKernelCLM_adjoint`.
* Theorem 1 (`\label{thmSpFBMFinite}`, `\label{eqSpFBMFinite}`): `fbmSpectralCharL2`,
  `fbmSpectralCharL2_def`, `thm_fbmSpectralChar_hasSum`, `thm_fbmSpectralChar_eq_tsum`,
  `fbmSpectralCharL2_eq_processSpectralChar_ae`, `fbmWienerProcess_hasSum_spectral`,
  `hasSum_fbmCovSpectralChar_eq_kernel_mul_transpose`, `fbmSpectralCharL2_covariance`,
  `fbmSpectralCharL2_hasGaussianLaw`, `thm_brownianSpectralChar_hasSum`.
* Four-matrix factorization (`\label{eqSpFBMFiniteOper}`):
  `fbmKernelSpectralChar_eq_four_matrix_lt_half`,
  `fbmKernelSpectralChar_eq_four_matrix_gt_half`.
* Liouville fBm (`\label{eqDefLFBMFinite}`, `\label{eqSpLFBMFinite}`): `liouvilleWienerProcess`,
  `liouvilleWienerProcess_def`, `liouvilleWienerProcess_integral_eq_zero`, `liouvilleKernelCLM`,
  `liouvilleKernelCLM_def`, `liouvilleKernelCLM_eq_fracIntLeftCLM`,
  `liouvilleKernelSpectralChar_eq_fracIntLeft`,
  `liouvilleKernelSpectralChar_scaledLegendreBasis`, `liouvilleSpectralCharL2`,
  `liouvilleSpectralCharL2_def`, `thm_liouvilleSpectralChar_hasSum`,
  `thm_liouvilleSpectralChar_eq_tsum`.
* Intended-domain non-vacuity: `nonvacuity_spectral_fbm`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v2`, published in
*Computation* 2025, 13(1), 19):
* Section 2 (`\label{secFBM}`, L124–126): `\label{eqDefFBMFinite}`.
* Section 3 (`\label{secSpBasic}`, L288–347): Theorem 1 (`\label{thmSpFBMFinite}`,
  `\label{eqSpFBMFinite}`), Brownian specialization (L314), four-matrix factorization
  (`\label{eqSpFBMFiniteOper}`, L316–330), and Liouville fBm (`\label{eqDefLFBMFinite}`,
  `\label{eqSpLFBMFinite}`, L337–347).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_12207

/-! ### Private measure-theoretic, Hilbert–Schmidt, and Gaussian helpers -/

section Helpers

private lemma ae_mem_Ioc_timeMeasure (T : ℝ≥0) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), 0 < t ∧ t ≤ T := by
  have hm : MeasurableSet {t : ℝ≥0 | ¬ (0 < t ∧ t ≤ T)} :=
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)).compl
  rw [ae_iff, timeMeasure_apply T hm]
  have h : {t : ℝ≥0 | ¬ (0 < t ∧ t ≤ T)} ∩ Ioc 0 T = ∅ := by
    ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; exact h1 h2
  rw [h, image_empty, measure_empty]

private lemma ae_le_timeMeasure' (T : ℝ≥0) : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), t ≤ T :=
  (ae_mem_Ioc_timeMeasure T).mono fun _ h ↦ h.2

private lemma ae_ne_timeMeasure (T a : ℝ≥0) : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), t ≠ a := by
  rw [ae_iff]
  have heq : {t : ℝ≥0 | ¬ t ≠ a} = {a} := by ext t; simp
  rw [heq, timeMeasure_apply T (measurableSet_singleton a)]
  have hsub : ((↑) : ℝ≥0 → ℝ) '' ({a} ∩ Ioc 0 T) ⊆ {(a : ℝ)} := by
    rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
    rw [mem_singleton_iff.mp ht]
    exact mem_singleton (a : ℝ)
  exact measure_mono_null hsub (Real.volume_singleton)

private lemma ae_timeMeasure_of_ae_Ioo'' {T : ℝ≥0} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) (T : ℝ))), p x) :
    ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), p (t : ℝ) := by
  have h1 : ∀ᵐ x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T)), p x := by
    rw [map_coe_timeMeasure T, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact h
  exact ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable h1

private lemma measurePreserving_toNNReal_Ioo' (T : ℝ≥0) :
    MeasurePreserving Real.toNNReal (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) (timeMeasure T) := by
  refine ⟨measurable_real_toNNReal, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← map_coe_timeMeasure T,
    Measure.map_map measurable_real_toNNReal NNReal.continuous_coe.measurable]
  have hid : Real.toNNReal ∘ ((↑) : ℝ≥0 → ℝ) = id := funext fun _ ↦ Real.toNNReal_coe
  rw [hid, Measure.map_id]

private lemma isGaussianProcess_wienerIntegralL2 {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : ι → Lp ℝ 2 (timeMeasure T)) :
    IsGaussianProcess (fun i ω ↦ hB.wienerIntegralL2 T (f i) ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  have haemeas : AEMeasurable
      (fun ω ↦ I.restrict (fun i ↦ hB.wienerIntegralL2 T (f i) ω)) P :=
    AEMeasurable.of_eval fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun φ ↦ ?_⟩
  classical
  let c : I → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_apply : ∀ v : I → ℝ, φ v = ∑ i : I, c i * v i := fun v ↦ by
    have hv : v = ∑ i : I, v i • Pi.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let h : Lp ℝ 2 (timeMeasure T) := ∑ i : I, c i • f i.1
  refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable φ.continuous.measurable.aemeasurable haemeas]
  have hlin : hB.wienerIntegralL2 T h =
      ∑ i : I, c i • hB.wienerIntegralL2 T (f i.1) := by
    simp only [h, map_sum, map_smul]
  have hsum_ae : ∀ (s : Finset I),
      (∑ i ∈ s, c i • hB.wienerIntegralL2 T (f i.1) : Lp ℝ 2 P) =ᵐ[P]
        fun ω ↦ ∑ i ∈ s, c i * hB.wienerIntegralL2 T (f i.1) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 P
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • hB.wienerIntegralL2 T (f a.1))
          (∑ i ∈ s, c i • hB.wienerIntegralL2 T (f i.1)),
        Lp.coeFn_smul (c a) (hB.wienerIntegralL2 T (f a.1)), ih] with ω hadd hsmul hs
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hs]
  have hae : (φ ∘ fun ω ↦ I.restrict (fun i ↦ hB.wienerIntegralL2 T (f i) ω)) =ᵐ[P]
      hB.wienerIntegralL2 T h := by
    rw [hlin]
    filter_upwards [hsum_ae Finset.univ] with ω hω
    simp only [Function.comp_apply, Finset.restrict_def, hφ_apply, hω]
  rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T h).map_eq]

private lemma memLp_prod_mul_lp {T : ℝ≥0} (φ ψ : Lp ℝ 2 (timeMeasure T)) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ φ p.1 * ψ p.2) 2 ((timeMeasure T).prod (timeMeasure T)) := by
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ φ p.1 * ψ p.2)
      ((timeMeasure T).prod (timeMeasure T)) :=
    (Lp.aestronglyMeasurable φ).comp_fst.mul (Lp.aestronglyMeasurable ψ).comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun p : ℝ≥0 × ℝ≥0 ↦ (φ p.1 * ψ p.2) ^ 2) =
      fun p : ℝ≥0 × ℝ≥0 ↦ (φ p.1) ^ 2 * (ψ p.2) ^ 2 := funext fun _ ↦ mul_pow _ _ 2
  rw [hsq]
  exact (Lp.memLp φ).integrable_sq.mul_prod (Lp.memLp ψ).integrable_sq

private lemma hsIntegralCLM_adjoint (T : ℝ≥0) {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T))) :
    (hsIntegralCLM T hk).adjoint =
      hsIntegralCLM T (k := fun τ t ↦ k t τ)
        (hk.comp_measurePreserving Measure.measurePreserving_swap) := by
  have hk_swap : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.2 p.1) 2
      ((timeMeasure T).prod (timeMeasure T)) :=
    hk.comp_measurePreserving Measure.measurePreserving_swap
  refine ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℝ fun ψ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  have h1 : ∫ t, ⟪hsIntegralCLM T hk ψ t, φ t⟫_ℝ ∂(timeMeasure T) =
      ∫ t, ∫ τ, k t τ * ψ τ * φ t ∂(timeMeasure T) ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [hsIntegralCLM_coeFn_ae T hk ψ] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun τ ↦ by ring)
  have h2 : ∫ τ, ⟪ψ τ, hsIntegralCLM T (k := fun τ t ↦ k t τ) hk_swap φ τ⟫_ℝ ∂(timeMeasure T) =
      ∫ τ, ∫ t, k t τ * ψ τ * φ t ∂(timeMeasure T) ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [hsIntegralCLM_coeFn_ae T (k := fun τ t ↦ k t τ) hk_swap φ] with τ hτ
    rw [hτ, RCLike.inner_apply, conj_trivial, mul_comm, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t ↦ by ring)
  have hint : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2 * ψ p.2 * φ p.1)
      ((timeMeasure T).prod (timeMeasure T)) := by
    have hmul := (memLp_prod_mul_lp φ ψ).integrable_mul hk
    refine hmul.congr (.of_forall fun p ↦ ?_)
    simp only [Pi.mul_apply]; ring
  rw [h1, h2, integral_integral_swap hint]

private lemma inner_fbmKernel_slice {T : ℝ≥0} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {s t : ℝ≥0} (hs : s ≤ T) :
    ⟪(fbmKernel_memLp_slice hH0 hH1 T s).toLp (fun τ : ℝ≥0 ↦ fbmKernel H (s : ℝ) (τ : ℝ)),
      (fbmKernel_memLp_slice hH0 hH1 T t).toLp (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ))⟫_ℝ =
      fbmCov H s t := by
  rw [L2.inner_def, ← integral_fbmKernel_mul_timeMeasure hH0 hH1 hs]
  refine integral_congr_ae ?_
  filter_upwards [(fbmKernel_memLp_slice hH0 hH1 T s).coeFn_toLp,
    (fbmKernel_memLp_slice hH0 hH1 T t).coeFn_toLp] with τ h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma aestronglyMeasurable_continuous_process_timeMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX_meas : ∀ t ≤ T, AEMeasurable (X t) P) (hX_cont : ∀ ω : Ω, Continuous (X · ω)) :
    AEStronglyMeasurable (fun p : Ω × ℝ≥0 ↦ X p.2 p.1) (P.prod (timeMeasure T)) := by
  let N (n : ℕ) : ℕ := ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ + 1
  let approx (n : ℕ) (p : Ω × ℝ≥0) : ℝ :=
    ∑ k ∈ Finset.range (N n),
      (if ⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ = k then (1 : ℝ) else 0) *
        X ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) p.1
  have hmeas_approx : ∀ n, AEStronglyMeasurable (approx n) (P.prod (timeMeasure T)) := fun n ↦ by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hk_le : ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) ≤ T := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have hfl : (k : ℝ) ≤ ((n : ℝ) + 1) * (T : ℝ) := by
        have hlt : k ≤ ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ := by
          rw [Finset.mem_range] at hk; dsimp only [N] at hk; omega
        exact (Nat.cast_le.mpr hlt).trans (Nat.floor_le (by positivity))
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
    have hfl : Measurable (fun p : Ω × ℝ≥0 ↦ ⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊) :=
      Nat.measurable_floor.comp
        (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_snd))
    have h1 : Measurable (fun p : Ω × ℝ≥0 ↦
        if ⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ = k then (1 : ℝ) else 0) :=
      Measurable.ite (hfl (measurableSet_singleton k)) measurable_const measurable_const
    exact h1.aestronglyMeasurable.mul (hX_meas _ hk_le).aestronglyMeasurable.comp_fst
  have hae_le : ∀ᵐ p : Ω × ℝ≥0 ∂(P.prod (timeMeasure T)), p.2 ≤ T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_le_timeMeasure' T)
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas_approx ?_
  filter_upwards [hae_le] with p hp
  have hval : ∀ n : ℕ, approx n p =
      X ((⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) p.1 := fun n ↦ by
    have hmem : ⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ ∈ Finset.range (N n) := by
      rw [Finset.mem_range]
      have hle : ⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ ≤ ⌊((n : ℝ) + 1) * (T : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) (by positivity))
      dsimp only [N]; omega
    simp only [approx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hmem, ↓reduceIte]
  simp_rw [hval]
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1))
      Filter.atTop (nhds p.2) := by
    rw [← NNReal.tendsto_coe]
    have hdist : ∀ n : ℕ,
        |(((⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) - (p.2 : ℝ)| ≤
          1 / ((n : ℝ) + 1) := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl1 : (⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * (p.2 : ℝ) :=
        Nat.floor_le (by positivity)
      have hfl2 : ((n : ℝ) + 1) * (p.2 : ℝ) < (⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hhi : (⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) ≤ (p.2 : ℝ) :=
        (div_le_iff₀ hn).mpr (by linarith)
      have hlo : (p.2 : ℝ) - 1 / ((n : ℝ) + 1) ≤
          (⌊((n : ℝ) + 1) * (p.2 : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; linarith
      push_cast; rw [abs_le]; constructor <;> linarith
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      have h1 := hM n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at h1
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hdist n) h1
  exact (hX_cont p.1).continuousAt.tendsto.comp htend

private lemma mulPower_scaledLegendre_memLp' {T : ℝ≥0} (hT : 0 < T) {α : ℝ} (hα : -1 / 2 < α)
    (j : ℕ) :
    MemLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * scaledLegendre (T : ℝ) j (t : ℝ)) 2 (timeMeasure T) := by
  have hT' : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  refine memLp_comp_coe_timeMeasure_of_Ioo T
    (f := fun t : ℝ ↦ t ^ α * scaledLegendre (T : ℝ) j t) ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α * scaledLegendre (T : ℝ) j t)
      (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) :=
    ((measurable_id.pow_const α).mul
      (continuous_scaledLegendre (T : ℝ) j).measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have h2α : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α)) (Ioo (0 : ℝ) (T : ℝ)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT').mpr (by linarith)
  refine (h2α.const_mul ((2 * (j : ℝ) + 1) / (T : ℝ))).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.1.le, Nat.cast_ofNat, mul_comm α 2]
  have habs : (scaledLegendre (T : ℝ) j t) ^ 2 ≤ (2 * (j : ℝ) + 1) / (T : ℝ) := by
    rw [← sq_abs]
    have hle := abs_scaledLegendre_le hT' j (Ioo_subset_Icc_self ht)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) / (T : ℝ))] at hsq
  calc t ^ (2 * α) * (scaledLegendre (T : ℝ) j t) ^ 2
      ≤ t ^ (2 * α) * ((2 * (j : ℝ) + 1) / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg ht.1.le _)
    _ = ((2 * (j : ℝ) + 1) / (T : ℝ)) * t ^ (2 * α) := mul_comm _ _

end Helpers

/-! ### Section 2: Wiener-integral representation of fractional Brownian motion -/

section WienerRepresentation

/-- Finite-horizon Wiener-integral representation (`\label{eqDefFBMFinite}`, Section 2, L124–126)
of fractional Brownian motion:
$B_H(t) = \int_0^t k_H(t, \tau)\,dB(\tau)$ in `Lp ℝ 2 P`. -/
def fbmWienerProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 T
    ((fbmKernel_memLp_slice hH0 hH1 T t).toLp (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ)))

/-- Definitional unfolding of `fbmWienerProcess`. -/
lemma fbmWienerProcess_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    fbmWienerProcess hB T H hH0 hH1 t =
      hB.wienerIntegralL2 T
        ((fbmKernel_memLp_slice hH0 hH1 T t).toLp
          (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ))) := by
  rfl

/-- At `t = 0`, the Wiener-integral fractional Brownian motion vanishes: $B_H(0) = 0$. -/
theorem fbmWienerProcess_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) :
    fbmWienerProcess hB T H hH0 hH1 0 = 0 := by
  rw [fbmWienerProcess_def]
  have hzero : (fbmKernel_memLp_slice hH0 hH1 T 0).toLp
      (fun τ : ℝ≥0 ↦ fbmKernel H ((0 : ℝ≥0) : ℝ) (τ : ℝ)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [(fbmKernel_memLp_slice hH0 hH1 T 0).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (timeMeasure T)] with τ h1 h2
    rw [h1, h2, Pi.zero_apply, NNReal.coe_zero, fbmKernel_of_le τ.coe_nonneg]
  rw [hzero, map_zero]

/-- Zero expectation of the Wiener-integral fractional Brownian motion: $\mathbb{E}[B_H(t)] = 0$. -/
theorem fbmWienerProcess_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    ∫ ω, fbmWienerProcess hB T H hH0 hH1 t ω ∂P = 0 := by
  rw [fbmWienerProcess_def]
  exact hB.integral_wienerIntegralL2_eq_zero T _

/-- Covariance of `fbmWienerProcess`: for `s ≤ T`,
$\mathrm{Cov}(B_H(s), B_H(t)) = R_H(s, t) = \frac{1}{2}(s^{2H} + t^{2H} - |t - s|^{2H})$. -/
theorem fbmWienerProcess_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) {s t : ℝ≥0} (hs : s ≤ T) :
    cov[fbmWienerProcess hB T H hH0 hH1 s, fbmWienerProcess hB T H hH0 hH1 t; P] =
      fbmCov H s t := by
  rw [fbmWienerProcess_def, fbmWienerProcess_def, hB.covariance_wienerIntegralL2]
  exact inner_fbmKernel_slice hH0 hH1 hs

/-- Variance of `fbmWienerProcess`: for `t ≤ T`, $\mathrm{Var}(B_H(t)) = t^{2H}$. -/
theorem fbmWienerProcess_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ≥0} (ht : t ≤ T) :
    Var[fbmWienerProcess hB T H hH0 hH1 t; P] = (t : ℝ) ^ (2 * H) := by
  rw [fbmWienerProcess_def, hB.variance_wienerIntegralL2, ← real_inner_self_eq_norm_sq,
    inner_fbmKernel_slice hH0 hH1 ht, fbmCov_self hH0.ne']

/-- Marginal law of `fbmWienerProcess`: for `t ≤ T`, $B_H(t) \sim \mathcal{N}(0, t^{2H})$. -/
theorem fbmWienerProcess_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ≥0} (ht : t ≤ T) :
    HasLaw (fbmWienerProcess hB T H hH0 hH1 t)
      (gaussianReal 0 (((t : ℝ) ^ (2 * H)).toNNReal)) P := by
  rw [fbmWienerProcess_def]
  set f := (fbmKernel_memLp_slice hH0 hH1 T t).toLp
    (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ))
  have hnorm : ‖f‖₊ ^ 2 = ((t : ℝ) ^ (2 * H)).toNNReal := by
    ext
    rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq,
      inner_fbmKernel_slice hH0 hH1 ht, fbmCov_self hH0.ne',
      Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _)]
  rw [← hnorm]
  exact hB.hasLaw_wienerIntegralL2 T f

/-- The Wiener-integral fractional Brownian motion `fbmWienerProcess` is a Gaussian process. -/
theorem fbmWienerProcess_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) :
    IsGaussianProcess (fun t ω ↦ fbmWienerProcess hB T H hH0 hH1 t ω) P :=
  isGaussianProcess_wienerIntegralL2 hB T
    (fun t ↦ (fbmKernel_memLp_slice hH0 hH1 T t).toLp (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ)))

/-- At `H = 1 / 2`, the Wiener-integral fractional Brownian motion recovers Brownian motion
$B_{1/2}(t) = B(t)$ in `Lp ℝ 2 P` for all `t ≤ T`. -/
theorem fbmWienerProcess_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {t : ℝ≥0} (ht : t ≤ T) :
    fbmWienerProcess hB T (1 / 2) (by norm_num) (by norm_num) t = hB.toL2 t := by
  rw [fbmWienerProcess_def]
  have hind : (fbmKernel_memLp_slice (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) T t).toLp
      (fun τ : ℝ≥0 ↦ fbmKernel (1 / 2) (t : ℝ) (τ : ℝ)) =
      indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
    refine Lp.ext ?_
    filter_upwards [(fbmKernel_memLp_slice (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) T t).coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (μ := timeMeasure T) (s := Ioc 0 t)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      ae_mem_Ioc_timeMeasure T, ae_ne_timeMeasure T t] with τ h1 h2 hτ0 hτne
    rw [h1, h2]
    by_cases hτt : τ ≤ t
    · have hlt : (τ : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hτt hτne)
      rw [fbmKernel_half (NNReal.coe_pos.mpr hτ0.1) hlt,
        indicator_of_mem (show τ ∈ Ioc 0 t from ⟨hτ0.1, hτt⟩)]
    · rw [fbmKernel_of_le (NNReal.coe_le_coe.mpr (le_of_not_ge hτt)),
        indicator_of_notMem (show τ ∉ Ioc 0 t from fun h ↦ hτt h.2)]
  rw [hind, hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T (zero_le : (0 : ℝ≥0) ≤ t) 1,
    one_smul, min_eq_left ht, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), hB.toL2_zero, sub_zero]

end WienerRepresentation

/-! ### Section 3: Hilbert–Schmidt Volterra operator $\mathcal{K}_H$ and $K^H$ -/

section VolterraOperator

/-- Bounded Hilbert–Schmidt Volterra integral operator $\mathcal{K}_H$ on
`Lp ℝ 2 (timeMeasure T)` associated with `fbmKernel H`. -/
def fbmKernelCLM (T : ℝ≥0) (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  hsIntegralCLM T (k := fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ)) (fbmKernel_memLp_prod hH0 hH1 T)

/-- Definitional unfolding of `fbmKernelCLM`. -/
lemma fbmKernelCLM_def (T : ℝ≥0) (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) :
    fbmKernelCLM T H hH0 hH1 =
      hsIntegralCLM T (k := fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ))
        (fbmKernel_memLp_prod hH0 hH1 T) := by
  rfl

/-- The operator spectral characteristic of `fbmKernelCLM` equals `fbmKernelSpectralChar`. -/
theorem clmSpectralChar_fbmKernelCLM {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i j : ℕ) :
    clmSpectralChar q (fbmKernelCLM T H hH0 hH1) i j = fbmKernelSpectralChar q H i j := by
  rw [fbmKernelCLM_def, clmSpectralChar_eq_spectralChar2D_of_hs, fbmKernelSpectralChar_def]

/-- At `H = 1 / 2`, the Volterra operator $\mathcal{K}_{1/2}$ coincides with the integration
operator $\mathcal{J}_{0+}^1$ on `Lp ℝ 2 (timeMeasure T)`. -/
theorem fbmKernelCLM_half (T : ℝ≥0) :
    fbmKernelCLM T (1 / 2) (by norm_num) (by norm_num) = fracIntLeftCLM T 1 zero_lt_one := by
  refine ContinuousLinearMap.ext fun φ ↦ Lp.ext ?_
  have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
    ae_timeMeasure_of_ae_Ioo'' (ae_restrict_mem measurableSet_Ioo)
  rw [fbmKernelCLM_def]
  filter_upwards [hsIntegralCLM_coeFn_ae T
      (k := fun t τ ↦ fbmKernel (1 / 2) (t : ℝ) (τ : ℝ))
      (fbmKernel_memLp_prod (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) T) φ,
    fracIntLeftCLM_coeFn_ae T zero_lt_one φ, hIoo_t] with t h1 h2 ⟨_, htT⟩
  rw [h1, h2, integral_timeMeasure_toNNReal, riemannLiouvilleIntegral_one]
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ Ioo (0 : ℝ) (T : ℝ) := Ioo_subset_Ioo_right htT.le
  conv_rhs =>
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [Real.coe_toNNReal τ hτ.1.le]
  by_cases hτt : τ < (t : ℝ)
  · rw [fbmKernel_half hτ.1 hτt, one_mul,
      indicator_of_mem (show τ ∈ Ioo (0 : ℝ) (t : ℝ) from ⟨hτ.1, hτt⟩)]
  · rw [fbmKernel_of_le (not_lt.mp hτt), zero_mul,
      indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) (t : ℝ) from fun h ↦ hτt h.2)]

/-- At `H = 1 / 2`, the Volterra kernel spectral characteristic $K^{1/2}$ equals $P^{-1}$ for any
orthonormal basis `q` (Section 3, L314). -/
theorem fbmKernelSpectralChar_half {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (i j : ℕ) :
    fbmKernelSpectralChar q (1 / 2) i j = basisFracIntLeftChar q 1 i j := by
  rw [← clmSpectralChar_fbmKernelCLM q (1 / 2) (by norm_num) (by norm_num) i j,
    fbmKernelCLM_half, basisFracIntLeftChar_eq_clmSpectralChar q zero_lt_one i j]

/-- At `H = 1 / 2`, $K^{1/2}$ relative to the Legendre basis equals `fracIntLeftSpectralChar T 1`.
-/
theorem fbmKernelSpectralChar_half_scaledLegendreBasis {T : ℝ≥0} (hT : 0 < T) (i j : ℕ) :
    fbmKernelSpectralChar (scaledLegendreBasis T hT) (1 / 2) i j =
      fracIntLeftSpectralChar (T : ℝ) 1 i j := by
  rw [fbmKernelSpectralChar_half, basisFracIntLeftChar_scaledLegendreBasis]

/-- Adjoint inner product identity:
$\langle q_j, \mathcal{K}_H^* q_i \rangle = K_{ij}^H$. -/
theorem inner_fbmKernelCLM_adjoint {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i j : ℕ) :
    ⟪q j, (fbmKernelCLM T H hH0 hH1).adjoint (q i)⟫_ℝ = fbmKernelSpectralChar q H i j := by
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, ← clmSpectralChar_def,
    clmSpectralChar_fbmKernelCLM]

private lemma inner_fbmKernelCLM_adjoint_eq_fbmCovSpectralChar {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i j : ℕ) :
    ⟪(fbmKernelCLM T H hH0 hH1).adjoint (q i),
      (fbmKernelCLM T H hH0 hH1).adjoint (q j)⟫_ℝ =
      fbmCovSpectralChar q H i j := by
  let μ := timeMeasure T
  set K : ℝ≥0 → ℝ≥0 → ℝ := fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ)
  have hk_swap : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ K p.2 p.1) 2 (μ.prod μ) :=
    (fbmKernel_memLp_prod hH0 hH1 T).comp_measurePreserving Measure.measurePreserving_swap
  have hadj : (fbmKernelCLM T H hH0 hH1).adjoint =
      hsIntegralCLM T (k := fun τ t ↦ K t τ) hk_swap := by
    rw [fbmKernelCLM_def]
    exact hsIntegralCLM_adjoint T (k := K) (fbmKernel_memLp_prod hH0 hH1 T)
  rw [hadj, L2.inner_def]
  have hlhs : ∫ τ, ⟪hsIntegralCLM T (k := fun τ t ↦ K t τ) hk_swap (q i) τ,
        hsIntegralCLM T (k := fun τ t ↦ K t τ) hk_swap (q j) τ⟫_ℝ ∂μ =
      ∫ τ, (∫ t, K t τ * q i t ∂μ) * (∫ s, K s τ * q j s ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsIntegralCLM_coeFn_ae T (k := fun τ t ↦ K t τ) hk_swap (q i),
      hsIntegralCLM_coeFn_ae T (k := fun τ t ↦ K t τ) hk_swap (q j)] with τ h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hlhs]
  let G : ℝ≥0 × (ℝ≥0 × ℝ≥0) → ℝ := fun x ↦ (q i x.2.1 * q j x.2.2) * (K x.2.1 x.1 * K x.2.2 x.1)
  have hKm : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ K p.1 p.2) :=
    (fbmKernel_measurable hH0 hH1).comp
      (NNReal.continuous_coe.measurable.prodMap NNReal.continuous_coe.measurable)
  have hG_meas : AEStronglyMeasurable G (μ.prod (μ.prod μ)) := by
    have hqprod : AEStronglyMeasurable (fun x : ℝ≥0 × (ℝ≥0 × ℝ≥0) ↦ q i x.2.1 * q j x.2.2)
        (μ.prod (μ.prod μ)) :=
      (memLp_prod_mul_lp (q i) (q j)).aestronglyMeasurable.comp_snd
    have hK1 : Measurable (fun x : ℝ≥0 × (ℝ≥0 × ℝ≥0) ↦ K x.2.1 x.1) :=
      hKm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have hK2 : Measurable (fun x : ℝ≥0 × (ℝ≥0 × ℝ≥0) ↦ K x.2.2 x.1) :=
      hKm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
    exact hqprod.mul (hK1.mul hK2).aestronglyMeasurable
  have hG_int : Integrable G (μ.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨.of_forall fun p ↦ show Integrable (fun τ ↦ G (τ, p)) μ from
        ((fbmKernel_memLp_slice hH0 hH1 T p.1).integrable_mul
          (fbmKernel_memLp_slice hH0 hH1 T p.2)).const_mul (q i p.1 * q j p.2), ?_⟩
    have hdom : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ |q i p.1 * q j p.2| * fbmCov H p.1 p.2)
        (μ.prod μ) :=
      (memLp_prod_mul_lp (q i) (q j)).abs.integrable_mul (fbmCov_memLp_prod T hH0)
    refine hdom.congr ?_
    have hp1 : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂(μ.prod μ), p.1 ≤ T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure' T)
    filter_upwards [hp1] with p hp
    have hpt : ∀ τ : ℝ≥0, ‖G (τ, p)‖ = |q i p.1 * q j p.2| * (K p.1 τ * K p.2 τ) := fun τ ↦ by
      simp only [G, K, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fbmKernel_nonneg hH0 hH1 _ _)]
    simp_rw [hpt, integral_const_mul]
    rw [integral_fbmKernel_mul_timeMeasure hH0 hH1 hp]
  have hlhs2 : ∫ τ, (∫ t, K t τ * q i t ∂μ) * (∫ s, K s τ * q j s ∂μ) ∂μ =
      ∫ τ, ∫ p : ℝ≥0 × ℝ≥0, G (τ, p) ∂(μ.prod μ) ∂μ := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    have hrew : (fun p : ℝ≥0 × ℝ≥0 ↦ G (τ, p)) =
        fun p ↦ (K p.1 τ * q i p.1) * (K p.2 τ * q j p.2) := funext fun _ ↦ by
      dsimp only [G]; ring
    dsimp only
    rw [hrew, MeasureTheory.integral_prod_mul (f := fun t ↦ K t τ * q i t)
      (g := fun s ↦ K s τ * q j s)]
  rw [hlhs2, integral_integral_swap hG_int, fbmCovSpectralChar_def, spectralChar2D_def]
  refine integral_congr_ae ?_
  have hp1 : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂(μ.prod μ), p.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure' T)
  filter_upwards [hp1] with p hp
  simp only [G, integral_const_mul]
  rw [integral_fbmKernel_mul_timeMeasure hH0 hH1 hp]

end VolterraOperator

/-! ### Section 3: Theorem 1 (`\label{thmSpFBMFinite}`, `\label{eqSpFBMFinite}`) -/

section Theorem1

/-- $L^2(P)$ spectral characteristic
$\mathcal{B}_i^H = \int_{\mathbb{T}} (\mathcal{K}_H^* q(i, \cdot))(\tau)\,dB(\tau)$
of fractional Brownian motion relative to an orthonormal basis `q`. -/
def fbmSpectralCharL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i : ℕ) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 T ((fbmKernelCLM T H hH0 hH1).adjoint (q i))

/-- Definitional unfolding of `fbmSpectralCharL2`. -/
lemma fbmSpectralCharL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i : ℕ) :
    fbmSpectralCharL2 hB T q H hH0 hH1 i =
      hB.wienerIntegralL2 T ((fbmKernelCLM T H hH0 hH1).adjoint (q i)) := by
  rfl

/-- **Theorem 1** (`\label{thmSpFBMFinite}`, `\label{eqSpFBMFinite}`, `HasSum` form):
$\mathcal{B}_i^H = \sum_{j=0}^\infty K_{ij}^H\,\mathcal{V}_j$ unconditionally in `Lp ℝ 2 P`. -/
theorem thm_fbmSpectralChar_hasSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i : ℕ) :
    HasSum (fun j ↦ fbmKernelSpectralChar q H i j • whiteNoiseSpectralChar hB T q j)
      (fbmSpectralCharL2 hB T q H hH0 hH1 i) := by
  rw [fbmSpectralCharL2_def]
  have h := (q.hasSum_repr ((fbmKernelCLM T H hH0 hH1).adjoint (q i))).map
    (hB.wienerIntegralL2 T).toLinearMap (hB.wienerIntegralL2 T).continuous
  refine h.congr_fun fun j ↦ ?_
  symm
  change hB.wienerIntegralL2 T
      (q.repr ((fbmKernelCLM T H hH0 hH1).adjoint (q i)) j • q j) = _
  rw [map_smul, HilbertBasis.repr_apply_apply, inner_fbmKernelCLM_adjoint,
    whiteNoiseSpectralChar_def]

/-- **Theorem 1** (`\label{thmSpFBMFinite}`, `\label{eqSpFBMFinite}`, `tsum` form):
$\mathcal{B}_i^H = \sum_{j=0}^\infty K_{ij}^H\,\mathcal{V}_j$ in `Lp ℝ 2 P`. -/
theorem thm_fbmSpectralChar_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i : ℕ) :
    fbmSpectralCharL2 hB T q H hH0 hH1 i =
      ∑' j, fbmKernelSpectralChar q H i j • whiteNoiseSpectralChar hB T q j :=
  (thm_fbmSpectralChar_hasSum hB T q H hH0 hH1 i).tsum_eq.symm

/-- **Stochastic Fubini bridge**: for any continuous modification `X` of `fbmWienerProcess` on
`[0, T]`, the pathwise spectral coordinate
$\mathcal{B}_i^H(\omega) = \int_0^T q(i, t)\,X(t, \omega)\,dt$ agrees $P$-a.e. with
`fbmSpectralCharL2`. -/
theorem fbmSpectralCharL2_eq_processSpectralChar_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1)
    {X : ℝ≥0 → Ω → ℝ} (hX_cont : ∀ ω, Continuous (X · ω))
    (hX_mod : ∀ t ≤ T, X t =ᵐ[P] fbmWienerProcess hB T H hH0 hH1 t) (i : ℕ) :
    ∀ᵐ ω ∂P, processSpectralChar T q X i ω = fbmSpectralCharL2 hB T q H hH0 hH1 i ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let μ := timeMeasure T
  let A : Ω → ℝ := processSpectralChar T q X i
  let Y : Lp ℝ 2 P := fbmSpectralCharL2 hB T q H hH0 hH1 i
  let S : ℝ := fbmCovSpectralChar q H i i
  have hX_meas : ∀ t ≤ T, AEMeasurable (X t) P := fun t ht ↦
    ((Lp.stronglyMeasurable _).aemeasurable).congr (hX_mod t ht).symm
  have hX_l2 : ∀ t ≤ T, MemLp (X t) 2 P := fun t ht ↦
    (Lp.memLp (fbmWienerProcess hB T H hH0 hH1 t)).ae_eq (hX_mod t ht).symm
  have hX_mul : ∀ s ≤ T, ∀ t ≤ T, ∫ ω, X s ω * X t ω ∂P = fbmCov H s t := fun s hs t ht ↦ by
    have hcongr : ∫ ω, X s ω * X t ω ∂P =
        ∫ ω, fbmWienerProcess hB T H hH0 hH1 s ω * fbmWienerProcess hB T H hH0 hH1 t ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hX_mod s hs, hX_mod t ht] with ω h1 h2; rw [h1, h2]
    rw [hcongr]
    have hcov := fbmWienerProcess_covariance hB T H hH0 hH1 (t := t) hs
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), fbmWienerProcess_integral_eq_zero,
      fbmWienerProcess_integral_eq_zero, mul_zero, sub_zero] at hcov
    exact hcov
  have hX_sq : ∀ t ≤ T, ∫ ω, (X t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H) := fun t ht ↦ by
    have h := hX_mul t ht t ht
    rw [fbmCov_self hH0.ne'] at h
    simpa only [sq] using h
  have hX_joint : AEStronglyMeasurable (fun p : Ω × ℝ≥0 ↦ X p.2 p.1) (P.prod μ) :=
    aestronglyMeasurable_continuous_process_timeMeasure hX_meas hX_cont
  -- Step 1: `A^2` is integrable and `∫ ω, (A ω)^2 ∂P = S`
  let F : Ω × (ℝ≥0 × ℝ≥0) → ℝ := fun p ↦ (q i p.2.1 * q i p.2.2) * (X p.2.1 p.1 * X p.2.2 p.1)
  have hF_meas : AEStronglyMeasurable F (P.prod (μ.prod μ)) := by
    have hqmp1 : QuasiMeasurePreserving (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦ (p.1, p.2.1))
        (P.prod (μ.prod μ)) (P.prod μ) :=
      (MeasurePreserving.id P).quasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
    have hqmp2 : QuasiMeasurePreserving (fun p : Ω × (ℝ≥0 × ℝ≥0) ↦ (p.1, p.2.2))
        (P.prod (μ.prod μ)) (P.prod μ) :=
      (MeasurePreserving.id P).quasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd
    exact ((memLp_prod_mul_lp (q i) (q i)).aestronglyMeasurable.comp_snd).mul
      ((hX_joint.comp_quasiMeasurePreserving hqmp1).mul
        (hX_joint.comp_quasiMeasurePreserving hqmp2))
  have hF_int : Integrable F (P.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' hF_meas]
    have hae1 : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂(μ.prod μ), p.1 ≤ T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure' T)
    have hae2 : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂(μ.prod μ), p.2 ≤ T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_le_timeMeasure' T)
    refine ⟨?_, ?_⟩
    · filter_upwards [hae1, hae2] with p hp1 hp2
      exact ((hX_l2 p.1 hp1).integrable_mul (hX_l2 p.2 hp2)).const_mul (q i p.1 * q i p.2)
    · have hqi_int : Integrable (fun t ↦ |q i t|) μ := (Lp.memLp (q i)).integrable one_le_two |>.abs
      have hdom : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (T : ℝ) ^ (2 * H) * (|q i p.1| * |q i p.2|))
          (μ.prod μ) := (hqi_int.mul_prod hqi_int).const_mul _
      refine hdom.mono'
        ((hF_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right')
        ?_
      filter_upwards [hae1, hae2] with p hp1 hp2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hpt : ∀ ω, ‖F (ω, p)‖ ≤
          (|q i p.1| * |q i p.2|) * ((1 / 2 : ℝ) * ((X p.1 ω) ^ 2 + (X p.2 ω) ^ 2)) := fun ω ↦ by
        simp only [F, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (|X p.1 ω| - |X p.2 ω|), sq_abs (X p.1 ω), sq_abs (X p.2 ω)]
      have hFp : Integrable (fun ω ↦ F (ω, p)) P :=
        ((hX_l2 p.1 hp1).integrable_mul (hX_l2 p.2 hp2)).const_mul (q i p.1 * q i p.2)
      have hle := integral_mono hFp.norm
        ((((hX_l2 p.1 hp1).integrable_sq.add (hX_l2 p.2 hp2).integrable_sq).const_mul
          (1 / 2 : ℝ)).const_mul (|q i p.1| * |q i p.2|)) hpt
      simp only [Pi.add_apply] at hle
      rw [integral_const_mul, integral_const_mul,
        integral_add (hX_l2 p.1 hp1).integrable_sq (hX_l2 p.2 hp2).integrable_sq,
        hX_sq p.1 hp1, hX_sq p.2 hp2] at hle
      have h1 : (p.1 : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
        Real.rpow_le_rpow p.1.coe_nonneg (NNReal.coe_le_coe.mpr hp1) (by positivity)
      have h2 : (p.2 : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
        Real.rpow_le_rpow p.2.coe_nonneg (NNReal.coe_le_coe.mpr hp2) (by positivity)
      calc ∫ ω, ‖F (ω, p)‖ ∂P
          ≤ |q i p.1| * |q i p.2| * ((1 / 2 : ℝ) * ((p.1 : ℝ) ^ (2 * H) + (p.2 : ℝ) ^ (2 * H))) :=
            hle
        _ ≤ |q i p.1| * |q i p.2| * ((1 / 2 : ℝ) * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H))) := by
            gcongr
        _ = (T : ℝ) ^ (2 * H) * (|q i p.1| * |q i p.2|) := by ring
  have hAsq_eq : (fun ω ↦ (A ω) ^ 2) = fun ω ↦ ∫ p : ℝ≥0 × ℝ≥0, F (ω, p) ∂(μ.prod μ) := by
    ext ω
    have hrew : (fun p : ℝ≥0 × ℝ≥0 ↦ F (ω, p)) =
        fun p ↦ (q i p.1 * X p.1 ω) * (q i p.2 * X p.2 ω) := funext fun _ ↦ by
      dsimp only [F]; ring
    rw [hrew, MeasureTheory.integral_prod_mul (f := fun t ↦ q i t * X t ω)
      (g := fun s ↦ q i s * X s ω), sq]
    simp only [A, μ, processSpectralChar_def]
  have hAsq_int : Integrable (fun ω ↦ (A ω) ^ 2) P := by
    rw [hAsq_eq]; exact hF_int.integral_prod_left
  have hE_Asq : ∫ ω, (A ω) ^ 2 ∂P = S := by
    rw [hAsq_eq, integral_integral_swap hF_int]
    simp only [S, μ, fbmCovSpectralChar_def, spectralChar2D_def]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure' T),
      Measure.quasiMeasurePreserving_snd.ae (ae_le_timeMeasure' T)] with p hp1 hp2
    simp only [F, integral_const_mul]
    rw [hX_mul p.1 hp1 p.2 hp2]
  -- Step 2: `A * Y` is integrable and `∫ ω, A ω * Y ω ∂P = S`
  let G : Ω × ℝ≥0 → ℝ := fun p ↦ q i p.2 * X p.2 p.1 * Y p.1
  have hG_meas : AEStronglyMeasurable G (P.prod μ) :=
    ((Lp.aestronglyMeasurable (q i)).comp_snd.mul hX_joint).mul
      (Lp.aestronglyMeasurable Y).comp_fst
  have hG_int : Integrable G (P.prod μ) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_le_timeMeasure' T] with t ht
      have heq : (fun ω ↦ G (ω, t)) = fun ω ↦ q i t * (X t ω * Y ω) := funext fun _ ↦ by
        dsimp only [G]; ring
      rw [heq]
      exact ((hX_l2 t ht).integrable_mul (Lp.memLp Y)).const_mul _
    · have hqi_int : Integrable (fun t ↦ |q i t|) μ := (Lp.memLp (q i)).integrable one_le_two |>.abs
      have hdom : Integrable (fun t ↦ ((1 / 2 : ℝ) * ((T : ℝ) ^ (2 * H) + ‖Y‖ ^ 2)) * |q i t|)
          μ := hqi_int.const_mul _
      refine hdom.mono'
        ((hG_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right')
        ?_
      filter_upwards [ae_le_timeMeasure' T] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hpt : ∀ ω, ‖G (ω, t)‖ ≤
          |q i t| * ((1 / 2 : ℝ) * ((X t ω) ^ 2 + (Y ω) ^ 2)) := fun ω ↦ by
        simp only [G, Real.norm_eq_abs, abs_mul]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [sq_nonneg (|X t ω| - |Y ω|), sq_abs (X t ω), sq_abs (Y ω)]
      have hG_t_int : Integrable (fun ω ↦ G (ω, t)) P := by
        have heq : (fun ω ↦ G (ω, t)) = fun ω ↦ q i t * (X t ω * Y ω) := funext fun _ ↦ by
          dsimp only [G]; ring
        rw [heq]; exact ((hX_l2 t ht).integrable_mul (Lp.memLp Y)).const_mul _
      have hle := integral_mono hG_t_int.norm
        ((((hX_l2 t ht).integrable_sq.add (Lp.memLp Y).integrable_sq).const_mul _).const_mul _) hpt
      have hYsq : ∫ ω, (Y ω) ^ 2 ∂P = ‖Y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      simp only [Pi.add_apply] at hle
      rw [integral_const_mul, integral_const_mul,
        integral_add (hX_l2 t ht).integrable_sq (Lp.memLp Y).integrable_sq,
        hX_sq t ht, hYsq] at hle
      have ht_le : (t : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
        Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr ht) (by positivity)
      calc ∫ ω, ‖G (ω, t)‖ ∂P
          ≤ |q i t| * ((1 / 2 : ℝ) * ((t : ℝ) ^ (2 * H) + ‖Y‖ ^ 2)) := hle
        _ ≤ |q i t| * ((1 / 2 : ℝ) * ((T : ℝ) ^ (2 * H) + ‖Y‖ ^ 2)) := by gcongr
        _ = ((1 / 2 : ℝ) * ((T : ℝ) ^ (2 * H) + ‖Y‖ ^ 2)) * |q i t| := mul_comm _ _
  have hAY_eq : (fun ω ↦ A ω * Y ω) = fun ω ↦ ∫ t, G (ω, t) ∂μ := by
    ext ω; simp only [A, μ, processSpectralChar_def, G, integral_mul_const]
  have hAY_int : Integrable (fun ω ↦ A ω * Y ω) P := by
    rw [hAY_eq]; exact hG_int.integral_prod_left
  have hE_AY : ∫ ω, A ω * Y ω ∂P = S := by
    rw [hAY_eq, integral_integral_swap hG_int]
    set g := (fbmKernelCLM T H hH0 hH1).adjoint (q i)
    have hinner_t : ∀ᵐ t ∂μ,
        ∫ ω, G (ω, t) ∂P = q i t * (fbmKernelCLM T H hH0 hH1 g) t := by
      filter_upwards [ae_le_timeMeasure' T,
        hsIntegralCLM_coeFn_ae T (k := fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ))
          (fbmKernel_memLp_prod hH0 hH1 T) g] with t ht hK
      have h1 : ∫ ω, G (ω, t) ∂P = q i t * ∫ ω, X t ω * Y ω ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only [G]; ring)
      have h2 : ∫ ω, X t ω * Y ω ∂P =
          ⟪(fbmKernel_memLp_slice hH0 hH1 T t).toLp
            (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ)), g⟫_ℝ := by
        have hcongr : ∫ ω, X t ω * Y ω ∂P =
            ⟪fbmWienerProcess hB T H hH0 hH1 t, Y⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hX_mod t ht] with ω hω
          rw [hω, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hcongr, fbmWienerProcess_def,
          show Y = hB.wienerIntegralL2 T g from fbmSpectralCharL2_def hB T q H hH0 hH1 i,
          hB.inner_wienerIntegralL2]
      have h3 : ⟪(fbmKernel_memLp_slice hH0 hH1 T t).toLp
            (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ)), g⟫_ℝ =
          (fbmKernelCLM T H hH0 hH1 g) t := by
        rw [L2.inner_def, fbmKernelCLM_def, hK]
        refine integral_congr_ae ?_
        filter_upwards [(fbmKernel_memLp_slice hH0 hH1 T t).coeFn_toLp] with τ hτ
        rw [hτ, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [h1, h2, h3]
    rw [integral_congr_ae hinner_t]
    have h4 : ∫ t, q i t * fbmKernelCLM T H hH0 hH1 g t ∂μ =
        ⟪q i, fbmKernelCLM T H hH0 hH1 g⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [h4, ← ContinuousLinearMap.adjoint_inner_left]
    exact inner_fbmKernelCLM_adjoint_eq_fbmCovSpectralChar q H hH0 hH1 i i
  -- Step 3: `Y^2` is integrable and `∫ ω, (Y ω)^2 ∂P = S`, so `E[(A - Y)^2] = 0`
  have hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) P := (Lp.memLp Y).integrable_sq
  have hE_Ysq : ∫ ω, (Y ω) ^ 2 ∂P = S := by
    have h1 : ∫ ω, (Y ω) ^ 2 ∂P = ⟪Y, Y⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [h1, show Y = hB.wienerIntegralL2 T ((fbmKernelCLM T H hH0 hH1).adjoint (q i)) from
        fbmSpectralCharL2_def hB T q H hH0 hH1 i, hB.inner_wienerIntegralL2]
    exact inner_fbmKernelCLM_adjoint_eq_fbmCovSpectralChar q H hH0 hH1 i i
  have hdiff_int : Integrable (fun ω ↦ (A ω - Y ω) ^ 2) P := by
    have hexp : (fun ω ↦ (A ω - Y ω) ^ 2) = fun ω ↦ (A ω) ^ 2 - 2 * (A ω * Y ω) + (Y ω) ^ 2 :=
      funext fun _ ↦ by ring
    rw [hexp]
    exact (hAsq_int.sub (hAY_int.const_mul 2)).add hYsq_int
  have hdiff_zero : ∫ ω, (A ω - Y ω) ^ 2 ∂P = 0 := by
    have hexp : (fun ω ↦ (A ω - Y ω) ^ 2) = fun ω ↦ (A ω) ^ 2 - 2 * (A ω * Y ω) + (Y ω) ^ 2 :=
      funext fun _ ↦ by ring
    rw [hexp, integral_add (f := fun ω ↦ (A ω) ^ 2 - 2 * (A ω * Y ω)) (g := fun ω ↦ (Y ω) ^ 2)
        (hAsq_int.sub (hAY_int.const_mul 2)) hYsq_int,
      integral_sub (f := fun ω ↦ (A ω) ^ 2) (g := fun ω ↦ 2 * (A ω * Y ω))
        hAsq_int (hAY_int.const_mul 2), integral_const_mul, hE_Asq, hE_AY, hE_Ysq]
    ring
  have hae_sq : (fun ω ↦ (A ω - Y ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hdiff_int).mp hdiff_zero
  filter_upwards [hae_sq] with ω hω
  simp only [Pi.zero_apply] at hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Spectral expansion of `fbmWienerProcess` at each time `t` (Section 3, L302):
$B_H(t) = \sum_{j=0}^\infty \bigl(\int_0^T k_H(t, \tau)\,q(j, \tau)\,d\tau\bigr)\,\mathcal{V}_j$
in `Lp ℝ 2 P`. -/
theorem fbmWienerProcess_hasSum_spectral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    HasSum
      (fun j ↦ (∫ τ, fbmKernel H (t : ℝ) (τ : ℝ) * q j τ ∂(timeMeasure T)) •
        whiteNoiseSpectralChar hB T q j)
      (fbmWienerProcess hB T H hH0 hH1 t) := by
  rw [fbmWienerProcess_def]
  set f := (fbmKernel_memLp_slice hH0 hH1 T t).toLp (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ))
  have h := (q.hasSum_repr f).map
    (hB.wienerIntegralL2 T).toLinearMap (hB.wienerIntegralL2 T).continuous
  refine h.congr_fun fun j ↦ ?_
  symm
  change hB.wienerIntegralL2 T (q.repr f j • q j) = _
  rw [map_smul, HilbertBasis.repr_apply_apply, whiteNoiseSpectralChar_def]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(fbmKernel_memLp_slice hH0 hH1 T t).coeFn_toLp] with τ hτ
  rw [hτ, RCLike.inner_apply, conj_trivial]

/-- Covariance factorization $S^H = K^H (K^H)^\top$:
$\sum_{k=0}^\infty K_{ik}^H K_{jk}^H = S_{ij}^H$. -/
theorem hasSum_fbmCovSpectralChar_eq_kernel_mul_transpose {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i j : ℕ) :
    HasSum (fun k ↦ fbmKernelSpectralChar q H i k * fbmKernelSpectralChar q H j k)
      (fbmCovSpectralChar q H i j) := by
  have h := q.hasSum_inner_mul_inner
    ((fbmKernelCLM T H hH0 hH1).adjoint (q i)) ((fbmKernelCLM T H hH0 hH1).adjoint (q j))
  rw [inner_fbmKernelCLM_adjoint_eq_fbmCovSpectralChar q H hH0 hH1 i j] at h
  refine h.congr_fun fun k ↦ ?_
  rw [real_inner_comm (q k) ((fbmKernelCLM T H hH0 hH1).adjoint (q i)),
    inner_fbmKernelCLM_adjoint, inner_fbmKernelCLM_adjoint]

/-- Covariance of the fBm spectral coordinates:
$\mathrm{Cov}(\mathcal{B}_i^H, \mathcal{B}_j^H) = S_{ij}^H$. -/
theorem fbmSpectralCharL2_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i j : ℕ) :
    cov[fbmSpectralCharL2 hB T q H hH0 hH1 i, fbmSpectralCharL2 hB T q H hH0 hH1 j; P] =
      fbmCovSpectralChar q H i j := by
  rw [fbmSpectralCharL2_def, fbmSpectralCharL2_def, hB.covariance_wienerIntegralL2]
  exact inner_fbmKernelCLM_adjoint_eq_fbmCovSpectralChar q H hH0 hH1 i j

/-- Each fBm spectral coordinate $\mathcal{B}_i^H$ has a Gaussian law. -/
theorem fbmSpectralCharL2_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (i : ℕ) :
    HasGaussianLaw (fbmSpectralCharL2 hB T q H hH0 hH1 i) P := by
  rw [fbmSpectralCharL2_def]
  exact hB.hasGaussianLaw_wienerIntegralL2 T _

/-- Brownian motion specialization of Theorem 1 ($H = 1/2$, Section 3, L314):
$\mathcal{B} = P^{-1} \mathcal{V}$. -/
theorem thm_brownianSpectralChar_hasSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (i : ℕ) :
    HasSum (fun j ↦ basisFracIntLeftChar q 1 i j • whiteNoiseSpectralChar hB T q j)
      (fbmSpectralCharL2 hB T q (1 / 2) (by norm_num) (by norm_num) i) := by
  have h := thm_fbmSpectralChar_hasSum hB T q (1 / 2) (by norm_num) (by norm_num) i
  refine h.congr_fun fun j ↦ ?_
  rw [fbmKernelSpectralChar_half]

end Theorem1

/-! ### Section 3: Four-matrix spectral factorization of $K^H$ (`\label{eqSpFBMFiniteOper}`) -/

section FourMatrixFactorization

private lemma spectralChar_three_clm_comp {T : ℝ≥0} (hT : 0 < T)
    {β₁ α₂ β₃ α₄ : ℝ} (hβ₁ : 0 < β₁) (hα₂ : 0 ≤ α₂) (hβ₃ : 0 < β₃) (hα₄ : -1 / 2 < α₄)
    (i j : ℕ) :
    let b := scaledLegendreBasis T hT
    let v₁ := (mulPower_scaledLegendre_memLp' hT hα₄ j).toLp
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ α₄ * scaledLegendre (T : ℝ) j (t : ℝ))
    spectralChar b
        (fracIntLeftCLM T β₁ hβ₁ (mulPowerCLM T α₂ hα₂ (fracIntLeftCLM T β₃ hβ₃ v₁))) i =
      ∑' n, fracIntLeftSpectralChar (T : ℝ) β₁ i n *
        ∑' m, mulPowerSpectralChar (T : ℝ) α₂ n m *
          ∑' k, fracIntLeftSpectralChar (T : ℝ) β₃ m k *
            mulPowerSpectralChar (T : ℝ) α₄ k j := by
  intro b v₁
  have hv₁ : ∀ k, spectralChar b v₁ k = mulPowerSpectralChar (T : ℝ) α₄ k j := fun k ↦ by
    rw [spectralChar_apply]
    dsimp only [b, v₁]
    rw [scaledLegendreBasis_apply_toLp,
      inner_toLp_timeMeasure T (f := scaledLegendre (T : ℝ) k)
        (g := fun t : ℝ ↦ t ^ α₄ * scaledLegendre (T : ℝ) j t)
        (scaledLegendre_memLp T k) (mulPower_scaledLegendre_memLp' hT hα₄ j),
      mulPowerSpectralChar_def]
  rw [spectralChar_clm_eq_tsum b (fracIntLeftCLM T β₁ hβ₁)]
  refine tsum_congr fun n ↦ ?_
  rw [← fracIntLeftSpectralChar_eq_clmSpectralChar hT hβ₁,
    spectralChar_clm_eq_tsum b (mulPowerCLM T α₂ hα₂)]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [← mulPowerSpectralChar_eq_clmSpectralChar hT hα₂,
    spectralChar_clm_eq_tsum b (fracIntLeftCLM T β₃ hβ₃)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← fracIntLeftSpectralChar_eq_clmSpectralChar hT hβ₃, hv₁ k]

private lemma three_clm_comp_coeFn_ae {T : ℝ≥0} (hT : 0 < T)
    {β₁ α₂ β₃ α₄ : ℝ} (hβ₁ : 0 < β₁) (hα₂ : 0 ≤ α₂) (hβ₃ : 0 < β₃) (hα₄ : -1 / 2 < α₄)
    (j : ℕ) :
    let v₁ := (mulPower_scaledLegendre_memLp' hT hα₄ j).toLp
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ α₄ * scaledLegendre (T : ℝ) j (t : ℝ))
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T),
      fracIntLeftCLM T β₁ hβ₁ (mulPowerCLM T α₂ hα₂ (fracIntLeftCLM T β₃ hβ₃ v₁)) t =
        riemannLiouvilleIntegral β₁ 0
          (mulPowerOp α₂
            (riemannLiouvilleIntegral β₃ 0 (mulPowerOp α₄ (scaledLegendre (T : ℝ) j))))
          (t : ℝ) := by
  intro v₁
  set v₂ := fracIntLeftCLM T β₃ hβ₃ v₁
  set v₃ := mulPowerCLM T α₂ hα₂ v₂
  have hmp := measurePreserving_toNNReal_Ioo' T
  have hv₁_Ioo : (fun τ : ℝ ↦ v₁ τ.toNNReal) =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))]
      mulPowerOp α₄ (scaledLegendre (T : ℝ) j) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hmp.quasiMeasurePreserving.ae (mulPower_scaledLegendre_memLp' hT hα₄ j).coeFn_toLp] with
        τ hτ h1
    rw [h1, Real.coe_toNNReal τ hτ.1.le, mulPowerOp_apply]
  have hv₂_Ioo : (fun u : ℝ ↦ v₂ u.toNNReal) =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))]
      riemannLiouvilleIntegral β₃ 0 (mulPowerOp α₄ (scaledLegendre (T : ℝ) j)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hmp.quasiMeasurePreserving.ae (fracIntLeftCLM_coeFn_ae T hβ₃ v₁)] with u hu h2
    rw [h2, Real.coe_toNNReal u hu.1.le, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le) hv₁_Ioo]
      with τ hτ
    rw [hτ]
  have hv₃_Ioo : (fun u : ℝ ↦ v₃ u.toNNReal) =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))]
      mulPowerOp α₂
        (riemannLiouvilleIntegral β₃ 0 (mulPowerOp α₄ (scaledLegendre (T : ℝ) j))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hmp.quasiMeasurePreserving.ae (mulPowerCLM_coeFn_ae T hα₂ v₂), hv₂_Ioo] with u hu h3 h2
    rw [h3, Real.coe_toNNReal u hu.1.le, h2, mulPowerOp_apply]
  have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
    ae_timeMeasure_of_ae_Ioo'' (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [fracIntLeftCLM_coeFn_ae T hβ₁ v₃, hIoo_t] with t h4 ⟨_, htT⟩
  rw [h4, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT.le) hv₃_Ioo]
    with u hu
  rw [hu]

private lemma fbmKernelCLM_scaledLegendreBasis_coeFn_ae {T : ℝ≥0} (hT : 0 < T)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (j : ℕ) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T),
      fbmKernelCLM T H hH0 hH1 (scaledLegendreBasis T hT j) t =
        fbmKernelOp H (scaledLegendre (T : ℝ) j) (t : ℝ) := by
  have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
    ae_timeMeasure_of_ae_Ioo'' (ae_restrict_mem measurableSet_Ioo)
  rw [fbmKernelCLM_def]
  filter_upwards [hsIntegralCLM_coeFn_ae T (k := fun t τ ↦ fbmKernel H (t : ℝ) (τ : ℝ))
      (fbmKernel_memLp_prod hH0 hH1 T) (scaledLegendreBasis T hT j), hIoo_t] with t ht ⟨_, htT⟩
  rw [ht, fbmKernelOp_def]
  have h1 : ∫ τ, fbmKernel H (t : ℝ) (τ : ℝ) * scaledLegendreBasis T hT j τ ∂(timeMeasure T) =
      ∫ τ, fbmKernel H (t : ℝ) (τ : ℝ) * scaledLegendre (T : ℝ) j (τ : ℝ) ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [scaledLegendreBasis_apply_ae T hT j] with τ hτ; rw [hτ]
  rw [h1, integral_timeMeasure_eq_Ioo T
    (fun τ : ℝ ↦ fbmKernel H (t : ℝ) τ * scaledLegendre (T : ℝ) j τ)]
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ Ioo (0 : ℝ) (T : ℝ) := Ioo_subset_Ioo_right htT.le
  conv_rhs =>
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  by_cases hτt : τ < (t : ℝ)
  · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) (t : ℝ) from ⟨hτ.1, hτt⟩)]
  · rw [fbmKernel_of_le (not_lt.mp hτt), zero_mul,
      indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) (t : ℝ) from fun h ↦ hτt h.2)]

/-- **Four-matrix spectral factorization of $K^H$ for $0 < H < 1 / 2$**
(`\label{eqSpFBMFiniteOper}`, Section 3, L316–330):
$$K^H = a_H\,P^{-2H}\,A^{1/2 - H}\,P^{-(1/2 - H)}\,A^{H - 1/2}$$
relative to the Legendre orthonormal basis on $[0, T]$. -/
theorem fbmKernelSpectralChar_eq_four_matrix_lt_half {T : ℝ≥0} (hT : 0 < T)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (i j : ℕ) :
    fbmKernelSpectralChar (scaledLegendreBasis T hT) H i j =
      fbmConstA H *
        ∑' n, fracIntLeftSpectralChar (T : ℝ) (2 * H) i n *
          ∑' m, mulPowerSpectralChar (T : ℝ) (1 / 2 - H) n m *
            ∑' k, fracIntLeftSpectralChar (T : ℝ) (1 / 2 - H) m k *
              mulPowerSpectralChar (T : ℝ) (H - 1 / 2) k j := by
  have hH1' : H < 1 := by linarith
  set b := scaledLegendreBasis T hT
  set v₁ := (mulPower_scaledLegendre_memLp' hT (by linarith : -1 / 2 < H - 1 / 2) j).toLp
    (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2) * scaledLegendre (T : ℝ) j (t : ℝ))
  set v₄ := fracIntLeftCLM T (2 * H) (by linarith)
    (mulPowerCLM T (1 / 2 - H) (by linarith)
      (fracIntLeftCLM T (1 / 2 - H) (by linarith) v₁))
  have hop : fbmKernelCLM T H hH0 hH1' (b j) = fbmConstA H • v₄ := by
    refine Lp.ext ?_
    have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
      ae_timeMeasure_of_ae_Ioo'' (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [fbmKernelCLM_scaledLegendreBasis_coeFn_ae hT hH0 hH1' j,
      Lp.coeFn_smul (fbmConstA H) v₄,
      three_clm_comp_coeFn_ae hT (by linarith : 0 < 2 * H) (by linarith : 0 ≤ 1 / 2 - H)
        (by linarith : 0 < 1 / 2 - H) (by linarith : -1 / 2 < H - 1 / 2) j,
      hIoo_t] with t hK hsmul hv4 ⟨ht0, _⟩
    rw [hK, hsmul, Pi.smul_apply, smul_eq_mul, hv4]
    exact fbmKernelOp_eq_comp_of_lt_half hH0 hH1 ht0
      (continuous_scaledLegendre (T : ℝ) j).continuousOn
  rw [← clmSpectralChar_fbmKernelCLM b H hH0 hH1' i j, clmSpectralChar_def, hop,
    inner_smul_right, ← spectralChar_apply]
  rw [spectralChar_three_clm_comp hT (by linarith : 0 < 2 * H) (by linarith : 0 ≤ 1 / 2 - H)
    (by linarith : 0 < 1 / 2 - H) (by linarith : -1 / 2 < H - 1 / 2) i j]

/-- **Four-matrix spectral factorization of $K^H$ for $1 / 2 < H < 1$**
(`\label{eqSpFBMFiniteOper}`, Section 3, L316–330):
$$K^H = a_H\,P^{-1}\,A^{H - 1/2}\,P^{-(H - 1/2)}\,A^{1/2 - H}$$
relative to the Legendre orthonormal basis on $[0, T]$. -/
theorem fbmKernelSpectralChar_eq_four_matrix_gt_half {T : ℝ≥0} (hT : 0 < T)
    {H : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1) (i j : ℕ) :
    fbmKernelSpectralChar (scaledLegendreBasis T hT) H i j =
      fbmConstA H *
        ∑' n, fracIntLeftSpectralChar (T : ℝ) 1 i n *
          ∑' m, mulPowerSpectralChar (T : ℝ) (H - 1 / 2) n m *
            ∑' k, fracIntLeftSpectralChar (T : ℝ) (H - 1 / 2) m k *
              mulPowerSpectralChar (T : ℝ) (1 / 2 - H) k j := by
  have hH0' : 0 < H := by linarith
  set b := scaledLegendreBasis T hT
  set v₁ := (mulPower_scaledLegendre_memLp' hT (by linarith : -1 / 2 < 1 / 2 - H) j).toLp
    (fun t : ℝ≥0 ↦ (t : ℝ) ^ (1 / 2 - H) * scaledLegendre (T : ℝ) j (t : ℝ))
  set v₄ := fracIntLeftCLM T 1 zero_lt_one
    (mulPowerCLM T (H - 1 / 2) (by linarith)
      (fracIntLeftCLM T (H - 1 / 2) (by linarith) v₁))
  have hop : fbmKernelCLM T H hH0' hH1 (b j) = fbmConstA H • v₄ := by
    refine Lp.ext ?_
    have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
      ae_timeMeasure_of_ae_Ioo'' (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [fbmKernelCLM_scaledLegendreBasis_coeFn_ae hT hH0' hH1 j,
      Lp.coeFn_smul (fbmConstA H) v₄,
      three_clm_comp_coeFn_ae hT zero_lt_one (by linarith : 0 ≤ H - 1 / 2)
        (by linarith : 0 < H - 1 / 2) (by linarith : -1 / 2 < 1 / 2 - H) j,
      hIoo_t] with t hK hsmul hv4 ⟨ht0, _⟩
    rw [hK, hsmul, Pi.smul_apply, smul_eq_mul, hv4]
    exact fbmKernelOp_eq_comp_of_gt_half hH0 hH1 ht0
      (continuous_scaledLegendre (T : ℝ) j).continuousOn
  rw [← clmSpectralChar_fbmKernelCLM b H hH0' hH1 i j, clmSpectralChar_def, hop,
    inner_smul_right, ← spectralChar_apply]
  rw [spectralChar_three_clm_comp hT zero_lt_one (by linarith : 0 ≤ H - 1 / 2)
    (by linarith : 0 < H - 1 / 2) (by linarith : -1 / 2 < 1 / 2 - H) i j]

end FourMatrixFactorization

/-! ### Section 3: Liouville fractional Brownian motion (`\label{eqDefLFBMFinite}`,
`\label{eqSpLFBMFinite}`) -/

section LiouvilleFbm

/-- Finite-horizon Wiener-integral representation (`\label{eqDefLFBMFinite}`, Section 3, L337–340)
of Liouville fractional Brownian motion:
$\check B_H(t) = \int_0^t \check k_H(t, \tau)\,dB(\tau)$ in `Lp ℝ 2 P`. -/
def liouvilleWienerProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (t : ℝ≥0) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 T
    ((liouvilleKernel_memLp_slice hH0 T t).toLp
      (fun τ : ℝ≥0 ↦ liouvilleKernel H (t : ℝ) (τ : ℝ)))

/-- Definitional unfolding of `liouvilleWienerProcess`. -/
lemma liouvilleWienerProcess_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (t : ℝ≥0) :
    liouvilleWienerProcess hB T H hH0 t =
      hB.wienerIntegralL2 T
        ((liouvilleKernel_memLp_slice hH0 T t).toLp
          (fun τ : ℝ≥0 ↦ liouvilleKernel H (t : ℝ) (τ : ℝ))) := by
  rfl

/-- Zero expectation of Liouville fractional Brownian motion: $\mathbb{E}[\check B_H(t)] = 0$. -/
theorem liouvilleWienerProcess_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (H : ℝ) (hH0 : 0 < H) (t : ℝ≥0) :
    ∫ ω, liouvilleWienerProcess hB T H hH0 t ω ∂P = 0 := by
  rw [liouvilleWienerProcess_def]
  exact hB.integral_wienerIntegralL2_eq_zero T _

/-- Hilbert–Schmidt integral operator associated with `liouvilleKernel H` on
`Lp ℝ 2 (timeMeasure T)`. -/
def liouvilleKernelCLM (T : ℝ≥0) (H : ℝ) (hH0 : 0 < H) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  hsIntegralCLM T (k := fun t τ ↦ liouvilleKernel H (t : ℝ) (τ : ℝ))
    (liouvilleKernel_memLp_prod hH0 T)

/-- Definitional unfolding of `liouvilleKernelCLM`. -/
lemma liouvilleKernelCLM_def (T : ℝ≥0) (H : ℝ) (hH0 : 0 < H) :
    liouvilleKernelCLM T H hH0 =
      hsIntegralCLM T (k := fun t τ ↦ liouvilleKernel H (t : ℝ) (τ : ℝ))
        (liouvilleKernel_memLp_prod hH0 T) := by
  rfl

/-- The Liouville kernel operator coincides with the left-sided Riemann–Liouville fractional
integration operator $\mathcal{J}_{0+}^{H + 1/2}$ on `Lp ℝ 2 (timeMeasure T)` (Section 3, L342).
-/
theorem liouvilleKernelCLM_eq_fracIntLeftCLM (T : ℝ≥0) (H : ℝ) (hH0 : 0 < H) :
    liouvilleKernelCLM T H hH0 = fracIntLeftCLM T (H + 1 / 2) (by linarith) := by
  refine ContinuousLinearMap.ext fun φ ↦ Lp.ext ?_
  have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
    ae_timeMeasure_of_ae_Ioo'' (ae_restrict_mem measurableSet_Ioo)
  rw [liouvilleKernelCLM_def]
  filter_upwards [hsIntegralCLM_coeFn_ae T (k := fun t τ ↦ liouvilleKernel H (t : ℝ) (τ : ℝ))
      (liouvilleKernel_memLp_prod hH0 T) φ,
    fracIntLeftCLM_coeFn_ae T (by linarith : 0 < H + 1 / 2) φ, hIoo_t] with t h1 h2 ⟨_, htT⟩
  rw [h1, h2, integral_timeMeasure_toNNReal, riemannLiouvilleIntegral_def]
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ Ioo (0 : ℝ) (T : ℝ) := Ioo_subset_Ioo_right htT.le
  conv_rhs =>
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [Real.coe_toNNReal τ hτ.1.le]
  by_cases hτt : τ < (t : ℝ)
  · rw [liouvilleKernel_of_mem hτ.1 hτt,
      indicator_of_mem (show τ ∈ Ioo (0 : ℝ) (t : ℝ) from ⟨hτ.1, hτt⟩),
      smul_eq_mul, show H + 1 / 2 - 1 = H - 1 / 2 by ring]
  · rw [liouvilleKernel_of_not_mem (fun h ↦ hτt h.2), zero_mul,
      indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) (t : ℝ) from fun h ↦ hτt h.2)]

/-- The two-dimensional spectral characteristic $\check K^H$ of the Liouville kernel equals
$P^{-(H + 1/2)}$ for any orthonormal basis `q` (Section 3, L346). -/
theorem liouvilleKernelSpectralChar_eq_fracIntLeft {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H) (i j : ℕ) :
    liouvilleKernelSpectralChar q H i j = basisFracIntLeftChar q (H + 1 / 2) i j := by
  rw [liouvilleKernelSpectralChar_def,
    ← clmSpectralChar_eq_spectralChar2D_of_hs q (k := fun t τ ↦ liouvilleKernel H (t : ℝ) (τ : ℝ))
      (liouvilleKernel_memLp_prod hH0 T),
    ← liouvilleKernelCLM_def T H hH0, liouvilleKernelCLM_eq_fracIntLeftCLM,
    basisFracIntLeftChar_eq_clmSpectralChar q (by linarith)]

/-- Relative to the Legendre orthonormal basis, $\check K^H = P^{-(H + 1/2)}$. -/
theorem liouvilleKernelSpectralChar_scaledLegendreBasis {T : ℝ≥0} (hT : 0 < T)
    {H : ℝ} (hH0 : 0 < H) (i j : ℕ) :
    liouvilleKernelSpectralChar (scaledLegendreBasis T hT) H i j =
      fracIntLeftSpectralChar (T : ℝ) (H + 1 / 2) i j := by
  rw [liouvilleKernelSpectralChar_eq_fracIntLeft _ hH0, basisFracIntLeftChar_scaledLegendreBasis]

/-- $L^2(P)$ spectral characteristic of Liouville fractional Brownian motion:
$\check{\mathcal{B}}_i^H = \int_{\mathbb{T}} ((\mathcal{J}_{0+}^{H+1/2})^* q(i,\cdot))(\tau)\,
dB(\tau)$. -/
def liouvilleSpectralCharL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (i : ℕ) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 T ((liouvilleKernelCLM T H hH0).adjoint (q i))

/-- Definitional unfolding of `liouvilleSpectralCharL2`. -/
lemma liouvilleSpectralCharL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (i : ℕ) :
    liouvilleSpectralCharL2 hB T q H hH0 i =
      hB.wienerIntegralL2 T ((liouvilleKernelCLM T H hH0).adjoint (q i)) := by
  rfl

/-- **Spectral representation of Liouville fractional Brownian motion** (`\label{eqSpLFBMFinite}`,
`HasSum` form, Section 3, L342–346):
$\check{\mathcal{B}}_i^H = \sum_{j=0}^\infty \check K_{ij}^H\,\mathcal{V}_j$ in `Lp ℝ 2 P`. -/
theorem thm_liouvilleSpectralChar_hasSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (i : ℕ) :
    HasSum (fun j ↦ liouvilleKernelSpectralChar q H i j • whiteNoiseSpectralChar hB T q j)
      (liouvilleSpectralCharL2 hB T q H hH0 i) := by
  rw [liouvilleSpectralCharL2_def]
  have h := (q.hasSum_repr ((liouvilleKernelCLM T H hH0).adjoint (q i))).map
    (hB.wienerIntegralL2 T).toLinearMap (hB.wienerIntegralL2 T).continuous
  refine h.congr_fun fun j ↦ ?_
  symm
  change hB.wienerIntegralL2 T (q.repr ((liouvilleKernelCLM T H hH0).adjoint (q i)) j • q j) = _
  rw [map_smul, HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm, ← clmSpectralChar_def, liouvilleKernelCLM_def,
    clmSpectralChar_eq_spectralChar2D_of_hs, ← liouvilleKernelSpectralChar_def,
    whiteNoiseSpectralChar_def]

/-- **Spectral representation of Liouville fractional Brownian motion** (`\label{eqSpLFBMFinite}`,
`tsum` form, Section 3, L342–346):
$\check{\mathcal{B}}_i^H = \sum_{j=0}^\infty \check K_{ij}^H\,\mathcal{V}_j$ in `Lp ℝ 2 P`. -/
theorem thm_liouvilleSpectralChar_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (H : ℝ) (hH0 : 0 < H) (i : ℕ) :
    liouvilleSpectralCharL2 hB T q H hH0 i =
      ∑' j, liouvilleKernelSpectralChar q H i j • whiteNoiseSpectralChar hB T q j :=
  (thm_liouvilleSpectralChar_hasSum hB T q H hH0 i).tsum_eq.symm

end LiouvilleFbm

/-! ### Intended-domain non-vacuity check -/

section NonVacuity

/-- **Intended-domain non-vacuity check**: on a genuine continuous Brownian probability space
`(ℝ≥0 → ℝ, P, B)` with horizon $T = 1$ and the orthonormal Legendre basis
`scaledLegendreBasis 1 zero_lt_one`, Theorem 1 (`\label{thmSpFBMFinite}`), the covariance
identities, and the four-matrix spectral factorization (`\label{eqSpFBMFiniteOper}`) hold jointly
at $H = 1/4$ ($H < 1/2$), $H = 1/2$, and $H = 3/4$ ($H > 1/2$). -/
theorem nonvacuity_spectral_fbm :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (hB : IsBrownianReal B P),
      let q := scaledLegendreBasis (1 : ℝ≥0) zero_lt_one
      let hBp := hB.toIsPreBrownianReal
      -- Sub-diffusive regime H = 1 / 4
      IsGaussianProcess
        (fun t ω ↦ fbmWienerProcess hBp 1 (1 / 4) (by norm_num) (by norm_num) t ω) P ∧
      (∀ i, HasSum
        (fun j ↦ fbmKernelSpectralChar q (1 / 4) i j • whiteNoiseSpectralChar hBp 1 q j)
        (fbmSpectralCharL2 hBp 1 q (1 / 4) (by norm_num) (by norm_num) i)) ∧
      (∀ i j,
        fbmKernelSpectralChar q (1 / 4) i j =
          fbmConstA (1 / 4) *
            ∑' n, fracIntLeftSpectralChar 1 (2 * (1 / 4)) i n *
              ∑' m, mulPowerSpectralChar 1 (1 / 2 - 1 / 4) n m *
                ∑' k, fracIntLeftSpectralChar 1 (1 / 2 - 1 / 4) m k *
                  mulPowerSpectralChar 1 (1 / 4 - 1 / 2) k j) ∧
      -- Super-diffusive regime H = 3 / 4
      IsGaussianProcess
        (fun t ω ↦ fbmWienerProcess hBp 1 (3 / 4) (by norm_num) (by norm_num) t ω) P ∧
      (∀ i, HasSum
        (fun j ↦ fbmKernelSpectralChar q (3 / 4) i j • whiteNoiseSpectralChar hBp 1 q j)
        (fbmSpectralCharL2 hBp 1 q (3 / 4) (by norm_num) (by norm_num) i)) ∧
      (∀ i j,
        fbmKernelSpectralChar q (3 / 4) i j =
          fbmConstA (3 / 4) *
            ∑' n, fracIntLeftSpectralChar 1 1 i n *
              ∑' m, mulPowerSpectralChar 1 (3 / 4 - 1 / 2) n m *
                ∑' k, fracIntLeftSpectralChar 1 (3 / 4 - 1 / 2) m k *
                  mulPowerSpectralChar 1 (1 / 2 - 3 / 4) k j) ∧
      -- Brownian specialization H = 1 / 2
      (∀ i, HasSum
        (fun j ↦ fracIntLeftSpectralChar 1 1 i j • whiteNoiseSpectralChar hBp 1 q j)
        (fbmSpectralCharL2 hBp 1 q (1 / 2) (by norm_num) (by norm_num) i)) := by
  obtain ⟨P, hP, B, hB_fbm, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hB : IsBrownianReal B P := isBrownianReal_iff_isFractionalBrownianMotion_half.mpr hB_fbm
  refine ⟨P, hP, B, hB, ?_⟩
  dsimp only
  refine ⟨fbmWienerProcess_isGaussianProcess _ _ _ _ _,
    fun i ↦ thm_fbmSpectralChar_hasSum _ _ _ _ _ _ i,
    fun i j ↦ fbmKernelSpectralChar_eq_four_matrix_lt_half zero_lt_one
      (by norm_num) (by norm_num) i j,
    fbmWienerProcess_isGaussianProcess _ _ _ _ _,
    fun i ↦ thm_fbmSpectralChar_hasSum _ _ _ _ _ _ i,
    fun i j ↦ fbmKernelSpectralChar_eq_four_matrix_gt_half zero_lt_one
      (by norm_num) (by norm_num) i j,
    fun i ↦ ?_⟩
  have h := thm_brownianSpectralChar_hasSum hB.toIsPreBrownianReal 1
    (scaledLegendreBasis (1 : ℝ≥0) zero_lt_one) i
  refine h.congr_fun fun j ↦ ?_
  rw [basisFracIntLeftChar_scaledLegendreBasis]
  rfl

end NonVacuity

end Papers.arxiv_2412_12207
