module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "A Vector Bernstein
   Inequality for Self-Normalized Martingales", arXiv:2412.20949 (v1, 2024-12-30),
   https://arxiv.org/abs/2412.20949v2. Original paper copyright (c) 2024 Ingvar Ziemann, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2412_20949.Defs
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Sub-Gaussian PAC-Bayesian Self-Normalized Martingale Bounds

This file formalizes the conditional sub-Gaussian exponential supermartingale, Gaussian
quadratic-form and Kullback-Leibler divergence identities, the PAC-Bayesian derivation of the
Abbasi-Yadkori et al. self-normalized martingale inequality, and the repaired unregularized remark
bound together with a concrete counterexample under standard Lean axioms for arXiv:2412.20949v2.

## Main declarations

* `Papers.arxiv_2412_20949.IsCondSubGaussian`,
  `Papers.arxiv_2412_20949.isCondSubGaussian_def`,
  `Papers.arxiv_2412_20949.isCondSubGaussian_iff`: conditional $\sigma^2$-sub-Gaussianity of a
  martingale difference sequence.
* `Papers.arxiv_2412_20949.ae_eq_zero_of_isCondSubGaussian_zero`,
  `Papers.arxiv_2412_20949.stoppedValue_martingaleSum_ae_eq_zero_of_isCondSubGaussian_zero`:
  degenerate $0$-sub-Gaussian noise vanishes almost surely.
* `Papers.arxiv_2412_20949.supermartingale_exp_martingaleSum_sub_subGaussian`,
  `Papers.arxiv_2412_20949.integral_exp_martingaleSum_sub_subGaussian_le_one`,
  `Papers.arxiv_2412_20949.integral_exp_stoppedValue_subGaussian_le_one`,
  `Papers.arxiv_2412_20949.integral_exp_stoppedValue_subGaussian_le_one_of_ae_ne_top`:
  supermartingale property and fixed-time and stopped moment generating function bounds without
  boundedness assumptions on the covariates $X_k$.
* `Papers.arxiv_2412_20949.integrable_selfNormQuadForm_multivariateGaussian`,
  `Papers.arxiv_2412_20949.integral_selfNormQuadForm_multivariateGaussian_reg`,
  `Papers.arxiv_2412_20949.toReal_klDiv_multivariateGaussian_selfNorm`: closed-form Gaussian
  posterior expectation of the self-normalized quadratic form and Gaussian Kullback-Leibler
  divergence identity.
* `Papers.arxiv_2412_20949.pacBayes_subGaussian_selfNormalized_stopped_event`,
  `Papers.arxiv_2412_20949.pacBayes_subGaussian_selfNormalized_event`,
  `Papers.arxiv_2412_20949.subGaussian_selfNormalized_stopped_bound`,
  `Papers.arxiv_2412_20949.subGaussian_selfNormalized_bound`,
  `Papers.arxiv_2412_20949.abbasi_yadkori_selfNormalized_bound`,
  `Papers.arxiv_2412_20949.abbasi_yadkori_selfNormalized_bound_of_ae_ne_top`: general
  $(\Sigma_\rho, \Sigma_\pi)$ Gaussian PAC-Bayesian inequality, unit-scale self-normalized bound,
  and rescaled Abbasi-Yadkori et al. stopped self-normalized inequality.
* `Papers.arxiv_2412_20949.unregularized_subGaussian_selfNormalized_bound`,
  `Papers.arxiv_2412_20949.exists_counterexample_unregularized_remark`: repaired unregularized
  PAC-Bayesian deviation bound retaining $\mathrm{tr}(\Gamma V_T^{-1})$ and a concrete
  standing-assumption-compliant counterexample to the unadjusted inequality.

## Source correspondence

* Conditional sub-Gaussian definition and stopped self-normalized inequality: Section 1, lines
  12–15.
* Fixed-time exponential MGF bound, Gaussian quadratic-form integral, Gaussian KL identity, and
  PAC-Bayesian sub-Gaussian deviation bounds: Section 2.1, lines 115–153.
* Unregularized PAC-Bayesian remark: Section 2.1, Remark, lines 156–161.

## Formalization Notes

In Section 2.1, Remark (arXiv:2412.20949v2, lines 156–161), applying the Gaussian PAC-Bayesian
bound directly to the unregularized completion of the square
`\eqref{eq:the_self_normalized_process}` with posterior $\rho = \mathsf{N}(V_T^{-1} S_T, V_T^{-1})$
and prior $\pi = \mathsf{N}(0, \Gamma^{-1})$ produces the trace term
$\mathrm{tr}(\Sigma_\pi^{-1} \Sigma_\rho + V_T \Sigma_\rho - I) = \mathrm{tr}(\Gamma V_T^{-1})$
rather than $0$. Omitting $\mathrm{tr}(\Gamma V_T^{-1})$ makes the stated inequality fail for
large $\Gamma \succ 0$, as witnessed on a non-degenerate centered unit-sub-Gaussian martingale
difference process in `exists_counterexample_unregularized_remark`; the sharp bound including
$\mathrm{tr}(\Gamma V_T^{-1})$ is proved in `unregularized_subGaussian_selfNormalized_bound`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set TauCeti.Probability
open scoped MatrixOrder RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2412_20949

/-! ### Conditional sub-Gaussian processes and exponential supermartingales -/

section CondSubGaussian

/-- Conditional $\sigma^2$-sub-Gaussianity of a real-valued process $W$ with respect to a
filtration $\mathcal{F}$ and measure $\mu$: for every $k \ge 1$, $W_k$ is $\mathcal{F}_k$-strongly
measurable, $\exp(r W_k)$ is $\mu$-integrable for every $r \in \mathbb{R}$, and
$\mathbb{E}[\exp(r W_k) \mid \mathcal{F}_{k-1}] \le \exp(r^2 \sigma^2 / 2)$ almost surely. -/
def IsCondSubGaussian {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) (σ : ℝ) : Prop :=
  (∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) ∧
  (∀ k ≥ 1, ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * W k ω)) μ) ∧
  (∀ k ≥ 1, ∀ r : ℝ,
    μ[fun ω ↦ Real.exp (r * W k ω) | ℱ (k - 1)] ≤ᵐ[μ]
      fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))

lemma isCondSubGaussian_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (W : ℕ → Ω → ℝ) (σ : ℝ) :
    IsCondSubGaussian ℱ μ W σ =
      ((∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) ∧
      (∀ k ≥ 1, ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * W k ω)) μ) ∧
      (∀ k ≥ 1, ∀ r : ℝ,
        μ[fun ω ↦ Real.exp (r * W k ω) | ℱ (k - 1)] ≤ᵐ[μ]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))) := by rfl

@[simp, grind =]
lemma isCondSubGaussian_iff {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {W : ℕ → Ω → ℝ} {σ : ℝ} :
    IsCondSubGaussian ℱ μ W σ ↔
      (∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) ∧
      (∀ k ≥ 1, ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * W k ω)) μ) ∧
      (∀ k ≥ 1, ∀ r : ℝ,
        μ[fun ω ↦ Real.exp (r * W k ω) | ℱ (k - 1)] ≤ᵐ[μ]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2)) := by rfl

/-- Rescaling a conditionally $\sigma^2$-sub-Gaussian process by $\sigma \ne 0$ yields a
conditionally $1$-sub-Gaussian process. -/
theorem IsCondSubGaussian.div_const {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {W : ℕ → Ω → ℝ} {σ : ℝ}
    (hW : IsCondSubGaussian ℱ μ W σ) (hσ : σ ≠ 0) :
    IsCondSubGaussian ℱ μ (fun k ω ↦ W k ω / σ) 1 := by
  refine ⟨fun k hk ↦ (continuous_id.div_const σ).comp_stronglyMeasurable (hW.1 k hk),
    fun k hk r ↦ ?_, fun k hk r ↦ ?_⟩
  · have heq : (fun ω ↦ Real.exp (r * (W k ω / σ))) = fun ω ↦ Real.exp ((r / σ) * W k ω) := by
      ext ω; ring_nf
    rw [heq]
    exact hW.2.1 k hk (r / σ)
  · have heq : (fun ω ↦ Real.exp (r * (W k ω / σ))) = fun ω ↦ Real.exp ((r / σ) * W k ω) := by
      ext ω; ring_nf
    have hpow : (r / σ) ^ 2 * σ ^ 2 / 2 = r ^ 2 * 1 ^ 2 / 2 := by field_simp
    rw [heq, ← hpow]
    exact hW.2.2 k hk (r / σ)

private lemma measure_ge_eq_zero_of_exp_integral_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hint : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * f ω)) μ)
    (hbd : ∀ r : ℝ, ∫ ω, Real.exp (r * f ω) ∂μ ≤ 1) {η : ℝ} (hη : 0 < η) :
    μ {ω | η ≤ f ω} = 0 := by
  let A : Set Ω := {ω | η ≤ f ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  suffices hreal : μ.real A = 0 from (measureReal_eq_zero_iff (μ := μ) (s := A)).mp hreal
  by_contra hne
  have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  let r : ℝ := 1 / (η * μ.real A)
  have hr : 0 < r := by positivity
  have hle1 : Real.exp (r * η) * μ.real A ≤ ∫ ω in A, Real.exp (r * f ω) ∂μ := by
    have hconst : ∫ _ in A, Real.exp (r * η) ∂μ = Real.exp (r * η) * μ.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
      (hint r).integrableOn hA fun ω hω ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hr.le)
  have hle2 : ∫ ω in A, Real.exp (r * f ω) ∂μ ≤ ∫ ω, Real.exp (r * f ω) ∂μ :=
    setIntegral_le_integral (hint r) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hexp_lb : 1 + r * η ≤ Real.exp (r * η) := by linarith [Real.add_one_le_exp (r * η)]
  have hmul_lb : (1 + r * η) * μ.real A ≤ Real.exp (r * η) * μ.real A :=
    mul_le_mul_of_nonneg_right hexp_lb hpos.le
  have hrη : r * η * μ.real A = 1 := by
    dsimp [r]; field_simp [hη.ne', hpos.ne']
  linarith [hbd r]

/-- If $W$ is conditionally $0$-sub-Gaussian on a probability space, then $W_k = 0$ almost surely
for every $k \ge 1$. -/
theorem ae_eq_zero_of_isCondSubGaussian_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ}
    (hW : IsCondSubGaussian ℱ μ W 0) :
    ∀ k ≥ 1, W k =ᵐ[μ] 0 := by
  intro k hk
  have hW_meas : Measurable (W k) := ((hW.1 k hk).mono (ℱ.le k)).measurable
  have hmgf : ∀ r : ℝ, ∫ ω, Real.exp (r * W k ω) ∂μ ≤ 1 := fun r ↦ by
    rw [← integral_condExp (ℱ.le (k - 1))]
    have hle := integral_mono_ae (μ := μ) integrable_condExp (integrable_const _) (hW.2.2 k hk r)
    simpa using hle
  have hpos_null : ∀ n : ℕ, μ {ω | (1 / ((n : ℝ) + 1)) ≤ W k ω} = 0 := fun n ↦
    measure_ge_eq_zero_of_exp_integral_le_one hW_meas (hW.2.1 k hk) hmgf (by positivity)
  have hneg_null : ∀ n : ℕ, μ {ω | (1 / ((n : ℝ) + 1)) ≤ -W k ω} = 0 := fun n ↦ by
    refine measure_ge_eq_zero_of_exp_integral_le_one hW_meas.neg (fun r ↦ ?_) (fun r ↦ ?_)
      (by positivity)
    · simpa [mul_neg, neg_mul] using hW.2.1 k hk (-r)
    · simpa [mul_neg, neg_mul] using hmgf (-r)
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω | ¬W k ω = 0} ⊆
      (⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ W k ω}) ∪
        (⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ -W k ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · right
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
      exact ⟨n, hn.le⟩
    · left
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt
      exact ⟨n, hn.le⟩
  exact measure_mono_null hsub
    (measure_union_null (measure_iUnion_null hpos_null) (measure_iUnion_null hneg_null))

/-- If $W$ is conditionally $0$-sub-Gaussian on a probability space, the stopped martingale sum
$S_\tau$ vanishes almost surely for any random time $\tau$. -/
theorem stoppedValue_martingaleSum_ae_eq_zero_of_isCondSubGaussian_zero {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {W : ℕ → Ω → ℝ} (τ : Ω → WithTop ℕ)
    (hW : IsCondSubGaussian ℱ μ W 0) :
    stoppedValue (martingaleSum X W) τ =ᵐ[μ] 0 := by
  have hW0 : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k → W k ω = 0 := by
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · exact (ae_eq_zero_of_isCondSubGaussian_zero hW k hk).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  filter_upwards [hW0] with ω hω
  simp only [stoppedValue, martingaleSum_def, Pi.zero_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [hω k (Finset.mem_Icc.mp hk).1, zero_smul]

/-- Single-step lintegral bound for an $\mathcal{F}$-measurable nonnegative weight multiplied by a
conditionally sub-Gaussian exponential factor with constant rate $r$. -/
private lemma lintegral_mul_exp_const_le {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ} {σ r : ℝ} (hZ : Measurable Z)
    (hint : Integrable (fun ω ↦ Real.exp (r * Z ω)) μ)
    (hcond : μ[fun ω ↦ Real.exp (r * Z ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))
    {G : Ω → ℝ≥0∞} (hG : Measurable[m] G) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2)) ∂μ ≤ ∫⁻ ω, G ω ∂μ := by
  let h : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2))
  have hh_meas : Measurable h := by fun_prop
  have hset : ∀ {A : Set Ω}, MeasurableSet[m] A → ∫⁻ ω in A, h ω ∂μ ≤ μ A := by
    intro A hA
    have hf_int : Integrable (fun ω ↦ Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2)) μ := by
      have heq : (fun ω ↦ Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2)) =
          fun ω ↦ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * Real.exp (r * Z ω) := by
        ext ω; rw [← Real.exp_add]; ring_nf
      rw [heq]
      exact hint.const_mul _
    have hset_int : ∫ ω in A, Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2) ∂μ ≤ μ.real A := by
      have heq : (fun ω ↦ Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2)) =
          fun ω ↦ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * Real.exp (r * Z ω) := by
        ext ω; rw [← Real.exp_add]; ring_nf
      have hcondA : ∫ ω in A, Real.exp (r * Z ω) ∂μ ≤
          Real.exp (r ^ 2 * σ ^ 2 / 2) * μ.real A := by
        rw [← setIntegral_condExp hm hint hA]
        calc ∫ ω in A, μ[fun ω' ↦ Real.exp (r * Z ω') | m] ω ∂μ
            ≤ ∫ _ in A, Real.exp (r ^ 2 * σ ^ 2 / 2) ∂μ :=
              setIntegral_mono_ae_restrict integrable_condExp.integrableOn
                (integrableOn_const (hs := measure_ne_top μ A)) (ae_restrict_of_ae hcond)
          _ = Real.exp (r ^ 2 * σ ^ 2 / 2) * μ.real A := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [heq, integral_const_mul]
      calc Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * ∫ ω in A, Real.exp (r * Z ω) ∂μ
          ≤ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * (Real.exp (r ^ 2 * σ ^ 2 / 2) * μ.real A) :=
            mul_le_mul_of_nonneg_left hcondA (Real.exp_pos _).le
        _ = μ.real A := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact (ENNReal.ofReal_le_ofReal hset_int).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ A))
  have hsimple : ∀ s : @SimpleFunc Ω m ℝ≥0∞, ∫⁻ ω, s ω * h ω ∂μ ≤ ∫⁻ ω, s ω ∂μ := by
    intro s
    refine @SimpleFunc.induction Ω ℝ≥0∞ m _ (fun t ↦ ∫⁻ ω, t ω * h ω ∂μ ≤ ∫⁻ ω, t ω ∂μ)
      (fun c A hA ↦ ?_) (fun s₁ s₂ _ ih₁ ih₂ ↦ ?_) s
    · have hlhs : (fun ω ↦
          (@SimpleFunc.piecewise Ω ℝ≥0∞ m A hA (@SimpleFunc.const Ω ℝ≥0∞ m c)
            (@SimpleFunc.const Ω ℝ≥0∞ m 0)) ω * h ω) = A.indicator (fun ω ↦ c * h ω) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]
      have hrhs : (⇑(@SimpleFunc.piecewise Ω ℝ≥0∞ m A hA (@SimpleFunc.const Ω ℝ≥0∞ m c)
          (@SimpleFunc.const Ω ℝ≥0∞ m 0))) = A.indicator (fun _ ↦ c) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]
      rw [hlhs, hrhs, lintegral_indicator (hm A hA), lintegral_const_mul _ hh_meas,
        lintegral_indicator (hm A hA), setLIntegral_const]
      exact mul_le_mul_of_nonneg_left (hset hA) zero_le
    · have hadd : (fun ω ↦ (s₁ + s₂) ω * h ω) = fun ω ↦ s₁ ω * h ω + s₂ ω * h ω := by
        ext ω; simp [add_mul]
      have hs₁_meas : Measurable (fun ω ↦ s₁ ω * h ω) :=
        ((@SimpleFunc.measurable Ω ℝ≥0∞ m _ s₁).mono hm le_rfl).mul hh_meas
      have hrhs_add : (fun ω ↦ (s₁ + s₂) ω) = fun ω ↦ s₁ ω + s₂ ω := rfl
      rw [hadd, lintegral_add_left hs₁_meas, hrhs_add,
        lintegral_add_left ((@SimpleFunc.measurable Ω ℝ≥0∞ m _ s₁).mono hm le_rfl)]
      exact add_le_add ih₁ ih₂
  let approx : ℕ → @SimpleFunc Ω m ℝ≥0∞ := @SimpleFunc.eapprox Ω m G
  have hmono_approx : Monotone approx := @SimpleFunc.monotone_eapprox Ω m G
  have hiSup_G : ∀ ω, (⨆ n, approx n ω) = G ω := @SimpleFunc.iSup_eapprox_apply Ω m G hG
  have hiSup_mul : ∀ ω, (⨆ n, approx n ω * h ω) = G ω * h ω := fun ω ↦ by
    rw [← ENNReal.iSup_mul, hiSup_G]
  have hmeas_approx : ∀ n, Measurable (approx n) := fun n ↦
    (@SimpleFunc.measurable Ω ℝ≥0∞ m _ (approx n)).mono hm le_rfl
  calc ∫⁻ ω, G ω * h ω ∂μ
      = ∫⁻ ω, (⨆ n, approx n ω * h ω) ∂μ := by simp_rw [hiSup_mul]
    _ = ⨆ n, ∫⁻ ω, approx n ω * h ω ∂μ :=
        lintegral_iSup (fun n ↦ (hmeas_approx n).mul hh_meas)
          (fun i j hij ω ↦ mul_le_mul_of_nonneg_right (hmono_approx hij ω) zero_le)
    _ ≤ ⨆ n, ∫⁻ ω, approx n ω ∂μ := iSup_mono fun n ↦ hsimple (approx n)
    _ = ∫⁻ ω, (⨆ n, approx n ω) ∂μ :=
        (lintegral_iSup hmeas_approx hmono_approx).symm
    _ = ∫⁻ ω, G ω ∂μ := by simp_rw [hiSup_G]

/-- Single-step lintegral bound for an arbitrary $\mathcal{F}$-measurable rate $Y$ (with no
boundedness assumption on $Y$) via dyadic-grid approximation and Fatou's lemma. -/
private lemma lintegral_mul_exp_measurable_le {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z Y : Ω → ℝ} {σ : ℝ} (hZ : Measurable Z)
    (hY : Measurable[m] Y)
    (hint : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * Z ω)) μ)
    (hcond : ∀ r : ℝ, μ[fun ω ↦ Real.exp (r * Z ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))
    {g : Ω → ℝ} (hg_meas : Measurable[m] g) (hg_nonneg : ∀ ω, 0 ≤ g ω) :
    ∫⁻ ω, ENNReal.ofReal (g ω * Real.exp (Y ω * Z ω - (Y ω) ^ 2 * σ ^ 2 / 2)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
  let idx : ℕ → Ω → ℤ := fun n ω ↦ ⌊(2 : ℝ) ^ n * Y ω⌋
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ (idx n ω : ℝ) / (2 : ℝ) ^ n
  let Fn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (g ω * Real.exp (Yn n ω * Z ω - (Yn n ω) ^ 2 * σ ^ 2 / 2))
  let A : ℕ → ℤ → Set Ω := fun n k ↦ {ω | idx n ω = k}
  have hA_m : ∀ n k, MeasurableSet[m] (A n k) := fun n k ↦ by
    have hA_eq : A n k = (fun ω ↦ (2 : ℝ) ^ n * Y ω) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext ω
      simp [A, idx, Int.floor_eq_iff]
    rw [hA_eq]
    exact (measurable_const.mul hY) measurableSet_Ico
  have hA_m0 : ∀ n k, MeasurableSet (A n k) := fun n k ↦ hm _ (hA_m n k)
  have hYn_meas : ∀ n, Measurable (Yn n) := fun n ↦ by
    classical
    intro S _
    have hpre : Yn n ⁻¹' S =
        ⋃ k : ℤ, if ((k : ℝ) / (2 : ℝ) ^ n) ∈ S then A n k else ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hω
        refine ⟨idx n ω, ?_⟩
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hω).elim]
        rfl
      · rintro ⟨k, hk⟩
        split_ifs at hk with hmem
        · simp only [A, Set.mem_ofPred_eq] at hk
          simpa [Yn, hk] using hmem
        · exact hk.elim
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ ?_
    split_ifs
    · exact hA_m0 n k
    · exact MeasurableSet.empty
  have hFn_meas : ∀ n, Measurable (Fn n) := fun n ↦ by
    have hg0 : Measurable g := hg_meas.mono hm le_rfl
    have hY0 : Measurable (Yn n) := hYn_meas n
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hstep_n : ∀ n, ∫⁻ ω, Fn n ω ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := fun n ↦ by
    have hA_disj : Pairwise (Function.onFun Disjoint (A n)) := fun i j hij ↦
      Set.disjoint_left.mpr fun ω hωi hωj ↦ by
        simp only [A, Set.mem_ofPred_eq] at hωi hωj
        exact hij (hωi.symm.trans hωj)
    have hA_univ : (⋃ k : ℤ, A n k) = Set.univ := by
      ext ω; simp [A]
    have hG_m : Measurable[m] (fun ω ↦ ENNReal.ofReal (g ω)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hk_bound : ∀ k : ℤ, ∫⁻ ω in A n k, Fn n ω ∂μ ≤
        ∫⁻ ω in A n k, ENNReal.ofReal (g ω) ∂μ := fun k ↦ by
      let r : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      let Gk : Ω → ℝ≥0∞ := (A n k).indicator fun ω ↦ ENNReal.ofReal (g ω)
      have hGk_m : Measurable[m] Gk := hG_m.indicator (hA_m n k)
      have hcongr_lhs : ∫⁻ ω in A n k, Fn n ω ∂μ =
          ∫⁻ ω, Gk ω * ENNReal.ofReal (Real.exp (r * Z ω - r ^ 2 * σ ^ 2 / 2)) ∂μ := by
        rw [← lintegral_indicator (hA_m0 n k)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ A n k
        · have hYω : Yn n ω = r := by
            simp only [A, Set.mem_ofPred_eq] at hω
            simp only [Yn, r, hω]
          simp only [Set.indicator_of_mem hω, Gk, Fn, hYω]
          rw [ENNReal.ofReal_mul (hg_nonneg ω)]
        · simp [hω, Gk]
      have hcongr_rhs : ∫⁻ ω, Gk ω ∂μ = ∫⁻ ω in A n k, ENNReal.ofReal (g ω) ∂μ :=
        lintegral_indicator (hA_m0 n k) _
      rw [hcongr_lhs, ← hcongr_rhs]
      exact lintegral_mul_exp_const_le hm hZ (hint r) (hcond r) hGk_m
    calc ∫⁻ ω, Fn n ω ∂μ
        = ∫⁻ ω in ⋃ k : ℤ, A n k, Fn n ω ∂μ := by rw [hA_univ, Measure.restrict_univ]
      _ = ∑' k : ℤ, ∫⁻ ω in A n k, Fn n ω ∂μ := lintegral_iUnion (hA_m0 n) hA_disj _
      _ ≤ ∑' k : ℤ, ∫⁻ ω in A n k, ENNReal.ofReal (g ω) ∂μ := tsum_le_tsum hk_bound
      _ = ∫⁻ ω in ⋃ k : ℤ, A n k, ENNReal.ofReal (g ω) ∂μ :=
          (lintegral_iUnion (hA_m0 n) hA_disj _).symm
      _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by rw [hA_univ, Measure.restrict_univ]
  have htendsto_Y : ∀ ω, Tendsto (fun n ↦ Yn n ω) atTop (nhds (Y ω)) := fun ω ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl_le : (idx n ω : ℝ) ≤ (2 : ℝ) ^ n * Y ω := Int.floor_le _
    have hlt_fl : (2 : ℝ) ^ n * Y ω < (idx n ω : ℝ) + 1 := Int.lt_floor_add_one _
    have hYn_le : Yn n ω ≤ Y ω := (div_le_iff₀ hpow_pos).mpr (by linarith)
    have hY_lt : Y ω - Yn n ω < (2⁻¹ : ℝ) ^ n := by
      rw [inv_pow, ← one_div]
      have h1 : Y ω - Yn n ω = ((2 : ℝ) ^ n * Y ω - (idx n ω : ℝ)) / (2 : ℝ) ^ n := by
        dsimp [Yn]; field_simp [hpow_pos.ne']
      rw [h1, div_lt_div_iff_of_pos_right hpow_pos]
      linarith
    have hmono_pow : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hYn_le), neg_sub]
    exact hY_lt.trans (hmono_pow.trans_lt hN)
  have hliminf : ∀ ω, liminf (fun n ↦ Fn n ω) atTop =
      ENNReal.ofReal (g ω * Real.exp (Y ω * Z ω - (Y ω) ^ 2 * σ ^ 2 / 2)) := fun ω ↦ by
    have hcont : Continuous (fun y : ℝ ↦
        ENNReal.ofReal (g ω * Real.exp (y * Z ω - y ^ 2 * σ ^ 2 / 2))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (hcont.tendsto (Y ω) |>.comp (htendsto_Y ω)).liminf_eq
  calc ∫⁻ ω, ENNReal.ofReal (g ω * Real.exp (Y ω * Z ω - (Y ω) ^ 2 * σ ^ 2 / 2)) ∂μ
      = ∫⁻ ω, liminf (fun n ↦ Fn n ω) atTop ∂μ := by simp_rw [hliminf]
    _ ≤ liminf (fun n ↦ ∫⁻ ω, Fn n ω ∂μ) atTop :=
        lintegral_liminf_le hFn_meas
    _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ :=
        liminf_le_of_frequently_le' (Eventually.of_forall hstep_n).frequently

private noncomputable def subGaussianExpProcess {Ω : Type*} {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ) (σ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (⟪lam, martingaleSum X W t ω⟫ - σ ^ 2 / 2 * mahalanobisSq (designCov X t ω) lam)

private lemma stronglyAdapted_subGaussianExpProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) (σ : ℝ) (lam : EuclideanSpace ℝ (Fin d)) :
    StronglyAdapted ℱ (subGaussianExpProcess X W σ lam) := by
  intro t
  have hS : StronglyMeasurable[ℱ t] (fun ω ↦ ⟪lam, martingaleSum X W t ω⟫) :=
    (continuous_const.inner continuous_id).comp_stronglyMeasurable
      (stronglyAdapted_martingaleSum hX hW t)
  have hV : StronglyMeasurable[ℱ t] (fun ω ↦ mahalanobisSq (designCov X t ω) lam) := by
    simp_rw [mahalanobisSq_designCov]
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hXk := (hX k hk.1).mono (ℱ.mono (by omega : k - 1 ≤ t))
    exact (((continuous_const.inner continuous_id).pow 2).comp_stronglyMeasurable hXk)
  exact Real.continuous_exp.comp_stronglyMeasurable (hS.sub (hV.const_mul (σ ^ 2 / 2)))

private lemma subGaussianExpProcess_succ {Ω : Type*} {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ) (σ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    subGaussianExpProcess X W σ lam (t + 1) ω =
      subGaussianExpProcess X W σ lam t ω *
        Real.exp (⟪lam, X (t + 1) ω⟫ * W (t + 1) ω - ⟪lam, X (t + 1) ω⟫ ^ 2 * σ ^ 2 / 2) := by
  simp only [subGaussianExpProcess, martingaleSum_succ, inner_add_right, real_inner_smul_right,
    designCov_succ, mahalanobisSq_add_left, mahalanobisSq_vecOuter, ← Real.exp_add]
  ring_nf

private lemma setLIntegral_subGaussianExpProcess_succ_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {σ : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ t] s) :
    ∫⁻ ω in s, ENNReal.ofReal (subGaussianExpProcess X W σ lam (t + 1) ω) ∂μ ≤
      ∫⁻ ω in s, ENNReal.ofReal (subGaussianExpProcess X W σ lam t ω) ∂μ := by
  let g : Ω → ℝ := s.indicator (subGaussianExpProcess X W σ lam t)
  have hg_meas : Measurable[ℱ t] g :=
    ((stronglyAdapted_subGaussianExpProcess hX hW.1 σ lam t).measurable).indicator hs
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
  have hY_meas : Measurable[ℱ t] (fun ω ↦ ⟪lam, X (t + 1) ω⟫) :=
    ((continuous_const.inner continuous_id).comp_stronglyMeasurable
      (hX (t + 1) (Nat.le_add_left 1 t))).measurable
  have hZ_meas : Measurable (W (t + 1)) :=
    ((hW.1 (t + 1) (Nat.le_add_left 1 t)).mono (ℱ.le (t + 1))).measurable
  have hstep := lintegral_mul_exp_measurable_le (ℱ.le t) hZ_meas hY_meas
    (hW.2.1 (t + 1) (Nat.le_add_left 1 t)) (hW.2.2 (t + 1) (Nat.le_add_left 1 t))
    hg_meas hg_nonneg
  have lhs_eq : ∫⁻ ω in s, ENNReal.ofReal (subGaussianExpProcess X W σ lam (t + 1) ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (g ω *
        Real.exp (⟪lam, X (t + 1) ω⟫ * W (t + 1) ω -
          ⟪lam, X (t + 1) ω⟫ ^ 2 * σ ^ 2 / 2)) ∂μ := by
    rw [← lintegral_indicator (ℱ.le t s hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s
    · simp [g, hω, subGaussianExpProcess_succ]
    · simp [g, hω]
  have rhs_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ =
      ∫⁻ ω in s, ENNReal.ofReal (subGaussianExpProcess X W σ lam t ω) ∂μ := by
    rw [← lintegral_indicator (ℱ.le t s hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s <;> simp [g, hω]
  rwa [lhs_eq, ← rhs_eq]

/-- Integrability of the sub-Gaussian exponential martingale factor
$\exp(\langle \lambda, S_t\rangle - \frac{\sigma^2}{2}\|\lambda\|_{V_t}^2)$ at any deterministic
time $t$, requiring no boundedness on $X_k$. -/
theorem integrable_exp_martingaleSum_sub_subGaussian {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {σ : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ Real.exp (⟪lam, martingaleSum X W t ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (designCov X t ω) lam)) μ := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (subGaussianExpProcess X W σ lam t ω) ∂μ ≤ 1 := by
    induction t with
    | zero =>
      simp [subGaussianExpProcess]
    | succ t ih =>
      have h := setLIntegral_subGaussianExpProcess_succ_le hX hW lam t
        (@MeasurableSet.univ Ω (ℱ t))
      simp only [Measure.restrict_univ] at h
      exact h.trans ih
  refine ⟨((stronglyAdapted_subGaussianExpProcess hX hW.1 σ lam t).mono (ℱ.le t))
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact lt_of_le_of_lt hlint ENNReal.one_lt_top

/-- Under conditional $\sigma^2$-sub-Gaussianity of $W_k$ and $\mathcal{F}_{k-1}$-measurability of
$X_k$, the exponential process
$M_t = \exp(\langle \lambda, S_t\rangle - \frac{\sigma^2}{2}\|\lambda\|_{V_t}^2)$ is a
supermartingale with respect to $\mathcal{F}$ and $\mu$. -/
theorem supermartingale_exp_martingaleSum_sub_subGaussian {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {σ : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ)
    (lam : EuclideanSpace ℝ (Fin d)) :
    Supermartingale (fun t ω ↦ Real.exp (⟪lam, martingaleSum X W t ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (designCov X t ω) lam)) ℱ μ := by
  have hadp := stronglyAdapted_subGaussianExpProcess hX hW.1 σ lam
  have hint := integrable_exp_martingaleSum_sub_subGaussian hX hW lam
  refine supermartingale_of_setIntegral_succ_le hadp hint fun t s hs ↦ ?_
  have hle := setLIntegral_subGaussianExpProcess_succ_le hX hW lam t hs
  dsimp only [subGaussianExpProcess] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal (hint (t + 1)).integrableOn
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal (hint t).integrableOn
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp hle

/-- Fixed-time sub-Gaussian exponential MGF bound
$\mathbb{E}[\exp(\langle \lambda, S_t\rangle - \frac{\sigma^2}{2}\|\lambda\|_{V_t}^2)] \le 1$. -/
theorem integral_exp_martingaleSum_sub_subGaussian_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {σ : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, Real.exp (⟪lam, martingaleSum X W t ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (designCov X t ω) lam) ∂μ ≤ 1 := by
  have hsm := supermartingale_exp_martingaleSum_sub_subGaussian hX hW lam
  have hmono := (hsm.neg).expected_stoppedValue_mono (isStoppingTime_const ℱ 0)
    (isStoppingTime_const ℱ t) (fun _ ↦ by simp) (N := t) (fun _ ↦ le_rfl)
  simp only [stoppedValue_const, Pi.neg_apply, integral_neg, neg_le_neg_iff] at hmono
  refine hmono.trans ?_
  simp

/-- Stopped exponential MGF bound for an almost-surely finite `WithTop ℕ`-valued stopping time
$\tau$: $\exp(\langle \lambda, S_\tau\rangle - \frac{\sigma^2}{2}\|\lambda\|_{V_\tau}^2)$ is
integrable and has expectation at most $1$. -/
theorem integral_exp_stoppedValue_subGaussian_le_one_of_ae_ne_top {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {σ : ℝ}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : IsCondSubGaussian ℱ μ W σ) (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (lam : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (stoppedValue (designCov X) τ ω) lam)) μ ∧
    ∫ ω, Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (stoppedValue (designCov X) τ ω) lam) ∂μ ≤ 1 := by
  let M := subGaussianExpProcess X W σ lam
  have hsm : Supermartingale M ℱ μ := supermartingale_exp_martingaleSum_sub_subGaussian hX hW lam
  let τT : ℕ → Ω → WithTop ℕ := fun T ω ↦ min (τ ω) (T : WithTop ℕ)
  have hτT : ∀ T, IsStoppingTime ℱ (τT T) := fun T ↦ hτ.min (isStoppingTime_const ℱ T)
  have hT_int : ∀ T, Integrable (stoppedValue M (τT T)) μ := fun T ↦ by
    have h := (hsm.neg).integrable_stoppedValue (hτT T) (N := T) (fun _ ↦ min_le_right _ _)
    simpa using h.neg
  have hT_le : ∀ T, ∫⁻ ω, ENNReal.ofReal (stoppedValue M (τT T) ω) ∂μ ≤ 1 := fun T ↦ by
    have hmono := (hsm.neg).expected_stoppedValue_mono (isStoppingTime_const ℱ 0) (hτT T)
      (fun _ ↦ zero_le) (N := T) (fun _ ↦ min_le_right _ _)
    simp only [stoppedValue_const, stoppedValue_neg, Pi.neg_apply, integral_neg,
      neg_le_neg_iff] at hmono
    have hM0 : ∫ ω, M 0 ω ∂μ = 1 := by simp [M, subGaussianExpProcess]
    rw [← ofReal_integral_eq_lintegral_ofReal (hT_int T)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact (ENNReal.ofReal_le_ofReal (hmono.trans_eq hM0)).trans_eq ENNReal.ofReal_one
  have hT_meas : ∀ T, Measurable (fun ω ↦ ENNReal.ofReal (stoppedValue M (τT T) ω)) := fun T ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_stoppedValue hsm.stronglyAdapted.isStronglyProgressive_of_discrete (hτT T)).mono
        (hτT T).measurableSpace_le le_rfl))
  have hliminf_ae : (fun ω ↦ ENNReal.ofReal (stoppedValue M τ ω)) =ᵐ[μ]
      fun ω ↦ liminf (fun T ↦ ENNReal.ofReal (stoppedValue M (τT T) ω)) atTop := by
    filter_upwards [hτ_fin] with ω hω
    cases hτω : τ ω with
    | top => exact (hω hτω).elim
    | coe n =>
      symm
      refine (tendsto_atTop_of_eventually_const (i₀ := n) fun T hT ↦ ?_).liminf_eq
      have hmin : τT T ω = (n : WithTop ℕ) := by simp [τT, hτω, hT]
      simp [stoppedValue, hmin, hτω]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (stoppedValue M τ ω) ∂μ ≤ 1 :=
    calc ∫⁻ ω, ENNReal.ofReal (stoppedValue M τ ω) ∂μ
        = ∫⁻ ω, liminf (fun T ↦ ENNReal.ofReal (stoppedValue M (τT T) ω)) atTop ∂μ :=
          lintegral_congr_ae hliminf_ae
      _ ≤ liminf (fun T ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue M (τT T) ω) ∂μ) atTop :=
          lintegral_liminf_le hT_meas
      _ ≤ 1 := liminf_le_of_frequently_le' (Eventually.of_forall hT_le).frequently
  have hMτ_meas : StronglyMeasurable (stoppedValue M τ) :=
    ((measurable_stoppedValue hsm.stronglyAdapted.isStronglyProgressive_of_discrete hτ).mono
      hτ.measurableSpace_le le_rfl).stronglyMeasurable
  have hMτ_int : Integrable (stoppedValue M τ) μ :=
    ⟨hMτ_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
        (lt_of_le_of_lt hlint_le ENNReal.one_lt_top)⟩
  have hMτ_le : ∫ ω, stoppedValue M τ ω ∂μ ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hMτ_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hlint_le
    exact (ENNReal.ofReal_le_one).mp hlint_le
  exact ⟨hMτ_int, hMτ_le⟩

/-- Stopped exponential MGF bound for any finite stopping time $\tau : \Omega \to \mathbb{N}$:
$\exp(\langle \lambda, S_\tau\rangle - \frac{\sigma^2}{2}\|\lambda\|_{V_\tau}^2)$ is integrable and
has expectation at most $1$. -/
theorem integral_exp_stoppedValue_subGaussian_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {σ : ℝ}
    {τ : Ω → ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : IsCondSubGaussian ℱ μ W σ) (hτ : IsStoppingTime ℱ (fun ω ↦ τ ω))
    (lam : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Real.exp (⟪lam, martingaleSum X W (τ ω) ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (designCov X (τ ω) ω) lam)) μ ∧
    ∫ ω, Real.exp (⟪lam, martingaleSum X W (τ ω) ω⟫ -
      σ ^ 2 / 2 * mahalanobisSq (designCov X (τ ω) ω) lam) ∂μ ≤ 1 :=
  integral_exp_stoppedValue_subGaussian_le_one_of_ae_ne_top hX hW hτ
    (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) lam

end CondSubGaussian

/-! ### Gaussian quadratic-form expectation and Kullback-Leibler divergence identities -/

section GaussianIdentities

/-- Under any multivariate Gaussian measure on $\mathbb{R}^d$, the self-normalized quadratic process
$\lambda \mapsto \langle \lambda, s\rangle - \frac{1}{2}\|\lambda\|_{V_T}^2$ is integrable. -/
theorem integrable_selfNormQuadForm_multivariateGaussian {d : ℕ}
    (s m : EuclideanSpace ℝ (Fin d)) (V_T S_ρ : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (selfNormQuadForm s V_T) (multivariateGaussian m S_ρ) := by
  have hmem : MemLp id 2 (multivariateGaussian m S_ρ) := IsGaussian.memLp_two_id
  have hlin : Integrable (fun lam ↦ ⟪lam, s⟫) (multivariateGaussian m S_ρ) :=
    (hmem.integrable one_le_two).inner_const s
  have hquad : Integrable (fun lam ↦ mahalanobisSq V_T lam) (multivariateGaussian m S_ρ) := by
    simpa [mahalanobisSq_def] using
      integrable_inner_toEuclideanLin_sub_of_memLp_two hmem V_T 0
  have heq : selfNormQuadForm s V_T = fun lam ↦ ⟪lam, s⟫ - 2⁻¹ * mahalanobisSq V_T lam := by
    ext lam; exact selfNormQuadForm_def s V_T lam
  rw [heq]
  exact hlin.sub (hquad.const_mul _)

/-- Gaussian expectation of the self-normalized quadratic form under
$\rho = \mathsf{N}((V_T + \Gamma)^{-1} s, \Sigma_\rho)$ for symmetric $V_T, \Gamma$ with
$V_T + \Gamma \succ 0$ and $\Sigma_\rho \succ 0$. -/
theorem integral_selfNormQuadForm_multivariateGaussian_of_posDef_add {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d)) {V_T Γ S_ρ : Matrix (Fin d) (Fin d) ℝ}
    (hVT : V_T.IsSymm) (hΓ : Γ.IsSymm) (hVΓ : (V_T + Γ).PosDef) (hSρ : S_ρ.PosDef) :
    ∫ lam, selfNormQuadForm s V_T lam ∂multivariateGaussian ((V_T + Γ)⁻¹.toEuclideanLin s) S_ρ =
      2⁻¹ * (mahalanobisSq (V_T + Γ)⁻¹ s - (V_T * S_ρ).trace +
        mahalanobisSq ((V_T + Γ)⁻¹ * Γ * (V_T + Γ)⁻¹) s) := by
  let m : EuclideanSpace ℝ (Fin d) := (V_T + Γ)⁻¹.toEuclideanLin s
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian m S_ρ
  have hmem : MemLp id 2 ρ := IsGaussian.memLp_two_id
  have hreg : ∀ lam, selfNormQuadForm s V_T lam =
      2⁻¹ * (mahalanobisSq (V_T + Γ)⁻¹ s -
        ⟪lam - m, (V_T + Γ).toEuclideanLin (lam - m)⟫ +
        ⟪lam - 0, Γ.toEuclideanLin (lam - 0)⟫) := fun lam ↦ by
    rw [selfNormQuadForm_eq_reg s hVT hΓ hVΓ lam, mahalanobisSq_def (V_T + Γ),
      mahalanobisSq_def Γ, sub_zero]
  have hint1 : Integrable (fun lam ↦ ⟪lam - m, (V_T + Γ).toEuclideanLin (lam - m)⟫) ρ :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hmem (V_T + Γ) m
  have hint2 : Integrable (fun lam ↦ ⟪lam - 0, Γ.toEuclideanLin (lam - 0)⟫) ρ :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hmem Γ 0
  have hquad1 : ∫ lam, ⟪lam - m, (V_T + Γ).toEuclideanLin (lam - m)⟫ ∂ρ =
      ((V_T + Γ) * S_ρ).trace := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add hmem hVΓ.isHermitian m,
      integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hSρ.posSemidef,
      sub_self, map_zero, inner_zero_right, add_zero]
  have hVΓ_inv_symm : (V_T + Γ)⁻¹.IsSymm := isHermitian_iff_isSymm.mp hVΓ.inv.isHermitian
  have hquad2 : ∫ lam, ⟪lam - 0, Γ.toEuclideanLin (lam - 0)⟫ ∂ρ =
      (Γ * S_ρ).trace + mahalanobisSq ((V_T + Γ)⁻¹ * Γ * (V_T + Γ)⁻¹) s := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add hmem
      (isHermitian_iff_isSymm.mpr hΓ) 0,
      integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hSρ.posSemidef,
      sub_zero, ← mahalanobisSq_def, mahalanobisSq_toEuclideanLin_symm hVΓ_inv_symm Γ s]
  have htr : ((V_T + Γ) * S_ρ).trace = (V_T * S_ρ).trace + (Γ * S_ρ).trace := by
    rw [Matrix.add_mul, Matrix.trace_add]
  change ∫ lam, selfNormQuadForm s V_T lam ∂ρ = _
  simp_rw [hreg]
  rw [integral_const_mul,
    integral_add (f := fun lam ↦ mahalanobisSq (V_T + Γ)⁻¹ s -
      ⟪lam - m, (V_T + Γ).toEuclideanLin (lam - m)⟫) ((integrable_const _).sub hint1) hint2,
    integral_sub (f := fun _ ↦ mahalanobisSq (V_T + Γ)⁻¹ s) (integrable_const _) hint1,
    integral_const, probReal_univ, one_smul, hquad1, hquad2, htr]
  ring

/-- Regularized Gaussian quadratic-form expectation identity: for $V_T \succeq 0$,
$\Gamma \succ 0$, and $\Sigma_\rho \succ 0$, under
$\rho = \mathsf{N}((V_T + \Gamma)^{-1} s, \Sigma_\rho)$,
$\int Z(\lambda)\,\mathrm{d}\rho(\lambda) = \frac{1}{2}(\|s\|_{(V_T + \Gamma)^{-1}}^2 -
\mathrm{tr}(V_T \Sigma_\rho) + \|s\|_{(V_T + \Gamma)^{-1} \Gamma (V_T + \Gamma)^{-1}}^2)$. -/
theorem integral_selfNormQuadForm_multivariateGaussian_reg {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d)) {V_T Γ S_ρ : Matrix (Fin d) (Fin d) ℝ}
    (hVT : V_T.PosSemidef) (hΓ : Γ.PosDef) (hSρ : S_ρ.PosDef) :
    ∫ lam, selfNormQuadForm s V_T lam ∂multivariateGaussian ((V_T + Γ)⁻¹.toEuclideanLin s) S_ρ =
      2⁻¹ * (mahalanobisSq (V_T + Γ)⁻¹ s - (V_T * S_ρ).trace +
        mahalanobisSq ((V_T + Γ)⁻¹ * Γ * (V_T + Γ)⁻¹) s) :=
  integral_selfNormQuadForm_multivariateGaussian_of_posDef_add s
    (isHermitian_iff_isSymm.mp hVT.isHermitian) (isHermitian_iff_isSymm.mp hΓ.isHermitian)
    (add_comm Γ V_T ▸ hΓ.add_posSemidef hVT) hSρ

/-- Closed-form Kullback-Leibler divergence between the posterior
$\rho = \mathsf{N}((V_T + \Gamma)^{-1} s, \Sigma_\rho)$ and the centered prior
$\pi = \mathsf{N}(0, \Sigma_\pi)$. -/
theorem toReal_klDiv_multivariateGaussian_selfNorm {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    {V_T Γ S_ρ S_π : Matrix (Fin d) (Fin d) ℝ}
    (hVΓ : (V_T + Γ).PosDef) (hSρ : S_ρ.PosDef) (hSπ : S_π.PosDef) :
    (klDiv (multivariateGaussian ((V_T + Γ)⁻¹.toEuclideanLin s) S_ρ)
        (multivariateGaussian 0 S_π)).toReal =
      2⁻¹ * ((S_π⁻¹ * S_ρ - 1).trace +
        mahalanobisSq ((V_T + Γ)⁻¹ * S_π⁻¹ * (V_T + Γ)⁻¹) s +
        Real.log (S_π.det / S_ρ.det)) := by
  let m : EuclideanSpace ℝ (Fin d) := (V_T + Γ)⁻¹.toEuclideanLin s
  have hVΓ_inv_symm : (V_T + Γ)⁻¹.IsSymm := isHermitian_iff_isSymm.mp hVΓ.inv.isHermitian
  have hquad : ⟪0 - m, S_π⁻¹.toEuclideanLin (0 - m)⟫ =
      mahalanobisSq ((V_T + Γ)⁻¹ * S_π⁻¹ * (V_T + Γ)⁻¹) s := by
    rw [zero_sub, ← mahalanobisSq_def, mahalanobisSq_neg,
      mahalanobisSq_toEuclideanLin_symm hVΓ_inv_symm S_π⁻¹ s]
  have htr : (S_π⁻¹ * S_ρ - 1).trace = (S_π⁻¹ * S_ρ).trace - (Fintype.card (Fin d) : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one]
  rw [toReal_klDiv_multivariateGaussian m 0 hSρ hSπ, hquad, htr]
  ring

end GaussianIdentities

/-! ### PAC-Bayesian sub-Gaussian deviation inequalities -/

section SubGaussianPacBayes

private lemma measurable_uncurry_selfNormQuadForm_stopped {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) (hτ : IsStoppingTime ℱ τ) :
    Measurable (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      selfNormQuadForm (stoppedValue (martingaleSum X W) τ ω)
        (stoppedValue (designCov X) τ ω) lam) := by
  have hS : Measurable (stoppedValue (martingaleSum X W) τ) :=
    (stronglyMeasurable_stoppedValue_martingaleSum hX hW hτ).measurable
  have hV : Measurable (stoppedValue (designCov X) τ) :=
    (measurable_stoppedValue_designCov hX hτ).mono hτ.measurableSpace_le le_rfl
  have hlin : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ⟪p.1, stoppedValue (martingaleSum X W) τ p.2⟫) :=
    continuous_inner.measurable.comp (measurable_fst.prodMk (hS.comp measurable_snd))
  have hquad : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      mahalanobisSq (stoppedValue (designCov X) τ p.2) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        mahalanobisSq (stoppedValue (designCov X) τ p.2) p.1) =
        fun p ↦ ∑ i : Fin d, p.1.ofLp i *
          ∑ j : Fin d, stoppedValue (designCov X) τ p.2 i j * p.1.ofLp j := by
      ext p
      simp only [mahalanobisSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hi : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ p.1.ofLp i) :=
      (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst)
    refine hi.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    have hj : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ p.1.ofLp j) :=
      (measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst)
    have hVij : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        stoppedValue (designCov X) τ p.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hV.comp measurable_snd))
    exact hVij.mul hj
  have hfn : (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      selfNormQuadForm (stoppedValue (martingaleSum X W) τ ω)
        (stoppedValue (designCov X) τ ω) lam) =
      fun p ↦ ⟪p.1, stoppedValue (martingaleSum X W) τ p.2⟫ -
        2⁻¹ * mahalanobisSq (stoppedValue (designCov X) τ p.2) p.1 := by
    ext p; exact selfNormQuadForm_def _ _ p.1
  rw [hfn]
  exact hlin.sub (measurable_const.mul hquad)

private lemma inv_inv_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A⁻¹⁻¹ = A :=
  Matrix.inv_eq_right_inv (A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA.isUnit))

private lemma det_inv_div_det_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A⁻¹).det / (B⁻¹).det = B.det / A.det := by
  have hAdet : 0 < A.det := det_pos_of_posDef hA
  have hBdet : 0 < B.det := det_pos_of_posDef hB
  rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
  field_simp [hAdet.ne', hBdet.ne']
  rw [Ring.inverse_mul_cancel A.det hAdet.ne'.isUnit,
    Ring.inverse_mul_cancel B.det hBdet.ne'.isUnit]

private lemma stoppedValue_coe {Ω β : Type*} (u : ℕ → Ω → β) (τ : Ω → ℕ) :
    stoppedValue u (fun ω ↦ (τ ω : WithTop ℕ)) = fun ω ↦ u (τ ω) ω := rfl

/-- General $(\Sigma_\rho, \Sigma_\pi)$ Gaussian PAC-Bayesian self-normalized deviation event at an
almost-surely finite stopping time $\tau : \Omega \to \mathrm{WithTop}\,\mathbb{N}$: on a measurable
event $E$ of probability at least $1 - e^{-u}$, the inequality holds simultaneously for every
data-dependent positive definite matrix $\Sigma_\rho \succ 0$. -/
theorem pacBayes_subGaussian_selfNormalized_event_of_ae_ne_top {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} {Γ S_π : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hΓ : Γ.PosDef) (hSπ : S_π.PosDef) (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ {S_ρ : Matrix (Fin d) (Fin d) ℝ}, S_ρ.PosDef →
        mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) +
          mahalanobisSq ((stoppedValue (designCov X) τ ω + Γ)⁻¹ * Γ *
            (stoppedValue (designCov X) τ ω + Γ)⁻¹) (stoppedValue (martingaleSum X W) τ ω) -
          mahalanobisSq ((stoppedValue (designCov X) τ ω + Γ)⁻¹ * S_π⁻¹ *
            (stoppedValue (designCov X) τ ω + Γ)⁻¹) (stoppedValue (martingaleSum X W) τ ω) ≤
          (S_π⁻¹ * S_ρ + stoppedValue (designCov X) τ ω * S_ρ - 1).trace +
            Real.log (S_π.det / S_ρ.det) + 2 * u := by
  let Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun lam ω ↦
    selfNormQuadForm (stoppedValue (martingaleSum X W) τ ω)
      (stoppedValue (designCov X) τ ω) lam
  have hZ_meas := measurable_uncurry_selfNormQuadForm_stopped hX hW.1 hτ
  have hmgf : ∀ lam ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      Integrable (fun ω ↦ Real.exp (Z lam ω)) μ ∧ ∫ ω, Real.exp (Z lam ω) ∂μ ≤ 1 := by
    intro lam _
    have heq : (fun ω ↦ Real.exp (Z lam ω)) = fun ω ↦
        Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
          1 ^ 2 / 2 * mahalanobisSq (stoppedValue (designCov X) τ ω) lam) := by
      ext ω
      dsimp [Z]
      rw [selfNormQuadForm_def]
      ring_nf
    rw [heq]
    exact integral_exp_stoppedValue_subGaussian_le_one_of_ae_ne_top hX hW hτ hτ_fin lam
  let π := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S_π
  obtain ⟨E, hE_meas, hE_prob, hE⟩ :=
    pacBayes_deviation_event μ MeasurableSet.univ hZ_meas hmgf π (by simp) hu
  refine ⟨E, hE_meas, hE_prob, fun ω hω {S_ρ} hSρ ↦ ?_⟩
  let Vω := stoppedValue (designCov X) τ ω
  let Sω := stoppedValue (martingaleSum X W) τ ω
  have hVω_psd : Vω.PosSemidef := posSemidef_designCov X (τ ω).untopA ω
  have hVΓ : (Vω + Γ).PosDef := add_comm Γ Vω ▸ hΓ.add_posSemidef hVω_psd
  let ρ := multivariateGaussian ((Vω + Γ)⁻¹.toEuclideanLin Sω) S_ρ
  have hkl : klDiv ρ π ≠ ⊤ := klDiv_multivariateGaussian_ne_top hSρ hSπ
  have hint : Integrable (fun lam ↦ Z lam ω) ρ :=
    integrable_selfNormQuadForm_multivariateGaussian Sω _ Vω S_ρ
  have hbound := (hE ω hω ρ hkl hint).2
  dsimp [Z, ρ, π] at hbound
  rw [integral_selfNormQuadForm_multivariateGaussian_reg Sω hVω_psd hΓ hSρ,
    toReal_klDiv_multivariateGaussian_selfNorm Sω hVΓ hSρ hSπ] at hbound
  have htr : (S_π⁻¹ * S_ρ - 1).trace + (Vω * S_ρ).trace =
      (S_π⁻¹ * S_ρ + Vω * S_ρ - 1).trace := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
    ring
  linarith

/-- General $(\Sigma_\rho, \Sigma_\pi)$ Gaussian PAC-Bayesian self-normalized deviation event at a
finite stopping time $\tau : \Omega \to \mathbb{N}$. -/
theorem pacBayes_subGaussian_selfNormalized_stopped_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → ℕ} {Γ S_π : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hτ : IsStoppingTime ℱ (fun ω ↦ τ ω))
    (hΓ : Γ.PosDef) (hSπ : S_π.PosDef) (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ {S_ρ : Matrix (Fin d) (Fin d) ℝ}, S_ρ.PosDef →
        mahalanobisSq (designCov X (τ ω) ω + Γ)⁻¹ (martingaleSum X W (τ ω) ω) +
          mahalanobisSq ((designCov X (τ ω) ω + Γ)⁻¹ * Γ * (designCov X (τ ω) ω + Γ)⁻¹)
            (martingaleSum X W (τ ω) ω) -
          mahalanobisSq ((designCov X (τ ω) ω + Γ)⁻¹ * S_π⁻¹ * (designCov X (τ ω) ω + Γ)⁻¹)
            (martingaleSum X W (τ ω) ω) ≤
          (S_π⁻¹ * S_ρ + designCov X (τ ω) ω * S_ρ - 1).trace +
            Real.log (S_π.det / S_ρ.det) + 2 * u := by
  simpa only [stoppedValue_coe] using
    pacBayes_subGaussian_selfNormalized_event_of_ae_ne_top hX hW hτ
      (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) hΓ hSπ hu

/-- General $(\Sigma_\rho, \Sigma_\pi)$ Gaussian PAC-Bayesian self-normalized deviation event at a
deterministic horizon $T \in \mathbb{N}$. -/
theorem pacBayes_subGaussian_selfNormalized_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (T : ℕ) {Γ S_π : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hΓ : Γ.PosDef) (hSπ : S_π.PosDef) (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ {S_ρ : Matrix (Fin d) (Fin d) ℝ}, S_ρ.PosDef →
        mahalanobisSq (designCov X T ω + Γ)⁻¹ (martingaleSum X W T ω) +
          mahalanobisSq ((designCov X T ω + Γ)⁻¹ * Γ * (designCov X T ω + Γ)⁻¹)
            (martingaleSum X W T ω) -
          mahalanobisSq ((designCov X T ω + Γ)⁻¹ * S_π⁻¹ * (designCov X T ω + Γ)⁻¹)
            (martingaleSum X W T ω) ≤
          (S_π⁻¹ * S_ρ + designCov X T ω * S_ρ - 1).trace +
            Real.log (S_π.det / S_ρ.det) + 2 * u := by
  simpa only [stoppedValue_const] using
    pacBayes_subGaussian_selfNormalized_event_of_ae_ne_top hX hW (isStoppingTime_const ℱ T)
      (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) hΓ hSπ hu

/-- Unit-scale sub-Gaussian self-normalized martingale tail bound at an almost-surely finite
stopping time $\tau : \Omega \to \mathrm{WithTop}\,\mathbb{N}$, obtained by choosing
$\Sigma_\pi = \Gamma^{-1}$ and $\Sigma_\rho = (V_\tau + \Gamma)^{-1}$. -/
theorem subGaussian_selfNormalized_stopped_bound_of_ae_ne_top {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (hΓ : Γ.PosDef) (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ μ.real {ω |
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        Real.log ((stoppedValue (designCov X) τ ω + Γ).det / Γ.det) + 2 * u} := by
  obtain ⟨E, _, hE_prob, hE⟩ :=
    pacBayes_subGaussian_selfNormalized_event_of_ae_ne_top hX hW hτ hτ_fin hΓ hΓ.inv hu
  refine hE_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  let Vω := stoppedValue (designCov X) τ ω
  have hVω_psd : Vω.PosSemidef := posSemidef_designCov X (τ ω).untopA ω
  have hVΓ : (Vω + Γ).PosDef := add_comm Γ Vω ▸ hΓ.add_posSemidef hVω_psd
  have hinst := hE ω hω hVΓ.inv
  rw [inv_inv_of_posDef hΓ, det_inv_div_det_inv hΓ hVΓ] at hinst
  have htr_zero : (Γ * (Vω + Γ)⁻¹ + Vω * (Vω + Γ)⁻¹ - 1).trace = 0 := by
    have hmul : Γ * (Vω + Γ)⁻¹ + Vω * (Vω + Γ)⁻¹ = 1 := by
      rw [← Matrix.add_mul, add_comm Γ Vω,
        (Vω + Γ).mul_nonsing_inv ((Vω + Γ).isUnit_iff_isUnit_det.mp hVΓ.isUnit)]
    rw [hmul, sub_self, Matrix.trace_zero]
  rw [htr_zero] at hinst
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Unit-scale sub-Gaussian self-normalized martingale tail bound at a finite stopping time
$\tau : \Omega \to \mathbb{N}$. -/
theorem subGaussian_selfNormalized_stopped_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hτ : IsStoppingTime ℱ (fun ω ↦ τ ω)) (hΓ : Γ.PosDef) (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ μ.real {ω |
      mahalanobisSq (designCov X (τ ω) ω + Γ)⁻¹ (martingaleSum X W (τ ω) ω) ≤
        Real.log ((designCov X (τ ω) ω + Γ).det / Γ.det) + 2 * u} := by
  simpa only [stoppedValue_coe] using
    subGaussian_selfNormalized_stopped_bound_of_ae_ne_top hX hW hτ
      (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) hΓ hu

/-- Unit-scale sub-Gaussian self-normalized martingale tail bound at a deterministic horizon
$T \in \mathbb{N}$. -/
theorem subGaussian_selfNormalized_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (T : ℕ) {Γ : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hΓ : Γ.PosDef) (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ μ.real {ω |
      mahalanobisSq (designCov X T ω + Γ)⁻¹ (martingaleSum X W T ω) ≤
        Real.log ((designCov X T ω + Γ).det / Γ.det) + 2 * u} :=
  subGaussian_selfNormalized_stopped_bound hX hW (isStoppingTime_const ℱ T) hΓ hu

/-- Abbasi-Yadkori et al. stopped self-normalized inequality for conditionally
$\sigma^2$-sub-Gaussian noise at an almost-surely finite stopping time
$\tau : \Omega \to \mathrm{WithTop}\,\mathbb{N}$: for $\sigma \ge 0$, $\delta \in (0, 1]$, and
$\Gamma \succ 0$, with probability at least $1 - \delta$,
$\|S_\tau\|_{(V_\tau + \Gamma)^{-1}}^2 \le \sigma^2 (\log(\det(V_\tau + \Gamma) / \det \Gamma) +
2 \log(1 / \delta))$. -/
theorem abbasi_yadkori_selfNormalized_bound_of_ae_ne_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {σ δ : ℝ}
    (hσ : 0 ≤ σ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΓ : Γ.PosDef)
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ)
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    1 - δ ≤ μ.real {ω |
      mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) ≤
        σ ^ 2 * (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / Γ.det) +
          2 * Real.log (1 / δ))} := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero := stoppedValue_martingaleSum_ae_eq_zero_of_isCondSubGaussian_zero X τ hW
    let E₀ : Set Ω := {ω | stoppedValue (martingaleSum X W) τ ω = 0}
    have hE₀_meas : MeasurableSet E₀ :=
      (stronglyMeasurable_stoppedValue_martingaleSum hX hW.1 hτ).measurable
        (measurableSet_singleton 0)
    have hE₀_compl : μ E₀ᶜ = 0 := ae_iff.mp hzero
    have hE₀_prob : μ.real E₀ = 1 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ) hE₀_meas
      rw [probReal_univ] at hsum
      have hc : μ.real E₀ᶜ = 0 := by simp [measureReal_def, hE₀_compl]
      linarith
    have hsub : E₀ ⊆ {ω |
        mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          0 ^ 2 * (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / Γ.det) +
            2 * Real.log (1 / δ))} := fun ω hω ↦ by
      simp [E₀] at hω
      simp [hω]
    exact (by linarith : 1 - δ ≤ 1).trans (hE₀_prob.symm.trans_le (measureReal_mono hsub))
  · let u : ℝ := Real.log (1 / δ)
    have hu : 0 ≤ u := Real.log_nonneg (one_le_one_div hδ₀ hδ₁)
    have hexp_u : Real.exp (-u) = δ := by
      dsimp [u]
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ₀]
    have hunit := subGaussian_selfNormalized_stopped_bound_of_ae_ne_top hX
      (hW.div_const hσ_pos.ne') hτ hτ_fin hΓ hu
    rw [hexp_u] at hunit
    refine hunit.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hS_scale : stoppedValue (martingaleSum X (fun k ω' ↦ W k ω' / σ)) τ ω =
        σ⁻¹ • stoppedValue (martingaleSum X W) τ ω := by
      simp only [stoppedValue, martingaleSum_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_eq_inv_mul, mul_smul]
    rw [hS_scale, mahalanobisSq_smul_right] at hω
    have hmul := mul_le_mul_of_nonneg_left hω (sq_nonneg σ)
    have hcancel : σ ^ 2 * ((σ⁻¹) ^ 2 * mahalanobisSq
        (stoppedValue (designCov X) τ ω + Γ)⁻¹ (stoppedValue (martingaleSum X W) τ ω)) =
        mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
          (stoppedValue (martingaleSum X W) τ ω) := by
      field_simp [hσ_pos.ne']
    rwa [hcancel] at hmul

/-- Abbasi-Yadkori et al. stopped self-normalized inequality for conditionally
$\sigma^2$-sub-Gaussian noise at a finite stopping time $\tau : \Omega \to \mathbb{N}$. -/
theorem abbasi_yadkori_selfNormalized_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {σ δ : ℝ}
    (hσ : 0 ≤ σ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΓ : Γ.PosDef)
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ τ ω)) :
    1 - δ ≤ μ.real {ω |
      mahalanobisSq (designCov X (τ ω) ω + Γ)⁻¹ (martingaleSum X W (τ ω) ω) ≤
        σ ^ 2 * (Real.log ((designCov X (τ ω) ω + Γ).det / Γ.det) +
          2 * Real.log (1 / δ))} := by
  simpa only [stoppedValue_coe] using
    abbasi_yadkori_selfNormalized_bound_of_ae_ne_top hσ hδ₀ hδ₁ hΓ hX hW hτ
      (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)

/-- Abbasi-Yadkori et al. self-normalized inequality at a deterministic horizon
$T \in \mathbb{N}$. -/
theorem abbasi_yadkori_selfNormalized_bound_const {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (T : ℕ) {Γ : Matrix (Fin d) (Fin d) ℝ} {σ δ : ℝ}
    (hσ : 0 ≤ σ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΓ : Γ.PosDef)
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W σ) :
    1 - δ ≤ μ.real {ω |
      mahalanobisSq (designCov X T ω + Γ)⁻¹ (martingaleSum X W T ω) ≤
        σ ^ 2 * (Real.log ((designCov X T ω + Γ).det / Γ.det) +
          2 * Real.log (1 / δ))} :=
  abbasi_yadkori_selfNormalized_bound hσ hδ₀ hδ₁ hΓ hX hW (isStoppingTime_const ℱ T)

end SubGaussianPacBayes

/-! ### Unregularized PAC-Bayesian remark: sharp bound and counterexample -/

section UnregularizedRemark

/-- Event form of the unregularized PAC-Bayesian bound with posterior
$\rho = \mathsf{N}(V_T^{-1} S_T, V_T^{-1})$ and prior $\pi = \mathsf{N}(0, \Gamma^{-1})$: on a
measurable event $E$ of probability at least $1 - e^{-u}$, every sample path with
$V_T(\omega) \succ 0$ satisfies the inequality retaining $\mathrm{tr}(\Gamma V_T(\omega)^{-1})$. -/
theorem unregularized_subGaussian_selfNormalized_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (T : ℕ) {Γ : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hΓ : Γ.PosDef) (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, (designCov X T ω).PosDef →
        mahalanobisSq (designCov X T ω)⁻¹ (martingaleSum X W T ω) -
          mahalanobisSq ((designCov X T ω)⁻¹ * Γ * (designCov X T ω)⁻¹)
            (martingaleSum X W T ω) ≤
          (Γ * (designCov X T ω)⁻¹).trace +
            Real.log ((designCov X T ω).det / Γ.det) + 2 * u := by
  let Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun lam ω ↦
    selfNormQuadForm (martingaleSum X W T ω) (designCov X T ω) lam
  have hZ_meas : Measurable (Function.uncurry Z) := by
    simpa only [stoppedValue_const] using
      measurable_uncurry_selfNormQuadForm_stopped hX hW.1 (isStoppingTime_const ℱ T)
  have hmgf : ∀ lam ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      Integrable (fun ω ↦ Real.exp (Z lam ω)) μ ∧ ∫ ω, Real.exp (Z lam ω) ∂μ ≤ 1 := by
    intro lam _
    have heq : (fun ω ↦ Real.exp (Z lam ω)) = fun ω ↦
        Real.exp (⟪lam, martingaleSum X W T ω⟫ -
          1 ^ 2 / 2 * mahalanobisSq (designCov X T ω) lam) := by
      ext ω; dsimp [Z]; rw [selfNormQuadForm_def]; ring_nf
    rw [heq]
    exact ⟨integrable_exp_martingaleSum_sub_subGaussian hX hW lam T,
      integral_exp_martingaleSum_sub_subGaussian_le_one hX hW lam T⟩
  let π := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Γ⁻¹
  obtain ⟨E, hE_meas, hE_prob, hE⟩ :=
    pacBayes_deviation_event μ MeasurableSet.univ hZ_meas hmgf π (by simp) hu
  refine ⟨E, hE_meas, hE_prob, fun ω hω hVT ↦ ?_⟩
  let VT := designCov X T ω
  let ST := martingaleSum X W T ω
  have hVT_symm : VT.IsSymm := isSymm_designCov X T ω
  have hVT0 : (VT + 0).PosDef := by simpa using hVT
  let ρ := multivariateGaussian ((VT + 0)⁻¹.toEuclideanLin ST) VT⁻¹
  have hkl : klDiv ρ π ≠ ⊤ := klDiv_multivariateGaussian_ne_top hVT.inv hΓ.inv
  have hint : Integrable (fun lam ↦ Z lam ω) ρ :=
    integrable_selfNormQuadForm_multivariateGaussian ST _ VT VT⁻¹
  have hbound := (hE ω hω ρ hkl hint).2
  dsimp [Z, ρ, π] at hbound
  rw [integral_selfNormQuadForm_multivariateGaussian_of_posDef_add ST hVT_symm Matrix.isSymm_zero
    hVT0 hVT.inv,
    toReal_klDiv_multivariateGaussian_selfNorm ST hVT0 hVT.inv hΓ.inv] at hbound
  simp only [add_zero, Matrix.mul_zero, Matrix.zero_mul, mahalanobisSq_zero_left] at hbound
  rw [inv_inv_of_posDef hΓ, det_inv_div_det_inv hΓ hVT] at hbound
  have hVT_mul_inv : VT * VT⁻¹ = 1 :=
    VT.mul_nonsing_inv (VT.isUnit_iff_isUnit_det.mp hVT.isUnit)
  rw [hVT_mul_inv, Matrix.trace_sub] at hbound
  linarith

/-- Repaired unregularized PAC-Bayesian self-normalized tail bound: under conditional unit-scale
sub-Gaussianity, $\Gamma \succ 0$, and almost-sure positive definiteness $V_T \succ 0$, with
probability at least $1 - e^{-u}$,
$\|S_T\|_{V_T^{-1}}^2 - \|S_T\|_{V_T^{-1} \Gamma V_T^{-1}}^2 \le \mathrm{tr}(\Gamma V_T^{-1}) +
\log(\det V_T / \det \Gamma) + 2 u$. -/
theorem unregularized_subGaussian_selfNormalized_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (T : ℕ) {Γ : Matrix (Fin d) (Fin d) ℝ} {u : ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) (hW : IsCondSubGaussian ℱ μ W 1)
    (hVT : ∀ᵐ ω ∂μ, (designCov X T ω).PosDef) (hΓ : Γ.PosDef) (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ μ.real {ω |
      mahalanobisSq (designCov X T ω)⁻¹ (martingaleSum X W T ω) -
        mahalanobisSq ((designCov X T ω)⁻¹ * Γ * (designCov X T ω)⁻¹)
          (martingaleSum X W T ω) ≤
        (Γ * (designCov X T ω)⁻¹).trace +
          Real.log ((designCov X T ω).det / Γ.det) + 2 * u} := by
  obtain ⟨E, _, hE_prob, hE⟩ :=
    unregularized_subGaussian_selfNormalized_event T hX hW hΓ hu
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hVT)
  have hEN_prob : μ.real (E \ N) = μ.real E := by
    simp [measureReal_def, measure_sdiff_null hN_zero]
  refine (hE_prob.trans_eq hEN_prob.symm).trans (measureReal_mono fun ω ⟨hωE, hωN⟩ ↦ ?_)
  have hωVT : (designCov X T ω).PosDef := by
    by_contra hnot
    exact hωN (hN_sub hnot)
  exact hE ω hωE hωVT

private def remarkCounterexampleFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' _ := le_top

private noncomputable def remarkCounterexampleMeasure : Measure (Fin 4) :=
  ((4⁻¹ : ℝ≥0) • Measure.dirac 0 + (4⁻¹ : ℝ≥0) • Measure.dirac 1) +
    ((4⁻¹ : ℝ≥0) • Measure.dirac 2 + (4⁻¹ : ℝ≥0) • Measure.dirac 3)

private instance : IsProbabilityMeasure remarkCounterexampleMeasure where
  measure_univ := by
    have h4 : (4⁻¹ : ℝ≥0) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by norm_num
    rw [remarkCounterexampleMeasure, add_apply, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      ← add_smul, ← add_smul, ← add_assoc, h4, one_smul]

private noncomputable def remarkCounterexampleW (k : ℕ) (ω : Fin 4) : ℝ :=
  if k = 1 then
    match ω with
    | 0 => 0
    | 1 => 0
    | 2 => 2⁻¹
    | 3 => -(2⁻¹)
  else 0

private lemma integral_remarkCounterexampleMeasure (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂remarkCounterexampleMeasure = 4⁻¹ * (f 0 + f 1 + f 2 + f 3) := by
  have hint : ∀ i : Fin 4, Integrable f ((4⁻¹ : ℝ≥0) • Measure.dirac i) :=
    fun _ ↦ Integrable.of_finite
  rw [remarkCounterexampleMeasure,
    integral_add_measure ((hint 0).add_measure (hint 1)) ((hint 2).add_measure (hint 3)),
    integral_add_measure (hint 0) (hint 1), integral_add_measure (hint 2) (hint 3)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_ofNat]
  ring

/-- Concrete standing-assumption-compliant counterexample showing that the unregularized deviation
inequality without the $\mathrm{tr}(\Gamma V_T^{-1})$ term fails: there exist a probability space,
a filtration $\mathcal{F}$, square-integrable processes $X$ ($\mathcal{F}_{k-1}$-measurable with
$V_1 \succ 0$ everywhere) and $W$ (centered, non-degenerate, and conditionally $1$-sub-Gaussian),
$\Gamma \succ 0$, and $u \ge 0$ for which the event
$\|S_1\|_{V_1^{-1}}^2 - \|S_1\|_{V_1^{-1} \Gamma V_1^{-1}}^2 \le \log(\det V_1 / \det \Gamma) + 2u$
has probability strictly below $1 - e^{-u}$. -/
theorem exists_counterexample_unregularized_remark :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (W : ℕ → Ω → ℝ)
      (Γ : Matrix (Fin 1) (Fin 1) ℝ) (u : ℝ),
      (∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) ∧
      (∀ k ≥ 1, MemLp (X k) 2 μ) ∧
      (∀ k ≥ 1, MemLp (W k) 2 μ) ∧
      (∀ k ≥ 1, μ[W k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
      0 < ∫ ω, (W 1 ω) ^ 2 ∂μ ∧
      IsCondSubGaussian ℱ μ W 1 ∧
      (∀ ω, (designCov X 1 ω).PosDef) ∧
      Γ.PosDef ∧
      0 ≤ u ∧
      μ.real {ω |
        mahalanobisSq (designCov X 1 ω)⁻¹ (martingaleSum X W 1 ω) -
          mahalanobisSq ((designCov X 1 ω)⁻¹ * Γ * (designCov X 1 ω)⁻¹)
            (martingaleSum X W 1 ω) ≤
          Real.log ((designCov X 1 ω).det / Γ.det) + 2 * u} <
        1 - Real.exp (-u) := by
  let μ := remarkCounterexampleMeasure
  let ℱ := remarkCounterexampleFiltration
  let X : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 1
  let W : ℕ → Fin 4 → ℝ := remarkCounterexampleW
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := Real.exp 4 • 1
  let u : ℝ := 1
  refine ⟨Fin 4, inferInstance, μ, inferInstance, ℱ, X, W, Γ, u,
    fun _ _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ memLp_const _,
    fun _ _ ↦ MemLp.of_discrete,
    ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro k _
    by_cases hk1 : k = 1
    · subst hk1
      have hℱ0 : ℱ 0 = ⊥ := rfl
      rw [Nat.sub_self, hℱ0, condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      rw [integral_remarkCounterexampleMeasure]
      simp [W, remarkCounterexampleW]
    · have hWk : W k = 0 := by ext ω; simp [W, remarkCounterexampleW, hk1]
      rw [hWk, condExp_zero]
  · rw [integral_remarkCounterexampleMeasure]
    simp only [W, remarkCounterexampleW, ↓reduceIte]
    norm_num
  · refine ⟨fun k hk ↦ ?_, fun _ _ _ ↦ Integrable.of_finite, fun k _ r ↦ ?_⟩
    · have hℱk : ℱ k = ⊤ := by
        change (if k = 0 then ⊥ else ⊤) = ⊤
        split_ifs with hk0
        · omega
        · rfl
      rw [hℱk]
      exact StronglyMeasurable.of_discrete
    · by_cases hk1 : k = 1
      · subst hk1
        have hℱ0 : ℱ 0 = ⊥ := rfl
        rw [Nat.sub_self, hℱ0, condExp_bot]
        refine Eventually.of_forall fun _ ↦ ?_
        rw [integral_remarkCounterexampleMeasure]
        simp only [W, remarkCounterexampleW, ↓reduceIte, mul_zero, Real.exp_zero]
        have hexp_pos : 1 ≤ Real.exp ((r / 2) ^ 2 / 2) := Real.one_le_exp (by positivity)
        have hcosh : Real.exp (r / 2) + Real.exp (-(r / 2)) ≤
            2 * Real.exp ((r / 2) ^ 2 / 2) := by
          have hc := Real.cosh_le_exp_half_sq (r / 2)
          rw [Real.cosh_eq] at hc
          linarith
        have h1 : r * 2⁻¹ = r / 2 := by ring
        have h2 : r * -2⁻¹ = -(r / 2) := by ring
        rw [h1, h2]
        have hstep1 : 4⁻¹ * (1 + 1 + Real.exp (r / 2) + Real.exp (-(r / 2))) ≤
            Real.exp ((r / 2) ^ 2 / 2) := by linarith
        have hstep2 : Real.exp ((r / 2) ^ 2 / 2) ≤ Real.exp (r ^ 2 * 1 ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
        exact hstep1.trans hstep2
      · have hWk : (fun ω ↦ Real.exp (r * W k ω)) = fun _ ↦ 1 := by
          ext ω; simp [W, remarkCounterexampleW, hk1]
        rw [hWk, condExp_const (ℱ.le _)]
        exact Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)
  · intro ω
    have hV1 : designCov X 1 ω = 1 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [designCov_def, X, vecOuter_apply]
    rw [hV1]
    exact Matrix.PosDef.one
  · exact Matrix.PosDef.smul Matrix.PosDef.one (Real.exp_pos 4)
  · have hV1 : ∀ ω, designCov X 1 ω = 1 := fun ω ↦ by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [designCov_def, X, vecOuter_apply]
    have hΓdet : Γ.det = Real.exp 4 := by simp [Γ]
    have hsub : {ω : Fin 4 |
        mahalanobisSq (designCov X 1 ω)⁻¹ (martingaleSum X W 1 ω) -
          mahalanobisSq ((designCov X 1 ω)⁻¹ * Γ * (designCov X 1 ω)⁻¹)
            (martingaleSum X W 1 ω) ≤
          Real.log ((designCov X 1 ω).det / Γ.det) + 2 * u} ⊆ ({2, 3} : Set (Fin 4)) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hV1 ω, inv_one, Matrix.det_one, hΓdet, u,
        one_div, Real.log_inv, Real.log_exp] at hω
      fin_cases ω <;> dsimp at hω ⊢
      · exfalso
        have hS0 : martingaleSum X W 1 0 = 0 := by
          simp [martingaleSum_def, W, remarkCounterexampleW]
        rw [hS0, mahalanobisSq_zero_right, mahalanobisSq_zero_right] at hω
        linarith
      · exfalso
        have hS1 : martingaleSum X W 1 1 = 0 := by
          simp [martingaleSum_def, W, remarkCounterexampleW]
        rw [hS1, mahalanobisSq_zero_right, mahalanobisSq_zero_right] at hω
        linarith
      · simp
      · simp
    have hprob_le : μ.real {ω : Fin 4 |
        mahalanobisSq (designCov X 1 ω)⁻¹ (martingaleSum X W 1 ω) -
          mahalanobisSq ((designCov X 1 ω)⁻¹ * Γ * (designCov X 1 ω)⁻¹)
            (martingaleSum X W 1 ω) ≤
          Real.log ((designCov X 1 ω).det / Γ.det) + 2 * u} ≤ 2⁻¹ := by
      refine (measureReal_mono hsub).trans_eq ?_
      have hhalf : (4⁻¹ : ℝ≥0) + 4⁻¹ = (2⁻¹ : ℝ≥0) := by norm_num
      have h0 : Measure.dirac (0 : Fin 4) ({2, 3} : Set (Fin 4)) = 0 := by
        simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have h1 : Measure.dirac (1 : Fin 4) ({2, 3} : Set (Fin 4)) = 0 := by
        simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have h2 : Measure.dirac (2 : Fin 4) ({2, 3} : Set (Fin 4)) = 1 :=
        Measure.dirac_apply_of_mem (by simp)
      have h3 : Measure.dirac (3 : Fin 4) ({2, 3} : Set (Fin 4)) = 1 :=
        Measure.dirac_apply_of_mem (by simp)
      have h23 : μ ({2, 3} : Set (Fin 4)) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [show μ = remarkCounterexampleMeasure from rfl, remarkCounterexampleMeasure,
          add_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
          h0, h1, h2, h3, smul_zero, add_zero, zero_add, ← add_smul, hhalf,
          ENNReal.smul_def, smul_eq_mul, mul_one]
      simp [measureReal_def, h23]
    have hexp_lt : Real.exp (-1) < (2⁻¹ : ℝ) := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      exact inv_strictAnti₀ (by norm_num) h2
    dsimp [u]
    linarith

end UnregularizedRemark

end Papers.arxiv_2412_20949
