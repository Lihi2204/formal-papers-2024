module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2408_08806.ConcentrationBounds
public import Papers.arxiv_2408_08806.NormalLocation

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_08806.Errata
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Shrinking-Temperature Predictive KL Bounds and Normal Location Instantiation

Shrinking-temperature predictive Kullback–Leibler convergence bounds, explicit $\sqrt{n}$-rate
temperature schedules, and joint intended-domain non-vacuity verification on the unit-variance
Normal location model in Lean with standard Lean axioms, completing Appendix A.3 and Section 2.2
of McLatchie, Fong, Frazier, and Knoblauch (`arXiv:2408.08806`).

## Main declarations

* `Papers.arxiv_2408_08806.shrinking_temp_predictive_kl_bound`: high-probability finiteness and
  $C_1 \varepsilon_n^2 + o(1)$ predictive Kullback–Leibler upper bound for centered shrinking-
  temperature Gibbs posteriors under `IsLocalKLLipschitz`, `HasUniformLossDecay`, and
  `HasPriorKLVNeighborhoodMass`.
* `Papers.arxiv_2408_08806.shrinking_temp_sqrt_rate_example`: explicit $\tau_n = n^{-1/2}$
  schedule with $\varepsilon_n = (n \tau_n)^{-1/2} \log n$ and general $(\log n)^2 / (n \tau_n)
  \to 0$ condition ensuring $\varepsilon_n \to 0$ and $n \tau_n \varepsilon_n^2 \to \infty$.
* `Papers.arxiv_2408_08806.normalLocation_isPredictiveModelFamily`,
  `Papers.arxiv_2408_08806.normalLocation_isLocalHellingerLipschitz`,
  `Papers.arxiv_2408_08806.normalLocation_isLocalKLLipschitz`,
  `Papers.arxiv_2408_08806.normalLocation_hasPosteriorConcentration`,
  `Papers.arxiv_2408_08806.normalLocation_hasKLPosteriorConcentration`,
  `Papers.arxiv_2408_08806.normalLocation_centeredGibbsPosterior_eq_powerPosterior`,
  `Papers.arxiv_2408_08806.normalLocation_hasUniformLossDecay`,
  `Papers.arxiv_2408_08806.normalLocation_hasPriorKLVNeighborhoodMass`,
  `Papers.arxiv_2408_08806.normalLocation_shrinking_temp_joint_corollary`,
  `Papers.arxiv_2408_08806.normalLocation_fixed_interval_joint_corollary`: full joint
  non-vacuity verification of both the fixed-interval (`lemma_tvd`, `lemma_tvd_uniform`,
  `lemma_tvd_expectation`, `lemma_kl`) and shrinking-temperature predictive bounds on the
  unit-variance Normal location model.

## Source correspondence

* `tex/supp.tex` (`arXiv:2408.08806`):
  Appendix A.3 (`\label{lem:extra_conv}` and shrinking-temperature predictive KL and
  $\tau_n = n^{-1/2}$ consequences, lines 306–350).
* `tex/body.tex` (`arXiv:2408.08806`):
  Section 2.2 (`\label{sec:normal-location-example}`, lines 47–57) and Section 3.1 / Section 4.

## Formalization Notes

* In Appendix A.3 (`supp.tex` lines 345–350), setting $\varepsilon_{\tau,n} = (n\tau_n)^{-1/2}
  \log(n)$ requires $(\log n)^2 / (n\tau_n) \to 0$ (so $\tau_n$ decays slower than
  $(\log n)^2 / n$ rather than $\log(n) / n$) in order for $\varepsilon_{\tau,n} \to 0$. We verify
  both the $\tau_n = n^{-1/2}$ specialization and the exact $(\log n)^2 / (n\tau_n) \to 0$
  sufficiency criterion in `shrinking_temp_sqrt_rate_example`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_08806

/-! ### 1. Shrinking-Temperature Predictive KL Bound and √n Schedule -/

section ShrinkingKLAndSchedule

private lemma neg_log_one_sub_le {u : ℝ} (hu_half : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1u_half : 1 / 2 ≤ 1 - u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hlog : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  have hfrac : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by
    have := h1u_pos.ne'
    field_simp
    ring
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity : (0 : ℝ) < 1 / 2) h1u_half
  linarith

/-- **Shrinking-temperature predictive Kullback–Leibler high-probability convergence**: combining
`lemma_extra_conv` with `IsLocalKLLipschitz` (constant modulus `M₁ > 0`) and restricted-mixture
KL domination, there exist `C₁ > 0` and a nonnegative sequence `rem → 0` such that
`C₁ * εSeq n ^ 2 + rem n → 0` and the `(P n)`-probability that the predictive KL divergence is
finite and bounded by `C₁ * εSeq n ^ 2 + rem n` converges to `1`. -/
theorem shrinking_temp_predictive_kl_bound {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]
    {lam : Measure X} [SigmaFinite lam] {π : Measure Θ} [IsProbabilityMeasure π]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {Ln : ∀ n : ℕ, Yn n → Θ → ℝ}
    {d K V : Θ → Θ → ℝ} {θStar : Θ} {ε₀ M₁ c₁ : ℝ} {τSeq s t : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hd_meas : Measurable fun θ ↦ d θ θStar)
    (hkl : IsLocalKLLipschitz lam f d θStar ε₀ (fun _ ↦ M₁))
    (hdecay : HasUniformLossDecay P Ln d θStar τSeq s c₁)
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t)
    (hτ_zero : Tendsto τSeq atTop (nhds 0)) :
    let εSeq : ℕ → ℝ := fun n ↦ max (s n) √(t n)
    ∃ (C₁ : ℝ) (rem : ℕ → ℝ), 0 < C₁ ∧ (∀ n : ℕ, 0 ≤ rem n) ∧ Tendsto rem atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ C₁ * εSeq n ^ 2 + rem n) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
        InformationTheory.klDiv (modelMeasure lam (f n y) θStar)
          (predictiveMeasure lam (f n y)
            (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar)) ≠ ∞ ∧
        (InformationTheory.klDiv (modelMeasure lam (f n y) θStar)
          (predictiveMeasure lam (f n y)
            (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar))).toReal ≤
          C₁ * εSeq n ^ 2 + rem n}) atTop (nhds 1) := by
  intro εSeq
  have hconv0 := lemma_extra_conv hd_meas hdecay hprior hτ_zero
  dsimp only at hconv0
  rcases hconv0 with ⟨c, _, C₀, hC₀_pos, K₀, hK₀_pos, hconv⟩
  rcases hconv le_rfl with ⟨hu_zero, htail_one⟩
  have hM₁_pos : 0 < M₁ := hkl.M_pos hkl.ε₀_pos le_rfl
  let u : ℕ → ℝ := fun n ↦ C₀ * Real.exp (-(n : ℝ) * K₀ ^ 2 * c * τSeq n * max (s n) √(t n) ^ 2 / 2)
  have hu_zero' : Tendsto u atTop (nhds 0) := hu_zero
  let C₁ : ℝ := M₁ * K₀ ^ 2
  let rem : ℕ → ℝ := fun n ↦ u n + 2 * u n ^ 2
  have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n :=
    fun n ↦ lt_of_lt_of_le (hdecay.s_pos n) (le_max_left _ _)
  have hεSeq_zero : Tendsto εSeq atTop (nhds 0) := by
    have hsqrt_t : Tendsto (fun n : ℕ ↦ √(t n)) atTop (nhds 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hprior.tendsto_t
    simpa [εSeq] using hdecay.tendsto_s.max hsqrt_t
  have hrem_zero : Tendsto rem atTop (nhds 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      hu_zero'.add ((hu_zero'.pow 2).const_mul 2)
  have htot_zero : Tendsto (fun n : ℕ ↦ C₁ * εSeq n ^ 2 + rem n) atTop (nhds 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      ((hεSeq_zero.pow 2).const_mul C₁).add hrem_zero
  refine ⟨C₁, rem, mul_pos hM₁_pos (sq_pos_of_pos hK₀_pos),
    fun n ↦ add_nonneg (by positivity) (by positivity), hrem_zero, htot_zero, ?_⟩
  have hrad_zero : Tendsto (fun n : ℕ ↦ K₀ * εSeq n) atTop (nhds 0) := by
    simpa using hεSeq_zero.const_mul K₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htail_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ by simp)
  filter_upwards [eventually_ge_atTop 1,
    hrad_zero.eventually (ge_mem_nhds hkl.ε₀_pos),
    hu_zero.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))]
    with n hn hrad_le hu_half
  refine measureReal_mono fun y hy ↦ ?_
  change (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar).real
    (paramBall d θStar (K₀ * εSeq n))ᶜ ≤ u n at hy
  let Q := centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar
  let A := paramBall d θStar (K₀ * εSeq n)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_centeredGibbsPosterior
    (hprior.integrable_gibbs hn y)
  have hA_meas : MeasurableSet A := measurableSet_paramBall hd_meas _
  have hQA_ge : 1 - u n ≤ Q.real A := by
    have hcompl : Q.real Aᶜ = 1 - Q.real A := by rw [measureReal_compl hA_meas, probReal_univ]
    linarith
  have hQA_pos : 0 < Q.real A := by linarith
  have hB_nn : 0 ≤ C₁ * εSeq n ^ 2 := mul_nonneg (mul_pos hM₁_pos (sq_pos_of_pos hK₀_pos)).le
    (sq_nonneg _)
  have hB : ∀ θ ∈ A, InformationTheory.klDiv (modelMeasure lam (f n y) θStar)
      (modelMeasure lam (f n y) θ) ≤ ENNReal.ofReal (C₁ * εSeq n ^ 2) := by
    intro θ hθ
    rw [mem_paramBall_iff] at hθ
    have hle := hkl.klDiv_le (mul_pos hK₀_pos (hεSeq_pos n)) hrad_le n y hθ
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : d θ θStar ^ 2 ≤ (K₀ * εSeq n) ^ 2 :=
      pow_le_pow_left₀ (hd.nonneg θ θStar) hθ 2
    calc M₁ * d θ θStar ^ 2
        ≤ M₁ * (K₀ * εSeq n) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₁_pos.le
      _ = C₁ * εSeq n ^ 2 := by dsimp only [C₁]; ring
  refine ⟨klDiv_modelMeasure_predictiveMeasure_ne_top_of_forall_mem θStar Q hA_meas hQA_pos
      (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y) hB_nn hB, ?_⟩
  have hkl_toReal := toReal_klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem θStar Q hA_meas
    hQA_pos (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y) hB_nn hB
  have hneg_log : -Real.log (Q.real A) ≤ rem n :=
    (neg_le_neg (Real.log_le_log (by linarith) hQA_ge)).trans (neg_log_one_sub_le hu_half)
  dsimp only [εSeq] at hkl_toReal ⊢
  linarith

/-- **Shrinking-temperature $\sqrt{n}$ rate schedule example**:
(a) the explicit schedule $\tau_n = n^{-1/2}$ and $\varepsilon_n = (n\tau_n)^{-1/2} \log n$
satisfies $\tau_n \to 0$, $\varepsilon_n \to 0$, and $n \tau_n \varepsilon_n^2 \to \infty$;
(b) more generally, for any positive sequence $\tau_n$ with $(\log n)^2 / (n\tau_n) \to 0$,
$(n\tau_n)^{-1/2} \log n \to 0$ and $n\tau_n ((n\tau_n)^{-1/2} \log n)^2 \to \infty$. -/
theorem shrinking_temp_sqrt_rate_example :
    (let τSeq : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
     let εSeq : ℕ → ℝ := fun n ↦
       ((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ)) * Real.log ((max n 2 : ℕ) : ℝ)
     Tendsto τSeq atTop (nhds 0) ∧ Tendsto εSeq atTop (nhds 0) ∧
       Tendsto (fun n : ℕ ↦ (n : ℝ) * τSeq n * εSeq n ^ 2) atTop atTop) ∧
    (∀ {τSeq : ℕ → ℝ}, (∀ n : ℕ, 0 < τSeq n) →
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / ((n : ℝ) * τSeq n)) atTop (nhds 0) →
      Tendsto (fun n : ℕ ↦ ((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * τSeq n *
          (((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) ^ 2) atTop atTop) := by
  have hgen : ∀ {τSeq : ℕ → ℝ}, (∀ n : ℕ, 0 < τSeq n) →
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / ((n : ℝ) * τSeq n)) atTop (nhds 0) →
      Tendsto (fun n : ℕ ↦ ((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * τSeq n *
          (((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) ^ 2) atTop atTop := by
    intro τSeq hτ_pos hratio
    refine ⟨?_, ?_⟩
    · have hsqrt : Tendsto (fun n : ℕ ↦ √(Real.log (n : ℝ) ^ 2 / ((n : ℝ) * τSeq n)))
          atTop (nhds 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.tendsto 0).comp hratio
      refine hsqrt.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hu_pos : 0 < (n : ℝ) * τSeq n := mul_pos hn_pos (hτ_pos n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hn))
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlog_nn, Real.sqrt_eq_rpow,
        Real.rpow_neg hu_pos.le, div_eq_inv_mul]
    · have hlog2_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop).comp
          tendsto_natCast_atTop_atTop
      refine hlog2_top.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hu_pos : 0 < (n : ℝ) * τSeq n := mul_pos hn_pos (hτ_pos n)
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hu_pos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
  refine ⟨?_, hgen⟩
  intro τSeq εSeq
  have hnat_max1 : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
  have hτ_zero : Tendsto τSeq atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat_max1
  have hτ_pos : ∀ n : ℕ, 0 < τSeq n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hlo : (fun x : ℝ ↦ Real.log x ^ (2 : ℝ)) =o[atTop] fun x ↦ x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)
  have hratio_real : Tendsto (fun x : ℝ ↦ Real.log x ^ (2 : ℝ) / x ^ (1 / 2 : ℝ))
      atTop (nhds 0) := hlo.tendsto_div_nhds_zero
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / ((n : ℝ) * τSeq n)) atTop (nhds 0) := by
    refine (hratio_real.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    dsimp only [Function.comp_apply, τSeq]
    rw [max_eq_left hn, Real.rpow_two]
    congr 1
    calc (n : ℝ) ^ (1 / 2 : ℝ)
        = (n : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by congr 1; norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_add hn_pos _ _
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
  obtain ⟨hε_lim, hrate_lim⟩ := hgen hτ_pos hratio
  have hcongr_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * τSeq n) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) = εSeq n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [εSeq]; rw [max_eq_left hn]
  refine ⟨hτ_zero, hε_lim.congr' hcongr_ev, hrate_lim.congr' ?_⟩
  filter_upwards [hcongr_ev] with n hn
  rw [hn]

end ShrinkingKLAndSchedule

/-! ### 2. Unit-Variance Normal Location Instantiation and Joint Corollary -/

section NormalLocationInstances

private lemma nnreal_one_sq : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = (1 : ℝ≥0) :=
  Subtype.ext (by norm_num)

private lemma measurable_sampleMean (n : ℕ) : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
  rw [show (sampleMean : (Fin n → ℝ) → ℝ) = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i from
    funext sampleMean_def]
  fun_prop

private lemma integrable_sq_sampleMean (n : ℕ) :
    Integrable (fun y : Fin n → ℝ ↦ sampleMean y ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hsum_mem : MemLp (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) 2 P :=
    memLp_finsetSum Finset.univ (p := (2 : ℝ≥0∞)) fun i _ ↦
      (memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i)
  have hsm_eq : (fun y : Fin n → ℝ ↦ sampleMean y) =
      fun y ↦ (n : ℝ)⁻¹ • (∑ i : Fin n, y i) := by
    ext y; rw [sampleMean_def, smul_eq_mul]
  have hmem : MemLp (fun y : Fin n → ℝ ↦ sampleMean y) 2 P := by
    rw [hsm_eq]; exact hsum_mem.const_smul ((n : ℝ)⁻¹)
  exact hmem.integrable_sq

private lemma integrable_sampleMean (n : ℕ) :
    Integrable (sampleMean : (Fin n → ℝ) → ℝ)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  rw [show (sampleMean : (Fin n → ℝ) → ℝ) = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i from
    funext sampleMean_def]
  refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i)).integrable one_le_two

private lemma modelMeasure_gaussianPDFReal_one (θ : ℝ) :
    modelMeasure volume (fun (θ x : ℝ) ↦ gaussianPDFReal θ 1 x) θ = gaussianReal θ 1 := by
  rw [modelMeasure_def, gaussianReal_of_var_ne_zero θ one_ne_zero]
  simp_rw [gaussianPDF_def]

private lemma gaussianReal_centered_interval_real_ge (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 * (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))) * r ≤
      (gaussianReal 0 1).real (Icc (-r) r) := by
  rw [measureReal_def, gaussianReal_apply 0 one_ne_zero (Icc (-r) r)]
  simp_rw [gaussianPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hpt : ∀ᵐ x ∂volume.restrict (Icc (-r) r),
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)) ≤ gaussianPDFReal 0 1 x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [gaussianPDFReal_def]
    dsimp only
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq : x ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg x) habs 2
      rwa [sq_abs, one_pow] at this
    linarith
  have hle : ∫ _ in Icc (-r) r, (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)) ≤
      ∫ x in Icc (-r) r, gaussianPDFReal 0 1 x :=
    integral_mono_ae
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (integrable_gaussianPDFReal 0 1).integrableOn hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hle
  linarith

/-- The unit-variance Normal location density `gaussianPDFReal θ 1 x` forms an
`IsPredictiveModelFamily` with respect to Lebesgue measure. -/
theorem normalLocation_isPredictiveModelFamily :
    IsPredictiveModelFamily (Yn := fun n ↦ Fin n → ℝ) volume
      (fun (n : ℕ) (_ : Fin n → ℝ) (θ x : ℝ) ↦ gaussianPDFReal θ 1 x) := by
  refine IsPredictiveModelFamily.of_statModel ?_ (fun θ x ↦ gaussianPDFReal_nonneg θ 1 x)
    (fun θ ↦ integral_gaussianPDFReal_eq_one θ one_ne_zero)
  have hcur : Function.uncurry (fun θ x : ℝ ↦ gaussianPDFReal θ 1 x) =
      fun p : ℝ × ℝ ↦ Function.uncurry (fun μ (q : ℝ≥0 × ℝ) ↦ gaussianPDFReal μ q.1 q.2)
        (p.1, ((1 : ℝ≥0), p.2)) := rfl
  rw [hcur]
  exact measurable_uncurry_gaussianPDFReal.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- The unit-variance Normal location model satisfies `IsLocalHellingerLipschitz` around
`θStar = 0` for any radius `0 < ε₀` with constant modulus `1 / 4`. -/
theorem normalLocation_isLocalHellingerLipschitz {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsLocalHellingerLipschitz (Yn := fun n ↦ Fin n → ℝ) volume
      (fun (n : ℕ) (_ : Fin n → ℝ) (θ x : ℝ) ↦ gaussianPDFReal θ 1 x)
      dist 0 ε₀ (fun _ ↦ (1 / 4 : ℝ)) := by
  refine IsLocalHellingerLipschitz.of_const hε₀ (by norm_num) fun _ _ θ _ ↦ ?_
  rw [sq_hellinger_gaussianPDFReal_one θ, Real.dist_eq, sub_zero, sq_abs]
  have hexp := Real.add_one_le_exp (-θ ^ 2 / 8)
  linarith

/-- The unit-variance Normal location model satisfies `IsLocalKLLipschitz` around `θStar = 0`
for any radius `0 < ε₀` with constant modulus `1 / 2`. -/
theorem normalLocation_isLocalKLLipschitz {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsLocalKLLipschitz (Yn := fun n ↦ Fin n → ℝ) volume
      (fun (n : ℕ) (_ : Fin n → ℝ) (θ x : ℝ) ↦ gaussianPDFReal θ 1 x)
      dist 0 ε₀ (fun _ ↦ (1 / 2 : ℝ)) := by
  refine IsLocalKLLipschitz.of_const hε₀ (by norm_num) fun _ _ θ _ ↦ ?_
  rw [modelMeasure_gaussianPDFReal_one 0, modelMeasure_gaussianPDFReal_one θ,
    InformationTheory.klDiv_gaussianReal_same_var 0 θ one_ne_zero, Real.dist_eq, sub_zero, sq_abs]
  simp only [NNReal.coe_one, mul_one, zero_sub, neg_sq]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- Joint intended-domain `HasPosteriorConcentration` instantiation on the unit-variance Normal
location model (`θStar = 0`, prior `gaussianReal 0 1`, likelihood `normalLocationLikelihood y 1`,
plug-in estimator `sampleMean`). -/
theorem normalLocation_hasPosteriorConcentration {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hτ_le : τMin ≤ τMax) :
    let R₀ : ℝ := 4 * max 1 (√τMin)⁻¹
    let ε₀ : ℝ := 2 * R₀ + 1
    let C : ℝ := (16 * max 1 τMax)⁻¹
    let ε : ℕ → ℝ := fun n ↦ R₀ * ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
    let ν : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
    HasPosteriorConcentration
      (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (fun _ τ y ↦ powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1))
      (fun _ y ↦ sampleMean y)
      dist 0 τMin τMax ε₀ (fun _ ↦ (1 / 4 : ℝ)) C ε ν := by
  intro R₀ ε₀ C ε ν
  have hR₀_ge4 : 4 ≤ R₀ := by
    have : 1 ≤ max 1 (√τMin)⁻¹ := le_max_left _ _
    dsimp only [R₀]; linarith
  have hR₀_pos : 0 < R₀ := by linarith
  have hmax_ge1 : 1 ≤ max 1 τMax := le_max_left _ _
  have hC_pos : 0 < C := inv_pos.mpr (by positivity)
  have hnat_max1 : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
  have hν_zero : Tendsto ν atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat_max1
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    simpa [ε, ν] using hν_zero.const_mul R₀
  have hlog2_lt_one : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hpost_eq : ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ} (hτ : 0 ≤ τ), ∀ y : Fin n → ℝ,
      powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1) =
        gaussianReal (normalLocationPosteriorMean y 0 1 1 τ)
          (NNReal.mk (normalLocationPosteriorVar n τ 1 1)
            (normalLocationPosteriorVar_pos n hτ 1 one_ne_zero).le) := by
    intro n hn τ hτ y
    have h := powerPosterior_normalLocation_eq_gaussianReal hn y 0 one_pos one_pos hτ
    simpa only [nnreal_one_sq] using h
  refine ⟨hτMin, hτ_le, hC_pos, measurable_id.dist measurable_const, ?_, ?_, ?_, ?_, hε_zero, ?_,
    fun _ ↦ by norm_num, ?_, fun _ ↦ le_rfl, ?_, fun n ↦ Real.rpow_nonneg (by positivity) _,
    hν_zero, fun _ ↦ by norm_num, ?_, fun _ ↦ le_rfl, ?_⟩
  · intro n hn τ hτ
    have hτ_nn : 0 ≤ τ := (lt_of_lt_of_le hτMin hτ.1).le
    have hv_pos := normalLocationPosteriorVar_pos n hτ_nn 1 one_ne_zero
    let v : ℝ≥0 := NNReal.mk (normalLocationPosteriorVar n τ 1 1) hv_pos.le
    have hv_ne : v ≠ 0 := fun h ↦ hv_pos.ne' (congrArg NNReal.toReal h)
    have hcongr : (fun y : Fin n → ℝ ↦
        powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1)) =
        fun y : Fin n → ℝ ↦ gaussianReal (normalLocationPosteriorMean y 0 1 1 τ) v :=
      funext (hpost_eq hn hτ_nn)
    rw [hcongr]
    have hμ_meas : Measurable (fun y : Fin n → ℝ ↦ normalLocationPosteriorMean y 0 1 1 τ) := by
      rw [funext fun y ↦ normalLocationPosteriorMean_def y 0 1 1 τ]
      exact measurable_const.mul
        (measurable_const.add ((measurable_const.mul (measurable_sampleMean n)).div_const _))
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun y : Fin n → ℝ ↦ gaussianReal (normalLocationPosteriorMean y 0 1 1 τ) v s) =
        fun y : Fin n → ℝ ↦ ∫⁻ x, ENNReal.ofReal
          (gaussianPDFReal (normalLocationPosteriorMean y 0 1 1 τ) v x) ∂(volume.restrict s) := by
      ext y; rw [gaussianReal_apply _ hv_ne s]; simp_rw [gaussianPDF_def]
    rw [heq]
    have hjoint : Measurable fun p : (Fin n → ℝ) × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal (normalLocationPosteriorMean p.1 0 1 1 τ) v p.2) :=
      (measurable_uncurry_gaussianPDFReal.comp
        ((hμ_meas.comp measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))).ennreal_ofReal
    exact hjoint.lintegral_prod_right'
  · intro n hn τ hτ y
    rw [hpost_eq hn (lt_of_lt_of_le hτMin hτ.1).le y]
    infer_instance
  · intro n _; exact (measurable_sampleMean n).dist measurable_const
  · intro n; exact mul_pos hR₀_pos (Real.rpow_pos_of_pos (by positivity) _)
  · have htop : Tendsto (fun n : ℕ ↦ 4 * R₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_n : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hε_sq : (R₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = R₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_pow, hsq_n]
    change 4 * R₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) =
      (n : ℝ) * (R₀ * ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 / (1 / 4 : ℝ)
    rw [max_eq_left hn, hε_sq]
    calc 4 * R₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)
        = 4 * R₀ ^ 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ = (n : ℝ) * (R₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) / (1 / 4 : ℝ) := by
          rw [Real.rpow_one]; ring
  · intro n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le1 : ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      rw [max_eq_left hn]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
    have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    dsimp only [ε, ε₀]
    nlinarith
  · refine ⟨2, by norm_num, fun {n} _ ↦ ?_, ?_⟩
    · have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt]; norm_num
    · intro n hn τ hτ K hK
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hτ_pos : 0 < τ := lt_of_lt_of_le hτMin hτ.1
      have hε_pos : 0 < ε n := mul_pos hR₀_pos (Real.rpow_pos_of_pos (by positivity) _)
      have hK_pos : 0 < K := by linarith
      set u : ℝ := K * ε n
      have hu_nn : 0 ≤ u := by positivity
      have hnε2_ge : R₀ ^ 2 ≤ (n : ℝ) * ε n ^ 2 := by
        have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow hn_ge1 (by norm_num)
        have hsq_n : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; norm_num
        have hmul_pow : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (1 / 2 : ℝ) := by congr 1; norm_num
        have hε_eq : ε n ^ 2 = R₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          change (R₀ * ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = _
          rw [max_eq_left hn, mul_pow, hsq_n]
        calc R₀ ^ 2 = R₀ ^ 2 * 1 := (mul_one _).symm
          _ ≤ R₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow_ge1 (sq_nonneg _)
          _ = (n : ℝ) * ε n ^ 2 := by rw [hε_eq, ← hmul_pow]; ring
      have hR₀2_τ : 16 ≤ R₀ ^ 2 * τ := by
        have hR_le : 4 * (√τMin)⁻¹ ≤ R₀ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        have hsq : 16 * τMin⁻¹ ≤ R₀ ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (√τMin)⁻¹) hR_le 2
          rwa [mul_pow, inv_pow, Real.sq_sqrt hτMin.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
        calc (16 : ℝ) = 16 * τMin⁻¹ * τMin := by field_simp [hτMin.ne']
          _ ≤ 16 * τMin⁻¹ * τ := mul_le_mul_of_nonneg_left hτ.1 (by positivity)
          _ ≤ R₀ ^ 2 * τ := mul_le_mul_of_nonneg_right hsq hτ_pos.le
      have hC_le : C ≤ 1 / 16 := by
        dsimp only [C]
        calc (16 * max 1 τMax)⁻¹ ≤ (16 * 1)⁻¹ :=
              inv_anti₀ (by norm_num) (by linarith [hmax_ge1])
          _ = 1 / 16 := by norm_num
      have hCτ_le : C * τ ≤ 1 / 16 := by
        dsimp only [C]
        calc (16 * max 1 τMax)⁻¹ * τ
            ≤ (16 * max 1 τMax)⁻¹ * max 1 τMax :=
              mul_le_mul_of_nonneg_left (hτ.2.trans (le_max_right _ _)) (by positivity)
          _ = 1 / 16 := by
              have hne : max 1 τMax ≠ 0 := by linarith
              field_simp [hne]
      have hK2 : 4 ≤ K ^ 2 := by nlinarith
      have hbound1 : 4 ≤ ((1 / 8 : ℝ) - C) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2 := by
        have h1 : 16 ≤ (n : ℝ) * ε n ^ 2 * τ :=
          hR₀2_τ.trans (mul_le_mul_of_nonneg_right hnε2_ge hτ_pos.le)
        have h2 : 1 ≤ ((1 / 8 : ℝ) - C) * ((n : ℝ) * ε n ^ 2 * τ) := by nlinarith
        calc (4 : ℝ) = 1 * 4 := by norm_num
          _ ≤ (((1 / 8 : ℝ) - C) * ((n : ℝ) * ε n ^ 2 * τ)) * K ^ 2 :=
              mul_le_mul h2 hK2 (by norm_num) (by positivity)
          _ = ((1 / 8 : ℝ) - C) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2 := by ring
      have hbound2 : 4 ≤ ((1 / 8 : ℝ) - C * τ) * (n : ℝ) * ε n ^ 2 * K ^ 2 := by
        have h1 : 16 ≤ (n : ℝ) * ε n ^ 2 := by nlinarith
        have h2 : 1 ≤ ((1 / 8 : ℝ) - C * τ) * ((n : ℝ) * ε n ^ 2) := by nlinarith
        calc (4 : ℝ) = 1 * 4 := by norm_num
          _ ≤ (((1 / 8 : ℝ) - C * τ) * ((n : ℝ) * ε n ^ 2)) * K ^ 2 :=
              mul_le_mul h2 hK2 (by norm_num) (by positivity)
          _ = ((1 / 8 : ℝ) - C * τ) * (n : ℝ) * ε n ^ 2 * K ^ 2 := by ring
      let P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
      let E_y : Set (Fin n → ℝ) := {y | |sampleMean y| ≤ u / 2}
      have hE_meas : MeasurableSet E_y :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_sampleMean n)) measurable_const
      have hE_compl_le : P_n.real E_yᶜ ≤ Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 * K ^ 2) := by
        have hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) P_n :=
          iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
        have hX : ∀ i : Fin n, HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal 0 1) P_n := fun i ↦
          ⟨(measurable_pi_apply i).aemeasurable,
            (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i).map_eq⟩
        have hsum_eq : ∀ y : Fin n → ℝ, sampleMean y = ∑ i : Fin n, (n : ℝ)⁻¹ * y i :=
          fun y ↦ by rw [sampleMean_def, Finset.mul_sum]
        have hvar_sum : ∑ _i : Fin n, ((n : ℝ)⁻¹) ^ 2 * ((1 : ℝ≥0) : ℝ) ≤ (n : ℝ)⁻¹ := by
          simp only [NNReal.coe_one, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have := hn_pos.ne'; field_simp; rfl
        have htail_sm := measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal hind hX
          (fun _ ↦ (n : ℝ)⁻¹) Finset.univ (by positivity : 0 ≤ u / 2)
          (inv_pos.mpr hn_pos) hvar_sum
        simp_rw [← hsum_eq] at htail_sm
        have hsub : E_yᶜ ⊆ {y : Fin n → ℝ | u / 2 ≤ |sampleMean y|} := fun y hy ↦ by
          change ¬ |sampleMean y| ≤ u / 2 at hy
          exact (lt_of_not_ge hy).le
        refine (measureReal_mono hsub).trans (htail_sm.trans ?_)
        rw [show (2 : ℝ) * Real.exp (-(u / 2) ^ 2 / (2 * (n : ℝ)⁻¹)) =
            Real.exp (-(u / 2) ^ 2 / (2 * (n : ℝ)⁻¹) + Real.log 2) by
          rw [Real.exp_add, Real.exp_log (by norm_num)]; ring]
        refine Real.exp_le_exp.mpr ?_
        have hexp_eq : -(u / 2) ^ 2 / (2 * (n : ℝ)⁻¹) =
            -(1 / 8 : ℝ) * (n : ℝ) * ε n ^ 2 * K ^ 2 := by
          dsimp only [u]; have := hn_pos.ne'; field_simp; ring
        rw [hexp_eq]; linarith
      have hE_ge : 1 - Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 * K ^ 2) ≤ P_n.real E_y := by
        rw [measureReal_compl hE_meas, probReal_univ] at hE_compl_le
        linarith
      refine hE_ge.trans (measureReal_mono fun y hy ↦ ?_)
      change |sampleMean y| ≤ u / 2 at hy
      change (powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1)).real
        (paramBall dist 0 u)ᶜ ≤ Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 * K ^ 2)
      rw [hpost_eq hn hτ_pos.le y]
      set μ_n := normalLocationPosteriorMean y 0 1 1 τ
      have hv_pos := normalLocationPosteriorVar_pos n hτ_pos.le 1 one_ne_zero
      let v_n : ℝ≥0 := NNReal.mk (normalLocationPosteriorVar n τ 1 1) hv_pos.le
      have hμ_abs : |μ_n| ≤ u / 2 := by
        have hv_eq : normalLocationPosteriorVar n τ 1 1 = ((n : ℝ) * τ + 1)⁻¹ := by
          rw [normalLocationPosteriorVar_def]; simp
        have hμ_eq : μ_n = (((n : ℝ) * τ + 1)⁻¹ * ((n : ℝ) * τ)) * sampleMean y := by
          dsimp only [μ_n]; rw [normalLocationPosteriorMean_def, hv_eq]
          simp only [one_pow, div_one, zero_add]; ring
        have hc_nn : 0 ≤ ((n : ℝ) * τ + 1)⁻¹ * ((n : ℝ) * τ) := by positivity
        have hc_le1 : ((n : ℝ) * τ + 1)⁻¹ * ((n : ℝ) * τ) ≤ 1 := by
          rw [inv_mul_eq_div, div_le_one (by positivity)]
          linarith
        rw [hμ_eq, abs_mul, abs_of_nonneg hc_nn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc_le1).trans hy
      have hsub_union : (paramBall dist (0 : ℝ) u)ᶜ ⊆
          {θ : ℝ | u / 2 ≤ θ - μ_n} ∪ {θ : ℝ | u / 2 ≤ -(θ - μ_n)} := fun θ hθ ↦ by
        rw [mem_compl_paramBall_iff, Real.dist_eq, sub_zero] at hθ
        have htri : |θ| ≤ |θ - μ_n| + |μ_n| := by
          simpa [sub_add_cancel] using abs_add_le (θ - μ_n) μ_n
        have hle : u / 2 ≤ |θ - μ_n| := by linarith
        exact le_abs.mp hle
      have hlaw : HasLaw (fun θ : ℝ ↦ θ - μ_n) (gaussianReal 0 v_n) (gaussianReal μ_n v_n) :=
        ⟨(measurable_id.sub measurable_const).aemeasurable,
          by simpa only [sub_self] using gaussianReal_map_sub_const (μ := μ_n) (v := v_n) μ_n⟩
      have hsubg := hlaw.hasSubgaussianMGF_gaussianReal_zero
      have hpost_tail : (gaussianReal μ_n v_n).real (paramBall dist (0 : ℝ) u)ᶜ ≤
          2 * Real.exp (-(u / 2) ^ 2 / (2 * (v_n : ℝ))) := by
        have h1 := hsubg.measure_ge_le (by positivity : 0 ≤ u / 2)
        have h2 := hsubg.neg.measure_ge_le (by positivity : 0 ≤ u / 2)
        change (gaussianReal μ_n v_n).real {θ : ℝ | u / 2 ≤ -(θ - μ_n)} ≤ _ at h2
        refine (measureReal_mono hsub_union).trans ((measureReal_union_le _ _).trans ?_)
        linarith
      refine hpost_tail.trans ?_
      rw [show (2 : ℝ) * Real.exp (-(u / 2) ^ 2 / (2 * (v_n : ℝ))) =
          Real.exp (-(u / 2) ^ 2 / (2 * (v_n : ℝ)) + Real.log 2) by
        rw [Real.exp_add, Real.exp_log (by norm_num)]; ring]
      refine Real.exp_le_exp.mpr ?_
      have hv_eq : (v_n : ℝ) = ((n : ℝ) * τ + 1)⁻¹ := by
        change normalLocationPosteriorVar n τ 1 1 = ((n : ℝ) * τ + 1)⁻¹
        rw [normalLocationPosteriorVar_def]; simp
      have hexp_le : -(u / 2) ^ 2 / (2 * (v_n : ℝ)) ≤
          -(1 / 8 : ℝ) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2 := by
        rw [hv_eq, show -(u / 2) ^ 2 / (2 * ((n : ℝ) * τ + 1)⁻¹) =
            -((n : ℝ) * τ + 1) * (u ^ 2 / 8) by field_simp; ring]
        have hu2 : u ^ 2 / 8 ≥ 0 := by positivity
        have : (n : ℝ) * τ ≤ (n : ℝ) * τ + 1 := by linarith
        nlinarith [show u ^ 2 = ε n ^ 2 * K ^ 2 by dsimp only [u]; ring]
      linarith
  · intro n hn
    have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    dsimp only [ν]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le1 : ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      rw [max_eq_left hn]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
    have hR : 2 ≤ ε₀ := by dsimp only [ε₀]; linarith
    nlinarith
  · intro n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    let P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let E : Set (Fin n → ℝ) := {y | dist (sampleMean y) 0 ≤ ν n / √(1 / 4 : ℝ)}
    have hE_meas : MeasurableSet E :=
      measurableSet_le ((measurable_sampleMean n).dist measurable_const) measurable_const
    have hν_pos : 0 < ν n := Real.rpow_pos_of_pos (by positivity) _
    have hE_compl_le : P_n.real Eᶜ ≤ ν n := by
      have hpt : ∀ᵐ y ∂P_n.restrict Eᶜ, (2 * ν n) ^ 2 ≤ sampleMean y ^ 2 := by
        filter_upwards [ae_restrict_mem hE_meas.compl] with y hy
        change ¬ dist (sampleMean y) 0 ≤ ν n / √(1 / 4 : ℝ) at hy
        rw [hsqrt, div_div_eq_mul_div, div_one, mul_comm, Real.dist_eq, sub_zero] at hy
        have hlt : 2 * ν n < |sampleMean y| := lt_of_not_ge hy
        have hsq := pow_le_pow_left₀ (by positivity) hlt.le 2
        rwa [sq_abs] at hsq
      have hset : P_n.real Eᶜ * (2 * ν n) ^ 2 ≤ ∫ y, sampleMean y ^ 2 ∂P_n :=
        calc P_n.real Eᶜ * (2 * ν n) ^ 2
            = ∫ _ in Eᶜ, (2 * ν n) ^ 2 ∂P_n := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ y in Eᶜ, sampleMean y ^ 2 ∂P_n :=
              integral_mono_ae (integrable_const _) (integrable_sq_sampleMean n).integrableOn hpt
          _ ≤ ∫ y, sampleMean y ^ 2 ∂P_n :=
              setIntegral_le_integral (integrable_sq_sampleMean n) (ae_of_all _ fun _ ↦ sq_nonneg _)
      rw [integral_sampleMean_sq_pi_gaussianReal hn] at hset
      have hsq_eq : (2 * ν n) ^ 2 = 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [ν]
        rw [max_eq_left hn, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2,
          ← Real.rpow_mul hn_pos.le]
        congr 2 <;> norm_num
      rw [hsq_eq] at hset
      have hinv_eq : (n : ℝ)⁻¹ / (4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
          (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_add hn_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]
        have hne : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        rw [← h1]; field_simp [hne]
      have hle_div : P_n.real Eᶜ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        hinv_eq ▸ (le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)))).mpr hset
      have hpow_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ν n := by
        dsimp only [ν]; rw [max_eq_left hn]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      nlinarith
    rw [measureReal_compl hE_meas, probReal_univ] at hE_compl_le
    linarith

/-- KL posterior concentration on the unit-variance Normal location model derived via
`HasPosteriorConcentration.hasKLPosteriorConcentration` and `normalLocation_isLocalKLLipschitz`. -/
theorem normalLocation_hasKLPosteriorConcentration {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hτ_le : τMin ≤ τMax) :
    ∃ (C_KL : ℝ) (ε_KL : ℕ → ℝ),
      HasKLPosteriorConcentration volume
        (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (fun (n : ℕ) (_ : Fin n → ℝ) (θ x : ℝ) ↦ gaussianPDFReal θ 1 x)
        (fun _ τ y ↦ powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1))
        0 τMin τMax C_KL ε_KL :=
  (normalLocation_hasPosteriorConcentration hτMin hτ_le).hasKLPosteriorConcentration
    (isParamDivergence_dist ℝ) (normalLocation_isLocalKLLipschitz (by positivity))
    (by norm_num) (by norm_num) (fun _ ↦ le_rfl)

/-- Exact identification of `centeredGibbsPosterior` for `Ln n y θ = -(1 / 2) * θ ^ 2 +
θ * sampleMean y` at `θStar = 0` with `powerPosterior` for `normalLocationLikelihood y 1` across
every `n : ℕ`, `τ : ℝ`, and `y : Fin n → ℝ`. -/
theorem normalLocation_centeredGibbsPosterior_eq_powerPosterior (n : ℕ) (τ : ℝ) (y : Fin n → ℝ) :
    centeredGibbsPosterior (gaussianReal 0 1) n τ
        (fun θ : ℝ ↦ -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y) 0 =
      powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1) := by
  let Ln : ℝ → ℝ := fun θ ↦ -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y
  have hLn0 : Ln 0 = 0 := by simp [Ln]
  let c : ℝ := ((√(2 * Real.pi))⁻¹) ^ n * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, y i ^ 2)
  have hc_pos : 0 < c := by positivity
  have hlik_eq : ∀ θ : ℝ,
      normalLocationLikelihood y 1 θ = c * Real.exp ((n : ℝ) * Ln θ) := fun θ ↦ by
    rw [normalLocationLikelihood_apply]
    simp only [gaussianPDFReal_def, NNReal.coe_mk, one_pow, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
    have hsum_sq : ∑ i : Fin n, -(y i - θ) ^ 2 / 2 =
        (n : ℝ) * Ln θ + -(1 / 2 : ℝ) * ∑ i : Fin n, y i ^ 2 := by
      have hexp : ∑ i : Fin n, -(y i - θ) ^ 2 / 2 =
          -(1 / 2 : ℝ) * ∑ i : Fin n, (y i ^ 2 - 2 * y i * θ + θ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Ln]
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hsy : ∑ i : Fin n, y i = (n : ℝ) * sampleMean y := by
          rw [sampleMean_def, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
        rw [hsy]; dsimp only [Ln]; ring
    rw [hsum_sq, Real.exp_add]
    dsimp only [c]; ring
  let A : ℝ := c ^ τ
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hc_pos τ
  have hrpow_eq : ∀ θ : ℝ, normalLocationLikelihood y 1 θ ^ τ =
      A * Real.exp ((n : ℝ) * τ * (Ln θ - Ln 0)) := fun θ ↦ by
    rw [hlik_eq θ, Real.mul_rpow hc_pos.le (Real.exp_nonneg _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, hLn0, sub_zero]
    dsimp only [A]; congr 2; ring
  let Z : ℝ := centeredGibbsPartition (gaussianReal 0 1) n τ Ln 0
  have hpart_eq : powerPartition (gaussianReal 0 1) τ (normalLocationLikelihood y 1) = A * Z := by
    rw [powerPartition_def, show Z = ∫ θ, Real.exp ((n : ℝ) * τ * (Ln θ - Ln 0))
        ∂(gaussianReal 0 1) from centeredGibbsPartition_def _ _ _ _ _, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hrpow_eq)
  change centeredGibbsPosterior (gaussianReal 0 1) n τ Ln 0 = _
  rw [centeredGibbsPosterior_eq_withDensity, powerPosterior_def]
  congr 1; ext θ
  rw [powerDensity_apply, hpart_eq, hrpow_eq θ]
  congr 1
  rcases eq_or_ne Z 0 with hZ0 | hZne
  · rw [show centeredGibbsPartition (gaussianReal 0 1) n τ Ln 0 = Z from rfl, hZ0,
      div_zero, mul_zero, inv_zero, zero_mul]
  · have hA_ne : A ≠ 0 := hA_pos.ne'
    calc Real.exp ((n : ℝ) * τ * (Ln θ - Ln 0)) / Z
        = (Z⁻¹ * (A⁻¹ * A)) * Real.exp ((n : ℝ) * τ * (Ln θ - Ln 0)) := by
          rw [inv_mul_cancel₀ hA_ne, mul_one, div_eq_mul_inv, mul_comm]
      _ = (A * Z)⁻¹ * (A * Real.exp ((n : ℝ) * τ * (Ln θ - Ln 0))) := by
          rw [mul_inv]; ring

/-- Uniform empirical-objective decay `HasUniformLossDecay` on the unit-variance Normal location
model for `τSeq n = n ^ (-1 / 2)` and `s n = n ^ (-1 / 6)`. -/
theorem normalLocation_hasUniformLossDecay :
    HasUniformLossDecay
      (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (fun (_ : ℕ) y θ ↦ -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y)
      dist 0
      (fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      (fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)))
      (1 / 4 : ℝ) := by
  let τSeq : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  let s : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ))
  have hnat_max1 : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
  refine ⟨by norm_num, fun _ ↦ Real.rpow_pos_of_pos (by positivity) _,
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hnat_max1,
    fun _ ↦ Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩
  · have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [max_eq_left hn, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 6 : ℝ))) 2,
      ← Real.rpow_mul hn_pos.le]
    symm
    calc (n : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ) * ((2 : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) *
            ((n : ℝ) ^ (-(1 / 6 : ℝ) * ((2 : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 6 : ℝ) * ((2 : ℕ) : ℝ) + -(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (1 / 6 : ℝ) := by congr 1; norm_num
  · intro r hr
    let P_n : ∀ n : ℕ, Measure (Fin n → ℝ) :=
      fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    have hupper : Tendsto (fun n : ℕ ↦ 16 * (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul 16
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hτ_pos : 0 < τSeq n := Real.rpow_pos_of_pos (by positivity) _
    have hs_pos : 0 < s n := Real.rpow_pos_of_pos (by positivity) _
    let F : Set (Fin n → ℝ) := {y | s n ^ 2 / 16 ≤ sampleMean y ^ 2}
    have hF_meas : MeasurableSet F :=
      measurableSet_le measurable_const ((measurable_sampleMean n).pow_const 2)
    have hsub : {y : Fin n → ℝ | ∃ θ : ℝ, r n ≤ dist θ 0 ∧
          -((1 / 4 : ℝ) * (n : ℝ) * r n ^ 2 * τSeq n) <
            (n : ℝ) * τSeq n * ((-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y) -
              (-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y))} ⊆ F := by
      rintro y ⟨θ, hθ_dist, hloss⟩
      rw [Real.dist_eq, sub_zero] at hθ_dist
      have hr_pos : 0 < r n := lt_of_lt_of_le hs_pos (hr n)
      have hnτ_pos : 0 < (n : ℝ) * τSeq n := mul_pos hn_pos hτ_pos
      have hdiv : -(1 / 4 : ℝ) * r n ^ 2 < -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y := by
        by_contra! hle
        have hmul := mul_le_mul_of_nonneg_left hle hnτ_pos.le
        change _ < _ at hloss
        linarith
      have hid : -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y =
          -(3 / 8 : ℝ) * θ ^ 2 - (1 / 8 : ℝ) * (θ - 4 * sampleMean y) ^ 2 +
            2 * sampleMean y ^ 2 := by ring
      have hθ_sq : r n ^ 2 ≤ θ ^ 2 := by
        have h := pow_le_pow_left₀ hr_pos.le hθ_dist 2
        rwa [sq_abs] at h
      have hs_sq : s n ^ 2 ≤ r n ^ 2 := pow_le_pow_left₀ hs_pos.le (hr n) 2
      have hsq_nn : 0 ≤ (θ - 4 * sampleMean y) ^ 2 := sq_nonneg _
      change s n ^ 2 / 16 ≤ sampleMean y ^ 2
      linarith
    have hcheb : (P_n n).real F * (s n ^ 2 / 16) ≤ (n : ℝ)⁻¹ := by
      have hpt : ∀ᵐ y ∂(P_n n).restrict F, s n ^ 2 / 16 ≤ sampleMean y ^ 2 :=
        ae_restrict_mem hF_meas
      calc (P_n n).real F * (s n ^ 2 / 16)
          = ∫ _ in F, s n ^ 2 / 16 ∂(P_n n) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in F, sampleMean y ^ 2 ∂(P_n n) :=
            integral_mono_ae (integrable_const _) (integrable_sq_sampleMean n).integrableOn hpt
        _ ≤ ∫ y, sampleMean y ^ 2 ∂(P_n n) :=
            setIntegral_le_integral (integrable_sq_sampleMean n) (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ = (n : ℝ)⁻¹ := integral_sampleMean_sq_pi_gaussianReal hn
    have hF_le : (P_n n).real F ≤ 16 * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have hs_eq : s n ^ 2 = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        dsimp only [s]
        rw [max_eq_left hn, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 6 : ℝ))) 2,
          ← Real.rpow_mul hn_pos.le]
        congr 1; norm_num
      have hdiv_le := (le_div_iff₀ (by positivity : 0 < s n ^ 2 / 16)).mpr hcheb
      refine hdiv_le.trans_eq ?_
      rw [hs_eq, ← Real.rpow_neg_one, div_div_eq_mul_div, mul_comm _ (16 : ℝ),
        mul_div_assoc, ← Real.rpow_sub hn_pos]
      congr 2; norm_num
    exact (measureReal_mono hsub).trans hF_le

/-- Prior KL/variance neighborhood mass condition `HasPriorKLVNeighborhoodMass` on the
unit-variance Normal location model for `τSeq n = n ^ (-1 / 2)` and `t n = n ^ (-1 / 3)`. -/
theorem normalLocation_hasPriorKLVNeighborhoodMass :
    HasPriorKLVNeighborhoodMass (gaussianReal 0 1)
      (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (fun (_ : ℕ) y θ ↦ -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y)
      (fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2 / 2)
      (fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2)
      0
      (fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      (fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by
  let P_n : ∀ n : ℕ, Measure (Fin n → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let τSeq : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  let t : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
  let K : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2 / 2
  let V : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2
  have hnat_max1 : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
  have hmem_iff : ∀ (n : ℕ) (θ : ℝ),
      θ ∈ klvNeighborhood K V 0 (t n) ↔ |θ| ≤ √(t n) := fun n θ ↦ by
    rw [mem_klvNeighborhood_iff]
    dsimp only [K, V]
    simp only [zero_sub, neg_sq]
    rw [max_eq_right (by linarith [sq_nonneg θ]), ← Real.sqrt_sq_eq_abs]
    have ht_nn : 0 ≤ t n := Real.rpow_nonneg (by positivity) _
    exact ⟨fun h ↦ Real.sqrt_le_sqrt h, fun h ↦ by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (θ ^ 2)) h 2
      rwa [Real.sq_sqrt (sq_nonneg θ), Real.sq_sqrt ht_nn] at hsq⟩
  refine ⟨fun _ ↦ Real.rpow_pos_of_pos (by positivity) _,
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnat_max1, ?_,
    by fun_prop, by fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [max_eq_left hn]
    symm
    calc (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 3 : ℝ) + -(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (1 / 6 : ℝ) := by congr 1; norm_num
  · intro n
    have hsm : Measurable fun p : ℝ × (Fin n → ℝ) ↦ sampleMean p.2 :=
      (measurable_sampleMean n).comp measurable_snd
    fun_prop
  · intro n _ y
    have hmeas : Measurable fun θ : ℝ ↦
        Real.exp ((n : ℝ) * τSeq n * ((-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y) -
          (-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y))) := by fun_prop
    refine (integrable_const (Real.exp ((n : ℝ) * τSeq n * (sampleMean y ^ 2 / 2)))).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hnτ_nn : 0 ≤ (n : ℝ) * τSeq n := mul_nonneg (Nat.cast_nonneg n)
      (Real.rpow_nonneg (by positivity) _)
    have hquad : (-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y) -
        (-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y) ≤ sampleMean y ^ 2 / 2 := by
      have hsq : 0 ≤ (θ - sampleMean y) ^ 2 := sq_nonneg _
      linarith
    exact mul_le_mul_of_nonneg_left hquad hnτ_nn
  · intro n _ θ _
    have heq : (fun y : Fin n → ℝ ↦
        (-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y) -
          (-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y)) =
        fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * θ ^ 2 - θ * sampleMean y := by ext y; ring
    rw [heq]
    exact (integrable_const _).sub ((integrable_sampleMean n).const_mul θ)
  · intro n _ θ _
    have heq : (fun y : Fin n → ℝ ↦
        (-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y) -
          (-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y)) =
        fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * θ ^ 2 - θ * sampleMean y := by ext y; ring
    rw [heq, integral_sub (integrable_const _) ((integrable_sampleMean n).const_mul θ),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_sampleMean_pi_gaussianReal n]
    ring
  · intro n _ θ _
    have heq : (fun y : Fin n → ℝ ↦
        (((-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y) -
          (-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y)) - K 0 θ) ^ 2) =
        fun y : Fin n → ℝ ↦ θ ^ 2 * sampleMean y ^ 2 := by
      ext y; dsimp only [K]; ring
    rw [heq]
    exact (integrable_sq_sampleMean n).const_mul (θ ^ 2)
  · intro n hn θ _
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have heq : (fun y : Fin n → ℝ ↦
        (((-(1 / 2 : ℝ) * (0 : ℝ) ^ 2 + 0 * sampleMean y) -
          (-(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y)) - K 0 θ) ^ 2) =
        fun y : Fin n → ℝ ↦ θ ^ 2 * sampleMean y ^ 2 := by
      ext y; dsimp only [K]; ring
    rw [heq, integral_const_mul, integral_sampleMean_sq_pi_gaussianReal hn]
    have hmul : (n : ℝ) * (θ ^ 2 * (n : ℝ)⁻¹) = V 0 θ := by
      dsimp only [V]; have := hn_pos.ne'; field_simp; ring
    exact hmul.le
  · refine ⟨2 * (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hset : klvNeighborhood K V 0 (t n) = Icc (-√(t n)) (√(t n)) := by
      ext θ; rw [hmem_iff n θ, mem_Icc, abs_le]
    rw [hset]
    have hsqrt_eq : √(t n) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      dsimp only [t]
      rw [max_eq_left hn, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hsqrt_le1 : √(t n) ≤ 1 := by
      rw [hsqrt_eq]; exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
    have hmass := gaussianReal_centered_interval_real_ge (√(t n)) (Real.sqrt_nonneg _) hsqrt_le1
    have hscaled : (n : ℝ) * τSeq n * t n = (n : ℝ) ^ (1 / 6 : ℝ) := by
      dsimp only [t, τSeq]; rw [max_eq_left hn]
      calc (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
            rw [Real.rpow_one, mul_assoc]
        _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + -(1 / 3 : ℝ))) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (1 / 6 : ℝ) := by congr 1; norm_num
    have hexp_le : Real.exp (-2 * (n : ℝ) * τSeq n * t n) ≤ √(t n) := by
      rw [show -2 * (n : ℝ) * τSeq n * t n = -(2 * (n : ℝ) ^ (1 / 6 : ℝ)) by
        linear_combination -2 * hscaled, hsqrt_eq]
      have h16_nn : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hn_pos.le _
      have hexp_ge : (n : ℝ) ^ (1 / 6 : ℝ) ≤ Real.exp (2 * (n : ℝ) ^ (1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (n : ℝ) ^ (1 / 6 : ℝ))]
      rw [Real.rpow_neg hn_pos.le, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hn_pos _)]
      exact hexp_ge
    calc (2 * (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))) *
          Real.exp (-2 * (n : ℝ) * τSeq n * t n)
        ≤ (2 * (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))) * √(t n) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ (gaussianReal 0 1).real (Icc (-√(t n)) (√(t n))) := hmass

/-- **Joint shrinking-temperature TV, expected TV, and KL predictive corollary** on the
unit-variance Normal location model with $\tau_n = n^{-1/2}$ and $\varepsilon_n = n^{-1/6}$,
combining `shrinking_temp_predictive_tvd_bound`, `shrinking_temp_predictive_tvd_expectation`, and
`shrinking_temp_predictive_kl_bound` on `powerPosterior (gaussianReal 0 1) (τSeq n)
(normalLocationLikelihood y 1)`. -/
theorem normalLocation_shrinking_temp_joint_corollary :
    let P : ∀ n : ℕ, Measure (Fin n → ℝ) :=
      fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let τSeq : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    let εSeq : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ))
    let pred : ∀ n : ℕ, (Fin n → ℝ) → Measure ℝ :=
      fun n y ↦ predictiveMeasure volume (fun θ x ↦ gaussianPDFReal θ 1 x)
        (powerPosterior (gaussianReal 0 1) (τSeq n) (normalLocationLikelihood y 1))
    (∃ (C_tv : ℝ) (rem_tv : ℕ → ℝ),
      0 < C_tv ∧ (∀ n : ℕ, 0 ≤ rem_tv n) ∧ Tendsto rem_tv atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ C_tv * εSeq n + rem_tv n) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ (P n).real {y : Fin n → ℝ |
          predictiveTvDist (gaussianReal 0 1) (pred n y) ≤ C_tv * εSeq n + rem_tv n})
          atTop (nhds 1)) ∧
    Tendsto (fun n : ℕ ↦ ∫ y : Fin n → ℝ,
      predictiveTvDist (gaussianReal 0 1) (pred n y) ∂(P n)) atTop (nhds 0) ∧
    (∃ (C_kl : ℝ) (rem_kl : ℕ → ℝ),
      0 < C_kl ∧ (∀ n : ℕ, 0 ≤ rem_kl n) ∧ Tendsto rem_kl atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ C_kl * εSeq n ^ 2 + rem_kl n) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ (P n).real {y : Fin n → ℝ |
          InformationTheory.klDiv (gaussianReal 0 1) (pred n y) ≠ ∞ ∧
          (InformationTheory.klDiv (gaussianReal 0 1) (pred n y)).toReal ≤
            C_kl * εSeq n ^ 2 + rem_kl n}) atTop (nhds 1)) := by
  intro P τSeq εSeq pred
  have hnat_max1 : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
  have hτ_zero : Tendsto τSeq atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat_max1
  have hf := normalLocation_isPredictiveModelFamily
  have hd := isParamDivergence_dist ℝ
  have hd_meas : Measurable (fun θ : ℝ ↦ dist θ 0) := measurable_id.dist measurable_const
  have hlip := normalLocation_isLocalHellingerLipschitz (ε₀ := 1) one_pos
  have hkl := normalLocation_isLocalKLLipschitz (ε₀ := 1) one_pos
  have hdecay := normalLocation_hasUniformLossDecay
  have hprior := normalLocation_hasPriorKLVNeighborhoodMass
  have htvd := shrinking_temp_predictive_tvd_bound hf hd hd_meas hlip hdecay hprior hτ_zero
  have hexp := shrinking_temp_predictive_tvd_expectation hf hd hd_meas hlip hdecay hprior hτ_zero
  have hklb := shrinking_temp_predictive_kl_bound hf hd hd_meas hkl hdecay hprior hτ_zero
  dsimp only at htvd hklb
  have hε_eq : ∀ n : ℕ, max (((max n 1 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)))
      √(((max n 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) = εSeq n := fun n ↦ by
    have hnn : 0 ≤ ((max n 1 : ℕ) : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn,
      show -(1 / 3 : ℝ) * (1 / 2 : ℝ) = -(1 / 6 : ℝ) by norm_num, max_self]
  have hpred_eq : ∀ (n : ℕ) (y : Fin n → ℝ),
      predictiveMeasure volume (fun θ x ↦ gaussianPDFReal θ 1 x)
        (centeredGibbsPosterior (gaussianReal 0 1) n (((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
          (fun θ ↦ -(1 / 2 : ℝ) * θ ^ 2 + θ * sampleMean y) 0) = pred n y := fun n y ↦ by
    dsimp only [pred, τSeq]
    rw [normalLocation_centeredGibbsPosterior_eq_powerPosterior]
  simp_rw [hε_eq] at htvd hklb
  simp_rw [modelMeasure_gaussianPDFReal_one 0, hpred_eq] at htvd hexp hklb
  exact ⟨htvd, hexp, hklb⟩

/-- **Joint fixed-interval TV, expected TV, and KL predictive corollary** on the unit-variance
Normal location model over any compact positive temperature interval `[τMin, τMax]`, combining
`lemma_tvd_uniform`, `lemma_tvd_expectation`, and `lemma_kl` on `powerPosterior (gaussianReal 0 1)
τ (normalLocationLikelihood y 1)` and the plug-in predictive `gaussianReal (sampleMean y) 1`. -/
theorem normalLocation_fixed_interval_joint_corollary {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hτ_le : τMin ≤ τMax) :
    let P : ∀ n : ℕ, Measure (Fin n → ℝ) :=
      fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let pred : ∀ n : ℕ, ℝ → (Fin n → ℝ) → Measure ℝ :=
      fun _ τ y ↦ predictiveMeasure volume (fun θ x ↦ gaussianPDFReal θ 1 x)
        (powerPosterior (gaussianReal 0 1) τ (normalLocationLikelihood y 1))
    (∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
        1 - b n ≤ (P n).real {y : Fin n → ℝ |
          predictiveTvDist (gaussianReal (sampleMean y) 1) (pred n τ y) ≤ b n}) ∧
    (∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
      Tendsto (fun n : ℕ ↦ ∫ y : Fin n → ℝ,
        predictiveTvDist (gaussianReal 0 1) (pred n τ y) ∂(P n)) atTop (nhds 0)) ∧
    (∃ (C_KL : ℝ) (ε_KL rem : ℕ → ℝ),
      0 < C_KL ∧ Tendsto ε_KL atTop (nhds 0) ∧ (∀ n : ℕ, 0 ≤ rem n) ∧
      Tendsto rem atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
        1 - Real.exp (-C_KL * (n : ℝ) * τ * ε_KL n ^ 2) ≤
          (P n).real {y : Fin n → ℝ |
            InformationTheory.klDiv (gaussianReal 0 1) (pred n τ y) ≠ ∞ ∧
            (InformationTheory.klDiv (gaussianReal 0 1) (pred n τ y)).toReal ≤
              ε_KL n ^ 2 + Real.exp (-C_KL * (n : ℝ) * τ * ε_KL n ^ 2) + rem n}) := by
  intro P pred
  have hf := normalLocation_isPredictiveModelFamily
  have hd := isParamDivergence_dist ℝ
  have hconc := normalLocation_hasPosteriorConcentration hτMin hτ_le
  dsimp only at hconc
  set R₀ : ℝ := 4 * max 1 (√τMin)⁻¹
  set ε₀ : ℝ := 2 * R₀ + 1
  have hε₀_pos : 0 < ε₀ := by
    have : 1 ≤ max 1 (√τMin)⁻¹ := le_max_left _ _
    dsimp only [ε₀, R₀]; linarith
  have hlip := normalLocation_isLocalHellingerLipschitz hε₀_pos
  have hunif := lemma_tvd_uniform hf hd hlip hconc
  dsimp only at hunif
  refine ⟨⟨_, hunif.1, fun {n} hn {τ} hτ ↦ ?_⟩, fun {τ} hτ ↦ ?_, ?_⟩
  · have hstep := hunif.2 hn hτ
    simpa only [modelMeasure_gaussianPDFReal_one] using hstep
  · obtain ⟨rem, hrem_nn, hrem_zero, hbound⟩ := lemma_tvd_expectation hf hd hlip hconc hτ
    have hupper : Tendsto (fun n : ℕ ↦
        R₀ * ((max n 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) + rem n) atTop (nhds 0) := by
      simpa only [add_zero] using hconc.tendsto_ε.add hrem_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ predictiveTvDist_nonneg _ _) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := (hbound hn).2
    simpa only [modelMeasure_gaussianPDFReal_one] using hb
  · obtain ⟨C_KL, ε_KL, hkl_conc⟩ := normalLocation_hasKLPosteriorConcentration hτMin hτ_le
    obtain ⟨rem, hrem_nn, hrem_zero, hkl_ev⟩ := lemma_kl hf hkl_conc
    refine ⟨C_KL, ε_KL, rem, hkl_conc.C_pos, hkl_conc.tendsto_ε, hrem_nn, hrem_zero, ?_⟩
    filter_upwards [hkl_ev] with n hn
    intro τ hτ
    have hstep := hn hτ
    simpa only [modelMeasure_gaussianPDFReal_one] using hstep

end NormalLocationInstances

end Papers.arxiv_2408_08806
