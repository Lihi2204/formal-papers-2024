module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import PaperLib.InformationTheory.FisherInformation.ExponentialDistribution
public import PaperLib.Statistics.Sufficiency.Factorization
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2401_08622.EstimatorQuality
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Tilted

/-!
# Fisher Information, Cramér--Rao Efficiency, and Sufficiency

Formalization of Chapter "Statistical Methods", Section "Characteristics of an Estimator"
(score functions, Fisher information, the Cramér--Rao lower bound and efficiency, and sufficient
statistics with Neyman--Fisher factorization) under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2401_08622

/-! ### 4. Score Functions, Fisher Information, Cramér–Rao Lower Bound, and Efficiency -/
section FisherAndEfficiency

/-- Efficiency of an estimator $T$ for $\theta$ in family $P$:
$\mathrm{Eff}(T, P, \theta) = I_P(\theta)^{-1} / \mathrm{Var}_{P_\theta}(T)$. -/
noncomputable def estimatorEfficiency {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → ℝ) (P : ℝ → Measure Ω) (θ : ℝ) : ℝ :=
  (fisherInfo P θ).toReal⁻¹ / Var[T; P θ]

/-- Definitional unfolding of `estimatorEfficiency`. -/
theorem estimatorEfficiency_def {Ω : Type*} [MeasurableSpace Ω] :
    (estimatorEfficiency : (Ω → ℝ) → (ℝ → Measure Ω) → ℝ → ℝ) =
      fun T P θ ↦ (fisherInfo P θ).toReal⁻¹ / Var[T; P θ] := by rfl

/-- Evaluation lemma for `estimatorEfficiency`. -/
@[simp] theorem estimatorEfficiency_apply {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → ℝ) (P : ℝ → Measure Ω) (θ : ℝ) :
    estimatorEfficiency T P θ = (fisherInfo P θ).toReal⁻¹ / Var[T; P θ] := by rfl

/-- Score mean zero and Fisher information variance identity (`HasScoreAt`). -/
theorem score_expectation_zero_and_fisherInfo_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    ∫ x, u x ∂(P θ) = 0 ∧ (fisherInfo P θ).toReal = Var[u; P θ] :=
  ⟨h.integral_eq_zero, h.toReal_fisherInfo_eq_variance⟩

/-- Tensorization of Fisher information for i.i.d. samples: $I_{\iota}(\theta) = |\iota| I(\theta)$.
-/
theorem fisherInfo_pi_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ P t) θ =
      (Fintype.card ι : ℝ≥0∞) * fisherInfo P θ := h.fisherInfo_pi

/-- Scalar Cramér–Rao lower bound and efficiency $\le 1$ for locally unbiased estimators. -/
theorem cramerRao_unbiased_and_efficiency_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u)
    {T : Ω → ℝ} (hT_meas : Measurable T) (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    (hunb : ∀ᶠ t in 𝓝 θ, ∫ x, T x ∂(P t) = t) :
    1 ≤ Var[T; P θ] * (fisherInfo P θ).toReal ∧
      (fisherInfo P θ).toReal⁻¹ ≤ Var[T; P θ] ∧
      estimatorEfficiency T P θ ≤ 1 := by
  have h1 := h.one_le_variance_mul_fisherInfo_of_unbiased hT_meas hT_lp hT_cont hunb
  have h2 : (fisherInfo P θ).toReal⁻¹ ≤ Var[T; P θ] := by
    simpa only [one_div] using h.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  have hv_pos : 0 < Var[T; P θ] := by
    by_contra hv0
    have : Var[T; P θ] = 0 := le_antisymm (not_lt.mp hv0) (variance_nonneg T (P θ))
    rw [this, zero_mul] at h1; linarith
  have heff : estimatorEfficiency T P θ ≤ 1 := by
    rw [estimatorEfficiency_apply, div_le_one hv_pos]; exact h2
  exact ⟨h1, h2, heff⟩

/-- Cramér–Rao equality for the exponential sample mean in rate and scale parametrizations. -/
theorem exp_sampleMean_efficiency (ι : Type*) [Fintype ι] [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) :
    let P_rate : ℝ → Measure (ι → ℝ) := fun t ↦ Measure.pi fun _ : ι ↦ expMeasure t
    let P_scale : ℝ → Measure (ι → ℝ) := fun η ↦ Measure.pi fun _ : ι ↦ expMeasure η⁻¹
    Var[expSampleMean ι; P_rate θ] = ((Fintype.card ι : ℝ) * θ ^ 2)⁻¹ ∧
      (fisherInfo P_rate θ).toReal = Fintype.card ι * (θ ^ 2)⁻¹ ∧
      (-(θ ^ 2)⁻¹) ^ 2 = Var[expSampleMean ι; P_rate θ] * (fisherInfo P_rate θ).toReal ∧
      estimatorEfficiency (expSampleMean ι) P_scale θ = 1 := by
  dsimp only
  refine ⟨variance_expSampleMean_pi_expMeasure ι hθ, toReal_fisherInfo_pi_expMeasure ι hθ,
    cramerRao_eq_expSampleMean_pi_expMeasure ι hθ, ?_⟩
  have hfi_s := ((hasScoreAt_expMeasure (inv_pos.mpr hθ)).pi (ι := ι)).fisherInfo_comp_hasDerivAt
    (hasDerivAt_inv hθ.ne')
  have hfi_eq : (fisherInfo (fun η ↦ Measure.pi fun _ : ι ↦ expMeasure η⁻¹) θ).toReal =
      (Fintype.card ι : ℝ) / θ ^ 2 := by
    rw [hfi_s, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      toReal_fisherInfo_pi_expMeasure ι (inv_pos.mpr hθ)]
    field_simp [hθ.ne']
  have hv_eq : Var[expSampleMean ι; Measure.pi fun _ : ι ↦ expMeasure θ⁻¹] =
      θ ^ 2 / (Fintype.card ι : ℝ) := by
    rw [variance_expSampleMean_pi_expMeasure ι (inv_pos.mpr hθ)]; field_simp [hθ.ne']
  rw [estimatorEfficiency_apply, hfi_eq, hv_eq]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hθ.ne', hn]

/-- Bernoulli sample mean attains Cramér–Rao efficiency $1$ for $\theta \in (0, 1)$. -/
theorem bernoulli_sampleMean_efficiency (ι : Type*) [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let P : ℝ → Measure (ι → Bool) := fun t ↦ Measure.pi fun _ : ι ↦ bernoulliParamMeasure t
    let T : (ι → Bool) → ℝ := fun x ↦ sampleMean (fun i ↦ bernoulliIndicator (x i))
    IsUnbiasedEstimator T (P θ) θ ∧
      Var[T; P θ] = θ * (1 - θ) / (Fintype.card ι : ℝ) ∧
      (fisherInfo P θ).toReal = (Fintype.card ι : ℝ) / (θ * (1 - θ)) ∧
      estimatorEfficiency T P θ = 1 := by
  dsimp only
  let P : ℝ → Measure (ι → Bool) := fun t ↦ Measure.pi fun _ : ι ↦ bernoulliParamMeasure t
  let T : (ι → Bool) → ℝ := fun x ↦ sampleMean (fun i ↦ bernoulliIndicator (x i))
  have : IsProbabilityMeasure (bernoulliParamMeasure θ) :=
    isProbabilityMeasure_bernoulliParamMeasure ⟨hθ.1.le, hθ.2.le⟩
  have hlaw : ∀ i : ι, HasLaw (fun x : ι → Bool ↦ bernoulliIndicator (x i))
      ((bernoulliParamMeasure θ).map bernoulliIndicator) (P θ) := fun i ↦
    ⟨Measurable.of_discrete.aemeasurable, by
      change Measure.map (bernoulliIndicator ∘ fun x : ι → Bool ↦ x i) (P θ) = _
      rw [← Measure.map_map (g := bernoulliIndicator) Measurable.of_discrete
          (measurable_pi_apply i),
        (measurePreserving_eval _ i).map_eq]⟩
  have hind : iIndepFun (fun (i : ι) (x : ι → Bool) ↦ bernoulliIndicator (x i)) (P θ) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ bernoulliIndicator)
      fun _ ↦ Measurable.of_discrete
  have i₀ : ι := Classical.arbitrary ι
  have hident : ∀ i : ι, IdentDistrib (fun x : ι → Bool ↦ bernoulliIndicator (x i))
      (fun x : ι → Bool ↦ bernoulliIndicator (x i₀)) (P θ) (P θ) := fun i ↦
    ⟨(hlaw i).aemeasurable, (hlaw i₀).aemeasurable, by rw [(hlaw i).map_eq, (hlaw i₀).map_eq]⟩
  have hmean0 : ∫ x, bernoulliIndicator (x i₀) ∂(P θ) = θ := by
    rw [← integral_map (φ := fun x : ι → Bool ↦ x i₀) (f := bernoulliIndicator)
        (measurable_pi_apply i₀).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      (measurePreserving_eval _ i₀).map_eq,
      integral_bernoulliIndicator_bernoulliParamMeasure hθ.1.le]
  have hunb : IsUnbiasedEstimator T (P θ) θ := by
    rw [isUnbiasedEstimator_iff_integral_eq]
    refine ⟨inferInstance, MemLp.of_discrete.integrable one_le_two, ?_⟩
    simpa [T, hmean0] using integral_sampleMean_of_identDistrib i₀ hident
      (MemLp.of_discrete.integrable one_le_two)
  have hvar0 : Var[fun x : ι → Bool ↦ bernoulliIndicator (x i₀); P θ] = θ * (1 - θ) := by
    dsimp only [P]
    rw [(measurePreserving_eval (fun _ : ι ↦ bernoulliParamMeasure θ) i₀).variance_fun_comp
        Measurable.of_discrete.aemeasurable,
      variance_bernoulliIndicator_bernoulliParamMeasure ⟨hθ.1.le, hθ.2.le⟩]
  have hvar : Var[T; P θ] = θ * (1 - θ) / (Fintype.card ι : ℝ) := by
    simpa [T, hvar0] using variance_sampleMean_eq_div i₀ hind hident MemLp.of_discrete
  have hfi : (fisherInfo P θ).toReal = (Fintype.card ι : ℝ) / (θ * (1 - θ)) := by
    have hpos : 0 ≤ 1 / (θ * (1 - θ)) :=
      div_nonneg zero_le_one (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))
    rw [(hasScoreAt_bernoulliParamMeasure hθ).fisherInfo_pi, fisherInfo_bernoulliParamMeasure hθ,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hpos, mul_one_div]
  have heff : estimatorEfficiency T P θ = 1 := by
    rw [estimatorEfficiency_apply, hfi, hvar]
    have hθ1 : θ * (1 - θ) ≠ 0 := mul_ne_zero hθ.1.ne' (sub_ne_zero.mpr hθ.2.ne')
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hθ1, hn]; exact div_self hθ1
  exact ⟨hunb, hvar, hfi, heff⟩

/-- Pointwise score function $k \mapsto k / \theta - 1$ for $\mathrm{Po}(\theta)$ ($\theta > 0$). -/
noncomputable def poissonScoreFun (θ : ℝ) (k : ℕ) : ℝ := (k : ℝ) / θ - 1

/-- Definitional unfolding of `poissonScoreFun`. -/
theorem poissonScoreFun_def (θ : ℝ) (k : ℕ) :
    poissonScoreFun θ k = (k : ℝ) / θ - 1 := by rfl

/-- Evaluation lemma for `poissonScoreFun`. -/
@[simp] theorem poissonScoreFun_apply (θ : ℝ) (k : ℕ) :
    poissonScoreFun θ k = (k : ℝ) / θ - 1 := by rfl

/-- Square-integrability of `poissonScoreFun θ` under `poissonMeasure θ.toNNReal` for `0 < θ`. -/
theorem memLp_poissonScoreFun {θ : ℝ} (_hθ : 0 < θ) :
    MemLp (poissonScoreFun θ) 2 (poissonMeasure θ.toNNReal) := by
  have hid : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure θ.toNNReal) := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    simpa [Real.rpow_two] using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      θ.toNNReal (p := 2) zero_le_two
  exact ((hid.const_mul θ⁻¹).sub (memLp_const 1)).congr_norm
    Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun k ↦ by simp [poissonScoreFun_apply, div_eq_inv_mul])

/-- The $L^2(\mathrm{Po}(\theta))$ score element representing $k \mapsto k / \theta - 1$. -/
noncomputable def poissonScore (θ : ℝ) : Lp ℝ 2 (poissonMeasure θ.toNNReal) := by
  classical
  exact if hθ : 0 < θ then (memLp_poissonScoreFun hθ).toLp (poissonScoreFun θ) else 0

/-- Almost-everywhere pointwise formula for `poissonScore θ` when `0 < θ`. -/
theorem poissonScore_ae_eq {θ : ℝ} (hθ : 0 < θ) :
    (poissonScore θ : ℕ → ℝ) =ᵐ[poissonMeasure θ.toNNReal] poissonScoreFun θ := by
  classical
  have hdef : poissonScore θ = (memLp_poissonScoreFun hθ).toLp (poissonScoreFun θ) := by
    simp [poissonScore, hθ]
  rw [hdef]; exact (memLp_poissonScoreFun hθ).coeFn_toLp

private lemma integrableExpSet_natCast_poissonOne :
    integrableExpSet (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) = Set.univ := by
  ext s; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  simpa [Function.comp_def] using (integrable_map_measure (μ := poissonMeasure 1)
    (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ ↦ Real.exp (s * x))
    (by fun_prop) (by fun_prop)).1
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure 1 s)

private lemma mgf_natCast_poissonOne (s : ℝ) :
    mgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) s = Real.exp (Real.exp s - 1) := by
  have hmap : mgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) s =
      mgf id ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) s := by
    rw [mgf, mgf, integral_map measurable_from_top.aemeasurable (by fun_prop)]
    rfl
  rw [hmap, show mgf id ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) s =
      Real.exp ((1 : ℝ≥0) * (Real.exp s - 1)) from
        congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure 1) s,
    NNReal.coe_one, one_mul]

private lemma tilted_natCast_poissonOne {t : ℝ} (ht : 0 < t) :
    (poissonMeasure 1).tilted (Real.log t * (fun k : ℕ ↦ (k : ℝ)) ·) =
      poissonMeasure t.toNNReal := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hmgf : mgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) (Real.log t) = Real.exp (t - 1) := by
    rw [mgf_natCast_poissonOne, Real.exp_log ht]
  rw [tilted_mul_apply_mgf' (measurableSet_singleton k), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm, poissonMeasure_singleton,
    poissonMeasure_singleton, hmgf, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hlog : Real.exp (Real.log t * (k : ℝ)) = t ^ k := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log ht]
  rw [NNReal.coe_one, one_pow, mul_one, hlog, Real.coe_toNNReal t ht.le, Real.exp_sub,
    Real.exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos 1).ne', (Real.exp_pos t).ne']

/-- For every $\theta > 0$, $t \mapsto \mathrm{Po}(t_+)$ is differentiable in quadratic mean at
$\theta$ with score `poissonScore θ`. -/
theorem hasScoreAt_poissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    HasScoreAt (fun t : ℝ ↦ poissonMeasure t.toNNReal) θ (poissonScore θ) := by
  let μ := poissonMeasure 1
  let X : ℕ → ℝ := fun k ↦ (k : ℝ)
  have : NeZero μ := ⟨fun h ↦ by
    have := congrArg (fun m : Measure ℕ ↦ m {0}) h
    simp [μ, poissonMeasure_singleton] at this
    linarith [Real.exp_pos (-1 : ℝ)]⟩
  have hη : Real.log θ ∈ interior (integrableExpSet X μ) := by
    rw [integrableExpSet_natCast_poissonOne, interior_univ]; exact Set.mem_univ _
  have hcomp := (hasScoreAt_tilted_mul (μ := μ) (X := X) hη).comp_hasDerivAt
    (Real.hasDerivAt_log hθ.ne')
  have hfam : (fun t : ℝ ↦ μ.tilted (Real.log t * X ·)) =ᶠ[𝓝 θ]
      fun t : ℝ ↦ poissonMeasure t.toNNReal := by
    filter_upwards [eventually_gt_nhds hθ] with t ht; exact tilted_natCast_poissonOne ht
  have hθ_eq : μ.tilted (Real.log θ * X ·) = poissonMeasure θ.toNNReal := hfam.self_of_nhds
  let Pθ := μ.tilted (Real.log θ * X ·)
  have hcgf : cgf X μ = fun s : ℝ ↦ Real.exp s - 1 := by
    ext s; rw [cgf, mgf_natCast_poissonOne, Real.log_exp]
  have hderiv_cgf : deriv (cgf X μ) (Real.log θ) = θ := by
    rw [hcgf, ((Real.hasDerivAt_exp (Real.log θ)).sub_const 1).deriv, Real.exp_log hθ]
  have hu_ae : ((θ⁻¹ • tiltedScore X μ hη : Lp ℝ 2 Pθ) : ℕ → ℝ) =ᵐ[Pθ] poissonScore θ := by
    have h1 := Lp.coeFn_smul θ⁻¹ (tiltedScore X μ hη)
    have h2 := tiltedScore_ae_eq (X := X) (μ := μ) hη
    have h3 : (poissonScore θ : ℕ → ℝ) =ᵐ[Pθ] poissonScoreFun θ := by
      change (poissonScore θ : ℕ → ℝ) =ᵐ[μ.tilted (Real.log θ * X ·)] poissonScoreFun θ
      rw [hθ_eq]; exact poissonScore_ae_eq hθ
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
    rw [hk1, Pi.smul_apply, smul_eq_mul, hk2, hderiv_cgf, hk3, poissonScoreFun_apply]
    dsimp [X]; field_simp [hθ.ne']
  exact hcomp.congr_nhds hfam hu_ae

/-- Single-observation Fisher information of $\mathrm{Po}(\theta)$ is $\theta^{-1}$ ($\theta > 0$).
-/
theorem fisherInfo_poissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t : ℝ ↦ poissonMeasure t.toNNReal) θ = ENNReal.ofReal θ⁻¹ := by
  have hvar := (hasScoreAt_poissonMeasure hθ).toReal_fisherInfo_eq_variance
  have hv_nat : Var[fun k : ℕ ↦ (k : ℝ); poissonMeasure θ.toNNReal] = θ := by
    rw [TauCeti.Probability.variance_natCast_poissonMeasure, Real.coe_toNNReal θ hθ.le]
  have hvar_eq : Var[poissonScore θ; poissonMeasure θ.toNNReal] = θ⁻¹ := by
    have hcongr : Var[poissonScore θ; poissonMeasure θ.toNNReal] =
        Var[fun k : ℕ ↦ θ⁻¹ * ((k : ℝ) - θ); poissonMeasure θ.toNNReal] := by
      refine variance_congr ?_
      filter_upwards [poissonScore_ae_eq hθ] with k hk
      rw [hk, poissonScoreFun_apply]; field_simp [hθ.ne']
    rw [hcongr, variance_const_mul, variance_sub_const Measurable.of_discrete.aestronglyMeasurable,
      hv_nat]
    field_simp [hθ.ne']
  rw [← ENNReal.ofReal_toReal (hasScoreAt_poissonMeasure hθ).fisherInfo_ne_top, hvar, hvar_eq]

/-- Poisson sample mean attains Cramér–Rao efficiency $1$ for $\theta > 0$ (`statm.tex:900-936`).
-/
theorem poisson_sampleMean_efficiency (ι : Type*) [Fintype ι] [Nonempty ι] {θ : ℝ} (hθ : 0 < θ) :
    let P : ℝ → Measure (ι → ℕ) := fun t ↦ Measure.pi fun _ : ι ↦ poissonMeasure t.toNNReal
    let T : (ι → ℕ) → ℝ := fun x ↦ sampleMean (fun i ↦ (x i : ℝ))
    IsUnbiasedEstimator T (P θ) θ ∧
      Var[T; P θ] = θ / (Fintype.card ι : ℝ) ∧
      (fisherInfo P θ).toReal = (Fintype.card ι : ℝ) / θ ∧
      estimatorEfficiency T P θ = 1 := by
  dsimp only
  let P : ℝ → Measure (ι → ℕ) := fun t ↦ Measure.pi fun _ : ι ↦ poissonMeasure t.toNNReal
  let T : (ι → ℕ) → ℝ := fun x ↦ sampleMean (fun i ↦ (x i : ℝ))
  have hlaw : ∀ i : ι, HasLaw (fun x : ι → ℕ ↦ (x i : ℝ)) Po(ℝ, θ.toNNReal) (P θ) := fun i ↦
    ⟨(measurable_from_top.comp (measurable_pi_apply i)).aemeasurable, by
      change Measure.map (Nat.cast ∘ fun x : ι → ℕ ↦ x i) (P θ) = _
      rw [← Measure.map_map measurable_from_top (measurable_pi_apply i),
        (measurePreserving_eval _ i).map_eq]⟩
  have hind : iIndepFun (fun (i : ι) (x : ι → ℕ) ↦ (x i : ℝ)) (P θ) :=
    (iIndepFun_pi (μ := fun _ : ι ↦ poissonMeasure θ.toNNReal) fun _ ↦
      aemeasurable_id).comp (fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ measurable_from_top
  have hunb : IsUnbiasedEstimator T (P θ) θ := by
    simpa [T, Real.coe_toNNReal θ hθ.le] using (poisson_sampleMean_unbiased hlaw).2
  have i₀ : ι := Classical.arbitrary ι
  have hL2 : MemLp (fun x : ι → ℕ ↦ (x i₀ : ℝ)) 2 (P θ) :=
    (hlaw i₀).memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure θ.toNNReal 2)
  have hident : ∀ i : ι, IdentDistrib (fun x : ι → ℕ ↦ (x i : ℝ))
      (fun x : ι → ℕ ↦ (x i₀ : ℝ)) (P θ) (P θ) := fun i ↦
    ⟨(hlaw i).aemeasurable, (hlaw i₀).aemeasurable, by rw [(hlaw i).map_eq, (hlaw i₀).map_eq]⟩
  have hvar : Var[T; P θ] = θ / (Fintype.card ι : ℝ) := by
    rw [show T = fun x ↦ sampleMean (fun i ↦ (x i : ℝ)) from rfl,
      variance_sampleMean_eq_div i₀ hind hident hL2,
      TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure (hlaw i₀),
      Real.coe_toNNReal θ hθ.le]
  have hfi : (fisherInfo P θ).toReal = (Fintype.card ι : ℝ) / θ := by
    rw [(hasScoreAt_poissonMeasure hθ).fisherInfo_pi, fisherInfo_poissonMeasure hθ,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (inv_nonneg.mpr hθ.le),
      div_eq_mul_inv]
  have heff : estimatorEfficiency T P θ = 1 := by
    rw [estimatorEfficiency_apply, hfi, hvar]
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hθ.ne', hn]
  exact ⟨hunb, hvar, hfi, heff⟩

/-- A biased estimator can beat the unbiased Cramér–Rao bound (`statm.tex:895`): for
$\mathrm{Ber}(\theta)$ ($\theta \in (0, 1)$), both $0$ and $\frac{1}{2}\bar{X}$ have strictly
smaller variance than $I_n(\theta)^{-1}$. -/
theorem biased_estimator_beats_cramerRao (ι : Type*) [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let P : ℝ → Measure (ι → Bool) := fun t ↦ Measure.pi fun _ : ι ↦ bernoulliParamMeasure t
    let T_shrunk : (ι → Bool) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * sampleMean (fun i ↦ bernoulliIndicator (x i))
    Var[fun _ : ι → Bool ↦ (0 : ℝ); P θ] < (fisherInfo P θ).toReal⁻¹ ∧
      Var[T_shrunk; P θ] < (fisherInfo P θ).toReal⁻¹ := by
  dsimp only
  obtain ⟨_, hvar, hfi, _⟩ := bernoulli_sampleMean_efficiency ι hθ
  have hcr : (fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ bernoulliParamMeasure t) θ).toReal⁻¹ =
      θ * (1 - θ) / (Fintype.card ι : ℝ) := by
    rw [hfi]; field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']
  have hcr_pos : 0 < θ * (1 - θ) / (Fintype.card ι : ℝ) :=
    div_pos (mul_pos hθ.1 (sub_pos.mpr hθ.2)) (Nat.cast_pos.mpr Fintype.card_pos)
  have h0 : Var[fun _ : ι → Bool ↦ (0 : ℝ);
      Measure.pi fun _ : ι ↦ bernoulliParamMeasure θ] = 0 := by
    rw [variance_eq_integral aemeasurable_const]
    simp [sub_self]
  have hs : Var[fun x : ι → Bool ↦ (1 / 2 : ℝ) * sampleMean (fun i ↦ bernoulliIndicator (x i));
      Measure.pi fun _ : ι ↦ bernoulliParamMeasure θ] =
      (1 / 4 : ℝ) * (θ * (1 - θ) / (Fintype.card ι : ℝ)) := by
    rw [variance_const_mul, hvar]; ring
  exact ⟨by rw [h0, hcr]; exact hcr_pos, by rw [hs, hcr]; linarith⟩

end FisherAndEfficiency

/-! ### 5. Sufficiency and Neyman–Fisher Factorization -/
section Sufficiency

/-- **Neyman--Fisher Factorization Theorem** (`statm.tex:965–977`): on a countable discrete sample
space `Ω`, a measurable statistic `T : Ω → S` is sufficient for a parametric family of probability
measures `P : Θ → Measure Ω` if and only if there exist non-negative functions `g : Ω → ℝ` and
`h : S → Θ → ℝ` such that `(P θ).real {x} = g x * h (T x) θ` for all `θ : Θ` and `x : Ω`. -/
theorem neyman_fisher_factorization_iff {Θ Ω S : Type*}
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T) :
    IsSufficientStatistic P T ↔
      ∃ (g : Ω → ℝ) (h : S → Θ → ℝ),
        (∀ x, 0 ≤ g x) ∧ (∀ t θ, 0 ≤ h t θ) ∧
          ∀ θ x, (P θ).real {x} = g x * h (T x) θ := by
  constructor
  · intro hSuff
    classical
    let g : Ω → ℝ := fun x ↦
      if hx : ∃ θ, (P θ).map T {T x} ≠ 0 then
        ((P hx.choose)[{x} | T ⁻¹' {T x}]).toReal
      else 0
    let h : S → Θ → ℝ := fun t θ ↦ ((P θ).map T {t}).toReal
    refine ⟨g, h, fun x ↦ by dsimp [g]; split_ifs <;> positivity,
      fun _ _ ↦ ENNReal.toReal_nonneg, fun θ x ↦ ?_⟩
    by_cases hpos : (P θ).map T {T x} = 0
    · have hT0 : P θ (T ⁻¹' {T x}) = 0 := by
        rwa [Measure.map_apply hT (measurableSet_singleton (T x))] at hpos
      have hx0 : P θ {x} = 0 :=
        measure_mono_null (fun y (hy : y = x) ↦ by simp [hy]) hT0
      simp [h, measureReal_def, hx0, hpos]
    · have hex : ∃ θ', (P θ').map T {T x} ≠ 0 := ⟨θ, hpos⟩
      have hcond : (P hex.choose)[{x} | T ⁻¹' {T x}] = (P θ)[{x} | T ⁻¹' {T x}] :=
        hSuff.cond_eq_of_mem_support hT hex.choose_spec hpos (measurableSet_singleton x)
      have hTmeas : MeasurableSet (T ⁻¹' {T x}) := hT (measurableSet_singleton (T x))
      have hTmap : (P θ).map T {T x} = P θ (T ⁻¹' {T x}) :=
        Measure.map_apply hT (measurableSet_singleton (T x))
      have hTne0 : P θ (T ⁻¹' {T x}) ≠ 0 := hTmap ▸ hpos
      have hTnetop : P θ (T ⁻¹' {T x}) ≠ ⊤ := measure_ne_top (P θ) _
      have hinter : T ⁻¹' {T x} ∩ {x} = {x} := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl; rfl
      have hmul : (P θ)[{x} | T ⁻¹' {T x}] * (P θ).map T {T x} = P θ {x} := by
        rw [hTmap, cond_apply hTmeas, hinter, mul_comm, ← mul_assoc,
          ENNReal.mul_inv_cancel hTne0 hTnetop, one_mul]
      dsimp only [g, h]
      rw [dite_eq_left hex, hcond, ← ENNReal.toReal_mul, hmul, measureReal_def]
  · rintro ⟨g, h, hg, hh, hfac⟩
    refine isSufficientStatistic_of_factorization hT
      ⟨fun x ↦ ENNReal.ofReal (g x), fun θ t ↦ ENNReal.ofReal (h t θ),
        fun _ ↦ ENNReal.ofReal_ne_top, fun θ x ↦ ?_⟩
    rw [← ENNReal.ofReal_mul (hg x), ← hfac θ x, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (P θ) {x})]

private lemma sufficient_sampleMean_of_sum {Θ : Type*} (n : ℕ) [NeZero n]
    {P : Θ → Measure (Fin n → ℕ)}
    (hs : IsSufficientStatistic P (fun x : Fin n → ℕ ↦ ∑ i, x i)) :
    IsSufficientStatistic P (fun x : Fin n → ℕ ↦ sampleMean (fun i ↦ (x i : ℝ))) := by
  have hf : Function.Injective (fun s : ℕ ↦ (s : ℝ) / (n : ℝ)) := fun s₁ s₂ heq ↦ by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact Nat.cast_injective ((div_left_inj₀ hn).mp heq)
  have hcomp : ((fun s : ℕ ↦ (s : ℝ) / (n : ℝ)) ∘ fun x : Fin n → ℕ ↦ ∑ i, x i) =
      fun x : Fin n → ℕ ↦ sampleMean (fun i ↦ (x i : ℝ)) := by
    ext x; simp [sampleMean_apply, Fintype.card_fin, Nat.cast_sum]
  rw [← hcomp]
  exact hs.comp_of_injective (measurable_of_countable _) measurable_from_top hf

/-- The sample sum and sample mean are sufficient statistics for i.i.d. $\mathrm{Ber}(p)$ trials. -/
theorem bernoulli_sum_and_sampleMean_sufficient (n : ℕ) [NeZero n] :
    IsSufficientStatistic
        (fun p : unitInterval ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p))
        (fun x : Fin n → ℕ ↦ ∑ i, x i) ∧
      IsSufficientStatistic
        (fun p : unitInterval ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p))
        (fun x : Fin n → ℕ ↦ sampleMean (fun i ↦ (x i : ℝ))) :=
  ⟨isSufficientStatistic_sum_bernoulli n,
    sufficient_sampleMean_of_sum n (isSufficientStatistic_sum_bernoulli n)⟩

/-- The sample sum and sample mean are sufficient statistics for i.i.d. $\mathrm{Po}(r)$ trials
by Neyman--Fisher factorization (`isSufficientStatistic_of_factorization`). -/
theorem poisson_sum_and_sampleMean_sufficient (n : ℕ) [NeZero n] :
    IsSufficientStatistic
        (fun r : ℝ≥0 ↦ Measure.pi fun _ : Fin n ↦ poissonMeasure r)
        (fun x : Fin n → ℕ ↦ ∑ i, x i) ∧
      IsSufficientStatistic
        (fun r : ℝ≥0 ↦ Measure.pi fun _ : Fin n ↦ poissonMeasure r)
        (fun x : Fin n → ℕ ↦ sampleMean (fun i ↦ (x i : ℝ))) := by
  let h : (Fin n → ℕ) → ℝ≥0∞ := fun x ↦ (∏ i : Fin n, (Nat.factorial (x i) : ℝ≥0∞))⁻¹
  let g : ℝ≥0 → ℕ → ℝ≥0∞ := fun r s ↦
    ENNReal.ofReal (Real.exp (-((n : ℝ) * (r : ℝ)))) * (r : ℝ≥0∞) ^ s
  have hs : IsSufficientStatistic
      (fun r : ℝ≥0 ↦ Measure.pi fun _ : Fin n ↦ poissonMeasure r)
      (fun x : Fin n → ℕ ↦ ∑ i, x i) := by
    refine isSufficientStatistic_of_factorization (measurable_of_countable _) ⟨h, g, ?_, ?_⟩
    · intro x
      exact ENNReal.inv_ne_top.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · intro r x
      rw [Measure.pi_singleton]; simp_rw [poissonMeasure_singleton]
      have hterm : ∀ i : Fin n,
          ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ x i / (Nat.factorial (x i) : ℝ)) =
            (Nat.factorial (x i) : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal (Real.exp (-(r : ℝ))) * (r : ℝ≥0∞) ^ x i) := fun i ↦ by
        rw [div_eq_mul_inv,
          ENNReal.ofReal_mul (p := Real.exp (-(r : ℝ)) * (r : ℝ) ^ x i) (by positivity),
          ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
          ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal, mul_comm]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib,
        ← ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦
          Or.inl (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
        Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum]
      congr 2; ring_nf
  exact ⟨hs, sufficient_sampleMean_of_sum n hs⟩

private noncomputable def kernelUnif0 : Kernel ℝ ℝ :=
  Kernel.mk (fun t ↦ if 0 < t then TauCeti.Probability.uniformMeasure 0 t else Measure.dirac 0)
    ((TauCeti.Probability.measurable_uniformMeasure.comp
      (measurable_const.prodMk measurable_id)).ite measurableSet_Ioi measurable_const)

private lemma isMarkovKernel_kernelUnif0 : IsMarkovKernel kernelUnif0 := by
  refine ⟨fun t ↦ ?_⟩
  simp only [kernelUnif0, Kernel.coe_mk]
  split_ifs with ht
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  · infer_instance

private noncomputable def kernelPiUnifPair : ∀ m : ℕ, {κ : Kernel ℝ (Fin m → ℝ) // IsMarkovKernel κ}
  | 0 => ⟨Kernel.const ℝ (Measure.dirac (fun i : Fin 0 ↦ Fin.elim0 i)),
      inferInstanceAs (IsMarkovKernel (Kernel.const ℝ _))⟩
  | m + 1 =>
    have : IsMarkovKernel kernelUnif0 := isMarkovKernel_kernelUnif0
    have : IsMarkovKernel (kernelPiUnifPair m).1 := (kernelPiUnifPair m).2
    ⟨(kernelUnif0.prod (kernelPiUnifPair m).1).map
        (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons p.1 p.2),
      Kernel.IsMarkovKernel.map _ (by fun_prop)⟩

private lemma kernelPiUnif_apply (m : ℕ) (t : ℝ) :
    (kernelPiUnifPair m).1 t = Measure.pi fun _ : Fin m ↦ kernelUnif0 t := by
  have : IsMarkovKernel kernelUnif0 := isMarkovKernel_kernelUnif0
  induction m with
  | zero => refine (Measure.pi_eq fun s _ ↦ ?_).symm; simp [kernelPiUnifPair]
  | succ m ih =>
    have : IsMarkovKernel (kernelPiUnifPair m).1 := (kernelPiUnifPair m).2
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    dsimp [kernelPiUnifPair]
    rw [Kernel.map_apply' _ (by fun_prop) _ (MeasurableSet.univ_pi hs),
      Kernel.prod_apply]
    have hpre : (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons p.1 p.2) ⁻¹' Set.univ.pi s =
        s 0 ×ˢ Set.univ.pi (fun j : Fin m ↦ s j.succ) := by
      ext ⟨a, y⟩; simp [Fin.forall_fin_succ]
    rw [hpre, Measure.prod_prod, ih, Measure.pi_pi, Fin.prod_univ_succ]

/-- The sample maximum $X_{\max}$ is a sufficient statistic for i.i.d. $\mathrm{Unif}(0, \theta)$
samples ($\theta > 0$) for any positive sample size. -/
theorem uniform_sampleMax_sufficient (n : ℕ) [NeZero n] :
    IsSufficientStatistic
      (fun θ : {θ : ℝ // 0 < θ} ↦
        Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 θ.1)
      (fun x : Fin n → ℝ ↦ sampleMax x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have : IsMarkovKernel kernelUnif0 := isMarkovKernel_kernelUnif0
  have : IsMarkovKernel (kernelPiUnifPair m).1 := (kernelPiUnifPair m).2
  let ins : Fin (m + 1) → ℝ × (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun k p ↦ k.insertNth (α := fun _ ↦ ℝ) p.1 p.2
  have hmeas_ins : ∀ k : Fin (m + 1), Measurable (ins k) := fun k ↦
    measurable_pi_iff.mpr fun i ↦ by
      rcases eq_or_ne i k with rfl | hik
      · simpa [ins] using measurable_fst
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        have hcomp : (fun p : ℝ × (Fin m → ℝ) ↦ ins k p (k.succAbove j)) =
            (fun f : Fin m → ℝ ↦ f j) ∘ Prod.snd := by
          ext p; simp [ins]
        rw [hcomp]; exact (measurable_pi_apply j).comp measurable_snd
  let κBranch : Fin (m + 1) → Kernel ℝ (Fin (m + 1) → ℝ) := fun k ↦
    (Kernel.id.prod (kernelPiUnifPair m).1).map (ins k)
  have hmarkov_br : ∀ k : Fin (m + 1), IsMarkovKernel (κBranch k) := fun k ↦
    Kernel.IsMarkovKernel.map _ (hmeas_ins k)
  let κ₀ : Kernel ℝ (Fin (m + 1) → ℝ) :=
    Kernel.mk (fun t ↦ ((m + 1 : ℝ≥0∞))⁻¹ • ∑ k : Fin (m + 1), κBranch k t)
      (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp only [smul_apply, smul_eq_mul, ← Measure.sum_fintype,
          Measure.sum_apply _ hs, tsum_fintype]
        exact (Finset.measurable_sum _ fun k _ ↦ (κBranch k).measurable_coe hs).const_mul _)
  have hmarkov₀ : IsMarkovKernel κ₀ := ⟨fun t ↦ ⟨by
    simp only [κ₀, Kernel.coe_mk, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hsum1 : ∑ k : Fin (m + 1), κBranch k t Set.univ = ((m + 1 : ℕ) : ℝ≥0∞) := by
      simp [Finset.sum_const]
    rw [hsum1, Nat.cast_add, Nat.cast_one]; exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩⟩
  rw [isSufficientStatistic_iff]
  refine ⟨κ₀, hmarkov₀, fun θ ↦ ?_⟩
  let U := TauCeti.Probability.uniformMeasure 0 θ.1
  let Pθ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ U
  have : IsProbabilityMeasure U := TauCeti.Probability.isProbabilityMeasure_uniformMeasure θ.2
  have : IsProbabilityMeasure Pθ := inferInstance
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  let A : Set (Fin (m + 1) → ℝ) := Set.univ.pi s
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi hs
  rw [Measure.bind_apply hA_meas κ₀.aemeasurable,
    lintegral_map (κ₀.measurable_coe hA_meas) measurable_sampleMax]
  let R : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun k ↦
    {x | (∀ i, x i ∈ Set.Ioc 0 θ.1) ∧ (∀ i ≠ k, x i < x k)}
  have hR_meas : ∀ k, MeasurableSet (R k) := fun k ↦ by
    have hReq : R k =
        (⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ ↦ x i) ⁻¹' Set.Ioc 0 θ.1) ∩
        (⋂ i : Fin (m + 1), ⋂ (_ : i ≠ k), {x : Fin (m + 1) → ℝ | x i < x k}) := by
      ext x; simp [R]
    rw [hReq]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply k))
  have hR_disj : Pairwise (Function.onFun Disjoint R) := fun k₁ k₂ hne ↦
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ lt_asymm (hx1.2 k₂ hne.symm) (hx2.2 k₁ hne)
  have hU_sing : ∀ c : ℝ, U {c} = 0 := fun c ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left Real.volume_singleton]
  have hdiag_null : ∀ i j : Fin (m + 1), i ≠ j → Pθ {x | x i = x j} = 0 := fun i j hij ↦ by
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have he : MeasurePreserving e Pθ (U.prod (Measure.pi fun _ : Fin m ↦ U)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) i
    have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
    have hpre : {x : Fin (m + 1) → ℝ | x i = x j} = e ⁻¹' {p | p.1 = p.2 j'} := by
      ext x; simp [e, ← hj', Fin.removeNth_apply]
    rw [hpre, he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
    have hslice : ∀ y : Fin m → ℝ,
        (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} = {y j'} :=
      fun y ↦ by ext t; rfl
    simp [hslice, hU_sing]
  have hR_compl : Pθ (⋃ k, R k)ᶜ = 0 := by
    have hsub : (⋃ k, R k)ᶜ ⊆ (⋃ i, (fun x : Fin (m + 1) → ℝ ↦ x i) ⁻¹' (Set.Ioc 0 θ.1)ᶜ) ∪
        (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : Fin (m + 1) → ℝ | x i = x j}) := by
      intro x hx
      by_cases hIoc : ∀ i, x i ∈ Set.Ioc 0 θ.1
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1))) x
        have hnot : ¬ ∀ i ≠ k, x i < x k := fun h ↦ hx (Set.mem_iUnion.mpr ⟨k, hIoc, h⟩)
        push Not at hnot
        obtain ⟨i, hik, hle⟩ := hnot
        have hi_le : x i ≤ x k := hk ▸ Finset.le_sup' x (Finset.mem_univ i)
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
          ⟨hik, le_antisymm hi_le hle⟩⟩⟩)
      · push Not at hIoc; obtain ⟨i, hi⟩ := hIoc
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun i ↦ ?_)
      (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
        measure_iUnion_null fun hij ↦ hdiag_null i j hij))
    rw [(measurePreserving_eval (fun _ : Fin (m + 1) ↦ U) i).measure_preimage
      measurableSet_Ioc.compl.nullMeasurableSet]
    exact ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hL_split : ∫⁻ x, κ₀ (sampleMax x) A ∂Pθ =
      ∑ k : Fin (m + 1), ∫⁻ x in R k, κ₀ (x k) A ∂Pθ := by
    have hae_eq : (fun x ↦ κ₀ (sampleMax x) A) =ᵐ[Pθ]
        (⋃ k, R k).indicator (fun x ↦ κ₀ (sampleMax x) A) := by
      filter_upwards [ae_iff.mpr hR_compl] with x hx
      simp at hx; simp [hx]
    have hu : (⋃ k : Fin (m + 1), R k) = ⋃ k ∈ Finset.univ, R k := by ext x; simp
    rw [lintegral_congr_ae hae_eq, lintegral_indicator (MeasurableSet.iUnion hR_meas), hu,
      lintegral_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hR_disj hne) fun k _ ↦ hR_meas k]
    refine Finset.sum_congr rfl fun k _ ↦ setLIntegral_congr_fun (hR_meas k) fun x hx ↦ ?_
    have hmax : sampleMax x = x k := by
      rw [sampleMax_apply]
      exact le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦
          (eq_or_ne i k).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hx.2 i h).le)
        (Finset.le_sup' x (Finset.mem_univ k))
    rw [hmax]
  have hR_split : Pθ A = ∑ k : Fin (m + 1), Pθ (A ∩ R k) := by
    have hcompl_null : Pθ (A \ ⋃ k, R k) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl (s := A) (t := ⋃ k, R k)) hR_compl
    have hu : A ∩ ⋃ k, R k = ⋃ k ∈ Finset.univ, (A ∩ R k) := by ext x; simp
    rw [← measure_sdiff_add_inter A (MeasurableSet.iUnion hR_meas), hcompl_null, zero_add, hu,
      measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ (hR_disj hne).mono Set.inter_subset_right
        Set.inter_subset_right) fun k _ ↦ hA_meas.inter (hR_meas k)]
  have hκ_eval : ∀ {t : ℝ}, t ∈ Set.Ioc 0 θ.1 →
      κ₀ t A * (U (Set.Ioo 0 t)) ^ m =
        ((m + 1 : ℝ≥0∞))⁻¹ * (ENNReal.ofReal θ.1)⁻¹ ^ m *
          ∑ r : Fin (m + 1), (s r).indicator (1 : ℝ → ℝ≥0∞) t *
            ∏ j : Fin m, volume (s (r.succAbove j) ∩ Set.Ioc 0 t) := fun {t} ht ↦ by
    have ht0 : 0 < t := ht.1
    have hU_Ioo : U (Set.Ioo 0 t) = (ENNReal.ofReal θ.1)⁻¹ * ENNReal.ofReal t := by
      rw [TauCeti.Probability.uniformMeasure_apply, sub_zero,
        show Set.Ioo 0 t ∩ Set.Ioc 0 θ.1 = Set.Ioo 0 t from Set.inter_eq_left.mpr
          (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2)),
        Real.volume_Ioo, sub_zero]
    have hbr : ∀ r : Fin (m + 1), κBranch r t A * (U (Set.Ioo 0 t)) ^ m =
        (ENNReal.ofReal θ.1)⁻¹ ^ m * ((s r).indicator (1 : ℝ → ℝ≥0∞) t *
          ∏ j : Fin m, volume (s (r.succAbove j) ∩ Set.Ioc 0 t)) := fun r ↦ by
      dsimp [κBranch]
      rw [Kernel.map_apply' _ (hmeas_ins r) _ hA_meas, Kernel.prod_apply, Kernel.id_apply]
      have hpre : ins r ⁻¹' A =
          s r ×ˢ Set.univ.pi (fun j : Fin m ↦ s (r.succAbove j)) := by
        ext ⟨a, y⟩
        simp only [ins, A, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h
          refine ⟨by simpa using h r, fun j ↦ by simpa using h (r.succAbove j)⟩
        · rintro ⟨ha, hy⟩ i
          rcases eq_or_ne i r with rfl | hir
          · simpa using ha
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
            simpa using hy j
      rw [hpre, Measure.prod_prod, Measure.dirac_apply' _ (hs r)]
      by_cases htr : t ∈ s r
      · rw [Set.indicator_of_mem htr, Pi.one_apply, one_mul, kernelPiUnif_apply, Measure.pi_pi]
        have hfac : ∀ j : Fin m, kernelUnif0 t (s (r.succAbove j)) =
            (ENNReal.ofReal t)⁻¹ * volume (s (r.succAbove j) ∩ Set.Ioc 0 t) := fun j ↦ by
          simp only [kernelUnif0, Kernel.coe_mk, ite_eq_left ht0,
            TauCeti.Probability.uniformMeasure_apply, sub_zero]
        rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_fin, hU_Ioo, mul_pow]
        have hinv_cancel : (ENNReal.ofReal t)⁻¹ ^ m * (ENNReal.ofReal t) ^ m = 1 := by
          rw [← mul_pow, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht0).ne'
            ENNReal.ofReal_ne_top, one_pow]
        calc ((ENNReal.ofReal t)⁻¹ ^ m * ∏ j : Fin m, volume (s (r.succAbove j) ∩ Set.Ioc 0 t)) *
              ((ENNReal.ofReal θ.1)⁻¹ ^ m * (ENNReal.ofReal t) ^ m)
            = (ENNReal.ofReal θ.1)⁻¹ ^ m *
                (((ENNReal.ofReal t)⁻¹ ^ m * (ENNReal.ofReal t) ^ m) *
                  ∏ j : Fin m, volume (s (r.succAbove j) ∩ Set.Ioc 0 t)) := by ring
          _ = _ := by rw [hinv_cancel, one_mul]
      · simp [htr]
    simp only [κ₀, Kernel.coe_mk, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
      Measure.sum_apply _ hA_meas, tsum_fintype, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, hbr r]; ring
  let g : Fin (m + 1) → ℝ → ℝ≥0∞ := fun r t ↦
    (ENNReal.ofReal θ.1)⁻¹ ^ m * ((s r).indicator (1 : ℝ → ℝ≥0∞) t *
      ∏ j : Fin m, volume (s (r.succAbove j) ∩ Set.Ioc 0 t))
  have hg_meas : ∀ r : Fin (m + 1), Measurable (g r) := fun r ↦ by
    have hvol : ∀ j : Fin m, Measurable (fun t : ℝ ↦ volume (s (r.succAbove j) ∩ Set.Ioc 0 t)) :=
      fun j ↦ by
        let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ s (r.succAbove j) ∧ 0 < p.2 ∧ p.2 ≤ p.1}
        have hS : MeasurableSet S := by
          have hSeq : S = (Prod.snd ⁻¹' s (r.succAbove j)) ∩
              ({p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1}) := by
            ext p; simp [S]
          rw [hSeq]
          exact ((hs (r.succAbove j)).preimage measurable_snd).inter
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst))
        have h : (fun t : ℝ ↦ volume (s (r.succAbove j) ∩ Set.Ioc 0 t)) =
            fun t : ℝ ↦ ∫⁻ u : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, u) := funext fun t ↦ by
          have hind : (fun u : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, u)) =
              (s (r.succAbove j) ∩ Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext u
            by_cases hu : u ∈ s (r.succAbove j) ∩ Set.Ioc 0 t
            · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show (t, u) ∈ S from hu)]
            · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show (t, u) ∉ S from hu)]
          rw [hind, lintegral_indicator ((hs (r.succAbove j)).inter measurableSet_Ioc),
            setLIntegral_one]
        rw [h]
        exact (measurable_const.indicator hS).lintegral_prod_right'
    exact measurable_const.mul ((measurable_const.indicator (hs r)).mul
      (Finset.measurable_prod _ fun j _ ↦ hvol j))
  have hL_term : ∀ k : Fin (m + 1), ∫⁻ x in R k, κ₀ (x k) A ∂Pθ =
      ∫⁻ t in Set.Ioc 0 θ.1, κ₀ t A * (U (Set.Ioo 0 t)) ^ m ∂U := fun k ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
    have he : MeasurePreserving e Pθ (U.prod (Measure.pi fun _ : Fin m ↦ U)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) k
    let S₀ : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.1 ∈ Set.Ioc 0 θ.1 ∧ ∀ j : Fin m, p.2 j ∈ Set.Ioo 0 p.1}
    have hS₀_meas : MeasurableSet S₀ := by
      have hSeq : S₀ = (Prod.fst ⁻¹' Set.Ioc 0 θ.1) ∩
          ⋂ j : Fin m, ({p : ℝ × (Fin m → ℝ) | (0 : ℝ) < p.2 j} ∩
            {p : ℝ × (Fin m → ℝ) | p.2 j < p.1}) := by
        ext p; simp [S₀]
      rw [hSeq]
      exact (measurableSet_Ioc.preimage measurable_fst).inter
        (MeasurableSet.iInter fun j ↦
          (measurableSet_lt measurable_const
            ((measurable_pi_apply j).comp measurable_snd)).inter
            (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst))
    have hpre : R k = e ⁻¹' S₀ := by
      ext x; simp only [R, S₀, e, Set.mem_preimage, Set.mem_ofPred_eq,
        MeasurableEquiv.piFinSuccAbove_apply, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1 k, fun j ↦ ⟨(h1 (k.succAbove j)).1, h2 (k.succAbove j) (k.succAbove_ne j)⟩⟩
      · rintro ⟨hk, hj⟩
        refine ⟨fun i ↦ ?_, fun i hik ↦ ?_⟩
        · rcases eq_or_ne i k with rfl | hik
          · exact hk
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            exact ⟨(hj j).1, (hj j).2.le.trans hk.2⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          exact (hj j).2
    have hf_meas : Measurable (S₀.indicator fun p : ℝ × (Fin m → ℝ) ↦ κ₀ p.1 A) :=
      ((κ₀.measurable_coe hA_meas).comp measurable_fst).indicator hS₀_meas
    have hind_e : (e ⁻¹' S₀).indicator (fun x ↦ κ₀ (x k) A) =
        fun x ↦ S₀.indicator (fun p : ℝ × (Fin m → ℝ) ↦ κ₀ p.1 A) (e x) := by
      ext x
      by_cases hx : e x ∈ S₀
      · rw [Set.indicator_of_mem (show x ∈ e ⁻¹' S₀ from hx), Set.indicator_of_mem hx]
        simp [e]
      · rw [Set.indicator_of_notMem (show x ∉ e ⁻¹' S₀ from hx), Set.indicator_of_notMem hx]
    rw [← lintegral_indicator (hR_meas k), hpre, hind_e,
      he.lintegral_comp_emb e.measurableEmbedding, lintegral_prod _ hf_meas.aemeasurable,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc 0 θ.1
    · rw [Set.indicator_of_mem ht]
      have hslice : (fun y : Fin m → ℝ ↦ S₀.indicator (fun p ↦ κ₀ p.1 A) (t, y)) =
          (Set.univ.pi fun _ : Fin m ↦ Set.Ioo 0 t).indicator (fun _ ↦ κ₀ t A) := by
        ext y
        by_cases hy : ∀ j : Fin m, y j ∈ Set.Ioo 0 t
        · rw [Set.indicator_of_mem (show (t, y) ∈ S₀ from ⟨ht, hy⟩),
            Set.indicator_of_mem (show y ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioo 0 t) from
              fun j _ ↦ hy j)]
        · rw [Set.indicator_of_notMem (show (t, y) ∉ S₀ from fun h ↦ hy h.2),
            Set.indicator_of_notMem (show y ∉ Set.univ.pi (fun _ : Fin m ↦ Set.Ioo 0 t) from
              fun h ↦ hy fun j ↦ h j (Set.mem_univ j))]
      rw [hslice, lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
        setLIntegral_const, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
    · rw [Set.indicator_of_notMem ht]
      have hz : ∀ y : Fin m → ℝ, S₀.indicator (fun p ↦ κ₀ p.1 A) (t, y) = 0 := fun y ↦
        Set.indicator_of_notMem (show (t, y) ∉ S₀ from fun h ↦ ht h.1) _
      simp [hz]
  have hR_term : ∀ r : Fin (m + 1), Pθ (A ∩ R r) = ∫⁻ t in Set.Ioc 0 θ.1, g r t ∂U := fun r ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r
    have he : MeasurePreserving e Pθ (U.prod (Measure.pi fun _ : Fin m ↦ U)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) r
    let Sr : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.1 ∈ Set.Ioc 0 θ.1 ∧ p.1 ∈ s r ∧
        ∀ j : Fin m, p.2 j ∈ s (r.succAbove j) ∩ Set.Ioo 0 p.1}
    have hSr_meas : MeasurableSet Sr := by
      have hSeq : Sr = (Prod.fst ⁻¹' Set.Ioc 0 θ.1) ∩
          ((Prod.fst ⁻¹' s r) ∩
            ⋂ j : Fin m,
              (((fun f : Fin m → ℝ ↦ f j) ∘ Prod.snd) ⁻¹' s (r.succAbove j)) ∩
                ({p : ℝ × (Fin m → ℝ) | (0 : ℝ) < p.2 j} ∩
                  {p : ℝ × (Fin m → ℝ) | p.2 j < p.1})) := by
        ext p; simp [Sr, and_assoc]
      rw [hSeq]
      exact (measurableSet_Ioc.preimage measurable_fst).inter
        (((hs r).preimage measurable_fst).inter
          (MeasurableSet.iInter fun j ↦
            ((hs (r.succAbove j)).preimage ((measurable_pi_apply j).comp measurable_snd)).inter
              ((measurableSet_lt measurable_const
                  ((measurable_pi_apply j).comp measurable_snd)).inter
                (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
                  measurable_fst))))
    have hpre : A ∩ R r = e ⁻¹' Sr := by
      ext x; simp only [A, R, Sr, e, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_preimage,
        Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · rintro ⟨hA, h1, h2⟩
        exact ⟨h1 r, hA r, fun j ↦ ⟨hA (r.succAbove j), (h1 (r.succAbove j)).1,
          h2 (r.succAbove j) (r.succAbove_ne j)⟩⟩
      · rintro ⟨hr, hsr, hj⟩
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i hir ↦ ?_⟩
        · rcases eq_or_ne i r with rfl | hir
          · exact hsr
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
            exact (hj j).1
        · rcases eq_or_ne i r with rfl | hir
          · exact hr
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
            exact ⟨(hj j).2.1, (hj j).2.2.le.trans hr.2⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
          exact (hj j).2.2
    rw [hpre, he.measure_preimage hSr_meas.nullMeasurableSet, Measure.prod_apply hSr_meas,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc 0 θ.1
    · rw [Set.indicator_of_mem ht]
      by_cases htr : t ∈ s r
      · have hslice : Prod.mk t ⁻¹' Sr = Set.univ.pi fun j : Fin m ↦
            s (r.succAbove j) ∩ Set.Ioo 0 t := by
          ext y
          simp only [Sr, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, ht, htr, true_and]
        rw [hslice, Measure.pi_pi]
        have hfac : ∀ j : Fin m, U (s (r.succAbove j) ∩ Set.Ioo 0 t) =
            (ENNReal.ofReal θ.1)⁻¹ * volume (s (r.succAbove j) ∩ Set.Ioc 0 t) := fun j ↦ by
          rw [TauCeti.Probability.uniformMeasure_apply, sub_zero]
          have hsub : (s (r.succAbove j) ∩ Set.Ioo 0 t) ∩ Set.Ioc 0 θ.1 =
              s (r.succAbove j) ∩ Set.Ioo 0 t := Set.inter_eq_left.mpr
            (Set.inter_subset_right.trans (Set.Ioo_subset_Ioc_self.trans
              (Set.Ioc_subset_Ioc_right ht.2)))
          rw [hsub]
          congr 1
          have hdiff : volume ((s (r.succAbove j) ∩ Set.Ioc 0 t) \
              (s (r.succAbove j) ∩ Set.Ioo 0 t)) = 0 := by
            refine measure_mono_null (t := {t}) (fun u hu ↦ ?_) Real.volume_singleton
            simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo,
              Set.mem_singleton_iff] at hu ⊢
            have hle := hu.1.2.2
            have hnot : ¬ u < t := fun hlt ↦ hu.2 ⟨hu.1.1, hu.1.2.1, hlt⟩
            exact le_antisymm hle (not_lt.mp hnot)
          have hsub' : s (r.succAbove j) ∩ Set.Ioo 0 t ⊆ s (r.succAbove j) ∩ Set.Ioc 0 t :=
            Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self
          have hadd : volume ((s (r.succAbove j) ∩ Set.Ioc 0 t) \
                (s (r.succAbove j) ∩ Set.Ioo 0 t)) +
              volume ((s (r.succAbove j) ∩ Set.Ioc 0 t) ∩
                (s (r.succAbove j) ∩ Set.Ioo 0 t)) =
              volume (s (r.succAbove j) ∩ Set.Ioc 0 t) :=
            measure_sdiff_add_inter (s (r.succAbove j) ∩ Set.Ioc 0 t)
              ((hs (r.succAbove j)).inter measurableSet_Ioo)
          rw [Set.inter_eq_right.mpr hsub', hdiff, zero_add] at hadd
          exact hadd
        rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_fin]
        simp [g, htr]
      · have hslice : Prod.mk t ⁻¹' Sr = ∅ := by ext y; simp [Sr, htr]
        rw [hslice, measure_empty]; simp [g, htr]
    · rw [Set.indicator_of_notMem ht]
      have hslice : Prod.mk t ⁻¹' Sr = ∅ := by
        ext y
        simp only [Sr, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1
      rw [hslice, measure_empty]
  have hP_eval : Pθ A = ∏ i : Fin (m + 1), U (s i) := Measure.pi_pi _ _
  have hsum_int : ∀ S : Finset (Fin (m + 1)),
      ∑ r ∈ S, ∫⁻ t in Set.Ioc 0 θ.1, g r t ∂U =
        ∫⁻ t in Set.Ioc 0 θ.1, ∑ r ∈ S, g r t ∂U := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha, ih, ← lintegral_add_left (hg_meas a)]
  rw [hL_split, ← hP_eval, hR_split]
  simp_rw [hL_term, hR_term]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (m + 1)), hsum_int]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [hκ_eval ht]
  have hm_cancel : ((m + 1 : ℕ) : ℝ≥0∞) * ((m + 1 : ℝ≥0∞))⁻¹ = 1 := by
    push_cast; exact ENNReal.mul_inv_cancel (by simp) (by simp)
  dsimp only [g]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, hm_cancel, one_mul]

/-- Conditional distribution of a discrete sample given a sufficient statistic is independent of
the parameter on every support point (`IsSufficientStatistic.cond_eq_of_mem_support`). -/
theorem sufficient_cond_eq_of_mem_support {Θ Ω S : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} (hSuff : IsSufficientStatistic P T)
    (hT : Measurable T) (θ₁ θ₂ : Θ) (t : S) (ht₁ : (P θ₁).map T {t} ≠ 0)
    (ht₂ : (P θ₂).map T {t} ≠ 0) :
    cond (P θ₁) (T ⁻¹' {t}) = cond (P θ₂) (T ⁻¹' {t}) :=
  Measure.ext fun _ hs ↦ hSuff.cond_eq_of_mem_support hT ht₁ ht₂ hs

end Sufficiency

end Papers.arxiv_2401_08622
