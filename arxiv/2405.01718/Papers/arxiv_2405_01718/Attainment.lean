module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.CompactSpaces

/-!
# Continuity and Minimax Attainment for Robust CVaR Objectives (Section 3)

Joint continuity of infinite-horizon discounted expected return and $\mathrm{CVaR}_\alpha$ policy
evaluations on compact product spaces of kernels and history-dependent policies, Berge-type
continuity of worst-case suprema over compact ambiguity sets, and `IsGreatest` / `IsLeast`
attainment for the optimization problems in Section 3 (`\eqref{eq:ori_prob}`,
`\eqref{eq:dual_prob}`, `\eqref{eq:single_max}`, `\eqref{eq:rn_prob}`, `\eqref{eq:cvar_prob}`,
`\eqref{eq:kl_prob}`) of Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning
with Conditional Value-at-Risk* (`arXiv:2405.01718v1`).

## Main declarations

* `exists_isGreatest_robustCVaRPolicyVal_of_isCompact`,
  `exists_isLeast_robustCVaROptVal_of_isCompact`,
  `exists_isLeast_dualTrajRobustCVaROptVal_of_isCompact`,
  `exists_isLeast_robustCVaRAdmissibleOptVal_of_isCompact`,
  `exists_isLeast_cvarOptVal`,
  `exists_isLeast_envelopeOptVal_of_isCompact`.
* `exists_isGreatest_robustCVaRPolicyVal_rn`,
  `exists_isLeast_robustCVaROptVal_rn`,
  `exists_isGreatest_robustCVaRPolicyVal_kl`,
  `exists_isLeast_robustCVaROptVal_kl`.

## Source correspondence

* Section 3: minimax attainment in `\eqref{eq:ori_prob}`,
  `\eqref{eq:dual_prob}`, `\eqref{eq:single_max}`, Section 3.A `\eqref{eq:rn_prob}` /
  `\eqref{eq:cvar_prob}`, and Section 3.B `\eqref{eq:kl_prob}`.
-/

public section

open Filter MeasureTheory Set InformationTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

universe u

section ContinuityAndAttainment

private lemma continuous_finset_sum_local {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def truncReturn {S A : Type*} (C : S → A → ℝ) (γ : ℝ) (T : ℕ) (ω : ℕ → S × A) : ℝ :=
  ∑ t ∈ Finset.range T, γ ^ t * C (ω t).1 (ω t).2

private def histReturn {S A : Type u} (C : S → A → ℝ) (γ : ℝ) :
    ∀ T : ℕ, MDP.History S A T → ℝ
  | 0, _ => 0
  | t + 1, h =>
    histReturn C γ t h.1 + γ ^ t * C (MDP.History.lastState (t := t) h.1) h.2.1

private lemma histReturn_succ {S A : Type u} (C : S → A → ℝ) (γ : ℝ) (t : ℕ)
    (h : MDP.History S A (t + 1)) :
    histReturn C γ (t + 1) h =
      histReturn C γ t h.1 + γ ^ t * C (MDP.History.lastState (t := t) h.1) h.2.1 :=
  rfl

private lemma lastState_trajToHistory {S A : Type u} (T : ℕ) (ω : ℕ → S × A) :
    MDP.History.lastState (MDP.trajToHistory T ω) = (ω T).1 := by
  cases T with
  | zero => rw [MDP.trajToHistory_zero, MDP.History.lastState_zero]
  | succ t => rw [MDP.trajToHistory_succ]; exact MDP.History.lastState_succ _ _ _

private lemma histReturn_trajToHistory {S A : Type u} (C : S → A → ℝ) (γ : ℝ) (T : ℕ)
    (ω : ℕ → S × A) : histReturn C γ T (MDP.trajToHistory T ω) = truncReturn C γ T ω := by
  induction T with
  | zero => simp [histReturn, truncReturn]
  | succ t ih =>
    rw [MDP.trajToHistory_succ]
    change histReturn C γ t (MDP.trajToHistory t ω) +
        γ ^ t * C (MDP.History.lastState (MDP.trajToHistory t ω)) (ω t).2 =
      truncReturn C γ (t + 1) ω
    rw [ih, lastState_trajToHistory, truncReturn, truncReturn, Finset.sum_range_succ]

private lemma abs_histReturn_le {S A : Type u} (C : S → A → ℝ) {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (T : ℕ) (h : MDP.History S A T) :
    |histReturn C γ T h| ≤ max M 0 / (1 - γ) := by
  set B : ℝ := max M 0
  have hgeom_sum : ∀ k : ℕ, (∑ t ∈ Finset.range k, γ ^ t) * (1 - γ) = 1 - γ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ']; ring
  have hgeom_le : (∑ t ∈ Finset.range T, γ ^ t) ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ (sub_pos.mpr hγ₁), hgeom_sum]; linarith [pow_nonneg hγ₀ T]
  have hbd : ∀ k : ℕ, ∀ h' : MDP.History S A k,
      |histReturn C γ k h'| ≤ (∑ t ∈ Finset.range k, γ ^ t) * B := by
    intro k; induction k with
    | zero => intro _; simp [histReturn]
    | succ k ih =>
      intro h'
      rw [histReturn_succ, Finset.sum_range_succ, add_mul]
      refine (abs_add_le _ _).trans (add_le_add (ih h'.1) ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
      exact mul_le_mul_of_nonneg_left ((hC _ _).trans (le_max_left M 0)) (pow_nonneg hγ₀ k)
  exact (hbd T h).trans
    ((mul_le_mul_of_nonneg_right hgeom_le (le_max_right M 0)).trans_eq (by ring))

private lemma abs_truncReturn_le {S A : Type u} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (T : ℕ) (ω : ℕ → S × A) :
    |truncReturn C γ T ω| ≤ max M 0 / (1 - γ) := by
  rw [← histReturn_trajToHistory]
  exact abs_histReturn_le C hγ₀ hγ₁ hC T _

private lemma abs_discountedReturn_sub_truncReturn_le {S A : Type*} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (T : ℕ) (ω : ℕ → S × A) :
    |MDP.discountedReturn C γ ω - truncReturn C γ T ω| ≤ γ ^ T * (max M 0 / (1 - γ)) := by
  have hsum : Summable (fun t : ℕ ↦ γ ^ t * C (ω t).1 (ω t).2) :=
    MDP.summable_discountedReturn hγ₀ hγ₁ hC ω
  rw [MDP.discountedReturn_apply, truncReturn, ← hsum.sum_add_tsum_nat_add T, add_sub_cancel_left]
  have hcomp := hsum.comp_injective (add_left_injective T)
  have hgeo : Summable (fun t : ℕ ↦ γ ^ (t + T) * max M 0) :=
    ((summable_geometric_of_lt_one hγ₀ hγ₁).comp_injective (add_left_injective T)).mul_right _
  have hnorm : |∑' t : ℕ, γ ^ (t + T) * C (ω (t + T)).1 (ω (t + T)).2| ≤
      ∑' t : ℕ, |γ ^ (t + T) * C (ω (t + T)).1 (ω (t + T)).2| := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using norm_tsum_le_tsum_norm hcomp.norm
  calc |∑' t : ℕ, γ ^ (t + T) * C (ω (t + T)).1 (ω (t + T)).2|
      ≤ ∑' t : ℕ, |γ ^ (t + T) * C (ω (t + T)).1 (ω (t + T)).2| := hnorm
    _ ≤ ∑' t : ℕ, γ ^ (t + T) * max M 0 := by
        refine hcomp.abs.tsum_le_tsum (fun t ↦ ?_) hgeo
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ (t + T))]
        exact mul_le_mul_of_nonneg_left ((hC _ _).trans (le_max_left M 0)) (pow_nonneg hγ₀ _)
    _ = (γ ^ T * max M 0) * ∑' t : ℕ, γ ^ t := by
        rw [← tsum_mul_left]; exact tsum_congr fun t ↦ by rw [pow_add]; ring
    _ = γ ^ T * (max M 0 / (1 - γ)) := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁]; ring

private lemma integral_pmf_toMeasure_eq_sum {H : Type*} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (p : PMF H) (f : H → ℝ) :
    ∫ h, f h ∂p.toMeasure = ∑ h : H, (p h).toReal * f h := by
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton p h (measurableSet_singleton h), smul_eq_mul]

private lemma integral_comp_trajToHistory {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A) (x₀ : S)
    (T : ℕ) (f : MDP.History S A T → ℝ) :
    ∫ ω, f (MDP.trajToHistory T ω) ∂(MDP.trajMeasure Q π x₀) =
      ∑ h : MDP.History S A T, (MDP.prefixPMF Q π x₀ T h).toReal * f h := by
  have hf_aem :
      AEStronglyMeasurable f (Measure.map (MDP.trajToHistory T) (MDP.trajMeasure Q π x₀)) :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [← integral_map (MDP.measurable_trajToHistory T).aemeasurable hf_aem,
    MDP.map_trajMeasure_eq_prefixPMF Q π x₀ T, integral_pmf_toMeasure_eq_sum]

private noncomputable def prefixReal {S A : Type u} (f : S × A × S → ℝ)
    (g : (Σ t : ℕ, MDP.History S A t × A) → ℝ) (x₀ : S) : ∀ T : ℕ, MDP.History S A T → ℝ
  | 0, h => by classical exact if (h : S) = x₀ then 1 else 0
  | t + 1, h => prefixReal f g x₀ t h.1 *
      (g ⟨t, h.1, h.2.1⟩ * f (MDP.History.lastState (t := t) h.1, h.2.1, h.2.2))

private lemma continuous_prefixReal {S A : Type u} (x₀ : S) :
    ∀ (T : ℕ) (h : MDP.History S A T),
      Continuous fun fg : (S × A × S → ℝ) × ((Σ t : ℕ, MDP.History S A t × A) → ℝ) ↦
        prefixReal fg.1 fg.2 x₀ T h
  | 0, _ => by classical simp only [prefixReal]; exact continuous_const
  | t + 1, h =>
    (continuous_prefixReal x₀ t h.1).mul
      (((continuous_apply (⟨t, (h.1 : MDP.History S A t), h.2.1⟩ :
        Σ k : ℕ, MDP.History S A k × A)).comp continuous_snd).mul
        ((continuous_apply (MDP.History.lastState (t := t) h.1, h.2.1, h.2.2)).comp
          continuous_fst))

private lemma prefixReal_kernel_policy {S A : Type u} (Q : S → A → PMF S)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ∀ (T : ℕ) (h : MDP.History S A T),
      prefixReal (kernelToReal Q) (policyToReal π) x₀ T h = (MDP.prefixPMF Q π x₀ T h).toReal
  | 0, h => by
    classical
    let s₀ : S := h
    change (if s₀ = x₀ then (1 : ℝ) else 0) = ((PMF.pure x₀ : PMF S) s₀).toReal
    rw [PMF.pure_apply]; split_ifs <;> simp
  | t + 1, h => by
    classical
    let h₁ : MDP.History S A t := h.1
    let a₁ : A := h.2.1
    let x₁ : S := h.2.2
    have hsucc : MDP.prefixPMF Q π x₀ (t + 1) (h₁, a₁, x₁) =
        MDP.prefixPMF Q π x₀ t h₁ * (π t h₁ a₁ * Q h₁.lastState a₁ x₁) := by
      rw [MDP.prefixPMF_succ]
      change ((MDP.prefixPMF Q π x₀ t).bind fun h₁' ↦ (π t h₁').bind fun a ↦
        (Q h₁'.lastState a).map fun x' ↦ (h₁', a, x')) (h₁, a₁, x₁) = _
      rw [PMF.bind_apply, tsum_eq_single h₁ fun h₁' hh₁ ↦ ?_,
        PMF.bind_apply, tsum_eq_single a₁ fun a ha ↦ ?_, PMF.map_apply,
        tsum_eq_single x₁ fun x' hx ↦ ?_]
      · simp
      · simp [Prod.mk.injEq, Ne.symm hx]
      · simp [PMF.map_apply, Prod.mk.injEq, Ne.symm ha]
      · simp [PMF.bind_apply, PMF.map_apply, Prod.mk.injEq, Ne.symm hh₁]
    change prefixReal (kernelToReal Q) (policyToReal π) x₀ t h₁ *
        (policyToReal π ⟨t, h₁, a₁⟩ * kernelToReal Q (h₁.lastState, a₁, x₁)) =
      (MDP.prefixPMF Q π x₀ (t + 1) (h₁, a₁, x₁)).toReal
    rw [hsucc, prefixReal_kernel_policy Q π x₀ t h₁, kernelToReal_apply, policyToReal_apply,
      ENNReal.toReal_mul, ENNReal.toReal_mul]

private noncomputable def approxExp {S A : Type u} [Fintype S] [Fintype A] (C : S → A → ℝ)
    (γ : ℝ) (x₀ : S) (T : ℕ)
    (fg : (S × A × S → ℝ) × ((Σ t : ℕ, MDP.History S A t × A) → ℝ)) : ℝ :=
  ∑ h : MDP.History S A T, prefixReal fg.1 fg.2 x₀ T h * histReturn C γ T h

private noncomputable def trajExpVal {S A : Type u} [Fintype S] [Fintype A] (C : S → A → ℝ)
    (γ : ℝ) (x₀ : S)
    (fg : (S × A × S → ℝ) × ((Σ t : ℕ, MDP.History S A t × A) → ℝ)) : ℝ :=
  limUnder atTop fun T ↦ approxExp C γ x₀ T fg

private lemma approxExp_kernel_policy {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (C : S → A → ℝ) (γ : ℝ) (x₀ : S) (T : ℕ) :
    approxExp C γ x₀ T (kernelToReal Q, policyToReal π) =
      ∫ ω, truncReturn C γ T ω ∂(MDP.trajMeasure Q π x₀) := by
  rw [approxExp]
  have h1 : (∑ h : MDP.History S A T,
        prefixReal (kernelToReal Q) (policyToReal π) x₀ T h * histReturn C γ T h) =
      ∑ h : MDP.History S A T, (MDP.prefixPMF Q π x₀ T h).toReal * histReturn C γ T h :=
    Finset.sum_congr rfl fun h _ ↦ by rw [prefixReal_kernel_policy]
  rw [h1, ← integral_comp_trajToHistory Q π x₀ T (histReturn C γ T)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ histReturn_trajToHistory C γ T ω)

private lemma abs_approxExp_sub_integral_le {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (x₀ : S) (T : ℕ) :
    |approxExp C γ x₀ T (kernelToReal Q, policyToReal π) -
      ∫ ω, MDP.discountedReturn C γ ω ∂(MDP.trajMeasure Q π x₀)| ≤
      γ ^ T * (max M 0 / (1 - γ)) := by
  set μ := MDP.trajMeasure Q π x₀
  set B : ℝ := max M 0 / (1 - γ)
  have hZ_meas : Measurable (MDP.discountedReturn C γ) :=
    MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC
  have hZ_int : Integrable (MDP.discountedReturn C γ) μ :=
    (integrable_exp_mul_of_measurable_of_bdd μ 1 hZ_meas
      ⟨B, MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩).1
  have hZT_meas : Measurable (truncReturn C γ T) := by
    have : truncReturn C γ T = fun ω ↦ histReturn C γ T (MDP.trajToHistory T ω) :=
      funext fun ω ↦ (histReturn_trajToHistory C γ T ω).symm
    rw [this]; exact Measurable.of_discrete.comp (MDP.measurable_trajToHistory T)
  have hZT_int : Integrable (truncReturn C γ T) μ :=
    (integrable_exp_mul_of_measurable_of_bdd μ 1 hZT_meas ⟨B, abs_truncReturn_le hγ₀ hγ₁ hC T⟩).1
  rw [approxExp_kernel_policy, ← integral_sub hZT_int hZ_int]
  refine (abs_integral_le_integral_abs).trans ?_
  have hint : ∫ ω, |truncReturn C γ T ω - MDP.discountedReturn C γ ω| ∂μ ≤
      ∫ _ω : ℕ → S × A, γ ^ T * B ∂μ :=
    integral_mono (hZT_int.sub hZ_int).abs (integrable_const _) fun ω ↦ by
      rw [abs_sub_comm]; exact abs_discountedReturn_sub_truncReturn_le hγ₀ hγ₁ hC T ω
  simpa [integral_const, probReal_univ] using hint

private lemma trajExpVal_kernel_policy {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (x₀ : S) :
    trajExpVal C γ x₀ (kernelToReal Q, policyToReal π) =
      ∫ ω, MDP.discountedReturn C γ ω ∂(MDP.trajMeasure Q π x₀) := by
  have htend : Tendsto (fun T : ℕ ↦ approxExp C γ x₀ T (kernelToReal Q, policyToReal π))
      atTop (nhds (∫ ω, MDP.discountedReturn C γ ω ∂(MDP.trajMeasure Q π x₀))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow : Tendsto (fun T : ℕ ↦ γ ^ T * (max M 0 / (1 - γ))) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (max M 0 / (1 - γ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 ε hε)
    exact ⟨N, fun T hT ↦ by
      rw [Real.dist_eq]
      exact (abs_approxExp_sub_integral_le Q π hγ₀ hγ₁ hC x₀ T).trans_lt (hN T hT)⟩
  exact htend.limUnder_eq

private lemma continuousOn_of_uniform_approx {Z : Type*} [TopologicalSpace Z]
    {S : Set Z} {f : ℕ → Z → ℝ} {F : Z → ℝ} {a : ℕ → ℝ}
    (hf_cont : ∀ T, Continuous (f T)) (ha_tend : Tendsto a atTop (nhds 0))
    (hunif : ∀ T, ∀ z ∈ S, |f T z - F z| ≤ a T) : ContinuousOn F S := by
  intro z₀ hz₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp ha_tend).2 (ε / 3) (by positivity))
  have hT_cont :=
    Metric.tendsto_nhds.mp ((hf_cont T).continuousAt (x := z₀)).tendsto (ε / 3) (by positivity)
  filter_upwards [nhdsWithin_le_nhds hT_cont, self_mem_nhdsWithin] with z hz hzS
  rw [Real.dist_eq] at hz ⊢
  calc |F z - F z₀|
      = |(F z - f T z) + (f T z - f T z₀) + (f T z₀ - F z₀)| := by ring_nf
    _ ≤ |F z - f T z| + |f T z - f T z₀| + |f T z₀ - F z₀| := by
        linarith [abs_add_le (F z - f T z) (f T z - f T z₀),
          abs_add_le (F z - f T z + (f T z - f T z₀)) (f T z₀ - F z₀)]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 : |F z - f T z| < ε / 3 := by
          rw [abs_sub_comm]; exact (hunif T z hzS).trans_lt (hT T le_rfl)
        have h3 : |f T z₀ - F z₀| < ε / 3 := (hunif T z₀ hz₀).trans_lt (hT T le_rfl)
        exact add_lt_add (add_lt_add h1 hz) h3
    _ = ε := by ring

private lemma continuousOn_trajExpVal {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x a, |C x a| ≤ M) (x₀ : S) :
    ContinuousOn (trajExpVal C γ x₀)
      (Set.range (kernelToReal (S := S) (A := A)) ×ˢ
        Set.range (policyToReal (S := S) (A := A))) := by
  refine continuousOn_of_uniform_approx (f := approxExp C γ x₀)
    (a := fun T ↦ γ ^ T * (max M 0 / (1 - γ))) (fun T ↦ ?_) ?_ ?_
  · exact continuous_finset_sum_local Finset.univ fun h _ ↦
      (continuous_prefixReal x₀ T h).mul continuous_const
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (max M 0 / (1 - γ))
  · rintro T z ⟨⟨Q, hQ⟩, ⟨π, hπ⟩⟩
    have hfg : z = (kernelToReal Q, policyToReal π) := Prod.ext hQ.symm hπ.symm
    rw [hfg, trajExpVal_kernel_policy Q π hγ₀ hγ₁ hC x₀]
    exact abs_approxExp_sub_integral_le Q π hγ₀ hγ₁ hC x₀ T

private lemma abs_sInf_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → ℝ} (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s))
    {D : ℝ} (hfg : ∀ x ∈ s, |f x - g x| ≤ D) :
    |sInf (f '' s) - sInf (g '' s)| ≤ D := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h1 : sInf (f '' s) - D ≤ sInf (g '' s) := by
      refine le_csInf (hs.image g) ?_; rintro _ ⟨x, hx, hgx⟩; subst hgx
      linarith [csInf_le hf ⟨x, hx, rfl⟩, (abs_sub_le_iff.mp (hfg x hx)).1]
    linarith
  · have h2 : sInf (g '' s) - D ≤ sInf (f '' s) := by
      refine le_csInf (hs.image f) ?_; rintro _ ⟨x, hx, hfx⟩; subst hfx
      linarith [csInf_le hg ⟨x, hx, rfl⟩, (abs_sub_le_iff.mp (hfg x hx)).2]
    linarith

private lemma abs_sSup_image_sub_le {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → ℝ} (hf : BddAbove (f '' s)) (hg : BddAbove (g '' s))
    {D : ℝ} (hfg : ∀ x ∈ s, |f x - g x| ≤ D) :
    |sSup (f '' s) - sSup (g '' s)| ≤ D := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · refine sub_le_iff_le_add.mpr (csSup_le (hs.image f) ?_)
    rintro _ ⟨x, hx, hfx⟩; subst hfx
    linarith [le_csSup hg ⟨x, hx, rfl⟩, (abs_sub_le_iff.mp (hfg x hx)).1]
  · refine sub_le_iff_le_add.mpr (csSup_le (hs.image g) ?_)
    rintro _ ⟨x, hx, hgx⟩; subst hgx
    linarith [le_csSup hf ⟨x, hx, rfl⟩, (abs_sub_le_iff.mp (hfg x hx)).2]

private noncomputable def approxRU {S A : Type u} [Fintype S] [Fintype A]
    (B α : ℝ) (C : S → A → ℝ) (γ : ℝ) (x₀ : S) (T : ℕ)
    (fg : (S × A × S → ℝ) × ((Σ t : ℕ, MDP.History S A t × A) → ℝ)) : ℝ :=
  sInf ((fun t : ℝ ↦ t + α⁻¹ * ∑ h : MDP.History S A T,
    prefixReal fg.1 fg.2 x₀ T h * max (histReturn C γ T h - t) 0) '' Set.Icc (-B) B)

private noncomputable def trajCVaRVal {S A : Type u} [Fintype S] [Fintype A]
    (B α : ℝ) (C : S → A → ℝ) (γ : ℝ) (x₀ : S)
    (fg : (S × A × S → ℝ) × ((Σ t : ℕ, MDP.History S A t × A) → ℝ)) : ℝ :=
  limUnder atTop fun T ↦ approxRU B α C γ x₀ T fg

private lemma continuous_approxRU {S A : Type u} [Fintype S] [Fintype A]
    {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (hB_eq : B = max M 0 / (1 - γ))
    (x₀ : S) (T : ℕ) :
    Continuous (approxRU B α C γ x₀ T) := by
  rw [continuous_iff_continuousAt]; intro fg₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let err : (S × A × S → ℝ) × ((Σ t : ℕ, MDP.History S A t × A) → ℝ) → ℝ := fun fg ↦
    ∑ h : MDP.History S A T, |prefixReal fg.1 fg.2 x₀ T h - prefixReal fg₀.1 fg₀.2 x₀ T h|
  have herr_cont : Continuous err :=
    continuous_finset_sum_local Finset.univ fun h _ ↦
      ((continuous_prefixReal x₀ T h).sub continuous_const).abs
  have herr₀ : err fg₀ = 0 := by simp [err]
  let K : ℝ := α⁻¹ * (2 * B + 1) + 1
  have hK : 0 < K := by positivity
  have hmem : ∀ᶠ fg in 𝓝 fg₀, dist (err fg) (err fg₀) < ε / (2 * K) :=
    Metric.tendsto_nhds.mp herr_cont.continuousAt.tendsto (ε / (2 * K)) (by positivity)
  filter_upwards [hmem] with fg hfg_err
  rw [herr₀, Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hfg_err
  have hs_ne : (Set.Icc (-B) B).Nonempty := ⟨0, by linarith, by linarith⟩
  let f₁ : ℝ → ℝ := fun t ↦ t + α⁻¹ * ∑ h : MDP.History S A T,
    prefixReal fg.1 fg.2 x₀ T h * max (histReturn C γ T h - t) 0
  let f₀ : ℝ → ℝ := fun t ↦ t + α⁻¹ * ∑ h : MDP.History S A T,
    prefixReal fg₀.1 fg₀.2 x₀ T h * max (histReturn C γ T h - t) 0
  have hf₁_cont : Continuous f₁ :=
    continuous_id.add (continuous_const.mul (continuous_finset_sum_local Finset.univ fun h _ ↦
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)))
  have hf₀_cont : Continuous f₀ :=
    continuous_id.add (continuous_const.mul (continuous_finset_sum_local Finset.univ fun h _ ↦
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)))
  have hdiff : ∀ t ∈ Set.Icc (-B) B, |f₁ t - f₀ t| ≤ ε / 2 := fun t ht ↦ by
    dsimp only [f₁, f₀]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα),
      ← Finset.sum_sub_distrib]
    have hsum_le : |∑ h : MDP.History S A T, (prefixReal fg.1 fg.2 x₀ T h *
          max (histReturn C γ T h - t) 0 -
          prefixReal fg₀.1 fg₀.2 x₀ T h * max (histReturn C γ T h - t) 0)| ≤
        (2 * B + 1) * err fg := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ h : MDP.History S A T, |prefixReal fg.1 fg.2 x₀ T h *
              max (histReturn C γ T h - t) 0 -
              prefixReal fg₀.1 fg₀.2 x₀ T h * max (histReturn C γ T h - t) 0|
          ≤ ∑ h : MDP.History S A T,
              |prefixReal fg.1 fg.2 x₀ T h - prefixReal fg₀.1 fg₀.2 x₀ T h| * (2 * B + 1) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [← sub_mul, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hhr : |histReturn C γ T h| ≤ B := hB_eq ▸ abs_histReturn_le C hγ₀ hγ₁ hC T h
            have hmax : |max (histReturn C γ T h - t) 0| ≤ 2 * B := by
              rw [abs_of_nonneg (le_max_right _ _)]
              exact max_le (by linarith [(abs_le.mp hhr).1, (abs_le.mp hhr).2, ht.1, ht.2])
                (by linarith)
            linarith
        _ = (2 * B + 1) * err fg := by rw [← Finset.sum_mul]; ring
    calc α⁻¹ * |∑ h : MDP.History S A T, _|
        ≤ α⁻¹ * ((2 * B + 1) * err fg) := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hα).le
      _ = (α⁻¹ * (2 * B + 1)) * err fg := by ring
      _ ≤ K * err fg := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hfg_err.le hK.le
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  exact (abs_sInf_image_sub_le hs_ne (isCompact_Icc.image hf₁_cont).bddBelow
    (isCompact_Icc.image hf₀_cont).bddBelow hdiff).trans_lt (by linarith)

private lemma approxRU_kernel_policy {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) (T : ℕ) :
    approxRU (max M 0 / (1 - γ)) α C γ x₀ T (kernelToReal Q, policyToReal π) =
      rvExpectedShortfall (MDP.trajMeasure Q π x₀) (1 - α) (truncReturn C γ T) := by
  set B : ℝ := max M 0 / (1 - γ)
  have hB0 : 0 ≤ B := div_nonneg (le_max_right M 0) (sub_pos.mpr hγ₁).le
  set μ := MDP.trajMeasure Q π x₀
  set ZT : (ℕ → S × A) → ℝ := truncReturn C γ T
  have hZT_meas : Measurable ZT := by
    have : ZT = fun ω ↦ histReturn C γ T (MDP.trajToHistory T ω) :=
      funext fun ω ↦ (histReturn_trajToHistory C γ T ω).symm
    rw [this]; exact Measurable.of_discrete.comp (MDP.measurable_trajToHistory T)
  have hZT_int : Integrable ZT μ :=
    (integrable_exp_mul_of_measurable_of_bdd μ 1 hZT_meas ⟨B, abs_truncReturn_le hγ₀ hγ₁ hC T⟩).1
  have hru := isLeast_rockafellarUryasev_rvExpectedShortfall (P := μ) hα hZT_meas
    ⟨B, abs_truncReturn_le hγ₀ hγ₁ hC T⟩
  let g : ℝ → ℝ := fun t ↦ t + α⁻¹ * ∫ ω, max (ZT ω - t) 0 ∂μ
  have hg_eq : ∀ t : ℝ,
      t + α⁻¹ * ∑ h : MDP.History S A T,
          prefixReal (kernelToReal Q) (policyToReal π) x₀ T h * max (histReturn C γ T h - t) 0 =
        g t := fun t ↦ by
    dsimp only [g]; congr 2
    have hcongr : ∑ h : MDP.History S A T,
          prefixReal (kernelToReal Q) (policyToReal π) x₀ T h * max (histReturn C γ T h - t) 0 =
        ∑ h : MDP.History S A T,
          (MDP.prefixPMF Q π x₀ T h).toReal * max (histReturn C γ T h - t) 0 :=
      Finset.sum_congr rfl fun h _ ↦ by rw [prefixReal_kernel_policy]
    rw [hcongr, ← integral_comp_trajToHistory Q π x₀ T (fun h ↦ max (histReturn C γ T h - t) 0)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      change max (histReturn C γ T (MDP.trajToHistory T ω) - t) 0 = max (ZT ω - t) 0
      rw [histReturn_trajToHistory])
  have hleast : IsLeast (g '' Set.Icc (-B) B) (rvExpectedShortfall μ (1 - α) ZT) := by
    refine ⟨?_, fun _ ⟨t, _, ht⟩ ↦ ht ▸ hru.2 ⟨t, rfl⟩⟩
    obtain ⟨t₀, ht₀⟩ := hru.1
    have ht₀_eq : g t₀ = rvExpectedShortfall μ (1 - α) ZT := ht₀
    rcases lt_trichotomy t₀ (-B) with ht_lt | rfl | ht_gt
    · have hint_eq : ∀ t ≤ -B, ∫ ω, max (ZT ω - t) 0 ∂μ = (∫ ω, ZT ω ∂μ) - t := fun t ht ↦ by
        have hae : ∀ ω, max (ZT ω - t) 0 = ZT ω - t := fun ω ↦
          max_eq_left (by linarith [(abs_le.mp (abs_truncReturn_le hγ₀ hγ₁ hC T ω)).1])
        rw [integral_congr_ae (Filter.Eventually.of_forall hae),
          integral_sub hZT_int (integrable_const t), integral_const, probReal_univ, one_smul]
      have hB_le : g (-B) ≤ g t₀ := by
        dsimp only [g]; rw [hint_eq (-B) le_rfl, hint_eq t₀ ht_lt.le]
        have h1α : 1 - α⁻¹ ≤ 0 := sub_nonpos.mpr (one_le_inv₀ hα.1 |>.mpr hα.2)
        have hdiff : t₀ + α⁻¹ * ((∫ ω, ZT ω ∂μ) - t₀) -
            ((-B) + α⁻¹ * ((∫ ω, ZT ω ∂μ) - (-B))) = (t₀ - (-B)) * (1 - α⁻¹) := by ring
        linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : t₀ - (-B) ≤ 0) h1α]
      exact ⟨-B, ⟨le_rfl, by linarith⟩, le_antisymm (hB_le.trans_eq ht₀_eq) (hru.2 ⟨-B, rfl⟩)⟩
    · exact ⟨-B, ⟨le_rfl, by linarith⟩, ht₀_eq⟩
    · rcases le_or_gt t₀ B with ht_le | hB_lt
      · exact ⟨t₀, ⟨ht_gt.le, ht_le⟩, ht₀_eq⟩
      · have hg_gt : g B ≤ g t₀ := by
          have haeB : ∀ ω, max (ZT ω - B) 0 = 0 := fun ω ↦
            max_eq_right (by linarith [(abs_le.mp (abs_truncReturn_le hγ₀ hγ₁ hC T ω)).2])
          have haet : ∀ ω, max (ZT ω - t₀) 0 = 0 := fun ω ↦
            max_eq_right (by linarith [(abs_le.mp (abs_truncReturn_le hγ₀ hγ₁ hC T ω)).2])
          dsimp only [g]; simp_rw [haeB, haet, integral_zero, mul_zero, add_zero]; linarith
        exact ⟨B, ⟨by linarith, le_rfl⟩, le_antisymm (hg_gt.trans_eq ht₀_eq) (hru.2 ⟨B, rfl⟩)⟩
  rw [approxRU]
  have himg : ((fun t : ℝ ↦ t + α⁻¹ * ∑ h : MDP.History S A T,
      prefixReal (kernelToReal Q) (policyToReal π) x₀ T h * max (histReturn C γ T h - t) 0) ''
        Set.Icc (-B) B) = g '' Set.Icc (-B) B := by
    ext v; simp only [Set.mem_image]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ by rw [hg_eq t]
  rw [himg]; exact hleast.csInf_eq

private lemma abs_approxRU_sub_cvar_le {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) (T : ℕ) :
    |approxRU (max M 0 / (1 - γ)) α C γ x₀ T (kernelToReal Q, policyToReal π) -
      cvarPolicyVal Q C γ α π x₀| ≤ γ ^ T * (max M 0 / (1 - γ)) := by
  set B : ℝ := max M 0 / (1 - γ)
  set μ := MDP.trajMeasure Q π x₀
  set Z : (ℕ → S × A) → ℝ := MDP.discountedReturn C γ
  set ZT : (ℕ → S × A) → ℝ := truncReturn C γ T
  have hZ_meas : Measurable Z := MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC
  have hZT_meas : Measurable ZT := by
    have : ZT = fun ω ↦ histReturn C γ T (MDP.trajToHistory T ω) :=
      funext fun ω ↦ (histReturn_trajToHistory C γ T ω).symm
    rw [this]; exact Measurable.of_discrete.comp (MDP.measurable_trajToHistory T)
  rw [approxRU_kernel_policy Q π hγ₀ hγ₁ hC hα x₀ T, cvarPolicyVal_apply,
    rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα hZT_meas
      ⟨B, abs_truncReturn_le hγ₀ hγ₁ hC T⟩,
    rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα hZ_meas
      ⟨B, MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩]
  have hne : (rnRiskBudget μ α⁻¹).Nonempty :=
    ⟨μ, self_mem_rnRiskBudget μ (one_le_inv₀ hα.1 |>.mpr hα.2)⟩
  have hbddT : BddAbove ((fun R : Measure (ℕ → S × A) ↦ ∫ ω, ZT ω ∂R) '' rnRiskBudget μ α⁻¹) :=
    ⟨B, by
      rintro _ ⟨R, hR, rfl⟩; let _ : IsProbabilityMeasure R := hR.1
      have hI : Integrable ZT R :=
        (integrable_exp_mul_of_measurable_of_bdd R 1 hZT_meas
          ⟨B, abs_truncReturn_le hγ₀ hγ₁ hC T⟩).1
      exact (integral_mono hI (integrable_const B) fun ω ↦
        (le_abs_self _).trans (abs_truncReturn_le hγ₀ hγ₁ hC T ω)).trans_eq (by simp)⟩
  have hbddZ : BddAbove ((fun R : Measure (ℕ → S × A) ↦ ∫ ω, Z ω ∂R) '' rnRiskBudget μ α⁻¹) :=
    ⟨B, by
      rintro _ ⟨R, hR, rfl⟩; let _ : IsProbabilityMeasure R := hR.1
      have hI : Integrable Z R :=
        (integrable_exp_mul_of_measurable_of_bdd R 1 hZ_meas
          ⟨B, MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩).1
      exact (integral_mono hI (integrable_const B) fun ω ↦
        (le_abs_self _).trans (MDP.abs_discountedReturn_le hγ₀ hγ₁ hC ω)).trans_eq (by simp)⟩
  refine abs_sSup_image_sub_le hne hbddT hbddZ fun R hR ↦ ?_
  let _ : IsProbabilityMeasure R := hR.1
  have hIT : Integrable ZT R :=
    (integrable_exp_mul_of_measurable_of_bdd R 1 hZT_meas ⟨B, abs_truncReturn_le hγ₀ hγ₁ hC T⟩).1
  have hIZ : Integrable Z R :=
    (integrable_exp_mul_of_measurable_of_bdd R 1 hZ_meas
      ⟨B, MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩).1
  rw [← integral_sub hIT hIZ]
  refine (abs_integral_le_integral_abs).trans ?_
  have hint : ∫ ω, |ZT ω - Z ω| ∂R ≤ ∫ _ω : ℕ → S × A, γ ^ T * B ∂R :=
    integral_mono (hIT.sub hIZ).abs (integrable_const _) fun ω ↦ by
      rw [abs_sub_comm]; exact abs_discountedReturn_sub_truncReturn_le hγ₀ hγ₁ hC T ω
  simpa [integral_const, probReal_univ] using hint

private lemma trajCVaRVal_kernel_policy {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (Q : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    trajCVaRVal (max M 0 / (1 - γ)) α C γ x₀ (kernelToReal Q, policyToReal π) =
      cvarPolicyVal Q C γ α π x₀ := by
  have htend : Tendsto
      (fun T : ℕ ↦ approxRU (max M 0 / (1 - γ)) α C γ x₀ T (kernelToReal Q, policyToReal π))
      atTop (nhds (cvarPolicyVal Q C γ α π x₀)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow : Tendsto (fun T : ℕ ↦ γ ^ T * (max M 0 / (1 - γ))) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (max M 0 / (1 - γ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 ε hε)
    exact ⟨N, fun T hT ↦ by
      rw [Real.dist_eq]
      exact (abs_approxRU_sub_cvar_le Q π hγ₀ hγ₁ hC hα x₀ T).trans_lt (hN T hT)⟩
  exact htend.limUnder_eq

private lemma continuousOn_trajCVaRVal {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x a, |C x a| ≤ M) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    ContinuousOn (trajCVaRVal (max M 0 / (1 - γ)) α C γ x₀)
      (Set.range (kernelToReal (S := S) (A := A)) ×ˢ
        Set.range (policyToReal (S := S) (A := A))) := by
  have hB : 0 ≤ max M 0 / (1 - γ) := div_nonneg (le_max_right M 0) (sub_pos.mpr hγ₁).le
  refine continuousOn_of_uniform_approx (a := fun T ↦ γ ^ T * (max M 0 / (1 - γ)))
    (fun T ↦ continuous_approxRU hB hα.1 hγ₀ hγ₁ hC rfl x₀ T) ?_ ?_
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (max M 0 / (1 - γ))
  · rintro T z ⟨⟨Q, hQ⟩, ⟨π, hπ⟩⟩
    have hfg : z = (kernelToReal Q, policyToReal π) := Prod.ext hQ.symm hπ.symm
    rw [hfg, trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀]
    exact abs_approxRU_sub_cvar_le Q π hγ₀ hγ₁ hC hα x₀ T

private lemma continuousOn_sSup_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {Y₀ : Set Y}
    {F : X × Y → ℝ} (hF : ContinuousOn F (K ×ˢ Y₀)) :
    ContinuousOn (fun y ↦ sSup ((fun x ↦ F (x, y)) '' K)) Y₀ := by
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcover : ∀ x : X, ∃ (U : Set X) (V : Set Y), x ∈ K →
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y₀ ∈ V ∧
      ∀ x' ∈ U ∩ K, ∀ y ∈ V ∩ Y₀, |F (x', y) - F (x, y₀)| < δ := by
    intro x
    by_cases hx : x ∈ K
    · have hcont := hF (x, y₀) ⟨hx, hy₀⟩
      rw [ContinuousWithinAt, nhdsWithin_prod_eq, Metric.tendsto_nhds] at hcont
      obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.mp (hcont δ hδ)
      obtain ⟨U, hUo, hxU, hUK⟩ := mem_nhdsWithin.mp (hp : {x' | p x'} ∈ 𝓝[K] x)
      obtain ⟨V, hVo, hyV, hVY⟩ := mem_nhdsWithin.mp (hq : {y | q y} ∈ 𝓝[Y₀] y₀)
      exact ⟨U, V, fun _ ↦ ⟨hUo, hVo, hxU, hyV, fun x' hx' y hy ↦ by
        simpa [Real.dist_eq] using hpq (hUK hx') (hVY hy)⟩⟩
    · exact ⟨Set.univ, Set.univ, fun h ↦ absurd h hx⟩
  choose U V hcov using hcover
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image (fun x hx ↦ (hcov x hx).1)
    fun x hx ↦ Set.mem_biUnion hx (hcov x hx).2.2.1
  have hV_nhds : (⋂ x ∈ t, V x) ∈ 𝓝 y₀ :=
    (ht_fin.isOpen_biInter fun x hx ↦ (hcov x (ht_sub hx)).2.1).mem_nhds
      (Set.mem_iInter₂.mpr fun x hx ↦ (hcov x (ht_sub hx)).2.2.2.1)
  filter_upwards [nhdsWithin_le_nhds hV_nhds, self_mem_nhdsWithin] with y hyV_mem hyY₀
  have hdiff : ∀ x' ∈ K, |F (x', y) - F (x', y₀)| ≤ 2 * δ := fun x' hx' ↦ by
    obtain ⟨x, hxt, hx'U⟩ := Set.mem_iUnion₂.mp (ht_cov hx')
    have hc := hcov x (ht_sub hxt)
    have h1 := hc.2.2.2.2 x' ⟨hx'U, hx'⟩ y ⟨Set.mem_iInter₂.mp hyV_mem x hxt, hyY₀⟩
    have h2 := hc.2.2.2.2 x' ⟨hx'U, hx'⟩ y₀ ⟨hc.2.2.2.1, hy₀⟩
    calc |F (x', y) - F (x', y₀)|
        = |(F (x', y) - F (x, y₀)) - (F (x', y₀) - F (x, y₀))| := by ring_nf
      _ ≤ |F (x', y) - F (x, y₀)| + |F (x', y₀) - F (x, y₀)| := abs_sub _ _
      _ ≤ δ + δ := add_le_add h1.le h2.le
      _ = 2 * δ := by ring
  have hbdd_y : BddAbove ((fun x' ↦ F (x', y)) '' K) :=
    (hK.image_of_continuousOn (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x' hx' ↦ ⟨hx', hyY₀⟩)).bddAbove
  have hbdd_y₀ : BddAbove ((fun x' ↦ F (x', y₀)) '' K) :=
    (hK.image_of_continuousOn (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x' hx' ↦ ⟨hx', hy₀⟩)).bddAbove
  rw [Real.dist_eq]
  exact (abs_sSup_image_sub_le hKne hbdd_y hbdd_y₀ hdiff).trans_lt (by norm_num [δ]; linarith)

private lemma exists_isLeast_sSup_of_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    {S₀ : Set Y} (hS₀ : IsCompact S₀) (hS₀ne : S₀.Nonempty)
    {F : X × Y → ℝ} (hF : ContinuousOn F (K ×ˢ S₀)) :
    IsLeast ((fun y ↦ sSup ((fun x ↦ F (x, y)) '' K)) '' S₀)
      (sInf ((fun y ↦ sSup ((fun x ↦ F (x, y)) '' K)) '' S₀)) := by
  have hG := continuousOn_sSup_compact hK hKne hF
  obtain ⟨v, hv⟩ := (hS₀.image_of_continuousOn hG).exists_isLeast (hS₀ne.image _)
  rwa [hv.csInf_eq]

/-- **Compactness attainment (`IsGreatest`) for `robustCVaRPolicyVal`** (`\eqref{eq:ori_prob}`):
for any nonempty kernel ambiguity set `Pcal` whose image under `kernelToReal` is compact, the
inner supremum in `robustCVaRPolicyVal` is attained at some transition kernel `Ptilde ∈ Pcal`. -/
theorem exists_isGreatest_robustCVaRPolicyVal_of_isCompact {S A : Type u} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    (hP_comp : IsCompact (kernelToReal '' Pcal)) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    IsGreatest ((fun Ptilde : S → A → PMF S ↦ cvarPolicyVal Ptilde C γ α π x₀) '' Pcal)
      (robustCVaRPolicyVal Pcal C γ α π x₀) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype A := Fintype.ofFinite A
  set F : (S × A × S → ℝ) → ℝ := fun f ↦
    trajCVaRVal (max M 0 / (1 - γ)) α C γ x₀ (f, policyToReal π)
  have hF_cont : ContinuousOn F (kernelToReal '' Pcal) :=
    (continuousOn_trajCVaRVal hγ₀ hγ₁ hC hα x₀).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ ⟨Q, _, hQ⟩ ↦ ⟨⟨Q, hQ⟩, ⟨π, rfl⟩⟩
  have himg_eq : ((fun Ptilde : S → A → PMF S ↦ cvarPolicyVal Ptilde C γ α π x₀) '' Pcal) =
      F '' (kernelToReal '' Pcal) := by
    ext v; simp only [Set.mem_image]
    exact ⟨fun ⟨Q, hQ, hQv⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩,
        (trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀).trans hQv⟩,
      fun ⟨_, ⟨Q, hQ, hQk⟩, hQv⟩ ↦ ⟨Q, hQ,
        ((trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀).symm.trans (by rw [hQk]; exact hQv))⟩⟩
  obtain ⟨v, hv⟩ := (hP_comp.image_of_continuousOn hF_cont).exists_isGreatest
    ((hP.image kernelToReal).image F)
  have heq_set : ((fun Ptilde : S → A → PMF S ↦
      rvExpectedShortfall (MDP.trajMeasure Ptilde π x₀) (1 - α) (MDP.discountedReturn C γ)) ''
        Pcal) = ((fun Ptilde : S → A → PMF S ↦ cvarPolicyVal Ptilde C γ α π x₀) '' Pcal) := by
    simp only [cvarPolicyVal_apply]
  rw [robustCVaRPolicyVal_apply, heq_set, himg_eq, hv.csSup_eq]; exact hv

/-- **Minimax attainment (`IsLeast`) for `robustCVaROptVal`** (`\eqref{eq:ori_prob}`): for any
nonempty kernel ambiguity set `Pcal` whose `kernelToReal` image is compact, there exists an
optimal history-dependent policy `π* : MDP.HistoryPolicy S A` attaining `robustCVaROptVal`. -/
theorem exists_isLeast_robustCVaROptVal_of_isCompact {S A : Type u} [Finite S] [Finite A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    (hP_comp : IsCompact (kernelToReal '' Pcal)) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    IsLeast (Set.range fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀)
      (robustCVaROptVal Pcal C γ α x₀) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype A := Fintype.ofFinite A
  set G : ((Σ t : ℕ, MDP.History S A t × A) → ℝ) → ℝ := fun g ↦
    sSup ((fun f ↦ trajCVaRVal (max M 0 / (1 - γ)) α C γ x₀ (f, g)) '' (kernelToReal '' Pcal))
  have hG_eq : ∀ π : MDP.HistoryPolicy S A,
      G (policyToReal π) = robustCVaRPolicyVal Pcal C γ α π x₀ := fun π ↦ by
    dsimp only [G]; rw [robustCVaRPolicyVal_apply]
    congr 1; ext v; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨Q, hQ, hQk⟩, h⟩ ↦ ⟨Q, hQ, by
        rw [← cvarPolicyVal_apply, ← trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀, hQk]; exact h⟩,
      fun ⟨Q, hQ, h⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩, by
        rw [trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀, cvarPolicyVal_apply]; exact h⟩⟩
  have hrange : (Set.range fun π : MDP.HistoryPolicy S A ↦
      robustCVaRPolicyVal Pcal C γ α π x₀) = G '' Set.range (policyToReal (S := S) (A := A)) := by
    ext v; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨π, h⟩ ↦ ⟨_, ⟨π, rfl⟩, (hG_eq π).trans h⟩,
      fun ⟨_, ⟨π, hπ⟩, h⟩ ↦ ⟨π, (hG_eq π).symm.trans (by rw [hπ]; exact h)⟩⟩
  have hne : (Set.range (policyToReal (S := S) (A := A))).Nonempty :=
    ⟨policyToReal (fun _ _ ↦ PMF.pure (Classical.arbitrary A)), _, rfl⟩
  rw [robustCVaROptVal_apply, hrange]
  exact exists_isLeast_sSup_of_compact hP_comp (hP.image kernelToReal)
    isCompact_range_policyToReal hne
    ((continuousOn_trajCVaRVal hγ₀ hγ₁ hC hα x₀).mono (Set.prod_mono
      (by rintro _ ⟨Q, _, hQ⟩; exact ⟨Q, hQ⟩) Subset.rfl))

/-- **Dual minimax attainment (`IsLeast`) for `dualTrajRobustCVaROptVal`** (`\eqref{eq:dual_prob}`).
-/
theorem exists_isLeast_dualTrajRobustCVaROptVal_of_isCompact {S A : Type u} [Finite S]
    [Finite A] [Nonempty A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    (hP_comp : IsCompact (kernelToReal '' Pcal)) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    IsLeast
      (Set.range fun π : MDP.HistoryPolicy S A ↦ dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀)
      (dualTrajRobustCVaROptVal Pcal C γ α x₀) := by
  have hcongr : (Set.range fun π : MDP.HistoryPolicy S A ↦
        dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀) =
      Set.range fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀ := by
    ext v; simp only [Set.mem_range]
    exact exists_congr fun π ↦ by
      rw [dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal Pcal hγ₀ hγ₁ hC hα π x₀]
  rw [hcongr, dualTrajRobustCVaROptVal_eq_robustCVaROptVal Pcal hγ₀ hγ₁ hC hα x₀]
  exact exists_isLeast_robustCVaROptVal_of_isCompact hP hP_comp hγ₀ hγ₁ hC hα x₀

/-- **Admissible-policy minimax attainment (`IsLeast`) for `robustCVaRAdmissibleOptVal`**
(`\eqref{eq:ori_prob}` over admissible history-dependent policies). -/
theorem exists_isLeast_robustCVaRAdmissibleOptVal_of_isCompact {S A : Type u} [Finite S]
    [Finite A] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    (hP_comp : IsCompact (kernelToReal '' Pcal)) (avail : S → Set A)
    (havail : ∀ x, (avail x).Nonempty) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    IsLeast ((fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) ''
        {π : MDP.HistoryPolicy S A | MDP.IsAdmissibleHistoryPolicy avail π})
      (robustCVaRAdmissibleOptVal avail Pcal C γ α x₀) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype A := Fintype.ofFinite A
  set G : ((Σ t : ℕ, MDP.History S A t × A) → ℝ) → ℝ := fun g ↦
    sSup ((fun f ↦ trajCVaRVal (max M 0 / (1 - γ)) α C γ x₀ (f, g)) '' (kernelToReal '' Pcal))
  have hG_eq : ∀ π : MDP.HistoryPolicy S A,
      G (policyToReal π) = robustCVaRPolicyVal Pcal C γ α π x₀ := fun π ↦ by
    dsimp only [G]; rw [robustCVaRPolicyVal_apply]
    congr 1; ext v; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨Q, hQ, hQk⟩, h⟩ ↦ ⟨Q, hQ, by
        rw [← cvarPolicyVal_apply, ← trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀, hQk]; exact h⟩,
      fun ⟨Q, hQ, h⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩, by
        rw [trajCVaRVal_kernel_policy Q π hγ₀ hγ₁ hC hα x₀, cvarPolicyVal_apply]; exact h⟩⟩
  have himg_eq : ((fun π : MDP.HistoryPolicy S A ↦ robustCVaRPolicyVal Pcal C γ α π x₀) ''
      {π | MDP.IsAdmissibleHistoryPolicy avail π}) =
      G '' (policyToReal ''
        {π : MDP.HistoryPolicy S A | MDP.IsAdmissibleHistoryPolicy avail π}) := by
    ext v; simp only [Set.mem_image]
    exact ⟨fun ⟨π, hπ, h⟩ ↦ ⟨_, ⟨π, hπ, rfl⟩, (hG_eq π).trans h⟩,
      fun ⟨_, ⟨π, hπ, hπk⟩, h⟩ ↦ ⟨π, hπ, (hG_eq π).symm.trans (by rw [hπk]; exact h)⟩⟩
  rw [robustCVaRAdmissibleOptVal_apply, himg_eq]
  exact exists_isLeast_sSup_of_compact hP_comp (hP.image kernelToReal)
    (isCompact_image_admissibleHistoryPolicy avail)
    ((nonempty_admissibleHistoryPolicy avail havail).image _)
    ((continuousOn_trajCVaRVal hγ₀ hγ₁ hC hα x₀).mono (Set.prod_mono
      (by rintro _ ⟨Q, _, hQ⟩; exact ⟨Q, hQ⟩)
      (by rintro _ ⟨π, _, hπ⟩; exact ⟨π, hπ⟩)))

/-- **Attainment (`IsLeast`) for nominal `cvarOptVal`** (`\eqref{eq:cvar_prob}`). -/
theorem exists_isLeast_cvarOptVal {S A : Type u} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    IsLeast (Set.range fun π : MDP.HistoryPolicy S A ↦ cvarPolicyVal P C γ α π x₀)
      (cvarOptVal P C γ α x₀) := by
  have hcomp : IsCompact (kernelToReal '' ({P} : Set (S → A → PMF S))) := by
    rw [Set.image_singleton]; exact isCompact_singleton
  have h := exists_isLeast_robustCVaROptVal_of_isCompact (Set.singleton_nonempty P)
    hcomp hγ₀ hγ₁ hC hα x₀
  have hpol : ∀ π : MDP.HistoryPolicy S A,
      robustCVaRPolicyVal {P} C γ α π x₀ = cvarPolicyVal P C γ α π x₀ := fun π ↦ by
    rw [robustCVaRPolicyVal_apply, Set.image_singleton, csSup_singleton, cvarPolicyVal_apply]
  have hopt : robustCVaROptVal {P} C γ α x₀ = cvarOptVal P C γ α x₀ := by
    rw [robustCVaROptVal_apply, cvarOptVal_apply]
    congr 1; ext v; simp only [Set.mem_range]; exact exists_congr fun π ↦ by rw [hpol π]
  simpa only [hpol, hopt] using h

/-- **Minimax attainment (`IsLeast`) for the single-supremum envelope objective `envelopeOptVal`**
(`\eqref{eq:single_max}`). -/
theorem exists_isLeast_envelopeOptVal_of_isCompact {S A : Type u} [Finite S] [Finite A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] {Qcal : Set (S → A → PMF S)} (hQ : Qcal.Nonempty)
    (hQ_comp : IsCompact (kernelToReal '' Qcal)) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (x₀ : S) :
    IsLeast (Set.range fun π : MDP.HistoryPolicy S A ↦ envelopePolicyVal Qcal C γ π x₀)
      (envelopeOptVal Qcal C γ x₀) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype A := Fintype.ofFinite A
  set G : ((Σ t : ℕ, MDP.History S A t × A) → ℝ) → ℝ := fun g ↦
    sSup ((fun f ↦ trajExpVal C γ x₀ (f, g)) '' (kernelToReal '' Qcal))
  have hG_eq : ∀ π : MDP.HistoryPolicy S A,
      G (policyToReal π) = envelopePolicyVal Qcal C γ π x₀ := fun π ↦ by
    dsimp only [G]; rw [envelopePolicyVal_apply]; congr 1; ext v; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨Q, hQm, hQk⟩, h⟩ ↦ ⟨Q, hQm,
        (trajExpVal_kernel_policy Q π hγ₀ hγ₁ hC x₀).symm.trans (by rw [hQk]; exact h)⟩,
      fun ⟨Q, hQm, h⟩ ↦ ⟨_, ⟨Q, hQm, rfl⟩,
        (trajExpVal_kernel_policy Q π hγ₀ hγ₁ hC x₀).trans h⟩⟩
  have hrange : (Set.range fun π : MDP.HistoryPolicy S A ↦ envelopePolicyVal Qcal C γ π x₀) =
      G '' Set.range (policyToReal (S := S) (A := A)) := by
    ext v; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨π, h⟩ ↦ ⟨_, ⟨π, rfl⟩, (hG_eq π).trans h⟩,
      fun ⟨_, ⟨π, hπ⟩, h⟩ ↦ ⟨π, (hG_eq π).symm.trans (by rw [hπ]; exact h)⟩⟩
  have hne : (Set.range (policyToReal (S := S) (A := A))).Nonempty :=
    ⟨policyToReal (fun _ _ ↦ PMF.pure (Classical.arbitrary A)), _, rfl⟩
  rw [envelopeOptVal_apply, hrange]
  exact exists_isLeast_sSup_of_compact hQ_comp (hQ.image kernelToReal)
    isCompact_range_policyToReal hne
    ((continuousOn_trajExpVal hγ₀ hγ₁ hC x₀).mono (Set.prod_mono
      (by rintro _ ⟨Q, _, hQ⟩; exact ⟨Q, hQ⟩) Subset.rfl))

/-- **Attainment (`IsGreatest`) for Section 3.A Radon–Nikodym `robustCVaRPolicyVal`**. -/
theorem exists_isGreatest_robustCVaRPolicyVal_rn {S A : Type u} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) {K : S → A → ℝ} (hK : ∀ x a, 1 ≤ K x a)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    IsGreatest ((fun Ptilde ↦ cvarPolicyVal Ptilde C γ α π x₀) '' rnKernelAmbiguitySet P K)
      (robustCVaRPolicyVal (rnKernelAmbiguitySet P K) C γ α π x₀) :=
  exists_isGreatest_robustCVaRPolicyVal_of_isCompact
    ⟨P, self_mem_rnKernelAmbiguitySet hK⟩ (isCompact_image_rnKernelAmbiguitySet P K)
    hγ₀ hγ₁ hC hα π x₀

/-- **Attainment (`IsLeast`) for Section 3.A Radon–Nikodym `robustCVaROptVal`**. -/
theorem exists_isLeast_robustCVaROptVal_rn {S A : Type u} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) {K : S → A → ℝ} (hK : ∀ x a, 1 ≤ K x a)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    IsLeast
      (Set.range fun π : MDP.HistoryPolicy S A ↦
        robustCVaRPolicyVal (rnKernelAmbiguitySet P K) C γ α π x₀)
      (robustCVaROptVal (rnKernelAmbiguitySet P K) C γ α x₀) :=
  exists_isLeast_robustCVaROptVal_of_isCompact
    ⟨P, self_mem_rnKernelAmbiguitySet hK⟩ (isCompact_image_rnKernelAmbiguitySet P K)
    hγ₀ hγ₁ hC hα x₀

/-- **Attainment (`IsGreatest`) for Section 3.B KL `robustCVaRPolicyVal`**. -/
theorem exists_isGreatest_robustCVaRPolicyVal_kl {S A : Type u} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) {K : S → A → ℝ} (hK : ∀ x a, 0 ≤ K x a)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    IsGreatest ((fun Ptilde ↦ cvarPolicyVal Ptilde C γ α π x₀) '' klKernelAmbiguitySet P K)
      (robustCVaRPolicyVal (klKernelAmbiguitySet P K) C γ α π x₀) :=
  exists_isGreatest_robustCVaRPolicyVal_of_isCompact
    ⟨P, self_mem_klKernelAmbiguitySet hK⟩ (isCompact_image_klKernelAmbiguitySet P K)
    hγ₀ hγ₁ hC hα π x₀

/-- **Attainment (`IsLeast`) for Section 3.B KL `robustCVaROptVal`**. -/
theorem exists_isLeast_robustCVaROptVal_kl {S A : Type u} [Finite S] [Finite A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) {K : S → A → ℝ} (hK : ∀ x a, 0 ≤ K x a)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    IsLeast
      (Set.range fun π : MDP.HistoryPolicy S A ↦
        robustCVaRPolicyVal (klKernelAmbiguitySet P K) C γ α π x₀)
      (robustCVaROptVal (klKernelAmbiguitySet P K) C γ α x₀) :=
  exists_isLeast_robustCVaROptVal_of_isCompact
    ⟨P, self_mem_klKernelAmbiguitySet hK⟩ (isCompact_image_klKernelAmbiguitySet P K)
    hγ₀ hγ₁ hC hα x₀

end ContinuityAndAttainment

end Papers.arxiv_2405_01718
