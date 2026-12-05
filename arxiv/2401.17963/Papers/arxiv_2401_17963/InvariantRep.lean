module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo estimation from many short
Markov chains", arXiv:2401.17963, https://arxiv.org/abs/2401.17963. Original paper copyright (c)
2024 Austin Brown, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2401_17963.Defs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Invariant-Measure Return Representations and Drift Bounds

Formalization of Appendices A and B of Austin Brown (2024), establishing invariant-measure
integrability (`integrable_of_driftCondition`, `integral_le_of_driftCondition`), return-time
supermartingale bounds (`ae_firstReturnTime_lt_top_of_driftCondition`,
`returnKernelOp_le_of_driftCondition`, `returnKernelOp_abs_le_of_driftCondition`,
`returnKernelOp_le_driftBiasConst`), invariant-measure return representations
(`integral_returnKernelOp_eq`, `integral_returnKernelOp_eq_of_multDrift`), and exponential
return-time moment bounds (`integral_exp_pathReturnSum_le_of_multDrift`,
`returnKernelOp_le_of_multDrift`, `returnKernelOp_le_multDriftConst`).

## Formalization Notes: None.
-/

@[expose] public section
noncomputable section
attribute [local instance 10] Classical.propDecidable
open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2401_17963

section DriftRepresentations
variable {X : Type*} [MeasurableSpace X]
variable {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K R : ℝ}

/-! ### 1. Invariant-measure integrability under additive drift (Lemma 1) -/

private lemma drift_trunc_step (hdrift : DriftCondition P V f γ K) {M : ℝ} (hM : 1 ≤ M) (x : X) :
    ∫ y, min (V y) M ∂P x + (1 - γ) * ({z | V z ≤ M}.indicator f x) ≤ min (V x) M + K := by
  have hint_Vm : Integrable (fun y ↦ min (V y) M) (P x) :=
    Integrable.of_bound (hdrift.measurable_V.min measurable_const).aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (hdrift.V_nonneg y) (zero_le_one.trans hM))]
        exact min_le_right _ _)
  have hle_V := integral_mono hint_Vm (hdrift.integrable_V x) fun _ ↦ min_le_left _ _
  have hle_M : ∫ y, min (V y) M ∂P x ≤ M :=
    (integral_mono hint_Vm (integrable_const M) fun _ ↦ min_le_right _ _).trans_eq (by simp)
  by_cases hx : V x ≤ M
  · rw [min_eq_left hx, Set.indicator_of_mem hx]; linarith [hdrift.drift_le x]
  · push Not at hx
    rw [min_eq_right hx.le, Set.indicator_of_notMem (not_le.mpr hx), mul_zero, add_zero]
    linarith [hdrift.K_pos]

private lemma lintegral_trunc_indicator_le (hdrift : DriftCondition P V f γ K)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π) {M : ℝ} (hM : 1 ≤ M) :
    ENNReal.ofReal (1 - γ) * ∫⁻ x, ENNReal.ofReal ({z | V z ≤ M}.indicator f x) ∂π ≤
      ENNReal.ofReal K := by
  let Vm : X → ℝ := fun y ↦ min (V y) M
  have hVm_meas : Measurable Vm := hdrift.measurable_V.min measurable_const
  have hVm_nn : ∀ y, 0 ≤ Vm y := fun y ↦ le_min (hdrift.V_nonneg y) (zero_le_one.trans hM)
  have hVm_int : ∀ (μ : Measure X) [IsFiniteMeasure μ], Integrable Vm μ := fun μ _ ↦
    Integrable.of_bound hVm_meas.aestronglyMeasurable M (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hVm_nn y)]; exact min_le_right _ _)
  have hS_meas : MeasurableSet {z | V z ≤ M} := measurableSet_Iic.preimage hdrift.measurable_V
  have h_pt : ∀ x, ENNReal.ofReal (∫ y, Vm y ∂P x) +
      ENNReal.ofReal (1 - γ) * ENNReal.ofReal ({z | V z ≤ M}.indicator f x) ≤
      ENNReal.ofReal (Vm x) + ENNReal.ofReal K := fun x ↦ by
    have h1 := ENNReal.ofReal_le_ofReal (drift_trunc_step hdrift hM x)
    rwa [ENNReal.ofReal_add (integral_nonneg hVm_nn) (mul_nonneg hdrift.one_sub_gamma_pos.le
        (Set.indicator_nonneg (fun y _ ↦ hdrift.f_nonneg y) _)),
      ENNReal.ofReal_mul hdrift.one_sub_gamma_pos.le,
      ENNReal.ofReal_add (hVm_nn x) hdrift.K_pos.le] at h1
  have h_int := lintegral_mono (μ := π) h_pt
  rw [lintegral_add_left
      ((hVm_meas.stronglyMeasurable.integral_kernel (κ := P)).measurable.ennreal_ofReal),
    lintegral_const_mul _ (hdrift.measurable_f.indicator hS_meas).ennreal_ofReal,
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h_int
  have h_bind : ∫⁻ x, ENNReal.ofReal (∫ y, Vm y ∂P x) ∂π = ∫⁻ x, ENNReal.ofReal (Vm x) ∂π := by
    have h_eq : (fun x ↦ ENNReal.ofReal (∫ y, Vm y ∂P x)) =
        fun x ↦ ∫⁻ y, ENNReal.ofReal (Vm y) ∂P x := by
      ext x; exact ofReal_integral_eq_lintegral_ofReal (hVm_int (P x)) (Eventually.of_forall hVm_nn)
    rw [h_eq, ← Measure.lintegral_bind P.aemeasurable hVm_meas.ennreal_ofReal.aemeasurable,
      hinv.def]
  rw [h_bind] at h_int
  have h_fin : ∫⁻ x, ENNReal.ofReal (Vm x) ∂π ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hVm_int π) (Eventually.of_forall hVm_nn)]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.add_le_add_iff_left h_fin).mp h_int

private lemma tendsto_lintegral_trunc_f (hdrift : DriftCondition P V f γ K) (π : Measure X) :
    Tendsto (fun m : ℕ ↦ ∫⁻ x, ENNReal.ofReal ({z | V z ≤ (m : ℝ) + 1}.indicator f x) ∂π)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂π)) := by
  let g : ℕ → X → ℝ≥0∞ := fun m x ↦ ENNReal.ofReal ({z | V z ≤ (m : ℝ) + 1}.indicator f x)
  have hg_meas : ∀ m, AEMeasurable (g m) π := fun m ↦ (hdrift.measurable_f.indicator
    (measurableSet_Iic.preimage hdrift.measurable_V)).ennreal_ofReal.aemeasurable
  have hg_mono : ∀ᵐ x ∂π, Monotone (fun m ↦ g m x) := Eventually.of_forall fun x m n hmn ↦ by
    apply ENNReal.ofReal_le_ofReal
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
    · exact hdrift.f_nonneg x
    · exact le_rfl
  have hg_lim : ∀ᵐ x ∂π, Tendsto (fun m ↦ g m x) atTop (𝓝 (ENNReal.ofReal (f x))) :=
    Eventually.of_forall fun x ↦ by
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (V x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hx : V x ≤ (m : ℝ) + 1 := by
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
      simp only [g, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hx]
  exact lintegral_tendsto_of_tendsto_of_monotone (μ := π) hg_meas hg_mono hg_lim

private lemma lintegral_f_le_of_driftCondition (hdrift : DriftCondition P V f γ K)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π) :
    ENNReal.ofReal (1 - γ) * ∫⁻ x, ENNReal.ofReal (f x) ∂π ≤ ENNReal.ofReal K :=
  le_of_tendsto' (ENNReal.Tendsto.const_mul (tendsto_lintegral_trunc_f hdrift π)
    (Or.inr ENNReal.ofReal_ne_top))
    fun m ↦ lintegral_trunc_indicator_le hdrift hinv (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- **Lemma 1 (integrability under additive drift)**: if $P$ satisfies the additive drift
condition `DriftCondition P V f γ K` and $\pi$ is an invariant probability measure for $P$, then
$f$ is $\pi$-integrable. -/
theorem integrable_of_driftCondition (hdrift : DriftCondition P V f γ K)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π) : Integrable f π := by
  have h_lim_le := lintegral_f_le_of_driftCondition hdrift hinv
  have h_fin : ∫⁻ x, ENNReal.ofReal (f x) ∂π < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hdrift.one_sub_gamma_pos).ne'] at h_lim_le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h_lim_le)
  refine ⟨hdrift.measurable_f.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdrift.f_nonneg _)]
  exact h_fin

/-- **Lemma 1 (stationary expectation bound under additive drift)**: if $P$ satisfies
`DriftCondition P V f γ K` and $\pi$ is an invariant probability measure for $P$, then
$\int f \, \mathrm{d}\pi \le K / (1 - \gamma)$. -/
theorem integral_le_of_driftCondition (hdrift : DriftCondition P V f γ K)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π) :
    ∫ x, f x ∂π ≤ K / (1 - γ) := by
  have h_le : ENNReal.ofReal (1 - γ) * ENNReal.ofReal (∫ x, f x ∂π) ≤ ENNReal.ofReal K := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_driftCondition hdrift hinv)
      (Eventually.of_forall hdrift.f_nonneg)]
    exact lintegral_f_le_of_driftCondition hdrift hinv
  rw [← ENNReal.ofReal_mul hdrift.one_sub_gamma_pos.le] at h_le
  exact (le_div_iff₀' hdrift.one_sub_gamma_pos).mpr
    ((ENNReal.ofReal_le_ofReal_iff hdrift.K_pos.le).mp h_le)

/-! ### 2. Return-time supermartingale bound under additive drift (Lemma 2) -/

omit [IsMarkovKernel P] in
private lemma drift_sublevel_step_of_le {x : X}
    (h_le : ∫ y, V y ∂P x - V x ≤ -(1 - γ) * f x + K)
    (hf_nonneg : 0 ≤ f x) (hK_nonneg : 0 ≤ K) (hR_pos : 0 < R) :
    ∫ y, V y ∂P x - V x ≤
      -(1 - gammaR γ K R) * f x + K * (driftSublevelSet f R).indicator 1 x := by
  have h_id : -(1 - γ) * f x + K = -(1 - gammaR γ K R) * f x + K * (1 - f x / R) := by
    rw [gammaR_def]; field_simp [hR_pos.ne']; ring
  have h_ind : K * (1 - f x / R) ≤ K * (driftSublevelSet f R).indicator 1 x := by
    by_cases hx : x ∈ driftSublevelSet f R
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have hfR : 0 ≤ f x / R := div_nonneg hf_nonneg hR_pos.le; nlinarith
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hfR : 1 < f x / R := (one_lt_div hR_pos).mpr (not_le.mp hx); nlinarith
  linarith

private lemma withTop_le_of_lt_nat_succ {τ : WithTop ℕ} {n : ℕ}
    (h : τ < ((n + 1 : ℕ) : WithTop ℕ)) : τ ≤ (n : WithTop ℕ) := by
  cases τ with
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe m => exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp h))

private def stoppedIdx (C : Set X) (n : ℕ) (ω : ℕ → X) : ℕ :=
  (min (firstReturnTime C ω) (n : WithTop ℕ)).untopD n + 1

omit [MeasurableSpace X] in
private lemma untopD_min_coe (m k : ℕ) :
    (min (m : WithTop ℕ) (k : WithTop ℕ)).untopD k = min m k := by
  by_cases h : m ≤ k
  · have h1 : min (m : WithTop ℕ) (k : WithTop ℕ) = (m : WithTop ℕ) :=
      min_eq_left (WithTop.coe_le_coe.mpr h)
    rw [h1, min_eq_left h]; rfl
  · have h' := le_of_not_ge h
    have h1 : min (m : WithTop ℕ) (k : WithTop ℕ) = (k : WithTop ℕ) :=
      min_eq_right (WithTop.coe_le_coe.mpr h')
    rw [h1, min_eq_right h']; rfl

omit [MeasurableSpace X] in
private lemma untopD_min_some (m k : ℕ) :
    (min (WithTop.some m) (k : WithTop ℕ)).untopD k = min m k := untopD_min_coe m k

omit [MeasurableSpace X] in
private lemma stoppedIdx_le (C : Set X) (n : ℕ) (ω : ℕ → X) : stoppedIdx C n ω ≤ n + 1 := by
  dsimp only [stoppedIdx]; cases firstReturnTime C ω with
  | top => rw [min_top_left]; exact le_rfl
  | coe m => exact Nat.succ_le_succ ((untopD_min_coe m n).le.trans (min_le_right m n))

omit [MeasurableSpace X] in
private lemma stoppedIdx_zero (C : Set X) (ω : ℕ → X) : stoppedIdx C 0 ω = 1 :=
  le_antisymm (stoppedIdx_le C 0 ω) (Nat.le_add_left 1 _)

omit [MeasurableSpace X] in
private lemma stoppedIdx_eq_of_le {C : Set X} {ω : ℕ → X} {n : ℕ}
    (h : firstReturnTime C ω ≤ (n : WithTop ℕ)) : stoppedIdx C (n + 1) ω = stoppedIdx C n ω := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt h (WithTop.coe_lt_top n)).ne
  have hmn : m ≤ n := WithTop.coe_le_coe.mp (hm ▸ h)
  rw [stoppedIdx, stoppedIdx, ← hm, untopD_min_some, untopD_min_some]; omega

omit [MeasurableSpace X] in
private lemma stoppedIdx_eq_of_ge {C : Set X} {ω : ℕ → X} {n : ℕ}
    (h : ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω) :
    stoppedIdx C n ω = n + 1 ∧ stoppedIdx C (n + 1) ω = n + 2 := by
  cases hτ : firstReturnTime C ω with
  | top => rw [stoppedIdx, stoppedIdx, hτ, min_top_left, min_top_left]; exact ⟨rfl, rfl⟩
  | coe m =>
    rw [hτ] at h; have hm : n + 1 ≤ m := WithTop.coe_le_coe.mp h
    rw [stoppedIdx, stoppedIdx, hτ, untopD_min_some, untopD_min_some]; exact ⟨by omega, by omega⟩

omit [MeasurableSpace X] in
private lemma sum_indicator_return_le_one (C : Set X) (n : ℕ) (ω : ℕ → X) :
    (∑ k ∈ Finset.Icc 1 n,
      if (k : WithTop ℕ) ≤ firstReturnTime C ω then C.indicator (1 : X → ℝ) (ω k) else 0) ≤ 1 := by
  by_cases hex : ∃ j ∈ Finset.Icc 1 n, ω j ∈ C
  · have hle : firstReturnTime C ω ≤ (n : WithTop ℕ) :=
      firstReturnTime_le_iff.mpr (by simpa [Finset.mem_Icc] using hex)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt hle (WithTop.coe_lt_top n)).ne
    have hm_le : m ≤ n := WithTop.coe_le_coe.mp (hm ▸ hle)
    have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ one_le_firstReturnTime C ω)
    calc (∑ k ∈ Finset.Icc 1 n,
          if (k : WithTop ℕ) ≤ firstReturnTime C ω then C.indicator (1 : X → ℝ) (ω k) else 0)
        ≤ ∑ k ∈ Finset.Icc 1 n, if k = m then (1 : ℝ) else 0 := Finset.sum_le_sum fun k hk ↦ by
          by_cases hkm : k = m
          · subst hkm; rw [ite_eq_left (hm ▸ le_rfl), ite_eq_left rfl]
            exact Set.indicator_le_self' (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) _
          · rw [ite_eq_right hkm]; split_ifs with hkle
            · have hklt : (k : WithTop ℕ) < firstReturnTime C ω :=
                lt_of_le_of_ne hkle (by rw [← hm]; exact WithTop.coe_inj.ne.mpr hkm)
              have hnot : ω k ∉ C := fun hkC ↦ not_lt_of_ge
                (firstReturnTime_le_iff.mpr ⟨k, ⟨(Finset.mem_Icc.mp hk).1, le_rfl⟩, hkC⟩) hklt
              simp [hnot]
            · exact le_rfl
      _ = 1 := by simp [Finset.mem_Icc.mpr ⟨hm1, hm_le⟩]
  · push Not at hex
    exact (Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]).trans_le zero_le_one

private lemma kernel_pow_univ (x : X) : ∀ m : ℕ, ((P ^ m : Kernel X X) x) Set.univ = 1
  | 0 => by
    change (Kernel.id x) Set.univ = 1; rw [Kernel.id_apply, Measure.dirac_apply' _ .univ]; simp
  | m + 1 => by
    rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply,
      Measure.bind_apply MeasurableSet.univ P.aemeasurable]; simp [kernel_pow_univ x m]

private lemma integrable_eval_of_driftCondition (hdrift : DriftCondition P V f γ K) (x : X) :
    ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω : ℕ → X ↦ V (ω k)) (markovChainLaw (Measure.dirac x) P) ∧
      Integrable (fun ω : ℕ → X ↦ f (ω k)) (markovChainLaw (Measure.dirac x) P) := by
  have h_fin_V : ∀ k : ℕ, 1 ≤ k → ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ k : Kernel X X) x) < ⊤ := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      rw [pow_one, ← ofReal_integral_eq_lintegral_ofReal (hdrift.integrable_V x)
        (Eventually.of_forall hdrift.V_nonneg)]; exact ENNReal.ofReal_lt_top
    | succ m _ ih =>
      rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply,
        Measure.lintegral_bind P.aemeasurable hdrift.measurable_V.ennreal_ofReal.aemeasurable]
      calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (V z) ∂P y ∂((P ^ m : Kernel X X) x)
          ≤ ∫⁻ y, (ENNReal.ofReal (V y) + ENNReal.ofReal K) ∂((P ^ m : Kernel X X) x) :=
            lintegral_mono fun y ↦ by
              rw [← ofReal_integral_eq_lintegral_ofReal (hdrift.integrable_V y)
                (Eventually.of_forall hdrift.V_nonneg),
                ← ENNReal.ofReal_add (hdrift.V_nonneg y) hdrift.K_pos.le]
              exact ENNReal.ofReal_le_ofReal (by
                linarith [hdrift.drift_le y,
                  mul_nonneg hdrift.one_sub_gamma_pos.le (hdrift.f_nonneg y)])
        _ = ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ m : Kernel X X) x) + ENNReal.ofReal K := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, kernel_pow_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ih, ENNReal.ofReal_lt_top⟩
  intro k hk
  have hmarg : (markovChainLaw (Measure.dirac x) P).map (fun ω : ℕ → X ↦ ω k) =
      (P ^ k : Kernel X X) x := by
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (P ^ k).measurable]
  have hint_V : Integrable (fun ω : ℕ → X ↦ V (ω k)) (markovChainLaw (Measure.dirac x) P) :=
    (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp (hmarg.symm ▸
        ⟨hdrift.measurable_V.aestronglyMeasurable, by
          simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdrift.V_nonneg _)]
          exact h_fin_V k hk⟩)
  refine ⟨hint_V, ((hint_V.add (integrable_const K)).const_mul (1 - γ)⁻¹).mono'
    (hdrift.measurable_f.comp (measurable_pi_apply k)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)⟩
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [Real.norm_of_nonneg (hdrift.f_nonneg _), inv_mul_eq_div,
    le_div_iff₀' hdrift.one_sub_gamma_pos]
  linarith [hdrift.drift_le (ω k),
    integral_nonneg_of_ae (μ := P (ω k)) (Eventually.of_forall hdrift.V_nonneg)]

private def driftSupermartingale (V f : X → ℝ) (γ K R : ℝ) (n : ℕ) (ω : ℕ → X) : ℝ :=
  let C := driftSublevelSet f R
  V (ω (stoppedIdx C n ω)) +
    (1 - gammaR γ K R) * (∑ k ∈ Finset.Icc 1 n,
      if (k : WithTop ℕ) ≤ firstReturnTime C ω then f (ω k) else 0) -
    K * (∑ k ∈ Finset.Icc 1 n,
      if (k : WithTop ℕ) ≤ firstReturnTime C ω then C.indicator (1 : X → ℝ) (ω k) else 0)

omit [MeasurableSpace X] in
private lemma driftSupermartingale_diff (V f : X → ℝ) (γ K R : ℝ) (n : ℕ) (ω : ℕ → X) :
    driftSupermartingale V f γ K R (n + 1) ω - driftSupermartingale V f γ K R n ω =
      if ∀ j ∈ Finset.Icc 1 n, ω j ∉ driftSublevelSet f R then
        V (ω (n + 2)) - V (ω (n + 1)) + (1 - gammaR γ K R) * f (ω (n + 1)) -
          K * (driftSublevelSet f R).indicator (1 : X → ℝ) (ω (n + 1))
      else 0 := by
  let C := driftSublevelSet f R
  have h_iff : (∀ j ∈ Finset.Icc 1 n, ω j ∉ C) ↔
      ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω :=
    ⟨fun hall ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨j, hj, hjC⟩ := firstReturnTime_le_iff.mp (withTop_le_of_lt_nat_succ hlt)
      exact hall j (Finset.mem_Icc.mpr hj) hjC,
     fun hge j hj hC ↦ not_lt_of_ge hge (lt_of_le_of_lt
      (firstReturnTime_le_iff.mpr ⟨j, Finset.mem_Icc.mp hj, hC⟩)
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)))⟩
  by_cases hall : ∀ j ∈ Finset.Icc 1 n, ω j ∉ C
  · rw [ite_eq_left hall]; obtain ⟨hs1, hs2⟩ := stoppedIdx_eq_of_ge (h_iff.mp hall)
    dsimp only [driftSupermartingale]
    rw [hs1, hs2, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ite_eq_left (h_iff.mp hall),
      ite_eq_left (h_iff.mp hall)]; ring
  · rw [ite_eq_right hall]
    have hnot : ¬ ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω := fun h ↦ hall (h_iff.mpr h)
    dsimp only [driftSupermartingale]
    rw [stoppedIdx_eq_of_le (withTop_le_of_lt_nat_succ (not_le.mp hnot)),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      ite_eq_right hnot, ite_eq_right hnot]; ring

private lemma measurable_stepIncrement {V f : X → ℝ} (hV : Measurable V) (hf : Measurable f)
    (γ K R : ℝ) (n : ℕ) :
    Measurable fun p : (Fin (n + 2) → X) × X ↦
      V p.2 - V (p.1 (Fin.last (n + 1))) + (1 - gammaR γ K R) * f (p.1 (Fin.last (n + 1))) -
        K * (driftSublevelSet f R).indicator (1 : X → ℝ) (p.1 (Fin.last (n + 1))) :=
  let hC := measurableSet_driftSublevelSet hf R
  let hlast := (measurable_pi_apply (Fin.last (n + 1))).comp measurable_fst
  let hV_diff := (hV.comp measurable_snd).sub (hV.comp hlast)
  (hV_diff.add (measurable_const.mul (hf.comp hlast))).sub
    (measurable_const.mul ((measurable_one.indicator hC).comp hlast))

private def prefixAvoidSet (C : Set X) (n : ℕ) : Set (Fin (n + 2) → X) :=
  ⋂ j ∈ Finset.Icc 1 n,
    (fun w : Fin (n + 2) → X ↦ w ⟨min j (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩) ⁻¹' Cᶜ

private def pathAvoidSet (C : Set X) (n : ℕ) : Set (ℕ → X) :=
  ⋂ j ∈ Finset.Icc 1 n, (fun ω : ℕ → X ↦ ω (j : ℕ)) ⁻¹' Cᶜ

private abbrev prefixNextProj (n : ℕ) (ω : ℕ → X) : (Fin (n + 2) → X) × X :=
  ((fun i : Fin (n + 2) ↦ ω i.1), ω (n + 2))

private lemma measurableSet_prefixAvoidSet {C : Set X} (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (prefixAvoidSet C n) :=
  Finset.measurableSet_biInter (Finset.Icc 1 n) fun _ _ ↦ hC.compl.preimage (measurable_pi_apply _)

private lemma measurableSet_pathAvoidSet {C : Set X} (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (pathAvoidSet C n) :=
  Finset.measurableSet_biInter (Finset.Icc 1 n) fun j _ ↦
    hC.compl.preimage (measurable_pi_apply (j : ℕ))

omit [MeasurableSpace X] in
private lemma pathAvoidSet_eq_preimage (C : Set X) (n : ℕ) :
    pathAvoidSet C n = (fun ω : ℕ → X ↦ fun i : Fin (n + 2) ↦ ω i.1) ⁻¹' prefixAvoidSet C n := by
  ext ω; simp only [pathAvoidSet, prefixAvoidSet, Set.mem_iInter, Set.mem_preimage,
    Set.mem_compl_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [min_eq_left (Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2)]; exact h j hj
  · have h1 := h j hj; rwa [min_eq_left (Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2)] at h1

private lemma integral_driftSupermartingale_le (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (x : X) (n : ℕ) :
    Integrable (driftSupermartingale V f γ K R n) (markovChainLaw (Measure.dirac x) P) ∧
    ∫ ω, driftSupermartingale V f γ K R n ω ∂markovChainLaw (Measure.dirac x) P ≤
      ∫ y, V y ∂P x := by
  let μ := markovChainLaw (Measure.dirac x) P
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  induction n with
  | zero =>
    have h0 : driftSupermartingale V f γ K R 0 = fun ω ↦ V (ω 1) := by
      ext ω; simp [driftSupermartingale, stoppedIdx_zero]
    have hmarg : μ.map (fun ω : ℕ → X ↦ ω 1) = P x := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind P.measurable]
    rw [h0]; refine ⟨(integrable_eval_of_driftCondition hdrift x 1 le_rfl).1, ?_⟩
    rw [← integral_map (measurable_pi_apply 1).aemeasurable
      hdrift.measurable_V.aestronglyMeasurable, hmarg]
  | succ n ih =>
    let D : (ℕ → X) → ℝ := fun ω ↦
      driftSupermartingale V f γ K R (n + 1) ω - driftSupermartingale V f γ K R n ω
    let g : (Fin (n + 2) → X) × X → ℝ := fun p ↦ if p.1 ∈ prefixAvoidSet C n then
      V p.2 - V (p.1 (Fin.last (n + 1))) + (1 - gammaR γ K R) * f (p.1 (Fin.last (n + 1))) -
        K * C.indicator (1 : X → ℝ) (p.1 (Fin.last (n + 1))) else 0
    have hproj : Measurable (prefixNextProj (X := X) n) := by fun_prop
    have hD_eq : D = g ∘ prefixNextProj n := by
      ext ω; simp only [D, Function.comp_apply, g, Fin.last]
      have h_mem : (fun i : Fin (n + 2) ↦ ω i.1) ∈ prefixAvoidSet C n ↔
          ∀ j ∈ Finset.Icc 1 n, ω j ∉ C := by
        change ω ∈ (fun ω : ℕ → X ↦ fun i : Fin (n + 2) ↦ ω i.1) ⁻¹' prefixAvoidSet C n ↔ _
        rw [← pathAvoidSet_eq_preimage]; simp [pathAvoidSet]
      by_cases h1 : (fun i : Fin (n + 2) ↦ ω i.1) ∈ prefixAvoidSet C n
      · rw [ite_eq_left h1, driftSupermartingale_diff, ite_eq_left (h_mem.mp h1)]
      · rw [ite_eq_right h1, driftSupermartingale_diff, ite_eq_right fun h ↦ h1 (h_mem.mpr h)]
    have hg_meas : Measurable g := Measurable.ite
      ((measurableSet_prefixAvoidSet hC n).preimage measurable_fst)
      (measurable_stepIncrement hdrift.measurable_V hdrift.measurable_f γ K R n) measurable_const
    have hint_V2 := (integrable_eval_of_driftCondition hdrift x (n + 2) (by omega)).1
    have hint_V1 := (integrable_eval_of_driftCondition hdrift x (n + 1) (by omega)).1
    have hint_f1 := (integrable_eval_of_driftCondition hdrift x (n + 1) (by omega)).2
    have hint_ind1 : Integrable (fun ω : ℕ → X ↦ C.indicator (1 : X → ℝ) (ω (n + 1))) μ :=
      Integrable.of_bound
        ((measurable_one.indicator hC).comp (measurable_pi_apply (n + 1))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (Set.indicator_nonneg (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) _)]
          exact Set.indicator_le_self' (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) _)
    have hint_D : Integrable D μ := by
      have hD_raw : D = (pathAvoidSet C n).indicator (fun ω ↦ V (ω (n + 2)) - V (ω (n + 1)) +
          (1 - gammaR γ K R) * f (ω (n + 1)) - K * C.indicator (1 : X → ℝ) (ω (n + 1))) := by
        ext ω; simp only [D, pathAvoidSet, driftSupermartingale_diff, Set.indicator_apply,
          Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]; rfl
      rw [hD_raw]
      exact (((hint_V2.sub hint_V1).add (hint_f1.const_mul _)).sub
        (hint_ind1.const_mul _)).indicator (measurableSet_pathAvoidSet hC n)
    have hsucc_eq : driftSupermartingale V f γ K R (n + 1) =
        fun ω ↦ driftSupermartingale V f γ K R n ω + D ω := by ext ω; simp [D]
    have hint_succ : Integrable (driftSupermartingale V f γ K R (n + 1)) μ := by
      rw [hsucc_eq]; exact ih.1.add hint_D
    have h_markov : μ.map (prefixNextProj n) =
        (μ.map fun ω (i : Fin (n + 2)) ↦ ω i.1) ⊗ₘ
          P.comap (fun w : Fin (n + 2) → X ↦ w (Fin.last (n + 1))) (measurable_pi_apply _) :=
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) P (n + 1)
    have hg_int : Integrable g (μ.map (prefixNextProj n)) :=
      (integrable_map_measure hg_meas.aestronglyMeasurable hproj.aemeasurable).mpr (hD_eq ▸ hint_D)
    rw [h_markov] at hg_int
    have hD_nonpos : ∫ ω, D ω ∂μ ≤ 0 := by
      rw [hD_eq]; simp only [Function.comp_apply]
      rw [← integral_map hproj.aemeasurable hg_meas.aestronglyMeasurable, h_markov,
        Measure.integral_compProd hg_int]
      refine integral_nonpos fun w ↦ ?_
      by_cases hw : w ∈ prefixAvoidSet C n
      · simp only [g, ite_eq_left hw, Kernel.comap_apply, Pi.zero_apply]
        have hy_V : Integrable V (P (w (Fin.last (n + 1)))) := hdrift.integrable_V _
        rw [integral_sub, integral_add, integral_sub hy_V (integrable_const _),
          integral_const, integral_const, integral_const]
        · simp only [probReal_univ, smul_eq_mul]
          linarith [drift_sublevel_step_of_le (hdrift.drift_le (w (Fin.last (n + 1))))
            (hdrift.f_nonneg _) hdrift.K_pos.le hR_pos]
        all_goals fun_prop (disch := assumption)
      · simp [g, hw]
    refine ⟨hint_succ, ?_⟩; rw [hsucc_eq, integral_add ih.1 hint_D]; linarith [ih.2]

omit [MeasurableSpace X] in
private lemma pathReturnSumUpTo_le_sum (hf : ∀ y, 0 ≤ f y) (C : Set X) (n : ℕ) (ω : ℕ → X) :
    pathReturnSumUpTo C f n ω ≤
      ∑ k ∈ Finset.Icc 1 n, if (k : WithTop ℕ) ≤ firstReturnTime C ω then f (ω k) else 0 := by
  rw [pathReturnSumUpTo_def]; split_ifs with h0
  · exact le_rfl
  · refine Finset.sum_nonneg fun k _ ↦ ?_; split_ifs; exacts [hf _, le_rfl]

private lemma pathReturnSumUpTo_le_driftSupermartingale (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (n : ℕ) (ω : ℕ → X) :
    (1 - gammaR γ K R) * pathReturnSumUpTo (driftSublevelSet f R) f n ω + 1 - K ≤
      driftSupermartingale V f γ K R n ω := by
  let C := driftSublevelSet f R
  dsimp only [driftSupermartingale]
  linarith [hdrift.one_le_V (ω (stoppedIdx C n ω)),
    mul_le_of_le_one_right hdrift.K_pos.le (sum_indicator_return_le_one C n ω),
    mul_le_mul_of_nonneg_left (pathReturnSumUpTo_le_sum hdrift.f_nonneg C n ω)
      (one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR).le]

private lemma integrable_pathReturnSumUpTo_drift (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (x : X) (n : ℕ) :
    Integrable (pathReturnSumUpTo (driftSublevelSet f R) f n)
      (markovChainLaw (Measure.dirac x) P) := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  obtain ⟨hint_W, _⟩ := integral_driftSupermartingale_le hdrift hR_pos x n
  refine (((hint_W.sub (integrable_const 1)).add (integrable_const K)).const_mul
    (1 - gammaR γ K R)⁻¹).mono'
    (measurable_pathReturnSumUpTo hC hdrift.measurable_f n).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  rw [Real.norm_of_nonneg (pathReturnSumUpTo_nonneg hdrift.f_nonneg n ω),
    inv_mul_eq_div, le_div_iff₀' h1gR]
  linarith [pathReturnSumUpTo_le_driftSupermartingale hdrift hR_pos hR n ω]

private lemma integral_pathReturnSumUpTo_le_drift (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (x : X) (n : ℕ) :
    ∫ ω, pathReturnSumUpTo (driftSublevelSet f R) f n ω ∂markovChainLaw (Measure.dirac x) P ≤
      (V x - 1 - (1 - γ) * f x + 2 * K) / (1 - gammaR γ K R) := by
  let C := driftSublevelSet f R
  let μ := markovChainLaw (Measure.dirac x) P
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  obtain ⟨hint_W, hle_W⟩ := integral_driftSupermartingale_le hdrift hR_pos x n
  have hint_S := integrable_pathReturnSumUpTo_drift hdrift hR_pos hR x n
  have h_int_le : (1 - gammaR γ K R) * ∫ ω, pathReturnSumUpTo C f n ω ∂μ + 1 - K ≤
      ∫ ω, driftSupermartingale V f γ K R n ω ∂μ := by
    have h_lhs : (1 - gammaR γ K R) * ∫ ω, pathReturnSumUpTo C f n ω ∂μ + 1 - K =
        ∫ ω, ((1 - gammaR γ K R) * pathReturnSumUpTo C f n ω + 1 - K) ∂μ := by
      rw [integral_sub, integral_add, integral_const_mul, integral_const, integral_const]
      · simp
      all_goals fun_prop (disch := assumption)
    rw [h_lhs]
    exact integral_mono (((hint_S.const_mul _).add (integrable_const _)).sub (integrable_const _))
      hint_W (pathReturnSumUpTo_le_driftSupermartingale hdrift hR_pos hR n)
  exact (le_div_iff₀' h1gR).mpr (by linarith [hle_W, hdrift.drift_le x])

private lemma lintegral_pathReturnSumUpTo_le_drift (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (x : X) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (pathReturnSumUpTo (driftSublevelSet f R) f n ω)
      ∂markovChainLaw (Measure.dirac x) P ≤
      ENNReal.ofReal (max 0 ((V x - 1 - (1 - γ) * f x + 2 * K) / (1 - gammaR γ K R))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_pathReturnSumUpTo_drift hdrift hR_pos hR x n)
    (Eventually.of_forall fun ω ↦ pathReturnSumUpTo_nonneg hdrift.f_nonneg n ω)]
  exact ENNReal.ofReal_le_ofReal
    ((integral_pathReturnSumUpTo_le_drift hdrift hR_pos hR x n).trans (le_max_right _ _))

private lemma ae_eval_zero_mem_of_mem {C : Set X} (hC : MeasurableSet C)
    {x : X} (hx : x ∈ C) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∈ C := by
  rw [ae_iff]
  change (markovChainLaw (Measure.dirac x) P) ((fun ω : ℕ → X ↦ ω 0) ⁻¹' Cᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) hC.compl,
    markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC.compl]; simp [hx]

omit [MeasurableSpace X] in
private lemma summable_of_tsum_ofReal_ne_top {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hne : (∑' k : ℕ, ENNReal.ofReal (u k)) ≠ ⊤) : Summable u := by
  let v : ℕ → ℝ≥0 := fun k ↦ ⟨u k, hu k⟩
  have h_eq : (∑' k : ℕ, (v k : ℝ≥0∞)) ≠ ⊤ := by
    convert hne using 2; ext k; exact ENNReal.ofReal_coe_nnreal.symm
  exact (NNReal.summable_coe (f := v)).mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h_eq)

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, f k = f 0 + ∑' k : ℕ, f (k + 1) := by
  refine le_antisymm ?_ ?_
  · rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    calc ∑ k ∈ s, f k ≤ ∑ k ∈ Finset.range (s.sup id + 1), f k :=
          Finset.sum_le_sum_of_subset (Finset.subset_range_sup_succ s)
      _ = f 0 + ∑ k ∈ Finset.range (s.sup id), f (k + 1) :=
          (Finset.sum_range_succ' _ _).trans (add_comm _ _)
      _ ≤ f 0 + ∑' k : ℕ, f (k + 1) := add_le_add le_rfl (sum_le_tsum _)
  · rw [tsum_eq_iSup_sum (f := fun k ↦ f (k + 1)), ENNReal.add_iSup]; refine iSup_le fun s ↦ ?_
    calc f 0 + ∑ k ∈ s, f (k + 1) ≤ f 0 + ∑ k ∈ Finset.range (s.sup id + 1), f (k + 1) :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.subset_range_sup_succ s))
      _ = ∑ k ∈ Finset.range (s.sup id + 1 + 1), f k :=
          (add_comm _ _).trans (Finset.sum_range_succ' _ _).symm
      _ ≤ ∑' k : ℕ, f k := sum_le_tsum _

private lemma ae_summable_return_of_driftCondition (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P,
      Summable fun k : ℕ ↦
        if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime (driftSublevelSet f R) ω
        then f (ω k) else 0 := by
  let C := driftSublevelSet f R
  let μ := markovChainLaw (Measure.dirac x) P
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  let G : (ℕ → X) → ℝ≥0∞ := fun ω ↦ if ω 0 ∈ C then ∑' k : ℕ,
    if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then ENNReal.ofReal (f (ω k)) else 0 else 0
  have hG_le := le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n ↦ (measurable_pathReturnSumUpTo hC hdrift.measurable_f n).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun ω _ _ hmn ↦
      ENNReal.ofReal_le_ofReal (pathReturnSumUpTo_mono_horizon hdrift.f_nonneg ω hmn))
    (Eventually.of_forall fun ω ↦ tendsto_ofReal_pathReturnSumUpTo_of_nonneg hdrift.f_nonneg ω))
    (lintegral_pathReturnSumUpTo_le_drift hdrift hR_pos hR x)
  have hG_meas : Measurable G := Measurable.ite (hC.preimage (measurable_pi_apply 0))
    (Measurable.tsum fun k ↦ Measurable.ite ((MeasurableSet.const (1 ≤ k)).inter
        (Filtration.le _ k _ ((isStoppingTime_firstReturnTime hC).measurableSet_ge k)))
      ((hdrift.measurable_f.comp (measurable_pi_apply k)).ennreal_ofReal) measurable_const)
    measurable_const
  filter_upwards [ae_lt_top hG_meas (lt_of_le_of_lt hG_le ENNReal.ofReal_lt_top).ne,
    ae_eval_zero_mem_of_mem hC hx] with ω hω h0
  dsimp only [G] at hω; rw [ite_eq_left h0] at hω
  refine summable_of_tsum_ofReal_ne_top
    (fun k ↦ by split_ifs; exacts [hdrift.f_nonneg _, le_rfl]) ?_
  have h_eq_nn : (fun k : ℕ ↦ ENNReal.ofReal
      (if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then f (ω k) else 0)) =
      fun k : ℕ ↦ if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω
        then ENNReal.ofReal (f (ω k)) else 0 := by ext k; split_ifs <;> simp
  rw [h_eq_nn]; exact hω.ne

/-- **Lemma 2 (almost-sure finite return time)**: under `DriftCondition P V f γ K` with
$R > K / (1 - \gamma)$, starting from any $x \in C = \{y : f(y) \le R\}$, the first return time
$\tau_C$ is almost surely finite. -/
theorem ae_firstReturnTime_lt_top_of_driftCondition (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstReturnTime (driftSublevelSet f R) ω < ⊤ := by
  filter_upwards [ae_summable_return_of_driftCondition hdrift hR_pos hR hx] with ω hsumm
  by_contra htop; rw [not_lt, top_le_iff] at htop
  have hge : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤
      if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime (driftSublevelSet f R) ω
      then f (ω k) else 0 :=
    eventually_ge_atTop 1 |>.mono fun k hk ↦ by
      rw [ite_eq_left ⟨hk, htop ▸ le_top⟩]; exact hdrift.one_le_f _
  linarith [ge_of_tendsto hsumm.tendsto_atTop_zero hge]

private lemma integrable_pathReturnSum_f_of_driftCondition (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    Integrable (pathReturnSum (driftSublevelSet f R) f) (markovChainLaw (Measure.dirac x) P) := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h_mct := lintegral_tendsto_of_tendsto_of_monotone
    (μ := markovChainLaw (Measure.dirac x) P)
    (fun n ↦ (measurable_pathReturnSumUpTo hC hdrift.measurable_f n).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun ω _ _ hmn ↦
      ENNReal.ofReal_le_ofReal (pathReturnSumUpTo_mono_horizon hdrift.f_nonneg ω hmn))
    (ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx |>.mono fun ω hτ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pathReturnSumUpTo f hτ))
  refine ⟨(measurable_pathReturnSum hC hdrift.measurable_f).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (pathReturnSum_nonneg hdrift.f_nonneg _)]
  exact lt_of_le_of_lt
    (le_of_tendsto' h_mct (lintegral_pathReturnSumUpTo_le_drift hdrift hR_pos hR x))
    ENNReal.ofReal_lt_top

private lemma integrable_pathReturnSum_of_le_f (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R)
    {ψ : X → ℝ} (hψ : Measurable ψ) (c : ℝ) (hψf : ∀ y, |ψ y| ≤ c * f y) :
    Integrable (pathReturnSum (driftSublevelSet f R) ψ) (markovChainLaw (Measure.dirac x) P) := by
  let C := driftSublevelSet f R
  have hmeas : Measurable (pathReturnSum C ψ) :=
    measurable_pathReturnSum (measurableSet_driftSublevelSet hdrift.measurable_f R) hψ
  refine ((integrable_pathReturnSum_f_of_driftCondition hdrift hR_pos hR hx).const_mul c).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx] with ω hτ
  rw [Real.norm_eq_abs]; exact (abs_pathReturnSum_le_of_lt_top ψ hτ).trans
    ((pathReturnSum_mono_of_lt_top hψf hτ).trans_eq (pathReturnSum_smul C c f ω))

/-- **Lemma 2 (return-kernel upper bound on `f`)**: under `DriftCondition P V f γ K` with
$R > K / (1 - \gamma)$, for every $x \in C = \{y : f(y) \le R\}$,
$$(\mathcal{K}_C f)(x) \le \frac{V(x) - 1 - (1 - \gamma) f(x) + 2K}{1 - \gamma_R}.$$ -/
theorem returnKernelOp_le_of_driftCondition (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    returnKernelOp P (driftSublevelSet f R) f x ≤
      (V x - 1 - (1 - γ) * f x + 2 * K) / (1 - gammaR γ K R) := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h_tendsto := tendsto_integral_of_dominated_convergence (pathReturnSum C f)
    (fun n ↦ (measurable_pathReturnSumUpTo hC hdrift.measurable_f n).aestronglyMeasurable)
    (integrable_pathReturnSum_f_of_driftCondition hdrift hR_pos hR hx)
    (fun n ↦ (ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx).mono fun ω hτ ↦ by
      rw [Real.norm_of_nonneg (pathReturnSumUpTo_nonneg hdrift.f_nonneg n ω)]
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
      rw [pathReturnSum_eq_pathReturnSumUpTo_of_le hm.symm.le (le_max_left m n)]
      exact pathReturnSumUpTo_mono_horizon hdrift.f_nonneg ω (le_max_right m n))
    ((ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx).mono fun ω hτ ↦
      tendsto_pathReturnSumUpTo f hτ)
  rw [returnKernelOp_of_mem P f hx]
  exact le_of_tendsto' h_tendsto (integral_pathReturnSumUpTo_le_drift hdrift hR_pos hR x)

/-- **Lemma 2 (domination by `f` under return kernel)**: for every measurable $\varphi$ with
$|\varphi| \le f$ and every $x \in X$,
$|(\mathcal{K}_C \varphi)(x)| \le (\mathcal{K}_C |\varphi|)(x) \le (\mathcal{K}_C f)(x)$. -/
theorem returnKernelOp_abs_le_of_driftCondition (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {φ : X → ℝ} (hφ : Measurable φ)
    (hφf : ∀ y, |φ y| ≤ f y) (x : X) :
    |returnKernelOp P (driftSublevelSet f R) φ x| ≤
      returnKernelOp P (driftSublevelSet f R) (fun y ↦ |φ y|) x ∧
    returnKernelOp P (driftSublevelSet f R) (fun y ↦ |φ y|) x ≤
      returnKernelOp P (driftSublevelSet f R) f x := by
  let C := driftSublevelSet f R
  by_cases hx : x ∈ C
  · rw [returnKernelOp_of_mem P φ hx, returnKernelOp_of_mem P (fun y ↦ |φ y|) hx,
      returnKernelOp_of_mem P f hx]
    have hint_f := integrable_pathReturnSum_f_of_driftCondition hdrift hR_pos hR hx
    have hint_φ := integrable_pathReturnSum_of_le_f hdrift hR_pos hR hx hφ 1
      (fun y ↦ by simpa using hφf y)
    have hint_abs := integrable_pathReturnSum_of_le_f hdrift hR_pos hR hx hφ.norm 1
      (fun y ↦ by simpa using hφf y)
    refine ⟨abs_integral_le_integral_abs.trans (integral_mono_ae hint_φ.norm hint_abs ?_),
      integral_mono_ae hint_abs hint_f ?_⟩
    · filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx] with ω hτ
      exact abs_pathReturnSum_le_of_lt_top φ hτ
    · filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx] with ω hτ
      exact pathReturnSum_mono_of_lt_top hφf hτ
  · simp [C, hx]

/-- **Lemma 2 (uniform bias-constant bound)**: when $C$ is nonempty and $V$ is bounded above on $C$,
$|(\mathcal{K}_C \varphi)(x)| \le A_R / (1 - \gamma_R)$ for all $x \in X$ and measurable
$|\varphi| \le f$. -/
theorem returnKernelOp_le_driftBiasConst (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (hne : (driftSublevelSet f R).Nonempty)
    (hbdd : BddAbove ((fun y ↦ V y + (γ - 1) * f y) '' driftSublevelSet f R))
    {φ : X → ℝ} (hφ : Measurable φ) (hφf : ∀ y, |φ y| ≤ f y) (x : X) :
    |returnKernelOp P (driftSublevelSet f R) φ x| ≤
      driftBiasConst V f γ K R / (1 - gammaR γ K R) := by
  let C := driftSublevelSet f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  have h_in : ∀ y ∈ C, returnKernelOp P C f y ≤ driftBiasConst V f γ K R / (1 - gammaR γ K R) :=
    fun y hy ↦ (returnKernelOp_le_of_driftCondition hdrift hR_pos hR hy).trans
      (div_le_div_of_nonneg_right (by linarith [le_driftBiasConst_of_mem (K := K) hbdd hy]) h1gR.le)
  obtain ⟨h1, h2⟩ := returnKernelOp_abs_le_of_driftCondition hdrift hR_pos hR hφ hφf x
  by_cases hx : x ∈ C
  · exact (h1.trans h2).trans (h_in x hx)
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [returnKernelOp_of_notMem P φ hx, abs_zero]
    exact (returnKernelOp_nonneg P C hdrift.f_nonneg x₀).trans (h_in x₀ hx₀)

/-! ### 3. Invariant-measure return representation under additive drift (Theorem 2) -/

private def visitBeforeReturn (C : Set X) (x : X) (k : ℕ) : Measure X :=
  ((markovChainLaw (Measure.dirac x) P).restrict
    {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω}).map (fun ω ↦ ω k)

private lemma visitBeforeReturn_apply (C : Set X) (x : X) (k : ℕ) {B : Set X}
    (hB : MeasurableSet B) :
    visitBeforeReturn (P := P) C x k B = markovChainLaw (Measure.dirac x) P
      ({ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω} ∩ (fun ω ↦ ω k) ⁻¹' B) := by
  rw [visitBeforeReturn, Measure.map_apply (measurable_pi_apply k) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply k)), Set.inter_comm]

private lemma measurable_visitBeforeReturn {C : Set X} (hC : MeasurableSet C) (k : ℕ)
    {B : Set X} (hB : MeasurableSet B) :
    Measurable fun x : X ↦ visitBeforeReturn (P := P) C x k B := by
  let S := {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω} ∩ (fun ω ↦ ω k) ⁻¹' B
  have hS : MeasurableSet S :=
    ((measurable_firstReturnTime hC) measurableSet_Ici).inter (hB.preimage (measurable_pi_apply k))
  have h_eq :
      (fun x : X ↦ visitBeforeReturn (P := P) C x k B) = fun x ↦ P.markovChainKernel x S := by
    ext x; rw [visitBeforeReturn_apply C x k hB, Kernel.markovChainKernel_apply]
  rw [h_eq]; exact P.markovChainKernel.measurable_coe hS

private def visitBeforeReturnKernel {C : Set X} (hC : MeasurableSet C) (k : ℕ) : Kernel X X where
  toFun x := visitBeforeReturn (P := P) C x k
  measurable' :=
    Measure.measurable_of_measurable_coe _ fun _ hB ↦ measurable_visitBeforeReturn hC k hB

private lemma visitBeforeReturnKernel_apply {C : Set X} (hC : MeasurableSet C) (k : ℕ) (x : X) :
    visitBeforeReturnKernel (P := P) hC k x = visitBeforeReturn (P := P) C x k := rfl

private lemma visitBeforeReturn_one (C : Set X) (x : X) :
    visitBeforeReturn (P := P) C x 1 = P x := by
  have huniv : {ω : ℕ → X | ((1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω} = Set.univ := by
    ext ω; simp [one_le_firstReturnTime C ω]
  rw [visitBeforeReturn, huniv, Measure.restrict_univ, Measure.markovChainLaw_map_eval,
    pow_one, Measure.dirac_bind P.measurable]

omit [MeasurableSpace X] in
private lemma setOf_succ_le_firstReturnTime_eq {C : Set X} {k : ℕ} (hk : 1 ≤ k) :
    {ω : ℕ → X | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω} =
      {ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω} ∩ (fun ω ↦ ω k) ⁻¹' Cᶜ := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
  refine ⟨fun hge ↦ ⟨le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hge, fun hkC ↦
    not_lt_of_ge hge (lt_of_le_of_lt (firstReturnTime_le_iff.mpr ⟨k, ⟨hk, le_rfl⟩, hkC⟩)
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)))⟩, ?_⟩
  rintro ⟨hk_le, hkC⟩; by_contra hlt; push Not at hlt
  have hle : firstReturnTime C ω ≤ (k : WithTop ℕ) := withTop_le_of_lt_nat_succ hlt
  have heq : firstReturnTime C ω = (k : WithTop ℕ) := le_antisymm hle hk_le
  obtain ⟨j, hj, hjC⟩ := firstReturnTime_le_iff.mp hle
  have hjk : j = k := by
    have hle_j : firstReturnTime C ω ≤ (j : WithTop ℕ) :=
      firstReturnTime_le_iff.mpr ⟨j, ⟨hj.1, le_rfl⟩, hjC⟩
    rw [heq] at hle_j; exact le_antisymm hj.2 (WithTop.coe_le_coe.mp hle_j)
  exact hkC (hjk ▸ hjC)

private lemma visitBeforeReturn_succ {C : Set X} (hC : MeasurableSet C) (x : X)
    {k : ℕ} (hk : 1 ≤ k) {B : Set X} (hB : MeasurableSet B) :
    visitBeforeReturn (P := P) C x (k + 1) B =
      ∫⁻ y in Cᶜ, P y B ∂visitBeforeReturn (P := P) C x k := by
  rw [visitBeforeReturn_apply C x (k + 1) hB, setOf_succ_le_firstReturnTime_eq hk]
  have hH_meas : MeasurableSet[Filtration.piLE k]
      ({ω : ℕ → X | (k : WithTop ℕ) ≤ firstReturnTime C ω} ∩ (fun ω ↦ ω k) ⁻¹' Cᶜ) :=
    ((isStoppingTime_firstReturnTime hC).measurableSet_ge k).inter
      ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k) hC.compl)
  rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) P k hH_meas hB,
    visitBeforeReturn,
    setLIntegral_map hC.compl (Kernel.measurable_coe P hB) (measurable_pi_apply k),
    Measure.restrict_restrict ((measurable_pi_apply k) hC.compl), Set.inter_comm]

private def occMeasure {C : Set X} (hC : MeasurableSet C) (π : Measure X) : Measure X :=
  Measure.sum fun k : ℕ ↦ (visitBeforeReturnKernel (P := P) hC (k + 1)) ∘ₘ (π.restrict C)

private lemma occMeasure_apply {C : Set X} (hC : MeasurableSet C) (π : Measure X)
    {B : Set X} (hB : MeasurableSet B) :
    occMeasure (P := P) hC π B =
      ∑' k : ℕ, ∫⁻ x in C, visitBeforeReturn (P := P) C x (k + 1) B ∂π := by
  rw [occMeasure, Measure.sum_apply _ hB]
  congr 1; ext k; rw [Measure.bind_apply hB (Kernel.aemeasurable _)]; rfl

private lemma occMeasure_partial_le_pi {C : Set X} (hC : MeasurableSet C)
    {π : Measure X} (hinv : P.Invariant π) (n : ℕ) :
    ∀ {B : Set X}, MeasurableSet B →
      ∑ k ∈ Finset.range n, ∫⁻ x in C, visitBeforeReturn (P := P) C x (k + 1) B ∂π ≤ π B := by
  induction n with
  | zero => intro B _; simp
  | succ n ih =>
    intro B hB
    let σ : Measure X := Measure.sum fun i : Fin n ↦
      (visitBeforeReturnKernel (P := P) hC (i.1 + 1)) ∘ₘ (π.restrict C)
    have hσ_apply : ∀ {A : Set X}, MeasurableSet A →
        σ A = ∑ k ∈ Finset.range n, ∫⁻ x in C, visitBeforeReturn (P := P) C x (k + 1) A ∂π := by
      intro A hA; rw [Measure.sum_apply _ hA, tsum_fintype, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hk), Measure.bind_apply hA (Kernel.aemeasurable _)]; rfl
    have hσ_le : σ ≤ π := Measure.le_iff.mpr fun _ hA ↦ (hσ_apply hA).le.trans (ih hA)
    rw [Finset.sum_range_succ']
    have h_step : ∀ k ∈ Finset.range n, ∫⁻ x in C, visitBeforeReturn (P := P) C x (k + 2) B ∂π =
        ∫⁻ x in C, (∫⁻ y in Cᶜ, P y B ∂visitBeforeReturn (P := P) C x (k + 1)) ∂π := fun k _ ↦
      setLIntegral_congr_fun hC fun x _ ↦ visitBeforeReturn_succ hC x (Nat.le_add_left 1 k) hB
    have h_sigma_int : ∑ k ∈ Finset.range n,
        ∫⁻ x in C, (∫⁻ y in Cᶜ, P y B ∂visitBeforeReturn (P := P) C x (k + 1)) ∂π =
        ∫⁻ y in Cᶜ, P y B ∂σ := by
      rw [← lintegral_indicator hC.compl, lintegral_sum_measure, tsum_fintype,
        Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [dite_eq_left (Finset.mem_range.mp hk), Measure.lintegral_bind (Kernel.aemeasurable _)
        ((Kernel.measurable_coe P hB).indicator hC.compl).aemeasurable]
      simp_rw [visitBeforeReturnKernel_apply, lintegral_indicator hC.compl]
    simp_rw [Nat.zero_add, visitBeforeReturn_one]; rw [Finset.sum_congr rfl h_step, h_sigma_int]
    calc ∫⁻ y in Cᶜ, P y B ∂σ + ∫⁻ x in C, P x B ∂π
        ≤ ∫⁻ y in Cᶜ, P y B ∂π + ∫⁻ x in C, P x B ∂π :=
          add_le_add (lintegral_mono' (Measure.restrict_mono Set.Subset.rfl hσ_le) le_rfl) le_rfl
      _ = ∫⁻ x, P x B ∂π := by rw [add_comm, lintegral_add_compl (fun x ↦ P x B) hC]
      _ = (π.bind P) B := (Measure.bind_apply hB P.aemeasurable).symm
      _ = π B := by rw [hinv.def]

private lemma occMeasure_le_pi {C : Set X} (hC : MeasurableSet C)
    {π : Measure X} (hinv : P.Invariant π) :
    occMeasure (P := P) hC π ≤ π := Measure.le_iff.mpr fun _ hB ↦ by
  rw [occMeasure_apply hC π hB, tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (Finset.sum_le_sum_of_subset
    (Finset.subset_range_sup_succ s)).trans (occMeasure_partial_le_pi hC hinv _ hB)

private lemma occMeasure_apply_eq_lintegral_returnKernelOp (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (π : Measure X) {B : Set X} (hB : MeasurableSet B) :
    occMeasure (P := P) (measurableSet_driftSublevelSet hdrift.measurable_f R) π B =
      ∫⁻ x in driftSublevelSet f R,
        ENNReal.ofReal (returnKernelOp P (driftSublevelSet f R) (B.indicator 1) x) ∂π := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  rw [occMeasure_apply hC π hB]
  have h_pt : ∀ x ∈ C, ENNReal.ofReal (returnKernelOp P C (B.indicator 1) x) =
      ∑' k : ℕ, visitBeforeReturn (P := P) C x (k + 1) B := fun x hx ↦ by
    let μ := markovChainLaw (Measure.dirac x) P
    have hint_ind := integrable_pathReturnSum_of_le_f hdrift hR_pos hR hx
      (measurable_one.indicator hB) 1 fun y ↦ by
        have h0 : 0 ≤ B.indicator (1 : X → ℝ) y :=
          Set.indicator_nonneg (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) y
        have h1 : B.indicator (1 : X → ℝ) y ≤ 1 :=
          Set.indicator_le_self' (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) y
        have hf := hdrift.one_le_f y; rw [one_mul, abs_le]; constructor <;> linarith
    rw [returnKernelOp_of_mem P (B.indicator 1) hx, ofReal_integral_eq_lintegral_ofReal hint_ind
      (Eventually.of_forall fun ω ↦ pathReturnSum_nonneg
        (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ω)]
    have h_ae_eq : (fun ω ↦ ENNReal.ofReal (pathReturnSum C (B.indicator 1) ω)) =ᵐ[μ]
        fun ω ↦ ∑' k : ℕ, ({ω : ℕ → X | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω} ∩
          (fun ω ↦ ω (k + 1)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx,
        ae_eval_zero_mem_of_mem hC hx] with ω hτ h0
      have h_lim1 := tendsto_ofReal_pathReturnSumUpTo_of_nonneg (C := C) (φ := B.indicator 1)
        (fun y ↦ Set.indicator_nonneg (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) y) ω
      rw [ite_eq_left h0] at h_lim1
      have h_lim2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pathReturnSumUpTo (B.indicator 1) hτ)
      rw [tendsto_nhds_unique h_lim2 h_lim1, ennreal_tsum_eq_zero_add]
      have h0_term : (if 1 ≤ (0 : ℕ) ∧ ((0 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω then
          ENNReal.ofReal (B.indicator (1 : X → ℝ) (ω 0)) else 0) = 0 := by simp
      rw [h0_term, zero_add]; congr 1; ext k
      by_cases hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω <;>
        by_cases hkB : ω (k + 1) ∈ B <;> simp [hkB, Set.indicator]
    have hS : ∀ k : ℕ, MeasurableSet
        ({ω : ℕ → X | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω} ∩
          (fun ω ↦ ω (k + 1)) ⁻¹' B) := fun k ↦
      ((measurable_firstReturnTime hC) measurableSet_Ici).inter
        (hB.preimage (measurable_pi_apply (k + 1)))
    rw [lintegral_congr_ae h_ae_eq,
      lintegral_tsum fun k ↦ (measurable_const.indicator (hS k)).aemeasurable]
    congr 1; ext k
    rw [lintegral_indicator (hS k), setLIntegral_one, visitBeforeReturn_apply C x (k + 1) hB]
  rw [setLIntegral_congr_fun hC h_pt,
    ← lintegral_tsum fun k ↦ (measurable_visitBeforeReturn hC (k + 1) hB).aemeasurable]

private lemma occMeasure_inter_C_eq (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π)
    {B : Set X} (hB : MeasurableSet B) :
    occMeasure (P := P) (measurableSet_driftSublevelSet hdrift.measurable_f R) π
      (B ∩ driftSublevelSet f R) = π (B ∩ driftSublevelSet f R) := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  let ν := occMeasure (P := P) hC π
  have hν_le : ν ≤ π := occMeasure_le_pi hC hinv
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le π hν_le
  have hν_C : ν C = π C := by
    rw [occMeasure_apply_eq_lintegral_returnKernelOp hdrift hR_pos hR π hC]
    have h_one : ∀ x ∈ C, ENNReal.ofReal (returnKernelOp P C (C.indicator 1) x) = 1 := fun x hx ↦ by
      rw [returnKernelOp_of_mem P (C.indicator 1) hx]
      have h_ae_one : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P,
          pathReturnSum C (C.indicator 1) ω = 1 := by
        filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx,
          ae_eval_zero_mem_of_mem hC hx] with ω hτ h0
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
        rw [pathReturnSum_of_firstReturnTime_eq_coe hm.symm, ite_eq_left h0]
        have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ one_le_firstReturnTime C ω)
        have h_at : ∀ k ∈ Finset.Icc 1 m, ω k ∈ C ↔ k = m := fun k hk ↦
          ⟨fun hkC ↦ le_antisymm (Finset.mem_Icc.mp hk).2 (WithTop.coe_le_coe.mp
            (hm.symm ▸ firstReturnTime_le_iff.mpr ⟨k, ⟨(Finset.mem_Icc.mp hk).1, le_rfl⟩, hkC⟩)),
           fun hkm ↦ by
             obtain ⟨j, hj, hjC⟩ := firstReturnTime_le_iff.mp hm.symm.le
             have hjm : j = m := le_antisymm hj.2 (WithTop.coe_le_coe.mp
               (hm.symm ▸ firstReturnTime_le_iff.mpr ⟨j, ⟨hj.1, le_rfl⟩, hjC⟩))
             exact hkm ▸ hjm ▸ hjC⟩
        rw [Finset.sum_eq_single m]
        · simp [(h_at m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)).mpr rfl]
        · intro k hk hkm; simp [mt (h_at k hk).mp hkm]
        · intro hm_not; exact absurd (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩) hm_not
      rw [integral_congr_ae h_ae_one]; simp
    rw [setLIntegral_congr_fun hC h_one, setLIntegral_one]
  have hsum_ν : ν (B ∩ C) + ν (C \ B) = π (B ∩ C) + π (C \ B) := by
    rw [Set.inter_comm B C, measure_inter_add_sdiff C hB, hν_C, measure_inter_add_sdiff C hB]
  refine le_antisymm (hν_le (B ∩ C)) ?_; by_contra hlt; push Not at hlt
  exact (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top ν _) hlt (hν_le (C \ B))).ne hsum_ν

private lemma occMeasure_eq_pi (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = π) :
    occMeasure (P := P) (measurableSet_driftSublevelSet hdrift.measurable_f R) π = π := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  let ν := occMeasure (P := P) hC π
  have hν_le : ν ≤ π := occMeasure_le_pi hC hinv
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le π hν_le
  have hν_C : ν C = π C := by simpa [C] using occMeasure_inter_C_eq hdrift hR_pos hR hinv hC
  have hν_inv : P.Invariant ν := by
    ext B hB; rw [Measure.bind_apply hB P.aemeasurable]
    have h_part1 : ∫⁻ y in C, P y B ∂ν = ∫⁻ y in C, P y B ∂π := by
      have h_eq_res : ν.restrict C = π.restrict C := by
        ext A hA; simp only [Measure.restrict_apply hA]
        exact occMeasure_inter_C_eq hdrift hR_pos hR hinv hA
      rw [h_eq_res]
    have h_part2 : ∫⁻ y in Cᶜ, P y B ∂ν =
        ∑' k : ℕ, ∫⁻ x in C, visitBeforeReturn (P := P) C x (k + 2) B ∂π := by
      dsimp only [ν, occMeasure]
      rw [← lintegral_indicator hC.compl, lintegral_sum_measure]; congr 1; ext k
      rw [Measure.lintegral_bind (Kernel.aemeasurable _)
        ((Kernel.measurable_coe P hB).indicator hC.compl).aemeasurable]
      refine setLIntegral_congr_fun hC fun x _ ↦ ?_
      rw [visitBeforeReturnKernel_apply, lintegral_indicator hC.compl,
        visitBeforeReturn_succ hC x (Nat.le_add_left 1 k) hB]
    rw [← lintegral_add_compl (fun y ↦ P y B) hC, h_part1, h_part2, occMeasure_apply hC π hB]
    symm; rw [ennreal_tsum_eq_zero_add]; congr 1
    exact setLIntegral_congr_fun hC fun x _ ↦ (visitBeforeReturn_one (P := P) C x).symm ▸ rfl
  have hπ_C_pos : 0 < π C := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have h_ae_gt : ∀ᵐ x ∂π, R ≤ f x := by
      rw [ae_iff]; exact measure_mono_null (fun x hx ↦ le_of_lt (not_le.mp hx)) h0
    have hR_le : R ≤ ∫ x, f x ∂π := (show R = ∫ _, R ∂π by simp).trans_le
      (integral_mono_ae (integrable_const R) (integrable_of_driftCondition hdrift hinv) h_ae_gt)
    linarith [integral_le_of_driftCondition hdrift hinv]
  have hν_univ_pos : 0 < ν Set.univ :=
    lt_of_lt_of_le (hν_C ▸ hπ_C_pos) (measure_mono (Set.subset_univ C))
  let ν_norm : Measure X := (ν Set.univ)⁻¹ • ν
  have hν_norm_prob : IsProbabilityMeasure ν_norm := ⟨by
    simp only [ν_norm, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hν_univ_pos.ne' (measure_ne_top ν Set.univ)⟩
  have hν_norm_inv : P.Invariant ν_norm := by
    ext B hB; rw [Measure.bind_apply hB P.aemeasurable, lintegral_smul_measure, smul_apply,
      ← Measure.bind_apply hB P.aemeasurable, hν_inv.def]
  have h_eq_norm : ν_norm = π := huniq ν_norm hν_norm_prob hν_norm_inv
  have h_C_eq : (ν Set.univ)⁻¹ * π C = 1 * π C := by
    simpa [ν_norm, smul_apply, smul_eq_mul, hν_C] using congrArg (fun m : Measure X ↦ m C) h_eq_norm
  have h_inv_one : (ν Set.univ)⁻¹ = 1 := by
    have hmul' := congrArg (· * (π C)⁻¹) h_C_eq
    simpa [mul_assoc, ENNReal.mul_inv_cancel hπ_C_pos.ne' (measure_ne_top π C)] using hmul'
  simpa [ν_norm, ENNReal.inv_eq_one.mp h_inv_one] using h_eq_norm

private lemma integrable_returnKernelOp_f_of_integrableOn (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {π : Measure X} [IsProbabilityMeasure π] (hV_int : IntegrableOn V (driftSublevelSet f R) π) :
    Integrable (returnKernelOp P (driftSublevelSet f R) f) π := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  have h_on_C : IntegrableOn (returnKernelOp P C f) C π := by
    refine ((hV_int.add (integrable_const (2 * K)).integrableOn).const_mul
      (1 - gammaR γ K R)⁻¹).mono'
      (measurable_returnKernelOp P hC hdrift.measurable_f).aestronglyMeasurable
      (ae_restrict_of_forall_mem hC fun x hx ↦ ?_)
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [Real.norm_of_nonneg (returnKernelOp_nonneg P C hdrift.f_nonneg x), inv_mul_eq_div,
      le_div_iff₀' h1gR]
    have h2 := (le_div_iff₀' h1gR).mp (returnKernelOp_le_of_driftCondition hdrift hR_pos hR hx)
    linarith [mul_nonneg hdrift.one_sub_gamma_pos.le (hdrift.f_nonneg x), hdrift.V_nonneg x]
  rw [← integrableOn_univ, ← Set.union_compl_self C]
  exact h_on_C.union ((integrable_zero _ _ _).congr
    (ae_restrict_of_forall_mem hC.compl fun x hx ↦ (returnKernelOp_of_notMem P f hx).symm))

private lemma abs_returnKernelOp_le_mul (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {g : X → ℝ} (hg : Measurable g)
    {c : ℝ} (hc : 0 ≤ c) (hgf : ∀ y, |g y| ≤ c * f y) (x : X) :
    |returnKernelOp P (driftSublevelSet f R) g x| ≤
      c * returnKernelOp P (driftSublevelSet f R) f x := by
  let C := driftSublevelSet f R
  by_cases hc_pos : 0 < c
  · have h_bnd : ∀ y, |c⁻¹ * g y| ≤ f y := fun y ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_eq_div, div_le_iff₀ hc_pos, mul_comm]
      exact hgf y
    obtain ⟨h1, h2⟩ := returnKernelOp_abs_le_of_driftCondition hdrift hR_pos hR
      (measurable_const.mul hg) h_bnd x
    have h1' : |returnKernelOp P C (fun y ↦ c⁻¹ * g y) x| ≤
        returnKernelOp P C (fun y ↦ |c⁻¹ * g y|) x := h1
    rw [returnKernelOp_smul P C c⁻¹ g x, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)] at h1'
    have h12 := h1'.trans h2; rwa [inv_mul_eq_div, div_le_iff₀ hc_pos, mul_comm] at h12
  · have hc0 : c = 0 := le_antisymm (le_of_not_gt hc_pos) hc
    have hg0 : g = fun y ↦ (0 : ℝ) * f y := by ext y; simpa [hc0] using hgf y
    rw [hc0, zero_mul, hg0, returnKernelOp_smul, zero_mul, abs_zero]

private lemma integrable_returnKernelOp_simpleFunc (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {π : Measure X}
    (hint_Kf : Integrable (returnKernelOp P (driftSublevelSet f R) f) π)
    (s : SimpleFunc X ℝ) : Integrable (returnKernelOp P (driftSublevelSet f R) s) π := by
  obtain ⟨M, hM⟩ := s.exists_forall_norm_le
  refine (hint_Kf.const_mul (max M 0)).mono'
    (measurable_returnKernelOp P
      (measurableSet_driftSublevelSet hdrift.measurable_f R) s.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_returnKernelOp_le_mul hdrift hR_pos hR s.measurable (le_max_right M 0) (fun y ↦ by
    have h1 : |s y| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM y).trans (le_max_left _ _)
    nlinarith [hdrift.one_le_f y, le_max_right M 0]) x

/-- **Theorem 2 (invariant-measure return representation under additive drift)**: if $P$ has a
unique invariant probability measure $\pi$, satisfies `DriftCondition P V f γ K` with
$R > K / (1 - \gamma)$, and $\int_C V \, \mathrm{d}\pi < \infty$, then for every measurable
$\varphi : X \to \mathbb{R}$ with $|\varphi| \le f$, both $\varphi$ and $\mathcal{K}_C \varphi$ are
$\pi$-integrable and
$\int \mathcal{K}_C \varphi \, \mathrm{d}\pi = \int \varphi \, \mathrm{d}\pi$. -/
theorem integral_returnKernelOp_eq (hdrift : DriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = π)
    (hV_int : IntegrableOn V (driftSublevelSet f R) π)
    {φ : X → ℝ} (hφ : Measurable φ) (hφf : ∀ x, |φ x| ≤ f x) :
    Integrable φ π ∧ Integrable (returnKernelOp P (driftSublevelSet f R) φ) π ∧
    ∫ x, returnKernelOp P (driftSublevelSet f R) φ x ∂π = ∫ x, φ x ∂π := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have hint_f : Integrable f π := integrable_of_driftCondition hdrift hinv
  have hint_Kf : Integrable (returnKernelOp P C f) π :=
    integrable_returnKernelOp_f_of_integrableOn hdrift hR_pos hR hV_int
  have hint_φ : Integrable φ π := hint_f.mono' hφ.aestronglyMeasurable (Eventually.of_forall hφf)
  have hint_Kφ : Integrable (returnKernelOp P C φ) π :=
    hint_Kf.mono' (measurable_returnKernelOp P hC hφ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦
        have h := returnKernelOp_abs_le_of_driftCondition hdrift hR_pos hR hφ hφf x; h.1.trans h.2)
  have h_occ := occMeasure_eq_pi hdrift hR_pos hR hinv huniq
  have h_ind_eq : ∀ {B : Set X}, MeasurableSet B →
      ∫ x, returnKernelOp P C (B.indicator 1) x ∂π = ∫ x, B.indicator 1 x ∂π := fun {B} hB ↦ by
    have h_set_eq : ∫ x, returnKernelOp P C (B.indicator 1) x ∂π =
        ∫ x in C, returnKernelOp P C (B.indicator 1) x ∂π :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
        returnKernelOp_of_notMem P (B.indicator 1) hx).symm
    have h_ind_fn : B.indicator (1 : X → ℝ) = B.indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [h_set_eq, h_ind_fn, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (returnKernelOp_nonneg P C
          (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
        (measurable_returnKernelOp P hC (measurable_one.indicator hB)).aestronglyMeasurable,
      ← h_ind_fn, ← occMeasure_apply_eq_lintegral_returnKernelOp hdrift hR_pos hR π hB, h_occ,
      integral_indicator_one hB]; rfl
  have h_sf_eq : ∀ s : SimpleFunc X ℝ, ∫ x, returnKernelOp P C s x ∂π = ∫ x, s x ∂π := by
    intro s; refine SimpleFunc.induction (motive := fun s ↦
      ∫ x, returnKernelOp P C s x ∂π = ∫ x, s x ∂π) ?_ ?_ s
    · intro c B hB
      have h_pw : (⇑(SimpleFunc.piecewise B hB (SimpleFunc.const X c) (SimpleFunc.const X 0))) =
          fun y ↦ c * (B.indicator (1 : X → ℝ) y) := by ext y; simp [Set.indicator]
      simp_rw [h_pw, returnKernelOp_smul]
      rw [integral_const_mul, h_ind_eq hB, ← integral_const_mul]
    · intro s₁ s₂ _ ih₁ ih₂
      have h_add_op : returnKernelOp P C ⇑(s₁ + s₂) =
          fun x ↦ returnKernelOp P C s₁ x + returnKernelOp P C s₂ x := by
        ext x; by_cases hx : x ∈ C
        · have hint_s : ∀ u : SimpleFunc X ℝ,
              Integrable (pathReturnSum C u) (markovChainLaw (Measure.dirac x) P) := fun u ↦ by
            obtain ⟨M, hM⟩ := u.exists_forall_norm_le
            exact integrable_pathReturnSum_of_le_f hdrift hR_pos hR hx u.measurable
              (max M 0) fun y ↦ by
                have h1 : |u y| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM y).trans (le_max_left _ _)
                nlinarith [hdrift.one_le_f y, le_max_right M 0]
          simp only [returnKernelOp_of_mem _ _ hx, FunLike.coe_add]
          rw [← integral_add (hint_s s₁) (hint_s s₂)]; refine integral_congr_ae ?_
          filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx] with ω hτ
          exact pathReturnSum_add_of_lt_top s₁ s₂ hτ
        · simp [C, hx]
      rw [h_add_op, integral_add (integrable_returnKernelOp_simpleFunc hdrift hR_pos hR hint_Kf s₁)
          (integrable_returnKernelOp_simpleFunc hdrift hR_pos hR hint_Kf s₂),
        ih₁, ih₂, FunLike.coe_add,
        show ∫ x, (⇑s₁ + ⇑s₂) x ∂π = ∫ x, (s₁ x + s₂ x) ∂π from rfl,
        integral_add s₁.integrable_of_isFiniteMeasure s₂.integrable_of_isFiniteMeasure]
  let φn : ℕ → SimpleFunc X ℝ := fun n ↦ SimpleFunc.approxOn φ hφ Set.univ 0 (Set.mem_univ 0) n
  have hφn_tendsto : ∀ x, Tendsto (fun n ↦ φn n x) atTop (𝓝 (φ x)) := fun x ↦
    SimpleFunc.tendsto_approxOn hφ (Set.mem_univ 0) (by simp)
  have hφn_bound : ∀ n x, |φn n x| ≤ 2 * f x := fun n x ↦ by
    have hed := SimpleFunc.edist_approxOn_y0_le hφ (Set.mem_univ 0) x n
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hed
    have hd := (ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg dist_nonneg)).mp hed
    simp only [Real.dist_eq, zero_sub, abs_neg] at hd; linarith [hφf x]
  have hKφn_tendsto : ∀ x, Tendsto (fun n ↦ returnKernelOp P C (φn n) x) atTop
      (𝓝 (returnKernelOp P C φ x)) := fun x ↦ by
    by_cases hx : x ∈ C
    · simp only [returnKernelOp_of_mem _ _ hx]
      have hint_2f : Integrable (pathReturnSum C (fun y ↦ 2 * f y))
          (markovChainLaw (Measure.dirac x) P) := by
        rw [show pathReturnSum C (fun y ↦ 2 * f y) = fun ω ↦ 2 * pathReturnSum C f ω from
          funext (pathReturnSum_smul C 2 f)]
        exact (integrable_pathReturnSum_f_of_driftCondition hdrift hR_pos hR hx).const_mul 2
      refine tendsto_integral_of_dominated_convergence (pathReturnSum C (fun y ↦ 2 * f y))
        (fun n ↦ (measurable_pathReturnSum hC (φn n).measurable).aestronglyMeasurable)
        hint_2f (fun n ↦ ?_) ?_
      · filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx] with ω hτ
        rw [Real.norm_eq_abs]; exact (abs_pathReturnSum_le_of_lt_top (φn n) hτ).trans
          (pathReturnSum_mono_of_lt_top (hφn_bound n) hτ)
      · filter_upwards [ae_firstReturnTime_lt_top_of_driftCondition hdrift hR_pos hR hx,
          ae_eval_zero_mem_of_mem hC hx] with ω hτ h0
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
        have h_term : ∀ ψ : X → ℝ, pathReturnSum C ψ ω = ∑ k ∈ Finset.Icc 1 m, ψ (ω k) := fun ψ ↦ by
          rw [pathReturnSum_of_firstReturnTime_eq_coe hm.symm, ite_eq_left h0]
        simp_rw [h_term]
        refine Finset.induction_on (Finset.Icc 1 m) (by simp) fun a s ha ih ↦ ?_
        simp only [Finset.sum_insert ha]; exact (hφn_tendsto (ω a)).add ih
    · simp [C, hx]
  have h_lim_lhs := tendsto_integral_of_dominated_convergence (fun x ↦ 2 * returnKernelOp P C f x)
    (fun n ↦ (measurable_returnKernelOp P hC (φn n).measurable).aestronglyMeasurable)
    (hint_Kf.const_mul 2) (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_returnKernelOp_le_mul hdrift hR_pos hR
        (φn n).measurable zero_le_two (hφn_bound n) x)
    (Eventually.of_forall hKφn_tendsto)
  have h_lim_rhs := tendsto_integral_of_dominated_convergence (fun x ↦ 2 * f x)
    (fun n ↦ (φn n).measurable.aestronglyMeasurable) (hint_f.const_mul 2)
    (fun n ↦ Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφn_bound n x)
    (Eventually.of_forall hφn_tendsto)
  exact ⟨hint_φ, hint_Kφ, tendsto_nhds_unique h_lim_lhs (by simpa only [h_sf_eq] using h_lim_rhs)⟩

/-! ### 4. Exponential return-time bound under multiplicative drift (Lemma 3) -/

private lemma mult_drift_sublevel_step (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (x : X) :
    ∫ y, Real.exp (V y - V x + (1 - gammaR γ K R) * f x -
      K * (driftSublevelSet f R).indicator 1 x) ∂P x ≤ 1 := by
  have h_id : V x - (1 - γ) * f x + K = V x - (1 - gammaR γ K R) * f x + K * (1 - f x / R) := by
    rw [gammaR_def]; field_simp [hR_pos.ne']; ring
  have h_ind : K * (1 - f x / R) ≤ K * (driftSublevelSet f R).indicator 1 x := by
    by_cases hx : x ∈ driftSublevelSet f R
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have hfR := div_nonneg (hdrift.f_nonneg x) hR_pos.le; nlinarith [hdrift.K_nonneg]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hfR := (one_lt_div hR_pos).mpr (not_le.mp hx); nlinarith [hdrift.K_nonneg]
  have h_exp_le : ∫ y, Real.exp (V y) ∂P x ≤
      Real.exp (V x - (1 - gammaR γ K R) * f x + K * (driftSublevelSet f R).indicator 1 x) :=
    (hdrift.integral_exp_le x).trans (Real.exp_le_exp.mpr (by linarith))
  have h_eq_fn : (fun y ↦ Real.exp (V y - V x + (1 - gammaR γ K R) * f x -
      K * (driftSublevelSet f R).indicator 1 x)) = fun y ↦ Real.exp (-(V x -
      (1 - gammaR γ K R) * f x + K * (driftSublevelSet f R).indicator 1 x)) * Real.exp (V y) := by
    ext y; rw [← Real.exp_add]; ring_nf
  rw [h_eq_fn, integral_const_mul, Real.exp_neg]
  exact inv_mul_le_one_of_le₀ h_exp_le (Real.exp_nonneg _)

private lemma lintegral_exp_driftSupermartingale_le (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (x : X) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R n ω))
      ∂markovChainLaw (Measure.dirac x) P ≤
      ENNReal.ofReal (Real.exp (V x - (1 - γ) * f x + K)) := by
  let μ := markovChainLaw (Measure.dirac x) P
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  induction n with
  | zero =>
    have h0 : (fun ω ↦ ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R 0 ω))) =
        fun ω ↦ ENNReal.ofReal (Real.exp (V (ω 1))) := by
      ext ω; simp [driftSupermartingale, stoppedIdx_zero]
    rw [h0, ← lintegral_map (f := fun y : X ↦ ENNReal.ofReal (Real.exp (V y)))
        (g := fun ω : ℕ → X ↦ ω 1) (Real.measurable_exp.comp hdrift.measurable_V).ennreal_ofReal
        (measurable_pi_apply 1), Measure.markovChainLaw_map_eval, pow_one,
      Measure.dirac_bind P.measurable,
      ← ofReal_integral_eq_lintegral_ofReal (hdrift.integrable_exp_V x)
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hdrift.integral_exp_le x)
  | succ n ih =>
    let A := prefixAvoidSet C n
    let E := pathAvoidSet C n
    have hA : MeasurableSet A := measurableSet_prefixAvoidSet hC n
    have hE : MeasurableSet E := measurableSet_pathAvoidSet hC n
    have hproj : Measurable (prefixNextProj (X := X) n) := by fun_prop
    have hE_pre : E = prefixNextProj n ⁻¹' (A ×ˢ Set.univ) := by
      ext ω; simp [E, A, pathAvoidSet_eq_preimage, prefixNextProj]
    let basePrefix : (Fin (n + 2) → X) → ℝ := fun w ↦ V (w (Fin.last (n + 1))) +
      (1 - gammaR γ K R) * (∑ k ∈ Finset.Icc 1 n,
        f (w ⟨min k (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩)) -
      K * (∑ k ∈ Finset.Icc 1 n,
        C.indicator (1 : X → ℝ) (w ⟨min k (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩))
    have hbase_meas : Measurable basePrefix :=
      ((hdrift.measurable_V.comp (measurable_pi_apply (Fin.last (n + 1)))).add
        (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
          hdrift.measurable_f.comp (measurable_pi_apply _)))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
          (measurable_one.indicator hC).comp (measurable_pi_apply _)))
    have h_on_E : ∀ ω ∈ E, driftSupermartingale V f γ K R n ω =
        basePrefix (fun i : Fin (n + 2) ↦ ω i.1) := fun ω hω ↦ by
      have hall : ∀ j ∈ Finset.Icc 1 n, ω j ∉ C := by simpa [E, pathAvoidSet] using hω
      have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime C ω := by
        by_contra hlt; push Not at hlt
        obtain ⟨j, hj, hjC⟩ := firstReturnTime_le_iff.mp (withTop_le_of_lt_nat_succ hlt)
        exact hall j (Finset.mem_Icc.mpr hj) hjC
      have hle_k : ∀ k ∈ Finset.Icc 1 n, (k : WithTop ℕ) ≤ firstReturnTime C ω := fun k hk ↦
        le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2)) hge
      have hmin : ∀ k ∈ Finset.Icc 1 n, min k (n + 1) = k :=
        fun k hk ↦ min_eq_left (Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2)
      dsimp only [driftSupermartingale, basePrefix, Fin.last]
      rw [(stoppedIdx_eq_of_ge hge).1]; congr 1
      · congr 1; congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hmin k hk, ite_eq_left (hle_k k hk)]
      · congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hmin k hk, ite_eq_left (hle_k k hk)]
    let stepKernel : (Fin (n + 2) → X) → X → ℝ≥0∞ := fun w y ↦
      ENNReal.ofReal (Real.exp (basePrefix w + (V y - V (w (Fin.last (n + 1))) +
        (1 - gammaR γ K R) * f (w (Fin.last (n + 1))) -
        K * C.indicator (1 : X → ℝ) (w (Fin.last (n + 1))))))
    have hstep_meas : Measurable (Function.uncurry stepKernel) :=
      (Real.measurable_exp.comp ((hbase_meas.comp measurable_fst).add
        (measurable_stepIncrement hdrift.measurable_V hdrift.measurable_f γ K R n))).ennreal_ofReal
    have h_succ_on_E : ∀ ω ∈ E,
        ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R (n + 1) ω)) =
        stepKernel (fun i : Fin (n + 2) ↦ ω i.1) (ω (n + 2)) := fun ω hω ↦ by
      have hall : ∀ j ∈ Finset.Icc 1 n, ω j ∉ C := by simpa [E, pathAvoidSet] using hω
      have hdiff := driftSupermartingale_diff V f γ K R n ω; rw [ite_eq_left hall] at hdiff
      have hsum : driftSupermartingale V f γ K R (n + 1) ω =
          basePrefix (fun i : Fin (n + 2) ↦ ω i.1) + (V (ω (n + 2)) - V (ω (n + 1)) +
            (1 - gammaR γ K R) * f (ω (n + 1)) - K * C.indicator (1 : X → ℝ) (ω (n + 1))) := by
        linarith [h_on_E ω hω]
      simp only [stepKernel, Fin.last, hsum]
    have h_succ_off_E : ∀ ω ∈ Eᶜ,
        ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R (n + 1) ω)) =
        ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R n ω)) := fun ω hω ↦ by
      have hall : ¬ ∀ j ∈ Finset.Icc 1 n, ω j ∉ C :=
        fun h ↦ hω (Set.mem_iInter₂.mpr fun j hj ↦ h j hj)
      have hdiff := driftSupermartingale_diff V f γ K R n ω
      rw [ite_eq_right hall] at hdiff; rw [sub_eq_zero.mp hdiff]
    have h_markov : μ.map (prefixNextProj n) =
        (μ.map fun ω (i : Fin (n + 2)) ↦ ω i.1) ⊗ₘ
          P.comap (fun w : Fin (n + 2) → X ↦ w (Fin.last (n + 1))) (measurable_pi_apply _) :=
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) P (n + 1)
    have h_int_E :
        ∫⁻ ω in E, ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R (n + 1) ω)) ∂μ ≤
        ∫⁻ ω in E, ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R n ω)) ∂μ := by
      rw [setLIntegral_congr_fun hE h_succ_on_E, hE_pre]
      change ∫⁻ ω in prefixNextProj n ⁻¹' (A ×ˢ Set.univ),
        Function.uncurry stepKernel (prefixNextProj n ω) ∂μ ≤ _
      rw [← setLIntegral_map (hA.prod .univ) hstep_meas hproj, h_markov,
        Measure.setLIntegral_compProd hstep_meas hA .univ]
      simp only [Measure.restrict_univ, Function.uncurry_apply_pair]
      have h_inner : ∀ w ∈ A, ∫⁻ y, stepKernel w y ∂P (w (Fin.last (n + 1))) ≤
          ENNReal.ofReal (Real.exp (basePrefix w)) := fun w _ ↦ by
        let y₀ := w (Fin.last (n + 1))
        let inc : X → ℝ := fun y ↦
          V y - V y₀ + (1 - gammaR γ K R) * f y₀ - K * C.indicator (1 : X → ℝ) y₀
        have h_prod : ∀ y, stepKernel w y =
            ENNReal.ofReal (Real.exp (basePrefix w)) * ENNReal.ofReal (Real.exp (inc y)) :=
          fun y ↦ by
            dsimp only [stepKernel, inc, y₀]
            rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        have h_int_exp : Integrable (fun y ↦ Real.exp (inc y)) (P y₀) := by
          have heq : (fun y ↦ Real.exp (inc y)) = fun y ↦ Real.exp (-V y₀ +
              (1 - gammaR γ K R) * f y₀ - K * C.indicator (1 : X → ℝ) y₀) * Real.exp (V y) := by
            ext y; dsimp only [inc]; rw [← Real.exp_add]; ring_nf
          rw [heq]; exact (hdrift.integrable_exp_V y₀).const_mul _
        simp_rw [h_prod]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal h_int_exp
            (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
          (mult_drift_sublevel_step hdrift hR_pos y₀)) bot_le).trans_eq (by simp)
      calc ∫⁻ w in A, ∫⁻ y, stepKernel w y ∂P (w (Fin.last (n + 1)))
              ∂(μ.map fun ω (i : Fin (n + 2)) ↦ ω i.1)
          ≤ ∫⁻ w in A, ENNReal.ofReal (Real.exp (basePrefix w))
              ∂(μ.map fun ω (i : Fin (n + 2)) ↦ ω i.1) := setLIntegral_mono' hA h_inner
        _ = ∫⁻ ω in E, ENNReal.ofReal (Real.exp (basePrefix fun i : Fin (n + 2) ↦ ω i.1)) ∂μ := by
            rw [show E = (fun ω : ℕ → X ↦ fun i : Fin (n + 2) ↦ ω i.1) ⁻¹' A from
              pathAvoidSet_eq_preimage C n]
            exact setLIntegral_map hA (Real.measurable_exp.comp hbase_meas).ennreal_ofReal
              (by fun_prop)
        _ = ∫⁻ ω in E, ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R n ω)) ∂μ :=
            (setLIntegral_congr_fun hE fun ω hω ↦ by rw [h_on_E ω hω]).symm
        _ = ∫⁻ ω in prefixNextProj n ⁻¹' (A ×ˢ Set.univ),
              ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R n ω)) ∂μ := by rw [← hE_pre]
    rw [← lintegral_add_compl _ hE, setLIntegral_congr_fun hE.compl h_succ_off_E]
    exact (add_le_add h_int_E le_rfl).trans ((lintegral_add_compl _ hE).le.trans ih)

/-- **Lemma 3 (exponential moment bound under multiplicative drift)**: under
`MultDriftCondition P V f γ K` with $R > K / (1 - \gamma)$ and $x \in C = \{y : f(y) \le R\}$,
$\mathbb{E}_x[\exp((1 - \gamma_R) S_{\tau_C}(f))] \le \exp(V(x) - (1 - \gamma) f(x) + 2K)$. -/
theorem integral_exp_pathReturnSum_le_of_multDrift (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    Integrable (fun ω ↦ Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω))
      (markovChainLaw (Measure.dirac x) P) ∧
    ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω)
      ∂markovChainLaw (Measure.dirac x) P ≤ Real.exp (V x - (1 - γ) * f x + 2 * K) := by
  let C := driftSublevelSet f R
  let μ := markovChainLaw (Measure.dirac x) P
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  have h_n_bound : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 - gammaR γ K R) * pathReturnSumUpTo C f n ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (V x - (1 - γ) * f x + 2 * K)) := fun n ↦ by
    have h_pt : ∀ ω, ENNReal.ofReal (Real.exp ((1 - gammaR γ K R) * pathReturnSumUpTo C f n ω)) ≤
        ENNReal.ofReal (Real.exp K) *
          ENNReal.ofReal (Real.exp (driftSupermartingale V f γ K R n ω)) := fun ω ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg K), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      dsimp only [driftSupermartingale]
      linarith [hdrift.V_nonneg (ω (stoppedIdx C n ω)),
        mul_le_of_le_one_right hdrift.K_nonneg (sum_indicator_return_le_one C n ω),
        mul_le_mul_of_nonneg_left (pathReturnSumUpTo_le_sum hdrift.f_nonneg C n ω) h1gR.le]
    refine ((lintegral_mono h_pt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
      ((mul_le_mul_of_nonneg_left (lintegral_exp_driftSupermartingale_le hdrift hR_pos x n)
        bot_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg K), ← Real.exp_add]; ring_nf
  let F : ℕ → (ℕ → X) → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp ((1 - gammaR γ K R) * pathReturnSumUpTo C f n ω))
  have hF_meas : ∀ n, AEMeasurable (F n) μ := fun n ↦ (Real.measurable_exp.comp
    (measurable_const.mul (measurable_pathReturnSumUpTo hC hdrift.measurable_f n))).ennreal_ofReal
    |>.aemeasurable
  have hF_mono : ∀ᵐ ω ∂μ, Monotone (fun n ↦ F n ω) := Eventually.of_forall fun ω m n hmn ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pathReturnSumUpTo_mono_horizon hdrift.f_nonneg ω hmn) h1gR.le))
  let F_sup : (ℕ → X) → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, F n ω
  have h_sup_le : ∫⁻ ω, F_sup ω ∂μ ≤ ENNReal.ofReal (Real.exp (V x - (1 - γ) * f x + 2 * K)) := by
    rw [lintegral_iSup' hF_meas hF_mono]; exact iSup_le h_n_bound
  have h_sup_lt_top : ∀ᵐ ω ∂μ, F_sup ω < ⊤ := ae_lt_top (Measurable.iSup fun n ↦
    (Real.measurable_exp.comp (measurable_const.mul
      (measurable_pathReturnSumUpTo hC hdrift.measurable_f n))).ennreal_ofReal)
    (lt_of_le_of_lt h_sup_le ENNReal.ofReal_lt_top).ne
  have h_ae_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω)))) := by
    filter_upwards [h_sup_lt_top, ae_eval_zero_mem_of_mem hC hx] with ω hω h0
    have h_summ : Summable fun k : ℕ ↦
        if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then f (ω k) else 0 := by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
      refine summable_of_sum_range_le
        (fun k ↦ by split_ifs; exacts [hdrift.f_nonneg _, le_rfl])
        (c := max 0 (Real.log r.toReal / (1 - gammaR γ K R))) fun n ↦ ?_
      have h_ub : ∀ m, pathReturnSumUpTo C f m ω ≤
          max 0 (Real.log r.toReal / (1 - gammaR γ K R)) := fun m ↦ by
        have hFm : F m ω ≤ F_sup ω := le_iSup (fun k ↦ F k ω) m; rw [← hr] at hFm
        have h_log : (1 - gammaR γ K R) * pathReturnSumUpTo C f m ω ≤ Real.log r.toReal := by
          rw [← Real.log_exp ((1 - gammaR γ K R) * pathReturnSumUpTo C f m ω)]
          exact Real.log_le_log (Real.exp_pos _)
            ((ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hFm)
        exact ((le_div_iff₀' h1gR).mpr h_log).trans (le_max_right _ _)
      cases n with
      | zero => exact (Finset.sum_range_zero _).trans_le (le_max_left _ _)
      | succ m =>
        have h_eq : (∑ k ∈ Finset.range (m + 1),
            if 1 ≤ k ∧ (k : WithTop ℕ) ≤ firstReturnTime C ω then f (ω k) else 0) =
            pathReturnSumUpTo C f m ω := by
          rw [pathReturnSumUpTo_def, ite_eq_left h0, Finset.sum_range_succ',
            ite_eq_right fun h ↦ Nat.not_succ_le_zero 0 h.1, add_zero]
          refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
              Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩
          · intro _ _ _ _ h; omega
          · intro b hb; obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.mp hb
            exact ⟨b - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hb1⟩
          · intro k _; simp [Nat.le_add_left 1 k]
        rw [h_eq]; exact h_ub m
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_pathReturnSumUpTo_of_summable h_summ)))
  have h_lint_le :=
    le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono h_ae_lim) h_n_bound
  have hint_exp : Integrable (fun ω ↦ Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω)) μ := by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul
      (measurable_pathReturnSum hC hdrift.measurable_f))).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top
  refine ⟨hint_exp, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at h_lint_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp h_lint_le

/-- **Lemma 3 (linear return-kernel bound under multiplicative drift)**: under
`MultDriftCondition P V f γ K` with $R > K / (1 - \gamma)$ and $x \in C = \{y : f(y) \le R\}$,
$(1 - \gamma_R) (\mathcal{K}_C f)(x) \le \exp(V(x) - (1 - \gamma) f(x) + 2K)$. -/
theorem returnKernelOp_le_of_multDrift (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    (1 - gammaR γ K R) * returnKernelOp P (driftSublevelSet f R) f x ≤
      Real.exp (V x - (1 - γ) * f x + 2 * K) := by
  let C := driftSublevelSet f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  obtain ⟨hint_exp, hle_exp⟩ := integral_exp_pathReturnSum_le_of_multDrift hdrift hR_pos hR hx
  have h_pt : ∀ ω, (1 - gammaR γ K R) * pathReturnSum C f ω ≤
      Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω) := fun ω ↦ by
    linarith [Real.add_one_le_exp ((1 - gammaR γ K R) * pathReturnSum C f ω)]
  have hmeas_lin : Measurable (fun ω ↦ (1 - gammaR γ K R) * pathReturnSum C f ω) :=
    measurable_const.mul (measurable_pathReturnSum
      (measurableSet_driftSublevelSet hdrift.measurable_f R) hdrift.measurable_f)
  have hint_lin : Integrable (fun ω ↦ (1 - gammaR γ K R) * pathReturnSum C f ω)
      (markovChainLaw (Measure.dirac x) P) := hint_exp.mono' hmeas_lin.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg h1gR.le (pathReturnSum_nonneg hdrift.f_nonneg ω))]
      exact h_pt ω)
  rw [returnKernelOp_of_mem P f hx, ← integral_const_mul]
  exact (integral_mono hint_lin hint_exp h_pt).trans hle_exp

/-- **Lemma 3 (uniform return-kernel bound via `multDriftConst`)**: when $V$ is bounded above on
$C$ under `MultDriftCondition P V f γ K`,
$(1 - \gamma_R) (\mathcal{K}_C f)(x) \le \exp(B_R)$ for every $x \in C$. -/
theorem returnKernelOp_le_multDriftConst (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    (hbdd : BddAbove ((fun y ↦ V y - (1 - γ) * f y) '' driftSublevelSet f R))
    {x : X} (hx : x ∈ driftSublevelSet f R) :
    (1 - gammaR γ K R) * returnKernelOp P (driftSublevelSet f R) f x ≤
      Real.exp (multDriftConst V f γ K R) :=
  (returnKernelOp_le_of_multDrift hdrift hR_pos hR hx).trans
    (Real.exp_le_exp.mpr (le_multDriftConst_of_mem hbdd hx))

/-! ### 5. Invariant-measure return representation under multiplicative drift (Theorem 3) -/

private lemma integrable_V_of_multDrift (hdrift : MultDriftCondition P V f γ K) (x : X) :
    Integrable V (P x) :=
  (hdrift.integrable_exp_V x).mono' hdrift.measurable_V.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hdrift.V_nonneg y)]; linarith [Real.add_one_le_exp (V y)])

private lemma driftCondition_add_one_of_multDrift (hdrift : MultDriftCondition P V f γ K) :
    DriftCondition P (fun x ↦ V x + 1) (fun x ↦ f x + 1) γ (K + (1 - γ)) where
  measurable_V := hdrift.measurable_V.add measurable_const
  measurable_f := hdrift.measurable_f.add measurable_const
  one_le_V x := by linarith [hdrift.V_nonneg x]
  one_le_f x := by linarith [hdrift.f_nonneg x]
  gamma_pos := hdrift.gamma_pos
  gamma_lt_one := hdrift.gamma_lt_one
  K_pos := add_pos_of_nonneg_of_pos hdrift.K_nonneg hdrift.one_sub_gamma_pos
  integrable_V x := (integrable_V_of_multDrift hdrift x).add (integrable_const 1)
  drift_le x := by
    have hint_V := integrable_V_of_multDrift hdrift x
    have hjensen : Real.exp (∫ y, V y ∂P x) ≤ ∫ y, Real.exp (V y) ∂P x :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_V (hdrift.integrable_exp_V x)
    have hlog : ∫ y, V y ∂P x ≤ V x - (1 - γ) * f x + K := by
      rw [← Real.exp_le_exp]; exact hjensen.trans (hdrift.integral_exp_le x)
    rw [integral_add hint_V (integrable_const 1), integral_const]
    simp only [probReal_univ, one_smul]; linarith

/-- **Theorem 3 (invariant-measure return representation under multiplicative drift)**: if $P$ has
a unique invariant probability measure $\pi$, satisfies `MultDriftCondition P V f γ K` with
$R > K / (1 - \gamma)$, and $\sup_{x \in C} V(x) < \infty$, then for every measurable
$|\varphi| \le f$, $\varphi, \mathcal{K}_C \varphi \in L^1(\pi)$ and
$\int \mathcal{K}_C \varphi \, \mathrm{d}\pi = \int \varphi \, \mathrm{d}\pi$. -/
theorem integral_returnKernelOp_eq_of_multDrift (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = π)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {φ : X → ℝ} (hφ : Measurable φ) (hφf : ∀ x, |φ x| ≤ f x) :
    Integrable φ π ∧ Integrable (returnKernelOp P (driftSublevelSet f R) φ) π ∧
    ∫ x, returnKernelOp P (driftSublevelSet f R) φ x ∂π = ∫ x, φ x ∂π := by
  have hC_eq : driftSublevelSet (fun x ↦ f x + 1) (R + 1) = driftSublevelSet f R := by
    ext x; simp only [mem_driftSublevelSet_iff, add_le_add_iff_right]
  have hR' : (K + (1 - γ)) / (1 - γ) < R + 1 := by
    rw [add_div, div_self hdrift.one_sub_gamma_pos.ne']; linarith
  obtain ⟨M_V, hM_V⟩ := hV_bdd
  have hV'_int :
      IntegrableOn (fun x ↦ V x + 1) (driftSublevelSet (fun x ↦ f x + 1) (R + 1)) π := by
    rw [hC_eq]; refine IntegrableOn.of_bound (measure_lt_top π _)
      (hdrift.measurable_V.add measurable_const).aestronglyMeasurable (max (1 + M_V) 1)
      (ae_restrict_of_forall_mem (measurableSet_driftSublevelSet hdrift.measurable_f R)
        fun x hx ↦ by
          rw [Real.norm_of_nonneg (by linarith [hdrift.V_nonneg x])]
          exact (by linarith [hM_V x hx] : V x + 1 ≤ 1 + M_V).trans (le_max_left _ _))
  have h_res := integral_returnKernelOp_eq (driftCondition_add_one_of_multDrift hdrift)
    (by linarith) hR' hinv huniq hV'_int hφ (fun x ↦ by linarith [hφf x])
  rwa [hC_eq] at h_res

end DriftRepresentations
end Papers.arxiv_2401_17963
end
