module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo estimation from many short
Markov chains", arXiv:2401.17963, https://arxiv.org/abs/2401.17963. Original paper copyright (c)
2024 Austin Brown, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2401_17963.InvariantRep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Density

/-!
# Concentration Inequalities under Multiplicative Drift

Formalization of Section 4 and Appendix B of Austin Brown
(2024), establishing non-asymptotic exponential concentration bounds for the many-short-chains
Monte Carlo (MSC) estimator under a multiplicative Foster-Lyapunov drift condition and uniformly
bounded importance weights:

* `msc_bias_concentration` (Proposition 3): Hoeffding-type concentration of the self-normalized
  importance sampling initial bias $\int \mathcal{K}_C \varphi \, \mathrm{d}\Pi^N_Y -
  \int \varphi \, \mathrm{d}\pi$.
* `msc_variance_concentration` (Proposition 4): Chernoff sub-Gaussian concentration of the
  conditional Monte
  Carlo return-sum average $M^{-1} \sum_{m=1}^M S^m_{\tau_C}(\psi) -
  \int \mathcal{K}_C \psi \, \mathrm{d}\Pi^N_Y$.
* `msc_mult_concentration` (Theorem 4): combined high-probability error bound for the MSC
  estimator.

## Formalization Notes:
* **Proposition 3 and Theorem 4**: In the proof of Proposition 3, the second Hoeffding
  bound applies to $w(Y_i)(\mathcal{K}_C \varphi)(Y_i) \in [-M_g w_*, M_g w_*]$, whose interval
  width is $b - a = 2 M_g w_*$ rather than $M_g w_*$, yielding $(b - a)^2 = 4 M_g^2 w_*^2$ and
  denominator $8 \exp(2 B_R) w_*^2$ (rather than $2 \exp(2 B_R) w_*^2$) in Proposition 3, and
  consequently $N / (4 w_*^2)$ (rather than $N / w_*^2$) inside the minimum of Theorem 4.
-/

@[expose] public section
noncomputable section
attribute [local instance 10] Classical.propDecidable
open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2401_17963

section ConcentrationMult
variable {X : Type*} [MeasurableSpace X]
variable {P : Kernel X X} [IsMarkovKernel P] {V f : X → ℝ} {γ K R : ℝ}

/-! ### 1. Uniform return-kernel and exponential moment bounds under multiplicative drift -/

private lemma integrable_V_of_multDrift' (hdrift : MultDriftCondition P V f γ K) (x : X) :
    Integrable V (P x) :=
  (hdrift.integrable_exp_V x).mono' hdrift.measurable_V.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hdrift.V_nonneg y)]; linarith [Real.add_one_le_exp (V y)])

private lemma driftCondition_add_one_of_multDrift' (hdrift : MultDriftCondition P V f γ K) :
    DriftCondition P (fun x ↦ V x + 1) (fun x ↦ f x + 1) γ (K + (1 - γ)) where
  measurable_V := hdrift.measurable_V.add measurable_const
  measurable_f := hdrift.measurable_f.add measurable_const
  one_le_V x := by linarith [hdrift.V_nonneg x]
  one_le_f x := by linarith [hdrift.f_nonneg x]
  gamma_pos := hdrift.gamma_pos
  gamma_lt_one := hdrift.gamma_lt_one
  K_pos := add_pos_of_nonneg_of_pos hdrift.K_nonneg hdrift.one_sub_gamma_pos
  integrable_V x := (integrable_V_of_multDrift' hdrift x).add (integrable_const 1)
  drift_le x := by
    have hint_V := integrable_V_of_multDrift' hdrift x
    have hjensen : Real.exp (∫ y, V y ∂P x) ≤ ∫ y, Real.exp (V y) ∂P x :=
      ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_V (hdrift.integrable_exp_V x)
    have hlog : ∫ y, V y ∂P x ≤ V x - (1 - γ) * f x + K := by
      rw [← Real.exp_le_exp]; exact hjensen.trans (hdrift.integral_exp_le x)
    rw [integral_add hint_V (integrable_const 1), integral_const]
    simp only [probReal_univ, one_smul]; linarith

private lemma ae_firstReturnTime_lt_top_of_multDrift (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {x : X} (hx : x ∈ driftSublevelSet f R) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P,
      firstReturnTime (driftSublevelSet f R) ω < ⊤ := by
  have hC_eq : driftSublevelSet (fun y ↦ f y + 1) (R + 1) = driftSublevelSet f R := by
    ext y; simp only [mem_driftSublevelSet_iff, add_le_add_iff_right]
  have hR' : (K + (1 - γ)) / (1 - γ) < R + 1 := by
    rw [add_div, div_self hdrift.one_sub_gamma_pos.ne']; linarith
  have h_res := ae_firstReturnTime_lt_top_of_driftCondition
    (driftCondition_add_one_of_multDrift' hdrift) (by linarith) hR' (x := x) (by rwa [hC_eq])
  rwa [hC_eq] at h_res

private lemma returnKernelOp_abs_le_of_multDrift (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {φ : X → ℝ} (hφ : Measurable φ)
    (hφf : ∀ y, |φ y| ≤ f y) (x : X) :
    |returnKernelOp P (driftSublevelSet f R) φ x| ≤
      returnKernelOp P (driftSublevelSet f R) f x := by
  have hC_eq : driftSublevelSet (fun y ↦ f y + 1) (R + 1) = driftSublevelSet f R := by
    ext y; simp only [mem_driftSublevelSet_iff, add_le_add_iff_right]
  have hR' : (K + (1 - γ)) / (1 - γ) < R + 1 := by
    rw [add_div, div_self hdrift.one_sub_gamma_pos.ne']; linarith
  obtain ⟨h1, _⟩ := returnKernelOp_abs_le_of_driftCondition
    (driftCondition_add_one_of_multDrift' hdrift) (by linarith) hR' hφ
    (fun y ↦ by linarith [hφf y]) x
  rw [hC_eq] at h1
  by_cases hx : x ∈ driftSublevelSet f R
  · rw [returnKernelOp_of_mem P (fun y ↦ |φ y|) hx] at h1
    rw [returnKernelOp_of_mem P f hx]
    have hint_f : Integrable (pathReturnSum (driftSublevelSet f R) f)
        (markovChainLaw (Measure.dirac x) P) :=
      ((integral_exp_pathReturnSum_le_of_multDrift hdrift hR_pos hR hx).1.const_mul
        (1 - gammaR γ K R)⁻¹).mono'
        (measurable_pathReturnSum (measurableSet_driftSublevelSet hdrift.measurable_f R)
          hdrift.measurable_f).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          have h1gR := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
          rw [Real.norm_of_nonneg (pathReturnSum_nonneg hdrift.f_nonneg ω)]
          have hlin : (1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω ≤
              Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω) := by
            linarith [Real.add_one_le_exp
              ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω)]
          exact ((le_div_iff₀' h1gR).mpr hlin).trans_eq (div_eq_inv_mul _ _))
    have hτ_ae := ae_firstReturnTime_lt_top_of_multDrift hdrift hR_pos hR hx
    have hC_meas := measurableSet_driftSublevelSet hdrift.measurable_f R
    have hτ_meas : MeasurableSet {ω : ℕ → X | firstReturnTime (driftSublevelSet f R) ω < ⊤} :=
      measurableSet_lt (measurable_firstReturnTime hC_meas) measurable_const
    have hint_trunc : Integrable
        ({ω : ℕ → X | firstReturnTime (driftSublevelSet f R) ω < ⊤}.indicator
          (pathReturnSum (driftSublevelSet f R) (fun y ↦ |φ y|)))
        (markovChainLaw (Measure.dirac x) P) :=
      hint_f.mono'
        ((measurable_pathReturnSum hC_meas hφ.norm).indicator hτ_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          by_cases hτ : firstReturnTime (driftSublevelSet f R) ω < ⊤
          · simp only [Set.mem_ofPred_eq, hτ, Set.indicator_of_mem,
              Real.norm_of_nonneg (pathReturnSum_nonneg (fun _ ↦ abs_nonneg _) ω)]
            exact pathReturnSum_mono_of_lt_top hφf hτ
          · simp only [Set.mem_ofPred_eq, hτ, not_false_eq_true, Set.indicator_of_notMem,
              norm_zero]
            exact pathReturnSum_nonneg hdrift.f_nonneg ω)
    have hint_abs : Integrable (pathReturnSum (driftSublevelSet f R) (fun y ↦ |φ y|))
        (markovChainLaw (Measure.dirac x) P) :=
      hint_trunc.congr (by filter_upwards [hτ_ae] with ω hτ; simp [hτ])
    refine h1.trans (integral_mono_ae hint_abs hint_f ?_)
    filter_upwards [hτ_ae] with ω hτ
    exact pathReturnSum_mono_of_lt_top hφf hτ
  · simp [hx]

private lemma one_le_exp_multDriftConst (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V) :
    1 ≤ Real.exp (multDriftConst V f γ K R) := by
  obtain ⟨M_V, hM_V⟩ := hV_bdd
  obtain ⟨x₀, hx₀⟩ := hne
  have hbdd := bddAbove_multDriftImage hdrift.gamma_lt_one.le (fun x _ ↦ hdrift.f_nonneg x) hM_V
  have h1gR := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  obtain ⟨hint_exp, hle_exp⟩ := integral_exp_pathReturnSum_le_of_multDrift hdrift hR_pos hR hx₀
  have h1 : (1 : ℝ) ≤ ∫ ω, Real.exp ((1 - gammaR γ K R) *
      pathReturnSum (driftSublevelSet f R) f ω) ∂markovChainLaw (Measure.dirac x₀) P :=
    (show (1 : ℝ) = ∫ _, (1 : ℝ) ∂markovChainLaw (Measure.dirac x₀) P by simp).trans_le
      (integral_mono (integrable_const 1) hint_exp fun ω ↦ Real.one_le_exp
        (mul_nonneg h1gR.le (pathReturnSum_nonneg hdrift.f_nonneg ω)))
  exact h1.trans (hle_exp.trans (Real.exp_le_exp.mpr (le_multDriftConst_of_mem hbdd hx₀)))

private lemma abs_returnKernelOp_le_div_multDriftConst (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {φ : X → ℝ} (hφ : Measurable φ) (hφf : ∀ y, |φ y| ≤ f y) (x : X) :
    |returnKernelOp P (driftSublevelSet f R) φ x| ≤
      Real.exp (multDriftConst V f γ K R) / (1 - gammaR γ K R) := by
  obtain ⟨M_V, hM_V⟩ := hV_bdd
  have hbdd := bddAbove_multDriftImage hdrift.gamma_lt_one.le (fun x _ ↦ hdrift.f_nonneg x) hM_V
  have h1gR := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  refine (returnKernelOp_abs_le_of_multDrift hdrift hR_pos hR hφ hφf x).trans ?_
  by_cases hx : x ∈ driftSublevelSet f R
  · exact (le_div_iff₀' h1gR).mpr (returnKernelOp_le_multDriftConst hdrift hR_pos hR hbdd hx)
  · rw [returnKernelOp_of_notMem P f hx]
    exact div_nonneg (Real.exp_nonneg _) h1gR.le

private def initStepWeight (w : X → ℝ) (N : ℕ) (y : Fin N → X) (i : Fin N) : ℝ :=
  if (∀ j : Fin N, 0 ≤ w (y j)) ∧ 0 < ∑ j : Fin N, w (y j) then
    rawSelfNormWeight w y i
  else (N : ℝ)⁻¹

omit [MeasurableSpace X] in
private lemma initStepWeight_nonneg (w : X → ℝ) (N : ℕ) (y : Fin N → X) (i : Fin N) :
    0 ≤ initStepWeight w N y i := by
  rw [initStepWeight]; split_ifs with h
  · exact rawSelfNormWeight_nonneg h.1 i
  · positivity

omit [MeasurableSpace X] in
private lemma sum_initStepWeight {N : ℕ} [NeZero N] (w : X → ℝ) (y : Fin N → X) :
    ∑ i : Fin N, initStepWeight w N y i = 1 := by
  simp only [initStepWeight]; split_ifs with h
  · exact sum_rawSelfNormWeight h.2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))

private lemma selfNormInitKernel_eq_sum {w : X → ℝ} (hw : Measurable w) {N : ℕ} (y : Fin N → X) :
    selfNormInitKernel hw y =
      ∑ i : Fin N, ENNReal.ofReal (initStepWeight w N y i) • Measure.dirac (y i) := by
  rw [selfNormInitKernel_def]; split_ifs with h
  · rw [selfNormInitMeasure_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [initStepWeight, h]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [initStepWeight, h]

private lemma integral_selfNormInitKernel_eq_sum {w : X → ℝ} (hw : Measurable w) {N : ℕ}
    (y : Fin N → X) {g : X → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g x ∂selfNormInitKernel hw y = ∑ i : Fin N, initStepWeight w N y i * g (y i) := by
  rw [integral_selfNormInitKernel hw y hg]; split_ifs with h
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [initStepWeight, h]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [initStepWeight, h]

private lemma markovChainLaw_selfNormInitKernel_eq_sum {w : X → ℝ} (hw : Measurable w)
    {N : ℕ} (y : Fin N → X) :
    markovChainLaw (selfNormInitKernel hw y) P =
      ∑ i : Fin N, ENNReal.ofReal (initStepWeight w N y i) •
        markovChainLaw (Measure.dirac (y i)) P := by
  ext s hs
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hs P.markovChainKernel.aemeasurable,
    selfNormInitKernel_eq_sum hw y, lintegral_finsetSum_measure, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (P.markovChainKernel.measurable_coe hs),
    smul_apply, Kernel.markovChainKernel_apply]

private lemma integrable_of_selfNormInitKernel {w : X → ℝ} (hw : Measurable w)
    {N : ℕ} (y : Fin N → X) {H : (ℕ → X) → ℝ}
    (hH : ∀ i : Fin N, Integrable H (markovChainLaw (Measure.dirac (y i)) P)) :
    Integrable H (markovChainLaw (selfNormInitKernel hw y) P) := by
  rw [markovChainLaw_selfNormInitKernel_eq_sum hw y]
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  exact (hH i).smul_measure ENNReal.ofReal_ne_top

private lemma integral_of_selfNormInitKernel {w : X → ℝ} (hw : Measurable w)
    {N : ℕ} (y : Fin N → X) {H : (ℕ → X) → ℝ}
    (hH : ∀ i : Fin N, Integrable H (markovChainLaw (Measure.dirac (y i)) P)) :
    ∫ ω, H ω ∂markovChainLaw (selfNormInitKernel hw y) P =
      ∑ i : Fin N, initStepWeight w N y i *
        ∫ ω, H ω ∂markovChainLaw (Measure.dirac (y i)) P := by
  rw [markovChainLaw_selfNormInitKernel_eq_sum hw y, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (initStepWeight_nonneg w N y i)]
  · exact fun i _ ↦ (hH i).smul_measure ENNReal.ofReal_ne_top

private lemma integrable_pathReturnSum_dirac_of_multDrift (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {φ : X → ℝ} (hφ : Measurable φ)
    {c : ℝ} (hφf : ∀ y, |φ y| ≤ c * f y) (x : X) :
    Integrable (pathReturnSum (driftSublevelSet f R) φ)
      (markovChainLaw (Measure.dirac x) P) := by
  let C := driftSublevelSet f R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  by_cases hx : x ∈ C
  · have h1gR := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
    have hint_f : Integrable (pathReturnSum C f) (markovChainLaw (Measure.dirac x) P) :=
      ((integral_exp_pathReturnSum_le_of_multDrift hdrift hR_pos hR hx).1.const_mul
        (1 - gammaR γ K R)⁻¹).mono'
        (measurable_pathReturnSum hC hdrift.measurable_f).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pathReturnSum_nonneg hdrift.f_nonneg ω)]
          have hlin : (1 - gammaR γ K R) * pathReturnSum C f ω ≤
              Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω) := by
            linarith [Real.add_one_le_exp ((1 - gammaR γ K R) * pathReturnSum C f ω)]
          dsimp only [C]
          exact ((le_div_iff₀' h1gR).mpr hlin).trans_eq (div_eq_inv_mul _ _))
    refine (hint_f.const_mul c).mono' (measurable_pathReturnSum hC hφ).aestronglyMeasurable ?_
    filter_upwards [ae_firstReturnTime_lt_top_of_multDrift hdrift hR_pos hR hx] with ω hτ
    rw [Real.norm_eq_abs]
    exact (abs_pathReturnSum_le_of_lt_top φ hτ).trans
      ((pathReturnSum_mono_of_lt_top hφf hτ).trans_eq (pathReturnSum_smul C c f ω))
  · refine (integrable_zero (ℕ → X) ℝ (markovChainLaw (Measure.dirac x) P)).congr ?_
    have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∉ C := by
      rw [ae_iff]
      have hset : {a : ℕ → X | ¬a 0 ∉ C} = (fun ω : ℕ → X ↦ ω 0) ⁻¹' C := by ext a; simp
      rw [hset, ← Measure.map_apply (measurable_pi_apply 0) hC,
        markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC]
      simp [hx]
    filter_upwards [h0] with ω hω
    exact (pathReturnSum_of_notMem hω).symm

private lemma integral_pathReturnSum_dirac_eq_returnKernelOp
    (hdrift : MultDriftCondition P V f γ K) (φ : X → ℝ) (x : X) :
    ∫ ω, pathReturnSum (driftSublevelSet f R) φ ω ∂markovChainLaw (Measure.dirac x) P =
      returnKernelOp P (driftSublevelSet f R) φ x := by
  by_cases hx : x ∈ driftSublevelSet f R
  · rw [returnKernelOp_of_mem P φ hx]
  · rw [returnKernelOp_of_notMem P φ hx]
    have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P,
        pathReturnSum (driftSublevelSet f R) φ ω = 0 := by
      have h0' : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∉ driftSublevelSet f R := by
        rw [ae_iff]
        have hset : {a : ℕ → X | ¬a 0 ∉ driftSublevelSet f R} =
            (fun ω : ℕ → X ↦ ω 0) ⁻¹' driftSublevelSet f R := by ext a; simp
        rw [hset, ← Measure.map_apply (measurable_pi_apply 0)
            (measurableSet_driftSublevelSet hdrift.measurable_f R),
          markovChainLaw_map_eval_zero,
          Measure.dirac_apply' _ (measurableSet_driftSublevelSet hdrift.measurable_f R)]
        simp [hx]
      filter_upwards [h0'] with ω hω
      exact pathReturnSum_of_notMem hω
    exact integral_eq_zero_of_ae h0

private lemma integral_pathReturnSum_initKernel (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {w : X → ℝ} (hw : Measurable w)
    {N : ℕ} (y : Fin N → X)
    {φ : X → ℝ} (hφ : Measurable φ) {c : ℝ} (hφf : ∀ z, |φ z| ≤ c * f z) :
    Integrable (pathReturnSum (driftSublevelSet f R) φ)
      (markovChainLaw (selfNormInitKernel hw y) P) ∧
    ∫ ω, pathReturnSum (driftSublevelSet f R) φ ω
      ∂markovChainLaw (selfNormInitKernel hw y) P =
      ∫ x, returnKernelOp P (driftSublevelSet f R) φ x ∂selfNormInitKernel hw y := by
  have hC := measurableSet_driftSublevelSet hdrift.measurable_f R
  refine ⟨integrable_of_selfNormInitKernel hw y fun i ↦
    integrable_pathReturnSum_dirac_of_multDrift hdrift hR_pos hR hφ hφf (y i), ?_⟩
  rw [integral_of_selfNormInitKernel hw y fun i ↦
    integrable_pathReturnSum_dirac_of_multDrift hdrift hR_pos hR hφ hφf (y i),
    integral_selfNormInitKernel_eq_sum hw y
      (measurable_returnKernelOp P hC hφ).stronglyMeasurable]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_pathReturnSum_dirac_eq_returnKernelOp hdrift φ (y i)]

private lemma integral_exp_pathReturnSum_initKernel_le (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {w : X → ℝ} (hw : Measurable w) {N : ℕ} [NeZero N] (y : Fin N → X) :
    Integrable (fun ω ↦ Real.exp ((1 - gammaR γ K R) *
      pathReturnSum (driftSublevelSet f R) f ω))
      (markovChainLaw (selfNormInitKernel hw y) P) ∧
    ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω)
      ∂markovChainLaw (selfNormInitKernel hw y) P ≤
      Real.exp (multDriftConst V f γ K R) := by
  obtain ⟨M_V, hM_V⟩ := hV_bdd
  have hbdd := bddAbove_multDriftImage hdrift.gamma_lt_one.le (fun x _ ↦ hdrift.f_nonneg x) hM_V
  have h_one_le := one_le_exp_multDriftConst hdrift hR_pos hR hne ⟨M_V, hM_V⟩
  have hC := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h_each : ∀ x : X, Integrable (fun ω ↦ Real.exp ((1 - gammaR γ K R) *
      pathReturnSum (driftSublevelSet f R) f ω)) (markovChainLaw (Measure.dirac x) P) ∧
      ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω)
        ∂markovChainLaw (Measure.dirac x) P ≤ Real.exp (multDriftConst V f γ K R) := by
    intro x
    by_cases hx : x ∈ driftSublevelSet f R
    · obtain ⟨hint, hle⟩ := integral_exp_pathReturnSum_le_of_multDrift hdrift hR_pos hR hx
      exact ⟨hint, hle.trans (Real.exp_le_exp.mpr (le_multDriftConst_of_mem hbdd hx))⟩
    · have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P,
          Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω) = 1 := by
        have h0' : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∉ driftSublevelSet f R := by
          rw [ae_iff]
          have hset : {a : ℕ → X | ¬a 0 ∉ driftSublevelSet f R} =
              (fun ω : ℕ → X ↦ ω 0) ⁻¹' driftSublevelSet f R := by ext a; simp
          rw [hset, ← Measure.map_apply (measurable_pi_apply 0) hC,
            markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC]
          simp [hx]
        filter_upwards [h0'] with ω hω
        simp [pathReturnSum_of_notMem hω]
      refine ⟨(integrable_const (1 : ℝ)).congr (h0.mono fun _ h ↦ h.symm), ?_⟩
      rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
      exact h_one_le
  refine ⟨integrable_of_selfNormInitKernel hw y fun i ↦ (h_each (y i)).1, ?_⟩
  rw [integral_of_selfNormInitKernel hw y fun i ↦ (h_each (y i)).1]
  calc ∑ i : Fin N, initStepWeight w N y i *
        ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum (driftSublevelSet f R) f ω)
          ∂markovChainLaw (Measure.dirac (y i)) P
      ≤ ∑ i : Fin N, initStepWeight w N y i * Real.exp (multDriftConst V f γ K R) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (h_each (y i)).2 (initStepWeight_nonneg w N y i)
    _ = Real.exp (multDriftConst V f γ K R) := by
        rw [← Finset.sum_mul, sum_initStepWeight, one_mul]

private lemma exp_mul_integral_returnKernelOp_f_le (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {w : X → ℝ} (hw : Measurable w) {N : ℕ} [NeZero N] (y : Fin N → X) :
    Real.exp ((1 - gammaR γ K R) *
      ∫ x, returnKernelOp P (driftSublevelSet f R) f x ∂selfNormInitKernel hw y) ≤
      Real.exp (multDriftConst V f γ K R) := by
  let C := driftSublevelSet f R
  let ν := selfNormInitKernel hw y
  have hC := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  obtain ⟨M_V, hM_V⟩ := hV_bdd
  have hbdd := bddAbove_multDriftImage hdrift.gamma_lt_one.le (fun x _ ↦ hdrift.f_nonneg x) hM_V
  have h_one_le := one_le_exp_multDriftConst hdrift hR_pos hR hne ⟨M_V, hM_V⟩
  have h_ub : ∀ x, (1 - gammaR γ K R) * returnKernelOp P C f x ≤
      Real.exp (multDriftConst V f γ K R) := fun x ↦ by
    by_cases hx : x ∈ C
    · exact returnKernelOp_le_multDriftConst hdrift hR_pos hR hbdd hx
    · rw [returnKernelOp_of_notMem P f hx, mul_zero]; exact Real.exp_nonneg _
  have hmeas_g : Measurable fun x ↦ (1 - gammaR γ K R) * returnKernelOp P C f x :=
    measurable_const.mul (measurable_returnKernelOp P hC hdrift.measurable_f)
  have hint_g : Integrable (fun x ↦ (1 - gammaR γ K R) * returnKernelOp P C f x) ν :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable (Real.exp (multDriftConst V f γ K R))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg h1gR.le (returnKernelOp_nonneg P C hdrift.f_nonneg x))]
        exact h_ub x)
  have hint_exp_g : Integrable
      (fun x ↦ Real.exp ((1 - gammaR γ K R) * returnKernelOp P C f x)) ν :=
    Integrable.of_bound (Real.measurable_exp.comp hmeas_g).aestronglyMeasurable
      (Real.exp (Real.exp (multDriftConst V f γ K R)))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (h_ub x))
  have hjensen : Real.exp (∫ x, (1 - gammaR γ K R) * returnKernelOp P C f x ∂ν) ≤
      ∫ x, Real.exp ((1 - gammaR γ K R) * returnKernelOp P C f x) ∂ν :=
    ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_g hint_exp_g
  have h_pt_exp : ∀ x, Real.exp ((1 - gammaR γ K R) * returnKernelOp P C f x) ≤
      Real.exp (multDriftConst V f γ K R) := fun x ↦ by
    by_cases hx : x ∈ C
    · have hint_lin := integrable_pathReturnSum_dirac_of_multDrift hdrift hR_pos hR
        hdrift.measurable_f
        (fun z ↦ by rw [one_mul, abs_of_nonneg (hdrift.f_nonneg z)]) x
      have hle_lin := integral_pathReturnSum_dirac_eq_returnKernelOp (R := R) hdrift f x
      obtain ⟨hint_e, hle_e⟩ := integral_exp_pathReturnSum_le_of_multDrift hdrift hR_pos hR hx
      rw [← hle_lin, ← integral_const_mul]
      have hj2 : Real.exp (∫ ω, (1 - gammaR γ K R) * pathReturnSum C f ω
          ∂markovChainLaw (Measure.dirac x) P) ≤
          ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω)
            ∂markovChainLaw (Measure.dirac x) P :=
        ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
          (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hint_lin.const_mul _) hint_e
      exact hj2.trans (hle_e.trans (Real.exp_le_exp.mpr (le_multDriftConst_of_mem hbdd hx)))
    · rw [returnKernelOp_of_notMem P f hx, mul_zero, Real.exp_zero]; exact h_one_le
  rw [← integral_const_mul]
  exact hjensen.trans ((integral_mono hint_exp_g (integrable_const _) h_pt_exp).trans_eq (by simp))

/-! ### 2. Self-normalized importance sampling bias concentration (Proposition 3) -/

private lemma integral_withDensity_ofReal_helper {Q π : Measure X}
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hπ_eq : π = Q.withDensity (fun x ↦ ENNReal.ofReal (w x))) {g : X → ℝ} :
    ∫ x, g x ∂π = ∫ x, w x * g x ∂Q := by
  rw [hπ_eq, integral_withDensity_ofReal hw_meas.aemeasurable
    (Eventually.of_forall hw_nonneg) g]
  simp only [smul_eq_mul]

private lemma integral_weight_eq_one {Q π : Measure X} [IsProbabilityMeasure π]
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hπ_eq : π = Q.withDensity (fun x ↦ ENNReal.ofReal (w x))) :
    ∫ x, w x ∂Q = 1 := by
  have h1 := integral_withDensity_ofReal_helper hw_meas hw_nonneg hπ_eq (g := fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h1
  exact h1.symm

omit [MeasurableSpace X] in
private lemma abs_sum_selfNormWeight_sub_le {N : ℕ} [NeZero N] {w g : X → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) {M_g : ℝ} (hg_bdd : ∀ x, |g x| ≤ M_g)
    (μ_wg : ℝ) (y : Fin N → X) :
    |∑ i : Fin N, selfNormWeight w y i * g (y i) - μ_wg| ≤
      M_g * |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i)) - 1| +
      |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i) * g (y i)) - μ_wg| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let Sw : ℝ := ∑ i : Fin N, w (y i)
  let Swg : ℝ := ∑ i : Fin N, w (y i) * g (y i)
  have h_tri : |∑ i : Fin N, selfNormWeight w y i * g (y i) - μ_wg| ≤
      |∑ i : Fin N, selfNormWeight w y i * g (y i) - (N : ℝ)⁻¹ * Swg| +
      |(N : ℝ)⁻¹ * Swg - μ_wg| := by
    simpa using abs_sub_le
      (∑ i : Fin N, selfNormWeight w y i * g (y i)) ((N : ℝ)⁻¹ * Swg) μ_wg
  refine h_tri.trans (add_le_add ?_ le_rfl)
  by_cases hpos : 0 < Sw
  · have h_sum_eq : ∑ i : Fin N, selfNormWeight w y i * g (y i) = Swg / Sw := by
      simp only [selfNormWeight_of_pos hpos, rawSelfNormWeight_def, Sw, Swg, div_mul_eq_mul_div,
        Finset.sum_div]
    have h_diff : Swg / Sw - (N : ℝ)⁻¹ * Swg = (1 - (N : ℝ)⁻¹ * Sw) * (Swg / Sw) := by
      field_simp [hpos.ne', hN.ne']
    have h_ratio_le : |Swg / Sw| ≤ M_g := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |Swg| ≤ ∑ i : Fin N, |w (y i) * g (y i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, w (y i) * M_g := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw_nonneg (y i))]
            exact mul_le_mul_of_nonneg_left (hg_bdd (y i)) (hw_nonneg (y i))
        _ = M_g * Sw := by rw [← Finset.sum_mul, mul_comm]
    rw [h_sum_eq, h_diff, abs_mul, abs_sub_comm 1]
    exact (mul_le_mul_of_nonneg_left h_ratio_le (abs_nonneg _)).trans_eq (mul_comm _ _)
  · have hSw0 : Sw = 0 :=
      le_antisymm (le_of_not_gt hpos) (Finset.sum_nonneg fun i _ ↦ hw_nonneg (y i))
    have hw0 : ∀ i : Fin N, w (y i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nonneg (y j)).mp hSw0 i (Finset.mem_univ i)
    have hSwg0 : Swg = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i]
    have h_lhs_eq : ∑ i : Fin N, selfNormWeight w y i * g (y i) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, g (y i) := by
      simp only [selfNormWeight_of_not_pos hpos, ← Finset.mul_sum]
    rw [h_lhs_eq]
    change |(N : ℝ)⁻¹ * ∑ i : Fin N, g (y i) - (N : ℝ)⁻¹ * Swg| ≤ M_g * |(N : ℝ)⁻¹ * Sw - 1|
    rw [hSw0, hSwg0, mul_zero, zero_sub, abs_neg, abs_one, mul_one, sub_zero,
      abs_mul, abs_of_pos (inv_pos.mpr hN)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (y i)|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |g (y i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, M_g :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hg_bdd (y i))
            (inv_nonneg.mpr hN.le)
      _ = M_g := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

private lemma pi_measureReal_abs_avg_sub_ge_le {N : ℕ} [NeZero N]
    {Q : Measure X} [IsProbabilityMeasure Q] {h : X → ℝ} (hh_meas : Measurable h)
    {a b : ℝ} (hab : a < b) (hh_bdd : ∀ x, h x ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N ↦ Q)).real
      {y : Fin N → X | t ≤ |(N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - ∫ x, h x ∂Q|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let μY := Measure.pi (fun _ : Fin N ↦ Q)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let m : ℝ := ∫ x, h x ∂Q
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = (b - a) ^ 2 / 4 := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_of_nonneg hba,
      NNReal.coe_ofNat]
    ring
  have h_subG_Q : HasSubgaussianMGF (fun x ↦ h x - m) c Q :=
    hasSubgaussianMGF_of_mem_Icc hh_meas.aemeasurable (Eventually.of_forall hh_bdd)
  have h_subG_pi : ∀ i : Fin N, HasSubgaussianMGF (fun y : Fin N → X ↦ h (y i) - m) c μY :=
    fun i ↦ HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (by rwa [(measurePreserving_eval (fun _ : Fin N ↦ Q) i).map_eq])
  have h_indep : iIndepFun (fun i (y : Fin N → X) ↦ h (y i) - m) μY :=
    iIndepFun_pi fun _ ↦ (hh_meas.sub measurable_const).aemeasurable
  have h_sum_c : (∑ _ : Fin N, c : ℝ) = (N : ℝ) * ((b - a) ^ 2 / 4) := by
    simp [hc_val]
  have h_exp_eq : -((N : ℝ) * t) ^ 2 / (2 * (∑ _ : Fin N, c : ℝ)) =
      -2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    rw [h_sum_c]; field_simp [hN.ne', (sub_ne_zero.mpr hab.ne)]; ring
  have h_upper : μY.real {y : Fin N → X | t ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m} ≤
      Real.exp (-2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    have h_set : {y : Fin N → X | t ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m} =
        {y : Fin N → X | (N : ℝ) * t ≤ ∑ i : Fin N, (h (y i) - m)} := by
      ext1 y
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      constructor
      · intro h1
        have h2 := (le_inv_mul_iff₀ hN).mp
          (by linarith : t + m ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i))
        linarith
      · intro h1
        have h2 : t + m ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, h (y i) :=
          (le_inv_mul_iff₀ hN).mpr (by linarith)
        linarith
    rw [h_set, ← h_exp_eq, ← NNReal.coe_sum]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep (s := Finset.univ)
      (fun i _ ↦ h_subG_pi i) (mul_nonneg hN.le ht)
  have h_lower : μY.real {y : Fin N → X | t ≤ -((N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m)} ≤
      Real.exp (-2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    have h_set : {y : Fin N → X | t ≤ -((N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m)} =
        {y : Fin N → X | (N : ℝ) * t ≤ ∑ i : Fin N, (-(h (y i) - m))} := by
      ext1 y
      simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      constructor
      · intro h1
        have h2 := (le_inv_mul_iff₀ hN).mp
          (by linarith : t - m ≤ (N : ℝ)⁻¹ * (-(∑ i : Fin N, h (y i))))
        linarith
      · intro h1
        have h2 : t - m ≤ (N : ℝ)⁻¹ * (-(∑ i : Fin N, h (y i))) :=
          (le_inv_mul_iff₀ hN).mpr (by linarith)
        linarith
    rw [h_set, ← h_exp_eq, ← NNReal.coe_sum]
    have h_indep_neg : iIndepFun (fun i (y : Fin N → X) ↦ -(h (y i) - m)) μY :=
      iIndepFun.comp h_indep (fun _ ↦ (- ·)) (fun _ ↦ measurable_neg)
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep_neg (s := Finset.univ)
      (fun i _ ↦ (h_subG_pi i).neg) (mul_nonneg hN.le ht)
  have h_sub : {y : Fin N → X | t ≤ |(N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m|} ⊆
      {y : Fin N → X | t ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m} ∪
      {y : Fin N → X | t ≤ -((N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m)} := by
    intro y hy
    rcases le_abs.mp (show t ≤ |(N : ℝ)⁻¹ * (∑ i : Fin N, h (y i)) - m| from hy) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  exact (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- **Proposition 3**: sub-Gaussian concentration bound for
the self-normalized importance sampling bias $\int \mathcal{K}_C \varphi \, \mathrm{d}\Pi^N_Y -
\int \varphi \, \mathrm{d}\pi$ under the multiplicative drift condition and bounded weights
$0 \le w(x) \le w_*$ (with Hoeffding interval-width denominator $8 \exp(2 B_R) w_*^2$). -/
theorem msc_bias_concentration (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {N M : ℕ} [NeZero N]
    {Q π : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure π]
    (hinv : P.Invariant π)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = π)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    {wStar : ℝ} (hw_le : ∀ x, w x ≤ wStar) (hwStar_pos : 0 < wStar)
    (hπ_eq : π = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφf : ∀ x, |φ x| ≤ f x)
    {ε : ℝ} (hε : 0 < ε) :
    (mscJointMeasure Q P hw_meas N M).real
      {ω | ε ≤ |∫ x, returnKernelOp P (driftSublevelSet f R) φ x
        ∂selfNormInitKernel hw_meas ω.1 - ∫ x, φ x ∂π|} ≤
      4 * Real.exp (-((N : ℝ) * ε ^ 2 * (1 - gammaR γ K R) ^ 2) /
        (8 * Real.exp (2 * multDriftConst V f γ K R) * wStar ^ 2)) := by
  let C := driftSublevelSet f R
  let g := returnKernelOp P C φ
  let B_R := multDriftConst V f γ K R
  let γ_R := gammaR γ K R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have hg_meas : Measurable g := measurable_returnKernelOp P hC hφ_meas
  have h1gR : 0 < 1 - γ_R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  let M_g : ℝ := Real.exp B_R / (1 - γ_R)
  have hM_g_pos : 0 < M_g := div_pos (Real.exp_pos _) h1gR
  have hg_bdd : ∀ x, |g x| ≤ M_g :=
    abs_returnKernelOp_le_div_multDriftConst hdrift hR_pos hR hV_bdd hφ_meas hφf
  have h_rep := (integral_returnKernelOp_eq_of_multDrift hdrift hR_pos hR hinv huniq
    hV_bdd hφ_meas hφf).2.2
  have h_mu_wg : ∫ x, w x * g x ∂Q = ∫ x, φ x ∂π := by
    rw [← h_rep, integral_withDensity_ofReal_helper hw_meas hw_nonneg hπ_eq]
  have h_mu_w : ∫ x, w x ∂Q = 1 := integral_weight_eq_one hw_meas hw_nonneg hπ_eq
  let E : Set (Fin N → X) :=
    {y | ε ≤ |∫ x, g x ∂selfNormInitKernel hw_meas y - ∫ x, φ x ∂π|}
  have hE_meas : MeasurableSet E := by
    have h_eq : (fun y : Fin N → X ↦ ∫ x, g x ∂selfNormInitKernel hw_meas y) =
        fun y ↦ ∑ i : Fin N, selfNormWeight w y i * g (y i) := by
      ext y
      exact integral_selfNormInitKernel_of_nonneg hw_meas (fun j ↦ hw_nonneg (y j))
        hg_meas.stronglyMeasurable
    have h_meas_int : Measurable fun y : Fin N → X ↦ ∫ x, g x ∂selfNormInitKernel hw_meas y := by
      rw [h_eq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_selfNormWeight hw_meas i).mul (hg_meas.comp (measurable_pi_apply i))
    exact measurableSet_le measurable_const (h_meas_int.sub measurable_const).norm
  have h_proj : (mscJointMeasure Q P hw_meas N M).real
      {ω | ε ≤ |∫ x, g x ∂selfNormInitKernel hw_meas ω.1 - ∫ x, φ x ∂π|} =
      (Measure.pi (fun _ : Fin N ↦ Q)).real E := by
    change (mscJointMeasure Q P hw_meas N M).real (Prod.fst ⁻¹' E) = _
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_fst hE_meas,
      mscJointMeasure_fst]
  rw [h_proj]
  let E₁ : Set (Fin N → X) :=
    {y | ε / (2 * M_g) ≤ |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i)) - ∫ x, w x ∂Q|}
  let E₂ : Set (Fin N → X) :=
    {y | ε / 2 ≤ |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i) * g (y i)) - ∫ x, w x * g x ∂Q|}
  have h_sub : E ⊆ E₁ ∪ E₂ := by
    intro y hy
    dsimp only [E, Set.mem_ofPred_eq] at hy
    rw [integral_selfNormInitKernel_of_nonneg hw_meas (fun j ↦ hw_nonneg (y j))
      hg_meas.stronglyMeasurable, ← h_mu_wg] at hy
    have h_decomp := abs_sum_selfNormWeight_sub_le hw_nonneg hg_bdd
      (∫ x, w x * g x ∂Q) y
    have h_sum_ge : ε ≤ M_g * |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i)) - 1| +
        |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i) * g (y i)) - ∫ x, w x * g x ∂Q| :=
      hy.trans h_decomp
    by_cases h1 : ε / 2 ≤ M_g * |(N : ℝ)⁻¹ * (∑ i : Fin N, w (y i)) - 1|
    · left; dsimp only [E₁, Set.mem_ofPred_eq]; rw [h_mu_w]
      exact (div_le_iff₀' (mul_pos zero_lt_two hM_g_pos)).mpr (by linarith)
    · right; dsimp only [E₂, Set.mem_ofPred_eq]; push Not at h1; linarith
  have h_bound1 : (Measure.pi (fun _ : Fin N ↦ Q)).real E₁ ≤
      2 * Real.exp (-((N : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) /
        (8 * Real.exp (2 * B_R) * wStar ^ 2)) := by
    refine (pi_measureReal_abs_avg_sub_ge_le hw_meas hwStar_pos
      (fun x ↦ ⟨hw_nonneg x, hw_le x⟩) (div_nonneg hε.le (by positivity))).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have h_simp : -2 * (N : ℝ) * (ε / (2 * M_g)) ^ 2 / (wStar - 0) ^ 2 =
        -((N : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) / (2 * Real.exp (2 * B_R) * wStar ^ 2) := by
      dsimp only [M_g]
      rw [show 2 * B_R = B_R + B_R by ring, Real.exp_add]
      field_simp [h1gR.ne', (Real.exp_pos B_R).ne', hwStar_pos.ne']
      ring
    rw [h_simp, neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hpos : 0 ≤ Real.exp (2 * B_R) * wStar ^ 2 := by positivity
    rw [mul_assoc 2, mul_assoc 8]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hpos
  have h_bound2 : (Measure.pi (fun _ : Fin N ↦ Q)).real E₂ ≤
      2 * Real.exp (-((N : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) /
        (8 * Real.exp (2 * B_R) * wStar ^ 2)) := by
    have hab : -(M_g * wStar) < M_g * wStar := by linarith [mul_pos hM_g_pos hwStar_pos]
    have h_wg_bdd : ∀ x, w x * g x ∈ Set.Icc (-(M_g * wStar)) (M_g * wStar) := fun x ↦ by
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (hw_nonneg x)]
      exact (mul_le_mul_of_nonneg_left (hg_bdd x) (hw_nonneg x)).trans
        ((mul_le_mul_of_nonneg_right (hw_le x) hM_g_pos.le).trans_eq (mul_comm _ _))
    refine (pi_measureReal_abs_avg_sub_ge_le (hw_meas.mul hg_meas) hab h_wg_bdd
      (by positivity)).trans_eq ?_
    congr 1
    dsimp only [M_g]
    rw [show 2 * B_R = B_R + B_R by ring, Real.exp_add]
    field_simp [h1gR.ne', (Real.exp_pos B_R).ne', hwStar_pos.ne']
    ring
  exact (measureReal_mono h_sub).trans ((measureReal_union_le E₁ E₂).trans (by linarith))

/-! ### 3. Sub-Gaussian return-sum concentration (Proposition 4) -/

private lemma exp_le_one_add_sq_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    let r : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t) + t ^ 2 / 2
    have hr_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivAt r (-t * Real.exp (-t) + t) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      convert (h1.mul h2).add h3 using 1
      ring
    have hr_mono : MonotoneOn r (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t ht ↦ (hr_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hr_deriv t ht).deriv]
      have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact le_of_lt ht
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hr0 : 1 ≤ r x := by
      simpa [r] using hr_mono (Set.mem_Ici.mpr le_rfl) hx hx
    have hmul := mul_le_mul_of_nonneg_right hr0 (Real.exp_nonneg x)
    dsimp only [r] at hmul
    rw [one_mul, add_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at hmul
    exact hmul
  · let h : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
    have hh_deriv : ∀ t ∈ interior (Set.Iic (0 : ℝ)),
        HasDerivAt h (1 + t - Real.exp t) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact (h1.add h2).sub (Real.hasDerivAt_exp t)
    have hh_anti : AntitoneOn h (Set.Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (by fun_prop)
        (fun t ht ↦ (hh_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hh_deriv t ht).deriv]
      linarith [Real.add_one_le_exp t]
    have hh0 : 0 ≤ h x := by
      simpa [h] using hh_anti hx (Set.mem_Iic.mpr le_rfl) hx
    dsimp only [h] at hh0
    nlinarith [sq_nonneg x, Real.one_le_exp (abs_nonneg x)]

private lemma exp_mul_le_one_add_sq_exp {lam : ℝ} (hlam : 0 ≤ lam) (u : ℝ) :
    Real.exp (lam * u) ≤ 1 + lam * u + lam ^ 2 * Real.exp ((1 + lam) * |u|) := by
  have h1 := exp_le_one_add_sq_exp_abs (lam * u)
  rw [abs_mul, abs_of_nonneg hlam] at h1
  have h2 : u ^ 2 / 2 ≤ Real.exp |u| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    linarith [abs_nonneg u]
  have h3 : (lam * u) ^ 2 / 2 * Real.exp (lam * |u|) ≤
      lam ^ 2 * Real.exp ((1 + lam) * |u|) := by
    have heq : (lam * u) ^ 2 / 2 * Real.exp (lam * |u|) =
        lam ^ 2 * ((u ^ 2 / 2) * Real.exp (lam * |u|)) := by ring
    rw [heq, show (1 + lam) * |u| = |u| + lam * |u| by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)) (sq_nonneg lam)
  linarith

private lemma single_chain_mgf_le (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {w : X → ℝ} (hw : Measurable w) {N : ℕ} [NeZero N] (y : Fin N → X)
    {lam : ℝ} (hlam : 0 < lam)
    {φ : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_bnd : ∀ x, |φ x| ≤ ((1 - gammaR γ K R) / (1 + lam)) * f x) :
    let C := driftSublevelSet f R
    let μ := markovChainLaw (selfNormInitKernel hw y) P
    let m_φ := ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw y
    Integrable (fun ω ↦ Real.exp (lam * (pathReturnSum C φ ω - m_φ))) μ ∧
    ∫ ω, Real.exp (lam * (pathReturnSum C φ ω - m_φ)) ∂μ ≤
      Real.exp (lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R)) := by
  intro C μ m_φ
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  obtain ⟨hint_Sφ, hint_eq_Sφ⟩ :=
    integral_pathReturnSum_initKernel hdrift hR_pos hR hw y hφ_meas hφ_bnd
  obtain ⟨hint_exp_f, hle_exp_f⟩ :=
    integral_exp_pathReturnSum_initKernel_le hdrift hR_pos hR hne hV_bdd hw y
  have h_exp_mf := exp_mul_integral_returnKernelOp_f_le hdrift hR_pos hR hne hV_bdd hw y
  let m_f : ℝ := ∫ x, returnKernelOp P C f x ∂selfNormInitKernel hw y
  have h_mf_abs : |m_φ| ≤ ((1 - gammaR γ K R) / (1 + lam)) * m_f := by
    have h_pt : ∀ x, |returnKernelOp P C φ x| ≤
        ((1 - gammaR γ K R) / (1 + lam)) * returnKernelOp P C f x := fun x ↦ by
      have hpos : 0 < (1 + lam) / (1 - gammaR γ K R) := div_pos (by linarith) h1gR
      have h_scale : |returnKernelOp P C (fun z ↦ ((1 + lam) / (1 - gammaR γ K R)) * φ z) x| ≤
          returnKernelOp P C f x := by
        refine returnKernelOp_abs_le_of_multDrift hdrift hR_pos hR (measurable_const.mul hφ_meas)
          (fun z ↦ ?_) x
        dsimp only [Pi.mul_apply]
        rw [abs_mul, abs_of_pos hpos, div_mul_eq_mul_div, div_le_iff₀ h1gR]
        have h1 := hφ_bnd z
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + lam)] at h1
        linarith
      rw [returnKernelOp_smul, abs_mul, abs_of_pos hpos, div_mul_eq_mul_div,
        div_le_iff₀ h1gR] at h_scale
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + lam)]
      linarith
    have hint_Kf : Integrable (returnKernelOp P C f) (selfNormInitKernel hw y) := by
      rw [selfNormInitKernel_eq_sum hw y]
      exact integrable_finsetSum_measure.mpr fun i _ ↦
        (integrable_dirac' (measurable_returnKernelOp P hC hdrift.measurable_f).stronglyMeasurable
          (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hint_Kφ : Integrable (returnKernelOp P C φ) (selfNormInitKernel hw y) := by
      rw [selfNormInitKernel_eq_sum hw y]
      exact integrable_finsetSum_measure.mpr fun i _ ↦
        (integrable_dirac' (measurable_returnKernelOp P hC hφ_meas).stronglyMeasurable
          (by simp)).smul_measure ENNReal.ofReal_ne_top
    calc |m_φ| ≤ ∫ x, |returnKernelOp P C φ x| ∂selfNormInitKernel hw y :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, ((1 - gammaR γ K R) / (1 + lam)) * returnKernelOp P C f x
            ∂selfNormInitKernel hw y :=
          integral_mono hint_Kφ.norm (hint_Kf.const_mul _) h_pt
      _ = ((1 - gammaR γ K R) / (1 + lam)) * m_f := integral_const_mul _ _
  have h_ae_u : ∀ᵐ ω ∂μ, (1 + lam) * |pathReturnSum C φ ω - m_φ| ≤
      (1 - gammaR γ K R) * pathReturnSum C f ω + (1 - gammaR γ K R) * m_f := by
    dsimp only [μ]
    rw [markovChainLaw_selfNormInitKernel_eq_sum hw y, ae_finsetSum_measure_iff]
    intro i _
    rw [ae_iff, smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← ae_iff]
    by_cases hyi : y i ∈ C
    · filter_upwards [ae_firstReturnTime_lt_top_of_multDrift hdrift hR_pos hR hyi] with ω hτ
      have hS_abs : |pathReturnSum C φ ω| ≤
          ((1 - gammaR γ K R) / (1 + lam)) * pathReturnSum C f ω :=
        (abs_pathReturnSum_le_of_lt_top φ hτ).trans
          ((pathReturnSum_mono_of_lt_top hφ_bnd hτ).trans_eq
            (pathReturnSum_smul C ((1 - gammaR γ K R) / (1 + lam)) f ω))
      have h_abs_u : |pathReturnSum C φ ω - m_φ| ≤
          ((1 - gammaR γ K R) / (1 + lam)) * pathReturnSum C f ω +
          ((1 - gammaR γ K R) / (1 + lam)) * m_f :=
        (abs_sub _ _).trans (add_le_add hS_abs h_mf_abs)
      have h_mul := mul_le_mul_of_nonneg_left h_abs_u (by linarith : 0 ≤ 1 + lam)
      exact h_mul.trans_eq (by field_simp [(by linarith : (1 + lam) ≠ 0)])
    · have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (y i)) P, ω 0 ∉ C := by
        rw [ae_iff]
        have hset : {a : ℕ → X | ¬a 0 ∉ C} = (fun ω : ℕ → X ↦ ω 0) ⁻¹' C := by ext a; simp
        rw [hset, ← Measure.map_apply (measurable_pi_apply 0) hC,
          markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC]
        simp [hyi]
      filter_upwards [h0] with ω hω
      rw [pathReturnSum_of_notMem hω, pathReturnSum_of_notMem hω, zero_sub, abs_neg,
        mul_zero, zero_add]
      have h_mul := mul_le_mul_of_nonneg_left h_mf_abs (by linarith : 0 ≤ 1 + lam)
      exact h_mul.trans_eq (by field_simp [(by linarith : (1 + lam) ≠ 0)])
  let rhs : (ℕ → X) → ℝ := fun ω ↦ 1 + lam * (pathReturnSum C φ ω - m_φ) +
    lam ^ 2 * Real.exp ((1 - gammaR γ K R) * m_f) *
      Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω)
  have hint_rhs : Integrable rhs μ :=
    ((integrable_const (1 : ℝ)).add ((hint_Sφ.sub (integrable_const m_φ)).const_mul lam)).add
      (hint_exp_f.const_mul _)
  have h_ae_le : ∀ᵐ ω ∂μ, Real.exp (lam * (pathReturnSum C φ ω - m_φ)) ≤ rhs ω := by
    filter_upwards [h_ae_u] with ω hω
    calc Real.exp (lam * (pathReturnSum C φ ω - m_φ))
        ≤ 1 + lam * (pathReturnSum C φ ω - m_φ) +
            lam ^ 2 * Real.exp ((1 + lam) * |pathReturnSum C φ ω - m_φ|) :=
          exp_mul_le_one_add_sq_exp hlam.le _
      _ ≤ rhs ω := by
          dsimp only [rhs]
          refine add_le_add le_rfl ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
  have hint_lhs : Integrable (fun ω ↦ Real.exp (lam * (pathReturnSum C φ ω - m_φ))) μ :=
    hint_rhs.mono'
      (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_pathReturnSum hC hφ_meas).sub measurable_const))).aestronglyMeasurable
      (h_ae_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hω)
  refine ⟨hint_lhs, ?_⟩
  have h_int_rhs : ∫ ω, rhs ω ∂μ = 1 + lam ^ 2 * Real.exp ((1 - gammaR γ K R) * m_f) *
      ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω) ∂μ := by
    have h_int1 : Integrable (fun ω ↦ 1 + lam * (pathReturnSum C φ ω - m_φ)) μ :=
      (integrable_const (1 : ℝ)).add ((hint_Sφ.sub (integrable_const m_φ)).const_mul lam)
    dsimp only [rhs]
    rw [integral_add h_int1 (hint_exp_f.const_mul _)]
    have h_int1_val : ∫ ω, (1 + lam * (pathReturnSum C φ ω - m_φ)) ∂μ = 1 := by
      dsimp only [μ, C]
      have h_lin : ∫ ω, (1 + lam * (pathReturnSum (driftSublevelSet f R) φ ω - m_φ))
          ∂markovChainLaw (selfNormInitKernel hw y) P =
          ∫ _, (1 : ℝ) ∂markovChainLaw (selfNormInitKernel hw y) P +
          ∫ ω, lam * (pathReturnSum (driftSublevelSet f R) φ ω - m_φ)
            ∂markovChainLaw (selfNormInitKernel hw y) P :=
        integral_add (integrable_const (1 : ℝ))
          ((hint_Sφ.sub (integrable_const m_φ)).const_mul lam)
      have h_sub_int : ∫ ω, (pathReturnSum (driftSublevelSet f R) φ ω - m_φ)
          ∂markovChainLaw (selfNormInitKernel hw y) P =
          ∫ ω, pathReturnSum (driftSublevelSet f R) φ ω
            ∂markovChainLaw (selfNormInitKernel hw y) P -
          ∫ _, m_φ ∂markovChainLaw (selfNormInitKernel hw y) P :=
        integral_sub hint_Sφ (integrable_const m_φ)
      rw [h_lin, integral_const, probReal_univ, one_smul, integral_const_mul,
        h_sub_int, integral_const, probReal_univ, one_smul,
        hint_eq_Sφ, sub_self, mul_zero, add_zero]
    rw [h_int1_val, integral_const_mul]
  calc ∫ ω, Real.exp (lam * (pathReturnSum C φ ω - m_φ)) ∂μ
      ≤ ∫ ω, rhs ω ∂μ := integral_mono_ae hint_lhs hint_rhs h_ae_le
    _ = 1 + lam ^ 2 * Real.exp ((1 - gammaR γ K R) * m_f) *
          ∫ ω, Real.exp ((1 - gammaR γ K R) * pathReturnSum C f ω) ∂μ := h_int_rhs
    _ ≤ 1 + lam ^ 2 * Real.exp (multDriftConst V f γ K R) *
          Real.exp (multDriftConst V f γ K R) := by
        gcongr
    _ = 1 + lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R) := by
        rw [mul_assoc, ← Real.exp_add, two_mul]
    _ ≤ Real.exp (lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R)) := by
        linarith [Real.add_one_le_exp (lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R))]

private lemma integrable_pi_prod_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ) :
    ∀ M : ℕ, Integrable (fun xs : Fin M → Ω ↦ ∏ m : Fin M, g (xs m))
      (Measure.pi (fun _ : Fin M ↦ μ))
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const 1
  | M + 1 => by
    have ih := integrable_pi_prod_nonneg hg_meas hg_nonneg hg_int M
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ) 0
    have hprod_int : Integrable (fun p : Ω × (Fin M → Ω) ↦ g p.1 * ∏ m : Fin M, g (p.2 m))
        (μ.prod (Measure.pi (fun _ : Fin M ↦ μ))) :=
      hg_int.mul_prod ih
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Ω) 0).measurableEmbedding).mpr
      hprod_int
    convert hcomp using 1
    ext xs
    simp [Fin.prod_univ_succ, Fin.tail]

private lemma pi_chain_one_sided_chernoff (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {w : X → ℝ} (hw : Measurable w) {N M : ℕ} [NeZero N] [NeZero M] (y : Fin N → X)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψf : ∀ x, |ψ x| ≤ f x)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    (Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw y) P)).real
      {xs : Fin M → ℕ → X | ε ≤ mscEstimator (driftSublevelSet f R) ψ M xs -
        ∫ x, returnKernelOp P (driftSublevelSet f R) ψ x ∂selfNormInitKernel hw y} ≤
      Real.exp (-lam * (M : ℝ) * ((1 - gammaR γ K R) / (1 + lam)) * ε +
        (M : ℝ) * lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R)) := by
  let C := driftSublevelSet f R
  let μ := markovChainLaw (selfNormInitKernel hw y) P
  let Pi_y := Measure.pi (fun _ : Fin M ↦ μ)
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR : 0 < 1 - gammaR γ K R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  let c_lam : ℝ := (1 - gammaR γ K R) / (1 + lam)
  have hc_pos : 0 < c_lam := div_pos h1gR (by linarith)
  let φ : X → ℝ := fun x ↦ c_lam * ψ x
  have hφ_meas : Measurable φ := measurable_const.mul hψ_meas
  have hφ_bnd : ∀ x, |φ x| ≤ c_lam * f x := fun x ↦ by
    rw [abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (hψf x) hc_pos.le
  let m_φ : ℝ := ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw y
  obtain ⟨hint_mgf, hle_mgf⟩ :=
    single_chain_mgf_le hdrift hR_pos hR hne hV_bdd hw y hlam hφ_meas hφ_bnd
  let g_mgf : (ℕ → X) → ℝ := fun ω ↦ Real.exp (lam * (pathReturnSum C φ ω - m_φ))
  have hg_meas : Measurable g_mgf :=
    Real.measurable_exp.comp (measurable_const.mul
      ((measurable_pathReturnSum hC hφ_meas).sub measurable_const))
  have hprod_int : Integrable (fun xs : Fin M → ℕ → X ↦ ∏ m : Fin M, g_mgf (xs m)) Pi_y :=
    integrable_pi_prod_nonneg hg_meas (fun _ ↦ Real.exp_nonneg _) hint_mgf M
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let thresh : ℝ := Real.exp (lam * (M : ℝ) * c_lam * ε)
  have hthresh_pos : 0 < thresh := Real.exp_pos _
  have h_sub : {xs : Fin M → ℕ → X | ε ≤ mscEstimator C ψ M xs -
      ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw y} ⊆
      {xs : Fin M → ℕ → X | thresh ≤ ∏ m : Fin M, g_mgf (xs m)} := by
    intro xs hxs
    dsimp only [Set.mem_ofPred_eq, thresh, g_mgf]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have h_scale : c_lam * ε ≤ mscEstimator C φ M xs - m_φ := by
      have h1 : mscEstimator C φ M xs = c_lam * mscEstimator C ψ M xs :=
        mscEstimator_smul C c_lam ψ M xs
      have h2 : m_φ = c_lam * ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw y := by
        dsimp only [m_φ, φ]
        simp_rw [returnKernelOp_smul]
        exact integral_const_mul _ _
      rw [h1, h2, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hxs hc_pos.le
    have h_sum_eq : ∑ m : Fin M, (pathReturnSum C φ (xs m) - m_φ) =
        (M : ℝ) * (mscEstimator C φ M xs - m_φ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mscEstimator_def]
      field_simp [hM.ne']
    rw [← Finset.mul_sum, h_sum_eq]
    calc lam * (M : ℝ) * c_lam * ε = (lam * (M : ℝ)) * (c_lam * ε) := by ring
      _ ≤ (lam * (M : ℝ)) * (mscEstimator C φ M xs - m_φ) :=
          mul_le_mul_of_nonneg_left h_scale (mul_nonneg hlam.le hM.le)
      _ = lam * ((M : ℝ) * (mscEstimator C φ M xs - m_φ)) := by ring
  have h_markov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun xs ↦ Finset.prod_nonneg fun m _ ↦ Real.exp_nonneg _)
    hprod_int thresh
  have h_prod_int_eq : ∫ xs : Fin M → ℕ → X, ∏ m : Fin M, g_mgf (xs m) ∂Pi_y =
      (∫ ω, g_mgf ω ∂μ) ^ M := by
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
  calc Pi_y.real {xs : Fin M → ℕ → X | ε ≤ mscEstimator C ψ M xs -
          ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw y}
      ≤ Pi_y.real {xs : Fin M → ℕ → X | thresh ≤ ∏ m : Fin M, g_mgf (xs m)} :=
        measureReal_mono h_sub
    _ ≤ (∫ xs : Fin M → ℕ → X, ∏ m : Fin M, g_mgf (xs m) ∂Pi_y) / thresh :=
        (le_div_iff₀' hthresh_pos).mpr h_markov
    _ ≤ (Real.exp (lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R))) ^ M / thresh := by
        rw [h_prod_int_eq]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.exp_nonneg _) hle_mgf M)
          hthresh_pos.le
    _ = Real.exp (-lam * (M : ℝ) * c_lam * ε +
          (M : ℝ) * lam ^ 2 * Real.exp (2 * multDriftConst V f γ K R)) := by
        dsimp only [thresh]
        rw [← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1; ring

private lemma exists_chernoff_lambda {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_lt : c₀ < 3 / 4) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧ lam * (1 + lam) = c₀ := by
  let s : ℝ := Real.sqrt (1 + 4 * c₀)
  refine ⟨(-1 + s) / 2, ?_, ?_, ?_⟩
  · have hs1 : 1 < s := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  · have hs2 : s < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    linarith
  · have hsq : s ^ 2 = 1 + 4 * c₀ := Real.sq_sqrt (by linarith)
    nlinarith

/-- **Proposition 4**: Chernoff sub-Gaussian concentration bound
for the conditional Monte Carlo return-sum average $M^{-1} \sum_{m=1}^M S^m_{\tau_C}(\psi) -
\int \mathcal{K}_C \psi \, \mathrm{d}\Pi^N_Y$ under the multiplicative drift condition. -/
theorem msc_variance_concentration (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {N M : ℕ} [NeZero N] [NeZero M]
    {Q : Measure X} [IsProbabilityMeasure Q]
    {w : X → ℝ} (hw_meas : Measurable w)
    (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {ψ : X → ℝ} (hψ_meas : Measurable ψ) (hψf : ∀ x, |ψ x| ≤ f x)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (mscJointMeasure Q P hw_meas N M).real
      {ω | ε ≤ |mscJointEstimator (driftSublevelSet f R) ψ N M ω -
        ∫ x, returnKernelOp P (driftSublevelSet f R) ψ x
          ∂selfNormInitKernel hw_meas ω.1|} ≤
      2 * Real.exp (-((M : ℝ) * ε ^ 2 * (1 - gammaR γ K R) ^ 2) /
        (9 * Real.exp (2 * multDriftConst V f γ K R))) := by
  let C := driftSublevelSet f R
  let B_R := multDriftConst V f γ K R
  let γ_R := gammaR γ K R
  have hC : MeasurableSet C := measurableSet_driftSublevelSet hdrift.measurable_f R
  have h1gR : 0 < 1 - γ_R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  have h1gR_lt : 1 - γ_R < 1 := by
    dsimp only [γ_R]
    rw [gammaR_def]
    have hKR : 0 ≤ K / R := div_nonneg hdrift.K_nonneg hR_pos.le
    linarith [hdrift.gamma_pos]
  have h_one_le_exp : 1 ≤ Real.exp B_R :=
    one_le_exp_multDriftConst hdrift hR_pos hR hne hV_bdd
  have hBR_nonneg : 0 ≤ B_R := Real.exp_le_exp.mp (by simpa using h_one_le_exp)
  let c₀ : ℝ := (1 - γ_R) * ε * Real.exp (-2 * B_R) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_lt : c₀ < 3 / 4 := by
    have hexp_le : Real.exp (-2 * B_R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : (1 - γ_R) * ε < 1 := by nlinarith
    have h2 : (1 - γ_R) * ε * Real.exp (-2 * B_R) ≤ (1 - γ_R) * ε * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    dsimp only [c₀]
    linarith
  obtain ⟨lam, hlam_pos, hlam_lt, hlam_eq⟩ := exists_chernoff_lambda hc₀_pos hc₀_lt
  have h_exp_ub : -lam * (M : ℝ) * ((1 - γ_R) / (1 + lam)) * ε +
      (M : ℝ) * lam ^ 2 * Real.exp (2 * B_R) ≤
      -((M : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) / (9 * Real.exp (2 * B_R)) := by
    have h1lam : 0 < 1 + lam := by linarith
    have hexp_pos : 0 < Real.exp (2 * B_R) := Real.exp_pos _
    have hlam_val : lam = (1 - γ_R) * ε * Real.exp (-2 * B_R) / (2 * (1 + lam)) := by
      have h1 : lam * (1 + lam) = c₀ := hlam_eq
      dsimp only [c₀] at h1
      rw [eq_div_iff (by positivity)]
      linarith
    have h_alg : -lam * (M : ℝ) * ((1 - γ_R) / (1 + lam)) * ε +
        (M : ℝ) * lam ^ 2 * Real.exp (2 * B_R) =
        -((M : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) / (4 * (1 + lam) ^ 2 * Real.exp (2 * B_R)) := by
      calc -lam * (M : ℝ) * ((1 - γ_R) / (1 + lam)) * ε +
              (M : ℝ) * lam ^ 2 * Real.exp (2 * B_R)
          = -((1 - γ_R) * ε * Real.exp (-2 * B_R) / (2 * (1 + lam))) * (M : ℝ) *
              ((1 - γ_R) / (1 + lam)) * ε +
            (M : ℝ) * ((1 - γ_R) * ε * Real.exp (-2 * B_R) / (2 * (1 + lam))) ^ 2 *
              Real.exp (2 * B_R) := by nth_rw 1 3 [hlam_val]
        _ = -((M : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) / (4 * (1 + lam) ^ 2 * Real.exp (2 * B_R)) := by
            rw [show -2 * B_R = -(2 * B_R) by ring, Real.exp_neg]
            field_simp [h1lam.ne', hexp_pos.ne']
            ring
    rw [h_alg, neg_div, neg_div, neg_le_neg_iff]
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h_sq : 4 * (1 + lam) ^ 2 ≤ 9 := by nlinarith
    exact mul_le_mul_of_nonneg_right h_sq hexp_pos.le
  have h_fiber : ∀ y : Fin N → X,
      (mscChainsKernel P hw_meas N M y).real
        {xs : Fin M → ℕ → X | ε ≤ |mscEstimator C ψ M xs -
          ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas y|} ≤
        2 * Real.exp (-((M : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) / (9 * Real.exp (2 * B_R))) := by
    intro y
    rw [mscChainsKernel_apply]
    let Pi_y := Measure.pi (fun _ : Fin M ↦ markovChainLaw (selfNormInitKernel hw_meas y) P)
    have h_up := pi_chain_one_sided_chernoff (N := N) (M := M) hdrift hR_pos hR hne hV_bdd hw_meas y
      hψ_meas hψf hlam_pos ε
    have h_dn := pi_chain_one_sided_chernoff (N := N) (M := M) hdrift hR_pos hR hne hV_bdd hw_meas y
      (ψ := fun x ↦ -ψ x) hψ_meas.neg (fun x ↦ by simpa using hψf x) hlam_pos ε
    have h_dn_eq : {xs : Fin M → ℕ → X | ε ≤ mscEstimator C (fun x ↦ -ψ x) M xs -
        ∫ x, returnKernelOp P C (fun x ↦ -ψ x) x ∂selfNormInitKernel hw_meas y} =
        {xs : Fin M → ℕ → X | ε ≤ -(mscEstimator C ψ M xs -
          ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas y)} := by
      ext1 xs
      dsimp only [Set.mem_ofPred_eq]
      simp only [mscEstimator_def, pathReturnSum_neg,
        Finset.sum_neg_distrib, mul_neg, returnKernelOp_def]
      have h_int_neg : ∫ x, (if x ∈ C then ∫ ω, -pathReturnSum C ψ ω
          ∂markovChainLaw (Measure.dirac x) P else 0) ∂selfNormInitKernel hw_meas y =
          -(∫ x, (if x ∈ C then ∫ ω, pathReturnSum C ψ ω
            ∂markovChainLaw (Measure.dirac x) P else 0) ∂selfNormInitKernel hw_meas y) := by
        rw [← integral_neg]; congr 1; ext x; split_ifs <;> simp [integral_neg]
      rw [h_int_neg]
      constructor <;> intro h <;> linarith
    rw [h_dn_eq] at h_dn
    have h_sub : {xs : Fin M → ℕ → X | ε ≤ |mscEstimator C ψ M xs -
        ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas y|} ⊆
        {xs : Fin M → ℕ → X | ε ≤ mscEstimator C ψ M xs -
          ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas y} ∪
        {xs : Fin M → ℕ → X | ε ≤ -(mscEstimator C ψ M xs -
          ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas y)} := by
      intro xs hxs
      rcases le_abs.mp (show ε ≤ |mscEstimator C ψ M xs -
          ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas y| from hxs) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    exact (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans
      (by linarith [h_up.trans (Real.exp_le_exp.mpr h_exp_ub),
        h_dn.trans (Real.exp_le_exp.mpr h_exp_ub)]))
  let S : Set ((Fin N → X) × (Fin M → ℕ → X)) :=
    {ω | ε ≤ |mscJointEstimator C ψ N M ω -
      ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas ω.1|}
  have hS_meas : MeasurableSet S := by
    have h_meas1 : Measurable (mscJointEstimator C ψ N M) :=
      measurable_mscJointEstimator hC hψ_meas N M
    have h_meas2 : Measurable fun ω : (Fin N → X) × (Fin M → ℕ → X) ↦
        ∫ x, returnKernelOp P C ψ x ∂selfNormInitKernel hw_meas ω.1 :=
      ((measurable_returnKernelOp P hC hψ_meas).stronglyMeasurable.integral_kernel
        (κ := selfNormInitKernel hw_meas)).measurable.comp measurable_fst
    exact measurableSet_le measurable_const (h_meas1.sub h_meas2).norm
  let B_bound : ℝ :=
    2 * Real.exp (-((M : ℝ) * ε ^ 2 * (1 - γ_R) ^ 2) / (9 * Real.exp (2 * B_R)))
  have hB_nonneg : 0 ≤ B_bound := by positivity
  rw [measureReal_def, mscJointMeasure_def, Measure.compProd_apply hS_meas]
  refine (ENNReal.toReal_le_of_le_ofReal hB_nonneg ?_)
  calc ∫⁻ y, mscChainsKernel P hw_meas N M y (Prod.mk y ⁻¹' S)
          ∂Measure.pi (fun _ : Fin N ↦ Q)
      ≤ ∫⁻ _, ENNReal.ofReal B_bound ∂Measure.pi (fun _ : Fin N ↦ Q) :=
        lintegral_mono fun y ↦ by
          have hy := h_fiber y
          rw [measureReal_def] at hy
          exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hy)
    _ = ENNReal.ofReal B_bound := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ### 4. Joint concentration bound under multiplicative drift (Theorem 4) -/

/-- **Theorem 4**: joint non-asymptotic concentration bound
for the MSC estimator $M^{-1} \sum_{m=1}^M S^m_{\tau_C}(\varphi)$ around $\int \varphi \,
\mathrm{d}\pi$ under the multiplicative drift condition and uniformly bounded importance
weights (with Hoeffding interval-width denominator $4 w_*^2$ in the $N$-rate). -/
theorem msc_mult_concentration (hdrift : MultDriftCondition P V f γ K)
    (hR_pos : 0 < R) (hR : K / (1 - γ) < R) {N M : ℕ} [NeZero N] [NeZero M]
    {Q π : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure π]
    (hinv : P.Invariant π)
    (huniq : ∀ μ : Measure X, IsProbabilityMeasure μ → P.Invariant μ → μ = π)
    {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    {wStar : ℝ} (hw_le : ∀ x, w x ≤ wStar) (hwStar_pos : 0 < wStar)
    (hπ_eq : π = Q.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hne : (driftSublevelSet f R).Nonempty)
    (hV_bdd : ∃ M_V, ∀ x ∈ driftSublevelSet f R, V x ≤ M_V)
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφf : ∀ x, |φ x| ≤ f x)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (mscJointMeasure Q P hw_meas N M).real
      {ω | ε ≤ |mscJointEstimator (driftSublevelSet f R) φ N M ω - ∫ x, φ x ∂π|} ≤
      6 * Real.exp (-(ε ^ 2 * (1 - gammaR γ K R) ^ 2 *
        min (2 * (M : ℝ) / 9) ((N : ℝ) / (4 * wStar ^ 2))) /
        (8 * Real.exp (2 * multDriftConst V f γ K R))) := by
  let C := driftSublevelSet f R
  let γ_R := gammaR γ K R
  let B_R := multDriftConst V f γ K R
  have h1gR : 0 < 1 - γ_R := one_sub_gammaR_pos hdrift.gamma_lt_one hR_pos hR
  have h_sub : {ω : (Fin N → X) × (Fin M → ℕ → X) |
      ε ≤ |mscJointEstimator C φ N M ω - ∫ x, φ x ∂π|} ⊆
      {ω | ε / 2 ≤ |mscJointEstimator C φ N M ω -
        ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1|} ∪
      {ω | ε / 2 ≤ |∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 -
        ∫ x, φ x ∂π|} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω
    have htri := abs_sub_le (mscJointEstimator C φ N M ω)
      (∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1) (∫ x, φ x ∂π)
    by_cases h1 : ε / 2 ≤ |mscJointEstimator C φ N M ω -
        ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1|
    · exact Or.inl h1
    · exact Or.inr (show ε / 2 ≤ |∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 -
        ∫ x, φ x ∂π| by linarith)
  have h_var := msc_variance_concentration (N := N) (M := M) (Q := Q) hdrift hR_pos hR hw_meas
    hne hV_bdd hφ_meas hφf (half_pos hε_pos) (half_lt_self hε_pos |>.trans hε_lt)
  have h_bias := msc_bias_concentration (N := N) (M := M) (Q := Q) hdrift hR_pos hR hinv huniq
    hw_meas hw_nonneg hw_le hwStar_pos hπ_eq hV_bdd hφ_meas hφf (half_pos hε_pos)
  have h_exp_var : -((M : ℝ) * (ε / 2) ^ 2 * (1 - γ_R) ^ 2) / (9 * Real.exp (2 * B_R)) ≤
      -(ε ^ 2 * (1 - γ_R) ^ 2 * min (2 * (M : ℝ) / 9) ((N : ℝ) / (4 * wStar ^ 2))) /
        (8 * Real.exp (2 * B_R)) := by
    have heq : -((M : ℝ) * (ε / 2) ^ 2 * (1 - γ_R) ^ 2) / (9 * Real.exp (2 * B_R)) =
        -(ε ^ 2 * (1 - γ_R) ^ 2 * (2 * (M : ℝ) / 9)) / (8 * Real.exp (2 * B_R)) := by
      field_simp [(Real.exp_pos (2 * B_R)).ne']; ring
    rw [heq, neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have h_exp_bias : -((N : ℝ) * (ε / 2) ^ 2 * (1 - γ_R) ^ 2) /
      (8 * Real.exp (2 * B_R) * wStar ^ 2) ≤
      -(ε ^ 2 * (1 - γ_R) ^ 2 * min (2 * (M : ℝ) / 9) ((N : ℝ) / (4 * wStar ^ 2))) /
        (8 * Real.exp (2 * B_R)) := by
    have heq : -((N : ℝ) * (ε / 2) ^ 2 * (1 - γ_R) ^ 2) /
        (8 * Real.exp (2 * B_R) * wStar ^ 2) =
        -(ε ^ 2 * (1 - γ_R) ^ 2 * ((N : ℝ) / (4 * wStar ^ 2))) / (8 * Real.exp (2 * B_R)) := by
      field_simp [(Real.exp_pos (2 * B_R)).ne', hwStar_pos.ne']; ring
    rw [heq, neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  calc (mscJointMeasure Q P hw_meas N M).real
        {ω | ε ≤ |mscJointEstimator C φ N M ω - ∫ x, φ x ∂π|}
      ≤ (mscJointMeasure Q P hw_meas N M).real
          {ω | ε / 2 ≤ |mscJointEstimator C φ N M ω -
            ∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1|} +
        (mscJointMeasure Q P hw_meas N M).real
          {ω | ε / 2 ≤ |∫ x, returnKernelOp P C φ x ∂selfNormInitKernel hw_meas ω.1 -
            ∫ x, φ x ∂π|} :=
        (measureReal_mono h_sub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-((M : ℝ) * (ε / 2) ^ 2 * (1 - γ_R) ^ 2) / (9 * Real.exp (2 * B_R))) +
        4 * Real.exp (-((N : ℝ) * (ε / 2) ^ 2 * (1 - γ_R) ^ 2) /
          (8 * Real.exp (2 * B_R) * wStar ^ 2)) :=
        add_le_add h_var h_bias
    _ ≤ 2 * Real.exp (-(ε ^ 2 * (1 - γ_R) ^ 2 *
          min (2 * (M : ℝ) / 9) ((N : ℝ) / (4 * wStar ^ 2))) / (8 * Real.exp (2 * B_R))) +
        4 * Real.exp (-(ε ^ 2 * (1 - γ_R) ^ 2 *
          min (2 * (M : ℝ) / 9) ((N : ℝ) / (4 * wStar ^ 2))) / (8 * Real.exp (2 * B_R))) :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_var) zero_le_two)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_bias) (by norm_num))
    _ = 6 * Real.exp (-(ε ^ 2 * (1 - γ_R) ^ 2 *
          min (2 * (M : ℝ) / 9) ((N : ℝ) / (4 * wStar ^ 2))) / (8 * Real.exp (2 * B_R))) := by
        ring

end ConcentrationMult
end Papers.arxiv_2401_17963
end
