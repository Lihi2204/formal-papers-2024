module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02413.Defs
public import Mathlib.Probability.ConditionalExpectation

/-!
# Loopless-SVRG and SAGA Estimators for Forward-Reflected Operators

This module formalizes the loopless-SVRG estimator and the without-replacement two-batch SAGA
estimator for the forward-reflected operator difference $S^k = G x^k - \gamma_k G x^{k-1}$ in
Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding
Problems* (`arXiv:2406.02413v4`), proving their conditional unbiasedness, conditional variance
bounds, and coupled $(1 - \gamma_k)^{-2}$ variance-reduction recursions.

## Main declarations

- `svrgRef`, `svrgSTilde`, `svrgDelta`, `svrgRho`, `svrgTheta`, `svrgThetaHat`: loopless-SVRG
  reference sequence $w^k$, stochastic estimator $\widetilde{S}^k$, variance proxy $\Delta_k$,
  and variance-reduction parameters.
- `IsLooplessSVRG`: stochastic sampling assumptions for loopless-SVRG (Bernoulli reference switch
  and independent uniform without-replacement mini-batch).
- `le_SVRG_estimator_eqs`, `isVarianceReducedEstimator_svrg`: conditional unbiasedness, variance
  dominance, recursion (`eq:SVRG_vr_properties`), and instantiation of
  `IsVarianceReducedEstimator` (`le:SVRG_estimator`).
- `sagaTable`, `sagaSTilde`, `sagaDelta`, `sagaRho`, `sagaTheta`, `sagaThetaHat`: SAGA component
  table $\widehat{G}^k_i$, stochastic estimator $\widetilde{S}^k$, variance proxy $\Delta_k$, and
  variance-reduction parameters.
- `IsTwoBatchSAGA`: repaired two-batch without-replacement SAGA sampling assumptions (independent
  table-refresh batch $\widehat{\mathcal{B}}_k$ and evaluation batch $\mathcal{B}_k$).
- `le_SAGA_estimator_eqs`, `isVarianceReducedEstimator_saga`: conditional unbiasedness, variance
  dominance, recursion (`eq:SAGA_vr_properties`), and instantiation of
  `IsVarianceReducedEstimator` (`le:SAGA_estimator`).

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex`, `subsec:SVRG_estimator` (`eq:SVRG_estimator`, `eq:SG_estimator_w`,
  `eq:SVRG_Deltak`, `eq:SVRG_vr_properties`, `le:SVRG_estimator`, `apdx:le:SVRG_estimator`) and
  `subsec:SAGA_estimator` (`eq:SAGA_estimator`, `eq:SAGA_ref_points`, `eq:SAGA_Deltak`,
  `eq:SAGA_vr_properties`, `le:SAGA_estimator`, `apdx:le:SAGA_estimator`).
-/

namespace Papers.arxiv_2406_02413

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace

public section

/-! ### Private Conditional Expectation and Young Inequality Helpers -/

section PrivateHelpers

private lemma indicator_eq_mem_sum {Ω α E : Type*} [DecidableEq α] [AddCommMonoid E]
    [Module ℝ E] {S : Finset α} {B : Ω → α} (hB : ∀ ω, B ω ∈ S) (f : α → Ω → E) (ω : Ω) :
    f (B ω) ω = ∑ a ∈ S, (if B ω = a then (1 : ℝ) else 0) • f a ω := by
  rw [← Finset.add_sum_erase _ _ (hB ω),
    Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1.symm]]; simp

private lemma indicator_const_one_eq {Ω α : Type*} [DecidableEq α] (B : Ω → α) (a : α) :
    (fun ω ↦ if B ω = a then (1 : ℝ) else 0) = {ω | B ω = a}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω; by_cases h : B ω = a <;> simp [h]

private lemma integrable_indicator_smul_of_measurableSet {Ω α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B : Ω → α} {a : α} (hBa : MeasurableSet {ω | B ω = a}) {g : Ω → E} (hg : Integrable g μ) :
    Integrable (fun ω ↦ (if B ω = a then (1 : ℝ) else 0) • g ω) μ := by
  rw [show (fun ω ↦ (if B ω = a then (1 : ℝ) else 0) • g ω) = {ω | B ω = a}.indicator g by
    ext ω; by_cases h : B ω = a <;> simp [h]]
  exact hg.indicator hBa

private lemma stronglyMeasurable_finset_select {Ω α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ω} {S : Finset α}
    {B : Ω → α} (hB_mem : ∀ ω, B ω ∈ S) (hB_meas : ∀ a ∈ S, MeasurableSet[m] {ω | B ω = a})
    {f : α → Ω → E} (hf : ∀ a ∈ S, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ f (B ω) ω) := by
  classical
  rw [funext (indicator_eq_mem_sum hB_mem f)]
  refine Finset.stronglyMeasurable_fun_sum S fun a ha ↦ ?_
  have hind : StronglyMeasurable[m] (fun ω ↦ if B ω = a then (1 : ℝ) else 0) :=
    indicator_const_one_eq B a ▸ stronglyMeasurable_const.indicator (hB_meas a ha)
  exact hind.smul (hf a ha)

private lemma memLp_finset_select {Ω α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ≥0∞} {S : Finset α} {B : Ω → α} (hB_mem : ∀ ω, B ω ∈ S)
    (hB_meas : ∀ a ∈ S, MeasurableSet {ω | B ω = a})
    {f : α → Ω → E} (hf : ∀ a ∈ S, MemLp (f a) p μ) :
    MemLp (fun ω ↦ f (B ω) ω) p μ := by
  classical
  rw [show (fun ω ↦ f (B ω) ω) = fun ω ↦ ∑ a ∈ S, {ω' | B ω' = a}.indicator (f a) ω by
    ext ω; rw [indicator_eq_mem_sum hB_mem f ω]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : B ω = a <;> simp [h]]
  exact memLp_finsetSum S fun a ha ↦ MemLp.indicator (hB_meas a ha).nullMeasurableSet (hf a ha)

private lemma condExp_finset_indep_eq {Ω α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {B : Ω → α} {S : Finset α}
    (hB_mem : ∀ ω, B ω ∈ S) (hB_meas₁ : ∀ a ∈ S, MeasurableSet[m₁] {ω | B ω = a})
    (hindep : Indep m₁ m₂ μ) {f : α → Ω → E}
    (hf_meas : ∀ a ∈ S, StronglyMeasurable[m₂] (f a)) (hf_int : ∀ a ∈ S, Integrable (f a) μ) :
    μ[(fun ω ↦ f (B ω) ω) | m₂] =ᵐ[μ] fun ω ↦ ∑ a ∈ S, μ.real {ω' | B ω' = a} • f a ω := by
  classical
  let ind : α → Ω → ℝ := fun a ω ↦ if B ω = a then (1 : ℝ) else 0
  have hB_meas : ∀ a ∈ S, MeasurableSet {ω | B ω = a} := fun a ha ↦ hm₁ _ (hB_meas₁ a ha)
  have hind_eq : ∀ a, ind a = {ω | B ω = a}.indicator (fun _ ↦ (1 : ℝ)) := indicator_const_one_eq B
  have hterm_int : ∀ a ∈ S, Integrable (ind a • f a) μ := fun a ha ↦
    integrable_indicator_smul_of_measurableSet (hB_meas a ha) (hf_int a ha)
  rw [show (fun ω ↦ f (B ω) ω) = ∑ a ∈ S, ind a • f a by
    ext ω; simp only [Finset.sum_apply, ind]; exact indicator_eq_mem_sum hB_mem f ω]
  have hsum := condExp_finsetSum hterm_int m₂
  have hterm_ae : ∀ a ∈ S, μ[ind a • f a | m₂] =ᵐ[μ]
      fun ω ↦ μ.real {ω' | B ω' = a} • f a ω := fun a ha ↦ by
    have hp := condExp_smul_of_aestronglyMeasurable_right
      ((hind_eq a).symm ▸ (integrable_const (1 : ℝ)).indicator (hB_meas a ha))
      (hterm_int a ha) (hf_meas a ha).aestronglyMeasurable
    have hi := condExp_indep_eq hm₁ hm₂
      ((hind_eq a).symm ▸ stronglyMeasurable_const.indicator (hB_meas₁ a ha)) hindep
    have hint_eq : μ[ind a] = μ.real {ω' | B ω' = a} := by
      rw [hind_eq a, integral_indicator (hB_meas a ha), setIntegral_const, smul_eq_mul, mul_one]
    filter_upwards [hp, hi] with ω hpω hiω
    change μ[ind a • f a | m₂] ω = μ[ind a | m₂] ω • f a ω at hpω
    rw [hpω, hiω, hint_eq]
  filter_upwards [hsum, (Finset.eventually_all (I := S)).mpr hterm_ae] with ω hs hl
  rw [hs, Finset.sum_apply]; exact Finset.sum_congr rfl fun a ha ↦ hl a ha

private lemma norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {c : ℝ} (hc : 0 < c) :
    ‖u + v‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + c⁻¹) * ‖v‖ ^ 2 := by
  have hdiff : 0 ≤ ‖Real.sqrt c • u - (Real.sqrt c)⁻¹ • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)), mul_pow, mul_pow,
    Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le, real_inner_smul_left,
    real_inner_smul_right] at hdiff
  have hprod : 2 * (Real.sqrt c * ((Real.sqrt c)⁻¹ * ⟪u, v⟫_ℝ)) = 2 * ⟪u, v⟫_ℝ := by
    rw [← mul_assoc (Real.sqrt c), mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]
  linarith [norm_add_sq_real u v]

private lemma component_vr_young_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_k g_k1 g_k2 z : E) {γk γk1 c : ℝ} (hγk1 : γk1 ≠ 1) (hc : 0 < c) :
    ‖g_k - γk • g_k1 - (1 - γk) • z‖ ^ 2 ≤
      (1 + c) * ((1 - γk) ^ 2 / (1 - γk1) ^ 2) * ‖g_k1 - γk1 • g_k2 - (1 - γk1) • z‖ ^ 2 +
        2 * ((1 + c) / c) * ‖g_k - g_k1‖ ^ 2 +
        2 * ((1 + c) / c) * (γk1 ^ 2 * (1 - γk) ^ 2 / (1 - γk1) ^ 2) * ‖g_k1 - g_k2‖ ^ 2 := by
  have h1m : 1 - γk1 ≠ 0 := sub_ne_zero.mpr hγk1.symm
  let r : ℝ := (1 - γk) / (1 - γk1)
  let u : E := r • (g_k1 - γk1 • g_k2 - (1 - γk1) • z)
  let d1 : E := g_k - g_k1; let d2 : E := -((γk1 * r) • (g_k1 - g_k2))
  have hr : r * (1 - γk1) = 1 - γk := div_mul_cancel₀ (1 - γk) h1m
  have hsplit : g_k - γk • g_k1 - (1 - γk) • z = u + (d1 + d2) := by
    have hcoeff : 1 + (r - γk1 * r - 1) = -γk + 1 := by
      linarith [mul_right_cancel₀ h1m (show (r - γk1 * r - 1) * (1 - γk1) = -γk * (1 - γk1) by
        linear_combination (1 - γk1) * hr)]
    have hu_exp : u = r • g_k1 - (γk1 * r) • g_k2 - (1 - γk) • z := by
      simp only [u, smul_sub, smul_smul, hr, mul_comm r γk1]
    have hd_exp : d1 + d2 = g_k - (1 : ℝ) • g_k1 - (γk1 * r) • g_k1 + (γk1 * r) • g_k2 := by
      simp only [d1, d2, one_smul, smul_sub]; abel
    have hcomb : γk • g_k1 = (1 : ℝ) • g_k1 + (γk1 * r) • g_k1 - r • g_k1 := by
      rw [← add_smul, ← sub_smul, ← show γk = 1 + γk1 * r - r by linarith]
    rw [hu_exp, hd_exp, hcomb]; abel
  have hc_eq : 1 + c⁻¹ = (1 + c) / c := by field_simp [hc.ne']; ring
  have h2 : ‖d1 + d2‖ ^ 2 ≤ 2 * ‖d1‖ ^ 2 + 2 * ‖d2‖ ^ 2 := by
    linarith [norm_add_sq_le_young d1 d2 zero_lt_one]
  have hu_norm : ‖u‖ ^ 2 =
      ((1 - γk) ^ 2 / (1 - γk1) ^ 2) * ‖g_k1 - γk1 • g_k2 - (1 - γk1) • z‖ ^ 2 := by
    simp only [u, r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hd2_norm : ‖d2‖ ^ 2 =
      (γk1 ^ 2 * (1 - γk) ^ 2 / (1 - γk1) ^ 2) * ‖g_k1 - g_k2‖ ^ 2 := by
    simp only [d2, r, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]; ring
  rw [hsplit]
  calc
    ‖u + (d1 + d2)‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + c⁻¹) * ‖d1 + d2‖ ^ 2 :=
        norm_add_sq_le_young u (d1 + d2) hc
    _ ≤ (1 + c) * ‖u‖ ^ 2 + (1 + c⁻¹) * (2 * ‖d1‖ ^ 2 + 2 * ‖d2‖ ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h2 (by positivity)) _
    _ = _ := by rw [hc_eq, hu_norm, hd2_norm]; simp only [d1]; ring

private lemma stronglyMeasurable_miniBatchAvg {Ω E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ω}
    {v : ι → Ω → E} (s : Finset ι) (hv : ∀ i ∈ s, StronglyMeasurable[m] (v i)) :
    StronglyMeasurable[m] (fun ω ↦ miniBatchAvg (fun i ↦ v i ω) s) := by
  simp only [miniBatchAvg_def]; exact (Finset.stronglyMeasurable_fun_sum s hv).const_smul _

private lemma memLp_miniBatchAvg {Ω E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {v : ι → Ω → E} (s : Finset ι) (hv : ∀ i ∈ s, MemLp (v i) 2 μ) :
    MemLp (fun ω ↦ miniBatchAvg (fun i ↦ v i ω) s) 2 μ := by
  simp only [miniBatchAvg_def]; exact (memLp_finsetSum s hv).const_smul _

private lemma condExp_miniBatch_unbiased_and_var {Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mB m₂ mF mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmB : mB ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hmF : mF ≤ m₂)
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB_mem : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hB_meas₁ : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      MeasurableSet[mB] {ω | B ω = s})
    (hB_unif : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      μ.real {ω | B ω = s} = (Nat.choose n b : ℝ)⁻¹)
    (hindep : Indep mB m₂ μ) {X : Fin n → Ω → E}
    (hX_meas : ∀ i, StronglyMeasurable[m₂] (X i)) (hX_L2 : ∀ i, MemLp (X i) 2 μ)
    {err : Ω → E}
    (herr_eq : ∀ ω, err ω = miniBatchAvg (fun i ↦ X i ω) (B ω) - (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω)
    (herr_int : Integrable err μ) {Δ : Ω → ℝ} (hΔ_int : Integrable Δ μ)
    (hΔ_eq : ∀ ω, ((n : ℝ) * b)⁻¹ * ∑ i : Fin n, ‖X i ω‖ ^ 2 = Δ ω) :
    (μ[err | mF] =ᵐ[μ] 0) ∧ (μ[(fun ω ↦ ‖err ω‖ ^ 2) | mF] ≤ᵐ[μ] μ[Δ | mF]) := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
  let U : Finset (Fin n) := Finset.univ
  have hbU : b ≤ #U := by simpa [U] using hbn
  let meanX : Ω → E := fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω
  have hmean_meas : StronglyMeasurable[m₂] meanX :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i).const_smul _
  have hmean_int : Integrable meanX μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hX_L2 i).integrable one_le_two).smul _
  have hunb_m₂ : μ[err | m₂] =ᵐ[μ] 0 := by
    let f1 : Finset (Fin n) → Ω → E := fun s ω ↦ miniBatchAvg (fun i ↦ X i ω) s
    have hce1 := condExp_finset_indep_eq hmB hm₂ hB_mem hB_meas₁ hindep (f := f1)
      (fun s _ ↦ stronglyMeasurable_miniBatchAvg s fun i _ ↦ hX_meas i)
      (fun s _ ↦ (memLp_miniBatchAvg s fun i _ ↦ hX_L2 i).integrable one_le_two)
    have hce : μ[(fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) | m₂] =ᵐ[μ] meanX := by
      filter_upwards [hce1] with ω hω
      rw [hω, show ∑ s ∈ P, μ.real {ω' | B ω' = s} • f1 s ω =
          (Nat.choose #U b : ℝ)⁻¹ • ∑ s ∈ U.powersetCard b, miniBatchAvg (fun i ↦ X i ω) s by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_; simp [f1, U, hB_unif s hs]]
      rw [miniBatchAvg_powersetCard_eq hb1 hbU (fun i ↦ X i ω), miniBatchAvg_def]; simp [U, meanX]
    have hmb_int : Integrable (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) μ := by
      rw [show (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) = fun ω ↦ err ω + meanX ω by
        ext ω; rw [herr_eq ω]; simp [meanX]]
      exact herr_int.add hmean_int
    rw [show err = (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) - meanX from funext herr_eq]
    filter_upwards [condExp_sub hmb_int hmean_int m₂, hce] with ω hs hc
    simp only [Pi.sub_apply, Pi.zero_apply] at hs ⊢
    rw [condExp_of_stronglyMeasurable hm₂ hmean_meas hmean_int] at hs; rw [hs, hc, sub_self]
  have hunb : μ[err | mF] =ᵐ[μ] 0 :=
    (condExp_condExp_of_le (m₀ := mΩ) (μ := μ) hmF hm₂ (f := err)).symm.trans
      ((condExp_congr_ae (m₀ := mΩ) hunb_m₂).trans (by simp [condExp_zero]))
  have hvar_m₂ : μ[(fun ω ↦ ‖err ω‖ ^ 2) | m₂] ≤ᵐ[μ] Δ := by
    let f2 : Finset (Fin n) → Ω → ℝ := fun s ω ↦
      ‖miniBatchAvg (fun i ↦ X i ω) s - miniBatchAvg (fun i ↦ X i ω) U‖ ^ 2
    have hce2 := condExp_finset_indep_eq hmB hm₂ hB_mem hB_meas₁ hindep (f := f2)
      (fun s _ ↦ ((stronglyMeasurable_miniBatchAvg s fun i _ ↦ hX_meas i).sub
        (stronglyMeasurable_miniBatchAvg U fun i _ ↦ hX_meas i)).norm.pow 2)
      (fun s _ ↦ ((memLp_miniBatchAvg s fun i _ ↦ hX_L2 i).sub
        (memLp_miniBatchAvg U fun i _ ↦ hX_L2 i)).integrable_norm_pow (by norm_num))
    rw [show (fun ω ↦ ‖err ω‖ ^ 2) = fun ω ↦ f2 (B ω) ω by
      ext ω; simp [f2, U, herr_eq ω, miniBatchAvg_def]]
    filter_upwards [hce2] with ω hω
    rw [hω, ← hΔ_eq ω, show ∑ s ∈ P, μ.real {ω' | B ω' = s} • f2 s ω =
        (Nat.choose #U b : ℝ)⁻¹ * ∑ s ∈ U.powersetCard b,
          ‖miniBatchAvg (fun i ↦ X i ω) s - miniBatchAvg (fun i ↦ X i ω) U‖ ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [U, f2, hB_unif s hs, smul_eq_mul]]
    calc
      _ ≤ ((#U : ℝ)⁻¹ * ∑ i ∈ U, ‖X i ω - miniBatchAvg (fun j ↦ X j ω) U‖ ^ 2) / (b : ℝ) :=
          inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le hb1 hbU (fun i ↦ X i ω)
      _ ≤ ((#U : ℝ)⁻¹ * ∑ i ∈ U, ‖X i ω‖ ^ 2) / (b : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_norm_sub_miniBatchAvg_sq_le U (fun i ↦ X i ω))
              (by positivity)) (Nat.cast_nonneg b)
      _ = ((n : ℝ) * b)⁻¹ * ∑ i : Fin n, ‖X i ω‖ ^ 2 := by
          have : (#U : ℝ) = n := by simp [U]
          rw [this]; simp only [U]; ring
  exact ⟨hunb, (condExp_condExp_of_le (m₀ := mΩ) (μ := μ) hmF hm₂
    (f := fun ω ↦ ‖err ω‖ ^ 2)).symm.le.trans
      (condExp_mono (m₀ := mΩ) (m := mF) (integrable_condExp (m₀ := mΩ) (m := m₂)) hΔ_int hvar_m₂)⟩

private lemma vr_estimator_unb_and_var {Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ)
    {x : ℕ → Ω → E} {B : ℕ → Ω → Finset (Fin n)} {k : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (hB_mem : ∀ j ω, B j ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hB_meas : ∀ j, Measurable[ℱ (j + 1)] (B j))
    (hB_unif : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      μ.real {ω | B k ω = s} = (Nat.choose n b : ℝ)⁻¹)
    {m₂ : MeasurableSpace Ω} (hm₂ : m₂ ≤ mΩ) (hmFk : ℱ k ≤ m₂)
    (hB_indep : Indep (MeasurableSpace.comap (B k) inferInstance) m₂ μ)
    (hx_meas : ∀ j, StronglyMeasurable[ℱ j] (x j)) (hx_L2 : ∀ j, MemLp (x j) 2 μ)
    {z : Fin n → Ω → E} (hz_meas : ∀ i, StronglyMeasurable[m₂] (z i))
    (hz_L2 : ∀ i, MemLp (z i) 2 μ) {sTilde : Ω → E} (hsTilde_L2 : MemLp sTilde 2 μ)
    (hsTilde_eq : ∀ ω, sTilde ω =
      miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) -
        (1 - γ k) • miniBatchAvg (fun i ↦ z i ω) (B k ω) +
        ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, z i ω)
    {Δ : Ω → ℝ} (hΔ_int : Integrable Δ μ)
    (hΔ_eq : ∀ ω, Δ ω = ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • z i ω‖ ^ 2) :
    (μ[(fun ω ↦ sTilde ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0) ∧
    (μ[(fun ω ↦ ‖sTilde ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] ≤ᵐ[μ]
      μ[Δ | ℱ k]) := by
  let X : Fin n → Ω → E := fun i ω ↦ G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • z i ω
  have herr_eq : ∀ ω, sTilde ω - exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k =
      miniBatchAvg (fun i ↦ X i ω) (B k ω) - (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω := by
    intro ω
    have hmb : miniBatchAvg (fun i ↦ X i ω) (B k ω) =
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
          γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) -
          (1 - γ k) • miniBatchAvg (fun i ↦ z i ω) (B k ω) := by
      simp only [X, miniBatchAvg_sub, miniBatchAvg_smul]
    have hfull : (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω = finiteSumOp G (x k ω) -
        γ k • finiteSumOp G (xPrev x k ω) - ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, z i ω := by
      simp only [X, finiteSumOp_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub,
        smul_smul, mul_comm (n : ℝ)⁻¹]
    rw [hsTilde_eq, exactSOp_apply, ← xPrev_apply, hmb, hfull]; abel
  exact condExp_miniBatch_unbiased_and_var (mΩ := mΩ)
    (((hB_meas k).comap_le).trans (ℱ.le (k + 1))) hm₂ hmFk hb1 hbn (hB_mem k)
    (fun s _ ↦ ⟨{s}, measurableSet_singleton s, rfl⟩) hB_unif hB_indep
    (fun i ↦ ((hG.stronglyMeasurable_component i ((hx_meas k).mono hmFk)).sub
      ((hG.stronglyMeasurable_component i
        ((stronglyMeasurable_xPrev hx_meas k).mono hmFk)).const_smul (γ k))).sub
      ((hz_meas i).const_smul (1 - γ k)))
    (fun i ↦ ((hG.memLp_component (mΩ := mΩ) i (hx_L2 k)).sub
      ((hG.memLp_component (mΩ := mΩ) i (memLp_xPrev (mΩ := mΩ) hx_L2 k)).const_smul (γ k))).sub
      ((hz_L2 i).const_smul (1 - γ k)))
    herr_eq ((hsTilde_L2.integrable one_le_two).sub
      ((memLp_exactSOp (mΩ := mΩ) hG γ hx_L2 k).integrable one_le_two))
    hΔ_int (fun ω ↦ (hΔ_eq ω).symm)

private lemma vr_step_recurrence {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : ℕ) (G : Fin n → E → E) (x : ℕ → Ω → E) (z : Fin n → E) (γ : ℕ → ℝ) (m : ℕ)
    (ω : Ω) {α β c ρ Θ Θhat Δm : ℝ} (hγm : γ m ≠ 1) (hγm1 : γ (m + 1) ≠ 1) (hc : 0 < c)
    (hα : 0 ≤ α) (hΔ_nn : 0 ≤ Δm)
    (hΔ_eq : Δm = ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x m ω) - γ m • G i (xPrev x m ω) - (1 - γ m) • z i‖ ^ 2)
    (hc1 : α * (1 + c) ≤ 1 - ρ)
    (hc2 : α * (2 * ((1 + c) / c)) * (b : ℝ)⁻¹ + β = Θ)
    (hc3 : α * (2 * ((1 + c) / c)) * (b : ℝ)⁻¹ = Θhat) :
    ((1 - γ (m + 1)) ^ 2)⁻¹ *
        (α * (((n : ℝ) * b)⁻¹ * ∑ i : Fin n,
          ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) - (1 - γ (m + 1)) • z i‖ ^ 2) +
          β * stepDiffAvgSq G (fun j ↦ x j ω) (m + 1)) ≤
      (1 - ρ) / (1 - γ m) ^ 2 * Δm +
        Θ / (1 - γ (m + 1)) ^ 2 * stepDiffAvgSq G (fun j ↦ x j ω) (m + 1) +
        Θhat * γ m ^ 2 / (1 - γ m) ^ 2 * stepDiffAvgSq G (fun j ↦ x j ω) m := by
  set U1 := stepDiffAvgSq G (fun j ↦ x j ω) (m + 1)
  set U0 := stepDiffAvgSq G (fun j ↦ x j ω) m
  set q := (1 - γ (m + 1)) ^ 2 / (1 - γ m) ^ 2
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    component_vr_young_bound (γk := γ (m + 1))
      (G i (x (m + 1) ω)) (G i (x m ω)) (G i (xPrev x m ω)) (z i) hγm hc
  have hold : ((n : ℝ) * b)⁻¹ * ∑ i : Fin n,
      ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) - (1 - γ (m + 1)) • z i‖ ^ 2 ≤
      (1 + c) * q * Δm + 2 * ((1 + c) / c) * (b : ℝ)⁻¹ * U1 +
        2 * ((1 + c) / c) * (γ m ^ 2 * q) * (b : ℝ)⁻¹ * U0 := by
    refine (mul_le_mul_of_nonneg_left hsum
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ n * b))).trans_eq ?_
    rw [hΔ_eq]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, U1, U0, q,
      stepDiffAvgSq_apply, xPrev_succ, xPrev_apply]; ring
  have hqΔ : 0 ≤ q * Δm := mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hΔ_nn
  have hcomb : α * (((n : ℝ) * b)⁻¹ * ∑ i : Fin n,
      ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) - (1 - γ (m + 1)) • z i‖ ^ 2) + β * U1 ≤
      (1 - ρ) * q * Δm + Θ * U1 + Θhat * (γ m ^ 2 * q) * U0 := by
    rw [← hc2, ← hc3]
    have h1 := add_le_add_right (mul_le_mul_of_nonneg_left hold hα) (β * U1)
    have h2 := mul_le_mul_of_nonneg_right hc1 hqΔ
    linarith
  exact (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by simp only [q]; field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hγm1.symm)])

private lemma rec_le_from_lagged {lhs ρ Θ Θhat Δ0 U0 U1 γ0 γ1 : ℝ}
    (hrec : lhs ≤ (1 - ρ) / (1 - γ0) ^ 2 * Δ0 +
      Θ / (1 - γ1) ^ 2 * U1 + Θhat * γ0 ^ 2 / (1 - γ0) ^ 2 * U0)
    (habs : |γ0| ≤ 1) (hth_nn : 0 ≤ Θhat) (hU_nn : 0 ≤ U0) :
    lhs ≤ (1 - ρ) / (1 - γ0) ^ 2 * Δ0 +
      Θ / (1 - γ1) ^ 2 * U1 + Θhat / (1 - γ0) ^ 2 * U0 := by
  refine hrec.trans ?_
  have hγ_sq_le : γ0 ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr (by simpa using habs : |γ0| ≤ |1|)
  have hdiv : Θhat * γ0 ^ 2 / (1 - γ0) ^ 2 ≤ Θhat / (1 - γ0) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hdiv hU_nn]

private lemma stronglyMeasurable_diffDelta {Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x : ℕ → Ω → E}
    {z : ℕ → Ω → Fin n → E} (b : ℕ) (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hz : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ z k ω i)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • z k ω i‖ ^ 2) := by
  refine StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
  exact ((((hG.stronglyMeasurable_component i ((hx k).mono (ℱ.mono (Nat.le_succ k)))).sub
    ((hG.stronglyMeasurable_component i
      ((stronglyMeasurable_xPrev hx k).mono (ℱ.mono (Nat.le_succ k)))).const_smul (γ k))).sub
    ((hz k i).const_smul (1 - γ k))).norm).pow 2

private lemma integrable_diffDelta {Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x : ℕ → Ω → E}
    {z : ℕ → Ω → Fin n → E} (b : ℕ)
    (hx : ∀ k, MemLp (x k) 2 μ) (hz : ∀ k i, MemLp (fun ω ↦ z k ω i) 2 μ) (k : ℕ) :
    Integrable (fun ω ↦ ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • z k ω i‖ ^ 2) μ := by
  refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
  exact (((hG.memLp_component i (hx k)).sub
    ((hG.memLp_component i (memLp_xPrev hx k)).const_smul (γ k))).sub
    ((hz k i).const_smul (1 - γ k))).integrable_norm_pow (by norm_num)

private lemma memLp_vfkm_of_step {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {G : E → E} {θ γ η : ℕ → ℝ} {x sTilde : ℕ → Ω → E}
    (hVFKM : IsVFKM G θ γ η ℱ x sTilde) (hx0 : MemLp (x 0) 2 μ)
    {P : ℕ → Prop} (hP0 : P 0)
    (hs_step : ∀ m, MemLp (x m) 2 μ → MemLp (xPrev x m) 2 μ → P m → MemLp (sTilde m) 2 μ)
    (hP_step : ∀ m, MemLp (x m) 2 μ → P m → P (m + 1)) :
    ∀ k, MemLp (x k) 2 μ ∧ P k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact ⟨hx0, hP0⟩
    | succ m =>
      have hm := ih m (Nat.lt_succ_self m)
      have hxp : MemLp (xPrev x m) 2 μ := by
        cases m with
        | zero => rw [xPrev_zero]; exact hx0
        | succ j => rw [xPrev_succ]; exact (ih j (by omega)).1
      refine ⟨?_, hP_step m hm.1 hm.2⟩
      rw [show x (m + 1) = fun ω ↦ x m ω + θ m • (x m ω - xPrev x m ω) - η m • sTilde m ω from
        funext (hVFKM.step m)]
      exact (hm.1.add ((hm.1.sub hxp).const_smul (θ m))).sub
        ((hs_step m hm.1 hxp hm.2).const_smul (η m))

end PrivateHelpers

/-! ### Loopless-SVRG Estimator (`subsec:SVRG_estimator`, `le:SVRG_estimator`) -/

/-- Reference point sequence $w^k$ for the loopless-SVRG estimator (`eq:SG_estimator_w`):
$w^0 = x^0$, and for $k \ge 0$, $w^{k+1} = x^k$ when the Bernoulli switch `c (k + 1) ω` is `true`
and $w^{k+1} = w^k$ otherwise. -/
def svrgRef {Ω E : Type*} (x : ℕ → Ω → E) (c : ℕ → Ω → Bool) : ℕ → Ω → E
  | 0 => fun ω ↦ x 0 ω
  | k + 1 => fun ω ↦ if c (k + 1) ω then x k ω else svrgRef x c k ω

theorem svrgRef_def {Ω E : Type*} (x : ℕ → Ω → E) (c : ℕ → Ω → Bool) :
    svrgRef x c = fun k ↦ match k with
      | 0 => fun ω ↦ x 0 ω
      | m + 1 => fun ω ↦ if c (m + 1) ω then x m ω else svrgRef x c m ω := by
  ext k ω; cases k <;> rfl

@[simp] theorem svrgRef_zero {Ω E : Type*} (x : ℕ → Ω → E) (c : ℕ → Ω → Bool) (ω : Ω) :
    svrgRef x c 0 ω = x 0 ω := by rfl

@[simp] theorem svrgRef_succ {Ω E : Type*} (x : ℕ → Ω → E) (c : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    svrgRef x c (k + 1) ω = if c (k + 1) ω then x k ω else svrgRef x c k ω := by rfl

/-- Loopless-SVRG estimator $\widetilde{S}^k$ (`eq:SVRG_estimator`):
$(1 - \gamma_k)(G w^k - G_{\mathcal{B}_k} w^k) + G_{\mathcal{B}_k} x^k -
\gamma_k G_{\mathcal{B}_k} x^{k-1}$. -/
noncomputable def svrgSTilde {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E)
    (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) : E :=
  (1 - γ k) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) (B k ω)) +
    miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
    γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω)

theorem svrgSTilde_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E) (B : ℕ → Ω → Finset (Fin n)) :
    svrgSTilde G γ x w B = fun k ω ↦
      (1 - γ k) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) (B k ω)) +
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) := by rfl

@[simp] theorem svrgSTilde_apply {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E)
    (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) :
    svrgSTilde G γ x w B k ω =
      (1 - γ k) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) (B k ω)) +
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) := by rfl

theorem svrgSTilde_zero {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E) (c : ℕ → Ω → Bool)
    (B : ℕ → Ω → Finset (Fin n)) (ω : Ω) :
    svrgSTilde G γ x (svrgRef x c) B 0 ω =
      exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) 0 := by
  rw [svrgSTilde_apply, svrgRef_zero, xPrev_apply, xPrev_zero, exactSOp_zero, smul_sub,
    sub_smul, one_smul, sub_smul, one_smul]; abel

/-- Loopless-SVRG variance proxy $\Delta_k$ (`eq:SVRG_Deltak`):
$\frac{1}{n b} \sum_{i=0}^{n-1} \|G_i x^k - \gamma_k G_i x^{k-1} - (1 - \gamma_k) G_i w^k\|^2$. -/
noncomputable def svrgDelta {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E)
    (b : ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) * b)⁻¹ *
    ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • G i (w k ω)‖ ^ 2

theorem svrgDelta_def {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E) (b : ℕ) :
    svrgDelta G γ x w b = fun k ω ↦ ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • G i (w k ω)‖ ^ 2 := by rfl

@[simp] theorem svrgDelta_apply {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E) (b : ℕ) (k : ℕ) (ω : Ω) :
    svrgDelta G γ x w b k ω = ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • G i (w k ω)‖ ^ 2 := by rfl

theorem svrgDelta_zero {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E) (c : ℕ → Ω → Bool) (b : ℕ) (ω : Ω) :
    svrgDelta G γ x (svrgRef x c) b 0 ω = 0 := by
  rw [svrgDelta_apply, svrgRef_zero, xPrev_apply, xPrev_zero]
  simp [show ∀ i : Fin n, G i (x 0 ω) - γ 0 • G i (x 0 ω) - (1 - γ 0) • G i (x 0 ω) = 0 from
    fun i ↦ by rw [sub_smul, one_smul]; abel]

theorem svrgDelta_nonneg {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x w : ℕ → Ω → E) (b : ℕ) (k : ℕ) (ω : Ω) :
    0 ≤ svrgDelta G γ x w b k ω := by
  rw [svrgDelta_apply]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Loopless-SVRG contraction parameter $\rho := p / 2$ (`le:SVRG_estimator`). -/
noncomputable def svrgRho (p : ℝ) : ℝ := p / 2

theorem svrgRho_def : svrgRho = fun p ↦ p / 2 := by rfl

@[simp] theorem svrgRho_apply (p : ℝ) : svrgRho p = p / 2 := by rfl

/-- Loopless-SVRG current-step coefficient $\Theta := \frac{4 - 6 p + 3 p^2}{b p}$
(`le:SVRG_estimator`). -/
noncomputable def svrgTheta (b : ℕ) (p : ℝ) : ℝ := (4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p)

theorem svrgTheta_def (b : ℕ) :
    svrgTheta b = fun p ↦ (4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p) := by rfl

@[simp] theorem svrgTheta_apply (b : ℕ) (p : ℝ) :
    svrgTheta b p = (4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p) := by rfl

/-- Loopless-SVRG lagged-step coefficient $\hat{\Theta} := \frac{2(2 - 3 p + p^2)}{b p}$
(`le:SVRG_estimator`). -/
noncomputable def svrgThetaHat (b : ℕ) (p : ℝ) : ℝ := 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)

theorem svrgThetaHat_def (b : ℕ) :
    svrgThetaHat b = fun p ↦ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p) := by rfl

@[simp] theorem svrgThetaHat_apply (b : ℕ) (p : ℝ) :
    svrgThetaHat b p = 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p) := by rfl

section SVRGParamBounds

theorem svrgRho_pos {p : ℝ} (hp : 0 < p) : 0 < svrgRho p := by rw [svrgRho_apply]; linarith

theorem two_mul_svrgRho_lt_one {p : ℝ} (hp1 : p < 1) : 2 * svrgRho p < 1 := by
  rw [svrgRho_apply]; linarith

theorem svrgRho_lt_one {p : ℝ} (hp1 : p < 1) : svrgRho p < 1 := by rw [svrgRho_apply]; linarith

theorem svrgRho_le_one {p : ℝ} (hp1 : p ≤ 1) : svrgRho p ≤ 1 := by rw [svrgRho_apply]; linarith

theorem svrgTheta_pos {b : ℕ} {p : ℝ} (hb : 1 ≤ b) (hp : 0 < p) : 0 < svrgTheta b p := by
  rw [svrgTheta_apply]
  exact div_pos (by nlinarith [sq_nonneg (p - 1)]) (mul_pos (Nat.cast_pos.mpr (by omega)) hp)

theorem svrgTheta_le_four_div {b : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    svrgTheta b p ≤ 4 / ((b : ℝ) * p) := by
  rw [svrgTheta_apply]
  exact div_le_div_of_nonneg_right (by nlinarith) (mul_nonneg (Nat.cast_nonneg b) hp0.le)

theorem svrgThetaHat_pos {b : ℕ} {p : ℝ} (hb : 1 ≤ b) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < svrgThetaHat b p := by
  rw [svrgThetaHat_apply]; have : 2 - 3 * p + p ^ 2 = (1 - p) * (2 - p) := by ring
  exact div_pos (by nlinarith) (mul_pos (Nat.cast_pos.mpr (by omega)) hp0)

theorem svrgThetaHat_nonneg {b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ svrgThetaHat b p := by
  rw [svrgThetaHat_apply]; have : 2 - 3 * p + p ^ 2 = (1 - p) * (2 - p) := by ring
  exact div_nonneg (by nlinarith) (mul_nonneg (Nat.cast_nonneg b) hp0)

theorem svrgThetaHat_le_four_div {b : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    svrgThetaHat b p ≤ 4 / ((b : ℝ) * p) := by
  rw [svrgThetaHat_apply]
  exact div_le_div_of_nonneg_right (by nlinarith) (mul_nonneg (Nat.cast_nonneg b) hp0.le)

end SVRGParamBounds

/-- Stochastic sampling specification for the loopless-SVRG estimator (`eq:SVRG_estimator`,
`eq:SG_estimator_w`, `le:SVRG_estimator`): at each step $k \ge 1$, the Bernoulli switch
$c_k$ has success probability $p \in (0, 1)$ and is independent of $\mathcal{F}_k$, the
mini-batch $\mathcal{B}_k$ is drawn uniformly without replacement from $b$-element subsets of
$\mathrm{Fin}\, n$ ($1 \le b \le n$) independently of $\mathcal{F}_k \sqcup \sigma(c_k)$, and
both $c_k$ and $\mathcal{B}_k$ are $\mathcal{F}_{k+1}$-measurable (with $\mathcal{B}_0$ also
$\mathcal{F}_1$-measurable on $b$-element subsets). -/
structure IsLooplessSVRG {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (n b : ℕ) (p : ℝ)
    (c : ℕ → Ω → Bool) (B : ℕ → Ω → Finset (Fin n)) : Prop where
  hb_pos : 1 ≤ b
  hb_le : b ≤ n
  hp_pos : 0 < p
  hp_lt_one : p < 1
  c_meas : ∀ k ≥ 1, Measurable[ℱ (k + 1)] (c k)
  c_indep : ∀ k ≥ 1, Indep (MeasurableSpace.comap (c k) inferInstance) (ℱ k) μ
  c_prob_true : ∀ k ≥ 1, μ.real {ω | c k ω = true} = p
  B_mem : ∀ k ω, B k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b
  B_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)
  B_indep : ∀ k ≥ 1, Indep (MeasurableSpace.comap (B k) inferInstance)
    (ℱ k ⊔ MeasurableSpace.comap (c k) inferInstance) μ
  B_unif : ∀ k ≥ 1, ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
    μ.real {ω | B k ω = s} = (Nat.choose n b : ℝ)⁻¹

section SVRGMeasAndLp

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

theorem IsLooplessSVRG.c_prob_false [IsProbabilityMeasure μ]
    {n b : ℕ} {p : ℝ} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hS : IsLooplessSVRG ℱ μ n b p c B) {k : ℕ} (hk : 1 ≤ k) :
    μ.real {ω | c k ω = false} = 1 - p := by
  have htrue : MeasurableSet {ω | c k ω = true} :=
    ((hS.c_meas k hk).mono (ℱ.le (k + 1)) le_rfl) (measurableSet_singleton true)
  rw [show {ω | c k ω = false} = {ω | c k ω = true}ᶜ by ext ω; cases c k ω <;> simp,
    measureReal_compl htrue, probReal_univ, hS.c_prob_true k hk]

theorem stronglyMeasurable_svrgRef [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → Ω → E} {c : ℕ → Ω → Bool}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hc : ∀ k ≥ 1, Measurable[ℱ (k + 1)] (c k)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (svrgRef x c k) := by
  induction k with
  | zero => exact (hx 0).mono (ℱ.mono (Nat.zero_le 1))
  | succ m ih =>
    let f : Bool → Ω → E := fun b_val ω ↦ if b_val then x m ω else svrgRef x c m ω
    rw [show svrgRef x c (m + 1) = fun ω ↦ f (c (m + 1) ω) ω from funext (svrgRef_succ x c m)]
    refine stronglyMeasurable_finset_select (S := ({false, true} : Finset Bool))
      (fun ω ↦ by cases c (m + 1) ω <;> simp)
      (fun b_val _ ↦ hc (m + 1) (by omega) (measurableSet_singleton b_val)) (f := f)
      fun b_val _ ↦ ?_
    cases b_val
    · simpa [f] using ih.mono (ℱ.mono (Nat.le_succ (m + 1)))
    · simpa [f] using (hx m).mono (ℱ.mono (by omega))

theorem memLp_svrgRef [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p_lp : ℝ≥0∞} {x : ℕ → Ω → E} {c : ℕ → Ω → Bool}
    (hx : ∀ k, MemLp (x k) p_lp μ) (hc : ∀ k ≥ 1, Measurable (c k)) (k : ℕ) :
    MemLp (svrgRef x c k) p_lp μ := by
  induction k with
  | zero => exact hx 0
  | succ m ih =>
    let f : Bool → Ω → E := fun b_val ω ↦ if b_val then x m ω else svrgRef x c m ω
    rw [show svrgRef x c (m + 1) = fun ω ↦ f (c (m + 1) ω) ω from funext (svrgRef_succ x c m)]
    refine memLp_finset_select (S := ({false, true} : Finset Bool))
      (fun ω ↦ by cases c (m + 1) ω <;> simp)
      (fun b_val _ ↦ hc (m + 1) (by omega) (measurableSet_singleton b_val)) (f := f)
      fun b_val _ ↦ by cases b_val <;> simp [f, ih, hx m]

theorem stronglyMeasurable_svrgSTilde [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x w : ℕ → Ω → E}
    {B : ℕ → Ω → Finset (Fin n)}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw : ∀ k, StronglyMeasurable[ℱ (k + 1)] (w k))
    (hB_mem : ∀ k ω, B k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (svrgSTilde G γ x w B k) := by
  let f : Finset (Fin n) → Ω → E := fun s ω ↦
    (1 - γ k) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) s) +
      miniBatchAvg (fun i ↦ G i (x k ω)) s - γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) s
  rw [show svrgSTilde G γ x w B k = fun ω ↦ f (B k ω) ω from funext (svrgSTilde_apply G γ x w B k)]
  refine stronglyMeasurable_finset_select (hB_mem k)
    (fun s _ ↦ hB_meas k (measurableSet_singleton s)) (f := f) fun s _ ↦ ?_
  exact ((((hG.stronglyMeasurable_finiteSumOp (hw k)).sub
    (stronglyMeasurable_miniBatchAvg s fun i _ ↦
      hG.stronglyMeasurable_component i (hw k))).const_smul (1 - γ k)).add
    (stronglyMeasurable_miniBatchAvg s fun i _ ↦
      hG.stronglyMeasurable_component i ((hx k).mono (ℱ.mono (Nat.le_succ k))))).sub
    ((stronglyMeasurable_miniBatchAvg s fun i _ ↦ hG.stronglyMeasurable_component i
      ((stronglyMeasurable_xPrev hx k).mono (ℱ.mono (Nat.le_succ k)))).const_smul (γ k))

theorem stronglyMeasurable_svrgDelta [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x w : ℕ → Ω → E}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw : ∀ k, StronglyMeasurable[ℱ (k + 1)] (w k)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (svrgDelta G γ x w b k) :=
  stronglyMeasurable_diffDelta hG γ (z := fun j ω i ↦ G i (w j ω)) b hx
    (fun j i ↦ hG.stronglyMeasurable_component i (hw j)) k

theorem memLp_svrgSTilde_step [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x w : ℕ → Ω → E}
    {B : ℕ → Ω → Finset (Fin n)} {k : ℕ}
    (hxk : MemLp (x k) 2 μ) (hxpk : MemLp (xPrev x k) 2 μ) (hwk : MemLp (w k) 2 μ)
    (hBk_mem : ∀ ω, B k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hBk_meas : Measurable (B k)) :
    MemLp (svrgSTilde G γ x w B k) 2 μ := by
  let f : Finset (Fin n) → Ω → E := fun s ω ↦
    (1 - γ k) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) s) +
      miniBatchAvg (fun i ↦ G i (x k ω)) s - γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) s
  rw [show svrgSTilde G γ x w B k = fun ω ↦ f (B k ω) ω from funext (svrgSTilde_apply G γ x w B k)]
  refine memLp_finset_select hBk_mem (fun s _ ↦ hBk_meas (measurableSet_singleton s)) (f := f)
    fun s _ ↦ ?_
  exact ((((hG.memLp_finiteSumOp hwk).sub
    (memLp_miniBatchAvg s fun i _ ↦ hG.memLp_component i hwk)).const_smul (1 - γ k)).add
    (memLp_miniBatchAvg s fun i _ ↦ hG.memLp_component i hxk)).sub
    ((memLp_miniBatchAvg s fun i _ ↦ hG.memLp_component i hxpk).const_smul (γ k))

theorem memLp_x_and_svrgSTilde [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n b : ℕ} {p L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {θ γ η : ℕ → ℝ} {x : ℕ → Ω → E}
    {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x (svrgSTilde G γ x (svrgRef x c) B))
    (hx0 : MemLp (x 0) 2 μ) :
    (∀ k, MemLp (x k) 2 μ) ∧
      (∀ k, MemLp (svrgRef x c k) 2 μ) ∧
      (∀ k, MemLp (svrgSTilde G γ x (svrgRef x c) B k) 2 μ) := by
  have hc_m : ∀ k ≥ 1, Measurable (c k) := fun k hk ↦ (hS.c_meas k hk).mono (ℱ.le (k + 1)) le_rfl
  have hB_m : ∀ k, Measurable (B k) := fun k ↦ (hS.B_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hpair := memLp_vfkm_of_step hVFKM hx0 (P := fun k ↦ MemLp (svrgRef x c k) 2 μ) hx0
    (fun m hxm hxp hwm ↦ memLp_svrgSTilde_step hG γ hxm hxp hwm (hS.B_mem m) (hB_m m))
    (fun m hxm hwm ↦ by
      let f : Bool → Ω → E := fun b_val ω ↦ if b_val then x m ω else svrgRef x c m ω
      rw [show svrgRef x c (m + 1) = fun ω ↦ f (c (m + 1) ω) ω from funext (svrgRef_succ x c m)]
      refine memLp_finset_select (S := ({false, true} : Finset Bool))
        (fun ω ↦ by cases c (m + 1) ω <;> simp)
        (fun b_val _ ↦ hc_m (m + 1) (by omega) (measurableSet_singleton b_val)) (f := f)
        fun b_val _ ↦ by cases b_val <;> simp [f, hxm, hwm])
  exact ⟨fun k ↦ (hpair k).1, fun k ↦ (hpair k).2, fun k ↦ memLp_svrgSTilde_step hG γ
    (hpair k).1 (memLp_xPrev (fun j ↦ (hpair j).1) k) (hpair k).2 (hS.B_mem k) (hB_m k)⟩

theorem integrable_svrgDelta [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x w : ℕ → Ω → E} (b : ℕ)
    (hx : ∀ k, MemLp (x k) 2 μ) (hw : ∀ k, MemLp (w k) 2 μ) (k : ℕ) :
    Integrable (svrgDelta G γ x w b k) μ :=
  integrable_diffDelta hG γ (z := fun j ω i ↦ G i (w j ω)) b hx
    (fun j i ↦ hG.memLp_component i (hw j)) k

end SVRGMeasAndLp

section SVRGMainTheorems

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All three conditional variance-reduction properties (`eq:SVRG_vr_properties` in
`le:SVRG_estimator`) for the loopless-SVRG estimator $\widetilde{S}^k$ (`svrgSTilde`) and
variance proxy $\Delta_k$ (`svrgDelta`), including the exact $\gamma_{k-1}^2$ factor in the
lagged $U_{k-1}$ term. -/
theorem le_SVRG_estimator_eqs [CompleteSpace E] [IsProbabilityMeasure μ] {n b : ℕ} {p L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ}
    (hγ_ne : ∀ k, γ k ≠ 1) {x : ℕ → Ω → E} {c : ℕ → Ω → Bool}
    {B : ℕ → Ω → Finset (Fin n)} (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ) {k : ℕ} (hk : 1 ≤ k) :
    (μ[(fun ω ↦ svrgSTilde G γ x (svrgRef x c) B k ω -
        exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0) ∧
    (μ[(fun ω ↦ ‖svrgSTilde G γ x (svrgRef x c) B k ω -
        exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] ≤ᵐ[μ]
      μ[svrgDelta G γ x (svrgRef x c) b k | ℱ k]) ∧
    (((1 - γ k) ^ 2)⁻¹ • μ[svrgDelta G γ x (svrgRef x c) b k | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 - svrgRho p) / (1 - γ (k - 1)) ^ 2 *
          svrgDelta G γ x (svrgRef x c) b (k - 1) ω +
        svrgTheta b p / (1 - γ k) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
        svrgThetaHat b p * γ (k - 1) ^ 2 / (1 - γ (k - 1)) ^ 2 *
          stepDiffAvgSq G (fun m ↦ x m ω) (k - 1)) := by
  let w : ℕ → Ω → E := svrgRef x c
  have hw_L2 : ∀ j, MemLp (w j) 2 μ := memLp_svrgRef (mΩ := mΩ) hx_L2
    (fun j hj ↦ (hS.c_meas j hj).mono (ℱ.le (j + 1)) le_rfl)
  let mC : MeasurableSpace Ω := MeasurableSpace.comap (c k) inferInstance
  let mFC : MeasurableSpace Ω := ℱ k ⊔ mC
  have hmFC_le : mFC ≤ mΩ :=
    (sup_le (ℱ.mono (Nat.le_succ k)) (hS.c_meas k hk).comap_le).trans (ℱ.le (k + 1))
  have hmFk_le_mFC : ℱ k ≤ mFC := le_sup_left
  have hwk_mFC : StronglyMeasurable[mFC] (w k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let f : Bool → Ω → E := fun b_val ω ↦ if b_val then x m ω else w m ω
    rw [show w (m + 1) = fun ω ↦ f (c (m + 1) ω) ω from funext (svrgRef_succ x c m)]
    refine stronglyMeasurable_finset_select (S := ({false, true} : Finset Bool))
      (fun ω ↦ by cases c (m + 1) ω <;> simp)
      (fun b_val _ ↦ (le_sup_right : mC ≤ mFC) _ ⟨{b_val}, measurableSet_singleton b_val, rfl⟩)
      (f := f) fun b_val _ ↦ ?_
    cases b_val
    · simpa [f] using (stronglyMeasurable_svrgRef (mΩ := mΩ) hx_meas hS.c_meas m).mono hmFk_le_mFC
    · simpa [f] using (hx_meas m).mono ((ℱ.mono (Nat.le_succ m)).trans hmFk_le_mFC)
  have h_unb_var := vr_estimator_unb_and_var (mΩ := mΩ) hG γ hS.hb_pos hS.hb_le
    hS.B_mem hS.B_meas (hS.B_unif k hk) hmFC_le hmFk_le_mFC (hS.B_indep k hk)
    hx_meas hx_L2 (z := fun i ω ↦ G i (w k ω))
    (fun i ↦ hG.stronglyMeasurable_component i hwk_mFC)
    (fun i ↦ hG.memLp_component (mΩ := mΩ) i (hw_L2 k))
    (memLp_svrgSTilde_step (mΩ := mΩ) hG γ (hx_L2 k) (memLp_xPrev (mΩ := mΩ) hx_L2 k)
      (hw_L2 k) (hS.B_mem k) ((hS.B_meas k).mono (ℱ.le (k + 1)) le_rfl))
    (fun ω ↦ by
      rw [svrgSTilde_apply, finiteSumOp_apply, smul_sub, smul_smul,
        mul_comm (1 - γ k) (n : ℝ)⁻¹]; abel)
    (integrable_svrgDelta (mΩ := mΩ) hG γ b hx_L2 hw_L2 k)
    (fun ω ↦ svrgDelta_apply G γ x w b k ω)
  have hrec :
      ((1 - γ k) ^ 2)⁻¹ • μ[svrgDelta G γ x w b k | ℱ k] ≤ᵐ[μ]
        fun ω ↦ (1 - svrgRho p) / (1 - γ (k - 1)) ^ 2 * svrgDelta G γ x w b (k - 1) ω +
          svrgTheta b p / (1 - γ k) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
          svrgThetaHat b p * γ (k - 1) ^ 2 / (1 - γ (k - 1)) ^ 2 *
            stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    let f_br : Bool → Ω → ℝ := fun b_val ω ↦ ((n : ℝ) * b)⁻¹ * ∑ i : Fin n,
      ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) -
        (1 - γ (m + 1)) • G i (if b_val then x m ω else w m ω)‖ ^ 2
    have hxm_Fm1 : StronglyMeasurable[ℱ (m + 1)] (x m) :=
      (hx_meas m).mono (ℱ.mono (Nat.le_succ m))
    have hf_meas : ∀ b_val ∈ ({false, true} : Finset Bool),
        StronglyMeasurable[ℱ (m + 1)] (f_br b_val) := fun b_val _ ↦ by
      refine StronglyMeasurable.const_mul
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
      have h3 : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ (1 - γ (m + 1)) • G i (if b_val then x m ω else w m ω)) := by
        cases b_val
        · exact (hG.stronglyMeasurable_component i
            (stronglyMeasurable_svrgRef (mΩ := mΩ) hx_meas hS.c_meas m)).const_smul _
        · exact (hG.stronglyMeasurable_component i hxm_Fm1).const_smul _
      exact ((((hG.stronglyMeasurable_component i (hx_meas (m + 1))).sub
        ((hG.stronglyMeasurable_component i hxm_Fm1).const_smul (γ (m + 1)))).sub
        h3).norm).pow 2
    have hf_int : ∀ b_val ∈ ({false, true} : Finset Bool), Integrable (f_br b_val) μ :=
      fun b_val _ ↦ by
        refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
        have h3 : MemLp
            (fun ω ↦ (1 - γ (m + 1)) • G i (if b_val then x m ω else w m ω)) 2 μ := by
          cases b_val
          · exact (hG.memLp_component (mΩ := mΩ) i (hw_L2 m)).const_smul _
          · exact (hG.memLp_component (mΩ := mΩ) i (hx_L2 m)).const_smul _
        exact (((hG.memLp_component (mΩ := mΩ) i (hx_L2 (m + 1))).sub
          ((hG.memLp_component (mΩ := mΩ) i (hx_L2 m)).const_smul (γ (m + 1)))).sub
          h3).integrable_norm_pow (by norm_num)
    have hce_delta : μ[svrgDelta G γ x w b (m + 1) | ℱ (m + 1)] =ᵐ[μ]
        fun ω ↦ (1 - p) * f_br false ω + p * f_br true ω := by
      rw [show svrgDelta G γ x w b (m + 1) = fun ω ↦ f_br (c (m + 1) ω) ω by
        ext ω; simp only [svrgDelta_apply, xPrev_succ, f_br, w, svrgRef_succ]]
      have hce := condExp_finset_indep_eq (mΩ := mΩ)
        (((hS.c_meas (m + 1) (by omega)).comap_le).trans (ℱ.le (m + 2)))
        (ℱ.le (m + 1)) (fun ω ↦ by cases c (m + 1) ω <;> simp)
        (fun b_val _ ↦ ⟨{b_val}, measurableSet_singleton b_val, rfl⟩)
        (hS.c_indep (m + 1) (by omega)) hf_meas hf_int
      filter_upwards [hce] with ω hω
      rw [hω, Finset.sum_pair Bool.false_ne_true]
      simp only [smul_eq_mul, hS.c_prob_false (mΩ := mΩ) (by omega),
        hS.c_prob_true (m + 1) (by omega)]
    filter_upwards [hce_delta] with ω hce_ω
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hce_ω]
    let c_val : ℝ := p / (2 * (1 - p))
    have hc_pos : 0 < c_val := div_pos hS.hp_pos (mul_pos zero_lt_two (sub_pos.mpr hS.hp_lt_one))
    have htrue_simp : f_br true ω = (b : ℝ)⁻¹ * stepDiffAvgSq G (fun j ↦ x j ω) (m + 1) := by
      simp only [f_br, ↓reduceIte, stepDiffAvgSq_apply, xPrev_succ]
      simp only [show ∀ i : Fin n, G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) -
        (1 - γ (m + 1)) • G i (x m ω) = G i (x (m + 1) ω) - G i (x m ω) from
        fun i ↦ by rw [sub_smul, one_smul]; abel]; ring
    have h1m_ne : 1 - p ≠ 0 := (sub_pos.mpr hS.hp_lt_one).ne'
    have hp_ne : p ≠ 0 := hS.hp_pos.ne'
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hS.hb_pos; omega)
    rw [htrue_simp, ← mul_assoc p]
    simpa only [f_br, Bool.false_eq_true, ↓reduceIte] using
      vr_step_recurrence b G x (fun i ↦ G i (w m ω)) γ m ω
        (α := 1 - p) (β := p * (b : ℝ)⁻¹) (c := c_val)
        (ρ := svrgRho p) (Θ := svrgTheta b p) (Θhat := svrgThetaHat b p)
        (hγ_ne m) (hγ_ne (m + 1)) hc_pos (sub_pos.mpr hS.hp_lt_one).le
        (svrgDelta_nonneg _ _ _ _ _ _ _) (svrgDelta_apply G γ x w b m ω)
        (le_of_eq (by simp only [c_val, svrgRho_apply]; field_simp [h1m_ne]; ring))
        (by simp only [c_val, svrgTheta_apply]; field_simp [h1m_ne, hp_ne, hb_ne]; ring)
        (by simp only [c_val, svrgThetaHat_apply]; field_simp [h1m_ne, hp_ne, hb_ne]; ring)
  exact ⟨h_unb_var.1, h_unb_var.2, hrec⟩

/-- Instantiation of `IsVarianceReducedEstimator` for the loopless-SVRG estimator
(`le:SVRG_estimator`) from `IsVFKM`, `hx0 : MemLp (x 0) 2 μ`, `IsAveragedCocoercive L G`,
`IsLooplessSVRG`, and `∀ k, γ k ≠ 1 ∧ |γ k| ≤ 1`. -/
theorem isVarianceReducedEstimator_svrg [CompleteSpace E] [IsProbabilityMeasure μ]
    {n b : ℕ} {p L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {θ γ η : ℕ → ℝ}
    (hγ : ∀ k, γ k ≠ 1 ∧ |γ k| ≤ 1) {x : ℕ → Ω → E} {c : ℕ → Ω → Bool}
    {B : ℕ → Ω → Finset (Fin n)} (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x (svrgSTilde G γ x (svrgRef x c) B))
    (hx0 : MemLp (x 0) 2 μ) :
    IsVarianceReducedEstimator G γ ℱ μ x (svrgSTilde G γ x (svrgRef x c) B)
      (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
      (svrgDelta G γ x (svrgRef x c) b) := by
  have hγ_ne : ∀ k, γ k ≠ 1 := fun k ↦ (hγ k).1
  obtain ⟨hx_L2, hw_L2, hs_L2⟩ := memLp_x_and_svrgSTilde hG hS hVFKM hx0
  have heqs := fun (k : ℕ) (hk : 1 ≤ k) ↦
    le_SVRG_estimator_eqs hG hγ_ne hS hVFKM.adapted_x hx_L2 hk
  refine
    { rho_pos := svrgRho_pos hS.hp_pos, rho_le_one := svrgRho_le_one hS.hp_lt_one.le
      theta_pos := svrgTheta_pos hS.hb_pos hS.hp_pos
      thetaHat_nonneg := svrgThetaHat_nonneg hS.hp_pos.le hS.hp_lt_one.le
      gamma_ne_one := hγ_ne, adapted_x := hVFKM.adapted_x, adapted_sTilde := hVFKM.adapted_sTilde
      adapted_delta := stronglyMeasurable_svrgDelta hG γ hVFKM.adapted_x
        (stronglyMeasurable_svrgRef hVFKM.adapted_x hS.c_meas)
      nonneg_delta := fun k ↦ Filter.Eventually.of_forall (svrgDelta_nonneg _ _ _ _ _ k)
      memLp_x := hx_L2, memLp_sTilde := hs_L2
      integrable_delta := integrable_svrgDelta hG γ b hx_L2 hw_L2
      unbiased := fun k hk ↦ (heqs k hk).1, var_le := fun k hk ↦ (heqs k hk).2.1
      rec_le := fun k hk ↦ ?_ }
  filter_upwards [(heqs k hk).2.2] with ω hω
  exact rec_le_from_lagged hω (hγ (k - 1)).2
    (svrgThetaHat_nonneg hS.hp_pos.le hS.hp_lt_one.le) (stepDiffAvgSq_nonneg _ _ _)

end SVRGMainTheorems

/-! ### Repaired Two-Batch Without-Replacement SAGA Estimator (`subsec:SAGA_estimator`) -/

/-- SAGA component table $\widehat{G}^k_i$ (`eq:SAGA_ref_points`, repaired with independent
table-refresh batch $\widehat{\mathcal{B}}_k$): initialized at $\widehat{G}^0_i = G_i x^0$ and
updated at step $k + 1$ by $\widehat{G}^{k+1}_i = G_i x^k$ for $i \in \widehat{\mathcal{B}}_{k+1}$
and $\widehat{G}^{k+1}_i = \widehat{G}^k_i$ otherwise. -/
def sagaTable {Ω E : Type*} {n : ℕ} (G : Fin n → E → E) (x : ℕ → Ω → E)
    (Bhat : ℕ → Ω → Finset (Fin n)) : ℕ → Ω → Fin n → E
  | 0 => fun ω i ↦ G i (x 0 ω)
  | k + 1 => fun ω i ↦ if i ∈ Bhat (k + 1) ω then G i (x k ω) else sagaTable G x Bhat k ω i

theorem sagaTable_def {Ω E : Type*} {n : ℕ} (G : Fin n → E → E) (x : ℕ → Ω → E)
    (Bhat : ℕ → Ω → Finset (Fin n)) :
    sagaTable G x Bhat = fun k ↦ match k with
      | 0 => fun ω i ↦ G i (x 0 ω)
      | m + 1 => fun ω i ↦
          if i ∈ Bhat (m + 1) ω then G i (x m ω) else sagaTable G x Bhat m ω i := by
  ext k ω i; cases k <;> rfl

@[simp] theorem sagaTable_zero {Ω E : Type*} {n : ℕ} (G : Fin n → E → E) (x : ℕ → Ω → E)
    (Bhat : ℕ → Ω → Finset (Fin n)) (ω : Ω) (i : Fin n) :
    sagaTable G x Bhat 0 ω i = G i (x 0 ω) := by rfl

@[simp] theorem sagaTable_succ {Ω E : Type*} {n : ℕ} (G : Fin n → E → E) (x : ℕ → Ω → E)
    (Bhat : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    sagaTable G x Bhat (k + 1) ω i =
      if i ∈ Bhat (k + 1) ω then G i (x k ω) else sagaTable G x Bhat k ω i := by rfl

/-- SAGA estimator $\widetilde{S}^k$ (`eq:SAGA_estimator`):
$\frac{1 - \gamma_k}{n} \sum_{i=0}^{n-1} \widehat{G}^k_i +
G_{\mathcal{B}_k} x^k - \gamma_k G_{\mathcal{B}_k} x^{k-1} -
(1 - \gamma_k) \widehat{G}^k_{\mathcal{B}_k}$. -/
noncomputable def sagaSTilde {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) : E :=
  ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, table k ω i +
    miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
    γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) -
    (1 - γ k) • miniBatchAvg (fun i ↦ table k ω i) (B k ω)

theorem sagaSTilde_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (B : ℕ → Ω → Finset (Fin n)) :
    sagaSTilde G γ x table B = fun k ω ↦
      ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, table k ω i +
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) -
        (1 - γ k) • miniBatchAvg (fun i ↦ table k ω i) (B k ω) := by rfl

@[simp] theorem sagaSTilde_apply {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) :
    sagaSTilde G γ x table B k ω =
      ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, table k ω i +
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) (B k ω) -
        (1 - γ k) • miniBatchAvg (fun i ↦ table k ω i) (B k ω) := by rfl

theorem sagaSTilde_zero {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (Bhat B : ℕ → Ω → Finset (Fin n)) (ω : Ω) :
    sagaSTilde G γ x (sagaTable G x Bhat) B 0 ω =
      exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) 0 := by
  rw [sagaSTilde_apply, xPrev_apply, xPrev_zero, exactSOp_zero, finiteSumOp_apply, smul_smul,
    sub_smul, one_smul]
  simp only [sagaTable_zero]; abel

/-- SAGA variance proxy $\Delta_k$ (`eq:SAGA_Deltak`):
$\frac{1}{n b} \sum_{i=0}^{n-1} \|G_i x^k - \gamma_k G_i x^{k-1} -
(1 - \gamma_k) \widehat{G}^k_i\|^2$. -/
noncomputable def sagaDelta {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (b : ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) * b)⁻¹ *
    ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • table k ω i‖ ^ 2

theorem sagaDelta_def {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (b : ℕ) :
    sagaDelta G γ x table b = fun k ω ↦ ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • table k ω i‖ ^ 2 := by
  rfl

@[simp] theorem sagaDelta_apply {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (b : ℕ) (k : ℕ) (ω : Ω) :
    sagaDelta G γ x table b k ω = ((n : ℝ) * b)⁻¹ *
      ∑ i : Fin n, ‖G i (x k ω) - γ k • G i (xPrev x k ω) - (1 - γ k) • table k ω i‖ ^ 2 := by
  rfl

theorem sagaDelta_zero {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (Bhat : ℕ → Ω → Finset (Fin n)) (b : ℕ) (ω : Ω) :
    sagaDelta G γ x (sagaTable G x Bhat) b 0 ω = 0 := by
  rw [sagaDelta_apply, xPrev_apply, xPrev_zero]
  simp [sagaTable_zero, show ∀ i : Fin n,
    G i (x 0 ω) - γ 0 • G i (x 0 ω) - (1 - γ 0) • G i (x 0 ω) = 0 from
    fun i ↦ by rw [sub_smul, one_smul]; abel]

theorem sagaDelta_nonneg {Ω E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (γ : ℕ → ℝ) (x : ℕ → Ω → E)
    (table : ℕ → Ω → Fin n → E) (b : ℕ) (k : ℕ) (ω : Ω) :
    0 ≤ sagaDelta G γ x table b k ω := by
  rw [sagaDelta_apply]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- SAGA contraction parameter $\rho := \frac{b}{2 n}$ (`le:SAGA_estimator`). -/
noncomputable def sagaRho (n b : ℕ) : ℝ := (b : ℝ) / (2 * (n : ℝ))

theorem sagaRho_def (n b : ℕ) : sagaRho n b = (b : ℝ) / (2 * (n : ℝ)) := by rfl
@[simp] theorem sagaRho_apply (n b : ℕ) : sagaRho n b = (b : ℝ) / (2 * (n : ℝ)) := by rfl

/-- SAGA current-step coefficient $\Theta := \frac{2(n - b)(2 n + b) + b^2}{n b^2}$
(`le:SAGA_estimator`). -/
noncomputable def sagaTheta (n b : ℕ) : ℝ :=
  (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) / ((n : ℝ) * (b : ℝ) ^ 2)

theorem sagaTheta_def (n b : ℕ) : sagaTheta n b =
    (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
      ((n : ℝ) * (b : ℝ) ^ 2) := by rfl

@[simp] theorem sagaTheta_apply (n b : ℕ) : sagaTheta n b =
    (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
      ((n : ℝ) * (b : ℝ) ^ 2) := by rfl

/-- SAGA lagged-step coefficient $\hat{\Theta} := \frac{2(n - b)(2 n + b)}{n b^2}$
(`le:SAGA_estimator`). -/
noncomputable def sagaThetaHat (n b : ℕ) : ℝ :=
  2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) / ((n : ℝ) * (b : ℝ) ^ 2)

theorem sagaThetaHat_def (n b : ℕ) : sagaThetaHat n b =
    2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) / ((n : ℝ) * (b : ℝ) ^ 2) := by rfl

@[simp] theorem sagaThetaHat_apply (n b : ℕ) : sagaThetaHat n b =
    2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) / ((n : ℝ) * (b : ℝ) ^ 2) := by rfl

section SAGAParamBounds

theorem sagaRho_pos {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) : 0 < sagaRho n b := by
  rw [sagaRho_apply]
  exact div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))

theorem two_mul_sagaRho_lt_one {n b : ℕ} (hbn : b < n) : 2 * sagaRho n b < 1 := by
  rw [sagaRho_apply]; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbnR : (b : ℝ) < n := Nat.cast_lt.mpr hbn
  rw [show 2 * ((b : ℝ) / (2 * (n : ℝ))) = (b : ℝ) / (n : ℝ) by field_simp [hn.ne']]
  exact (div_lt_one hn).mpr hbnR

theorem sagaRho_lt_one {n b : ℕ} (hbn : b ≤ n) (hn : 1 ≤ n) : sagaRho n b < 1 := by
  rw [sagaRho_apply]; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbnR : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  rw [div_lt_one (mul_pos zero_lt_two hn')]; linarith

theorem sagaRho_le_one {n b : ℕ} (hbn : b ≤ n) : sagaRho n b ≤ 1 := by
  rw [sagaRho_apply]; have hbnR : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  exact div_le_one_of_le₀ (by linarith) (by positivity)

theorem sagaTheta_pos {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) : 0 < sagaTheta n b := by
  rw [sagaTheta_apply]; have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hbnR : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  exact div_pos (by nlinarith [sq_pos_of_pos hb'])
    (mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos hb'))

theorem sagaTheta_le_four_mul_div {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    sagaTheta n b ≤ 4 * (n : ℝ) / (b : ℝ) ^ 2 := by
  rw [sagaTheta_apply]; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hbnR : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : 2 * ((n : ℝ) - b) * (2 * n + b) + b ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  nlinarith [sq_nonneg (b : ℝ)]

theorem sagaThetaHat_pos {n b : ℕ} (hb : 1 ≤ b) (hbn : b < n) : 0 < sagaThetaHat n b := by
  rw [sagaThetaHat_apply]; have hbnR : (b : ℝ) < n := Nat.cast_lt.mpr hbn
  exact div_pos (by nlinarith)
    (mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))))

theorem sagaThetaHat_nonneg {n b : ℕ} (hbn : b ≤ n) : 0 ≤ sagaThetaHat n b := by
  rw [sagaThetaHat_apply]; have hbnR : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  exact div_nonneg (by nlinarith) (by positivity)

theorem sagaThetaHat_le_four_mul_div {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    sagaThetaHat n b ≤ 4 * (n : ℝ) / (b : ℝ) ^ 2 := by
  rw [sagaThetaHat_apply]; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hbnR : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : 2 * ((n : ℝ) - b) * (2 * n + b) ≤ 4 * n ^ 2 := by nlinarith
  nlinarith [sq_nonneg (b : ℝ)]

end SAGAParamBounds

/-- Repaired two-batch without-replacement SAGA sampling specification (`eq:SAGA_estimator`,
`eq:SAGA_ref_points`, `le:SAGA_estimator`): at each step $k \ge 1$, the table-refresh mini-batch
$\widehat{\mathcal{B}}_k$ is drawn uniformly without replacement from $b$-element subsets of
$\mathrm{Fin}\, n$ ($1 \le b \le n$) independently of $\mathcal{F}_k$, the evaluation mini-batch
$\mathcal{B}_k$ is drawn uniformly without replacement from $b$-element subsets of
$\mathrm{Fin}\, n$ independently of $\mathcal{F}_k \sqcup \sigma(\widehat{\mathcal{B}}_k)$,
and both $\widehat{\mathcal{B}}_k$ and $\mathcal{B}_k$ are $\mathcal{F}_{k+1}$-measurable. -/
structure IsTwoBatchSAGA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (n b : ℕ)
    (Bhat B : ℕ → Ω → Finset (Fin n)) : Prop where
  hb_pos : 1 ≤ b
  hb_le : b ≤ n
  Bhat_mem : ∀ k ω, Bhat k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b
  Bhat_meas : ∀ k, Measurable[ℱ (k + 1)] (Bhat k)
  Bhat_indep : ∀ k ≥ 1, Indep (MeasurableSpace.comap (Bhat k) inferInstance) (ℱ k) μ
  Bhat_unif : ∀ k ≥ 1, ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
    μ.real {ω | Bhat k ω = s} = (Nat.choose n b : ℝ)⁻¹
  B_mem : ∀ k ω, B k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b
  B_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)
  B_indep : ∀ k ≥ 1, Indep (MeasurableSpace.comap (B k) inferInstance)
    (ℱ k ⊔ MeasurableSpace.comap (Bhat k) inferInstance) μ
  B_unif : ∀ k ≥ 1, ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
    μ.real {ω | B k ω = s} = (Nat.choose n b : ℝ)⁻¹

section SAGAMeasAndLp

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

theorem stronglyMeasurable_sagaTable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    {x : ℕ → Ω → E} {Bhat : ℕ → Ω → Finset (Fin n)}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hBhat_mem : ∀ k ω, Bhat k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hBhat_meas : ∀ k, Measurable[ℱ (k + 1)] (Bhat k)) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ sagaTable G x Bhat k ω i) := by
  induction k with
  | zero => exact (hG.stronglyMeasurable_component i (hx 0)).mono (ℱ.mono (Nat.zero_le 1))
  | succ m ih =>
    let f : Finset (Fin n) → Ω → E := fun s ω ↦
      if i ∈ s then G i (x m ω) else sagaTable G x Bhat m ω i
    rw [show (fun ω ↦ sagaTable G x Bhat (m + 1) ω i) = fun ω ↦ f (Bhat (m + 1) ω) ω from
      funext fun ω ↦ sagaTable_succ G x Bhat m ω i]
    refine stronglyMeasurable_finset_select (hBhat_mem (m + 1))
      (fun s _ ↦ hBhat_meas (m + 1) (measurableSet_singleton s)) (f := f) fun s _ ↦ ?_
    by_cases his : i ∈ s
    · simpa [f, his] using (hG.stronglyMeasurable_component i (hx m)).mono (ℱ.mono (by omega))
    · simpa [f, his] using ih.mono (ℱ.mono (Nat.le_succ (m + 1)))

theorem memLp_sagaTable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {x : ℕ → Ω → E} {Bhat : ℕ → Ω → Finset (Fin n)}
    (hx : ∀ k, MemLp (x k) 2 μ)
    (hBhat_mem : ∀ k ω, Bhat k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hBhat_meas : ∀ k, Measurable (Bhat k)) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ sagaTable G x Bhat k ω i) 2 μ := by
  induction k with
  | zero => exact hG.memLp_component i (hx 0)
  | succ m ih =>
    let f : Finset (Fin n) → Ω → E := fun s ω ↦
      if i ∈ s then G i (x m ω) else sagaTable G x Bhat m ω i
    rw [show (fun ω ↦ sagaTable G x Bhat (m + 1) ω i) = fun ω ↦ f (Bhat (m + 1) ω) ω from
      funext fun ω ↦ sagaTable_succ G x Bhat m ω i]
    refine memLp_finset_select (hBhat_mem (m + 1))
      (fun s _ ↦ hBhat_meas (m + 1) (measurableSet_singleton s)) (f := f) fun s _ ↦ ?_
    by_cases his : i ∈ s <;> simp [f, his, hG.memLp_component i (hx m), ih]

theorem stronglyMeasurable_sagaSTilde [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ)
    {x : ℕ → Ω → E} {table : ℕ → Ω → Fin n → E} {B : ℕ → Ω → Finset (Fin n)}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (htable : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ table k ω i))
    (hB_mem : ∀ k ω, B k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hB_meas : ∀ k, Measurable[ℱ (k + 1)] (B k)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (sagaSTilde G γ x table B k) := by
  let f : Finset (Fin n) → Ω → E := fun s ω ↦
    ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, table k ω i +
      miniBatchAvg (fun i ↦ G i (x k ω)) s -
      γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) s -
      (1 - γ k) • miniBatchAvg (fun i ↦ table k ω i) s
  rw [show sagaSTilde G γ x table B k = fun ω ↦ f (B k ω) ω from
    funext (sagaSTilde_apply G γ x table B k)]
  refine stronglyMeasurable_finset_select (hB_mem k)
    (fun s _ ↦ hB_meas k (measurableSet_singleton s)) (f := f) fun s _ ↦ ?_
  exact ((((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ htable k i).const_smul _).add
    (stronglyMeasurable_miniBatchAvg s fun i _ ↦
      hG.stronglyMeasurable_component i ((hx k).mono (ℱ.mono (Nat.le_succ k))))).sub
    ((stronglyMeasurable_miniBatchAvg s fun i _ ↦ hG.stronglyMeasurable_component i
      ((stronglyMeasurable_xPrev hx k).mono (ℱ.mono (Nat.le_succ k)))).const_smul (γ k))).sub
    ((stronglyMeasurable_miniBatchAvg s fun i _ ↦ htable k i).const_smul (1 - γ k))

theorem stronglyMeasurable_sagaDelta [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ)
    {x : ℕ → Ω → E} {table : ℕ → Ω → Fin n → E}
    (hx : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (htable : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ table k ω i)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (sagaDelta G γ x table b k) :=
  stronglyMeasurable_diffDelta hG γ b hx htable k

theorem memLp_sagaSTilde_step [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x : ℕ → Ω → E}
    {table : ℕ → Ω → Fin n → E} {B : ℕ → Ω → Finset (Fin n)} {k : ℕ}
    (hxk : MemLp (x k) 2 μ) (hxpk : MemLp (xPrev x k) 2 μ)
    (htablek : ∀ i, MemLp (fun ω ↦ table k ω i) 2 μ)
    (hBk_mem : ∀ ω, B k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hBk_meas : Measurable (B k)) :
    MemLp (sagaSTilde G γ x table B k) 2 μ := by
  let f : Finset (Fin n) → Ω → E := fun s ω ↦
    ((1 - γ k) * (n : ℝ)⁻¹) • ∑ i : Fin n, table k ω i +
      miniBatchAvg (fun i ↦ G i (x k ω)) s -
      γ k • miniBatchAvg (fun i ↦ G i (xPrev x k ω)) s -
      (1 - γ k) • miniBatchAvg (fun i ↦ table k ω i) s
  rw [show sagaSTilde G γ x table B k = fun ω ↦ f (B k ω) ω from
    funext (sagaSTilde_apply G γ x table B k)]
  refine memLp_finset_select hBk_mem (fun s _ ↦ hBk_meas (measurableSet_singleton s)) (f := f)
    fun s _ ↦ ?_
  exact ((((memLp_finsetSum Finset.univ fun i _ ↦ htablek i).const_smul _).add
    (memLp_miniBatchAvg s fun i _ ↦ hG.memLp_component i hxk)).sub
    ((memLp_miniBatchAvg s fun i _ ↦ hG.memLp_component i hxpk).const_smul (γ k))).sub
    ((memLp_miniBatchAvg s fun i _ ↦ htablek i).const_smul (1 - γ k))

theorem memLp_x_and_sagaSTilde [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n b : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {θ γ η : ℕ → ℝ} {x : ℕ → Ω → E}
    {Bhat B : ℕ → Ω → Finset (Fin n)}
    (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x (sagaSTilde G γ x (sagaTable G x Bhat) B))
    (hx0 : MemLp (x 0) 2 μ) :
    (∀ k, MemLp (x k) 2 μ) ∧
      (∀ k i, MemLp (fun ω ↦ sagaTable G x Bhat k ω i) 2 μ) ∧
      (∀ k, MemLp (sagaSTilde G γ x (sagaTable G x Bhat) B k) 2 μ) := by
  have hBhat_m : ∀ k, Measurable (Bhat k) := fun k ↦ (hS.Bhat_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hB_m : ∀ k, Measurable (B k) := fun k ↦ (hS.B_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hpair := memLp_vfkm_of_step hVFKM hx0
    (P := fun k ↦ ∀ i, MemLp (fun ω ↦ sagaTable G x Bhat k ω i) 2 μ)
    (fun i ↦ hG.memLp_component i hx0)
    (fun m hxm hxp htm ↦ memLp_sagaSTilde_step hG γ hxm hxp htm (hS.B_mem m) (hB_m m))
    (fun m hxm htm i ↦ by
      let f : Finset (Fin n) → Ω → E := fun s ω ↦
        if i ∈ s then G i (x m ω) else sagaTable G x Bhat m ω i
      rw [show (fun ω ↦ sagaTable G x Bhat (m + 1) ω i) = fun ω ↦ f (Bhat (m + 1) ω) ω from
        funext fun ω ↦ sagaTable_succ G x Bhat m ω i]
      refine memLp_finset_select (hS.Bhat_mem (m + 1))
        (fun s _ ↦ hBhat_m (m + 1) (measurableSet_singleton s)) (f := f) fun s _ ↦ ?_
      by_cases his : i ∈ s <;> simp [f, his, hG.memLp_component i hxm, htm i])
  exact ⟨fun k ↦ (hpair k).1, fun k ↦ (hpair k).2, fun k ↦ memLp_sagaSTilde_step hG γ
    (hpair k).1 (memLp_xPrev (fun j ↦ (hpair j).1) k) (hpair k).2 (hS.B_mem k) (hB_m k)⟩

theorem integrable_sagaDelta [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ) {x : ℕ → Ω → E}
    {table : ℕ → Ω → Fin n → E} (b : ℕ)
    (hx : ∀ k, MemLp (x k) 2 μ) (htable : ∀ k i, MemLp (fun ω ↦ table k ω i) 2 μ) (k : ℕ) :
    Integrable (sagaDelta G γ x table b k) μ :=
  integrable_diffDelta hG γ b hx htable k

end SAGAMeasAndLp

section SAGAMainTheorems

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma condExp_sagaDelta_succ_eq [IsFiniteMeasure μ]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) (γ : ℕ → ℝ)
    {x : ℕ → Ω → E} {Bhat B : ℕ → Ω → Finset (Fin n)} (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ) (m : ℕ) :
    μ[sagaDelta G γ x (sagaTable G x Bhat) b (m + 1) | ℱ (m + 1)] =ᵐ[μ]
      fun ω ↦ (1 - (b : ℝ) / (n : ℝ)) *
          (((n : ℝ) * b)⁻¹ * ∑ i : Fin n,
            ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) -
              (1 - γ (m + 1)) • sagaTable G x Bhat m ω i‖ ^ 2) +
        (n : ℝ)⁻¹ * stepDiffAvgSq G (fun j ↦ x j ω) (m + 1) := by
  let table := sagaTable G x Bhat
  have ht_L2 : ∀ j i, MemLp (fun ω ↦ table j ω i) 2 μ := memLp_sagaTable (mΩ := mΩ) hG hx_L2
    hS.Bhat_mem (fun j ↦ (hS.Bhat_meas j).mono (ℱ.le (j + 1)) le_rfl)
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
  let f : Finset (Fin n) → Ω → ℝ := fun s ω ↦ ((n : ℝ) * b)⁻¹ * ∑ i : Fin n,
    ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) -
      (1 - γ (m + 1)) • (if i ∈ s then G i (x m ω) else table m ω i)‖ ^ 2
  have hxm_Fm1 : StronglyMeasurable[ℱ (m + 1)] (x m) :=
    (hx_meas m).mono (ℱ.mono (Nat.le_succ m))
  have htm_Fm1 : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ table m ω i) :=
    stronglyMeasurable_sagaTable (mΩ := mΩ) hG hx_meas hS.Bhat_mem hS.Bhat_meas m
  have hf_meas : ∀ s ∈ P, StronglyMeasurable[ℱ (m + 1)] (f s) := fun s _ ↦ by
    refine StronglyMeasurable.const_mul
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_) _
    have h3 : StronglyMeasurable[ℱ (m + 1)]
        (fun ω ↦ if i ∈ s then G i (x m ω) else table m ω i) := by
      by_cases his : i ∈ s <;> simp [his, hG.stronglyMeasurable_component i hxm_Fm1, htm_Fm1 i]
    exact ((((hG.stronglyMeasurable_component i (hx_meas (m + 1))).sub
      ((hG.stronglyMeasurable_component i hxm_Fm1).const_smul (γ (m + 1)))).sub
      (h3.const_smul (1 - γ (m + 1)))).norm).pow 2
  have hf_int : ∀ s ∈ P, Integrable (f s) μ := fun s _ ↦ by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
    have h3 : MemLp (fun ω ↦ if i ∈ s then G i (x m ω) else table m ω i) 2 μ := by
      by_cases his : i ∈ s
      · simpa [his] using hG.memLp_component (mΩ := mΩ) i (hx_L2 m)
      · simpa [his] using ht_L2 m i
    exact (((hG.memLp_component (mΩ := mΩ) i (hx_L2 (m + 1))).sub
      ((hG.memLp_component (mΩ := mΩ) i (hx_L2 m)).const_smul (γ (m + 1)))).sub
      (h3.const_smul (1 - γ (m + 1)))).integrable_norm_pow (by norm_num)
  rw [show sagaDelta G γ x table b (m + 1) = fun ω ↦ f (Bhat (m + 1) ω) ω by
    ext ω; simp only [sagaDelta_apply, xPrev_succ, f, table, sagaTable_succ]]
  have hce := condExp_finset_indep_eq (mΩ := mΩ)
    (((hS.Bhat_meas (m + 1)).comap_le).trans (ℱ.le (m + 2))) (ℱ.le (m + 1))
    (hS.Bhat_mem (m + 1)) (fun s _ ↦ ⟨{s}, measurableSet_singleton s, rfl⟩)
    (hS.Bhat_indep (m + 1) (by omega)) hf_meas hf_int
  have h1 : 1 ≤ b := hS.hb_pos; have hbn : b ≤ n := hS.hb_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hch_ne : (Nat.choose n b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  have hchoose_in : ∀ i : Fin n,
      (#(P.filter (fun s ↦ i ∈ s)) : ℝ) = (Nat.choose (n - 1) (b - 1) : ℝ) := fun i ↦ by
    rw [show P.filter (fun s ↦ i ∈ s) = P.filter (fun s ↦ {i} ⊆ s) by
        ext s; simp [Finset.singleton_subset_iff],
      Finset.card_filter_powersetCard_subset {i} Finset.univ b
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)) (by simpa using h1)]; simp
  have hchoose_not : ∀ i : Fin n, (#(P.filter (fun s ↦ i ∉ s)) : ℝ) =
      (Nat.choose n b : ℝ) - (Nat.choose (n - 1) (b - 1) : ℝ) := fun i ↦ by
    have hsum := Finset.sum_filter_add_sum_filter_not P (fun s ↦ i ∈ s) (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, P, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin] at hsum
    linarith [hchoose_in i, (by exact_mod_cast hsum :
      (#(P.filter (fun s ↦ i ∈ s)) : ℝ) + (#(P.filter (fun s ↦ i ∉ s)) : ℝ) = (Nat.choose n b : ℝ))]
  have hchoose_rel : (n : ℝ) * (Nat.choose (n - 1) (b - 1) : ℝ) =
      (b : ℝ) * (Nat.choose n b : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel h1] at h
    exact_mod_cast (show n * Nat.choose (n - 1) (b - 1) = b * Nat.choose n b by linarith)
  filter_upwards [hce] with ω hω
  rw [hω]
  let a : Fin n → ℝ := fun i ↦
    ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) - (1 - γ (m + 1)) • table m ω i‖ ^ 2
  let d : Fin n → ℝ := fun i ↦ ‖G i (x (m + 1) ω) - G i (x m ω)‖ ^ 2
  have hsum_P : ∑ s ∈ P, μ.real {ω' | Bhat (m + 1) ω' = s} • f s ω =
      (Nat.choose n b : ℝ)⁻¹ * (((n : ℝ) * b)⁻¹ *
        ∑ s ∈ P, ∑ i : Fin n, if i ∈ s then d i else a i) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hS.Bhat_unif (m + 1) (by omega) s hs, smul_eq_mul]; simp only [f]; congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases his : i ∈ s
    · simp only [his, ↓reduceIte, d]; congr 2; rw [sub_smul, one_smul]; abel
    · simp only [his, ↓reduceIte, a]
  have hswap : ∑ s ∈ P, ∑ i : Fin n, (if i ∈ s then d i else a i) =
      (Nat.choose (n - 1) (b - 1) : ℝ) * ∑ i : Fin n, d i +
        ((Nat.choose n b : ℝ) - (Nat.choose (n - 1) (b - 1) : ℝ)) * ∑ i : Fin n, a i := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not P (fun s ↦ i ∈ s),
      Finset.sum_congr rfl fun s hs ↦
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hs).2).elim,
      Finset.sum_congr rfl fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hs).2 h).elim,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hchoose_in i, hchoose_not i]
  rw [hsum_P, hswap]; simp only [stepDiffAvgSq_apply, xPrev_succ, a, d, table]
  set Sa : ℝ := ∑ i : Fin n,
    ‖G i (x (m + 1) ω) - γ (m + 1) • G i (x m ω) -
      (1 - γ (m + 1)) • sagaTable G x Bhat m ω i‖ ^ 2
  set Sd : ℝ := ∑ i : Fin n, ‖G i (x (m + 1) ω) - G i (x m ω)‖ ^ 2
  field_simp [hn_pos.ne', hb_pos.ne', hch_ne]
  linear_combination (Sd - Sa) * hchoose_rel

/-- All three conditional variance-reduction properties (`eq:SAGA_vr_properties` in
`le:SAGA_estimator`) for the repaired two-batch without-replacement SAGA estimator
$\widetilde{S}^k$ (`sagaSTilde`) and variance proxy $\Delta_k$ (`sagaDelta`), including the
exact $\gamma_{k-1}^2$ factor in the lagged $U_{k-1}$ term. -/
theorem le_SAGA_estimator_eqs [CompleteSpace E] [IsProbabilityMeasure μ] {n b : ℕ} {L : ℝ}
    {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {γ : ℕ → ℝ} (hγ_ne : ∀ k, γ k ≠ 1)
    {x : ℕ → Ω → E} {Bhat B : ℕ → Ω → Finset (Fin n)} (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 μ) {k : ℕ} (hk : 1 ≤ k) :
    (μ[(fun ω ↦ sagaSTilde G γ x (sagaTable G x Bhat) B k ω -
        exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k) | ℱ k] =ᵐ[μ] 0) ∧
    (μ[(fun ω ↦ ‖sagaSTilde G γ x (sagaTable G x Bhat) B k ω -
        exactSOp (finiteSumOp G) γ (fun m ↦ x m ω) k‖ ^ 2) | ℱ k] ≤ᵐ[μ]
      μ[sagaDelta G γ x (sagaTable G x Bhat) b k | ℱ k]) ∧
    (((1 - γ k) ^ 2)⁻¹ • μ[sagaDelta G γ x (sagaTable G x Bhat) b k | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 - sagaRho n b) / (1 - γ (k - 1)) ^ 2 *
          sagaDelta G γ x (sagaTable G x Bhat) b (k - 1) ω +
        sagaTheta n b / (1 - γ k) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
        sagaThetaHat n b * γ (k - 1) ^ 2 / (1 - γ (k - 1)) ^ 2 *
          stepDiffAvgSq G (fun m ↦ x m ω) (k - 1)) := by
  let table := sagaTable G x Bhat
  have ht_L2 : ∀ j i, MemLp (fun ω ↦ table j ω i) 2 μ := memLp_sagaTable (mΩ := mΩ) hG hx_L2
    hS.Bhat_mem (fun j ↦ (hS.Bhat_meas j).mono (ℱ.le (j + 1)) le_rfl)
  let mBhat : MeasurableSpace Ω := MeasurableSpace.comap (Bhat k) inferInstance
  let mFB : MeasurableSpace Ω := ℱ k ⊔ mBhat
  have hmFB_le : mFB ≤ mΩ :=
    (sup_le (ℱ.mono (Nat.le_succ k)) (hS.Bhat_meas k).comap_le).trans (ℱ.le (k + 1))
  have hmFk_le_mFB : ℱ k ≤ mFB := le_sup_left
  have htk_mFB : ∀ i, StronglyMeasurable[mFB] (fun ω ↦ table k ω i) := fun i ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let f : Finset (Fin n) → Ω → E := fun s ω ↦ if i ∈ s then G i (x m ω) else table m ω i
    rw [show (fun ω ↦ table (m + 1) ω i) = fun ω ↦ f (Bhat (m + 1) ω) ω from
      funext fun ω ↦ sagaTable_succ G x Bhat m ω i]
    refine stronglyMeasurable_finset_select (hS.Bhat_mem (m + 1))
      (fun s _ ↦ (le_sup_right : mBhat ≤ mFB) _ ⟨{s}, measurableSet_singleton s, rfl⟩)
      (f := f) fun s _ ↦ ?_
    by_cases his : i ∈ s
    · simpa [f, his] using (hG.stronglyMeasurable_component i (hx_meas m)).mono
        ((ℱ.mono (Nat.le_succ m)).trans hmFk_le_mFB)
    · simpa [f, his] using
        (stronglyMeasurable_sagaTable (mΩ := mΩ) hG hx_meas hS.Bhat_mem hS.Bhat_meas m i).mono
          hmFk_le_mFB
  have h_unb_var := vr_estimator_unb_and_var (mΩ := mΩ) hG γ hS.hb_pos hS.hb_le
    hS.B_mem hS.B_meas (hS.B_unif k hk) hmFB_le hmFk_le_mFB (hS.B_indep k hk)
    hx_meas hx_L2 htk_mFB (ht_L2 k)
    (memLp_sagaSTilde_step (mΩ := mΩ) hG γ (hx_L2 k) (memLp_xPrev (mΩ := mΩ) hx_L2 k)
      (ht_L2 k) (hS.B_mem k) ((hS.B_meas k).mono (ℱ.le (k + 1)) le_rfl))
    (fun ω ↦ by rw [sagaSTilde_apply]; abel)
    (integrable_sagaDelta (mΩ := mΩ) hG γ b hx_L2 ht_L2 k)
    (fun ω ↦ sagaDelta_apply G γ x table b k ω)
  have hrec :
      ((1 - γ k) ^ 2)⁻¹ • μ[sagaDelta G γ x table b k | ℱ k] ≤ᵐ[μ]
        fun ω ↦ (1 - sagaRho n b) / (1 - γ (k - 1)) ^ 2 * sagaDelta G γ x table b (k - 1) ω +
          sagaTheta n b / (1 - γ k) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k +
          sagaThetaHat n b * γ (k - 1) ^ 2 / (1 - γ (k - 1)) ^ 2 *
            stepDiffAvgSq G (fun m ↦ x m ω) (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    have h1 : 1 ≤ b := hS.hb_pos; have hbn : b ≤ n := hS.hb_le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    let c_val : ℝ := (b : ℝ) / (2 * (n : ℝ))
    filter_upwards [condExp_sagaDelta_succ_eq (mΩ := mΩ) hG γ hS hx_meas hx_L2 m] with ω hce_ω
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hce_ω]
    exact vr_step_recurrence b G x (table m ω) γ m ω
      (α := 1 - (b : ℝ) / (n : ℝ)) (β := (n : ℝ)⁻¹) (c := c_val)
      (ρ := sagaRho n b) (Θ := sagaTheta n b) (Θhat := sagaThetaHat n b)
      (hγ_ne m) (hγ_ne (m + 1)) (div_pos hb_pos (mul_pos zero_lt_two hn_pos))
      (sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hbn)))
      (sagaDelta_nonneg _ _ _ _ _ _ _) (sagaDelta_apply G γ x table b m ω)
      (by
        simp only [c_val, sagaRho_apply]
        have hid : (1 - (b : ℝ) / (n : ℝ)) * (1 + (b : ℝ) / (2 * (n : ℝ))) =
            1 - (b : ℝ) / (2 * (n : ℝ)) - (b : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']; ring
        linarith [show 0 ≤ (b : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2) by positivity])
      (by simp only [c_val, sagaTheta_apply]; field_simp [hn_pos.ne', hb_pos.ne'])
      (by simp only [c_val, sagaThetaHat_apply]; field_simp [hn_pos.ne', hb_pos.ne'])
  exact ⟨h_unb_var.1, h_unb_var.2, hrec⟩

/-- Instantiation of `IsVarianceReducedEstimator` for the repaired two-batch SAGA estimator
(`le:SAGA_estimator`) from `IsVFKM`, `hx0 : MemLp (x 0) 2 μ`, `IsAveragedCocoercive L G`,
`IsTwoBatchSAGA`, and `∀ k, γ k ≠ 1 ∧ |γ k| ≤ 1`. -/
theorem isVarianceReducedEstimator_saga [CompleteSpace E] [IsProbabilityMeasure μ]
    {n b : ℕ} {L : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G) {θ γ η : ℕ → ℝ}
    (hγ : ∀ k, γ k ≠ 1 ∧ |γ k| ≤ 1) {x : ℕ → Ω → E} {Bhat B : ℕ → Ω → Finset (Fin n)}
    (hS : IsTwoBatchSAGA ℱ μ n b Bhat B)
    (hVFKM : IsVFKM (finiteSumOp G) θ γ η ℱ x (sagaSTilde G γ x (sagaTable G x Bhat) B))
    (hx0 : MemLp (x 0) 2 μ) :
    IsVarianceReducedEstimator G γ ℱ μ x (sagaSTilde G γ x (sagaTable G x Bhat) B)
      (sagaRho n b) (sagaTheta n b) (sagaThetaHat n b)
      (sagaDelta G γ x (sagaTable G x Bhat) b) := by
  have hγ_ne : ∀ k, γ k ≠ 1 := fun k ↦ (hγ k).1
  obtain ⟨hx_L2, ht_L2, hs_L2⟩ := memLp_x_and_sagaSTilde hG hS hVFKM hx0
  have heqs := fun (k : ℕ) (hk : 1 ≤ k) ↦
    le_SAGA_estimator_eqs hG hγ_ne hS hVFKM.adapted_x hx_L2 hk
  refine
    { rho_pos := sagaRho_pos (le_trans hS.hb_pos hS.hb_le) hS.hb_pos
      rho_le_one := sagaRho_le_one hS.hb_le, theta_pos := sagaTheta_pos hS.hb_pos hS.hb_le
      thetaHat_nonneg := sagaThetaHat_nonneg hS.hb_le, gamma_ne_one := hγ_ne
      adapted_x := hVFKM.adapted_x, adapted_sTilde := hVFKM.adapted_sTilde
      adapted_delta := stronglyMeasurable_sagaDelta hG γ hVFKM.adapted_x
        (stronglyMeasurable_sagaTable hG hVFKM.adapted_x hS.Bhat_mem hS.Bhat_meas)
      nonneg_delta := fun k ↦ Filter.Eventually.of_forall (sagaDelta_nonneg _ _ _ _ _ k)
      memLp_x := hx_L2, memLp_sTilde := hs_L2
      integrable_delta := integrable_sagaDelta hG γ b hx_L2 ht_L2
      unbiased := fun k hk ↦ (heqs k hk).1, var_le := fun k hk ↦ (heqs k hk).2.1
      rec_le := fun k hk ↦ ?_ }
  filter_upwards [(heqs k hk).2.2] with ω hω
  exact rec_le_from_lagged hω (hγ (k - 1)).2
    (sagaThetaHat_nonneg hS.hb_le) (stepDiffAvgSq_nonneg _ _ _)

end SAGAMainTheorems

end

end Papers.arxiv_2406_02413
