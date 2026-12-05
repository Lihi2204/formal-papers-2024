module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.Constraints
public import Papers.arxiv_2401_07170.RewardGuarantee

/-!
# Combined $O(\varepsilon)$-Approximation and Convergence-Time Guarantees (`arXiv:2401.07170v1`)

This module combines the finite-window reward-rate guarantee (`RewardGuarantee`) and the
Slater-condition constraint-violation bound (`Constraints`) into the Section I-B / Section V
$\varepsilon$-approximation convergence-time theorem (`IsEpsApproxWithConvTime`), for arbitrary
$\varepsilon > 0$ and for Theorem 3's exact parameter choice
$v = \max\{1 / \varepsilon, 3 s^2 / (4 d_0)\}$.

## Main declarations

* `Papers.arxiv_2401_07170.condExp_windowAvg_alg_vecPen_le_mul_eps_of_max`,
  `Papers.arxiv_2401_07170.integral_windowAvg_alg_vecPen_le_mul_eps_of_max`: explicit
  $O(\varepsilon)$ conditional and unconditional constraint bounds for Theorem 3's exact
  $v = \max\{1 / \varepsilon, 3 s^2 / (4 d_0)\}$ choice and any $\varepsilon > 0$.
* `Papers.arxiv_2401_07170.alg_isEpsApproxWithConvTime`,
  `Papers.arxiv_2401_07170.alg_isEpsApproxWithConvTime_alpha_one`,
  `Papers.arxiv_2401_07170.alg_isEpsApproxWithConvTime_zero_dim`: combined Section I-B
  $(C \varepsilon)$-approximation guarantees with convergence time
  $d = \lceil 4 (1 / \varepsilon) q_1 \sqrt{n} / s \rceil + \lceil 1 / \varepsilon^2 \rceil$
  (and $d = \lceil 1 / \varepsilon^2 \rceil$ when $n = 0$).

## Source correspondence

* Section I-B (`\eqref{eq:converge1}`–`\eqref{eq:converge2}` with the repaired maximization lower
  bound $\ge \theta^* - \varepsilon$), lines 173–190 of `adaptive-renewals-v11.tex`.
* Section IV-B Theorem 1, lines 711–726, Section IV-C, lines 779–817, and Section V Theorem 3,
  lines 1032–1037.

## Formalization Notes

See `README.md#formalization-notes` for `\eqref{eq:converge1}` (line 186).
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

section CombinedGuarantee

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}

private lemma three_mul_sq_div_four_constD0_lt
    {s α v : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) :
    3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin) < v := by
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  have hsc : s ≤ c := le_c_of_slaterCondition hIID hn hSlater
  obtain ⟨hd₀_pos, hc2_le⟩ := constD0_pos hn hIID hSlater hv hα hq
  have hs2_le : s ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hsc
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hs]

private lemma eq_one_div_eps_of_eq_max
    {s α ε q₁ v : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hv : v = max (1 / ε) (3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin))) :
    v = 1 / ε := by
  have hq : ∀ j : Fin n, 0 ≤ q j := fun j ↦ (hq_unif j).symm ▸ hq₁
  have hv_ge : 1 / ε ≤ v := hv.symm ▸ le_max_left _ _
  have hv_pos : 0 < v := lt_of_lt_of_le (one_div_pos.mpr hε) hv_ge
  have hlt := three_mul_sq_div_four_constD0_lt hn hIID hSlater hv_pos hα hq
  rcases le_or_gt (3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin)) (1 / ε) with h | h
  · exact hv.trans (max_eq_left h)
  · exfalso
    have hmax := hv.trans (max_eq_right h.le)
    linarith

private lemma yMax_le_constConstraintCoeff
    {s α v q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hv : 0 < v) (hα : 0 < α) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c v α q yMin / s ≤ q₁) (i : Fin n) :
    yMax i ≤ constConstraintCoeff n c s q₁ (yMax i) := by
  have hq : ∀ j : Fin n, 0 ≤ q j := fun j ↦ (hq_unif j).symm ▸ hq₁
  have hs : 0 < s := (slaterCondition_iff.mp hSlater).1
  obtain ⟨hsc, hc⟩ := half_slater_le_c hIID hn hSlater
  have hη : 0 < constEta c s := constEta_pos hc hs
  have h1ρ : 0 < 1 - constRho c s := sub_pos.mpr (constRho_mem_Ioo hs hsc).2
  obtain ⟨hd₀_pos, _⟩ := constD0_pos hn hIID hSlater hv hα hq
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (div_pos (by positivity) hs) hq₁_ge
  have hyMax_nn : 0 ≤ yMax i :=
    (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).2.2.2.2.2 i
  have ht2 : yMax i ≤ yMax i * (4 * q₁ * Real.sqrt (n : ℝ) / s + 1) := by
    have hadd : 1 ≤ 4 * q₁ * Real.sqrt (n : ℝ) / s + 1 := by
      have : 0 ≤ 4 * q₁ * Real.sqrt (n : ℝ) / s := by positivity
      linarith
    simpa using mul_le_mul_of_nonneg_left hadd hyMax_nn
  have ht3 : 0 ≤ yMax i *
      (Real.exp (constEta c s * (yMax i + c - s / 4)) / (1 - constRho c s)) *
      (2 / (constEta c s * q₁)) := by positivity
  have ht4 : 0 ≤ yMax i * Real.exp (constEta c s * yMax i) / (1 - constRho c s) := by positivity
  rw [constConstraintCoeff_def]
  linarith

private lemma vecRew_div_vecDur_le_constRewEps
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {α : ℝ} {q : EuclideanSpace ℝ (Fin n)} (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) :
    vecRew wStar / vecDur wStar ≤
      constRewEps tMin tMax rMax c α q yMin (vecRew wStar / vecDur wStar) := by
  have hc := (isIIDRenewalSeq_iff.mp hIID).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, hrMax, hc0, _, _⟩
  rcases isDetFeasible_iff.mp (isDetOptimal_iff.mp hOpt).1 with ⟨hw_cl, _⟩
  have hdur_mem := vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl
  have hrew_mem := vecRew_mem_Icc_of_mem_closure_expectationSet hIID hw_cl
  have hdur_pos : 0 < vecDur wStar := lt_of_lt_of_le htMin hdur_mem.1
  have hθ_nn : 0 ≤ vecRew wStar / vecDur wStar := div_nonneg hrew_mem.1 hdur_pos.le
  have hθ_le : vecRew wStar / vecDur wStar ≤ rMax / tMin :=
    (div_le_div_of_nonneg_right hrew_mem.2 hdur_pos.le).trans
      (div_le_div_of_nonneg_left hrMax htMin hdur_mem.1)
  have hβ1_nn := constBeta1_nonneg hc hq
  have hγ_le : gammaMin tMax ≤ gammaMax tMin := gammaMin_le_gammaMax htMin ht
  have hγMax_nn : 0 ≤ gammaMax tMin := (gammaMax_pos htMin).le
  have hβ2U_nn : 0 ≤ constBeta2Upper tMin tMax α := by
    rw [constBeta2Upper_def]
    have h1 : 0 ≤ α * gammaMax tMin * (gammaMax tMin - gammaMin tMax) + 1 := by
      have : 0 ≤ α * gammaMax tMin * (gammaMax tMin - gammaMin tMax) :=
        mul_nonneg (mul_nonneg hα.le hγMax_nn) (sub_nonneg.mpr hγ_le)
      linarith
    exact mul_nonneg h1 (sub_nonneg.mpr ht)
  have hβU_nn : 0 ≤ constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α :=
    add_nonneg hβ1_nn hβ2U_nn
  have hb_nn : 0 ≤ driftConstB tMin tMax c := driftConstB_nonneg tMin tMax c
  have hγMin_pos : 0 < gammaMin tMax := gammaMin_pos (lt_of_lt_of_le htMin ht)
  rw [constRewEps_def]
  have ht1 : 0 ≤ (driftConstB tMin tMax c +
      (1 / (2 * (gammaMin tMax) ^ 2 * α)) *
        (rMax + c * ‖q‖ +
          (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α)) ^ 2) /
        tMin := by
    have hdiff : 0 ≤ tMax - tMin := sub_nonneg.mpr ht
    positivity
  have ht2 : 0 ≤ ((1 / 2) * ‖q‖ ^ 2 +
      (1 / 2) * (constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α) ^ 2 +
      (α / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 +
      (vecRew wStar / vecDur wStar) *
        (constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α)) / tMin := by
    positivity
  linarith

private lemma condExp_windowAvg_alg_vecPen_le_mul_eps_all
    {s α ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c (1 / ε) α q yMin / s ≤ q₁)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + (1 / ε) ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    ∀ᵐ ω ∂P,
      (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω ≤
        constConstraintCoeff n c s q₁ (yMax i) * ε := by
  by_cases hε1 : ε ≤ 1
  · exact condExp_windowAvg_alg_vecPen_le_mul_eps hn hIID hSlater hα ⟨hε, hε1⟩
      hq₁ hq_unif hq₁_ge hk₀ hm i
  · have hε_gt1 : 1 < ε := lt_of_not_ge hε1
    have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
    have hHk₀_le : historyMeasurableSpace A k₀ ≤ mΩ := historyMeasurableSpace_le hA_meas k₀
    have hyMax_nn : 0 ≤ yMax i :=
      (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).2.2.2.2.2 i
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
      have hceil_nn : (0 : ℝ) ≤ ⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ :=
        Nat.cast_nonneg _
      have hsq_pos : (0 : ℝ) < (1 / ε) ^ 2 := by positivity
      linarith
    have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
    have hY_le : ∀ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ≤ᵐ[P] fun _ ↦ yMax i := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans hk₀ (Finset.mem_Ico.mp hk).1
      let Li : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (vecPenCLM n)
      have hY_int : Integrable
          (fun ω' ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω') k) i) P := by
        simpa [Li] using Li.integrable_comp (integrable_of_isDecisionVec hIID hk1
          (isDecisionVec_algDecision tMin tMax (1 / ε) α q hA_meas hk1))
      refine (condExp_mono hY_int (integrable_const (yMax i)) (Filter.Eventually.of_forall
        fun ω' ↦ ((isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision (1 / ε) α q
          (hIID.isBoundedTaskSeq ω') hk1)).2.2.2.2.2 i).2)).trans_eq ?_
      rw [condExp_const hHk₀_le]
    have hC_ge := yMax_le_constConstraintCoeff hn hIID hSlater (one_div_pos.mpr hε) hα hq₁ hq_unif
      hq₁_ge i
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hY_le] with ω hω
    have hsum_le : (∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω) ≤ (m : ℝ) * yMax i := by
      calc
        _ ≤ ∑ _k ∈ Finset.Ico k₀ (k₀ + m), yMax i := Finset.sum_le_sum fun k hk ↦ hω k hk
        _ = (m : ℝ) * yMax i := by simp
    have havg_le : (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω ≤ yMax i := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hm_pos_real.le)
      have hcancel : (1 / (m : ℝ)) * ((m : ℝ) * yMax i) = yMax i := by
        field_simp [hm_pos_real.ne']
      exact hmul.trans_eq hcancel
    have hy_le_eps : yMax i ≤ yMax i * ε := by
      simpa using mul_le_mul_of_nonneg_left hε_gt1.le hyMax_nn
    exact havg_le.trans (hy_le_eps.trans (mul_le_mul_of_nonneg_right hC_ge hε.le))

private lemma integral_windowAvg_alg_vecPen_le_mul_eps_all
    {s α ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c (1 / ε) α q yMin / s ≤ q₁)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + (1 / ε) ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    (∫ ω, windowAvg
        (fun k ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k) i) k₀ m ∂P) ≤
      constConstraintCoeff n c s q₁ (yMax i) * ε := by
  by_cases hε1 : ε ≤ 1
  · exact integral_windowAvg_alg_vecPen_le_mul_eps hn hIID hSlater hα ⟨hε, hε1⟩
      hq₁ hq_unif hq₁_ge hk₀ hm i
  · have hA_meas := (isIIDRenewalSeq_iff.mp hIID).2.1
    have hHk₀_le : historyMeasurableSpace A k₀ ≤ mΩ := historyMeasurableSpace_le hA_meas k₀
    let Yik : ℕ → Ω → ℝ :=
      fun k ω ↦ vecPen (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k) i
    have hYik_int : ∀ k ∈ Finset.Ico k₀ (k₀ + m), Integrable (Yik k) P := fun k hk ↦ by
      let Li : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (vecPenCLM n)
      simpa [Li, Yik] using Li.integrable_comp (integrable_of_isDecisionVec hIID
        (le_trans hk₀ (Finset.mem_Ico.mp hk).1)
        (isDecisionVec_algDecision tMin tMax (1 / ε) α q hA_meas
          (le_trans hk₀ (Finset.mem_Ico.mp hk).1)))
    have hcond := condExp_windowAvg_alg_vecPen_le_mul_eps_all hn hIID hSlater hα hε
      hq₁ hq_unif hq₁_ge hk₀ hm i
    have hlhs_int : Integrable (fun ω ↦ (1 / (m : ℝ)) *
        ∑ k ∈ Finset.Ico k₀ (k₀ + m), P[Yik k | historyMeasurableSpace A k₀] ω) P :=
      (integrable_finsetSum _ fun k _ ↦ integrable_condExp).const_mul (1 / (m : ℝ))
    have hint_le := integral_mono_ae hlhs_int
      (integrable_const (constConstraintCoeff n c s q₁ (yMax i) * ε)) hcond
    simp only [integral_const, probReal_univ, one_smul] at hint_le
    have hlhs_eq : (∫ ω, windowAvg (fun k ↦ Yik k ω) k₀ m ∂P) =
        ∫ ω, (1 / (m : ℝ)) *
          ∑ k ∈ Finset.Ico k₀ (k₀ + m), P[Yik k | historyMeasurableSpace A k₀] ω ∂P := by
      simp only [windowAvg_def, smul_eq_mul, one_div]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ hYik_int, integral_finsetSum _ fun k _ ↦ integrable_condExp]
      refine congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      exact (integral_condExp hHk₀_le).symm
    exact hlhs_eq.trans_le hint_le

private lemma alg_window_reward_ratio_eps_all
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {α ε : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) (hε : 0 < ε)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm_eps : 1 / ε ^ 2 ≤ (m : ℝ)) :
    vecRew wStar / vecDur wStar -
        constRewEps tMin tMax rMax c α q yMin (vecRew wStar / vecDur wStar) * ε ≤
      (∫ ω, windowAvg (fun k ↦ vecRew (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg (fun k ↦ vecDur (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k))
        k₀ m ∂P) := by
  by_cases hε1 : ε ≤ 1
  · exact alg_window_reward_ratio_eps hIID hOpt hα hq hε hε1 hk₀ hm_eps
  · have hε_gt1 : 1 < ε := lt_of_not_ge hε1
    have htMin : 0 < tMin := (isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1).1
    have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_eps
    have hm : 1 ≤ m := Nat.cast_pos.mp hm_pos_real
    have hC_ge := vecRew_div_vecDur_le_constRewEps hIID hOpt hα hq
    have hθ_nn : 0 ≤ vecRew wStar / vecDur wStar :=
      div_nonneg
        (vecRew_mem_Icc_of_mem_closure_expectationSet hIID
          (isDetFeasible_iff.mp (isDetOptimal_iff.mp hOpt).1).1).1
        (lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID
          (isDetFeasible_iff.mp (isDetOptimal_iff.mp hOpt).1).1).1).le
    have hθ_le : vecRew wStar / vecDur wStar ≤
        constRewEps tMin tMax rMax c α q yMin (vecRew wStar / vecDur wStar) * ε :=
      hC_ge.trans (le_mul_of_one_le_right (hθ_nn.trans hC_ge) hε_gt1.le)
    have hlhs_nonpos :
        vecRew wStar / vecDur wStar -
          constRewEps tMin tMax rMax c α q yMin (vecRew wStar / vecDur wStar) * ε ≤ 0 := by
      linarith
    have hR_nn : 0 ≤ ∫ ω, windowAvg
        (fun k ↦ vecRew (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k)) k₀ m ∂P := by
      refine integral_nonneg fun ω ↦ (windowAvg_mem_Icc (lo := 0) (hi := rMax) hm fun k hk ↦ ?_).1
      rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision (1 / ε) α q
        (hIID.isBoundedTaskSeq ω) (le_trans hk₀ (Finset.mem_Ico.mp hk).1)) with ⟨_, _, hr1, hr2, _⟩
      exact ⟨hr1, hr2⟩
    have hT_nn : 0 ≤ ∫ ω, windowAvg
        (fun k ↦ vecDur (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k)) k₀ m ∂P := by
      refine integral_nonneg fun ω ↦
        htMin.le.trans (windowAvg_mem_Icc (lo := tMin) (hi := tMax) hm fun k hk ↦ ?_).1
      rcases isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision (1 / ε) α q
        (hIID.isBoundedTaskSeq ω) (le_trans hk₀ (Finset.mem_Ico.mp hk).1)) with ⟨hd1, hd2, _⟩
      exact ⟨hd1, hd2⟩
    exact hlhs_nonpos.trans (div_nonneg hR_nn hT_nn)

/-- Explicit $O(\varepsilon)$ conditional constraint bound for Theorem 3's exact parameter choice
$v = \max\{1 / \varepsilon, 3 s^2 / (4 d_0)\}$ for all $\varepsilon > 0$,
$q_i = q_1 \ge 2 d_0 / s$, and $m \ge \lceil 4 v q_1 \sqrt{n} / s \rceil + v^2$. Because
`three_mul_sq_div_four_constD0_lt` gives $3 s^2 / (4 d_0) < v$ for every $v > 0$, the parameter
equation implies $v = 1 / \varepsilon$ and yields the $\varepsilon$-independent linear rate
`constConstraintCoeff n c s q₁ (yMax i) * ε`. -/
theorem condExp_windowAvg_alg_vecPen_le_mul_eps_of_max
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {s α ε q₁ v : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c v α q yMin / s ≤ q₁)
    (hv : v = max (1 / ε) (3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin)))
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + v ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    ∀ᵐ ω ∂P,
      (1 / (m : ℝ)) * ∑ k ∈ Finset.Ico k₀ (k₀ + m),
        P[fun ω' ↦ vecPen (algDecision tMin tMax v α q (fun j ↦ A j ω') k) i |
          historyMeasurableSpace A k₀] ω ≤
        constConstraintCoeff n c s q₁ (yMax i) * ε := by
  have hv_eq := eq_one_div_eps_of_eq_max hn hIID hSlater hα hε hq₁ hq_unif hv
  subst hv_eq
  exact condExp_windowAvg_alg_vecPen_le_mul_eps_all hn hIID hSlater hα hε hq₁ hq_unif hq₁_ge
    hk₀ hm i

/-- Unconditional expected window-average constraint bound for Theorem 3's exact parameter choice
$v = \max\{1 / \varepsilon, 3 s^2 / (4 d_0)\}$ and any $\varepsilon > 0$. -/
theorem integral_windowAvg_alg_vecPen_le_mul_eps_of_max
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {s α ε q₁ v : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c v α q yMin / s ≤ q₁)
    (hv : v = max (1 / ε) (3 * s ^ 2 / (4 * constD0 tMin tMax rMax c v α q yMin)))
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀)
    (hm : (⌈4 * v * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + v ^ 2 ≤ (m : ℝ))
    (i : Fin n) :
    (∫ ω, windowAvg (fun k ↦ vecPen (algDecision tMin tMax v α q (fun j ↦ A j ω) k) i)
        k₀ m ∂P) ≤
      constConstraintCoeff n c s q₁ (yMax i) * ε := by
  have hv_eq := eq_one_div_eps_of_eq_max hn hIID hSlater hα hε hq₁ hq_unif hv
  subst hv_eq
  exact integral_windowAvg_alg_vecPen_le_mul_eps_all hn hIID hSlater hα hε hq₁ hq_unif hq₁_ge
    hk₀ hm i

/-- Combined Section I-B / Theorems 1 & 3 $(C \varepsilon)$-approximation guarantee with
convergence time $d = \lceil 4 (1 / \varepsilon) q_1 \sqrt{n} / s \rceil + \lceil 1 /
\varepsilon^2 \rceil$ (using $v = 1 / \varepsilon$, uniform queue weights
$q_i = q_1 \ge 2 d_0 / s$, $\alpha > 0$, and any $\varepsilon > 0$). -/
theorem alg_isEpsApproxWithConvTime
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {s α ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hα : 0 < α) (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c (1 / ε) α q yMin / s ≤ q₁) :
    let θStar := vecRew wStar / vecDur wStar
    let C := max (constRewEps tMin tMax rMax c α q yMin θStar)
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i : Fin n ↦ constConstraintCoeff n c s q₁ (yMax i))
    let d := ⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ + ⌈(1 / ε) ^ 2⌉₊
    IsEpsApproxWithConvTime P A
      (fun k ω ↦ algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k)
      θStar (C * ε) d := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  have hq : ∀ i : Fin n, 0 ≤ q i := fun i ↦ (hq_unif i).symm ▸ hq₁
  set θStar := vecRew wStar / vecDur wStar
  set C := max (constRewEps tMin tMax rMax c α q yMin θStar)
    (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i : Fin n ↦ constConstraintCoeff n c s q₁ (yMax i))
  set d := ⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ + ⌈(1 / ε) ^ 2⌉₊
  refine isEpsApproxWithConvTime_iff.mpr
    ⟨fun k hk ↦ isDecisionVec_algDecision tMin tMax (1 / ε) α q hA hk, ?_, ?_⟩
  · intro m hm
    have hm_pen : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + (1 / ε) ^ 2 ≤ (m : ℝ) := by
      have hm_nat : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) +
          (⌈(1 / ε) ^ 2⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.le_ceil ((1 / ε) ^ 2)]
    have hm_rew : 1 / ε ^ 2 ≤ (m : ℝ) := by
      have hceil_nn : (0 : ℝ) ≤ ⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ :=
        Nat.cast_nonneg _
      have hsq : 1 / ε ^ 2 = (1 / ε) ^ 2 := by ring
      linarith
    have hrew := alg_window_reward_ratio_eps_all hIID hOpt hα hq hε
      (k₀ := 1) (m := m) le_rfl hm_rew
    simp only [← prefixAvg_eq_windowAvg] at hrew
    have hC_ge : constRewEps tMin tMax rMax c α q yMin θStar ≤ C := le_max_left _ _
    have hmul : constRewEps tMin tMax rMax c α q yMin θStar * ε ≤ C * ε :=
      mul_le_mul_of_nonneg_right hC_ge hε.le
    linarith
  · intro i m hm
    have hm_pen : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) + (1 / ε) ^ 2 ≤ (m : ℝ) := by
      have hm_nat : (⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ : ℝ) +
          (⌈(1 / ε) ^ 2⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.le_ceil ((1 / ε) ^ 2)]
    have hpen := integral_windowAvg_alg_vecPen_le_mul_eps_all hn hIID hSlater hα hε hq₁ hq_unif
      hq₁_ge (k₀ := 1) (m := m) le_rfl hm_pen i
    simp only [← prefixAvg_eq_windowAvg] at hpen
    have hC_ge : constConstraintCoeff n c s q₁ (yMax i) ≤ C :=
      (Finset.le_sup' (fun j : Fin n ↦ constConstraintCoeff n c s q₁ (yMax j))
        (Finset.mem_univ i)).trans (le_max_right _ _)
    have hmul : constConstraintCoeff n c s q₁ (yMax i) * ε ≤ C * ε :=
      mul_le_mul_of_nonneg_right hC_ge hε.le
    exact hpen.trans hmul

/-- Specialization of `alg_isEpsApproxWithConvTime` to $\alpha = 1$. -/
theorem alg_isEpsApproxWithConvTime_alpha_one
    (hn : 0 < n) (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {s ε q₁ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {wSlater : EuclideanSpace ℝ (Fin (n + 2))}
    (hSlater : SlaterCondition (expectationSet P A) s wSlater)
    (hε : 0 < ε) (hq₁ : 0 ≤ q₁) (hq_unif : ∀ i : Fin n, q i = q₁)
    (hq₁_ge : 2 * constD0 tMin tMax rMax c (1 / ε) 1 q yMin / s ≤ q₁) :
    let θStar := vecRew wStar / vecDur wStar
    let C := max (constRewEps tMin tMax rMax c 1 q yMin θStar)
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i : Fin n ↦ constConstraintCoeff n c s q₁ (yMax i))
    let d := ⌈4 * (1 / ε) * q₁ * Real.sqrt (n : ℝ) / s⌉₊ + ⌈(1 / ε) ^ 2⌉₊
    IsEpsApproxWithConvTime P A
      (fun k ω ↦ algDecision tMin tMax (1 / ε) 1 q (fun j ↦ A j ω) k)
      θStar (C * ε) d :=
  alg_isEpsApproxWithConvTime hn hIID hOpt hSlater zero_lt_one hε hq₁ hq_unif hq₁_ge

/-- Unconstrained ($n = 0$) Section I-B / Section IV-C $(C \varepsilon)$-approximation guarantee
with convergence time $d = \lceil 1 / \varepsilon^2 \rceil$ for any $\alpha > 0$ and
$\varepsilon > 0$. -/
theorem alg_isEpsApproxWithConvTime_zero_dim
    {tMin tMax rMax c : ℝ} {yMin yMax : Fin 0 → ℝ}
    {A : ℕ → Ω → TaskMatrix 0} {U : Ω → ℝ}
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (0 + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    let θStar := vecRew wStar / vecDur wStar
    let C := constRewEps tMin tMax rMax c α 0 yMin θStar
    let d := ⌈(1 / ε) ^ 2⌉₊
    IsEpsApproxWithConvTime P A
      (fun k ω ↦ algDecision tMin tMax (1 / ε) α 0 (fun j ↦ A j ω) k)
      θStar (C * ε) d := by
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  refine isEpsApproxWithConvTime_iff.mpr
    ⟨fun k hk ↦ isDecisionVec_algDecision tMin tMax (1 / ε) α 0 hA hk, ?_, fun i ↦ Fin.elim0 i⟩
  intro m hm
  have hm_rew : 1 / ε ^ 2 ≤ (m : ℝ) := by
    have hm_nat : (⌈(1 / ε) ^ 2⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : 1 / ε ^ 2 = (1 / ε) ^ 2 := by ring
    linarith [Nat.le_ceil ((1 / ε) ^ 2)]
  have hrew := alg_window_reward_ratio_eps_all hIID hOpt hα (q := 0) (fun i ↦ Fin.elim0 i)
    hε (k₀ := 1) (m := m) le_rfl hm_rew
  simpa only [← prefixAvg_eq_windowAvg] using hrew

end CombinedGuarantee

end

end Papers.arxiv_2401_07170
