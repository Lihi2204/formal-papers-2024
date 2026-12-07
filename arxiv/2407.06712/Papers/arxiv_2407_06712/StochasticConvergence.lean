module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsenii Mustafin, Aleksei Pakharev, Alex
   Olshevsky, Ioannis Ch. Paschalidis, "MDP Geometry, Normalization and Reward Balancing
   Solvers", arXiv:2407.06712 (v4), https://arxiv.org/abs/2407.06712. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06712.StochasticMartingale

import PaperLib.Probability.MarkovGame.Basic

/-!
# Stochastic Reward Balancing: Q-Drift, Convergence, Sample Complexity, and Parallel Speedup

Policy $Q$-drift bounds, high-probability convergence guarantees for Stochastic Reward Balancing
(RB-S), explicit non-asymptotic sample complexity bounds, and federated / parallel batch-splitting
speedup theorems in *MDP Geometry, Normalization and Reward Balancing Solvers*
(`arXiv:2407.06712v4`), proved under standard Lean axioms.

## Main declarations

* Policy $Q$-drift & expectation bounds: `qDrift`, `qVal_stochRbsReward_sub`, `qDrift_eq`,
  `qDrift_sub_eq`, `qDrift_sub_norm_le`, `qDrift_sub_apply_policy_le`, `integral_sup'_qDrift_le`,
  `integral_sup'_qDrift_le_sqrt`.
* High-probability convergence: `stochRbs_two_eps_optimal_prob`, `stochRbs_eps_optimal_prob`,
  `stochRbs_eps_optimal_prob_factor16`, `stochRbs_eps_optimal_prob_one_sub`.
* Sample complexity & federated parallelization: `totalSamples`, `minBatchSize`, `minSteps`,
  `stochRbs_sample_complexity`, `FederatedSampleSpace`, `federatedSampleMeasure`,
  `federatedIndexEquiv`, `federatedMeasEquiv`, `measurePreserving_federatedMeasEquiv`,
  `federatedAgentAvgStateMatrix`, `federatedAvgStateMatrix`, `federatedRbsReward`,
  `federatedRbsGreedyPolicy`, `federatedRbs_eps_optimal_prob`, `federatedRbs_sample_complexity`.

## Source correspondence

* Appendix B.4, Lemma B.5 (`lemm:gbound`, `main.tex`,
  lines 903–926): `qDrift_sub_norm_le`, `integral_sup'_qDrift_le`, and
  `integral_sup'_qDrift_le_sqrt`.
* Section 4.1, Theorem 4.6 (`thm:stoch_conv`, lines 465–470) and Appendix B.4 (lines 930–1005):
  `stochRbs_two_eps_optimal_prob`, `stochRbs_eps_optimal_prob`,
  `stochRbs_eps_optimal_prob_factor16`, and `stochRbs_eps_optimal_prob_one_sub`.
* Section 4.1, Corollaries 4.7 and 4.8 (lines 476–497): `stochRbs_sample_complexity`,
  `federatedRbs_eps_optimal_prob`, and `federatedRbs_sample_complexity`.
-/

public section

namespace Papers.arxiv_2407_06712

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Q-Drift Bound and Main Convergence Theorems -/

section ConvergenceTheory

variable {S A : Type*}

/-- Cumulative $Q$-drift vector $G_t^\pi = Q_0^\pi - Q_t^\pi$. -/
noncomputable def qDrift [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T t : ℕ) (π : Policy st) (ω : SampleSpace S A k T) : A → ℝ :=
  qVal P r₀ hγ₀ hγ₁ π - qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π

lemma qDrift_def [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T t : ℕ) (π : Policy st) (ω : SampleSpace S A k T) :
    qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω =
      qVal P r₀ hγ₀ hγ₁ π - qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π := by rfl

@[simp, grind =]
lemma qDrift_apply [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T t : ℕ) (π : Policy st) (ω : SampleSpace S A k T) (a : A) :
    qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω a =
      qVal P r₀ hγ₀ hγ₁ π a - qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π a := by rfl

/-- Telescoping difference of `qVal` along `stochRbsReward` in terms of `cumStochNoise`. -/
theorem qVal_stochRbsReward_sub [Fintype S] [Fintype A] [DecidableEq A] (st : A → S)
    (P : A → PMF S) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r₀ : A → ℝ) (k T : ℕ) {t : ℕ} (htT : t ≤ T) (π : Policy st) (ω : SampleSpace S A k T) :
    qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π - qVal P r₀ hγ₀ hγ₁ π =
      -(∑ l ∈ Finset.range t, actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω)) +
        (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T t ω := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix (isStochasticMatrix_actionPolicyMatrix P π) hγ₀ hγ₁)
  induction t with
  | zero => simp [stochRbsReward_zero_fun, cumStochNoise_zero_fun]
  | succ t ih =>
    have ht : t < T := htT
    have hstep := stochRbsReward_succ_eq_policy_add_noise st P hst γ r₀ k T ht ω π
    have hdiff : stochRbsReward st hst γ r₀ k T (t + 1) ω - stochRbsReward st hst γ r₀ k T t ω =
        -((1 - γ • actionPolicyMatrix P π) *ᵥ
            actionStateMax st hst (stochRbsReward st hst γ r₀ k T t ω)) +
          stochNoise st P hst γ r₀ k T t ω := by ext a; simp [hstep]; ring
    have hinv_step : qVal P (stochRbsReward st hst γ r₀ k T (t + 1) ω) hγ₀ hγ₁ π -
        qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π =
        -actionStateMax st hst (stochRbsReward st hst γ r₀ k T t ω) +
          (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ stochNoise st P hst γ r₀ k T t ω := by
      rw [qVal_eq_inv_mulVec, qVal_eq_inv_mulVec, ← Matrix.mulVec_sub, hdiff, Matrix.mulVec_add,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hcum : cumStochNoise st P hst γ r₀ k T (t + 1) ω =
        cumStochNoise st P hst γ r₀ k T t ω + stochNoise st P hst γ r₀ k T t ω := by
      ext a; exact cumStochNoise_succ st P hst γ r₀ k T t ω a
    calc qVal P (stochRbsReward st hst γ r₀ k T (t + 1) ω) hγ₀ hγ₁ π - qVal P r₀ hγ₀ hγ₁ π
        = (qVal P (stochRbsReward st hst γ r₀ k T (t + 1) ω) hγ₀ hγ₁ π -
            qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π) +
          (qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π - qVal P r₀ hγ₀ hγ₁ π) := by abel
      _ = -(∑ l ∈ Finset.range (t + 1),
              actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω)) +
            (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T (t + 1) ω := by
          rw [hinv_step, ih ht.le, Finset.sum_range_succ, hcum, Matrix.mulVec_add]; abel

/-- Explicit representation of `qDrift` as cumulative `actionStateMax` minus resolvent noise. -/
theorem qDrift_eq [Fintype S] [Fintype A] [DecidableEq A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T : ℕ) {t : ℕ} (htT : t ≤ T) (π : Policy st) (ω : SampleSpace S A k T) :
    qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω =
      (∑ l ∈ Finset.range t, actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω)) -
        (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T t ω := by
  have h := qVal_stochRbsReward_sub st P hst hγ₀ hγ₁ r₀ k T htT π ω
  rw [qDrift_def]
  calc qVal P r₀ hγ₀ hγ₁ π - qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π
      = -(qVal P (stochRbsReward st hst γ r₀ k T t ω) hγ₀ hγ₁ π - qVal P r₀ hγ₀ hγ₁ π) := by abel
    _ = _ := by rw [h]; abel

/-- Difference of policy $Q$-drifts cancelling the policy-independent cumulative shift. -/
theorem qDrift_sub_eq [Fintype S] [Fintype A] [DecidableEq A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T : ℕ) {t : ℕ} (htT : t ≤ T) (π π' : Policy st) (ω : SampleSpace S A k T) :
    qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω - qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π' ω =
      (1 - γ • actionPolicyMatrix P π')⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T t ω -
        (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T t ω := by
  rw [qDrift_eq st P hst hγ₀ hγ₁ r₀ k T htT π ω, qDrift_eq st P hst hγ₀ hγ₁ r₀ k T htT π' ω]
  abel

/-- Pointwise $\ell^\infty$ bound $\|G_t^\pi - G_t^{\pi'}\|_\infty \le \frac{2}{1-\gamma}
\|Z_t\|_\infty$. -/
theorem qDrift_sub_norm_le [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T : ℕ) {t : ℕ} (htT : t ≤ T) (π π' : Policy st) (ω : SampleSpace S A k T) :
    ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω - qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π' ω‖ ≤
      (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ := by
  classical
  rw [qDrift_sub_eq st P hst hγ₀ hγ₁ r₀ k T htT π π' ω]
  have h1 := norm_one_sub_smul_inv_mulVec_le (isStochasticMatrix_actionPolicyMatrix P π') hγ₀ hγ₁
    (cumStochNoise st P hst γ r₀ k T t ω)
  have h2 := norm_one_sub_smul_inv_mulVec_le (isStochasticMatrix_actionPolicyMatrix P π) hγ₀ hγ₁
    (cumStochNoise st P hst γ r₀ k T t ω)
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Fiberwise bound comparing $G_t^\pi(\pi s)$ and $G_t^{\pi'}(\pi' s)$ at the same state $s$. -/
theorem qDrift_sub_apply_policy_le [Fintype S] [Fintype A] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : A → ℝ)
    (k T : ℕ) {t : ℕ} (htT : t ≤ T) (π π' : Policy st) (ω : SampleSpace S A k T) (s : S) :
    |qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω (π s) -
        qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π' ω (π' s)| ≤
      (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ := by
  classical
  rw [qDrift_eq st P hst hγ₀ hγ₁ r₀ k T htT π ω, qDrift_eq st P hst hγ₀ hγ₁ r₀ k T htT π' ω]
  simp only [Pi.sub_apply, Finset.sum_apply, actionStateMax_apply, π.apply_st s, π'.apply_st s,
    sub_sub_sub_cancel_left]
  have h1 : |((1 - γ • actionPolicyMatrix P π')⁻¹ *ᵥ
      cumStochNoise st P hst γ r₀ k T t ω) (π' s)| ≤
      ‖cumStochNoise st P hst γ r₀ k T t ω‖ / (1 - γ) :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ (π' s))).trans
      (norm_one_sub_smul_inv_mulVec_le (isStochasticMatrix_actionPolicyMatrix P π') hγ₀ hγ₁ _)
  have h2 : |((1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ
      cumStochNoise st P hst γ r₀ k T t ω) (π s)| ≤
      ‖cumStochNoise st P hst γ r₀ k T t ω‖ / (1 - γ) :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ (π s))).trans
      (norm_one_sub_smul_inv_mulVec_le (isStochasticMatrix_actionPolicyMatrix P π) hγ₀ hγ₁ _)
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Expectation bound $\mathbb{E}[\max_{\pi,\pi'} \|G_t^\pi - G_t^{\pi'}\|_\infty] \le
\frac{2}{1-\gamma} \mathbb{E}[\|Z_t\|_\infty]$. -/
theorem integral_sup'_qDrift_le [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T) :
    ∫ ω, (⨆ p : Policy st × Policy st,
        ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω -
          qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) ∂(sampleMeasure P k T) ≤
      (2 / (1 - γ)) * ∫ ω, ‖cumStochNoise st P hst γ r₀ k T t ω‖ ∂(sampleMeasure P k T) := by
  have : Nonempty (Policy st) := nonempty_policy_of_surjective hst
  have : Finite (Policy st) := Finite.of_injective Policy.toFun fun π₁ π₂ h ↦ by
    ext s; exact congr_fun h s
  let : Fintype (Policy st × Policy st) := Fintype.ofFinite (Policy st × Policy st)
  have hpi_sm : ∀ π : Policy st, StronglyMeasurable
      (fun ω ↦ qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω) := fun π ↦ by
    classical
    have heq : (fun ω ↦ qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π ω) = fun ω ↦
        (∑ l ∈ Finset.range t, actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω)) -
          (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T t ω := by
      ext ω a; exact congr_fun (qDrift_eq st P hst hγ₀ hγ₁ r₀ k T htT π ω) a
    rw [heq]
    have hsm1 : StronglyMeasurable (fun ω : SampleSpace S A k T ↦
        ∑ l ∈ Finset.range t, actionStateMax st hst (stochRbsReward st hst γ r₀ k T l ω)) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range t) fun l _ ↦
        (measurable_pi_iff.mpr fun a ↦ by
          simp_rw [actionStateMax_apply]
          exact ((stateMaxReward_stronglyMeasurable st hst
            (stochRbsReward_stronglyMeasurable st hst γ r₀ k T l) (st a)).mono
            ((stochFiltration S A k T).le (l * k))).measurable).stronglyMeasurable
    have hsm2 : StronglyMeasurable (fun ω : SampleSpace S A k T ↦
        (1 - γ • actionPolicyMatrix P π)⁻¹ *ᵥ cumStochNoise st P hst γ r₀ k T t ω) :=
      (measurable_pi_iff.mpr fun a ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        (cumStochNoise_stronglyMeasurable st P hst γ r₀ k T t b).const_mul
          _).measurable).stronglyMeasurable
    exact hsm1.sub hsm2
  have hsup_eq : (fun ω ↦ ⨆ p : Policy st × Policy st,
      ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω - qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun p : Policy st × Policy st ↦
        ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω -
          qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) := by
    ext ω
    exact le_antisymm
      (ciSup_le fun p ↦ Finset.le_sup' (fun q : Policy st × Policy st ↦
        ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t q.1 ω -
          qDrift st P hst γ hγ₀ hγ₁ r₀ k T t q.2 ω‖) (Finset.mem_univ p))
      (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦
        le_ciSup (f := fun q : Policy st × Policy st ↦
          ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t q.1 ω -
            qDrift st P hst γ hγ₀ hγ₁ r₀ k T t q.2 ω‖) (Finite.bddAbove_range _) p)
  have hsup_sm : StronglyMeasurable (fun ω ↦ ⨆ p : Policy st × Policy st,
      ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω -
        qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) :=
    hsup_eq ▸ stronglyMeasurable_finset_sup' Finset.univ_nonempty
      fun p _ ↦ ((hpi_sm p.1).sub (hpi_sm p.2)).norm
  have hpt : ∀ ω, (⨆ p : Policy st × Policy st,
      ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω - qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) ≤
      (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ := fun ω ↦
    ciSup_le fun p ↦ qDrift_sub_norm_le st P hst hγ₀ hγ₁ r₀ k T htT p.1 p.2 ω
  have hint_rhs :=
    (integrable_norm_cumStochNoise st P hst hγ₀ hγ₁ hr₀ hk htT).const_mul (2 / (1 - γ))
  have hint_lhs : Integrable (fun ω ↦ ⨆ p : Policy st × Policy st,
      ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω -
        qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) (sampleMeasure P k T) :=
    hint_rhs.mono' hsup_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_trans (norm_nonneg _)
        (le_ciSup (f := fun q : Policy st × Policy st ↦
          ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t q.1 ω -
            qDrift st P hst γ hγ₀ hγ₁ r₀ k T t q.2 ω‖)
          (Finite.bddAbove_range _) (Classical.arbitrary (Policy st × Policy st))))]
      exact hpt ω)
  calc ∫ ω, (⨆ p : Policy st × Policy st,
          ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω -
            qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) ∂(sampleMeasure P k T)
      ≤ ∫ ω, (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ ∂(sampleMeasure P k T) :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (2 / (1 - γ)) * ∫ ω, ‖cumStochNoise st P hst γ r₀ k T t ω‖ ∂(sampleMeasure P k T) :=
        integral_const_mul _ _

/-- Sub-Gaussian $\ell^\infty$ expectation bound for the maximum policy $Q$-drift difference. -/
theorem integral_sup'_qDrift_le_sqrt [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0)
    {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T) :
    ∫ ω, (⨆ p : Policy st × Policy st,
        ‖qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.1 ω -
          qDrift st P hst γ hγ₀ hγ₁ r₀ k T t p.2 ω‖) ∂(sampleMeasure P k T) ≤
      (2 / (1 - γ)) * √(2 * ((rMax st hst r₀) ^ 2 / (k * (1 - γ ^ 2))) *
        Real.log (2 * Fintype.card A)) := by
  have := nonempty_of_surjective hst
  have hsub := integral_pi_norm_le_sqrt_of_hasSubgaussianMGF
    (fun a ↦ hasSubgaussianMGF_cumStochNoise_paper st P hst hγ₀ hγ₁ hr₀ hk htT a)
  rw [Real.coe_toNNReal _
    (div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (by nlinarith)))] at hsub
  exact (integral_sup'_qDrift_le st P hst hγ₀ hγ₁ hr₀ hk htT).trans
    (mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_two (sub_pos.mpr hγ₁).le))

private lemma qVal_stochRbs_diff_le [Fintype S] [Nonempty S] [Fintype A] (st : A → S)
    (P : A → PMF S) (hst : Function.Surjective st) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (htT : t ≤ T) {ε₁ : ℝ}
    (ht_decay : rMax st hst r₀ * γ ^ t ≤ ε₁ * (1 - γ)) (ω : SampleSpace S A k T)
    (π' : Policy st) (s : S) :
    qVal P r₀ hγ₀ hγ₁ π' (π' s) -
        qVal P r₀ hγ₀ hγ₁ (stochRbsGreedyPolicy st hst γ r₀ k T t ω)
          (stochRbsGreedyPolicy st hst γ r₀ k T t ω s) ≤
      ε₁ + (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ := by
  set r_t := stochRbsReward st hst γ r₀ k T t ω
  set π_t := stochRbsGreedyPolicy st hst γ r₀ k T t ω
  have h1 : qVal P r_t hγ₀ hγ₁ π' (π' s) - qVal P r_t hγ₀ hγ₁ π_t (π_t s) ≤ ε₁ := by
    rw [qVal_apply_policy, qVal_apply_policy]
    have hopt_nonpos :=
      policyVal_nonpos_of_nonpos P r_t hγ₀ hγ₁ π' (stochRbsReward_nonpos st hst hγ₀ hr₀ k T t ω) s
    have hgreed_ge : -(γ ^ t * rMax st hst r₀) / (1 - γ) ≤ policyVal P r_t hγ₀ hγ₁ π_t s := by
      refine div_one_sub_le_policyVal_of_ge P r_t hγ₀ hγ₁ π_t (fun s' ↦ ?_) s
      dsimp [π_t, r_t]; rw [stochRbsGreedyPolicy_apply_eq]
      exact neg_pow_mul_rMax_le_stateMaxReward st hst hγ₀ hr₀ htT ω s'
    have hdiv : -ε₁ ≤ -(γ ^ t * rMax st hst r₀) / (1 - γ) := by
      rw [le_div_iff₀ (sub_pos.mpr hγ₁)]; linarith
    linarith
  have h2 := (le_abs_self _).trans
    (qDrift_sub_apply_policy_le st P hst hγ₀ hγ₁ r₀ k T htT π' π_t ω s)
  have hsplit : qVal P r₀ hγ₀ hγ₁ π' (π' s) - qVal P r₀ hγ₀ hγ₁ π_t (π_t s) =
      (qVal P r_t hγ₀ hγ₁ π' (π' s) - qVal P r_t hγ₀ hγ₁ π_t (π_t s)) +
        (qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π' ω (π' s) -
          qDrift st P hst γ hγ₀ hγ₁ r₀ k T t π_t ω (π_t s)) := by simp [qDrift_apply]; ring
  linarith

private lemma probReal_norm_cumStochNoise_lt_ge [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₁ : τ < 1)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T)
    {δ : ℝ} (hδ : 0 < δ)
    (hk_bound : (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (2 * δ ^ 2 * (1 - γ ^ 2)) ≤ (k : ℝ)) :
    τ ≤ (sampleMeasure P k T).real {ω | ‖cumStochNoise st P hst γ r₀ k T t ω‖ < δ} := by
  set μ := sampleMeasure P k T
  set Z := cumStochNoise st P hst γ r₀ k T t
  have := nonempty_of_surjective hst
  have hm_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ₁
  have hnm : NullMeasurableSet {ω | δ ≤ ‖Z ω‖} μ :=
    ((norm_cumStochNoise_stronglyMeasurable st P hst γ r₀ k T t).measurable
      measurableSet_Ici).nullMeasurableSet
  rw [show {ω | ‖Z ω‖ < δ} = {ω | δ ≤ ‖Z ω‖}ᶜ by ext ω; simp [not_le],
    probReal_compl_eq_one_sub₀ hnm]
  suffices htail : μ.real {ω | δ ≤ ‖Z ω‖} ≤ 1 - τ by linarith
  by_cases hzero : γ = 0 ∨ rMax st hst r₀ = 0
  · have hae : ∀ a : A, (fun ω ↦ Z ω a) =ᵐ[μ] 0 := fun a ↦ by
      have hsub := hasSubgaussianMGF_cumStochNoise st P hst hγ₀ hγ₁ hr₀ hk htT a
      have hc0 : Real.toNNReal (γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2))) = 0 := by
        rcases hzero with rfl | hr <;> simp [*]
      exact (hc0 ▸ hsub).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : μ {ω | δ ≤ ‖Z ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_ball_iff Finset.univ.countable_toSet).mpr fun a _ ↦ hae a] with ω hω
      have hZ0 : Z ω = 0 := funext fun a ↦ hω a (Finset.mem_univ a)
      simp [hZ0, hδ]
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; exact h1τ.le
  · push Not at hzero
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ₀ hzero.1.symm
    have hrMax_pos : 0 < rMax st hst r₀ :=
      lt_of_le_of_ne (rMax_nonneg_of_nonpos hst hr₀) hzero.2.symm
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
    have htail_sg := measureReal_norm_cumStochNoise_ge_le st P hst hγ₀ hγ₁ hr₀ hk htT hδ.le
    rw [Real.coe_toNNReal _ (by positivity)] at htail_sg
    have hexp_le : Real.log (2 * Fintype.card A / (1 - τ)) ≤
        δ ^ 2 / (2 * (γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2)))) := by
      have h1 : (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) ≤
          (k : ℝ) * (2 * δ ^ 2 * (1 - γ ^ 2)) := (div_le_iff₀ (by positivity)).mp hk_bound
      have h2 : Real.log (2 * Fintype.card A / (1 - τ)) ≤
          2 * k * δ ^ 2 * (1 - γ ^ 2) / (rMax st hst r₀) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hrMax_pos)]; linarith
      have h3 : 2 * k * δ ^ 2 * (1 - γ ^ 2) / (rMax st hst r₀) ^ 2 ≤
          2 * k * δ ^ 2 * (1 - γ ^ 2) / (γ ^ 2 * (rMax st hst r₀) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
      refine h2.trans (h3.trans_eq ?_)
      field_simp [hk_pos.ne', h1γ2.ne', hγ_pos.ne', hrMax_pos.ne']; ring
    refine htail_sg.trans ?_
    calc 2 * Fintype.card A *
          Real.exp (-δ ^ 2 / (2 * (γ ^ 2 * (rMax st hst r₀) ^ 2 / (4 * k * (1 - γ ^ 2)))))
        ≤ 2 * Fintype.card A * Real.exp (-Real.log (2 * Fintype.card A / (1 - τ))) := by
          gcongr; rw [neg_div]; exact neg_le_neg hexp_le
      _ = 1 - τ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) h1τ)]
          field_simp [hm_pos.ne', h1τ.ne']

/-- Proof-faithful Stochastic RB-S convergence guarantee yielding non-strict $2\varepsilon$
optimality with probability at least $\tau$. -/
theorem stochRbs_two_eps_optimal_prob [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) (hε : 0 < ε)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T)
    (hk_bound : 4 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ))
    (ht_bound : Real.log (rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ)) :
    τ ≤ (sampleMeasure P k T).real
      {ω | IsEpsOptimalLe P r₀ hst hγ₀ hγ₁ (2 * ε) (stochRbsGreedyPolicy st hst γ r₀ k T t ω)} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have ht_decay := mul_pow_le_of_log_div_one_sub_le hγ₀ hγ₁ (rMax_nonneg_of_nonpos hst hr₀)
    (mul_pos hε h1γ) ht_bound
  have := nonempty_of_surjective hst
  have hm1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlog_pos : 0 ≤ Real.log (2 * Fintype.card A / (1 - τ)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hτ₁)).mpr (by linarith))
  have hk_delta : (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (2 * (ε * (1 - γ) / 2) ^ 2 * (1 - γ ^ 2)) ≤ (k : ℝ) := by
    have h24 : 2 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
        (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ 4 * (rMax st hst r₀) ^ 2 *
          Real.log (2 * Fintype.card A / (1 - τ)) / (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by nlinarith : 2 * (rMax st hst r₀) ^ 2 ≤ 4 * (rMax st hst r₀) ^ 2) hlog_pos)
        (by positivity)
    have heq : (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
        (2 * (ε * (1 - γ) / 2) ^ 2 * (1 - γ ^ 2)) = 2 * (rMax st hst r₀) ^ 2 *
          Real.log (2 * Fintype.card A / (1 - τ)) / (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) := by
      have h1γ2 : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
      rw [h1γ2]; field_simp [h1γ.ne', hε.ne', (by linarith : (1 + γ) ≠ 0)]
    exact heq.symm ▸ h24.trans hk_bound
  refine (probReal_norm_cumStochNoise_lt_ge st P hst hγ₀ hγ₁ hτ₁ hr₀ hk htT
    (div_pos (mul_pos hε h1γ) zero_lt_two) hk_delta).trans (measureReal_mono ?_)
  intro ω hω
  refine policyVal_sub_le_of_qVal_sub_le P r₀ hst hγ₀ hγ₁ fun π' s ↦ ?_
  have hnoise : (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ ≤ ε :=
    ((mul_le_mul_of_nonneg_left hω.le (div_nonneg zero_le_two h1γ.le)).trans_eq
      (by field_simp [h1γ.ne']))
  exact (qVal_stochRbs_diff_le st P hst hγ₀ hγ₁ hr₀ htT ht_decay ω π' s).trans (by linarith)

private lemma probReal_norm_cumStochNoise_lt_eps_ge [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₁ : τ < 1)
    (hε : 0 < ε) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T)
    (hk_bound : 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ))
    (ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ)) :
    τ ≤ (sampleMeasure P k T).real {ω | ‖cumStochNoise st P hst γ r₀ k T t ω‖ < ε * (1 - γ) / 4} ∧
      ∀ ω, ‖cumStochNoise st P hst γ r₀ k T t ω‖ < ε * (1 - γ) / 4 →
        IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (stochRbsGreedyPolicy st hst γ r₀ k T t ω) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have ht_bound' : Real.log (rMax st hst r₀ / ((ε / 2) * (1 - γ))) / (1 - γ) ≤ (t : ℝ) := by
    simpa only [show rMax st hst r₀ / ((ε / 2) * (1 - γ)) =
      2 * rMax st hst r₀ / (ε * (1 - γ)) by field_simp [hε.ne', h1γ.ne']] using ht_bound
  have ht_decay := mul_pow_le_of_log_div_one_sub_le hγ₀ hγ₁ (rMax_nonneg_of_nonpos hst hr₀)
    (mul_pos (half_pos hε) h1γ) ht_bound'
  have hk_delta : (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (2 * (ε * (1 - γ) / 4) ^ 2 * (1 - γ ^ 2)) ≤ (k : ℝ) := by
    have heq : (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
        (2 * (ε * (1 - γ) / 4) ^ 2 * (1 - γ ^ 2)) = 8 * (rMax st hst r₀) ^ 2 *
          Real.log (2 * Fintype.card A / (1 - τ)) / (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) := by
      have h1γ2 : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
      rw [h1γ2]; field_simp [h1γ.ne', hε.ne', (by linarith : (1 + γ) ≠ 0)]; ring
    exact heq.symm ▸ hk_bound
  refine ⟨probReal_norm_cumStochNoise_lt_ge st P hst hγ₀ hγ₁ hτ₁ hr₀ hk htT
    (div_pos (mul_pos hε h1γ) (by norm_num)) hk_delta, fun ω hω ↦ ?_⟩
  refine isEpsOptimalPolicy_of_qVal_sub_lt P r₀ hst hγ₀ hγ₁ fun π' s ↦ ?_
  have hnoise : (2 / (1 - γ)) * ‖cumStochNoise st P hst γ r₀ k T t ω‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left hω (div_pos zero_lt_two h1γ)).trans_eq
      (by field_simp [h1γ.ne']; ring)
  exact (qVal_stochRbs_diff_le st P hst hγ₀ hγ₁ hr₀ htT ht_decay ω π' s).trans_lt (by linarith)

/-- Repaired $\varepsilon$-optimal Stochastic RB-S convergence guarantee with constant `8` and
confidence at least $\tau$. -/
theorem stochRbs_eps_optimal_prob [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₁ : τ < 1) (hε : 0 < ε)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T)
    (hk_bound : 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ))
    (ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ)) :
    τ ≤ (sampleMeasure P k T).real
      {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (stochRbsGreedyPolicy st hst γ r₀ k T t ω)} := by
  obtain ⟨hprob, himp⟩ := probReal_norm_cumStochNoise_lt_eps_ge st P hst hγ₀ hγ₁ hτ₁ hε hr₀ hk htT
    hk_bound ht_bound
  exact hprob.trans (measureReal_mono himp)

/-- Rescaled $\varepsilon$-optimal Stochastic RB-S convergence guarantee with constant `16` and
confidence at least $\tau$. -/
theorem stochRbs_eps_optimal_prob_factor16 [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ < 1) (hε : 0 < ε) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ}
    (hk : 0 < k) (htT : t ≤ T)
    (hk_bound : 16 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ))
    (ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ)) :
    τ ≤ (sampleMeasure P k T).real
      {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (stochRbsGreedyPolicy st hst γ r₀ k T t ω)} := by
  have := nonempty_of_surjective hst
  have hm1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlog_pos : 0 ≤ Real.log (2 * Fintype.card A / (1 - τ)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hτ₁)).mpr (by linarith))
  refine stochRbs_eps_optimal_prob st P hst hγ₀ hγ₁ hτ₁ hε hr₀ hk htT (le_trans ?_ hk_bound)
    ht_bound
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (by nlinarith : 8 * (rMax st hst r₀) ^ 2 ≤ 16 * (rMax st hst r₀) ^ 2) hlog_pos)
    (by positivity)

/-- Failure-probability formulation of $\varepsilon$-optimal Stochastic RB-S convergence:
for failure probability $\delta > 0$, choosing $k \ge 8 r_{\max}^2 \log(2|A|/\delta) /
(\varepsilon^2 (1-\gamma)^3 (1+\gamma))$ yields $\varepsilon$-optimality with probability at least
$1 - \delta$. -/
theorem stochRbs_eps_optimal_prob_one_sub [Fintype S] [Nonempty S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S)
    (hst : Function.Surjective st) {γ δ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ : 0 < δ)
    (hε : 0 < ε) {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {k T t : ℕ} (hk : 0 < k) (htT : t ≤ T)
    (hk_bound : 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / δ) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ))
    (ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ)) :
    1 - δ ≤ (sampleMeasure P k T).real
      {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (stochRbsGreedyPolicy st hst γ r₀ k T t ω)} := by
  refine stochRbs_eps_optimal_prob st P hst hγ₀ hγ₁ (sub_lt_self 1 hδ) hε hr₀ hk htT ?_ ht_bound
  simpa only [sub_sub_cancel] using hk_bound

end ConvergenceTheory

/-! ### 2. Sample Complexity and Federated / Parallel Speedup Corollaries -/

section Corollaries

variable {S A : Type*}

/-- Total number of transition samples $M = m \cdot k \cdot t$. -/
def totalSamples (m k t : ℕ) : ℕ := m * k * t

lemma totalSamples_def (m k t : ℕ) : totalSamples m k t = m * k * t := by rfl

@[simp, grind =]
lemma totalSamples_apply (m k t : ℕ) : totalSamples m k t = m * k * t := by rfl

/-- Minimal positive batch size achieving the sub-Gaussian concentration bound. -/
noncomputable def minBatchSize (m : ℕ) (rMaxVal γ τ ε : ℝ) : ℕ :=
  max 1 ⌈8 * rMaxVal ^ 2 * Real.log (2 * (m : ℝ) / (1 - τ)) /
    (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ))⌉₊

lemma minBatchSize_def (m : ℕ) (rMaxVal γ τ ε : ℝ) :
    minBatchSize m rMaxVal γ τ ε =
      max 1 ⌈8 * rMaxVal ^ 2 * Real.log (2 * (m : ℝ) / (1 - τ)) /
        (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ))⌉₊ := by rfl

/-- Minimal number of Stochastic RB-S iterations achieving bias $\le \varepsilon / 2$. -/
noncomputable def minSteps (rMaxVal γ ε : ℝ) : ℕ :=
  ⌈Real.log (2 * rMaxVal / (ε * (1 - γ))) / (1 - γ)⌉₊

lemma minSteps_def (rMaxVal γ ε : ℝ) :
    minSteps rMaxVal γ ε = ⌈Real.log (2 * rMaxVal / (ε * (1 - γ))) / (1 - γ)⌉₊ := by rfl

private lemma minBatchSize_le {m : ℕ} (hm : 1 ≤ m) (rMaxVal : ℝ) {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    (minBatchSize m rMaxVal γ τ ε : ℝ) ≤ 8 * rMaxVal ^ 2 * Real.log (2 * (m : ℝ) / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog_pos : 0 ≤ Real.log (2 * (m : ℝ) / (1 - τ)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hτ₁)).mpr (by linarith))
  have hx0 : 0 ≤ 8 * rMaxVal ^ 2 * Real.log (2 * (m : ℝ) / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog_pos)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_pos.mpr hγ₁).le 3)) (by linarith))
  rw [minBatchSize_def]
  rcases le_or_gt 1 ⌈8 * rMaxVal ^ 2 * Real.log (2 * (m : ℝ) / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ))⌉₊ with hle | hgt
  · rw [max_eq_right hle]; exact (Nat.ceil_lt_add_one hx0).le
  · rw [max_eq_left hgt.le]; simp [hx0]

private lemma minSteps_le (rMaxVal γ ε : ℝ) :
    (minSteps rMaxVal γ ε : ℝ) ≤
      max 0 (Real.log (2 * rMaxVal / (ε * (1 - γ))) / (1 - γ)) + 1 := by
  rw [minSteps_def]
  rcases le_or_gt (Real.log (2 * rMaxVal / (ε * (1 - γ))) / (1 - γ)) 0 with hle | hpos
  · rw [Nat.ceil_eq_zero.mpr hle, max_eq_left hle]; norm_num
  · rw [max_eq_right hpos.le]; exact (Nat.ceil_lt_add_one hpos.le).le

/-- Explicit non-asymptotic sample complexity bound for $\varepsilon$-optimal Stochastic RB-S at
confidence $\tau$. -/
theorem stochRbs_sample_complexity [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) (hε : 0 < ε)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) :
    let k := minBatchSize (Fintype.card A) (rMax st hst r₀) γ τ ε
    let t := minSteps (rMax st hst r₀) γ ε
    τ ≤ (sampleMeasure P k t).real
        {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε (stochRbsGreedyPolicy st hst γ r₀ k t t ω)} ∧
      (totalSamples (Fintype.card A) k t : ℝ) ≤
        Fintype.card A *
          (8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
            (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1) *
          (max 0 (Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ)) + 1) := by
  intro k t
  have hk_pos : 0 < k :=
    lt_of_lt_of_le Nat.zero_lt_one (by dsimp [k]; rw [minBatchSize_def]; exact le_max_left 1 _)
  have hk_bound : 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      dsimp [k]; rw [minBatchSize_def]; exact le_max_right 1 _))
  have ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) := by
    dsimp [t]; rw [minSteps_def]; exact Nat.le_ceil _
  refine ⟨stochRbs_eps_optimal_prob st P hst hγ₀ hγ₁ hτ₁ hε hr₀ hk_pos le_rfl hk_bound ht_bound,
    ?_⟩
  have := nonempty_of_surjective hst
  have hk_le :=
    minBatchSize_le (Fintype.card_pos (α := A)) (rMax st hst r₀) (ε := ε) hγ₀ hγ₁ hτ₀ hτ₁
  have ht_le := minSteps_le (rMax st hst r₀) γ ε
  have hk_nn : 0 ≤ 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1 := (Nat.cast_nonneg k).trans hk_le
  rw [totalSamples_apply, Nat.cast_mul, Nat.cast_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg _)) ht_le (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hk_nn)

/-- Federated sample space for $K$ parallel agents each drawing $k_{\mathrm{agent}}$
independent samples per communication round $l \in \mathrm{Fin}\ T$. -/
abbrev FederatedSampleSpace (S A : Type*) (K kAgent T : ℕ) := Fin T × Fin K × Fin kAgent × A → S

/-- Product probability measure on `FederatedSampleSpace S A K kAgent T`. -/
noncomputable def federatedSampleMeasure [Fintype A] [MeasurableSpace S] (P : A → PMF S)
    (K kAgent T : ℕ) : Measure (FederatedSampleSpace S A K kAgent T) :=
  Measure.pi (fun p : Fin T × Fin K × Fin kAgent × A ↦ (P p.2.2.2).toMeasure)

lemma federatedSampleMeasure_def [Fintype A] [MeasurableSpace S] (P : A → PMF S)
    (K kAgent T : ℕ) :
    federatedSampleMeasure P K kAgent T =
      Measure.pi (fun p : Fin T × Fin K × Fin kAgent × A ↦ (P p.2.2.2).toMeasure) := by rfl

/-- `federatedSampleMeasure P K kAgent T` is a probability measure on `FederatedSampleSpace`. -/
instance instIsProbabilityMeasureFederatedSampleMeasure [Fintype A] [MeasurableSpace S]
    (P : A → PMF S) (K kAgent T : ℕ) :
    IsProbabilityMeasure (federatedSampleMeasure P K kAgent T) := by
  rw [federatedSampleMeasure_def]; infer_instance

/-- Equivalence flattening agent-batch pairs `(j, i) : Fin K × Fin kAgent` into
`Fin (K * kAgent)`. -/
def federatedIndexEquiv (A : Type*) (K kAgent T : ℕ) :
    (Fin T × Fin K × Fin kAgent × A) ≃ (Fin T × Fin (K * kAgent) × A) where
  toFun p := (p.1, finProdFinEquiv (p.2.1, p.2.2.1), p.2.2.2)
  invFun q := (q.1, (finProdFinEquiv.symm q.2.1).1, (finProdFinEquiv.symm q.2.1).2, q.2.2)
  left_inv p := by rcases p with ⟨t, j, i, a⟩; simp
  right_inv q := by rcases q with ⟨t, u, a⟩; simp only [Prod.mk.eta, Equiv.apply_symm_apply]

@[simp, grind =]
lemma federatedIndexEquiv_apply (A : Type*) (K kAgent T : ℕ)
    (p : Fin T × Fin K × Fin kAgent × A) :
    federatedIndexEquiv A K kAgent T p = (p.1, finProdFinEquiv (p.2.1, p.2.2.1), p.2.2.2) := by rfl

@[simp, grind =]
lemma federatedIndexEquiv_symm_apply (A : Type*) (K kAgent T : ℕ)
    (q : Fin T × Fin (K * kAgent) × A) :
    (federatedIndexEquiv A K kAgent T).symm q =
      (q.1, (finProdFinEquiv.symm q.2.1).1, (finProdFinEquiv.symm q.2.1).2, q.2.2) := by rfl

/-- Measurable equivalence between `FederatedSampleSpace S A K kAgent T` and
`SampleSpace S A (K * kAgent) T`. -/
def federatedMeasEquiv (S A : Type*) [MeasurableSpace S] (K kAgent T : ℕ) :
    FederatedSampleSpace S A K kAgent T ≃ᵐ SampleSpace S A (K * kAgent) T :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ S) (federatedIndexEquiv A K kAgent T)

@[simp, grind =]
lemma federatedMeasEquiv_apply (S A : Type*) [MeasurableSpace S] (K kAgent T : ℕ)
    (ω : FederatedSampleSpace S A K kAgent T) (q : Fin T × Fin (K * kAgent) × A) :
    federatedMeasEquiv S A K kAgent T ω q =
      ω (q.1, (finProdFinEquiv.symm q.2.1).1, (finProdFinEquiv.symm q.2.1).2, q.2.2) := by
  simp [federatedMeasEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- `federatedMeasEquiv` pushes `federatedSampleMeasure P K kAgent T` forward to
`sampleMeasure P (K * kAgent) T`. -/
theorem measurePreserving_federatedMeasEquiv [Fintype A] [MeasurableSpace S]
    (P : A → PMF S) (K kAgent T : ℕ) :
    MeasurePreserving (federatedMeasEquiv S A K kAgent T)
      (federatedSampleMeasure P K kAgent T) (sampleMeasure P (K * kAgent) T) := by
  rw [federatedSampleMeasure_def, sampleMeasure_def]
  exact measurePreserving_piCongrLeft
    (fun q : Fin T × Fin (K * kAgent) × A ↦ (P q.2.2).toMeasure)
    (federatedIndexEquiv A K kAgent T)

/-- Local empirical transition matrix computed by agent `j : Fin K` at round `l : Fin T`. -/
noncomputable def federatedAgentAvgStateMatrix {K kAgent T : ℕ} (l : Fin T) (j : Fin K)
    (ω : FederatedSampleSpace S A K kAgent T) : Matrix A S ℝ := by
  classical exact ((kAgent : ℝ)⁻¹) • ∑ i : Fin kAgent,
    Matrix.of fun a s' ↦ if ω (l, j, i, a) = s' then 1 else 0

lemma federatedAgentAvgStateMatrix_def [DecidableEq S] {K kAgent T : ℕ} (l : Fin T) (j : Fin K)
    (ω : FederatedSampleSpace S A K kAgent T) :
    federatedAgentAvgStateMatrix l j ω = ((kAgent : ℝ)⁻¹) • ∑ i : Fin kAgent,
      Matrix.of fun a s' ↦ if ω (l, j, i, a) = s' then 1 else 0 := by
  ext a s'
  dsimp only [federatedAgentAvgStateMatrix]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ω (l, j, i, a) = s' <;> simp [h]

@[simp, grind =]
lemma federatedAgentAvgStateMatrix_apply [DecidableEq S] {K kAgent T : ℕ} (l : Fin T) (j : Fin K)
    (ω : FederatedSampleSpace S A K kAgent T) (a : A) (s' : S) :
    federatedAgentAvgStateMatrix l j ω a s' =
      (∑ i : Fin kAgent, if ω (l, j, i, a) = s' then (1 : ℝ) else 0) / kAgent := by
  simp [federatedAgentAvgStateMatrix_def, Matrix.sum_apply, div_eq_inv_mul]

/-- Globally aggregated empirical transition matrix across all `K` agents at round `l`. -/
noncomputable def federatedAvgStateMatrix {K kAgent T : ℕ} (l : Fin T)
    (ω : FederatedSampleSpace S A K kAgent T) : Matrix A S ℝ :=
  ((K : ℝ)⁻¹) • ∑ j : Fin K, federatedAgentAvgStateMatrix l j ω

lemma federatedAvgStateMatrix_def {K kAgent T : ℕ} (l : Fin T)
    (ω : FederatedSampleSpace S A K kAgent T) :
    federatedAvgStateMatrix l ω =
      ((K : ℝ)⁻¹) • ∑ j : Fin K, federatedAgentAvgStateMatrix l j ω := by rfl

@[simp, grind =]
lemma federatedAvgStateMatrix_apply [DecidableEq S] {K kAgent T : ℕ} (l : Fin T)
    (ω : FederatedSampleSpace S A K kAgent T) (a : A) (s' : S) :
    federatedAvgStateMatrix l ω a s' =
      (∑ j : Fin K, (∑ i : Fin kAgent, if ω (l, j, i, a) = s' then (1 : ℝ) else 0) / kAgent) /
        K := by
  simp [federatedAvgStateMatrix_def, Matrix.sum_apply, div_eq_inv_mul]

/-- Two-stage federated empirical transition averaging agrees with `sampleAvgStateMatrix`
under `federatedMeasEquiv`. -/
theorem federatedAvgStateMatrix_eq_sampleAvgStateMatrix [MeasurableSpace S] {K kAgent T : ℕ}
    (l : Fin T) (ω : FederatedSampleSpace S A K kAgent T) :
    federatedAvgStateMatrix l ω =
      sampleAvgStateMatrix l (federatedMeasEquiv S A K kAgent T ω) := by
  classical
  ext a s'
  rw [federatedAvgStateMatrix_apply, sampleAvgStateMatrix_apply]
  have hsum : (∑ j : Fin K, ∑ i : Fin kAgent, if ω (l, j, i, a) = s' then (1 : ℝ) else 0) =
      ∑ u : Fin (K * kAgent),
        if federatedMeasEquiv S A K kAgent T ω (l, u, a) = s' then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ by simp
  rw [← Finset.sum_div, div_div, mul_comm (kAgent : ℝ) (K : ℝ), ← Nat.cast_mul, hsum]

/-- Federated Stochastic RB-S reward iterate across `K` parallel agents each sampling `kAgent`
transitions per round. -/
noncomputable def federatedRbsReward [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (K kAgent T : ℕ) : ℕ → FederatedSampleSpace S A K kAgent T → A → ℝ
  | 0, _, a => r₀ a
  | l + 1, ω, a =>
    if hl : l < T then
      let r := federatedRbsReward st hst γ r₀ K kAgent T l ω
      r a - actionStateMax st hst r a +
        γ * ((∑ j : Fin K,
          (∑ i : Fin kAgent, stateMaxReward st hst r (ω (⟨l, hl⟩, j, i, a))) / kAgent) / K)
    else federatedRbsReward st hst γ r₀ K kAgent T l ω a

lemma federatedRbsReward_zero [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (K kAgent T : ℕ) (ω : FederatedSampleSpace S A K kAgent T) (a : A) :
    federatedRbsReward st hst γ r₀ K kAgent T 0 ω a = r₀ a := by rfl

lemma federatedRbsReward_succ_lt [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (K kAgent T : ℕ) {l : ℕ} (hl : l < T)
    (ω : FederatedSampleSpace S A K kAgent T) (a : A) :
    federatedRbsReward st hst γ r₀ K kAgent T (l + 1) ω a =
      federatedRbsReward st hst γ r₀ K kAgent T l ω a -
        actionStateMax st hst (federatedRbsReward st hst γ r₀ K kAgent T l ω) a +
        γ * ((∑ j : Fin K, (∑ i : Fin kAgent,
          stateMaxReward st hst (federatedRbsReward st hst γ r₀ K kAgent T l ω)
            (ω (⟨l, hl⟩, j, i, a))) / kAgent) / K) := by
  change (if hl' : l < T then _ else _) = _; simp [hl]

lemma federatedRbsReward_succ_ge [Fintype A] (st : A → S) (hst : Function.Surjective st) (γ : ℝ)
    (r₀ : A → ℝ) (K kAgent T : ℕ) {l : ℕ} (hl : T ≤ l)
    (ω : FederatedSampleSpace S A K kAgent T) (a : A) :
    federatedRbsReward st hst γ r₀ K kAgent T (l + 1) ω a =
      federatedRbsReward st hst γ r₀ K kAgent T l ω a := by
  change (if hl' : l < T then _ else _) = _; simp [Nat.not_lt.mpr hl]

/-- Exact trajectory equivalence between `federatedRbsReward` and batch-`K * kAgent`
`stochRbsReward` under `federatedMeasEquiv`. -/
theorem federatedRbsReward_eq_stochRbsReward [Fintype A] [MeasurableSpace S] (st : A → S)
    (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) {K kAgent T : ℕ} (t : ℕ)
    (ω : FederatedSampleSpace S A K kAgent T) :
    federatedRbsReward st hst γ r₀ K kAgent T t ω =
      stochRbsReward st hst γ r₀ (K * kAgent) T t (federatedMeasEquiv S A K kAgent T ω) := by
  induction t with
  | zero => ext a; simp [federatedRbsReward_zero]
  | succ t ih =>
    ext a
    by_cases ht : t < T
    · rw [federatedRbsReward_succ_lt st hst γ r₀ K kAgent T ht,
        stochRbsReward_succ_lt st hst γ r₀ (K * kAgent) T ht, ih]
      congr 1
      have hsum : (∑ j : Fin K, ∑ i : Fin kAgent,
          stateMaxReward st hst (stochRbsReward st hst γ r₀ (K * kAgent) T t
            (federatedMeasEquiv S A K kAgent T ω)) (ω (⟨t, ht⟩, j, i, a))) =
          ∑ u : Fin (K * kAgent),
            stateMaxReward st hst (stochRbsReward st hst γ r₀ (K * kAgent) T t
              (federatedMeasEquiv S A K kAgent T ω))
              (federatedMeasEquiv S A K kAgent T ω (⟨t, ht⟩, u, a)) := by
        rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ by simp
      rw [← Finset.sum_div, div_div, mul_comm (kAgent : ℝ) (K : ℝ), ← Nat.cast_mul, hsum,
        mul_div_assoc]
    · rw [federatedRbsReward_succ_ge st hst γ r₀ K kAgent T (Nat.not_lt.mp ht),
        stochRbsReward_succ_ge st hst γ r₀ (K * kAgent) T (Nat.not_lt.mp ht), ih]

/-- Greedy policy output by Federated Stochastic RB-S after `t` communication rounds. -/
noncomputable def federatedRbsGreedyPolicy [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (K kAgent T t : ℕ) (ω : FederatedSampleSpace S A K kAgent T) :
    Policy st :=
  greedyRewardPolicy st hst (federatedRbsReward st hst γ r₀ K kAgent T t ω)

lemma federatedRbsGreedyPolicy_def [Fintype A] (st : A → S) (hst : Function.Surjective st)
    (γ : ℝ) (r₀ : A → ℝ) (K kAgent T t : ℕ) (ω : FederatedSampleSpace S A K kAgent T) :
    federatedRbsGreedyPolicy st hst γ r₀ K kAgent T t ω =
      greedyRewardPolicy st hst (federatedRbsReward st hst γ r₀ K kAgent T t ω) := by rfl

/-- Exact equivalence between `federatedRbsGreedyPolicy` and batch-`K * kAgent`
`stochRbsGreedyPolicy` under `federatedMeasEquiv`. -/
theorem federatedRbsGreedyPolicy_eq_stochRbsGreedyPolicy [Fintype A] [MeasurableSpace S]
    (st : A → S) (hst : Function.Surjective st) (γ : ℝ) (r₀ : A → ℝ) {K kAgent T : ℕ}
    (t : ℕ) (ω : FederatedSampleSpace S A K kAgent T) :
    federatedRbsGreedyPolicy st hst γ r₀ K kAgent T t ω =
      stochRbsGreedyPolicy st hst γ r₀ (K * kAgent) T t
        (federatedMeasEquiv S A K kAgent T ω) := by
  rw [federatedRbsGreedyPolicy_def, stochRbsGreedyPolicy_def,
    federatedRbsReward_eq_stochRbsReward st hst γ r₀ t ω]

/-- Federated / parallel Stochastic RB-S achieves identical $\varepsilon$-optimality probability
$\ge \tau$ in $t$ communication rounds with $K$ agents each drawing $k_{\mathrm{agent}} \ge k / K$
transitions per round. -/
theorem federatedRbs_eps_optimal_prob [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₁ : τ < 1) (hε : 0 < ε)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {K kAgent T t : ℕ} (hK : 0 < K)
    (hkAgent : 0 < kAgent) (htT : t ≤ T)
    (hk_bound : 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ ((K * kAgent : ℕ) : ℝ))
    (ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ)) :
    τ ≤ (federatedSampleMeasure P K kAgent T).real
      {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε
        (federatedRbsGreedyPolicy st hst γ r₀ K kAgent T t ω)} := by
  obtain ⟨hprob, himp⟩ := probReal_norm_cumStochNoise_lt_eps_ge st P hst hγ₀ hγ₁ hτ₁ hε hr₀
    (Nat.mul_pos hK hkAgent) htT hk_bound ht_bound
  let G : Set (SampleSpace S A (K * kAgent) T) :=
    {ω' | ‖cumStochNoise st P hst γ r₀ (K * kAgent) T t ω'‖ < ε * (1 - γ) / 4}
  have hG_meas : MeasurableSet G :=
    (norm_cumStochNoise_stronglyMeasurable st P hst γ r₀ (K * kAgent) T t).measurable
      measurableSet_Iio
  have hpre_eq : (federatedSampleMeasure P K kAgent T).real
      ((federatedMeasEquiv S A K kAgent T) ⁻¹' G) =
      (sampleMeasure P (K * kAgent) T).real G := by
    rw [Measure.real, Measure.real,
      (measurePreserving_federatedMeasEquiv P K kAgent T).measure_preimage
        hG_meas.nullMeasurableSet]
  refine hprob.trans (hpre_eq ▸ measureReal_mono (fun ω hω ↦ ?_))
  simp only [Set.mem_ofPred_eq, federatedRbsGreedyPolicy_eq_stochRbsGreedyPolicy]
  exact himp _ hω

/-- Federated sample complexity: splitting the batch across `K ≥ 1` agents reduces per-agent
sample count linearly by `1 / K` while running for `t` communication rounds. -/
theorem federatedRbs_sample_complexity [Fintype S] [Nonempty S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (st : A → S) (P : A → PMF S) (hst : Function.Surjective st)
    {γ τ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) (hε : 0 < ε)
    {r₀ : A → ℝ} (hr₀ : ∀ a : A, r₀ a ≤ 0) {K : ℕ} (hK : 0 < K) :
    let kTotal := minBatchSize (Fintype.card A) (rMax st hst r₀) γ τ ε
    let kAgent := (kTotal + K - 1) / K
    let t := minSteps (rMax st hst r₀) γ ε
    τ ≤ (federatedSampleMeasure P K kAgent t).real
        {ω | IsEpsOptimalPolicy P r₀ hst hγ₀ hγ₁ ε
          (federatedRbsGreedyPolicy st hst γ r₀ K kAgent t t ω)} ∧
      (totalSamples (Fintype.card A) kAgent t : ℝ) ≤
        Fintype.card A *
          (8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
            ((K : ℝ) * ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1) *
          (max 0 (Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ)) + 1) := by
  intro kTotal kAgent t
  have hkTotal_pos : 0 < kTotal :=
    lt_of_lt_of_le Nat.zero_lt_one
      (by dsimp [kTotal]; rw [minBatchSize_def]; exact le_max_left 1 _)
  have hkAgent_pos : 0 < kAgent := Nat.div_pos (by omega) hK
  have hprod_ge : kTotal ≤ K * kAgent := by
    have hdm := Nat.div_add_mod (kTotal + K - 1) K
    have hmod : (kTotal + K - 1) % K < K := Nat.mod_lt _ hK
    change kTotal ≤ K * ((kTotal + K - 1) / K); omega
  have hk_bound : 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) ≤ ((K * kAgent : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr (by
      dsimp [kTotal]; rw [minBatchSize_def]; exact le_max_right 1 _)).trans
      (Nat.cast_le.mpr hprod_ge))
  have ht_bound : Real.log (2 * rMax st hst r₀ / (ε * (1 - γ))) / (1 - γ) ≤ (t : ℝ) := by
    dsimp [t]; rw [minSteps_def]; exact Nat.le_ceil _
  refine ⟨federatedRbs_eps_optimal_prob st P hst hγ₀ hγ₁ hτ₁ hε hr₀ hK hkAgent_pos le_rfl
    hk_bound ht_bound, ?_⟩
  have := nonempty_of_surjective hst
  have hkTotal_le :=
    minBatchSize_le (Fintype.card_pos (α := A)) (rMax st hst r₀) (ε := ε) hγ₀ hγ₁ hτ₀ hτ₁
  have hK_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hkAgent_le : (kAgent : ℝ) ≤ 8 * (rMax st hst r₀) ^ 2 *
      Real.log (2 * Fintype.card A / (1 - τ)) / ((K : ℝ) * ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1 := by
    have hnat : K * kAgent ≤ kTotal + K - 1 := Nat.mul_div_le (kTotal + K - 1) K
    have hreal : (K : ℝ) * kAgent ≤ (kTotal : ℝ) + K - 1 := by
      have : (kTotal + K - 1 : ℕ) + 1 = kTotal + K := by omega
      have h1 : ((K * kAgent : ℕ) : ℝ) + 1 ≤ ((kTotal + K : ℕ) : ℝ) :=
        by exact_mod_cast (by omega)
      push_cast at h1; linarith
    calc (kAgent : ℝ) = ((K : ℝ) * kAgent) / K := by field_simp [hK_r.ne']
      _ ≤ (8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
            (ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + K) / K := by
          gcongr; linarith
      _ = 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
            ((K : ℝ) * ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1 := by
          rw [add_div, div_self hK_r.ne', div_div]; congr 2; ring
  have ht_le := minSteps_le (rMax st hst r₀) γ ε
  have hk_nn : 0 ≤ 8 * (rMax st hst r₀) ^ 2 * Real.log (2 * Fintype.card A / (1 - τ)) /
      ((K : ℝ) * ε ^ 2 * (1 - γ) ^ 3 * (1 + γ)) + 1 := (Nat.cast_nonneg kAgent).trans hkAgent_le
  rw [totalSamples_apply, Nat.cast_mul, Nat.cast_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hkAgent_le (Nat.cast_nonneg _)) ht_le
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hk_nn)

end Corollaries

end Papers.arxiv_2407_06712
