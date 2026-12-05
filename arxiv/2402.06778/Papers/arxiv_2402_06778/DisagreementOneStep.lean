module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.MixingAndQuasiNewton

/-!
# Mean-Sequence Recurrences and One-Step Disagreement Bounds for Unconstrained DQN

Establishes the mean-sequence recurrences (`eq:dqn_mean_x_update`–`eq:dqn_mean_z_update`),
one-step consensus-disagreement inequalities (`\label{lem:sequence_bounds}`,
`eq:disagreement_x`–`eq:lemma_disagreement_z`), self-contained cumulative `ℓ₂` contraction
(`cum_l2_contraction_le`), coupled cumulative bounds on `X^{(k)}` and `V^{(k)}`
(`eq:sqrt_X_V_definition`–`eq:V_bound`), constructive step-size smallness thresholds, and the
constant step-size remark (`sections/convergence_analysis.tex` Remark 1) for `arXiv:2402.06778v1`,
under standard Lean axioms.

## Main declarations

* **Mean-sequence recurrences**: `agentMean_x_succ`, `agentMeanVec_x_succ`, `agentMean_v_succ`,
  `agentMean_v_eq_agentMean_jointGrad`, `agentMeanVec_v_eq_agentMeanVec_jointGrad`,
  `agentMean_z_zero`, `agentMean_z_succ`.
* **One-step disagreement bounds (Lemma 2)**: `agentDisagreement_x_succ`,
  `agentDisagreement_v_succ`, `agentDisagreement_z_zero`, `agentDisagreement_z_succ`,
  `norm_d_le_mul_v`, `norm_d_le_q_mul_v`, `one_le_stepSizeRatio`,
  `norm_agentDisagreement_scaleAgents_le`, `disagreement_z_le`, `disagreement_z_succ_le`,
  `disagreement_x_succ_le`, `norm_x_succ_sub_x_le`, `disagreement_v_succ_le`.
* **Cumulative `ℓ₂` bounds**: `cumDisagreementX`, `cumDisagreementV`, `cumProgressR`,
  `cum_l2_contraction_le`, `cum_l2_triangle_le`, `cumDisagreementX_le`, `cumDisagreementV_le`,
  `dqnAlphaCrit`, `dqnLamV_lt_one_of_lt_crit`, `dqnRho_mul_lt_half_of_lt_crit`.
* **Constant step-size remark**: `isBoundedStepSchedule_const`, `remark1_const_stepsize_cond`.

## Source correspondence

* `sections/appendices/appendix.tex` (`arXiv:2402.06778v1`, §A `L14–116`): mean updates
  (`eq:dqn_mean_x_update`–`eq:dqn_mean_z_update`), Lemma 2 (`\label{lem:sequence_bounds}`),
  and cumulative bounds (`eq:sqrt_X_V_definition`–`eq:V_bound`).
* `sections/convergence_analysis.tex` (`arXiv:2402.06778v1`, `L27–29`): Remark 1 on constant
  step-sizes.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

/-! ### 1. Mean-Sequence Recurrences -/

section MeanRecurrences

private lemma agentMeanVec_eq_of_agentMean_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : PiLp 2 fun _ : ι ↦ E} (h : agentMean u = agentMean v) :
    agentMeanVec u = agentMeanVec v := by
  by_cases hne : Nonempty ι
  · obtain ⟨i⟩ := hne
    simpa only [agentMean_apply] using congrArg (fun w ↦ w i) h
  · have h0 : ∀ w : PiLp 2 fun _ : ι ↦ E, agentMeanVec w = 0 := fun w ↦ by
      have hempty : IsEmpty ι := not_nonempty_iff.mp hne
      simp [agentMeanVec_def]
    rw [h0 u, h0 v]

theorem agentMean_x_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentMean (x (k + 1)) = agentMean (x k) + agentMean (scaleAgents (α k) (z k)) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.2.2.1 k, agentMean_kronIdMap_of_mem_doublyStochastic hW, agentMean_add]

theorem agentMeanVec_x_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentMeanVec (x (k + 1)) =
      agentMeanVec (x k) + agentMeanVec (scaleAgents (α k) (z k)) := by
  have h := agentMeanVec_eq_of_agentMean_eq
    ((agentMean_x_succ hW hdqn k).trans (agentMean_add _ _).symm)
  simpa only [agentMeanVec_add] using h

theorem agentMean_v_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentMean (v (k + 1)) =
      agentMean (v k) + agentMean (jointGrad g (x (k + 1))) - agentMean (jointGrad g (x k)) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.2.2.2.1 k, agentMean_kronIdMap_of_mem_doublyStochastic hW, agentMean_sub,
    agentMean_add]

theorem agentMean_v_eq_agentMean_jointGrad {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) :
    ∀ k, agentMean (v k) = agentMean (jointGrad g (x k)) := by
  intro k
  induction k with
  | zero =>
    rw [isDQNSequence_iff] at hdqn
    rw [hdqn.1]
  | succ k ih =>
    rw [agentMean_v_succ hW hdqn k, ih, add_sub_cancel_left]

theorem agentMeanVec_v_eq_agentMeanVec_jointGrad {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentMeanVec (v k) = agentMeanVec (jointGrad g (x k)) :=
  agentMeanVec_eq_of_agentMean_eq (agentMean_v_eq_agentMean_jointGrad hW hdqn k)

theorem agentMean_z_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) :
    agentMean (z 0) = agentMean (d 0) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.1, agentMean_kronIdMap_of_mem_doublyStochastic hW]

theorem agentMean_z_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentMean (z (k + 1)) = agentMean (d (k + 1)) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.2.2.2.2 k, agentMean_kronIdMap_of_mem_doublyStochastic hW]

end MeanRecurrences

/-! ### 2. Disagreement Recurrences and One-Step Bounds -/

section OneStepBounds

private lemma one_le_sqrt_min_card {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] :
    1 ≤ Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)) := by
  have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  have hi : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_min hk hi)

theorem agentDisagreement_x_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentDisagreement (x (k + 1)) = kronIdMap (W - meanProjMatrix ι)
      (agentDisagreement (x k) + agentDisagreement (scaleAgents (α k) (z k))) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.2.2.1 k, agentDisagreement_kronIdMap_of_mem_doublyStochastic hW,
    agentDisagreement_add]

theorem agentDisagreement_v_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentDisagreement (v (k + 1)) =
      kronIdMap (W - meanProjMatrix ι) (agentDisagreement (v k)) +
        kronIdMap (W - meanProjMatrix ι)
          (jointGrad g (x (k + 1)) - jointGrad g (x k)) := by
  rw [isDQNSequence_iff] at hdqn
  have hsub : v k + jointGrad g (x (k + 1)) - jointGrad g (x k) =
      v k + (jointGrad g (x (k + 1)) - jointGrad g (x k)) := add_sub_assoc _ _ _
  have hvk : kronIdMap (W - meanProjMatrix ι) (v k) =
      kronIdMap (W - meanProjMatrix ι) (agentDisagreement (v k)) := by
    rw [← agentDisagreement_kronIdMap_eq_sub_meanProj hW,
      agentDisagreement_kronIdMap_of_mem_doublyStochastic hW]
  rw [hdqn.2.2.2.2.1 k, agentDisagreement_kronIdMap_eq_sub_meanProj hW, hsub, map_add, hvk]

theorem agentDisagreement_z_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) :
    agentDisagreement (z 0) = kronIdMap (W - meanProjMatrix ι) (d 0) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.1, agentDisagreement_kronIdMap_eq_sub_meanProj hW]

theorem agentDisagreement_z_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    agentDisagreement (z (k + 1)) = kronIdMap (W - meanProjMatrix ι) (d (k + 1)) := by
  rw [isDQNSequence_iff] at hdqn
  rw [hdqn.2.2.2.2.2 k, agentDisagreement_kronIdMap_eq_sub_meanProj hW]

theorem norm_d_le_mul_v {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ) :
    ‖d k‖ ≤ γ * ‖v k‖ := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC i₀)
    have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
    rw [isDQNSequence_iff] at hdqn
    have hsq : ‖d k‖ ^ 2 ≤ (γ * ‖v k‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hdqn.2.2.1 k i, norm_neg, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC i).norm_toEuclideanLin_le (v k i)) 2
    exact le_of_sq_le_sq hsq (mul_nonneg hγ (norm_nonneg _))
  · have hd0 : d k = 0 := by ext i; exact (hne ⟨i⟩).elim
    have hv0 : v k = 0 := by ext i; exact (hne ⟨i⟩).elim
    rw [hd0, hv0, norm_zero, mul_zero]

theorem norm_d_le_q_mul_v {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] {W : Matrix ι ι ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ) :
    ‖d k‖ ≤ (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) * ‖v k‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hle : γ ≤ γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)) :=
    le_mul_of_one_le_right hγ one_le_sqrt_min_card
  exact (norm_d_le_mul_v hdqn hC).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem one_le_stepSizeRatio {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℕ → ι → ℝ} {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) :
    1 ≤ rα := by
  rw [isBoundedStepSchedule_iff] at hα
  rcases hα with ⟨hαmax, hrα0, hbd, hratio⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmean_pos : 0 < meanStepSize (α 0) := by
    rw [meanStepSize_def]
    exact mul_pos (inv_pos.mpr hcard_pos)
      (Finset.sum_pos (fun i _ ↦ (hbd 0 i).1) Finset.univ_nonempty)
  have hmean_le : meanStepSize (α 0) ≤ αmax := by
    rw [meanStepSize_def]
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α 0 i
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, αmax :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hbd 0 i).2)
            (inv_nonneg.mpr hcard_pos.le)
      _ = αmax := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard_pos.ne']
  have h1 : αmax ≤ rα * αmax := (hratio 0).trans (mul_le_mul_of_nonneg_left hmean_le hrα0)
  nlinarith

private lemma agentDisagreement_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (c • x) = c • agentDisagreement x := by
  ext i
  simp only [agentDisagreement_apply, PiLp.smul_apply, agentMeanVec_def, Finset.smul_sum]
  rw [smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm c (Fintype.card ι : ℝ)⁻¹]

private lemma scaleAgents_decomp {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ι → ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    scaleAgents α x =
      scaleAgents α (agentDisagreement x) +
        scaleAgents (fun i ↦ α i - meanStepSize α) (agentMean x) +
        meanStepSize α • agentMean x := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, scaleAgents_apply, agentDisagreement_apply,
    agentMean_apply, smul_sub, sub_smul]
  abel

private lemma agentMean_scaleAgents_sub_meanStepSize {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ι → ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean (scaleAgents (fun i ↦ α i - meanStepSize α) (agentMean x)) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext j
  simp only [agentMean_apply, PiLp.zero_apply]
  have hscalar : ∑ i : ι, (α i - meanStepSize α) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      meanStepSize_def]
    field_simp [hcard]
    ring
  rw [agentMeanVec_def]
  have hsum : ∑ i : ι, (scaleAgents (fun i ↦ α i - meanStepSize α) (agentMean x)) i =
      (∑ i : ι, (α i - meanStepSize α)) • agentMeanVec x := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [scaleAgents_apply, agentMean_apply]
  change (Fintype.card ι : ℝ)⁻¹ •
      ∑ i : ι, (scaleAgents (fun i ↦ α i - meanStepSize α) (agentMean x)) i = 0
  rw [hsum, hscalar, zero_smul, smul_zero]

private lemma norm_smul_meanStepSize_agentMean_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ι → ℝ} {αmax : ℝ}
    (hα : ∀ i, |α i| ≤ αmax) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖meanStepSize α • agentMean x‖ ≤
      ‖agentMean (scaleAgents α x)‖ + αmax * ‖agentDisagreement x‖ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean_eq : agentMean (scaleAgents α x) =
      agentMean (scaleAgents α (agentDisagreement x)) + meanStepSize α • agentMean x := by
    conv_lhs => rw [scaleAgents_decomp α x]
    rw [agentMean_add, agentMean_add, agentMean_scaleAgents_sub_meanStepSize, add_zero]
    congr 1
    ext j
    rw [agentMean_apply, agentMeanVec_def, PiLp.smul_apply]
    have hsum_const : ∑ i : ι, (meanStepSize α • agentMean x).ofLp i =
        (Fintype.card ι : ℝ) • (meanStepSize α • agentMeanVec x) := by
      have hterm : (fun i : ι ↦ (meanStepSize α • agentMean x).ofLp i) =
          fun _ ↦ meanStepSize α • agentMeanVec x := funext fun i ↦ by
        change (meanStepSize α • agentMean x) i = _
        rw [PiLp.smul_apply, agentMean_apply]
      rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum_const, smul_smul, inv_mul_cancel₀ hcard, one_smul, agentMean_apply]
  have hsub : meanStepSize α • agentMean x =
      agentMean (scaleAgents α x) - agentMean (scaleAgents α (agentDisagreement x)) := by
    rw [hmean_eq, add_sub_cancel_left]
  rw [hsub]
  calc ‖agentMean (scaleAgents α x) - agentMean (scaleAgents α (agentDisagreement x))‖
      ≤ ‖agentMean (scaleAgents α x)‖ + ‖agentMean (scaleAgents α (agentDisagreement x))‖ :=
        norm_sub_le _ _
    _ ≤ ‖agentMean (scaleAgents α x)‖ + ‖scaleAgents α (agentDisagreement x)‖ :=
        add_le_add le_rfl (norm_agentMean_le _)
    _ ≤ ‖agentMean (scaleAgents α x)‖ + αmax * ‖agentDisagreement x‖ :=
        add_le_add le_rfl (norm_scaleAgents_le hα _)

private lemma abs_stepSize_sub_mean_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℕ → ι → ℝ} {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) (i : ι) :
    |α k i - meanStepSize (α k)| ≤ rα * meanStepSize (α k) := by
  have hr1 : 1 ≤ rα := one_le_stepSizeRatio hα
  rw [isBoundedStepSchedule_iff] at hα
  rcases hα with ⟨_, _, hbd, hratio⟩
  have hmean_pos : 0 < meanStepSize (α k) := by
    rw [meanStepSize_def]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (Finset.sum_pos (fun j _ ↦ (hbd k j).1) Finset.univ_nonempty)
  rw [abs_sub_le_iff]
  constructor
  · have h1 : α k i ≤ αmax := (hbd k i).2
    have h2 : αmax ≤ rα * meanStepSize (α k) := hratio k
    linarith
  · have h1 : 0 < α k i := (hbd k i).1
    have h2 : meanStepSize (α k) ≤ rα * meanStepSize (α k) :=
      le_mul_of_one_le_left hmean_pos.le hr1
    linarith

theorem norm_agentDisagreement_scaleAgents_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z : ℕ → PiLp 2 fun _ : ι ↦ E}
    {α : ℕ → ι → ℝ} {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    ‖agentDisagreement (scaleAgents (α k) (z k))‖ ≤
      αmax * (1 + rα) * ‖agentDisagreement (z k)‖ +
        rα * ‖agentMean (scaleAgents (α k) (z k))‖ := by
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hα_abs : ∀ i, |α k i| ≤ αmax := fun i ↦ by
    rw [abs_of_pos (hα_bd.2.2.1 k i).1]
    exact (hα_bd.2.2.1 k i).2
  have hmean_nn : 0 ≤ meanStepSize (α k) := by
    rw [meanStepSize_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ (hα_bd.2.2.1 k i).1.le)
  have hdecomp : agentDisagreement (scaleAgents (α k) (z k)) =
      agentDisagreement (scaleAgents (α k) (agentDisagreement (z k)) +
        scaleAgents (fun i ↦ α k i - meanStepSize (α k)) (agentMean (z k))) := by
    conv_lhs => rw [scaleAgents_decomp (α k) (z k)]
    rw [agentDisagreement_add, agentDisagreement_smul, agentDisagreement_agentMean, smul_zero,
      add_zero]
  have h1 : ‖agentDisagreement (scaleAgents (α k) (z k))‖ ≤
      αmax * ‖agentDisagreement (z k)‖ +
        (rα * meanStepSize (α k)) * ‖agentMean (z k)‖ := by
    rw [hdecomp]
    calc ‖agentDisagreement (scaleAgents (α k) (agentDisagreement (z k)) +
          scaleAgents (fun i ↦ α k i - meanStepSize (α k)) (agentMean (z k)))‖
        ≤ ‖scaleAgents (α k) (agentDisagreement (z k)) +
            scaleAgents (fun i ↦ α k i - meanStepSize (α k)) (agentMean (z k))‖ :=
          norm_agentDisagreement_le _
      _ ≤ ‖scaleAgents (α k) (agentDisagreement (z k))‖ +
            ‖scaleAgents (fun i ↦ α k i - meanStepSize (α k)) (agentMean (z k))‖ :=
          norm_add_le _ _
      _ ≤ αmax * ‖agentDisagreement (z k)‖ + (rα * meanStepSize (α k)) * ‖agentMean (z k)‖ :=
          add_le_add (norm_scaleAgents_le hα_abs _)
            (norm_scaleAgents_le (abs_stepSize_sub_mean_le hα k) _)
  have h2 : (rα * meanStepSize (α k)) * ‖agentMean (z k)‖ =
      rα * ‖meanStepSize (α k) • agentMean (z k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hmean_nn, mul_assoc]
  have h3 := mul_le_mul_of_nonneg_left
    (norm_smul_meanStepSize_agentMean_le hα_abs (z k)) hα_bd.2.1
  calc ‖agentDisagreement (scaleAgents (α k) (z k))‖
      ≤ αmax * ‖agentDisagreement (z k)‖ + rα * ‖meanStepSize (α k) • agentMean (z k)‖ := by
        rwa [← h2]
    _ ≤ αmax * ‖agentDisagreement (z k)‖ +
          rα * (‖agentMean (scaleAgents (α k) (z k))‖ + αmax * ‖agentDisagreement (z k)‖) :=
        add_le_add le_rfl h3
    _ = αmax * (1 + rα) * ‖agentDisagreement (z k)‖ +
          rα * ‖agentMean (scaleAgents (α k) (z k))‖ := by ring

theorem disagreement_z_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ) :
    ‖agentDisagreement (z k)‖ ≤
      mixingRate W * γ * (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) := by
  have hz_eq : agentDisagreement (z k) = kronIdMap (W - meanProjMatrix ι) (d k) := by
    cases k with
    | zero => exact agentDisagreement_z_zero hW hdqn
    | succ m => exact agentDisagreement_z_succ hW hdqn m
  have hv_split : v k = agentDisagreement (v k) + agentMean (v k) := by
    rw [agentDisagreement_def, sub_add_cancel]
  have hv_le : ‖v k‖ ≤ ‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖ := by
    conv_lhs => rw [hv_split]
    rw [agentMean_v_eq_agentMean_jointGrad hW hdqn k]
    exact norm_add_le _ _
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC i₀)
    have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
    calc ‖agentDisagreement (z k)‖
        = ‖kronIdMap (W - meanProjMatrix ι) (d k)‖ := by rw [hz_eq]
      _ ≤ mixingRate W * ‖d k‖ := by
          rw [mixingRate_def]; exact norm_kronIdMap_le_spectralNorm _ _
      _ ≤ mixingRate W * (γ * ‖v k‖) :=
          mul_le_mul_of_nonneg_left (norm_d_le_mul_v hdqn hC) hmix
      _ = mixingRate W * γ * ‖v k‖ := (mul_assoc _ _ _).symm
      _ ≤ mixingRate W * γ * (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) :=
          mul_le_mul_of_nonneg_left hv_le (mul_nonneg hmix hγ)
  · have hz0 : agentDisagreement (z k) = 0 := by ext i; exact (hne ⟨i⟩).elim
    have hv0 : agentDisagreement (v k) = 0 := by ext i; exact (hne ⟨i⟩).elim
    have hg0 : agentMean (jointGrad g (x k)) = 0 := by ext i; exact (hne ⟨i⟩).elim
    rw [hz0, hv0, hg0, norm_zero, add_zero, mul_zero]

theorem disagreement_z_succ_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C (k + 1) i) μ γ) :
    ‖agentDisagreement (z (k + 1))‖ ≤
      mixingRate W * γ *
        (‖agentDisagreement (v (k + 1))‖ + ‖agentMean (jointGrad g (x (k + 1)))‖) :=
  disagreement_z_le hW hdqn hC

theorem disagreement_z_le_q {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ) :
    ‖agentDisagreement (z k)‖ ≤
      mixingRate W * (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) *
        (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hle : γ ≤ γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)) :=
    le_mul_of_one_le_right hγ one_le_sqrt_min_card
  exact (disagreement_z_le hW hdqn hC).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (mixingRate_nonneg W)) (by positivity))

theorem disagreement_z_succ_le_q {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C (k + 1) i) μ γ) :
    ‖agentDisagreement (z (k + 1))‖ ≤
      mixingRate W * (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) *
        (‖agentDisagreement (v (k + 1))‖ + ‖agentMean (jointGrad g (x (k + 1)))‖) :=
  disagreement_z_le_q hW hdqn hC

theorem disagreement_x_succ_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) :
    ‖agentDisagreement (x (k + 1))‖ ≤
      mixingRate W * ‖agentDisagreement (x k)‖ +
        mixingRate W * rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
        mixingRate W ^ 2 * αmax * (1 + rα) * γ *
          (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) := by
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hcoeff_nn : 0 ≤ αmax * (1 + rα) := mul_nonneg hα_bd.1.le (by linarith [hα_bd.2.1])
  have hstep : ‖agentDisagreement (x (k + 1))‖ ≤
      mixingRate W * (‖agentDisagreement (x k)‖ +
        ‖agentDisagreement (scaleAgents (α k) (z k))‖) := by
    rw [agentDisagreement_x_succ hW hdqn k]
    calc ‖kronIdMap (W - meanProjMatrix ι)
          (agentDisagreement (x k) + agentDisagreement (scaleAgents (α k) (z k)))‖
        ≤ mixingRate W *
            ‖agentDisagreement (x k) + agentDisagreement (scaleAgents (α k) (z k))‖ := by
          rw [mixingRate_def]; exact norm_kronIdMap_le_spectralNorm _ _
      _ ≤ mixingRate W * (‖agentDisagreement (x k)‖ +
            ‖agentDisagreement (scaleAgents (α k) (z k))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hmix
  have hs := norm_agentDisagreement_scaleAgents_le (z := z) hα k
  have hz := mul_le_mul_of_nonneg_left (disagreement_z_le hW hdqn hC) hcoeff_nn
  have hcomb : ‖agentDisagreement (x k)‖ + ‖agentDisagreement (scaleAgents (α k) (z k))‖ ≤
      ‖agentDisagreement (x k)‖ +
        rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
        αmax * (1 + rα) * (mixingRate W * γ *
          (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖)) := by
    linarith
  calc ‖agentDisagreement (x (k + 1))‖
      ≤ mixingRate W * (‖agentDisagreement (x k)‖ +
          ‖agentDisagreement (scaleAgents (α k) (z k))‖) := hstep
    _ ≤ mixingRate W * (‖agentDisagreement (x k)‖ +
          rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
          αmax * (1 + rα) * (mixingRate W * γ *
            (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖))) :=
        mul_le_mul_of_nonneg_left hcomb hmix
    _ = mixingRate W * ‖agentDisagreement (x k)‖ +
          mixingRate W * rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
          mixingRate W ^ 2 * αmax * (1 + rα) * γ *
            (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) := by ring

theorem disagreement_x_succ_le_q {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) :
    ‖agentDisagreement (x (k + 1))‖ ≤
      mixingRate W * ‖agentDisagreement (x k)‖ +
        mixingRate W * rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
        mixingRate W ^ 2 * αmax * (1 + rα) *
          (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) *
          (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hle : γ ≤ γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)) :=
    le_mul_of_one_le_right hγ one_le_sqrt_min_card
  have hmul : mixingRate W ^ 2 * αmax * (1 + rα) * γ ≤
      mixingRate W ^ 2 * αmax * (1 + rα) *
        (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) := by
    refine mul_le_mul_of_nonneg_left hle ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hα_bd.1.le) (by linarith [hα_bd.2.1])
  exact (disagreement_x_succ_le hW hdqn hC hα).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmul (by positivity)))

theorem norm_x_succ_sub_x_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    ‖x (k + 1) - x k‖ ≤
      ‖agentDisagreement (x (k + 1))‖ + ‖agentDisagreement (x k)‖ +
        ‖agentMean (scaleAgents (α k) (z k))‖ := by
  have hdecomp : x (k + 1) - x k =
      (agentDisagreement (x (k + 1)) - agentDisagreement (x k)) +
        agentMean (scaleAgents (α k) (z k)) := by
    rw [agentDisagreement_def, agentDisagreement_def, agentMean_x_succ hW hdqn k]
    abel
  rw [hdecomp]
  calc ‖(agentDisagreement (x (k + 1)) - agentDisagreement (x k)) +
        agentMean (scaleAgents (α k) (z k))‖
      ≤ ‖agentDisagreement (x (k + 1)) - agentDisagreement (x k)‖ +
          ‖agentMean (scaleAgents (α k) (z k))‖ := norm_add_le _ _
    _ ≤ (‖agentDisagreement (x (k + 1))‖ + ‖agentDisagreement (x k)‖) +
          ‖agentMean (scaleAgents (α k) (z k))‖ := add_le_add (norm_sub_le _ _) le_rfl

theorem disagreement_v_succ_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) :
    ‖agentDisagreement (v (k + 1))‖ ≤
      (mixingRate W + mixingRate W ^ 3 * Lmax * αmax * (1 + rα) * γ) *
          ‖agentDisagreement (v k)‖ +
        mixingRate W * Lmax * (1 + mixingRate W) * ‖agentDisagreement (x k)‖ +
        mixingRate W ^ 3 * Lmax * αmax * (1 + rα) * γ * ‖agentMean (jointGrad g (x k))‖ +
        mixingRate W * Lmax * (1 + mixingRate W * rα) *
          ‖agentMean (scaleAgents (α k) (z k))‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf i₀).2.2.1.trans_le (hL i₀)).le
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hstep_v : ‖agentDisagreement (v (k + 1))‖ ≤
      mixingRate W * ‖agentDisagreement (v k)‖ +
        mixingRate W * ‖jointGrad g (x (k + 1)) - jointGrad g (x k)‖ := by
    rw [agentDisagreement_v_succ hW hdqn k]
    calc ‖kronIdMap (W - meanProjMatrix ι) (agentDisagreement (v k)) +
          kronIdMap (W - meanProjMatrix ι) (jointGrad g (x (k + 1)) - jointGrad g (x k))‖
        ≤ ‖kronIdMap (W - meanProjMatrix ι) (agentDisagreement (v k))‖ +
            ‖kronIdMap (W - meanProjMatrix ι)
              (jointGrad g (x (k + 1)) - jointGrad g (x k))‖ := norm_add_le _ _
      _ ≤ mixingRate W * ‖agentDisagreement (v k)‖ +
            mixingRate W * ‖jointGrad g (x (k + 1)) - jointGrad g (x k)‖ := by
          rw [mixingRate_def]
          exact add_le_add (norm_kronIdMap_le_spectralNorm _ _)
            (norm_kronIdMap_le_spectralNorm _ _)
  have hgrad : ‖jointGrad g (x (k + 1)) - jointGrad g (x k)‖ ≤ Lmax * ‖x (k + 1) - x k‖ :=
    (hasLipschitzGrad_jointObj hf hLmax hL).lipschitz (x (k + 1)) (x k)
  have hxdiff := norm_x_succ_sub_x_le hW hdqn k
  have hxsucc := disagreement_x_succ_le hW hdqn hC hα
  have hgrad_bd : ‖jointGrad g (x (k + 1)) - jointGrad g (x k)‖ ≤
      Lmax * (mixingRate W * ‖agentDisagreement (x k)‖ +
        mixingRate W * rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
        mixingRate W ^ 2 * αmax * (1 + rα) * γ *
          (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) +
        ‖agentDisagreement (x k)‖ + ‖agentMean (scaleAgents (α k) (z k))‖) :=
    hgrad.trans (mul_le_mul_of_nonneg_left (by linarith) hLmax)
  calc ‖agentDisagreement (v (k + 1))‖
      ≤ mixingRate W * ‖agentDisagreement (v k)‖ +
          mixingRate W * ‖jointGrad g (x (k + 1)) - jointGrad g (x k)‖ := hstep_v
    _ ≤ mixingRate W * ‖agentDisagreement (v k)‖ +
          mixingRate W * (Lmax * (mixingRate W * ‖agentDisagreement (x k)‖ +
            mixingRate W * rα * ‖agentMean (scaleAgents (α k) (z k))‖ +
            mixingRate W ^ 2 * αmax * (1 + rα) * γ *
              (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖) +
            ‖agentDisagreement (x k)‖ + ‖agentMean (scaleAgents (α k) (z k))‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_bd hmix)
    _ = (mixingRate W + mixingRate W ^ 3 * Lmax * αmax * (1 + rα) * γ) *
          ‖agentDisagreement (v k)‖ +
        mixingRate W * Lmax * (1 + mixingRate W) * ‖agentDisagreement (x k)‖ +
        mixingRate W ^ 3 * Lmax * αmax * (1 + rα) * γ * ‖agentMean (jointGrad g (x k))‖ +
        mixingRate W * Lmax * (1 + mixingRate W * rα) *
          ‖agentMean (scaleAgents (α k) (z k))‖ := by ring

theorem disagreement_v_succ_le_q {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) :
    ‖agentDisagreement (v (k + 1))‖ ≤
      (mixingRate W + mixingRate W ^ 3 * Lmax * αmax * (1 + rα) *
          (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)))) *
          ‖agentDisagreement (v k)‖ +
        mixingRate W * Lmax * (1 + mixingRate W) * ‖agentDisagreement (x k)‖ +
        mixingRate W ^ 3 * Lmax * αmax * (1 + rα) *
          (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) *
          ‖agentMean (jointGrad g (x k))‖ +
        mixingRate W * Lmax * (1 + mixingRate W * rα) *
          ‖agentMean (scaleAgents (α k) (z k))‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf i₀).2.2.1.trans_le (hL i₀)).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hle : γ ≤ γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)) :=
    le_mul_of_one_le_right hγ one_le_sqrt_min_card
  have hc : 0 ≤ mixingRate W ^ 3 * Lmax * αmax * (1 + rα) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mixingRate_nonneg W) 3) hLmax) hα_bd.1.le)
      (by linarith [hα_bd.2.1])
  have hmul : mixingRate W ^ 3 * Lmax * αmax * (1 + rα) * γ ≤
      mixingRate W ^ 3 * Lmax * αmax * (1 + rα) *
        (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))) :=
    mul_le_mul_of_nonneg_left hle hc
  refine (disagreement_v_succ_le hW hf hL hdqn hC hα).trans ?_
  gcongr

end OneStepBounds


end

end Papers.arxiv_2402_06778
