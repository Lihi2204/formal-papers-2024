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

public import Papers.arxiv_2402_06778.UnconstrainedSummability

/-!
# Global Convergence Theorems for Unconstrained DQN (Lemma 1, Corollary 1, Theorems 1–2)

Proves vanishing mean gradient and mean step (`tendsto_mean_grad_zero`,
`tendsto_mean_step_zero`, Lemma 1), vanishing mean gradient-tracking (`tendsto_mean_v_zero`,
Corollary 1), asymptotic agent consensus and limit-point optimality
(`tendsto_disagreement_zero`, `dqn_limit_point_isMinOn`, Theorem 1), and objective-value
convergence (`tendsto_aggAvgObj_mean_eq_min`, `tendsto_jointObj_eq_sum_min`, Theorem 2)
for `arXiv:2402.06778v2`, under standard Lean axioms.
-/

namespace Papers.arxiv_2402_06778

open Filter Topology
open scoped InnerProductSpace Matrix

public section

/-! ### 3. Main Convergence Theorems (Lemma 1, Corollary 1, Theorems 1–2) -/

section MainConvergenceTheorems

private lemma exists_min_aggAvgObj {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax) :
    ∃ xStar : EuclideanSpace ℝ κ, IsMinOn (aggAvgObj f) Set.univ xStar := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  obtain ⟨xStar, _, hxStar⟩ := exists_isMinOn_of_continuous_coercive
    ⟨(0 : EuclideanSpace ℝ κ), Set.mem_univ _⟩ isClosed_univ
    (hasLipschitzGrad_aggAvgObj hf hLmax hL).continuous (tendsto_aggAvgObj_cobounded hf)
  exact ⟨xStar, hxStar⟩

private lemma tendsto_zero_of_sum_range_sq_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {C : ℝ}
    (hC : 0 ≤ C) (hsum : ∀ t : ℕ, ∑ l ∈ Finset.range (t + 1), u l ^ 2 ≤ C) :
    Tendsto u atTop (nhds 0) := by
  have hrange : ∀ n : ℕ, ∑ l ∈ Finset.range n, u l ^ 2 ≤ C := fun n ↦ by
    cases n with
    | zero => simpa using hC
    | succ m => exact hsum m
  have hsumm : Summable (fun l ↦ u l ^ 2) := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hrange
  have hsq : Tendsto (fun k ↦ Real.sqrt (u k ^ 2)) atTop (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsumm.tendsto_atTop_zero
  simpa only [Real.sqrt_zero, fun k ↦ Real.sqrt_sq (hu k)] using hsq

/-- **Lemma 1 (part 2, `eq:mean_gradient`)**: under `αmax < dqnStepBound`, the mean gradient norm
`‖agentMean (jointGrad g (x k))‖` and `‖agentMeanVec (jointGrad g (x k))‖` converge to `0`. -/
theorem tendsto_mean_grad_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    Tendsto (fun k ↦ ‖agentMean (jointGrad g (x k))‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) := by
  obtain ⟨xStar, hxStar⟩ := exists_min_aggAvgObj hf hL
  obtain ⟨B, hB, _, hG_sum, _, _, _⟩ :=
    mean_grad_sq_summable_of_dqn hW hf hL hdqn hC hα h_step hxStar
  have hvec : Tendsto (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) :=
    tendsto_zero_of_sum_range_sq_le (fun _ ↦ norm_nonneg _) hB hG_sum
  have hmean : Tendsto (fun k ↦ ‖agentMean (jointGrad g (x k))‖) atTop (nhds 0) := by
    simp_rw [norm_agentMean_eq]
    simpa only [mul_zero] using hvec.const_mul (Real.sqrt (Fintype.card ι : ℝ))
  exact ⟨hmean, hvec⟩

/-- **Lemma 1 (part 1)**: under `αmax < dqnStepBound`, the scaled mean step
`‖agentMean (scaleAgents (α k) (z k))‖` and `‖agentMean (x (k + 1)) - agentMean (x k)‖` converge
to `0`. -/
theorem tendsto_mean_step_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    Tendsto (fun k ↦ ‖agentMean (scaleAgents (α k) (z k))‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖agentMean (x (k + 1)) - agentMean (x k)‖) atTop (nhds 0) := by
  obtain ⟨xStar, hxStar⟩ := exists_min_aggAvgObj hf hL
  obtain ⟨B, hB, _, _, _, _, hR_bd⟩ :=
    mean_grad_sq_summable_of_dqn hW hf hL hdqn hC hα h_step hxStar
  have hS_sum : ∀ t : ℕ, ∑ l ∈ Finset.range (t + 1),
      ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 ≤ B ^ 2 := fun t ↦ by
    have hRt := Real.sqrt_le_iff.mp (cumProgressR_def g x z α t ▸ hR_bd t)
    have hle : ∑ l ∈ Finset.range (t + 1), ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 ≤
        ∑ l ∈ Finset.range (t + 1), (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
          ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2) :=
      Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    exact hle.trans hRt.2
  have hstep_z : Tendsto (fun k ↦ ‖agentMean (scaleAgents (α k) (z k))‖) atTop (nhds 0) :=
    tendsto_zero_of_sum_range_sq_le (fun _ ↦ norm_nonneg _) (sq_nonneg B) hS_sum
  have hW_ds : W ∈ doublyStochastic ℝ ι := ((isConsensusMixing_iff W).mp hW).1
  have hdiff : Tendsto (fun k ↦ ‖agentMean (x (k + 1)) - agentMean (x k)‖) atTop (nhds 0) :=
    hstep_z.congr fun k ↦ by rw [agentMean_x_succ hW_ds hdqn k, add_sub_cancel_left]
  exact ⟨hstep_z, hdiff⟩

/-- **Corollary 1 (`eq:mean_gradient_tracking`)**: the mean gradient-tracking direction satisfies
`‖agentMean (v k)‖ → 0` as `k → ∞`. -/
theorem tendsto_mean_v_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    Tendsto (fun k ↦ ‖agentMean (v k)‖) atTop (nhds 0) := by
  have hW_ds : W ∈ doublyStochastic ℝ ι := ((isConsensusMixing_iff W).mp hW).1
  simpa only [agentMean_v_eq_agentMean_jointGrad hW_ds hdqn] using
    (tendsto_mean_grad_zero hW hf hL hdqn hC hα h_step).1

/-- **Theorem 1 (`thm:convergence_to_the_mean`)**: all disagreement errors
`agentDisagreement (x k)`, `agentDisagreement (v k)`, and `agentDisagreement (z k)` converge to
`0`, and each agent's state `x k i` converges to the network mean `agentMeanVec (x k)`. -/
theorem tendsto_disagreement_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    Tendsto (fun k ↦ ‖agentDisagreement (x k)‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖agentDisagreement (v k)‖) atTop (nhds 0) ∧
      Tendsto (fun k ↦ ‖agentDisagreement (z k)‖) atTop (nhds 0) ∧
      ∀ i : ι, Tendsto (fun k ↦ x k i - agentMeanVec (x k)) atTop (nhds 0) := by
  obtain ⟨xStar, hxStar⟩ := exists_min_aggAvgObj hf hL
  obtain ⟨B, hB, _, _, hX_bd, hV_bd, _⟩ :=
    mean_grad_sq_summable_of_dqn hW hf hL hdqn hC hα h_step hxStar
  have hx_sum : ∀ t : ℕ, ∑ l ∈ Finset.range (t + 1), ‖agentDisagreement (x l)‖ ^ 2 ≤ B ^ 2 :=
    fun t ↦ (Real.sqrt_le_iff.mp (cumDisagreementX_def x t ▸ hX_bd t)).2
  have hv_sum : ∀ t : ℕ, ∑ l ∈ Finset.range (t + 1), ‖agentDisagreement (v l)‖ ^ 2 ≤ B ^ 2 :=
    fun t ↦ (Real.sqrt_le_iff.mp (cumDisagreementV_def v t ▸ hV_bd t)).2
  have htx : Tendsto (fun k ↦ ‖agentDisagreement (x k)‖) atTop (nhds 0) :=
    tendsto_zero_of_sum_range_sq_le (fun _ ↦ norm_nonneg _) (sq_nonneg B) hx_sum
  have htv : Tendsto (fun k ↦ ‖agentDisagreement (v k)‖) atTop (nhds 0) :=
    tendsto_zero_of_sum_range_sq_le (fun _ ↦ norm_nonneg _) (sq_nonneg B) hv_sum
  have hW_ds : W ∈ doublyStochastic ℝ ι := ((isConsensusMixing_iff W).mp hW).1
  have htg : Tendsto (fun k ↦ ‖agentMean (jointGrad g (x k))‖) atTop (nhds 0) :=
    (tendsto_mean_grad_zero hW hf hL hdqn hC hα h_step).1
  have htz : Tendsto (fun k ↦ ‖agentDisagreement (z k)‖) atTop (nhds 0) := by
    have hupper : Tendsto (fun k ↦ mixingRate W * γ *
        (‖agentDisagreement (v k)‖ + ‖agentMean (jointGrad g (x k))‖)) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using (htv.add htg).const_mul (mixingRate W * γ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ norm_nonneg _) (fun k ↦ disagreement_z_le hW_ds hdqn (hC k))
  have hti : ∀ i : ι, Tendsto (fun k ↦ x k i - agentMeanVec (x k)) atTop (nhds 0) := fun i ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htx (fun _ ↦ norm_nonneg _) fun k ↦ by
        simpa only [agentDisagreement_apply] using PiLp.norm_apply_le (agentDisagreement (x k)) i)
  exact ⟨htx, htv, htz, hti⟩

private lemma tendsto_aggAvgGrad_mean_zero {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    Tendsto (fun k ↦ aggAvgGrad g (agentMeanVec (x k))) atTop (nhds 0) := by
  have htx := (tendsto_disagreement_zero hW hf hL hdqn hC hα h_step).1
  have htg := (tendsto_mean_grad_zero hW hf hL hdqn hC hα h_step).2
  have hupper : Tendsto (fun k ↦
      Lmax / Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (x k)‖ +
        ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      (htx.const_mul (Lmax / Real.sqrt (Fintype.card ι : ℝ))).add htg
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  calc ‖aggAvgGrad g (agentMeanVec (x k))‖
      = ‖(aggAvgGrad g (agentMeanVec (x k)) - agentMeanVec (jointGrad g (x k))) +
          agentMeanVec (jointGrad g (x k))‖ := by rw [sub_add_cancel]
    _ ≤ ‖aggAvgGrad g (agentMeanVec (x k)) - agentMeanVec (jointGrad g (x k))‖ +
          ‖agentMeanVec (jointGrad g (x k))‖ := norm_add_le _ _
    _ ≤ Lmax / Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (x k)‖ +
          ‖agentMeanVec (jointGrad g (x k))‖ :=
        add_le_add (norm_aggAvgGrad_sub_agentMeanVec_le hf hL (x k)) le_rfl

private lemma bounded_agentMeanVec_of_dqn {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℕ, ‖agentMeanVec (x t)‖ ≤ R := by
  obtain ⟨xStar, hxStar⟩ := exists_min_aggAvgObj hf hL
  obtain ⟨B, _, hobj, _, _, _, _⟩ :=
    mean_grad_sq_summable_of_dqn hW hf hL hdqn hC hα h_step hxStar
  have hcoerc :=
    Filter.tendsto_atTop.mp (tendsto_aggAvgObj_cobounded hf) (aggAvgObj f xStar + B + 1)
  obtain ⟨s, hs, hs_ge⟩ := hcoerc.exists_mem
  have hbd : Bornology.IsBounded sᶜ :=
    Bornology.isCobounded_compl_iff.mp (by simpa using Bornology.isCobounded_def.mpr hs)
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ κ)
  refine ⟨max R 0, le_max_right _ _, fun t ↦ ?_⟩
  have hnt : agentMeanVec (x t) ∉ s := fun hmem ↦ by linarith [hs_ge _ hmem, hobj t]
  have hball := hR hnt
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  exact hball.trans (le_max_left _ _)

/-- **Limit-point existence and first-order optimality** (`sections/convergence_analysis.tex:56`):
the mean sequence `agentMeanVec (x k)` admits a convergent subsequence, and every subsequential
limit point `xInf` globally minimizes `aggAvgObj f` and satisfies `aggAvgGrad g xInf = 0`. -/
theorem dqn_limit_point_isMinOn {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι)) :
    (∃ (φ : ℕ → ℕ) (xInf : EuclideanSpace ℝ κ), StrictMono φ ∧
      Tendsto (fun k ↦ agentMeanVec (x (φ k))) atTop (nhds xInf)) ∧
    (∀ (φ : ℕ → ℕ) (xInf : EuclideanSpace ℝ κ), StrictMono φ →
      Tendsto (fun k ↦ agentMeanVec (x (φ k))) atTop (nhds xInf) →
      IsMinOn (aggAvgObj f) Set.univ xInf ∧ aggAvgGrad g xInf = 0) := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  have hsmooth := hasLipschitzGrad_aggAvgObj hf hLmax hL
  refine ⟨?_, ?_⟩
  · obtain ⟨R, _, hR⟩ := bounded_agentMeanVec_of_dqn hW hf hL hdqn hC hα h_step
    have hmem : ∀ t : ℕ, agentMeanVec (x t) ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ) R :=
      fun t ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR t
    obtain ⟨xInf, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R).tendsto_subseq hmem
    exact ⟨φ, xInf, hφ_mono, hφ_lim⟩
  · intro φ xInf hφ_mono hφ_lim
    have hgrad_sub : Tendsto (fun k ↦ aggAvgGrad g (agentMeanVec (x (φ k)))) atTop
        (nhds (aggAvgGrad g xInf)) := hsmooth.continuous_grad.continuousAt.tendsto.comp hφ_lim
    have hgrad_zero : Tendsto (fun k ↦ aggAvgGrad g (agentMeanVec (x (φ k)))) atTop (nhds 0) :=
      (tendsto_aggAvgGrad_mean_zero hW hf hL hdqn hC hα h_step).comp hφ_mono.tendsto_atTop
    have hgx : aggAvgGrad g xInf = 0 := tendsto_nhds_unique hgrad_sub hgrad_zero
    have hmin : IsMinOn (aggAvgObj f) Set.univ xInf := fun y _ ↦ by
      have htan := (convexOn_aggAvgObj hf).add_inner_le_of_hasFDerivAt
        (hsmooth.hasFDerivAt xInf) y
      rw [hgx, inner_zero_left, add_zero] at htan
      exact htan
    exact ⟨hmin, hgx⟩

/-- **Theorem 2 (part 1, `eq:convergence_objective_value_mean_x`)**: the normalized aggregate
objective at the iterate mean `aggAvgObj f (agentMeanVec (x k))` converges to the optimal value
`aggAvgObj f xStar`. -/
theorem tendsto_aggAvgObj_mean_eq_min {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι))
    {xStar : EuclideanSpace ℝ κ} (hxStar : IsMinOn (aggAvgObj f) Set.univ xStar) :
    Tendsto (fun k ↦ aggAvgObj f (agentMeanVec (x k))) atTop (nhds (aggAvgObj f xStar)) := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  have hsmooth := hasLipschitzGrad_aggAvgObj hf hLmax hL
  obtain ⟨R, hR0, hR⟩ := bounded_agentMeanVec_of_dqn hW hf hL hdqn hC hα h_step
  have hg_norm : Tendsto (fun k ↦ ‖aggAvgGrad g (agentMeanVec (x k))‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_aggAvgGrad_mean_zero hW hf hL hdqn hC hα h_step)
  have hupper : Tendsto (fun k ↦ ‖aggAvgGrad g (agentMeanVec (x k))‖ * (R + ‖xStar‖))
      atTop (nhds 0) := by
    simpa only [zero_mul] using hg_norm.mul_const (R + ‖xStar‖)
  have hgap : Tendsto (fun k ↦ aggAvgObj f (agentMeanVec (x k)) - aggAvgObj f xStar)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ sub_nonneg.mpr (hxStar (Set.mem_univ _))) fun k ↦ ?_
    have htan := (convexOn_aggAvgObj hf).add_inner_le_of_hasFDerivAt
      (hsmooth.hasFDerivAt (agentMeanVec (x k))) xStar
    have hcs : aggAvgObj f (agentMeanVec (x k)) - aggAvgObj f xStar ≤
        ‖aggAvgGrad g (agentMeanVec (x k))‖ * ‖agentMeanVec (x k) - xStar‖ := by
      have h1 : -⟪aggAvgGrad g (agentMeanVec (x k)), xStar - agentMeanVec (x k)⟫_ℝ =
          ⟪aggAvgGrad g (agentMeanVec (x k)), agentMeanVec (x k) - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have h2 := (le_abs_self _).trans (abs_real_inner_le_norm
        (aggAvgGrad g (agentMeanVec (x k))) (agentMeanVec (x k) - xStar))
      linarith
    have hdist : ‖agentMeanVec (x k) - xStar‖ ≤ R + ‖xStar‖ :=
      (norm_sub_le _ _).trans (add_le_add (hR k) le_rfl)
    exact hcs.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  simpa only [zero_add, sub_add_cancel] using hgap.add_const (aggAvgObj f xStar)

/-- **Theorem 2 (part 2, `thm:objective_convergence`)**: the normalized joint objective
`(Fintype.card ι : ℝ)⁻¹ * jointObj f (x k)` converges to `aggAvgObj f xStar`, and equivalently
the aggregate sum objective `jointObj f (x k)` converges to `aggSumObj f xStar`. -/
theorem tendsto_jointObj_eq_sum_min {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι))
    {xStar : EuclideanSpace ℝ κ} (hxStar : IsMinOn (aggAvgObj f) Set.univ xStar) :
    Tendsto (fun k ↦ (Fintype.card ι : ℝ)⁻¹ * jointObj f (x k)) atTop
        (nhds (aggAvgObj f xStar)) ∧
      Tendsto (fun k ↦ jointObj f (x k)) atTop (nhds (aggSumObj f xStar)) := by
  have h_dis := (tendsto_disagreement_zero hW hf hL hdqn hC hα h_step).2.2.2
  obtain ⟨R, hR0, hR⟩ := bounded_agentMeanVec_of_dqn hW hf hL hdqn hC hα h_step
  have h_each : ∀ i : ι,
      Tendsto (fun k ↦ f i (x k i) - f i (agentMeanVec (x k))) atTop (nhds 0) := fun i ↦ by
    have hsm := ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2.mono (hL i)
    have hdi : Tendsto (fun k ↦ ‖x k i - agentMeanVec (x k)‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (h_dis i)
    have hup : Tendsto (fun k ↦ (Lmax / 2) * ‖x k i - agentMeanVec (x k)‖ ^ 2 +
        (‖g i 0‖ + Lmax * R) * ‖x k i - agentMeanVec (x k)‖) atTop (nhds 0) := by
      simpa only [sq, mul_zero, zero_add] using
        ((hdi.pow 2).const_mul (Lmax / 2)).add (hdi.const_mul (‖g i 0‖ + Lmax * R))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have hquad := hsm.abs_sub_sub_inner_le (agentMeanVec (x k)) (x k i)
    have htri : |f i (x k i) - f i (agentMeanVec (x k))| ≤
        |f i (x k i) - f i (agentMeanVec (x k)) -
          ⟪g i (agentMeanVec (x k)), x k i - agentMeanVec (x k)⟫_ℝ| +
          |⟪g i (agentMeanVec (x k)), x k i - agentMeanVec (x k)⟫_ℝ| := by
      simpa only [sub_add_cancel] using abs_add_le
        (f i (x k i) - f i (agentMeanVec (x k)) -
          ⟪g i (agentMeanVec (x k)), x k i - agentMeanVec (x k)⟫_ℝ)
        ⟪g i (agentMeanVec (x k)), x k i - agentMeanVec (x k)⟫_ℝ
    have hg_bd : ‖g i (agentMeanVec (x k))‖ ≤ ‖g i 0‖ + Lmax * R := by
      have hlip := (hsm.lipschitz (agentMeanVec (x k)) 0).trans_eq (by rw [sub_zero])
      calc ‖g i (agentMeanVec (x k))‖
          = ‖(g i (agentMeanVec (x k)) - g i 0) + g i 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖g i (agentMeanVec (x k)) - g i 0‖ + ‖g i 0‖ := norm_add_le _ _
        _ ≤ Lmax * ‖agentMeanVec (x k)‖ + ‖g i 0‖ := add_le_add hlip le_rfl
        _ ≤ Lmax * R + ‖g i 0‖ := add_le_add (mul_le_mul_of_nonneg_left (hR k) hsm.nonneg) le_rfl
        _ = ‖g i 0‖ + Lmax * R := add_comm _ _
    have hcs : |⟪g i (agentMeanVec (x k)), x k i - agentMeanVec (x k)⟫_ℝ| ≤
        (‖g i 0‖ + Lmax * R) * ‖x k i - agentMeanVec (x k)‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg_bd (norm_nonneg _))
    exact htri.trans (add_le_add hquad hcs)
  have h_sum_diff : Tendsto (fun k ↦ jointObj f (x k) - aggSumObj f (agentMeanVec (x k)))
      atTop (nhds 0) := by
    have heq : (fun k ↦ jointObj f (x k) - aggSumObj f (agentMeanVec (x k))) =
        fun k ↦ ∑ i : ι, (f i (x k i) - f i (agentMeanVec (x k))) := by
      ext k; simp only [jointObj_def, aggSumObj_def, Finset.sum_sub_distrib]
    rw [heq]
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, add_zero] using (h_each a).add ih
  have h_avg_diff : Tendsto (fun k ↦ (Fintype.card ι : ℝ)⁻¹ * jointObj f (x k) -
      aggAvgObj f (agentMeanVec (x k))) atTop (nhds 0) := by
    have hmul := h_sum_diff.const_mul (Fintype.card ι : ℝ)⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [aggAvgObj_def, aggSumObj_def, mul_sub]
  have h_mean := tendsto_aggAvgObj_mean_eq_min hW hf hL hdqn hC hα h_step hxStar
  have h_norm : Tendsto (fun k ↦ (Fintype.card ι : ℝ)⁻¹ * jointObj f (x k)) atTop
      (nhds (aggAvgObj f xStar)) := by
    have hadd := h_avg_diff.add h_mean
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by ring
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_sum : Tendsto (fun k ↦ jointObj f (x k)) atTop (nhds (aggSumObj f xStar)) := by
    have hmul := h_norm.const_mul (Fintype.card ι : ℝ)
    have hlim : (Fintype.card ι : ℝ) * aggAvgObj f xStar = aggSumObj f xStar := by
      rw [aggAvgObj_def, aggSumObj_def]; field_simp [hcard_ne]
    rw [hlim] at hmul
    exact hmul.congr fun k ↦ by field_simp [hcard_ne]
  exact ⟨h_norm, h_sum⟩

end MainConvergenceTheorems

end

end Papers.arxiv_2402_06778
