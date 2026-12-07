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

public import Papers.arxiv_2402_06778.ConstrainedProjectedInv

/-!
# Equality-Constrained Distributed Quasi-Newton (EC-DQN) Formulation

Agent-wise neighborhood equivalence (`isECDQNSequence_iff_agentwise`), Remark 2 unfused
variant (`IsECDQNUnfusedSequence`), iteration bounds, gradient-tracking mean identities,
and primal-residual/feasibility recurrences for `arXiv:2402.06778v2`.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

private lemma agentMeanVec_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (z : PiLp 2 fun _ : ι ↦ E) :
    agentMeanVec (kronIdMap W z) = agentMeanVec z := by
  by_cases hne : Nonempty ι
  · have hm := congrArg (fun u : PiLp 2 fun _ : ι ↦ E ↦ u hne.some)
      (agentMean_kronIdMap_of_mem_doublyStochastic hW z)
    simpa only [agentMean_apply] using hm
  · have : IsEmpty ι := ⟨fun i ↦ (hne ⟨i⟩).elim⟩
    simp [agentMeanVec_def]


/-! ### 3. Agent-Wise Equivalence and Remark 2 (Unfused Variant) -/

section AgentwiseAndUnfused

private lemma kronIdMap_eq_closedNeighborhood_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (G : SimpleGraph ι) [DecidableRel G.Adj] (W : Matrix ι ι ℝ)
    (hcomp : IsCompatibleMixing G W) (u : AgentState ι κ) (i : ι) :
    kronIdMap W u i = ∑ j ∈ insert i (G.neighborFinset i), W i j • u j := by
  rw [kronIdMap_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hj
  rw [(isCompatibleMixing_iff G W).mp hcomp i j hj.1 hj.2, zero_smul]

/-- Equivalence between the joint matrix recurrence `IsECDQNSequence` and the agent-wise
closed-neighborhood updates `eq:dynamic_avg_consensus_grad`–`eq:local_x_update`
(`alg:distributed_algorithm_cons`) when `W` is compatible with `G`. -/
theorem isECDQNSequence_iff_agentwise {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (W : Matrix ι ι ℝ)
    (hcomp : IsCompatibleMixing G W) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx d : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsECDQNSequence W A b g x v dx d β B α ↔
      (∀ i, v 0 i = g i (x 0 i)) ∧
      (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
      (∀ k i, d k i = ∑ j ∈ insert i (G.neighborFinset i), W i j • dx k j) ∧
      (∀ k i, x (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • (x k j + α k j • d k j)) ∧
      (∀ k i, v (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • (v k j + g j (x (k + 1) j) - g j (x k j))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isECDQNSequence_iff] at h
    rcases h with ⟨hv0, hkkt, hd, hx, hv⟩
    refine ⟨fun i ↦ by rw [hv0, jointGrad_apply],
      hkkt,
      fun k i ↦ by rw [hd k, kronIdMap_eq_closedNeighborhood_sum G W hcomp],
      fun k i ↦ by
        rw [hx k, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.add_apply, scaleAgents_apply],
      fun k i ↦ by
        rw [hv k, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [PiLp.sub_apply, PiLp.add_apply, jointGrad_apply, jointGrad_apply]⟩
  · rcases h with ⟨hv0, hkkt, hd, hx, hv⟩
    rw [isECDQNSequence_iff]
    refine ⟨by ext i r; simp only [hv0 i, jointGrad_apply],
      hkkt,
      fun k ↦ by
        ext i r
        rw [hd k i, kronIdMap_eq_closedNeighborhood_sum G W hcomp],
      fun k ↦ by
        ext i r
        rw [hx k i, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        simp only [PiLp.add_apply, scaleAgents_apply],
      fun k ↦ by
        ext i r
        rw [hv k i, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        simp only [PiLp.sub_apply, PiLp.add_apply, jointGrad_apply]⟩

/-- Remark 2 unfused EC-DQN recurrence (`sections/distributed_constrained_optimization.tex`),
updating `x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (dx k))` directly using each
agent's local KKT direction `dx k` without the `W`-averaging step `d k = kronIdMap W (dx k)`. -/
def IsECDQNUnfusedSequence {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (W : Matrix ι ι ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) : Prop :=
  v 0 = jointGrad g (x 0) ∧
  (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
  (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (dx k))) ∧
  (∀ k, v (k + 1) = kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)))

theorem isECDQNUnfusedSequence_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (W : Matrix ι ι ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsECDQNUnfusedSequence W A b g x v dx β B α =
      (v 0 = jointGrad g (x 0) ∧
      (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
      (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (dx k))) ∧
      (∀ k, v (k + 1) =
        kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)))) := (rfl)

theorem isECDQNUnfusedSequence_iff {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (W : Matrix ι ι ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsECDQNUnfusedSequence W A b g x v dx β B α ↔
      (v 0 = jointGrad g (x 0) ∧
      (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
      (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (dx k))) ∧
      (∀ k, v (k + 1) =
        kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)))) := (Iff.rfl)

/-- Equivalence between `IsECDQNUnfusedSequence` (Remark 2) and its agent-wise
closed-neighborhood updates when `W` is compatible with `G`. -/
theorem isECDQNUnfusedSequence_iff_agentwise {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (W : Matrix ι ι ℝ)
    (hcomp : IsCompatibleMixing G W) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsECDQNUnfusedSequence W A b g x v dx β B α ↔
      (∀ i, v 0 i = g i (x 0 i)) ∧
      (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
      (∀ k i, x (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • (x k j + α k j • dx k j)) ∧
      (∀ k i, v (k + 1) i = ∑ j ∈ insert i (G.neighborFinset i),
        W i j • (v k j + g j (x (k + 1) j) - g j (x k j))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isECDQNUnfusedSequence_iff] at h
    rcases h with ⟨hv0, hkkt, hx, hv⟩
    refine ⟨fun i ↦ by rw [hv0, jointGrad_apply],
      hkkt,
      fun k i ↦ by
        rw [hx k, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.add_apply, scaleAgents_apply],
      fun k i ↦ by
        rw [hv k, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [PiLp.sub_apply, PiLp.add_apply, jointGrad_apply, jointGrad_apply]⟩
  · rcases h with ⟨hv0, hkkt, hx, hv⟩
    rw [isECDQNUnfusedSequence_iff]
    refine ⟨by ext i r; simp only [hv0 i, jointGrad_apply],
      hkkt,
      fun k ↦ by
        ext i r
        rw [hx k i, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        simp only [PiLp.add_apply, scaleAgents_apply],
      fun k ↦ by
        ext i r
        rw [hv k i, kronIdMap_eq_closedNeighborhood_sum G W hcomp]
        simp only [PiLp.sub_apply, PiLp.add_apply, jointGrad_apply]⟩

end AgentwiseAndUnfused

/-! ### 4. Iteration Bounds, Gradient Tracking, and Mean Feasibility Identities -/

section ECDQNConvergencePrep

theorem ecdqn_dx_eq_kktSchurStep {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} {k : ℕ} {i : ι} (hB : HasSpectralBounds (B k i) μB γB)
    (hA : Function.Injective Aᵀ.mulVec) :
    (dx k i, β (k + 1) i) = kktSchurStep (B k i) A b (x k i) (v k i) :=
  (isLocalKKTStep_iff_eq_kktSchurStep hB hA b _ _ _ _).mp
    (((isECDQNSequence_iff ..).mp hseq).2.1 k i)

theorem ecdqn_dx_eq_sub_kktProjectedInv {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} {k : ℕ} {i : ι} (hB : HasSpectralBounds (B k i) μB γB)
    (hA : Function.Injective Aᵀ.mulVec) :
    dx k i = -(kktProjectedInv (B k i) A).toEuclideanLin (v k i) -
      (kktLiftInv (B k i) A).toEuclideanLin (A.toEuclideanLin (x k i) - b) := by
  have h := congrArg Prod.fst (ecdqn_dx_eq_kktSchurStep hseq hB hA)
  rwa [kktSchurStep_fst_eq] at h

theorem ecdqn_dx_norm_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} {k : ℕ} {i : ι} (hB : HasSpectralBounds (B k i) μB γB)
    (hA : Function.Injective Aᵀ.mulVec) :
    ‖dx k i‖ ≤ μB⁻¹ * ‖v k i‖ +
      kktLiftConstant A μB γB * ‖A.toEuclideanLin (x k i) - b‖ := by
  rw [ecdqn_dx_eq_sub_kktProjectedInv hseq hB hA, sub_eq_add_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  exact add_le_add (norm_kktProjectedInv_le hB hA (v k i))
    (norm_kktLiftInv_le hB hA (A.toEuclideanLin (x k i) - b))

theorem ecdqn_dx_joint_norm_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB γB : ℝ} {k : ℕ} (hB : ∀ i, HasSpectralBounds (B k i) μB γB)
    (hA : Function.Injective Aᵀ.mulVec) :
    ‖dx k‖ ≤ μB⁻¹ * ‖v k‖ +
      (kktLiftConstant A μB γB *
        max (Real.sqrt (Fintype.card ι : ℝ)) ‖A.toEuclideanLin.toContinuousLinearMap‖) *
        (‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ + ‖agentDisagreement (x k)‖) := by
  have hpt : ∀ i : ι, ‖dx k i‖ ≤
      μB⁻¹ * ‖v k i‖ +
        kktLiftConstant A μB γB * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ +
        kktLiftConstant A μB γB * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖agentDisagreement (x k) i‖ := fun i ↦ by
    have hsplit : A.toEuclideanLin (x k i) - b =
        (A.toEuclideanLin (agentMeanVec (x k)) - b) +
          A.toEuclideanLin (agentDisagreement (x k) i) := by
      rw [agentDisagreement_apply, map_sub]
      abel
    have hres : ‖A.toEuclideanLin (x k i) - b‖ ≤
        ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ +
          ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖agentDisagreement (x k) i‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (A.toEuclideanLin.toContinuousLinearMap.le_opNorm _))
    have hdx := ecdqn_dx_norm_le hseq (hB i) hA
    have hmul := mul_le_mul_of_nonneg_left hres (kktLiftConstant_nonneg A μB γB)
    linarith
  let a1 : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 fun i ↦ μB⁻¹ * ‖v k i‖
  let a2 : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 fun _ ↦
    kktLiftConstant A μB γB * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖
  let a3 : PiLp 2 (fun _ : ι ↦ ℝ) := WithLp.toLp 2 fun i ↦
    kktLiftConstant A μB γB * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
      ‖agentDisagreement (x k) i‖
  have hsq : ‖dx k‖ ^ 2 ≤ ‖a1 + a2 + a3‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : 0 ≤ ‖dx k i‖ := norm_nonneg _
    have hsum_i : ‖dx k i‖ ≤ (a1 + a2 + a3) i := hpt i
    simpa only [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith) hsum_i
  have hnorm_le : ‖dx k‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ := by
    have h0 : ‖dx k‖ ≤ ‖a1 + a2 + a3‖ := by
      nlinarith [norm_nonneg (dx k), norm_nonneg (a1 + a2 + a3)]
    exact h0.trans ((norm_add_le (a1 + a2) a3).trans (add_le_add (norm_add_le a1 a2) le_rfl))
  have ha1 : ‖a1‖ = μB⁻¹ * ‖v k‖ := by
    by_cases hne : Nonempty ι
    · have hμnn : 0 ≤ μB⁻¹ :=
        inv_nonneg.mpr ((hasSpectralBounds_iff _ _ _).mp (hB hne.some)).2.1.le
      have ha1_sq : ‖a1‖ ^ 2 = (μB⁻¹ * ‖v k‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [a1, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg a1, mul_nonneg hμnn (norm_nonneg (v k))]
    · have ha1_0 : a1 = 0 := by ext i; exact (hne ⟨i⟩).elim
      have hv_0 : v k = 0 := by ext i; exact (hne ⟨i⟩).elim
      rw [ha1_0, hv_0, norm_zero, norm_zero, mul_zero]
  have ha2 : ‖a2‖ = Real.sqrt (Fintype.card ι : ℝ) *
      (kktLiftConstant A μB γB * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖) := by
    have hnn : 0 ≤ kktLiftConstant A μB γB * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ :=
      mul_nonneg (kktLiftConstant_nonneg A μB γB) (norm_nonneg _)
    have ha2_sq : ‖a2‖ ^ 2 = (Real.sqrt (Fintype.card ι : ℝ) *
        (kktLiftConstant A μB γB * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp only [a2, Real.norm_of_nonneg hnn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [norm_nonneg a2, mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hnn]
  have ha3 : ‖a3‖ = kktLiftConstant A μB γB * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
      ‖agentDisagreement (x k)‖ := by
    have ha3_sq : ‖a3‖ ^ 2 = (kktLiftConstant A μB γB *
        ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖agentDisagreement (x k)‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [a3, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg a3, mul_nonneg
      (mul_nonneg (kktLiftConstant_nonneg A μB γB)
        (norm_nonneg A.toEuclideanLin.toContinuousLinearMap))
      (norm_nonneg (agentDisagreement (x k)))]
  rw [ha1, ha2, ha3] at hnorm_le
  set K := kktLiftConstant A μB γB
  set M := max (Real.sqrt (Fintype.card ι : ℝ)) ‖A.toEuclideanLin.toContinuousLinearMap‖
  have hK : 0 ≤ K := kktLiftConstant_nonneg A μB γB
  have h1 : Real.sqrt (Fintype.card ι : ℝ) *
      (K * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖) ≤
      (K * M) * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ := by
    rw [show Real.sqrt (Fintype.card ι : ℝ) * (K * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖) =
        (K * Real.sqrt (Fintype.card ι : ℝ)) * ‖A.toEuclideanLin (agentMeanVec (x k)) - b‖ by
      ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hK) (norm_nonneg _)
  have h2 : K * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖agentDisagreement (x k)‖ ≤
      (K * M) * ‖agentDisagreement (x k)‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hK) (norm_nonneg _)
  linarith

theorem ecdqn_agentMeanVec_v_eq {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) (k : ℕ) :
    agentMeanVec (v k) = agentMeanVec (jointGrad g (x k)) := by
  have h := (isECDQNSequence_iff ..).mp hseq
  induction k with
  | zero => rw [h.1]
  | succ k ih =>
    have hmean := congrArg (fun z : AgentState ι κ ↦ agentMeanVec z) (h.2.2.2.2 k)
    have hlin : agentMeanVec (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)) =
        agentMeanVec (v k) + agentMeanVec (jointGrad g (x (k + 1))) -
          agentMeanVec (jointGrad g (x k)) := by
      rw [agentMeanVec_sub, agentMeanVec_add]
    rw [hmean, agentMeanVec_kronIdMap hW, hlin, ih]
    abel

theorem ecdqn_agentMeanVec_x_succ {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {k : ℕ} {α_const : ℝ} (hα : ∀ i, α k i = α_const) :
    agentMeanVec (x (k + 1)) = agentMeanVec (x k) + α_const • agentMeanVec (dx k) := by
  have h := (isECDQNSequence_iff ..).mp hseq
  have hscale : scaleAgents (α k) (d k) = α_const • d k := by
    ext i r; simp [scaleAgents_apply, hα i]
  have hsmul : agentMeanVec (α_const • d k) = α_const • agentMeanVec (d k) := by
    rw [agentMeanVec_def, agentMeanVec_def]
    simp only [PiLp.smul_apply]
    rw [← Finset.smul_sum, smul_comm]
  rw [h.2.2.2.1 k, hscale, agentMeanVec_kronIdMap hW, agentMeanVec_add, hsmul, h.2.2.1 k,
    agentMeanVec_kronIdMap hW]

theorem ecdqn_primalResidual_mean_succ {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {k : ℕ} {α_const : ℝ} (hα : ∀ i, α k i = α_const) :
    A.toEuclideanLin (agentMeanVec (x (k + 1))) - b =
      (1 - α_const) • (A.toEuclideanLin (agentMeanVec (x k)) - b) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hkkt := ((isECDQNSequence_iff ..).mp hseq).2.1 k
  have hsum : ∑ i : ι, A.toEuclideanLin (dx k i) =
      ∑ i : ι, -(A.toEuclideanLin (x k i) - b) :=
    Finset.sum_congr rfl fun i _ ↦ ((isLocalKKTStep_iff ..).mp (hkkt i)).2
  have hAdx : A.toEuclideanLin (agentMeanVec (dx k)) =
      -(A.toEuclideanLin (agentMeanVec (x k)) - b) := by
    rw [agentMeanVec_def, map_smul, map_sum, hsum, Finset.sum_neg_distrib, smul_neg,
      Finset.sum_sub_distrib, smul_sub, ← map_sum, ← map_smul, ← agentMeanVec_def,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  rw [ecdqn_agentMeanVec_x_succ hW hseq hα, map_add, map_smul, hAdx, sub_smul, one_smul,
    smul_neg, sub_eq_add_neg]
  abel

theorem ecdqn_primalResidual_mean {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {α_const : ℝ} (hα : ∀ k i, α k i = α_const) (k : ℕ) :
    A.toEuclideanLin (agentMeanVec (x k)) - b =
      (1 - α_const) ^ k • (A.toEuclideanLin (agentMeanVec (x 0)) - b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ecdqn_primalResidual_mean_succ hW hseq (hα k), ih, smul_smul, pow_succ']

theorem ecdqn_agentMean_x_feasible {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {α_const : ℝ} (hα : ∀ k i, α k i = α_const)
    (hinit : A.toEuclideanLin (agentMeanVec (x 0)) = b) (k : ℕ) :
    A.toEuclideanLin (agentMeanVec (x k)) = b := by
  have hres := ecdqn_primalResidual_mean hW hseq hα k
  rw [hinit, sub_self, smul_zero, sub_eq_zero] at hres
  exact hres

theorem ecdqn_x_feasible {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α)
    (hinit : ∀ i, A.toEuclideanLin (x 0 i) = b) :
    ∀ k i, A.toEuclideanLin (x k i) = b := by
  have h := (isECDQNSequence_iff ..).mp hseq
  intro k
  induction k with
  | zero => exact hinit
  | succ k ih =>
    intro i
    have hdx0 : ∀ j : ι, A.toEuclideanLin (dx k j) = 0 := fun j ↦ by
      rw [((isLocalKKTStep_iff ..).mp (h.2.1 k j)).2, ih j, sub_self, neg_zero]
    have hd0 : ∀ j : ι, A.toEuclideanLin (d k j) = 0 := fun j ↦ by
      rw [h.2.2.1 k, kronIdMap_apply, map_sum]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [map_smul, hdx0 l, smul_zero]
    rw [h.2.2.2.1 k, kronIdMap_apply, map_sum]
    calc ∑ j : ι, A.toEuclideanLin (W i j • (x k + scaleAgents (α k) (d k)) j)
        = ∑ j : ι, W i j • b := Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, PiLp.add_apply, scaleAgents_apply, map_add, map_smul, ih j, hd0 j,
              smul_zero, add_zero]
      _ = (∑ j : ι, W i j) • b := Finset.sum_smul.symm
      _ = b := by rw [sum_row_of_mem_doublyStochastic hW i, one_smul]

theorem ecdqn_unfused_primalResidual_mean_succ {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v dx : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNUnfusedSequence W A b g x v dx β B α)
    {k : ℕ} {α_const : ℝ} (hα : ∀ i, α k i = α_const) :
    A.toEuclideanLin (agentMeanVec (x (k + 1))) - b =
      (1 - α_const) • (A.toEuclideanLin (agentMeanVec (x k)) - b) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := (isECDQNUnfusedSequence_iff ..).mp hseq
  have hscale : scaleAgents (α k) (dx k) = α_const • dx k := by
    ext i r; simp [scaleAgents_apply, hα i]
  have hsmul : agentMeanVec (α_const • dx k) = α_const • agentMeanVec (dx k) := by
    rw [agentMeanVec_def, agentMeanVec_def]
    simp only [PiLp.smul_apply]
    rw [← Finset.smul_sum, smul_comm]
  have hx_vec : agentMeanVec (x (k + 1)) =
      agentMeanVec (x k) + α_const • agentMeanVec (dx k) := by
    rw [h.2.2.1 k, hscale, agentMeanVec_kronIdMap hW, agentMeanVec_add, hsmul]
  have hsum : ∑ i : ι, A.toEuclideanLin (dx k i) =
      ∑ i : ι, -(A.toEuclideanLin (x k i) - b) :=
    Finset.sum_congr rfl fun i _ ↦ ((isLocalKKTStep_iff ..).mp (h.2.1 k i)).2
  have hAdx : A.toEuclideanLin (agentMeanVec (dx k)) =
      -(A.toEuclideanLin (agentMeanVec (x k)) - b) := by
    rw [agentMeanVec_def, map_smul, map_sum, hsum, Finset.sum_neg_distrib, smul_neg,
      Finset.sum_sub_distrib, smul_sub, ← map_sum, ← map_smul, ← agentMeanVec_def,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  rw [hx_vec, map_add, map_smul, hAdx, sub_smul, one_smul, smul_neg, sub_eq_add_neg]
  abel

end ECDQNConvergencePrep

end

end Papers.arxiv_2402_06778
