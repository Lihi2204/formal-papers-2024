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

public import Papers.arxiv_2402_06778.ConstrainedPotentials
import Papers.arxiv_2402_06778.ConstrainedProjectedGrad

/-!
# EC-DQN One-Step Shifted-Lagrangian Descent

Proves the one-step shifted-Lagrangian descent inequality (`ecdqn_step_psi_le`) under
heterogeneous bounded step-size schedules for `arXiv:2402.06778v1`.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

section Helpers

private lemma inv_card_sum_norm_le {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    (u : PiLp 2 fun _ : ι ↦ E) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖u i‖ ≤ (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ‖u‖ := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (∑ i : ι, ‖u i‖) ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * ‖u‖) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hc.le] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖u i‖)
  refine (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hsq (by positivity))
    (inv_nonneg.mpr hc.le)).trans_eq ?_
  rw [← mul_assoc]; congr 1
  field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']; rw [Real.sq_sqrt hc.le]

private lemma norm_scaleAgents_le_sched {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℕ → ι → ℝ} {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (k : ℕ) (u : PiLp 2 fun _ : ι ↦ E) : ‖scaleAgents (α k) u‖ ≤ αmax * ‖u‖ :=
  norm_scaleAgents_le (fun i ↦ by
    have h := ((isBoundedStepSchedule_iff ..).mp hα).2.2.1 k i; rw [abs_of_pos h.1]; exact h.2) u

private lemma weighted_step_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) {α : ℕ → ι → ℝ} {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    (∀ j, 0 ≤ ∑ i : ι, W i j * α k i ∧ ∑ i : ι, W i j * α k i ≤ αmax) ∧
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ∑ i : ι, W i j * α k i = meanStepSize (α k) := by
  have hα' := (isBoundedStepSchedule_iff ..).mp hα
  exact ⟨fun j ↦ ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW)
      (hα'.2.2.1 k i).1.le, (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (hα'.2.2.1 k i).2 (nonneg_of_mem_doublyStochastic hW)).trans_eq
        (by rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul])⟩, by
    rw [meanStepSize_def]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]⟩

end Helpers

section DisagreementAndDescent

variable {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ]

omit [Nonempty ι] in
private lemma norm_scaleAgents_d_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    ‖scaleAgents (α k) (d k)‖ ≤ αmax * ‖dx k‖ :=
  (norm_scaleAgents_le_sched hα k _).trans (mul_le_mul_of_nonneg_left (by
    rw [((isECDQNSequence_iff ..).mp hseq).2.2.1 k]
    exact norm_kronIdMap_le_of_mem_doublyStochastic hW _)
    ((isBoundedStepSchedule_iff ..).mp hα).1.le)

/-- One-step shifted-Lagrangian descent inequality for EC-DQN under heterogeneous bounded
step-size schedules. -/
theorem ecdqn_step_psi_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 < Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ} (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {l : ℕ} {μB γB : ℝ} (hB : ∀ i, HasSpectralBounds (B l i) μB γB) {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) {xStar : EuclideanSpace ℝ κ} {βStar : EuclideanSpace ℝ μ}
    (hKKT : IsConstrainedKKT g A b xStar βStar) :
    let Ψ := shiftedConstrainedObj f A b βStar
    let p := ‖(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g (agentMeanVec (x l)))‖
    let η := (αmax * kktLiftConstant A μB γB / Real.sqrt (Fintype.card ι : ℝ)) *
      ‖ecdqnPrimalRes A b (x l)‖
    Ψ (agentMeanVec (x (l + 1))) - Ψ (agentMeanVec (x l)) ≤
      η * (Ψ (agentMeanVec (x l)) - Ψ xStar) + (Lmax / 2) * η + αmax * (-(γB⁻¹ / rα) * p ^ 2 +
        (μB⁻¹ / Real.sqrt (Fintype.card ι : ℝ)) * (p * ‖agentDisagreement (v l)‖) +
        (μB⁻¹ / Real.sqrt (Fintype.card ι : ℝ)) * Lmax * (p * ‖agentDisagreement (x l)‖)) +
      (Lmax / (2 * (Fintype.card ι : ℝ))) * αmax ^ 2 * ‖dx l‖ ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hα0 := ((isBoundedStepSchedule_iff ..).mp hα).1.le
  have hKnn := kktLiftConstant_nonneg A μB γB; have hseq' := (isECDQNSequence_iff ..).mp hseq
  have hΨ_lip := hasLipschitzGrad_shiftedConstrainedObj hf hLmax.le hL A b βStar
  have hΨ_min := isMinOn_shiftedConstrainedObj_of_kkt hf hKKT
  let Ψ := shiftedConstrainedObj f A b βStar; let sN := Real.sqrt (Fintype.card ι : ℝ)
  let Klift := kktLiftConstant A μB γB; let r := ecdqnPrimalRes A b (x l)
  let gradΨ := aggAvgGrad g (agentMeanVec (x l)) + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar
  let w j := ∑ i : ι, W i j * α l i; obtain ⟨hw_bd, _⟩ := weighted_step_props hW hα l
  have hmean_sub : agentMeanVec (x (l + 1)) - agentMeanVec (x l) =
      agentMeanVec (scaleAgents (α l) (d l)) := by
    have hm := congrArg (fun u : AgentState ι κ ↦ u i₀)
      (agentMean_kronIdMap_of_mem_doublyStochastic hW (x l + scaleAgents (α l) (d l)))
    simp only [agentMean_apply] at hm
    rw [hseq'.2.2.2.1 l, hm, agentMeanVec_def, agentMeanVec_def, agentMeanVec_def]
    simp only [PiLp.add_apply, Finset.sum_add_distrib, smul_add, add_sub_cancel_left]
  have hdiff : agentMeanVec (x (l + 1)) - agentMeanVec (x l) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, w j • dx l j := by
    rw [hmean_sub, agentMeanVec_def]; congr 1
    rw [show ∑ i : ι, scaleAgents (α l) (d l) i = ∑ i : ι, ∑ j : ι, (W i j * α l i) • dx l j from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [scaleAgents_apply, hseq'.2.2.1 l, kronIdMap_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm], Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul ..).symm
  have hdiff_norm : ‖agentMeanVec (x (l + 1)) - agentMeanVec (x l)‖ ≤ (αmax / sN) * ‖dx l‖ := by
    rw [hmean_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hc), mul_comm,
      ← norm_agentMean_eq]
    exact ((norm_agentMean_le _).trans (norm_scaleAgents_d_le hW hseq hα l)).trans_eq (by ring)
  have hlip := hΨ_lip.apply_le_add_inner_add_div_norm_sq
    (agentMeanVec (x l)) (agentMeanVec (x (l + 1)))
  have hsplit : ⟪gradΨ, agentMeanVec (x (l + 1)) - agentMeanVec (x l)⟫_ℝ =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, w j *
        ⟪gradΨ, -(kktProjectedInv (B l j) A).toEuclideanLin (v l j)⟫_ℝ) +
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, w j *
        ⟪gradΨ, -(kktLiftInv (B l j) A).toEuclideanLin (r j)⟫_ℝ) := by
    rw [hdiff, inner_smul_right, inner_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, ecdqn_dx_eq_sub_kktProjectedInv hseq (hB j) hA, sub_eq_add_neg,
        ecdqnPrimalRes_apply, inner_add_right, mul_add]
  have hgrad_le : ‖gradΨ‖ ≤ (Ψ (agentMeanVec (x l)) - Ψ xStar) + Lmax / 2 := by
    have hbh : ‖gradΨ‖ ^ 2 ≤ 2 * Lmax * (Ψ (agentMeanVec (x l)) - Ψ xStar) :=
      hΨ_lip.norm_grad_sq_le_two_mul_sub_of_isMin hΨ_min (agentMeanVec (x l))
    exact le_of_sq_le_sq
      (by nlinarith only [hbh, sq_nonneg ((Ψ (agentMeanVec (x l)) - Ψ xStar) - Lmax / 2)])
      (by linarith only [sub_nonneg.mpr (hΨ_min (Set.mem_univ (agentMeanVec (x l)))), hLmax])
  have hT2 : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, w j *
        ⟪gradΨ, -(kktLiftInv (B l j) A).toEuclideanLin (r j)⟫_ℝ ≤
      ((αmax * Klift / sN) * ‖r‖) * ((Ψ (agentMeanVec (x l)) - Ψ xStar) + Lmax / 2) := by
    have hpt (j : ι) : w j * ⟪gradΨ, -(kktLiftInv (B l j) A).toEuclideanLin (r j)⟫_ℝ ≤
        αmax * ‖gradΨ‖ * Klift * ‖r j‖ := by
      have hlift : ‖-(kktLiftInv (B l j) A).toEuclideanLin (r j)‖ ≤ Klift * ‖r j‖ := by
        rw [norm_neg]; exact norm_kktLiftInv_le (hB j) hA _
      have hin : ⟪gradΨ, -(kktLiftInv (B l j) A).toEuclideanLin (r j)⟫_ℝ ≤
          ‖gradΨ‖ * (Klift * ‖r j‖) :=
        (real_inner_le_norm gradΨ _).trans (mul_le_mul_of_nonneg_left hlift (norm_nonneg _))
      exact ((mul_le_mul_of_nonneg_left hin (hw_bd j).1).trans
        (mul_le_mul_of_nonneg_right (hw_bd j).2 (by positivity))).trans_eq (by ring)
    have hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
        w j * ⟪gradΨ, -(kktLiftInv (B l j) A).toEuclideanLin (r j)⟫_ℝ ≤
        ((αmax * Klift / sN) * ‖r‖) * ‖gradΨ‖ := by
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j)
        (inv_nonneg.mpr hc.le)
      have h2 : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, αmax * ‖gradΨ‖ * Klift * ‖r j‖ =
          αmax * ‖gradΨ‖ * Klift * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖r j‖) := by
        rw [← Finset.mul_sum]; ring
      rw [h2] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (inv_card_sum_norm_le r) (by positivity))).trans_eq
        (by dsimp only [sN]; rw [div_eq_mul_inv]; ring)
    exact hsum.trans (mul_le_mul_of_nonneg_left hgrad_le (by dsimp only [sN]; positivity))
  have hdx_sq : (Lmax / 2) * ‖agentMeanVec (x (l + 1)) - agentMeanVec (x l)‖ ^ 2 ≤
      (Lmax / (2 * (Fintype.card ι : ℝ))) * αmax ^ 2 * ‖dx l‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (half_pos hLmax).le).trans_eq (by ring)
  let p := ‖(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g (agentMeanVec (x l)))‖
  have hT1 : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
      w j * ⟪gradΨ, -(kktProjectedInv (B l j) A).toEuclideanLin (v l j)⟫_ℝ ≤
      αmax * (-(γB⁻¹ / rα) * p ^ 2 + (μB⁻¹ / sN) * (p * ‖agentDisagreement (v l)‖) +
        (μB⁻¹ / sN) * Lmax * (p * ‖agentDisagreement (x l)‖)) :=
    (inner_grad_kktProjectedInv_v_weighted_le hW hf hLmax.le hL hA hseq hB hα βStar).trans_eq
      (by dsimp only [p, sN]; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring)
  rw [hsplit] at hlip
  linarith only [hlip, hT1, hT2, hdx_sq]

end DisagreementAndDescent

end

end Papers.arxiv_2402_06778
