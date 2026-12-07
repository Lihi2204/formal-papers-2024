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

/-!
# EC-DQN One-Step Weighted Projected-Gradient Descent

Proves the weighted projected-gradient inner-product bound
(`inner_grad_kktProjectedInv_v_weighted_le`) under heterogeneous step sizes for
`arXiv:2402.06778v2`.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

section Helpers

private lemma inner_toEuclideanLin_eq' {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (A : Matrix μ κ ℝ) (β : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) :
    ⟪β, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin β, x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (A *ᵥ x.ofLp) ⬝ᵥ β.ofLp = x.ofLp ⬝ᵥ (Aᵀ *ᵥ β.ofLp)
  rw [dotProduct_comm _ β.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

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

private lemma meanStepSize_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℕ → ι → ℝ}
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    αmax / rα ≤ meanStepSize (α k) ∧ meanStepSize (α k) ≤ αmax := by
  have hα' := (isBoundedStepSchedule_iff ..).mp hα
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hms_nn : 0 ≤ meanStepSize (α k) := by
    rw [meanStepSize_def]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun i _ ↦ (hα'.2.2.1 k i).1.le)
  have hrp : 0 < rα := by
    by_contra h
    push Not at h
    nlinarith only [hα'.1, hα'.2.2.2 k, h, hms_nn]
  refine ⟨(div_le_iff₀' hrp).mpr (hα'.2.2.2 k),
    by rw [meanStepSize_def]
       exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hα'.2.2.1 k i).2)
         (inv_nonneg.mpr hc.le)).trans_eq
         (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hc.ne'])⟩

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

/-- Weighted projected-gradient descent inner-product bound under heterogeneous step sizes. -/
theorem inner_grad_kktProjectedInv_v_weighted_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ} (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {k : ℕ} {μB γB : ℝ} (hB : ∀ i, HasSpectralBounds (B k i) μB γB) {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) (βStar : EuclideanSpace ℝ μ) :
    let xbar := agentMeanVec (x k)
    let gradPsi := aggAvgGrad g xbar + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar
    let PKer := ‖(LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g xbar)‖
    let w : ι → ℝ := fun j ↦ ∑ i : ι, W i j * α k i
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, w j * ⟪gradPsi,
        -(kktProjectedInv (B k j) A).toEuclideanLin (v k j)⟫_ℝ ≤
      -(αmax / rα) * γB⁻¹ * PKer ^ 2 + αmax * μB⁻¹ * PKer *
        ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ‖agentDisagreement (v k)‖ +
          (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hB0 := (hasSpectralBounds_iff _ _ _).mp (hB i₀)
  have hμnn : 0 ≤ μB⁻¹ := inv_nonneg.mpr hB0.2.1.le
  have hγnn : 0 ≤ γB⁻¹ := inv_nonneg.mpr (hB0.2.1.trans_le hB0.2.2.1).le
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hw_bd, hw_avg⟩ := weighted_step_props hW hα k
  let xbar := agentMeanVec (x k); let sN := Real.sqrt (Fintype.card ι : ℝ)
  let gradPsi := aggAvgGrad g xbar + (Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar
  let pKer := (LinearMap.ker A.toEuclideanLin).starProjection (aggAvgGrad g xbar)
  let w j := ∑ i : ι, W i j * α k i; let P j := (kktProjectedInv (B k j) A).toEuclideanLin
  let dv := agentDisagreement (v k); let dx_ := agentDisagreement (x k)
  have hpt (j : ι) : w j * ⟪gradPsi, -P j (v k j)⟫_ℝ ≤ w j * (-γB⁻¹ * ‖pKer‖ ^ 2) +
      αmax * (μB⁻¹ * ‖pKer‖ * (‖dv j‖ + (Lmax / sN) * ‖dx_‖)) := by
    have horth : ⟪(Fintype.card ι : ℝ)⁻¹ • Aᵀ.toEuclideanLin βStar, -P j (v k j)⟫_ℝ = 0 := by
      have hA0 : A.toEuclideanLin (P j (v k j)) = 0 := WithLp.ofLp_injective 2 (by
        change A *ᵥ (kktProjectedInv (B k j) A *ᵥ (v k j).ofLp) = 0
        rw [Matrix.mulVec_mulVec, mul_kktProjectedInv (hB j) hA, Matrix.zero_mulVec])
      rw [inner_smul_left, inner_neg_right, ← inner_toEuclideanLin_eq', hA0,
        inner_zero_right, neg_zero, mul_zero]
    have hinner : ⟪gradPsi, -P j (v k j)⟫_ℝ ≤
        -γB⁻¹ * ‖pKer‖ ^ 2 + μB⁻¹ * ‖pKer‖ * (‖dv j‖ + (Lmax / sN) * ‖dx_‖) := by
      dsimp only [gradPsi]
      rw [inner_add_left, horth, add_zero, inner_neg_right, show v k j = aggAvgGrad g xbar +
        (agentMeanVec (v k) - aggAvgGrad g xbar + dv j) by
          dsimp only [dv]; rw [agentDisagreement_apply]; abel, map_add, inner_add_right, neg_add]
      have hR1 : ‖agentMeanVec (v k) - aggAvgGrad g xbar + dv j‖ ≤ ‖dv j‖ + (Lmax / sN) * ‖dx_‖ :=
        (norm_add_le _ _).trans <| by
          rw [add_comm]
          exact add_le_add le_rfl (norm_agentMeanVec_v_sub_aggAvgGrad_le hW hf hLmax hL hseq k)
      have h2 : -⟪aggAvgGrad g xbar, P j (agentMeanVec (v k) - aggAvgGrad g xbar + dv j)⟫_ℝ ≤
          μB⁻¹ * ‖pKer‖ * (‖dv j‖ + (Lmax / sN) * ‖dx_‖) := by
        dsimp only [P]; rw [inner_toEuclideanLin_eq', (isSymm_kktProjectedInv (hB j) hA).eq,
          ← kktProjectedInv_starProjection (hB j) hA]
        exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
          ((mul_le_mul (norm_kktProjectedInv_le (hB j) hA pKer) hR1 (norm_nonneg _)
            (mul_nonneg hμnn (norm_nonneg _))).trans_eq (by ring))
      linarith only [inner_kktProjectedInv_ge (hB j) hA (aggAvgGrad g xbar), h2]
    linarith only [mul_le_mul_of_nonneg_left hinner (hw_bd j).1,
      mul_le_mul_of_nonneg_right (hw_bd j).2 (by positivity :
        0 ≤ μB⁻¹ * ‖pKer‖ * (‖dv j‖ + (Lmax / sN) * ‖dx_‖))]
  have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j)
    (inv_nonneg.mpr hc.le)
  have h2 : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (w j * (-γB⁻¹ * ‖pKer‖ ^ 2) +
      αmax * (μB⁻¹ * ‖pKer‖ * (‖dv j‖ + (Lmax / sN) * ‖dx_‖))) =
      meanStepSize (α k) * (-γB⁻¹ * ‖pKer‖ ^ 2) + αmax * μB⁻¹ * ‖pKer‖ *
        (((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖dv j‖) + (Lmax / sN) * ‖dx_‖) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_add]
    rw [← mul_assoc (Fintype.card ι : ℝ)⁻¹, hw_avg]; field_simp [hc.ne']
  have h3 : meanStepSize (α k) * (-γB⁻¹ * ‖pKer‖ ^ 2) ≤ -(αmax / rα) * γB⁻¹ * ‖pKer‖ ^ 2 := by
    nlinarith only [(meanStepSize_bounds hα k).1, mul_nonneg hγnn (sq_nonneg ‖pKer‖)]
  have hαmax := ((isBoundedStepSchedule_iff ..).mp hα).1.le
  exact (h1.trans_eq h2).trans (add_le_add h3
    (mul_le_mul_of_nonneg_left (add_le_add (inv_card_sum_norm_le dv) le_rfl) (by positivity)))

end DisagreementAndDescent

end

end Papers.arxiv_2402_06778
