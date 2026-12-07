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
public import Papers.arxiv_2402_06778.DisagreementBounds

/-!
# EC-DQN Primal-Residual Contraction and Heterogeneous Disagreement Bounds

Proves the multi-agent primal-residual contraction (`ecdqn_primalRes_succ`,
`ecdqn_primalRes_geometric_decay`) and heterogeneous disagreement bounds
(`ecdqn_disagreement_x_succ_le`, `ecdqn_disagreement_v_succ_le`,
`ecdqn_cum_disagreement_bounds`) for `arXiv:2402.06778v2` (Theorem 3).
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

section Helpers

private lemma norm_kronIdMap_sub_meanProj_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (u : AgentState ι κ) :
    ‖kronIdMap (W - meanProjMatrix ι) u‖ ≤ mixingRate W * ‖u‖ := by
  rw [mixingRate_def]; exact norm_kronIdMap_le_spectralNorm _ _

private lemma meanStepSize_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℕ → ι → ℝ}
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    αmax / rα ≤ meanStepSize (α k) ∧ meanStepSize (α k) ≤ αmax := by
  have hα' := (isBoundedStepSchedule_iff ..).mp hα
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(div_le_iff₀' (lt_of_lt_of_le zero_lt_one (one_le_stepSizeRatio hα))).mpr (hα'.2.2.2 k),
    by rw [meanStepSize_def]
       exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hα'.2.2.1 k i).2)
         (inv_nonneg.mpr hc.le)).trans_eq
         (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hc.ne'])⟩

private lemma norm_scaleAgents_le_sched {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℕ → ι → ℝ} {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (k : ℕ) (u : PiLp 2 fun _ : ι ↦ E) : ‖scaleAgents (α k) u‖ ≤ αmax * ‖u‖ :=
  norm_scaleAgents_le (fun i ↦ by
    have h := ((isBoundedStepSchedule_iff ..).mp hα).2.2.1 k i; rw [abs_of_pos h.1]; exact h.2) u

private lemma sqrt_sum_range_const_mul {c : ℝ} (hc : 0 ≤ c) (u : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range n, (c * u l) ^ 2) =
      c * Real.sqrt (∑ l ∈ Finset.range n, u l ^ 2) := by
  rw [show ∑ l ∈ Finset.range n, (c * u l) ^ 2 = c ^ 2 * ∑ l ∈ Finset.range n, u l ^ 2 by
    simp_rw [mul_pow, ← Finset.mul_sum], Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma cum_l2_coupled_lin {lam c k1 k2 : ℝ} (hlam1 : lam < 1) (hc0 : 0 ≤ c) (hk1 : 0 ≤ k1)
    (hk2 : 0 ≤ k2) (hc_gap : (1 - lam) / 2 < 1 - c) {a b q : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ l, a (l + 1) ≤ c * a l + (k1 * b l + k2 * q l)) (t : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range (t + 1), a l ^ 2) ≤ a 0 / Real.sqrt ((1 - lam) / 2) +
      (2 / (1 - lam)) * k1 * Real.sqrt (∑ l ∈ Finset.range (t + 1), b l ^ 2) +
      (2 / (1 - lam)) * k2 * Real.sqrt (∑ l ∈ Finset.range (t + 1), q l ^ 2) := by
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1; have hc1 : c < 1 := by linarith only [hc_gap, h1m]
  have hsub (u : ℕ → ℝ) := Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun l ↦ u l ^ 2) (Finset.range_mono t.le_succ) fun _ _ _ ↦ sq_nonneg _)
  have hw := cum_l2_triangle_le (Finset.range t) (fun l ↦ k1 * b l) (fun l ↦ k2 * q l)
  rw [sqrt_sum_range_const_mul hk1 b t, sqrt_sum_range_const_mul hk2 q t] at hw
  have hinv : (1 - c)⁻¹ ≤ 2 / (1 - lam) := by
    rw [← one_div, div_le_div_iff₀ (sub_pos.mpr hc1) h1m]; linarith only [hc_gap]
  refine (cum_l2_contraction_le hc0 hc1 ha hstep t).trans ?_
  rw [add_assoc, div_eq_mul_inv _ (1 - c)]
  exact add_le_add (div_le_div_of_nonneg_left (ha 0) (Real.sqrt_pos.mpr (half_pos h1m))
    (Real.sqrt_le_sqrt hc_gap.le)) (((mul_le_mul_of_nonneg_right (hw.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hsub b) hk1) (mul_le_mul_of_nonneg_left (hsub q) hk2)))
      (inv_nonneg.mpr (sub_pos.mpr hc1).le)).trans
      (mul_le_mul_of_nonneg_left hinv (by positivity))).trans_eq (by ring))

end Helpers

/-! ### 1. Multi-Agent Primal-Residual Recurrence and Geometric Contraction -/

section PrimalResidualDecay

/-- Exact multi-agent primal-residual recurrence under EC-DQN. -/
theorem ecdqn_primalRes_succ {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) (k : ℕ) :
    ecdqnPrimalRes A b (x (k + 1)) =
      kronIdMap W (ecdqnPrimalRes A b (x k) -
        scaleAgents (α k) (kronIdMap W (ecdqnPrimalRes A b (x k)))) := by
  have h := (isECDQNSequence_iff ..).mp hseq
  ext i m; refine congrArg (fun u : EuclideanSpace ℝ μ ↦ u m) ?_
  have hb : b = ∑ j : ι, W i j • b := by
    rw [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]
  rw [ecdqnPrimalRes_apply, h.2.2.2.1 k, kronIdMap_apply, map_sum, kronIdMap_apply]
  conv_lhs => rw [hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAd : A.toEuclideanLin (d k j) = -kronIdMap W (ecdqnPrimalRes A b (x k)) j := by
    rw [h.2.2.1 k, kronIdMap_apply, map_sum, kronIdMap_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [map_smul, ((isLocalKKTStep_iff ..).mp (h.2.1 k l)).2, ecdqnPrimalRes_apply, smul_neg]
  simp only [PiLp.add_apply, PiLp.sub_apply, scaleAgents_apply, map_smul, map_add, hAd,
    ecdqnPrimalRes_apply, smul_neg, smul_sub, smul_add]; abel

/-- Geometric contraction of the stacked primal residual from arbitrary initialization. -/
theorem ecdqn_primalRes_geometric_decay {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {W : Matrix ι ι ℝ}
    (hW : IsConsensusMixing W) {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) (hα1 : αmax ≤ 1)
    (hres_gap : αmax * mixingRate W * (mixingRate W + 2 * rα) < (1 - mixingRate W) / 2) :
    ∃ q R0 : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ R0 ∧
      ∀ k, ‖ecdqnPrimalRes A b (x k)‖ ≤ R0 * q ^ k := by
  have hW' := (isConsensusMixing_iff W).mp hW; have hlam0 := mixingRate_nonneg W
  have hlam1 := hW'.2; have hα0 := ((isBoundedStepSchedule_iff ..).mp hα).1
  have hr1 := one_le_stepSizeRatio hα; have hrp : 0 < rα := by linarith only [hr1]
  let lam := mixingRate W; let r k := ecdqnPrimalRes A b (x k)
  let a k := ‖agentMean (r k)‖; let b_ k := ‖agentDisagreement (r k)‖
  let c := (2 * rα)⁻¹; let q := max (1 - αmax / (2 * rα)) ((1 + lam) / 2)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hq0 : 0 ≤ q := le_trans (by linarith only [hlam0]) (le_max_right _ _)
  have hq1 : q < 1 := max_lt (by
    have hpos : 0 < αmax / (2 * rα) := div_pos hα0 (by linarith only [hrp])
    linarith only [hpos]) (by linarith only [hlam1])
  have hpot (k : ℕ) : a (k + 1) + c * b_ (k + 1) ≤ q * (a k + c * b_ k) := by
    let u_p := kronIdMap (W - meanProjMatrix ι) (agentDisagreement (r k))
    have hWr : kronIdMap W (r k) = agentMean (r k) + u_p := by
      have h1 := agentMean_kronIdMap_of_mem_doublyStochastic hW'.1 (r k)
      have h2 := agentDisagreement_kronIdMap_of_mem_doublyStochastic hW'.1 (r k)
      rw [agentDisagreement_def] at h2; rw [← h1]; dsimp only [u_p]; rw [← h2]; abel
    have hu_n : ‖u_p‖ ≤ lam * b_ k := norm_kronIdMap_sub_meanProj_le W _
    have hms := meanStepSize_bounds hα k
    have ha_s : a (k + 1) ≤ (1 - αmax / rα) * a k + αmax * lam * b_ k := by
      have hsc_m : agentMean (scaleAgents (α k) (agentMean (r k))) =
          meanStepSize (α k) • agentMean (r k) := by
        ext i m; exact congrArg (fun u : EuclideanSpace ℝ μ ↦ u m) (by
          simp only [agentMean_apply, PiLp.smul_apply, agentMeanVec_def, scaleAgents_apply,
            meanStepSize_def]; rw [← Finset.sum_smul, smul_smul, mul_comm])
      have heq : agentMean (r (k + 1)) = (1 - meanStepSize (α k)) • agentMean (r k) -
          agentMean (scaleAgents (α k) u_p) := by
        dsimp only [r]; rw [ecdqn_primalRes_succ hW'.1 hseq k,
          agentMean_kronIdMap_of_mem_doublyStochastic hW'.1, agentMean_sub, hWr,
          show scaleAgents (α k) (agentMean (r k) + u_p) =
            scaleAgents (α k) (agentMean (r k)) + scaleAgents (α k) u_p by
              ext i m; simp only [PiLp.add_apply, scaleAgents_apply, smul_add],
          agentMean_add, hsc_m, sub_smul, one_smul]; abel
      dsimp only [a]; rw [heq]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_agentMean_le _).trans
        ((norm_scaleAgents_le_sched hα k u_p).trans
          ((mul_le_mul_of_nonneg_left hu_n hα0.le).trans_eq (by ring)))))
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [hms.2, hα1])]
      exact mul_le_mul_of_nonneg_right (by linarith only [hms.1]) (norm_nonneg _)
    have hb_s : b_ (k + 1) ≤ (lam + αmax * lam ^ 2) * b_ k + lam * αmax * a k := by
      have hWr_norm : ‖kronIdMap W (r k)‖ ≤ a k + lam * b_ k := by
        rw [hWr]; exact (norm_add_le _ _).trans (add_le_add le_rfl hu_n)
      have hsc := (norm_agentDisagreement_le _).trans ((norm_scaleAgents_le_sched hα k
        (kronIdMap W (r k))).trans (mul_le_mul_of_nonneg_left hWr_norm hα0.le))
      dsimp only [b_, r]; rw [ecdqn_primalRes_succ hW'.1 hseq k,
        agentDisagreement_kronIdMap_of_mem_doublyStochastic hW'.1, agentDisagreement_sub]
      have hbd := (norm_kronIdMap_sub_meanProj_le W
        (agentDisagreement (r k) - agentDisagreement (scaleAgents (α k) (kronIdMap W (r k))))).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hsc)) hlam0)
      linarith only [hbd]
    have hca : (1 - αmax / rα) + c * (lam * αmax) ≤ q :=
      (by linarith only [div_nonneg (mul_nonneg (sub_nonneg.mpr hlam1.le) hα0.le)
            (by linarith only [hrp] : 0 ≤ 2 * rα),
          show (1 - αmax / (2 * rα)) - ((1 - αmax / rα) + c * (lam * αmax)) =
            (1 - lam) * αmax / (2 * rα) by dsimp only [c]; field_simp [hrp.ne']; ring] :
        _ ≤ 1 - αmax / (2 * rα)).trans (le_max_left _ _)
    have hcb : αmax * lam + c * (lam + αmax * lam ^ 2) ≤ q * c := by
      rw [show αmax * lam + c * (lam + αmax * lam ^ 2) =
        c * (lam + αmax * lam * (lam + 2 * rα)) by dsimp only [c]; field_simp [hrp.ne']; ring,
        mul_comm q c]
      exact mul_le_mul_of_nonneg_left ((by linarith only [hres_gap] :
        _ ≤ (1 + lam) / 2).trans (le_max_right _ _)) hc0
    nlinarith only [ha_s, hb_s, hc0, hca, hcb, norm_nonneg (agentMean (r k)),
      norm_nonneg (agentDisagreement (r k))]
  have hind (k : ℕ) : a k + c * b_ k ≤ (a 0 + c * b_ 0) * q ^ k := by
    induction k with
    | zero => simp only [pow_zero, mul_one, le_refl]
    | succ m ih =>
        exact (hpot m).trans
          ((mul_le_mul_of_nonneg_left ih hq0).trans_eq (by rw [pow_succ]; ring))
  refine ⟨q, 2 * rα * (a 0 + c * b_ 0), hq0, hq1,
    mul_nonneg (by linarith only [hrp]) (add_nonneg (norm_nonneg _) (by positivity)), fun k ↦ ?_⟩
  have htri : ‖r k‖ ≤ a k + b_ k := by
    rw [show r k = agentMean (r k) + agentDisagreement (r k) by rw [agentDisagreement_def]; abel]
    exact norm_add_le _ _
  have hab : a k + b_ k ≤ 2 * rα * (a k + c * b_ k) := by
    nlinarith only [show 2 * rα * c = 1 by dsimp only [c]; field_simp [hrp.ne'], hr1,
      norm_nonneg (agentMean (r k)), norm_nonneg (agentDisagreement (r k))]
  exact (htri.trans hab).trans
    ((mul_le_mul_of_nonneg_left (hind k) (by linarith only [hrp])).trans_eq (by ring))

end PrimalResidualDecay

/-! ### 2. Heterogeneous Disagreement Recurrences and Unified `ℓ₂` Contraction -/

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

/-- One-step primal disagreement bound under heterogeneous bounded step sizes. -/
theorem ecdqn_disagreement_x_succ_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {x v dx d : ℕ → AgentState ι κ}
    {β : ℕ → ι → EuclideanSpace ℝ μ} {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {k : ℕ} {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) :
    ‖agentDisagreement (x (k + 1))‖ ≤
      mixingRate W * ‖agentDisagreement (x k)‖ + mixingRate W * αmax * ‖dx k‖ := by
  rw [((isECDQNSequence_iff ..).mp hseq).2.2.2.1 k,
    agentDisagreement_kronIdMap_of_mem_doublyStochastic hW, agentDisagreement_add]
  exact ((norm_kronIdMap_sub_meanProj_le W _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_agentDisagreement_le _).trans
      (norm_scaleAgents_d_le hW hseq hα k)))) (mixingRate_nonneg W))).trans_eq (by ring)

omit [Nonempty ι] in
/-- One-step gradient-tracker disagreement bound under heterogeneous bounded step sizes. -/
theorem ecdqn_disagreement_v_succ_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hseq : IsECDQNSequence W A b g x v dx d β B α) {k : ℕ} {αmax rα : ℝ}
    (hα : IsBoundedStepSchedule α αmax rα) :
    ‖agentDisagreement (v (k + 1))‖ ≤ mixingRate W * ‖agentDisagreement (v k)‖ +
      mixingRate W * Lmax * (1 + mixingRate W) * ‖agentDisagreement (x k)‖ +
      mixingRate W * Lmax * αmax * ‖dx k‖ := by
  have h := (isECDQNSequence_iff ..).mp hseq
  have hstep_v : ‖agentDisagreement (v (k + 1))‖ ≤ mixingRate W * ‖agentDisagreement (v k)‖ +
      mixingRate W * ‖jointGrad g (x (k + 1)) - jointGrad g (x k)‖ := by
    rw [h.2.2.2.2 k, agentDisagreement_kronIdMap_eq_sub_meanProj hW, add_sub_assoc, map_add,
      show kronIdMap (W - meanProjMatrix ι) (v k) =
        kronIdMap (W - meanProjMatrix ι) (agentDisagreement (v k)) by
          rw [← agentDisagreement_kronIdMap_eq_sub_meanProj hW,
            agentDisagreement_kronIdMap_of_mem_doublyStochastic hW]]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_kronIdMap_sub_meanProj_le W _) (norm_kronIdMap_sub_meanProj_le W _))
  have hx_diff : ‖x (k + 1) - x k‖ ≤
      (1 + mixingRate W) * ‖agentDisagreement (x k)‖ + αmax * ‖dx k‖ := by
    have hWx : kronIdMap W (x k) - x k =
        kronIdMap (W - meanProjMatrix ι) (agentDisagreement (x k)) - agentDisagreement (x k) := by
      have h1 := agentMean_kronIdMap_of_mem_doublyStochastic hW (x k)
      have h2 := agentDisagreement_kronIdMap_of_mem_doublyStochastic hW (x k)
      rw [agentDisagreement_def, h1] at h2; rw [← h2, agentDisagreement_def]; abel
    rw [show x (k + 1) - x k = (kronIdMap (W - meanProjMatrix ι) (agentDisagreement (x k)) -
      agentDisagreement (x k)) + kronIdMap W (scaleAgents (α k) (d k)) by
        rw [h.2.2.2.1 k, map_add, ← hWx]; abel]
    linarith only [norm_add_le (kronIdMap (W - meanProjMatrix ι) (agentDisagreement (x k)) -
      agentDisagreement (x k)) (kronIdMap W (scaleAgents (α k) (d k))),
      norm_sub_le (kronIdMap (W - meanProjMatrix ι) (agentDisagreement (x k)))
        (agentDisagreement (x k)), norm_kronIdMap_sub_meanProj_le W (agentDisagreement (x k)),
      (norm_kronIdMap_le_of_mem_doublyStochastic hW _).trans (norm_scaleAgents_d_le hW hseq hα k)]
  exact (hstep_v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (((hasLipschitzGrad_jointObj hf hLmax hL).lipschitz (x (k + 1)) (x k)).trans
      (mul_le_mul_of_nonneg_left hx_diff hLmax)) (mixingRate_nonneg W)))).trans_eq (by ring)

/-- Coupled cumulative `ℓ₂` disagreement and step bounds for EC-DQN. -/
theorem ecdqn_cum_disagreement_bounds {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {x v dx d : ℕ → AgentState ι κ} {β : ℕ → ι → EuclideanSpace ℝ μ}
    {B : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ} (hseq : IsECDQNSequence W A b g x v dx d β B α)
    {μB : ℝ} (hμ : 0 < μB) {Cx : ℝ} (hCx : 0 ≤ Cx) {q : ℕ → ℝ}
    (hdx : ∀ k, ‖dx k‖ ≤ μB⁻¹ * ‖agentDisagreement (v k)‖ + Cx * ‖agentDisagreement (x k)‖ + q k)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (hα1 : αmax ≤ 1)
    (hcx_gap : mixingRate W * αmax * Cx < (1 - mixingRate W) / 2)
    (hcv_gap : mixingRate W * Lmax * αmax * μB⁻¹ < (1 - mixingRate W) / 2)
    (hc_one : αmax * Cx ≤ 1)
    (hprod : 4 * mixingRate W ^ 2 * Lmax * (2 + mixingRate W) * μB⁻¹ /
      (1 - mixingRate W) ^ 2 * αmax < 1 / 2) (t : ℕ) :
    let lam := mixingRate W
    let eX := 2 * (‖agentDisagreement (x 0)‖ / Real.sqrt ((1 - lam) / 2) +
      (2 * lam * μB⁻¹ / (1 - lam)) * (‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2)))
    let eV := (2 * lam * Lmax * (2 + lam) / (1 - lam)) * eX +
      ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2)
    let Q_t := Real.sqrt (∑ l ∈ Finset.range (t + 1), q l ^ 2)
    cumDisagreementX x t ≤ ecdqnCoeffXP lam Lmax μB 1 * αmax * Q_t + eX ∧
      cumDisagreementV v t ≤ ecdqnCoeffVP lam Lmax μB 1 * αmax * Q_t + eV ∧
      Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖dx l‖ ^ 2) ≤
        (1 + μB⁻¹ * ecdqnCoeffVP lam Lmax μB 1 + Cx * ecdqnCoeffXP lam Lmax μB 1) * Q_t +
          (μB⁻¹ * eV + Cx * eX) := by
  have hW' := (isConsensusMixing_iff W).mp hW; have hα0 := ((isBoundedStepSchedule_iff ..).mp hα).1
  have hlam0 := mixingRate_nonneg W; have hlam1 := hW'.2; have h1m := sub_pos.mpr hlam1
  let lam := mixingRate W; let Q_t := Real.sqrt (∑ l ∈ Finset.range (t + 1), q l ^ 2)
  let bxv := 2 * lam * μB⁻¹ / (1 - lam); let bxq := 2 * lam / (1 - lam)
  let bvx := 2 * lam * Lmax * (2 + lam) / (1 - lam); let bvq := 2 * lam * Lmax / (1 - lam)
  let ex0 := ‖agentDisagreement (x 0)‖ / Real.sqrt ((1 - lam) / 2)
  let ev0 := ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2)
  let cX := ecdqnCoeffXP lam Lmax μB 1; let cV := ecdqnCoeffVP lam Lmax μB 1
  have hX_lin : cumDisagreementX x t ≤
      ex0 + αmax * bxv * cumDisagreementV v t + αmax * bxq * Q_t := by
    have hX := cum_l2_coupled_lin (c := lam + lam * αmax * Cx) (k1 := lam * αmax * μB⁻¹)
      (k2 := lam * αmax) (a := fun l ↦ ‖agentDisagreement (x l)‖)
      (b := fun l ↦ ‖agentDisagreement (v l)‖) (q := q) hlam1 (by positivity) (by positivity)
      (by positivity) (by linarith only [hcx_gap]) (fun _ ↦ norm_nonneg _) (fun l ↦ by
        dsimp only [lam]; linarith only [ecdqn_disagreement_x_succ_le hW'.1 hseq hα (k := l),
          mul_le_mul_of_nonneg_left (hdx l) (mul_nonneg hlam0 hα0.le)]) t
    rw [← cumDisagreementX_def x t, ← cumDisagreementV_def v t] at hX
    exact hX.trans_eq (by dsimp only [bxv, bxq, ex0, Q_t]; ring)
  have hV_lin : cumDisagreementV v t ≤ ev0 + bvx * cumDisagreementX x t + αmax * bvq * Q_t := by
    have hV := cum_l2_coupled_lin (c := lam + lam * Lmax * αmax * μB⁻¹)
      (k1 := lam * Lmax * (2 + lam)) (k2 := lam * Lmax * αmax)
      (a := fun l ↦ ‖agentDisagreement (v l)‖) (b := fun l ↦ ‖agentDisagreement (x l)‖) (q := q)
      hlam1 (by positivity) (by positivity) (by positivity) (by linarith only [hcv_gap])
      (fun _ ↦ norm_nonneg _) (fun l ↦ by
        have h3 : lam * Lmax * (αmax * Cx) * ‖agentDisagreement (x l)‖ ≤
            lam * Lmax * ‖agentDisagreement (x l)‖ := by
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc_one (mul_nonneg hlam0 hLmax))
            (norm_nonneg (agentDisagreement (x l)))
          dsimp only [lam]; linarith only [hmul]
        dsimp only [lam]; linarith only [ecdqn_disagreement_v_succ_le hW'.1 hf hLmax hL hseq hα
          (k := l), mul_le_mul_of_nonneg_left (hdx l) (by positivity : 0 ≤
            lam * Lmax * αmax), h3]) t
    rw [← cumDisagreementV_def v t, ← cumDisagreementX_def x t] at hV
    exact hV.trans_eq (by dsimp only [bvx, bvq, ev0, Q_t]; ring)
  have hX_bd : cumDisagreementX x t ≤ cX * αmax * Q_t + 2 * (ex0 + bxv * ev0) := by
    have hprod_eq : αmax * bxv * bvx =
        4 * lam ^ 2 * Lmax * (2 + lam) * μB⁻¹ / (1 - lam) ^ 2 * αmax := by
      dsimp only [bxv, bvx]; field_simp [h1m.ne']; ring
    have hlow := mul_le_mul_of_nonneg_right (by linarith only [hprod_eq, hprod] :
      (1 / 2 : ℝ) ≤ 1 - αmax * bxv * bvx) (cumDisagreementX_nonneg x t)
    have hα_e : αmax * bxv * ev0 ≤ bxv * ev0 := by
      have : 0 ≤ bxv * ev0 := by dsimp only [bxv, ev0, lam]; positivity
      nlinarith only [this, hα1]
    have hqt : αmax * (bxq + αmax * bxv * bvq) * Q_t ≤ αmax * (bxq + bxv * bvq) * Q_t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by
        have : 0 ≤ bxv * bvq := by dsimp only [bxv, bvq, lam]; positivity
        nlinarith only [this, hα1])) hα0.le) (Real.sqrt_nonneg _)
    rw [show cX = 2 * (bxq + bxv * bvq) by
      dsimp only [cX, bxq, bxv, bvq]; rw [ecdqnCoeffXP_def]; field_simp [h1m.ne']]
    have hαbxv : 0 ≤ αmax * bxv := by dsimp only [bxv, lam]; positivity
    linarith only [hX_lin, mul_le_mul_of_nonneg_left hV_lin hαbxv, hα_e, hlow, hqt]
  have hV_bd : cumDisagreementV v t ≤ cV * αmax * Q_t + (bvx * (2 * (ex0 + bxv * ev0)) + ev0) := by
    rw [show cV = bvx * cX + bvq by dsimp only [cV, cX, bvx, bvq]; rw [ecdqnCoeffVP_def]; ring]
    have hbvx0 : 0 ≤ bvx := by dsimp only [bvx, lam]; positivity
    linarith only [hV_lin, mul_le_mul_of_nonneg_left hX_bd hbvx0]
  refine ⟨hX_bd, hV_bd, ?_⟩
  have hsq := Finset.sum_le_sum (s := Finset.range (t + 1)) fun l _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hdx l) 2
  have ht1 := cum_l2_triangle_le (Finset.range (t + 1))
    (fun l ↦ μB⁻¹ * ‖agentDisagreement (v l)‖ + Cx * ‖agentDisagreement (x l)‖) q
  have ht2 := cum_l2_triangle_le (Finset.range (t + 1))
    (fun l ↦ μB⁻¹ * ‖agentDisagreement (v l)‖) (fun l ↦ Cx * ‖agentDisagreement (x l)‖)
  rw [sqrt_sum_range_const_mul (inv_nonneg.mpr hμ.le) _ (t + 1),
    sqrt_sum_range_const_mul hCx _ (t + 1), ← cumDisagreementV_def v t,
    ← cumDisagreementX_def x t] at ht2
  have hV1 : cV * αmax * Q_t ≤ cV * Q_t := mul_le_mul_of_nonneg_right
    (by have := ecdqnCoeffVP_nonneg hlam0 hlam1 hLmax hμ zero_le_one; nlinarith only [this, hα1])
    (Real.sqrt_nonneg _)
  have hX1 : cX * αmax * Q_t ≤ cX * Q_t := mul_le_mul_of_nonneg_right
    (by have := ecdqnCoeffXP_nonneg hlam0 hlam1 hLmax hμ zero_le_one; nlinarith only [this, hα1])
    (Real.sqrt_nonneg _)
  linarith only [((Real.sqrt_le_sqrt hsq).trans ht1).trans (add_le_add ht2 le_rfl),
    mul_le_mul_of_nonneg_left (hV_bd.trans (add_le_add hV1 le_rfl)) (inv_nonneg.mpr hμ.le),
    mul_le_mul_of_nonneg_left (hX_bd.trans (add_le_add hX1 le_rfl)) hCx]

end DisagreementAndDescent

end

end Papers.arxiv_2402_06778
