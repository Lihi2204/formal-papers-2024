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

public import Papers.arxiv_2402_06778.UnconstrainedDescent

/-!
# Coupled Cumulative Disagreement Bounds for Unconstrained DQN

Proves the coupled linear cumulative disagreement bounds (`linear_cum_bounds`) for
unconstrained DQN in `arXiv:2402.06778v1` (Lemma 1).
-/

namespace Papers.arxiv_2402_06778

open Filter Topology
open scoped InnerProductSpace Matrix

public section

section DescentAndSummability

theorem linear_cum_bounds {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι))
    {cX cV0 cV cX_tot eX0 eV0 eV eX : ℝ}
    (hcX : cX = (mixingRate W * rα * γ +
      mixingRate W ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - mixingRate W))
    (hcV0 : cV0 = 4 / (1 - mixingRate W) * (mixingRate W * Lmax * (1 + mixingRate W) * cX +
      mixingRate W ^ 3 * Lmax * (1 + rα) * γ +
      mixingRate W * Lmax * (1 + mixingRate W * rα) * γ))
    (hcV : cV = cV0 * (1 + Real.sqrt (Fintype.card ι : ℝ)))
    (hcX_tot : cX_tot = cX * (cV + 1 + Real.sqrt (Fintype.card ι : ℝ)))
    (heX0 : eX0 = ‖agentDisagreement (x 0)‖ / Real.sqrt (1 - mixingRate W))
    (heV0 : eV0 = 2 / (1 - mixingRate W) * (mixingRate W * Lmax * (1 + mixingRate W) * eX0) +
      ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - mixingRate W) / 2))
    (heV : eV = 2 * eV0) (heX : eX = αmax * cX * eV + eX0) (t : ℕ) :
    cumDisagreementX x t ≤
      αmax * cX_tot * Real.sqrt (∑ l ∈ Finset.range (t + 1),
        ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) + eX ∧
      cumDisagreementV v t ≤
      αmax * cV * Real.sqrt (∑ l ∈ Finset.range (t + 1),
        ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) + eV := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC 0 ‹Nonempty ι›.some)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hr_nn : 0 ≤ rα := hα_bd.2.1
  have hα_nn : 0 ≤ αmax := hα_bd.1.le
  have hW_mix := (isConsensusMixing_iff W).mp hW
  have hlam0 : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hlam1 : mixingRate W < 1 := hW_mix.2
  have h1mlam : 0 < 1 - mixingRate W := sub_pos.mpr hlam1
  have h1mlam_nn : 0 ≤ 1 - mixingRate W := h1mlam.le
  have h_step' := dqnStepBound_def (mixingRate W) Lmax μ γ rα (Fintype.card ι) ▸ h_step
  have hcrit : αmax < dqnAlphaCrit (mixingRate W) Lmax γ rα :=
    h_step'.trans_le (min_le_left _ _)
  have hα_le1 : αmax ≤ 1 :=
    ((h_step'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).le
  have h_small : αmax < (1 - mixingRate W) / (4 * (mixingRate W * Lmax * (1 + mixingRate W) *
      ((mixingRate W * rα * γ + mixingRate W ^ 2 * (1 + rα) * γ * (γ + 1)) /
        (1 - mixingRate W)) + mixingRate W ^ 3 * Lmax * (1 + rα) * γ +
      mixingRate W * Lmax * (1 + mixingRate W * rα) * γ) + 1) :=
    ((h_step'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  let G := Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2)
  let Nsqrt := Real.sqrt (Fintype.card ι : ℝ)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hN0 : 0 ≤ Nsqrt := Real.sqrt_nonneg _
  let lam := mixingRate W
  have hcX_nn : 0 ≤ cX := by rw [hcX]; positivity
  have heX0_nn : 0 ≤ eX0 := by rw [heX0]; exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hS_t := sqrt_sum_range_scale_z_le hW_mix.1 hdqn hC hα (Nat.le_succ t)
  have hG_t := sqrt_sum_range_mean_grad_le g x t
  have hx_raw : cumDisagreementX x t ≤ αmax * cX * (cumDisagreementV v t + Nsqrt * G) + eX0 := by
    let c1 : ℝ := lam * rα
    let c2 : ℝ := lam ^ 2 * αmax * (1 + rα) * γ
    have hc1 : 0 ≤ c1 := mul_nonneg hlam0 hr_nn
    have hc2 : 0 ≤ c2 := by dsimp only [c2, lam]; positivity
    let w : ℕ → ℝ := fun l ↦ c1 * ‖agentMean (scaleAgents (α l) (z l))‖ +
      c2 * (‖agentDisagreement (v l)‖ + ‖agentMean (jointGrad g (x l))‖)
    have hstep : ∀ l, ‖agentDisagreement (x (l + 1))‖ ≤
        lam * ‖agentDisagreement (x l)‖ + w l := fun l ↦ by
      simpa only [w, c1, c2, lam, add_assoc] using disagreement_x_succ_le hW_mix.1 hdqn (hC l) hα
    have hcon := cum_l2_contraction_le hlam0 hlam1
      (a := fun l ↦ ‖agentDisagreement (x l)‖) (fun _ ↦ norm_nonneg _) hstep t
    have hV_sub : Real.sqrt (∑ l ∈ Finset.range t, ‖agentDisagreement (v l)‖ ^ 2) ≤
        cumDisagreementV v t := by
      rw [cumDisagreementV_def]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ t)) fun _ _ _ ↦ sq_nonneg _)
    have hW_tri : Real.sqrt (∑ l ∈ Finset.range t, w l ^ 2) ≤
        c1 * (αmax * γ * (cumDisagreementV v t + Nsqrt * G)) +
          c2 * (cumDisagreementV v t + Nsqrt * G) := by
      have ht1 := cum_l2_triangle_le (Finset.range t)
        (fun l ↦ c1 * ‖agentMean (scaleAgents (α l) (z l))‖)
        (fun l ↦ c2 * (‖agentDisagreement (v l)‖ + ‖agentMean (jointGrad g (x l))‖))
      have ht2 := cum_l2_triangle_le (Finset.range t)
        (fun l ↦ ‖agentDisagreement (v l)‖) (fun l ↦ ‖agentMean (jointGrad g (x l))‖)
      rw [sqrt_sum_const_mul _ hc1, sqrt_sum_const_mul _ hc2] at ht1
      exact ht1.trans (add_le_add (mul_le_mul_of_nonneg_left hS_t hc1)
        (mul_le_mul_of_nonneg_left (ht2.trans (add_le_add hV_sub hG_t)) hc2))
    have h_alg : c1 * (αmax * γ * (cumDisagreementV v t + Nsqrt * G)) +
        c2 * (cumDisagreementV v t + Nsqrt * G) ≤
        αmax * (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) *
          (cumDisagreementV v t + Nsqrt * G) := by
      have h_id : c1 * (αmax * γ * (cumDisagreementV v t + Nsqrt * G)) +
          c2 * (cumDisagreementV v t + Nsqrt * G) =
          αmax * (lam * rα * γ + lam ^ 2 * (1 + rα) * γ) *
            (cumDisagreementV v t + Nsqrt * G) := by dsimp only [c1, c2]; ring
      have h_le : lam * rα * γ + lam ^ 2 * (1 + rα) * γ ≤
          lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1) := by
        have hnn : 0 ≤ lam ^ 2 * (1 + rα) * γ ^ 2 := by dsimp only [lam]; positivity
        linarith only [hnn, show lam ^ 2 * (1 + rα) * γ * (γ + 1) =
          lam ^ 2 * (1 + rα) * γ + lam ^ 2 * (1 + rα) * γ ^ 2 by ring]
      exact h_id.symm ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le hα_nn)
        (add_nonneg (cumDisagreementV_nonneg _ _) (mul_nonneg hN0 hG0))
    have hcon' := hcon.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hW_tri h1mlam_nn))
    have hdiv := (div_le_div_of_nonneg_right h_alg h1mlam_nn).trans_eq
      (show αmax * (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) *
        (cumDisagreementV v t + Nsqrt * G) / (1 - lam) =
        αmax * cX * (cumDisagreementV v t + Nsqrt * G) by rw [hcX]; dsimp only [lam]; ring)
    rw [← cumDisagreementX_def, ← heX0] at hcon'
    exact (hcon'.trans (add_le_add le_rfl hdiv)).trans_eq (add_comm _ _)
  let K := lam * Lmax * (1 + lam) * cX +
    lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ
  have hK_nn : 0 ≤ K := by dsimp only [K, lam]; positivity
  have heV0_nn : 0 ≤ eV0 := by
    rw [heV0]
    exact add_nonneg
      (mul_nonneg (div_nonneg (by norm_num) h1mlam_nn) (by positivity))
      (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have hv_raw : cumDisagreementV v t ≤ αmax * (2 / (1 - lam) * K) * cumDisagreementV v t +
      αmax * (2 / (1 - lam) * K) * (Nsqrt * G) + eV0 := by
    have hlamV_bd := dqnLamV_lt_one_of_lt_crit hlam0 hlam1 hLmax hγ hr_nn hcrit
    have hlamV_nn : 0 ≤ dqnLamV lam Lmax αmax rα γ := by
      rw [dqnLamV_def]; dsimp only [lam]; positivity
    have h1mlamV : 0 < 1 - dqnLamV lam Lmax αmax rα γ := sub_pos.mpr hlamV_bd.2
    let d1 : ℝ := lam * Lmax * (1 + lam)
    let d2 : ℝ := lam ^ 3 * Lmax * αmax * (1 + rα) * γ
    let d3 : ℝ := lam * Lmax * (1 + lam * rα)
    have hd1 : 0 ≤ d1 := by dsimp only [d1, lam]; positivity
    have hd2 : 0 ≤ d2 := by dsimp only [d2, lam]; positivity
    have hd3 : 0 ≤ d3 := by dsimp only [d3, lam]; positivity
    let w : ℕ → ℝ := fun l ↦ d1 * ‖agentDisagreement (x l)‖ +
      d2 * ‖agentMean (jointGrad g (x l))‖ + d3 * ‖agentMean (scaleAgents (α l) (z l))‖
    have hstep : ∀ l, ‖agentDisagreement (v (l + 1))‖ ≤
        dqnLamV lam Lmax αmax rα γ * ‖agentDisagreement (v l)‖ + w l := fun l ↦ by
      simpa only [lam, dqnLamV_def, w, d1, d2, d3, add_assoc] using
        disagreement_v_succ_le hW_mix.1 hf hL hdqn (hC l) hα
    have hcon := cum_l2_contraction_le hlamV_nn hlamV_bd.2
      (a := fun l ↦ ‖agentDisagreement (v l)‖) (fun _ ↦ norm_nonneg _) hstep t
    have hx_sub : Real.sqrt (∑ l ∈ Finset.range t, ‖agentDisagreement (x l)‖ ^ 2) ≤
        cumDisagreementX x t := by
      rw [cumDisagreementX_def]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ t)) fun _ _ _ ↦ sq_nonneg _)
    have hW_tri : Real.sqrt (∑ l ∈ Finset.range t, w l ^ 2) ≤
        d1 * (αmax * cX * (cumDisagreementV v t + Nsqrt * G) + eX0) +
          d2 * (Nsqrt * G) + d3 * (αmax * γ * (cumDisagreementV v t + Nsqrt * G)) := by
      have ht1 := cum_l2_triangle_le (Finset.range t)
        (fun l ↦ d1 * ‖agentDisagreement (x l)‖ + d2 * ‖agentMean (jointGrad g (x l))‖)
        (fun l ↦ d3 * ‖agentMean (scaleAgents (α l) (z l))‖)
      have ht2 := cum_l2_triangle_le (Finset.range t)
        (fun l ↦ d1 * ‖agentDisagreement (x l)‖) (fun l ↦ d2 * ‖agentMean (jointGrad g (x l))‖)
      rw [sqrt_sum_const_mul _ hd3] at ht1
      rw [sqrt_sum_const_mul _ hd1, sqrt_sum_const_mul _ hd2] at ht2
      exact ht1.trans (add_le_add (ht2.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hx_sub.trans hx_raw) hd1)
        (mul_le_mul_of_nonneg_left hG_t hd2))) (mul_le_mul_of_nonneg_left hS_t hd3))
    have h_inv_lamV : (1 - dqnLamV lam Lmax αmax rα γ)⁻¹ ≤ 2 / (1 - lam) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h1mlamV h1mlam]; linarith [hlamV_bd.1]
    have h_div_lamV : Real.sqrt (∑ l ∈ Finset.range t, w l ^ 2) /
        (1 - dqnLamV lam Lmax αmax rα γ) ≤
        (2 / (1 - lam)) * (d1 * (αmax * cX * (cumDisagreementV v t + Nsqrt * G) + eX0) +
          d2 * (Nsqrt * G) + d3 * (αmax * γ * (cumDisagreementV v t + Nsqrt * G))) := by
      rw [div_eq_mul_inv, mul_comm _ (1 - dqnLamV lam Lmax αmax rα γ)⁻¹]
      exact mul_le_mul h_inv_lamV hW_tri (Real.sqrt_nonneg _) (div_nonneg (by norm_num) h1mlam_nn)
    have h_init : ‖agentDisagreement (v 0)‖ / Real.sqrt (1 - dqnLamV lam Lmax αmax rα γ) ≤
        ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _)
        (Real.sqrt_pos.mpr (div_pos h1mlam (by norm_num))) (Real.sqrt_le_sqrt hlamV_bd.1.le)
    have hterm : 0 ≤ (2 / (1 - lam)) * ((lam ^ 3 * Lmax * (1 + rα) * γ) * αmax *
        cumDisagreementV v t) :=
      mul_nonneg (div_nonneg (by norm_num) h1mlam_nn)
        (mul_nonneg (by dsimp only [lam]; positivity) (cumDisagreementV_nonneg _ _))
    have hid : ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2) +
          (2 / (1 - lam)) * (d1 * (αmax * cX * (cumDisagreementV v t + Nsqrt * G) + eX0) +
            d2 * (Nsqrt * G) + d3 * (αmax * γ * (cumDisagreementV v t + Nsqrt * G))) +
          (2 / (1 - lam)) * ((lam ^ 3 * Lmax * (1 + rα) * γ) * αmax * cumDisagreementV v t) =
        αmax * (2 / (1 - lam) * K) * cumDisagreementV v t +
          αmax * (2 / (1 - lam) * K) * (Nsqrt * G) + eV0 := by
      rw [heV0]; dsimp only [d1, d2, d3, K, lam]; ring
    rw [← cumDisagreementV_def] at hcon
    exact (le_add_of_le_of_nonneg (hcon.trans (add_le_add h_init h_div_lamV)) hterm).trans_eq hid
  have h_half : αmax * (2 / (1 - lam) * K) ≤ 1 / 2 := by
    have hd : 0 < 4 * K + 1 := by linarith
    have h4K : αmax * (4 * K) ≤ αmax * (4 * K + 1) := by nlinarith only [hα_bd.1]
    have h_small_mul : αmax * (4 * K + 1) < 1 - lam :=
      (lt_div_iff₀ hd).mp (by dsimp only [K, lam]; rw [hcX]; exact h_small)
    have hmul : αmax * (2 / (1 - lam) * K) * 2 = αmax * (4 * K) / (1 - lam) := by
      field_simp [h1mlam.ne']; ring
    have hlt1 : αmax * (4 * K) / (1 - lam) < 1 :=
      (div_lt_one h1mlam).mpr (h4K.trans_lt h_small_mul)
    linarith only [hmul, hlt1]
  have hV_sol : cumDisagreementV v t ≤ 2 * (αmax * (2 / (1 - lam) * K) * (Nsqrt * G) + eV0) := by
    have hmul : αmax * (2 / (1 - lam) * K) * cumDisagreementV v t ≤
        (1 / 2 : ℝ) * cumDisagreementV v t :=
      mul_le_mul_of_nonneg_right h_half (cumDisagreementV_nonneg _ _)
    linarith only [hv_raw, hmul]
  have hcV0_nn : 0 ≤ cV0 := by
    rw [hcV0]; exact mul_nonneg (div_nonneg (by norm_num) h1mlam_nn) hK_nn
  have hcV_nn : 0 ≤ cV := by rw [hcV]; exact mul_nonneg hcV0_nn (add_nonneg zero_le_one hN0)
  have hV_fin : cumDisagreementV v t ≤ αmax * cV * G + eV := by
    have hV_id : 2 * (αmax * (2 / (1 - lam) * K) * (Nsqrt * G) + eV0) =
        αmax * (cV0 * Nsqrt) * G + eV := by
      rw [heV, hcV0]; dsimp only [K, lam]; ring
    have hle_cV : cV0 * Nsqrt ≤ cV := by rw [hcV]; nlinarith only [hcV0_nn]
    have hmul_le : αmax * (cV0 * Nsqrt) * G ≤ αmax * cV * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_cV hα_bd.1.le) hG0
    exact (hV_sol.trans_eq hV_id).trans (add_le_add hmul_le le_rfl)
  have hX_fin : cumDisagreementX x t ≤ αmax * cX_tot * G + eX := by
    have h1 : αmax * cX * (cumDisagreementV v t + Nsqrt * G) + eX0 ≤
        αmax * cX * ((αmax * cV * G + eV) + Nsqrt * G) + eX0 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hV_fin le_rfl)
        (mul_nonneg hα_bd.1.le hcX_nn)) le_rfl
    have hαcV : αmax * cV * G ≤ 1 * cV * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le1 hcV_nn) hG0
    have h2 : αmax * cX * (αmax * cV * G + eV + Nsqrt * G) + eX0 ≤
        αmax * cX * (1 * cV * G + eV + Nsqrt * G) + eX0 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hαcV le_rfl) le_rfl)
        (mul_nonneg hα_bd.1.le hcX_nn)) le_rfl
    have hid : αmax * cX * (1 * cV * G + eV + Nsqrt * G) + eX0 =
        αmax * (cX * (cV + Nsqrt)) * G + eX := by rw [heX]; ring
    have hle_cX : cX * (cV + Nsqrt) ≤ cX_tot := by
      rw [hcX_tot]; exact mul_le_mul_of_nonneg_left (by linarith only) hcX_nn
    have hmul_le : αmax * (cX * (cV + Nsqrt)) * G ≤ αmax * cX_tot * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_cX hα_bd.1.le) hG0
    exact ((hx_raw.trans (h1.trans h2)).trans_eq hid).trans (add_le_add hmul_le le_rfl)
  exact ⟨hX_fin, hV_fin⟩

end DescentAndSummability

end

end Papers.arxiv_2402_06778
