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


public import Papers.arxiv_2402_06778.CumulativeContraction


/-!
# Disagreement Bounds and Cumulative `ℓ₂` Contraction for Unconstrained DQN

Establishes the mean-sequence recurrences (`eq:dqn_mean_x_update`–`eq:dqn_mean_z_update`),
one-step consensus-disagreement inequalities (`\label{lem:sequence_bounds}`,
`eq:disagreement_x`–`eq:lemma_disagreement_z`), self-contained cumulative `ℓ₂` contraction
(`cum_l2_contraction_le`), coupled cumulative bounds on `X^{(k)}` and `V^{(k)}`
(`eq:sqrt_X_V_definition`–`eq:V_bound`), constructive step-size smallness thresholds, and the
constant step-size remark (`sections/convergence_analysis.tex` Remark 1) for `arXiv:2402.06778v2`,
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

* `sections/appendices/appendix.tex` (`arXiv:2402.06778v2`, §A `L14–116`): mean updates
  (`eq:dqn_mean_x_update`–`eq:dqn_mean_z_update`), Lemma 2 (`\label{lem:sequence_bounds}`),
  and cumulative bounds (`eq:sqrt_X_V_definition`–`eq:V_bound`).
* `sections/convergence_analysis.tex` (`arXiv:2402.06778v2`, `L27–29`): Remark 1 on constant
  step-sizes.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section


/-! ### 3. Cumulative `ℓ₂` Bounds and Xu et al. Contraction Lemma -/

section CumulativeBounds



private lemma sqrt_sum_range_meanGrad_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x z : ℕ → AgentState ι κ) (α : ℕ → ι → ℝ) (k : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range k, ‖agentMean (jointGrad g (x l))‖ ^ 2) ≤
      cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖ := by
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.sqrt_zero]
    exact add_nonneg (cumProgressR_nonneg g x z α 0) (norm_nonneg _)
  | succ m =>
    have hsplit : ∑ l ∈ Finset.range (m + 1), ‖agentMean (jointGrad g (x l))‖ ^ 2 =
        ‖agentMean (jointGrad g (x 0))‖ ^ 2 +
          ∑ l ∈ Finset.range m, ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2 := by
      rw [Finset.sum_range_succ', add_comm]
    have hsub : ∑ l ∈ Finset.range m, ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2 ≤
        cumProgressR g x z α (m + 1) ^ 2 := by
      rw [cumProgressR_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      calc ∑ l ∈ Finset.range m, ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2
          ≤ ∑ l ∈ Finset.range m,
              (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
                ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ le_add_of_nonneg_left (sq_nonneg _)
        _ ≤ ∑ l ∈ Finset.range (m + 2),
              (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
                ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ by positivity
    have hsq : ∑ l ∈ Finset.range (m + 1), ‖agentMean (jointGrad g (x l))‖ ^ 2 ≤
        (cumProgressR g x z α (m + 1) + ‖agentMean (jointGrad g (x 0))‖) ^ 2 := by
      rw [hsplit]
      have h2 : (0 : ℝ) ≤ 2 * cumProgressR g x z α (m + 1) * ‖agentMean (jointGrad g (x 0))‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (cumProgressR_nonneg g x z α (m + 1)))
          (norm_nonneg (agentMean (jointGrad g (x 0))))
      linarith [add_sq (cumProgressR g x z α (m + 1)) ‖agentMean (jointGrad g (x 0))‖]
    exact le_of_sq_le_sq
      (by rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsq)
      (add_nonneg (cumProgressR_nonneg g x z α (m + 1)) (norm_nonneg _))

private lemma sqrt_sum_range_scaleAgents_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x z : ℕ → AgentState ι κ) (α : ℕ → ι → ℝ) (k : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range k, ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2) ≤
      cumProgressR g x z α k := by
  rw [cumProgressR_def]
  apply Real.sqrt_le_sqrt
  calc ∑ l ∈ Finset.range k, ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2
      ≤ ∑ l ∈ Finset.range k,
          (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
            ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ∑ l ∈ Finset.range (k + 1),
          (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
            ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
          fun _ _ _ ↦ by positivity

private lemma sqrt_sum_range_const_mul_le (S : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) (u : ℕ → ℝ) :
    Real.sqrt (∑ l ∈ S, (c * u l) ^ 2) = c * Real.sqrt (∑ l ∈ S, u l ^ 2) := by
  have hex : ∑ l ∈ S, (c * u l) ^ 2 = c ^ 2 * ∑ l ∈ S, u l ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hex, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma cumDisagreementX_le_coupled {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    cumDisagreementX x k ≤
      dqnRhoXV (mixingRate W) αmax rα γ * cumDisagreementV v k +
        dqnRhoXR (mixingRate W) αmax rα γ * cumProgressR g x z α k +
        dqnEpsX (mixingRate W) αmax rα γ
          ‖agentDisagreement (x 0)‖ ‖agentMean (jointGrad g (x 0))‖ := by
  rw [isConsensusMixing_iff] at hW
  obtain ⟨hW_ds, hW_lt⟩ := hW
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC 0 i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  let c1 : ℝ := mixingRate W * rα
  let c2 : ℝ := mixingRate W ^ 2 * αmax * (1 + rα) * γ
  have hc1 : 0 ≤ c1 := mul_nonneg hmix hα_bd.2.1
  have hc2 : 0 ≤ c2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hα_bd.1.le) (by linarith [hα_bd.2.1])) hγ
  let w : ℕ → ℝ := fun l ↦
    c1 * ‖agentMean (scaleAgents (α l) (z l))‖ +
      c2 * (‖agentDisagreement (v l)‖ + ‖agentMean (jointGrad g (x l))‖)
  have hstep : ∀ l, ‖agentDisagreement (x (l + 1))‖ ≤
      mixingRate W * ‖agentDisagreement (x l)‖ + w l := fun l ↦ by
    simpa only [w, c1, c2, add_assoc] using disagreement_x_succ_le hW_ds hdqn (hC l) hα
  have hcon := cum_l2_contraction_le hmix hW_lt
    (a := fun l ↦ ‖agentDisagreement (x l)‖) (fun _ ↦ norm_nonneg _) hstep k
  have hW_tri : Real.sqrt (∑ l ∈ Finset.range k, w l ^ 2) ≤
      c1 * cumProgressR g x z α k +
        c2 * (cumDisagreementV v k +
          (cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖)) := by
    have ht1 := cum_l2_triangle_le (Finset.range k)
      (fun l ↦ c1 * ‖agentMean (scaleAgents (α l) (z l))‖)
      (fun l ↦ c2 * (‖agentDisagreement (v l)‖ + ‖agentMean (jointGrad g (x l))‖))
    rw [sqrt_sum_range_const_mul_le _ hc1, sqrt_sum_range_const_mul_le _ hc2] at ht1
    have ht2 := cum_l2_triangle_le (Finset.range k)
      (fun l ↦ ‖agentDisagreement (v l)‖) (fun l ↦ ‖agentMean (jointGrad g (x l))‖)
    have hv_le : Real.sqrt (∑ l ∈ Finset.range k, ‖agentDisagreement (v l)‖ ^ 2) ≤
        cumDisagreementV v k := by
      rw [cumDisagreementV_def]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ k)) fun _ _ _ ↦ sq_nonneg _)
    have hr_le := sqrt_sum_range_scaleAgents_le g x z α k
    have hg_le := sqrt_sum_range_meanGrad_le g x z α k
    exact ht1.trans (add_le_add (mul_le_mul_of_nonneg_left hr_le hc1)
      (mul_le_mul_of_nonneg_left (ht2.trans (add_le_add hv_le hg_le)) hc2))
  have h1mlam : 0 < 1 - mixingRate W := sub_pos.mpr hW_lt
  have hcon' : cumDisagreementX x k ≤
      ‖agentDisagreement (x 0)‖ / Real.sqrt (1 - mixingRate W) +
        (c1 * cumProgressR g x z α k +
          c2 * (cumDisagreementV v k +
            (cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖))) / (1 - mixingRate W) := by
    rw [cumDisagreementX_def]
    exact hcon.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hW_tri h1mlam.le))
  rw [dqnEpsX_def, dqnRhoXV_def, dqnRhoXR_def]
  calc cumDisagreementX x k
      ≤ ‖agentDisagreement (x 0)‖ / Real.sqrt (1 - mixingRate W) +
          (c1 * cumProgressR g x z α k +
            c2 * (cumDisagreementV v k +
              (cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖))) /
            (1 - mixingRate W) := hcon'
    _ = (c2 / (1 - mixingRate W)) * cumDisagreementV v k +
          ((c1 + c2) / (1 - mixingRate W)) * cumProgressR g x z α k +
          (‖agentDisagreement (x 0)‖ / Real.sqrt (1 - mixingRate W) +
            (c2 / (1 - mixingRate W)) * ‖agentMean (jointGrad g (x 0))‖) := by ring
    _ = (mixingRate W ^ 2 * αmax * (1 + rα) * γ / (1 - mixingRate W)) * cumDisagreementV v k +
          ((mixingRate W * rα + mixingRate W ^ 2 * αmax * (1 + rα) * γ) / (1 - mixingRate W)) *
            cumProgressR g x z α k +
          (‖agentDisagreement (x 0)‖ / Real.sqrt (1 - mixingRate W) +
            (mixingRate W ^ 2 * αmax * (1 + rα) * γ / (1 - mixingRate W)) *
              ‖agentMean (jointGrad g (x 0))‖) := rfl

private lemma cumDisagreementV_le_coupled {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_lamV : dqnLamV (mixingRate W) Lmax αmax rα γ < 1) (k : ℕ) :
    cumDisagreementV v k ≤
      dqnRhoVX (mixingRate W) Lmax αmax rα γ * cumDisagreementX x k +
        dqnRhoVR (mixingRate W) Lmax αmax rα γ * cumProgressR g x z α k +
        dqnEpsV (mixingRate W) Lmax αmax rα γ
          ‖agentDisagreement (v 0)‖ ‖agentMean (jointGrad g (x 0))‖ := by
  rw [isConsensusMixing_iff] at hW
  obtain ⟨hW_ds, _⟩ := hW
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC 0 i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf i₀).2.2.1.trans_le (hL i₀)).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  let lamV : ℝ := dqnLamV (mixingRate W) Lmax αmax rα γ
  have hlamV_nn : 0 ≤ lamV := by
    dsimp only [lamV]
    rw [dqnLamV_def]
    exact add_nonneg hmix (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hmix 3)
      hLmax) hα_bd.1.le) (by linarith [hα_bd.2.1])) hγ)
  let c1 : ℝ := mixingRate W * Lmax * (1 + mixingRate W)
  let c2 : ℝ := mixingRate W ^ 3 * Lmax * αmax * (1 + rα) * γ
  let c3 : ℝ := mixingRate W * Lmax * (1 + mixingRate W * rα)
  have hc1 : 0 ≤ c1 := mul_nonneg (mul_nonneg hmix hLmax) (by linarith)
  have hc2 : 0 ≤ c2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hmix 3)
    hLmax) hα_bd.1.le) (by linarith [hα_bd.2.1])) hγ
  have hc3 : 0 ≤ c3 :=
    mul_nonneg (mul_nonneg hmix hLmax) (add_nonneg zero_le_one (mul_nonneg hmix hα_bd.2.1))
  let w : ℕ → ℝ := fun l ↦
    c1 * ‖agentDisagreement (x l)‖ + c2 * ‖agentMean (jointGrad g (x l))‖ +
      c3 * ‖agentMean (scaleAgents (α l) (z l))‖
  have hstep : ∀ l, ‖agentDisagreement (v (l + 1))‖ ≤
      lamV * ‖agentDisagreement (v l)‖ + w l := fun l ↦ by
    simpa only [lamV, dqnLamV_def, w, c1, c2, c3, add_assoc] using
      disagreement_v_succ_le hW_ds hf hL hdqn (hC l) hα
  have hcon := cum_l2_contraction_le hlamV_nn h_lamV
    (a := fun l ↦ ‖agentDisagreement (v l)‖) (fun _ ↦ norm_nonneg _) hstep k
  have hW_tri : Real.sqrt (∑ l ∈ Finset.range k, w l ^ 2) ≤
      c1 * cumDisagreementX x k +
        c2 * (cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖) +
        c3 * cumProgressR g x z α k := by
    have ht1 := cum_l2_triangle_le (Finset.range k)
      (fun l ↦ c1 * ‖agentDisagreement (x l)‖ + c2 * ‖agentMean (jointGrad g (x l))‖)
      (fun l ↦ c3 * ‖agentMean (scaleAgents (α l) (z l))‖)
    have ht2 := cum_l2_triangle_le (Finset.range k)
      (fun l ↦ c1 * ‖agentDisagreement (x l)‖)
      (fun l ↦ c2 * ‖agentMean (jointGrad g (x l))‖)
    rw [sqrt_sum_range_const_mul_le _ hc3] at ht1
    rw [sqrt_sum_range_const_mul_le _ hc1, sqrt_sum_range_const_mul_le _ hc2] at ht2
    have hx_le : Real.sqrt (∑ l ∈ Finset.range k, ‖agentDisagreement (x l)‖ ^ 2) ≤
        cumDisagreementX x k := by
      rw [cumDisagreementX_def]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ k)) fun _ _ _ ↦ sq_nonneg _)
    have hr_le := sqrt_sum_range_scaleAgents_le g x z α k
    have hg_le := sqrt_sum_range_meanGrad_le g x z α k
    exact ht1.trans (add_le_add
      (ht2.trans (add_le_add (mul_le_mul_of_nonneg_left hx_le hc1)
        (mul_le_mul_of_nonneg_left hg_le hc2)))
      (mul_le_mul_of_nonneg_left hr_le hc3))
  have h1mlamV : 0 < 1 - lamV := sub_pos.mpr h_lamV
  have hcon' : cumDisagreementV v k ≤
      ‖agentDisagreement (v 0)‖ / Real.sqrt (1 - lamV) +
        (c1 * cumDisagreementX x k +
          c2 * (cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖) +
          c3 * cumProgressR g x z α k) / (1 - lamV) := by
    rw [cumDisagreementV_def]
    exact hcon.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hW_tri h1mlamV.le))
  rw [dqnRhoVX_def, dqnRhoVR_def, dqnEpsV_def]
  calc cumDisagreementV v k
      ≤ ‖agentDisagreement (v 0)‖ / Real.sqrt (1 - lamV) +
          (c1 * cumDisagreementX x k +
            c2 * (cumProgressR g x z α k + ‖agentMean (jointGrad g (x 0))‖) +
            c3 * cumProgressR g x z α k) / (1 - lamV) := hcon'
    _ = (c1 / (1 - lamV)) * cumDisagreementX x k +
          ((c2 + c3) / (1 - lamV)) * cumProgressR g x z α k +
          (‖agentDisagreement (v 0)‖ / Real.sqrt (1 - lamV) +
            (c2 / (1 - lamV)) * ‖agentMean (jointGrad g (x 0))‖) := by ring

theorem cumDisagreementX_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_lamV : dqnLamV (mixingRate W) Lmax αmax rα γ < 1)
    (h_eta : dqnRhoVX (mixingRate W) Lmax αmax rα γ *
      dqnRhoXV (mixingRate W) αmax rα γ < 1) (k : ℕ) :
    cumDisagreementX x k ≤
      dqnMuXR (mixingRate W) Lmax αmax rα γ * cumProgressR g x z α k +
        dqnMuXC (mixingRate W) Lmax αmax rα γ
          ‖agentDisagreement (x 0)‖ ‖agentDisagreement (v 0)‖
          ‖agentMean (jointGrad g (x 0))‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC 0 i₀)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hrxv : 0 ≤ dqnRhoXV (mixingRate W) αmax rα γ := by
    rw [dqnRhoXV_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hα_bd.1.le)
      (by linarith [hα_bd.2.1])) hγ) (sub_pos.mpr ((isConsensusMixing_iff W).mp hW).2).le
  have hx := cumDisagreementX_le_coupled hW hdqn hC hα k
  have hv := cumDisagreementV_le_coupled hW hf hL hdqn hC hα h_lamV k
  have hsub : cumDisagreementX x k ≤
      (dqnRhoVX (mixingRate W) Lmax αmax rα γ * dqnRhoXV (mixingRate W) αmax rα γ) *
        cumDisagreementX x k +
        (dqnRhoXR (mixingRate W) αmax rα γ +
          dqnRhoXV (mixingRate W) αmax rα γ * dqnRhoVR (mixingRate W) Lmax αmax rα γ) *
          cumProgressR g x z α k +
        (dqnRhoXV (mixingRate W) αmax rα γ *
          dqnEpsV (mixingRate W) Lmax αmax rα γ
            ‖agentDisagreement (v 0)‖ ‖agentMean (jointGrad g (x 0))‖ +
          dqnEpsX (mixingRate W) αmax rα γ
            ‖agentDisagreement (x 0)‖ ‖agentMean (jointGrad g (x 0))‖) := by
    have hmul := mul_le_mul_of_nonneg_left hv hrxv
    linarith
  have heta : 0 < dqnEta (mixingRate W) Lmax αmax rα γ := by
    rw [dqnEta_def]; exact sub_pos.mpr h_eta
  rw [dqnMuXR_def, dqnMuXC_def, div_mul_eq_mul_div, ← add_div, le_div_iff₀ heta, dqnEta_def]
  linarith

theorem cumDisagreementV_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_lamV : dqnLamV (mixingRate W) Lmax αmax rα γ < 1)
    (h_eta : dqnRhoVX (mixingRate W) Lmax αmax rα γ *
      dqnRhoXV (mixingRate W) αmax rα γ < 1) (k : ℕ) :
    cumDisagreementV v k ≤
      dqnThetaVR (mixingRate W) Lmax αmax rα γ * cumProgressR g x z α k +
        dqnThetaVC (mixingRate W) Lmax αmax rα γ
          ‖agentDisagreement (x 0)‖ ‖agentDisagreement (v 0)‖
          ‖agentMean (jointGrad g (x 0))‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf i₀).2.2.1.trans_le (hL i₀)).le
  have hmix : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hrvx : 0 ≤ dqnRhoVX (mixingRate W) Lmax αmax rα γ := by
    rw [dqnRhoVX_def]
    exact div_nonneg (mul_nonneg (mul_nonneg hmix hLmax) (by linarith)) (sub_pos.mpr h_lamV).le
  have hx := cumDisagreementX_le_coupled hW hdqn hC hα k
  have hv := cumDisagreementV_le_coupled hW hf hL hdqn hC hα h_lamV k
  have hsub : cumDisagreementV v k ≤
      (dqnRhoVX (mixingRate W) Lmax αmax rα γ * dqnRhoXV (mixingRate W) αmax rα γ) *
        cumDisagreementV v k +
        (dqnRhoVX (mixingRate W) Lmax αmax rα γ * dqnRhoXR (mixingRate W) αmax rα γ +
          dqnRhoVR (mixingRate W) Lmax αmax rα γ) *
          cumProgressR g x z α k +
        (dqnRhoVX (mixingRate W) Lmax αmax rα γ *
          dqnEpsX (mixingRate W) αmax rα γ
            ‖agentDisagreement (x 0)‖ ‖agentMean (jointGrad g (x 0))‖ +
          dqnEpsV (mixingRate W) Lmax αmax rα γ
            ‖agentDisagreement (v 0)‖ ‖agentMean (jointGrad g (x 0))‖) := by
    have hmul := mul_le_mul_of_nonneg_left hx hrvx
    linarith
  have heta : 0 < dqnEta (mixingRate W) Lmax αmax rα γ := by
    rw [dqnEta_def]; exact sub_pos.mpr h_eta
  rw [dqnThetaVR_def, dqnThetaVC_def, div_mul_eq_mul_div, ← add_div, le_div_iff₀ heta, dqnEta_def]
  linarith

/-- Explicit positive step-size threshold guaranteeing `dqnLamV < 1` and `dqnEta > 1 / 2`. -/
noncomputable def dqnAlphaCrit (lam Lmax γ rα : ℝ) : ℝ :=
  min ((1 - lam) / (2 * (lam ^ 3 * Lmax * (1 + rα) * γ + 1)))
    ((1 - lam) ^ 2 / (4 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1)))

theorem dqnAlphaCrit_def (lam Lmax γ rα : ℝ) :
    dqnAlphaCrit lam Lmax γ rα =
      min ((1 - lam) / (2 * (lam ^ 3 * Lmax * (1 + rα) * γ + 1)))
        ((1 - lam) ^ 2 / (4 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1))) := (rfl)

theorem dqnAlphaCrit_pos {lam Lmax γ rα : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hLmax : 0 ≤ Lmax) (hγ : 0 ≤ γ) (hr : 0 ≤ rα) :
    0 < dqnAlphaCrit lam Lmax γ rα := by
  rw [dqnAlphaCrit_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have hd1 : 0 < 2 * (lam ^ 3 * Lmax * (1 + rα) * γ + 1) := by positivity
  have hd2 : 0 < 4 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1) := by positivity
  exact lt_min (div_pos h1 hd1) (div_pos (sq_pos_of_pos h1) hd2)

theorem dqnLamV_lt_one_of_lt_crit {lam Lmax αmax rα γ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hLmax : 0 ≤ Lmax) (hγ : 0 ≤ γ) (hr : 0 ≤ rα)
    (hα : αmax < dqnAlphaCrit lam Lmax γ rα) :
    (1 - lam) / 2 < 1 - dqnLamV lam Lmax αmax rα γ ∧ dqnLamV lam Lmax αmax rα γ < 1 := by
  have h1 : αmax < (1 - lam) / (2 * (lam ^ 3 * Lmax * (1 + rα) * γ + 1)) :=
    hα.trans_le (min_le_left _ _)
  have hd : 0 < lam ^ 3 * Lmax * (1 + rα) * γ + 1 := by positivity
  have hmul : αmax * (lam ^ 3 * Lmax * (1 + rα) * γ + 1) < (1 - lam) / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hterm : lam ^ 3 * Lmax * αmax * (1 + rα) * γ < (1 - lam) / 2 := by
    by_cases hα0 : 0 ≤ αmax
    · have hle : lam ^ 3 * Lmax * αmax * (1 + rα) * γ ≤
          αmax * (lam ^ 3 * Lmax * (1 + rα) * γ + 1) := by nlinarith
      linarith
    · push Not at hα0
      have hc : 0 ≤ lam ^ 3 * Lmax * (1 + rα) * γ := by positivity
      have hnp : lam ^ 3 * Lmax * αmax * (1 + rα) * γ ≤ 0 := by nlinarith
      linarith [sub_pos.mpr hlam1]
  have hgap : (1 - lam) / 2 < 1 - dqnLamV lam Lmax αmax rα γ := by
    rw [dqnLamV_def]; linarith
  exact ⟨hgap, by linarith [sub_pos.mpr hlam1]⟩

theorem dqnRho_mul_lt_half_of_lt_crit {lam Lmax αmax rα γ : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hLmax : 0 ≤ Lmax) (hγ : 0 ≤ γ) (hr : 0 ≤ rα) (hα0 : 0 ≤ αmax)
    (hα : αmax < dqnAlphaCrit lam Lmax γ rα) :
    dqnRhoVX lam Lmax αmax rα γ * dqnRhoXV lam αmax rα γ < 1 / 2 ∧
      1 / 2 < dqnEta lam Lmax αmax rα γ := by
  have hgap := (dqnLamV_lt_one_of_lt_crit hlam0 hlam1 hLmax hγ hr hα).1
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1mlamV : 0 < 1 - dqnLamV lam Lmax αmax rα γ := by linarith
  have hvx : dqnRhoVX lam Lmax αmax rα γ ≤ 2 * lam * Lmax * (1 + lam) / (1 - lam) := by
    rw [dqnRhoVX_def, div_le_div_iff₀ h1mlamV h1mlam]
    have hnum : 0 ≤ lam * Lmax * (1 + lam) := by positivity
    calc lam * Lmax * (1 + lam) * (1 - lam)
        = (2 * lam * Lmax * (1 + lam)) * ((1 - lam) / 2) := by ring
      _ ≤ (2 * lam * Lmax * (1 + lam)) * (1 - dqnLamV lam Lmax αmax rα γ) :=
          mul_le_mul_of_nonneg_left hgap.le (by positivity)
  have hxv0 : 0 ≤ dqnRhoXV lam αmax rα γ := by
    rw [dqnRhoXV_def]; exact div_nonneg (by positivity) h1mlam.le
  have hprod_le : dqnRhoVX lam Lmax αmax rα γ * dqnRhoXV lam αmax rα γ ≤
      2 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ) * αmax / (1 - lam) ^ 2 := by
    calc dqnRhoVX lam Lmax αmax rα γ * dqnRhoXV lam αmax rα γ
        ≤ (2 * lam * Lmax * (1 + lam) / (1 - lam)) * dqnRhoXV lam αmax rα γ :=
          mul_le_mul_of_nonneg_right hvx hxv0
      _ = 2 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ) * αmax / (1 - lam) ^ 2 := by
          rw [dqnRhoXV_def]; field_simp [h1mlam.ne']
  have h2 : αmax < (1 - lam) ^ 2 / (4 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1)) :=
    hα.trans_le (min_le_right _ _)
  have hd2 : 0 < lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1 := by positivity
  have hmul : αmax * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1) < (1 - lam) ^ 2 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have hlt : 2 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ) * αmax / (1 - lam) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos h1mlam) (by norm_num)]
    have hcoeff : 2 * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ) * αmax ≤
        2 * αmax * (lam ^ 3 * Lmax * (1 + lam) * (1 + rα) * γ + 1) := by
      nlinarith
    linarith
  have hlt_prod := hprod_le.trans_lt hlt
  refine ⟨hlt_prod, ?_⟩
  rw [dqnEta_def]
  linarith

end CumulativeBounds

/-! ### 4. Constant Step-Size Remark -/

section ConstantStepRemark

theorem isBoundedStepSchedule_const {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    IsBoundedStepSchedule (fun (_ : ℕ) (_ : ι) ↦ c) c 1 := by
  rw [isBoundedStepSchedule_iff]
  refine ⟨hc, zero_le_one, fun _ _ ↦ ⟨hc, le_rfl⟩, fun _ ↦ ?_⟩
  simpa only [meanStepSize_const, one_mul] using le_rfl

theorem remark1_const_stepsize_cond {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    (hlam : 0 < mixingRate W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {C : ℕ → ι → Matrix κ κ ℝ} {μ γ : ℝ} (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {c : ℝ} (hc0 : 0 < c)
    (hc : c < (1 - mixingRate W) / (2 * mixingRate W ^ 3 * Lmax *
      (γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))))) :
    let q := γ * Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ))
    IsBoundedStepSchedule (fun (_ : ℕ) (_ : ι) ↦ c) c 1 ∧
      c < (1 - mixingRate W) / (mixingRate W ^ 3 * Lmax * (1 + 1) * q) ∧
      dqnLamV (mixingRate W) Lmax c 1 γ < 1 ∧
      dqnLamV (mixingRate W) Lmax c 1 q < 1 := by
  intro q
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1mlam : 0 < 1 - mixingRate W := sub_pos.mpr ((isConsensusMixing_iff W).mp hW).2
  have hLmax : 0 < Lmax :=
    ((isSmoothConvexCoercive_iff f g L).mp hf i₀).2.2.1.trans_le (hL i₀)
  have hC0 := (hasSpectralBounds_iff _ _ _).mp (hC 0 i₀)
  have hγ : 0 < γ := hC0.2.1.trans_le hC0.2.2.1
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (min (Fintype.card κ : ℝ) (Fintype.card ι : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_min (by exact_mod_cast Fintype.card_pos (α := κ))
      (by exact_mod_cast Fintype.card_pos (α := ι)))
  have hq_pos : 0 < q := mul_pos hγ (zero_lt_one.trans_le h1_le_sqrt)
  have hγ_le_q : γ ≤ q := le_mul_of_one_le_right hγ.le h1_le_sqrt
  have heq : mixingRate W ^ 3 * Lmax * (1 + 1) * q = 2 * mixingRate W ^ 3 * Lmax * q := by ring
  have hden : 0 < 2 * mixingRate W ^ 3 * Lmax * q := by positivity
  have hmul : c * (2 * mixingRate W ^ 3 * Lmax * q) < 1 - mixingRate W := (lt_div_iff₀ hden).mp hc
  have hlamQ : dqnLamV (mixingRate W) Lmax c 1 q < 1 := by
    rw [dqnLamV_def]
    linarith [h1mlam]
  have hlamG : dqnLamV (mixingRate W) Lmax c 1 γ ≤ dqnLamV (mixingRate W) Lmax c 1 q := by
    rw [dqnLamV_def, dqnLamV_def]
    have hc0' : 0 ≤ mixingRate W ^ 3 * Lmax * c * (1 + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left hγ_le_q hc0']
  exact ⟨isBoundedStepSchedule_const hc0, by simpa only [heq] using hc, hlamG.trans_lt hlamQ,
    hlamQ⟩

end ConstantStepRemark

end

end Papers.arxiv_2402_06778
