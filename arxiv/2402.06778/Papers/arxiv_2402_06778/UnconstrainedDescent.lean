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

public import Papers.arxiv_2402_06778.DisagreementBounds

/-!
# Constructive Step-Size Threshold and One-Step Descent for Unconstrained DQN

Defines `dqnStabCoeff` and `dqnStepBound` and proves the one-step smooth descent inequality
(`dqn_one_step_descent`) for unconstrained DQN in `arXiv:2402.06778v1`.
-/

namespace Papers.arxiv_2402_06778

open Filter Topology
open scoped InnerProductSpace Matrix

public section

/-! ### 1. Constructive Step-Size Stability Threshold -/

section StepSizeThreshold

/-- Constructive step-size stability constant dominating the quadratic coupling terms of the
coupled `(X, V)` disagreement bounds and the `L_max`-smooth descent inequality. -/
noncomputable def dqnStabCoeff (lam Lmax γ rα : ℝ) (N : ℕ) : ℝ :=
  let cX : ℝ := (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - lam)
  let cV0 : ℝ := 4 / (1 - lam) *
    (lam * Lmax * (1 + lam) * cX +
      lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ)
  let cV : ℝ := cV0 * (1 + Real.sqrt (N : ℝ))
  let cX_tot : ℝ := cX * (cV + 1 + Real.sqrt (N : ℝ))
  let s_coeff : ℝ := γ * (cV + 1)
  γ * cV + (Lmax / 2) * s_coeff ^ 2 + Lmax * cX_tot * s_coeff

theorem dqnStabCoeff_def (lam Lmax γ rα : ℝ) (N : ℕ) :
    dqnStabCoeff lam Lmax γ rα N =
      let cX : ℝ := (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - lam)
      let cV0 : ℝ := 4 / (1 - lam) *
        (lam * Lmax * (1 + lam) * cX +
          lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ)
      let cV : ℝ := cV0 * (1 + Real.sqrt (N : ℝ))
      let cX_tot : ℝ := cX * (cV + 1 + Real.sqrt (N : ℝ))
      let s_coeff : ℝ := γ * (cV + 1)
      γ * cV + (Lmax / 2) * s_coeff ^ 2 + Lmax * cX_tot * s_coeff := (rfl)

/-- Explicit positive upper bound on `α_max` guaranteeing `dqnLamV < 1`, `dqnEta > 1 / 2`,
linear-in-`α_max` decoupling of `cumDisagreementX` and `cumDisagreementV`, and a strictly
negative descent coefficient on `∑ ‖agentMeanVec (jointGrad g (x l))‖²`. -/
noncomputable def dqnStepBound (lam Lmax μ γ rα : ℝ) (N : ℕ) : ℝ :=
  let cX : ℝ := (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - lam)
  let K : ℝ := lam * Lmax * (1 + lam) * cX +
    lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ
  min (dqnAlphaCrit lam Lmax γ rα)
    (min 1 (min (μ / (2 * rα * (dqnStabCoeff lam Lmax γ rα N + 1)))
      ((1 - lam) / (4 * K + 1))))

theorem dqnStepBound_def (lam Lmax μ γ rα : ℝ) (N : ℕ) :
    dqnStepBound lam Lmax μ γ rα N =
      let cX : ℝ := (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - lam)
      let K : ℝ := lam * Lmax * (1 + lam) * cX +
        lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ
      min (dqnAlphaCrit lam Lmax γ rα)
        (min 1 (min (μ / (2 * rα * (dqnStabCoeff lam Lmax γ rα N + 1)))
          ((1 - lam) / (4 * K + 1)))) := (rfl)

theorem dqnStabCoeff_nonneg {lam Lmax γ rα : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hLmax : 0 ≤ Lmax) (hγ : 0 ≤ γ) (hr : 0 ≤ rα) (N : ℕ) :
    0 ≤ dqnStabCoeff lam Lmax γ rα N := by
  rw [dqnStabCoeff_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  positivity

theorem dqnStepBound_pos {lam Lmax μ γ rα : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hLmax : 0 ≤ Lmax) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hr : 1 ≤ rα) (N : ℕ) :
    0 < dqnStepBound lam Lmax μ γ rα N := by
  rw [dqnStepBound_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
  have hr0 : 0 < rα := zero_lt_one.trans_le hr
  have hcrit : 0 < dqnAlphaCrit lam Lmax γ rα := dqnAlphaCrit_pos hlam0 hlam1 hLmax hγ hr0.le
  have hstab : 0 ≤ dqnStabCoeff lam Lmax γ rα N :=
    dqnStabCoeff_nonneg hlam0 hlam1 hLmax hγ hr0.le N
  have hd1 : 0 < 2 * rα * (dqnStabCoeff lam Lmax γ rα N + 1) := by positivity
  have hd2 : 0 < 4 * (lam * Lmax * (1 + lam) *
      ((lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - lam)) +
      lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ) + 1 := by
    positivity
  exact lt_min hcrit (lt_min one_pos (lt_min (div_pos hμ hd1) (div_pos h1 hd2)))

end StepSizeThreshold

/-! ### 2. Smooth Descent and Coupled `ℓ₂` Gradient Summability -/

section DescentAndSummability

theorem sqrt_sum_const_mul (S : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) (u : ℕ → ℝ) :
    Real.sqrt (∑ l ∈ S, (c * u l) ^ 2) = c * Real.sqrt (∑ l ∈ S, u l ^ 2) := by
  have hex : ∑ l ∈ S, (c * u l) ^ 2 = c ^ 2 * ∑ l ∈ S, u l ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hex, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem sum_mul_le_sqrt_sum_sq (S : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ k ∈ S, 0 ≤ a k) (hb : ∀ k ∈ S, 0 ≤ b k) :
    ∑ k ∈ S, a k * b k ≤ Real.sqrt (∑ k ∈ S, a k ^ 2) * Real.sqrt (∑ k ∈ S, b k ^ 2) := by
  have hle := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S a b)
  rw [Real.sqrt_sq (Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) (hb k hk)),
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle
  exact hle

private lemma sum_norm_le_sqrt_card_mul_norm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, ‖x i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
  have hsq : (∑ i : ι, ‖x i‖) ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * ‖x‖) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem norm_aggAvgGrad_sub_agentMeanVec_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {f : ι → EuclideanSpace ℝ κ → ℝ}
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ι → ℝ}
    (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    (x : AgentState ι κ) :
    ‖aggAvgGrad g (agentMeanVec x) - agentMeanVec (jointGrad g x)‖ ≤
      Lmax / Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement x‖ := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hcard
  have hdiff : aggAvgGrad g (agentMeanVec x) - agentMeanVec (jointGrad g x) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (g i (agentMeanVec x) - g i (x i)) := by
    rw [aggAvgGrad_def, agentMeanVec_def (jointGrad g x), ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; ext j; simp only [jointGrad_apply]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, (g i (agentMeanVec x) - g i (x i))‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖g i (agentMeanVec x) - g i (x i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Lmax * ‖agentDisagreement x i‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hcard.le)
        have hlip := ((isSmoothConvexCoercive_iff f g L).mp hf i).2.2.2.lipschitz
          (agentMeanVec x) (x i)
        rw [show ‖agentMeanVec x - x i‖ = ‖agentDisagreement x i‖ by
          rw [agentDisagreement_apply, norm_sub_rev]] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
    _ = (Fintype.card ι : ℝ)⁻¹ * (Lmax * ∑ i : ι, ‖agentDisagreement x i‖) := by
        rw [← Finset.mul_sum]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * (Lmax * (Real.sqrt (Fintype.card ι : ℝ) *
          ‖agentDisagreement x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_card_mul_norm _) hLmax)
          (inv_nonneg.mpr hcard.le)
    _ = Lmax / Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement x‖ := by
        have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
          Real.sq_sqrt hcard.le
        field_simp [hsqrt.ne', hcard.ne']; rw [hsq, mul_comm Lmax]

private lemma z_eq_kronIdMap_d {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) (k : ℕ) :
    z k = kronIdMap W (d k) := by
  rw [isDQNSequence_iff] at hdqn
  cases k with | zero => exact hdqn.2.1 | succ m => exact hdqn.2.2.2.2.2 m

theorem norm_z_le_gamma_mul {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {k : ℕ} {μ γ : ℝ}
    (hC : ∀ i, HasSpectralBounds (C k i) μ γ) :
    ‖z k‖ ≤ γ * (‖agentDisagreement (v k)‖ +
      Real.sqrt (Fintype.card ι : ℝ) * ‖agentMeanVec (jointGrad g (x k))‖) := by
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC ‹Nonempty ι›.some)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hv_le : ‖v k‖ ≤ ‖agentDisagreement (v k)‖ +
      Real.sqrt (Fintype.card ι : ℝ) * ‖agentMeanVec (jointGrad g (x k))‖ := by
    have hv_split : v k = agentDisagreement (v k) + agentMean (v k) := by
      rw [agentDisagreement_def, sub_add_cancel]
    calc ‖v k‖ = ‖agentDisagreement (v k) + agentMean (v k)‖ := by rw [← hv_split]
      _ ≤ ‖agentDisagreement (v k)‖ + ‖agentMean (v k)‖ := norm_add_le _ _
      _ = ‖agentDisagreement (v k)‖ +
            Real.sqrt (Fintype.card ι : ℝ) * ‖agentMeanVec (jointGrad g (x k))‖ := by
          rw [agentMean_v_eq_agentMean_jointGrad hW hdqn k, norm_agentMean_eq]
  calc ‖z k‖ = ‖kronIdMap W (d k)‖ := by rw [z_eq_kronIdMap_d hdqn k]
    _ ≤ ‖d k‖ := norm_kronIdMap_le_of_mem_doublyStochastic hW _
    _ ≤ γ * ‖v k‖ := norm_d_le_mul_v hdqn hC
    _ ≤ γ * (‖agentDisagreement (v k)‖ +
          Real.sqrt (Fintype.card ι : ℝ) * ‖agentMeanVec (jointGrad g (x k))‖) :=
        mul_le_mul_of_nonneg_left hv_le hγ

theorem sqrt_sum_range_scale_z_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) {m t : ℕ} (hm : m ≤ t + 1) :
    Real.sqrt (∑ l ∈ Finset.range m, ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2) ≤
      αmax * γ * (cumDisagreementV v t + Real.sqrt (Fintype.card ι : ℝ) *
        Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2)) := by
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC 0 ‹Nonempty ι›.some)
  have hγ : 0 ≤ γ := (hCi₀.2.1.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hα_abs : ∀ k i, |α k i| ≤ αmax := fun k i ↦
    (abs_of_pos (hα_bd.2.2.1 k i).1).symm ▸ (hα_bd.2.2.1 k i).2
  let Nsqrt := Real.sqrt (Fintype.card ι : ℝ)
  let G := Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2)
  have h_all : ∀ l, ‖agentMean (scaleAgents (α l) (z l))‖ ≤
      αmax * γ * ‖agentDisagreement (v l)‖ +
        αmax * γ * Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖ := fun l ↦
    calc ‖agentMean (scaleAgents (α l) (z l))‖
        ≤ ‖scaleAgents (α l) (z l)‖ := norm_agentMean_le _
      _ ≤ αmax * ‖z l‖ := norm_scaleAgents_le (hα_abs l) _
      _ ≤ αmax * (γ * (‖agentDisagreement (v l)‖ +
            Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖)) :=
          mul_le_mul_of_nonneg_left (norm_z_le_gamma_mul hW hdqn (hC l)) hα_bd.1.le
      _ = αmax * γ * ‖agentDisagreement (v l)‖ +
            αmax * γ * Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖ := by ring
  have hsub : ∑ l ∈ Finset.range m, ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 ≤
      ∑ l ∈ Finset.range (t + 1), (αmax * γ * ‖agentDisagreement (v l)‖ +
        αmax * γ * Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ sq_nonneg _).trans
      (Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_all l) 2)
  have htri := cum_l2_triangle_le (Finset.range (t + 1))
    (fun l ↦ αmax * γ * ‖agentDisagreement (v l)‖)
    (fun l ↦ αmax * γ * Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖)
  have hc1 : 0 ≤ αmax * γ := mul_nonneg hα_bd.1.le hγ
  rw [sqrt_sum_const_mul _ hc1, sqrt_sum_const_mul _ (mul_nonneg hc1 (Real.sqrt_nonneg _)),
    ← cumDisagreementV_def] at htri
  exact ((Real.sqrt_le_sqrt hsub).trans htri).trans_eq (by ring)

theorem sqrt_sum_range_meanVec_scale_z_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (t : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (scaleAgents (α l) (z l))‖ ^ 2) ≤
      (αmax * γ / Real.sqrt (Fintype.card ι : ℝ)) * (cumDisagreementV v t +
        Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2)) := by
  have hsqrt : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have h_eq : ∀ l, ‖agentMeanVec (scaleAgents (α l) (z l))‖ =
      (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ‖agentMean (scaleAgents (α l) (z l))‖ := fun l ↦ by
    rw [norm_agentMean_eq]; field_simp [hsqrt.ne']
  simp_rw [h_eq, sqrt_sum_const_mul _ (inv_nonneg.mpr hsqrt.le)]
  exact (mul_le_mul_of_nonneg_left (sqrt_sum_range_scale_z_le hW hdqn hC hα le_rfl)
    (inv_nonneg.mpr hsqrt.le)).trans_eq (by ring)

theorem sqrt_sum_range_mean_grad_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (x : ℕ → AgentState ι κ) (t : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range t, ‖agentMean (jointGrad g (x l))‖ ^ 2) ≤
      Real.sqrt (Fintype.card ι : ℝ) *
        Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) := by
  have hex : ∑ l ∈ Finset.range t, ‖agentMean (jointGrad g (x l))‖ ^ 2 ≤
      Real.sqrt (Fintype.card ι : ℝ) ^ 2 *
        ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 := by
    calc ∑ l ∈ Finset.range t, ‖agentMean (jointGrad g (x l))‖ ^ 2
        ≤ ∑ l ∈ Finset.range (t + 1), ‖agentMean (jointGrad g (x l))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ t))
            fun _ _ _ ↦ sq_nonneg _
      _ = ∑ l ∈ Finset.range (t + 1),
            ((Fintype.card ι : ℝ) * ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) :=
          Finset.sum_congr rfl fun l _ ↦ norm_agentMean_sq_eq _
      _ = Real.sqrt (Fintype.card ι : ℝ) ^ 2 *
            ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 := by
          rw [← Finset.mul_sum, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc Real.sqrt (∑ l ∈ Finset.range t, ‖agentMean (jointGrad g (x l))‖ ^ 2)
      ≤ Real.sqrt (Real.sqrt (Fintype.card ι : ℝ) ^ 2 *
          ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) :=
        Real.sqrt_le_sqrt hex
    _ = Real.sqrt (Fintype.card ι : ℝ) *
          Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]

theorem dqn_one_step_descent {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα) (k : ℕ) :
    aggAvgObj f (agentMeanVec (x (k + 1))) ≤
      aggAvgObj f (agentMeanVec (x k)) -
        (αmax * μ / rα) * ‖agentMeanVec (jointGrad g (x k))‖ ^ 2 +
        (αmax * γ / Real.sqrt (Fintype.card ι : ℝ)) *
          ‖agentMeanVec (jointGrad g (x k))‖ * ‖agentDisagreement (v k)‖ +
        (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖ *
          ‖agentMeanVec (scaleAgents (α k) (z k))‖ +
        (Lmax / 2) * ‖agentMeanVec (scaleAgents (α k) (z k))‖ ^ 2 := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC k ‹Nonempty ι›.some)
  have hμ : 0 < μ := hCi₀.2.1
  have hγ : 0 ≤ γ := (hμ.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hr_pos : 0 < rα := zero_lt_one.trans_le (one_le_stepSizeRatio hα)
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hcard
  let xbar := agentMeanVec (x k)
  let gbar := agentMeanVec (jointGrad g (x k))
  let sbar := agentMeanVec (scaleAgents (α k) (z k))
  have hquad := (hasLipschitzGrad_aggAvgObj hf hLmax hL).apply_le_add_inner_add_div_norm_sq
    xbar (agentMeanVec (x (k + 1)))
  have hxstep : agentMeanVec (x (k + 1)) - xbar = sbar := by
    rw [agentMeanVec_x_succ hW hdqn k]; simp [xbar, sbar]
  rw [hxstep] at hquad
  have hgrad_split : ⟪aggAvgGrad g xbar, sbar⟫_ℝ =
      ⟪gbar, sbar⟫_ℝ + ⟪aggAvgGrad g xbar - gbar, sbar⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hgrad_err : ⟪aggAvgGrad g xbar - gbar, sbar⟫_ℝ ≤
      (Lmax / Real.sqrt (Fintype.card ι : ℝ)) * ‖agentDisagreement (x k)‖ * ‖sbar‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_aggAvgGrad_sub_agentMeanVec_le hf hL (x k))
        (norm_nonneg _)))
  have hdqn' := (isDQNSequence_iff W g x v z d C α).mp hdqn
  have hv_eq : ∀ j : ι, v k j = gbar + agentDisagreement (v k) j := fun j ↦ by
    have hm := agentMeanVec_v_eq_agentMeanVec_jointGrad hW hdqn k
    dsimp only [gbar]
    rw [agentDisagreement_apply, ← hm]; abel
  have hd_inner : ∀ j : ι, ⟪gbar, d k j⟫_ℝ ≤
      -(μ * ‖gbar‖ ^ 2) + γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖ := fun j ↦ by
    have hdkj : d k j = -(C k j).toEuclideanLin gbar -
        (C k j).toEuclideanLin (agentDisagreement (v k) j) := by
      rw [hdqn'.2.2.1 k j, hv_eq j, map_add, neg_add']
    rw [hdkj, inner_sub_right, inner_neg_right]
    have hlow : μ * ‖gbar‖ ^ 2 ≤ ⟪gbar, (C k j).toEuclideanLin gbar⟫_ℝ :=
      (((hasSpectralBounds_iff _ _ _).mp (hC k j)).2.2.2 gbar).1
    have hup : -⟪gbar, (C k j).toEuclideanLin (agentDisagreement (v k) j)⟫_ℝ ≤
        γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖ := by
      have hcs : -⟪gbar, (C k j).toEuclideanLin (agentDisagreement (v k) j)⟫_ℝ ≤
          ‖gbar‖ * ‖(C k j).toEuclideanLin (agentDisagreement (v k) j)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm gbar
          ((C k j).toEuclideanLin (agentDisagreement (v k) j)))
      have hbd : ‖gbar‖ * ‖(C k j).toEuclideanLin (agentDisagreement (v k) j)‖ ≤
          ‖gbar‖ * (γ * ‖agentDisagreement (v k) j‖) :=
        mul_le_mul_of_nonneg_left ((hC k j).norm_toEuclideanLin_le _) (norm_nonneg gbar)
      linarith [hcs, hbd]
    linarith
  have hz_inner : ∀ i : ι, ⟪gbar, z k i⟫_ℝ ≤
      -(μ * ‖gbar‖ ^ 2) + ∑ j : ι, W i j * (γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖) := by
    intro i
    have hzi : z k i = ∑ j : ι, W i j • d k j := by
      rw [z_eq_kronIdMap_d hdqn k, kronIdMap_apply]
    rw [hzi, inner_sum]
    simp_rw [real_inner_smul_right]
    calc ∑ j : ι, W i j * ⟪gbar, d k j⟫_ℝ
        ≤ ∑ j : ι, W i j * (-(μ * ‖gbar‖ ^ 2) + γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hd_inner j) (nonneg_of_mem_doublyStochastic hW)
      _ = -(μ * ‖gbar‖ ^ 2) +
            ∑ j : ι, W i j * (γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            sum_row_of_mem_doublyStochastic hW i, one_mul]
  have hsbar_inner : ⟪gbar, sbar⟫_ℝ ≤ -(αmax * μ / rα) * ‖gbar‖ ^ 2 +
      (αmax * γ / Real.sqrt (Fintype.card ι : ℝ)) * ‖gbar‖ * ‖agentDisagreement (v k)‖ := by
    have h_eq : ⟪gbar, sbar⟫_ℝ =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α k i * ⟪gbar, z k i⟫_ℝ := by
      dsimp only [sbar]
      rw [agentMeanVec_def, real_inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [scaleAgents_apply, real_inner_smul_right]
    have h_step1 : ∑ i : ι, α k i * ⟪gbar, z k i⟫_ℝ ≤
        -((∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2)) +
          αmax * γ * ‖gbar‖ * ∑ j : ι, ‖agentDisagreement (v k) j‖ := by
      calc ∑ i : ι, α k i * ⟪gbar, z k i⟫_ℝ
          ≤ ∑ i : ι, α k i * (-(μ * ‖gbar‖ ^ 2) +
              ∑ j : ι, W i j * (γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hz_inner i) (hα_bd.2.2.1 k i).1.le
        _ = -((∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2)) +
              ∑ i : ι, α k i * ∑ j : ι, W i j * (γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖) := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
              ← Finset.sum_mul]
        _ ≤ -((∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2)) +
              ∑ i : ι, αmax * ∑ j : ι, W i j * (γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
            refine mul_le_mul_of_nonneg_right (hα_bd.2.2.1 k i).2 (Finset.sum_nonneg fun j _ ↦ ?_)
            exact mul_nonneg (nonneg_of_mem_doublyStochastic hW)
              (mul_nonneg (mul_nonneg hγ (norm_nonneg _)) (norm_nonneg _))
        _ = -((∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2)) +
              αmax * γ * ‖gbar‖ * ∑ j : ι, ‖agentDisagreement (v k) j‖ := by
            congr 1
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hcol : ∑ j : ι, ∑ i : ι, W i j * (γ * ‖gbar‖ * ‖agentDisagreement (v k) j‖) =
                γ * ‖gbar‖ * ∑ j : ι, ‖agentDisagreement (v k) j‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul, mul_assoc]
            rw [hcol]; ring
    have h_mean_ge : αmax / rα ≤ meanStepSize (α k) := (div_le_iff₀' hr_pos).mpr (hα_bd.2.2.2 k)
    have h_first : (Fintype.card ι : ℝ)⁻¹ * (-((∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2))) ≤
        -(αmax * μ / rα) * ‖gbar‖ ^ 2 := by
      have hmul : (αmax / rα) * (μ * ‖gbar‖ ^ 2) ≤ meanStepSize (α k) * (μ * ‖gbar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h_mean_ge (mul_nonneg hμ.le (sq_nonneg _))
      rw [meanStepSize_def] at hmul
      linarith [show (Fintype.card ι : ℝ)⁻¹ * (-((∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2))) =
        -(((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α k i) * (μ * ‖gbar‖ ^ 2)) by ring,
        show (αmax / rα) * (μ * ‖gbar‖ ^ 2) = (αmax * μ / rα) * ‖gbar‖ ^ 2 by ring]
    have h_second : (Fintype.card ι : ℝ)⁻¹ *
          (αmax * γ * ‖gbar‖ * ∑ j : ι, ‖agentDisagreement (v k) j‖) ≤
        (αmax * γ / Real.sqrt (Fintype.card ι : ℝ)) * ‖gbar‖ * ‖agentDisagreement (v k)‖ := by
      have h_ag : 0 ≤ αmax * γ * ‖gbar‖ := mul_nonneg (mul_nonneg hα_bd.1.le hγ) (norm_nonneg _)
      have h_sn := sum_norm_le_sqrt_card_mul_norm (agentDisagreement (v k))
      have hsum_bd := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h_sn h_ag) (inv_nonneg.mpr hcard.le)
      have heq : (Fintype.card ι : ℝ)⁻¹ * (αmax * γ * ‖gbar‖ *
            (Real.sqrt (Fintype.card ι : ℝ) * ‖agentDisagreement (v k)‖)) =
          (αmax * γ / Real.sqrt (Fintype.card ι : ℝ)) * ‖gbar‖ * ‖agentDisagreement (v k)‖ := by
        have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
          Real.sq_sqrt hcard.le
        field_simp [hsqrt.ne', hcard.ne']
        rw [hsq]; ring
      exact hsum_bd.trans_eq heq
    rw [h_eq]
    have hmul := mul_le_mul_of_nonneg_left h_step1 (inv_nonneg.mpr hcard.le)
    rw [mul_add] at hmul
    linarith [hmul, h_first, h_second]
  linarith [hquad, hgrad_split, hgrad_err, hsbar_inner]

end DescentAndSummability

end

end Papers.arxiv_2402_06778
