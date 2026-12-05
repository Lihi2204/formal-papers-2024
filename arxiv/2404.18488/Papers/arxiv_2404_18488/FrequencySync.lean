module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang, "Emergent
   dynamics of the inertial Kuramoto model with frustration on a locally coupled graph",
   arXiv:2404.18488, https://arxiv.org/abs/2404.18488v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu and Xiongtao Zhang,
"Emergent dynamics of the inertial Kuramoto model with frustration on a locally coupled graph",
arXiv:2404.18488 (v1), https://arxiv.org/abs/2404.18488v1 (Nonlinearity, 2025-09-09,
DOI: https://doi.org/10.1088/1361-6544/adfff4). Original paper copyright (c) 2024 Tingting Zhu and
Xiongtao Zhang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2404_18488/README.md.
-/

public import Papers.arxiv_2404_18488.PhaseEntrance

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential Frequency Synchronization via Hypocoercive Frequency Energy Dissipation

Second-order dissipative interval differential inequality for the frequency convex-combination
diameter $F(t)$ after finite-time quarter-circle entrance, first-order interval differential
inequality for the jerk convex-combination diameter $B(t)$, homogeneous dissipative Grönwall decay
of the hypocoercive frequency energy $\mathcal{E}_2(t)$, exponential convergence of the frequency
diameter $D_\omega(t)$ to zero, asymptotic complete frequency synchronization, and concrete
intended-domain joint satisfiability on a locally coupled three-oscillator path network.

## Main declarations

- **Interval differential inequalities after quarter-circle entrance**:
  `freqConvDiam_second_order_odi`, `jerkConvDiam_first_order_odi`.
- **Hypocoercive frequency-energy dissipation and Grönwall decay**:
  `freqEnergy_interval_deriv_le`, `freqEnergy_right_deriv_le`, `freqEnergy_ae_deriv_le`,
  `freqEnergy_le_mul_exp`, `oscDiameter_omega_le_exp_of_ge_phaseEntranceTime`,
  `freqEnergy_ae_deriv_and_oscDiameter_omega_le_exp`.
- **Main exponential frequency synchronization theorem and non-vacuity**:
  `exponential_freq_synchronization`, `isAsymptoticFreqSync_of_assumptions`,
  `exists_pathThreeMatrix_exponential_sync_solution`.

## Source correspondence

Section 1 and Section 4 of `arXiv:2404.18488v1`:
- Lemma 4.2 (`\label{s_fre_dynamic}`, Eqs. `\label{N-1}`–`\label{N-6}`):
  `freqConvDiam_second_order_odi`.
- Lemma 4.3 (`\label{f_B_dynamic}`, Eqs. `\label{R-1}`–`\label{R-4}`):
  `jerkConvDiam_first_order_odi`.
- Lemma 4.4 (`\label{syn}`, Eqs. `\label{R-5}`–`\label{R-11}`):
  `freqEnergy_interval_deriv_le`, `freqEnergy_right_deriv_le`, `freqEnergy_ae_deriv_le`,
  `freqEnergy_le_mul_exp`, `oscDiameter_omega_le_exp_of_ge_phaseEntranceTime`,
  `freqEnergy_ae_deriv_and_oscDiameter_omega_le_exp`.
- Theorem 1.1 and Definition 2.1:
  `exponential_freq_synchronization`, `isAsymptoticFreqSync_of_assumptions`,
  `exists_pathThreeMatrix_exponential_sync_solution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_18488

/-! ### 1. Second-order interval differential inequality for $F(t)$ after quarter-circle entrance -/

section FreqSecondOrderODI

private lemma cos_phase_diff_add_alpha_ge {N : ℕ} {θ : Fin N → ℝ} {α β γ D_inf δ c : ℝ}
    (hα₀ : 0 < α) (hH2 : ConvexCombParamBound α β γ D_inf δ c) (hD : oscDiameter θ < D_inf)
    (u v : Fin N) :
    Real.cos (D_inf + δ) ≤ Real.cos (θ u - θ v + α) := by
  rw [← Real.cos_abs (θ u - θ v + α)]
  have habs_le : |θ u - θ v + α| ≤ D_inf + δ := by
    have h1 := abs_add_le (θ u - θ v) α
    have h2 := abs_sub_le_oscDiameter θ u v
    rw [abs_of_pos hα₀] at h1
    linarith [hH2.alpha_lt_delta]
  have hsum_le_pi : D_inf + δ ≤ Real.pi := by
    linarith [hH2.delta_lt_pi_div_two_sub, Real.pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hsum_le_pi habs_le

private lemma one_le_pow_mul_cos_sub_pow_of_lt {α β γ D_inf δ c : ℝ} {a b : ℕ} (hab : a < b)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c) :
    1 ≤ c ^ b * Real.cos (D_inf + δ) - c ^ a := by
  have hc1 : 1 ≤ c := by linarith [hH2.two_lt_c]
  have hcos_pos : 0 < Real.cos (D_inf + δ) := hH2.cos_add_delta_pos
  have hsucc : c ^ (a + 1) ≤ c ^ b := pow_le_pow_right₀ hc1 hab
  have ha : 1 ≤ c ^ a := one_le_pow₀ hc1
  have h2 : 2 < c * Real.cos (D_inf + δ) := by linarith [hH2.one_lt_mul_cos_sub_one]
  have hmul : c ^ (a + 1) * Real.cos (D_inf + δ) ≤ c ^ b * Real.cos (D_inf + δ) :=
    mul_le_mul_of_nonneg_right hsucc hcos_pos.le
  have hexp : c ^ (a + 1) * Real.cos (D_inf + δ) - c ^ a =
      c ^ a * (c * Real.cos (D_inf + δ) - 1) := by rw [pow_succ]; ring
  nlinarith

private lemma weighted_skewSymm_lt_sum_eq {N : ℕ} (a b : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (hskew : ∀ i j : Fin N, W j i = -W i j) :
    ∑ i : Fin N, ∑ j : Fin N, (if j < i then a i * W i j else if i < j then b i * W i j else 0) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (a i - b j) * W i j := by
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N,
        (if j < i then a i * W i j else if i < j then b i * W i j else 0)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), a i * W i j) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), b i * W i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, hlt.not_gt]
    · simp
    · simp [hgt, hgt.not_gt]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), b i * W i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (-b j * W i j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [hskew i j]; ring
    · rfl
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma weighted_skewSymm_gt_sum_eq {N : ℕ} (a b : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (hskew : ∀ i j : Fin N, W j i = -W i j) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then a i * W i j else if j < i then b i * W i j else 0) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), (a i - b j) * W i j := by
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N,
        (if i < j then a i * W i j else if j < i then b i * W i j else 0)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), a i * W i j) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), b i * W i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, hlt.not_gt]
    · simp
    · simp [hgt, hgt.not_gt]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), b i * W i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), (-b j * W i j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [hskew i j]; ring
    · rfl
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second-order dissipative interval differential inequality for $F(t)$: on every monotonicity
interval $J_l$ starting at `phaseEntranceTime`,
$m \ddot{F}(t) + \dot{F}(t) \le -\frac{2 K \psi_l}{N \sum_{n=0}^{N-1} c^n} F(t)$. -/
theorem freqConvDiam_second_order_odi {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) {l : ℕ}
    {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω (phaseEntranceTime Ψ Ω m K α c γ θ ω) l) :
    let J := orderInterval Ψ Ω m K α θ ω (phaseEntranceTime Ψ Ω m K α c γ θ ω) l
    m * derivWithin (derivWithin (freqConvDiam c ω) J) J t +
      derivWithin (freqConvDiam c ω) J t ≤
      -(2 * K * minEdgeWeight Ψ / ((N : ℝ) * geomWeightSum N c)) * freqConvDiam c ω t := by
  intro J
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < c := hH2.c_pos
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hc_pos
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
  have ht_star_nn : 0 ≤ t_star := phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω
  have ht_ge : t_star ≤ t := orderInterval_subset_Ici Ψ Ω m K α θ ω t_star l ht
  have hDt : oscDiameter (θ t) < D_inf :=
    (phaseEntrance_bounds_of_ge_phaseEntranceTime hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht_ge).2.1.1
  obtain ⟨_, σ_ω, _, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht_star_nn l
  have hσ : ∀ s ∈ J, Monotone (ω s ∘ σ_ω) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.1
  have hmono : Monotone (ω t ∘ σ_ω) := hσ t ht
  rw [mul_secondDerivWithin_add_derivWithin_freqConvDiam_eq c hm.ne' hsol ht_star_nn hσ ht]
  let W : Fin N → Fin N → ℝ :=
    fun i j ↦ Ψ (σ_ω i) (σ_ω j) * (ω t (σ_ω j) - ω t (σ_ω i))
  let C_cos : Fin N → Fin N → ℝ :=
    fun i j ↦ Real.cos (θ t (σ_ω j) - θ t (σ_ω i) + α)
  have hskew : ∀ i j : Fin N, W j i = -W i j := fun i j ↦ by
    dsimp [W]; rw [hG.isSymm.apply (σ_ω j) (σ_ω i)]; ring
  have hW_lt_nonpos : ∀ i j : Fin N, j < i → W i j ≤ 0 := fun i j hji ↦
    mul_nonpos_of_nonneg_of_nonpos (hG.nonneg _ _) (sub_nonpos.mpr (hmono hji.le))
  have hW_gt_nonneg : ∀ i j : Fin N, i < j → 0 ≤ W i j := fun i j hij ↦
    mul_nonneg (hG.nonneg _ _) (sub_nonneg.mpr (hmono hij.le))
  have hcos_lo : ∀ i j : Fin N, Real.cos (D_inf + δ) ≤ C_cos i j :=
    fun i j ↦ cos_phase_diff_add_alpha_ge hα₀ hH2 hDt (σ_ω j) (σ_ω i)
  have hcos_hi : ∀ i j : Fin N, C_cos i j ≤ 1 := fun i j ↦ Real.cos_le_one _
  have hinner_perm : ∀ i : Fin N,
      (∑ j : Fin N, Ψ (σ_ω i) j * Real.cos (θ t j - θ t (σ_ω i) + α) * (ω t j - ω t (σ_ω i))) =
        ∑ j : Fin N, C_cos i j * W i j := fun i ↦ by
    rw [← Equiv.sum_comp σ_ω
      (fun j ↦ Ψ (σ_ω i) j * Real.cos (θ t j - θ t (σ_ω i) + α) * (ω t j - ω t (σ_ω i)))]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [C_cos, W]; ring
  -- Step 1: Upper geometric combination bound (Eqs. N-3 and N-5)
  have hup_bound : ∑ i : Fin N, c ^ (i : ℕ) * ∑ j : Fin N, C_cos i j * W i j ≤
      -minEdgeWeight Ψ * oscDiameter (ω t) := by
    have hpt : ∑ i : Fin N, c ^ (i : ℕ) * ∑ j : Fin N, C_cos i j * W i j ≤
        ∑ i : Fin N, ∑ j : Fin N,
          (if j < i then (c ^ (i : ℕ) * Real.cos (D_inf + δ)) * W i j
           else if i < j then c ^ (i : ℕ) * W i j else 0) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hci_nn : 0 ≤ c ^ (i : ℕ) := pow_nonneg hc_pos.le (i : ℕ)
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp only [hji, ↓reduceIte]
        have h1 := mul_le_mul_of_nonpos_right (hcos_lo i j) (hW_lt_nonpos i j hji)
        exact (show c ^ (i : ℕ) * (C_cos i j * W i j) =
          c ^ (i : ℕ) * (C_cos i j * W i j) from rfl).trans_le
          ((mul_le_mul_of_nonneg_left h1 hci_nn).trans_eq (by ring))
      · simp [W]
      · simp only [hij, hij.not_gt, ↓reduceIte]
        have h1 := mul_le_mul_of_nonneg_right (hcos_hi i j) (hW_gt_nonneg i j hij)
        simpa [one_mul] using mul_le_mul_of_nonneg_left h1 hci_nn
    rw [weighted_skewSymm_lt_sum_eq (fun i : Fin N ↦ c ^ (i : ℕ) * Real.cos (D_inf + δ))
      (fun i : Fin N ↦ c ^ (i : ℕ)) W hskew] at hpt
    have hstep1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
          (c ^ (i : ℕ) * Real.cos (D_inf + δ) - c ^ (j : ℕ)) * W i j ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), W i j := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      have hpow := one_le_pow_mul_cos_sub_pow_of_lt hji hH2
      have hW_np := hW_lt_nonpos i j hji
      nlinarith
    have hstep2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), W i j ≤
        minEdgeWeight Ψ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (σ_ω j, σ_ω i) ∈ posEdgeSet Ψ),
            (ω t (σ_ω j) - ω t (σ_ω i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j < i
      · by_cases hedge : (σ_ω j, σ_ω i) ∈ posEdgeSet Ψ
        · simp only [hji, hedge, and_self, ↓reduceIte, W]
          exact mul_le_mul_of_nonpos_right
            (minEdgeWeight_le_of_pos (mem_posEdgeSet_iff.mp hedge))
            (sub_nonpos.mpr (hmono hji.le))
        · simp only [hji, hedge, and_false, ↓reduceIte, W]
          have h0 : Ψ (σ_ω i) (σ_ω j) = 0 :=
            le_antisymm (not_lt.mp fun hp ↦ hedge (mem_posEdgeSet_iff.mpr hp)) (hG.nonneg _ _)
          simp [h0]
      · simp [hji]
    have hsubadd := sum_sub_perm_le_neg_oscDiameter hG hmono
    exact hpt.trans (hstep1.trans (hstep2.trans (by nlinarith [hψl_pos])))
  -- Step 2: Lower geometric combination bound (Eq. N-6)
  have hlow_bound : minEdgeWeight Ψ * oscDiameter (ω t) ≤
      ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * ∑ j : Fin N, C_cos i j * W i j := by
    have hpt : ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then (c ^ (N - 1 - (i : ℕ)) * Real.cos (D_inf + δ)) * W i j
           else if j < i then c ^ (N - 1 - (i : ℕ)) * W i j else 0) ≤
        ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * ∑ j : Fin N, C_cos i j * W i j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hci_nn : 0 ≤ c ^ (N - 1 - (i : ℕ)) := pow_nonneg hc_pos.le _
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp only [hji, hji.not_gt, ↓reduceIte]
        have h1 := mul_le_mul_of_nonpos_right (hcos_hi i j) (hW_lt_nonpos i j hji)
        simpa [one_mul] using mul_le_mul_of_nonneg_left h1 hci_nn
      · simp [W]
      · simp only [hij, ↓reduceIte]
        have h1 := mul_le_mul_of_nonneg_right (hcos_lo i j) (hW_gt_nonneg i j hij)
        exact (show (c ^ (N - 1 - (i : ℕ)) * Real.cos (D_inf + δ)) * W i j =
          c ^ (N - 1 - (i : ℕ)) * (Real.cos (D_inf + δ) * W i j) by ring).trans_le
          (mul_le_mul_of_nonneg_left h1 hci_nn)
    rw [weighted_skewSymm_gt_sum_eq
      (fun i : Fin N ↦ c ^ (N - 1 - (i : ℕ)) * Real.cos (D_inf + δ))
      (fun i : Fin N ↦ c ^ (N - 1 - (i : ℕ))) W hskew] at hpt
    have hstep1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), W i j ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          (c ^ (N - 1 - (i : ℕ)) * Real.cos (D_inf + δ) - c ^ (N - 1 - (j : ℕ))) * W i j := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hidx : N - 1 - (j : ℕ) < N - 1 - (i : ℕ) := by
        have := i.isLt; have := j.isLt; change (i : ℕ) < (j : ℕ) at hij; omega
      have hpow := one_le_pow_mul_cos_sub_pow_of_lt hidx hH2
      have hW_nn := hW_gt_nonneg i j hij
      nlinarith
    have hstep2 : minEdgeWeight Ψ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (σ_ω j, σ_ω i) ∈ posEdgeSet Ψ),
            (ω t (σ_ω j) - ω t (σ_ω i)) ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), W i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i < j
      · by_cases hedge : (σ_ω j, σ_ω i) ∈ posEdgeSet Ψ
        · simp only [hij, hedge, and_self, ↓reduceIte, W]
          exact mul_le_mul_of_nonneg_right
            (minEdgeWeight_le_of_pos (mem_posEdgeSet_iff.mp hedge))
            (sub_nonneg.mpr (hmono hij.le))
        · simp only [hij, hedge, and_false, ↓reduceIte, W]
          have h0 : Ψ (σ_ω i) (σ_ω j) = 0 :=
            le_antisymm (not_lt.mp fun hp ↦ hedge (mem_posEdgeSet_iff.mpr hp)) (hG.nonneg _ _)
          simp [h0]
      · simp [hij]
    have hsubadd := oscDiameter_le_sum_sub_perm hG hmono
    exact (mul_le_mul_of_nonneg_left hsubadd hψl_pos.le).trans (hstep2.trans (hstep1.trans hpt))
  -- Step 3: Combine upper and lower combinations and compare D_ω(t) ≥ F(t)
  have hrew_sum :
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) *
          ((K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_ω i) j *
            Real.cos (θ t j - θ t (σ_ω i) + α) * (ω t j - ω t (σ_ω i))) =
        (K / ((N : ℝ) * geomWeightSum N c)) *
          ((∑ i : Fin N, c ^ (i : ℕ) * ∑ j : Fin N, C_cos i j * W i j) -
            ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * ∑ j : Fin N, C_cos i j * W i j) := by
    simp_rw [hinner_perm, mul_left_comm _ (K / (N : ℝ)), ← Finset.mul_sum, sub_mul,
      Finset.sum_sub_distrib]
    field_simp [hN_pos.ne', hS_pos.ne']
  rw [hrew_sum]
  have hdiff_le : (∑ i : Fin N, c ^ (i : ℕ) * ∑ j : Fin N, C_cos i j * W i j) -
      (∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * ∑ j : Fin N, C_cos i j * W i j) ≤
      -2 * minEdgeWeight Ψ * oscDiameter (ω t) := by linarith
  have hF_le : freqConvDiam c ω t ≤ oscDiameter (ω t) := (freqConvDiam_bounds hc_pos ω t).2
  have hmul1 := mul_le_mul_of_nonneg_left hdiff_le
    (show 0 ≤ K / ((N : ℝ) * geomWeightSum N c) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hF_le
    (show 0 ≤ 2 * K * minEdgeWeight Ψ / ((N : ℝ) * geomWeightSum N c) by positivity)
  have hid : (K / ((N : ℝ) * geomWeightSum N c)) * (-2 * minEdgeWeight Ψ * oscDiameter (ω t)) =
      -(2 * K * minEdgeWeight Ψ / ((N : ℝ) * geomWeightSum N c)) * oscDiameter (ω t) := by
    field_simp [hN_pos.ne', hS_pos.ne']
  linarith

end FreqSecondOrderODI

/-! ### 2. First-order interval differential inequality for $B(t)$ after quarter-circle entrance -/

section JerkFirstOrderODI

private lemma weighted_diff_le_two_mul_of_abs_le {N : ℕ} [NeZero N] {c U : ℝ} (hc : 0 < c)
    {g : Fin N → ℝ} (hg : ∀ i : Fin N, |g i| ≤ U) :
    (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g i ≤ 2 * U := by
  have hS : 0 < geomWeightSum N c := geomWeightSum_pos hc
  have hup : ∑ i : Fin N, c ^ (i : ℕ) * g i ≤ geomWeightSum N c * U :=
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_of_abs_le (hg i)) (pow_nonneg hc.le (i : ℕ))).trans_eq
      (by rw [← Finset.sum_mul, sum_fin_pow_eq_geomWeightSum])
  have hlow : geomWeightSum N c * (-U) ≤ ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * g i :=
    (show geomWeightSum N c * (-U) = ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * (-U) by
      rw [← Finset.sum_mul, sum_fin_rev_pow_eq_geomWeightSum]).trans_le
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hg i))
          (pow_nonneg hc.le (N - 1 - (i : ℕ))))
  have hsplit : ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g i =
      (∑ i : Fin N, c ^ (i : ℕ) * g i) - ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * g i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  rw [inv_mul_le_iff₀ hS, hsplit]
  linarith

/-- First-order interval differential inequality for the jerk convex-combination diameter
$B(t)$: on every monotonicity interval $J_l$ starting at
`phaseEntranceTime`,
$m \dot{B}(t) + B(t) \le \frac{2 K \psi_u}{\eta} A(t) +
\frac{2 K \psi_u (D^\infty \cos \alpha + \sin \alpha)}{\eta^2} F(t)^2$. -/
theorem jerkConvDiam_first_order_odi {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) {l : ℕ}
    {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω (phaseEntranceTime Ψ Ω m K α c γ θ ω) l) :
    let J := orderInterval Ψ Ω m K α θ ω (phaseEntranceTime Ψ Ω m K α c γ θ ω) l
    m * derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) J t +
      jerkConvDiam Ψ Ω m K α c θ ω t ≤
      (2 * K * maxEdgeWeight Ψ / combRatio c) * accelConvDiam Ψ Ω m K α c θ ω t +
        (2 * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2) *
          freqConvDiam c ω t ^ 2 := by
  intro J
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < c := hH2.c_pos
  have hη_pos : 0 < combRatio c := hH2.combRatio_pos
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
  have ht_star_nn : 0 ≤ t_star := phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω
  have ht_ge : t_star ≤ t := orderInterval_subset_Ici Ψ Ω m K α θ ω t_star l ht
  have hDt : oscDiameter (θ t) < D_inf :=
    (phaseEntrance_bounds_of_ge_phaseEntranceTime hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht_ge).2.1.1
  obtain ⟨_, _, _, σ_b, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht_star_nn l
  have hσ : ∀ s ∈ J, Monotone (kuramotoJerk Ψ Ω m K α θ ω s ∘ σ_b) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.2.2
  rw [mul_derivWithin_add_jerkConvDiam_eq c hm.ne' hsol ht_star_nn hσ ht]
  let a_vec := kuramotoAccel Ψ Ω m K α θ ω t
  let U : ℝ := K * maxEdgeWeight Ψ * oscDiameter a_vec +
    K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) * oscDiameter (ω t) ^ 2
  have habs : ∀ i : Fin N,
      |(K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_b i) j *
          (Real.cos (θ t j - θ t (σ_b i) + α) * (a_vec j - a_vec (σ_b i)) -
            Real.sin (θ t j - θ t (σ_b i) + α) * (ω t j - ω t (σ_b i)) ^ 2)| ≤ U := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (div_nonneg hK.le hN_pos.le)]
    have hterm : ∀ j : Fin N,
        |Ψ (σ_b i) j * (Real.cos (θ t j - θ t (σ_b i) + α) * (a_vec j - a_vec (σ_b i)) -
            Real.sin (θ t j - θ t (σ_b i) + α) * (ω t j - ω t (σ_b i)) ^ 2)| ≤
          maxEdgeWeight Ψ * (oscDiameter a_vec +
            (D_inf * Real.cos α + Real.sin α) * oscDiameter (ω t) ^ 2) := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (hG.nonneg _ _)]
      refine mul_le_mul (le_maxEdgeWeight hG _ _) ?_ (abs_nonneg _) hψu_pos.le
      have hcos_a : |Real.cos (θ t j - θ t (σ_b i) + α) * (a_vec j - a_vec (σ_b i))| ≤
          oscDiameter a_vec := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (abs_sub_le_oscDiameter a_vec j (σ_b i))
      have hsin_le : |Real.sin (θ t j - θ t (σ_b i) + α)| ≤
          D_inf * Real.cos α + Real.sin α := by
        rw [Real.sin_add]
        have h1 := mul_le_mul_of_nonneg_right
          (Real.abs_sin_le_abs.trans ((abs_sub_le_oscDiameter (θ t) j (σ_b i)).trans hDt.le))
          hcosα_pos.le
        have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (θ t j - θ t (σ_b i)))
          hsinα_pos.le
        have h3 := abs_add_le (Real.sin (θ t j - θ t (σ_b i)) * Real.cos α)
          (Real.cos (θ t j - θ t (σ_b i)) * Real.sin α)
        rw [abs_mul, abs_mul, abs_of_pos hcosα_pos, abs_of_pos hsinα_pos] at h3
        linarith
      have hsq_le : (ω t j - ω t (σ_b i)) ^ 2 ≤ oscDiameter (ω t) ^ 2 := by
        rw [← sq_abs (ω t j - ω t (σ_b i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_oscDiameter (ω t) j (σ_b i)) 2
      have hsin_ω : |Real.sin (θ t j - θ t (σ_b i) + α) * (ω t j - ω t (σ_b i)) ^ 2| ≤
          (D_inf * Real.cos α + Real.sin α) * oscDiameter (ω t) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (ω t j - ω t (σ_b i)))]
        exact mul_le_mul hsin_le hsq_le (sq_nonneg _) ((abs_nonneg _).trans hsin_le)
      exact (abs_sub _ _).trans (add_le_add hcos_a hsin_ω)
    have hsum : |∑ j : Fin N, Ψ (σ_b i) j *
          (Real.cos (θ t j - θ t (σ_b i) + α) * (a_vec j - a_vec (σ_b i)) -
            Real.sin (θ t j - θ t (σ_b i) + α) * (ω t j - ω t (σ_b i)) ^ 2)| ≤
        (N : ℝ) * (maxEdgeWeight Ψ * (oscDiameter a_vec +
          (D_inf * Real.cos α + Real.sin α) * oscDiameter (ω t) ^ 2)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hK.le hN_pos.le)).trans_eq
      (by dsimp [U]; field_simp [hN_pos.ne'])
  have h2U := weighted_diff_le_two_mul_of_abs_le hc_pos habs
  have hDa_le : oscDiameter a_vec ≤ accelConvDiam Ψ Ω m K α c θ ω t / combRatio c :=
    (le_div_iff₀' hη_pos).mpr (accelConvDiam_bounds Ψ Ω m K α hc_pos θ ω t).1
  have hDω_le : oscDiameter (ω t) ≤ freqConvDiam c ω t / combRatio c :=
    (le_div_iff₀' hη_pos).mpr (freqConvDiam_bounds hc_pos ω t).1
  have hDω_sq : oscDiameter (ω t) ^ 2 ≤ freqConvDiam c ω t ^ 2 / combRatio c ^ 2 :=
    (pow_le_pow_left₀ (oscDiameter_nonneg (ω t)) hDω_le 2).trans_eq (div_pow _ _ 2)
  have hm1 := mul_le_mul_of_nonneg_left hDa_le (show 0 ≤ 2 * K * maxEdgeWeight Ψ by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hDω_sq
    (show 0 ≤ 2 * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) by
      have := hH2.d_inf_pos; positivity)
  refine h2U.trans ?_
  dsimp [U]
  have hid1 : 2 * K * maxEdgeWeight Ψ * (accelConvDiam Ψ Ω m K α c θ ω t / combRatio c) =
      (2 * K * maxEdgeWeight Ψ / combRatio c) * accelConvDiam Ψ Ω m K α c θ ω t := by ring
  have hid2 : 2 * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) *
        (freqConvDiam c ω t ^ 2 / combRatio c ^ 2) =
      (2 * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2) *
        freqConvDiam c ω t ^ 2 := by ring
  linarith

end JerkFirstOrderODI

/-! ### 3. Exponential decay of $\mathcal{E}_2(t)$ and $D_\omega(t)$ after `phaseEntranceTime` -/

section FreqEnergyDecay

/-- Interval derivative dissipation bound for $\mathcal{E}_2(t)$ on every monotonicity interval
$J_l$ starting at `phaseEntranceTime`. -/
theorem freqEnergy_interval_deriv_le {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) {l : ℕ}
    {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω (phaseEntranceTime Ψ Ω m K α c γ θ ω) l) :
    let J := orderInterval Ψ Ω m K α θ ω (phaseEntranceTime Ψ Ω m K α c γ θ ω) l
    derivWithin (freqEnergy Ψ Ω m K α c θ ω) J t ≤
      -(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) *
        freqEnergy Ψ Ω m K α c θ ω t := by
  intro J
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc2 : 2 < c := hH2.two_lt_c
  have hc1 : 1 ≤ c := by linarith
  have hc_pos : 0 < c := hH2.c_pos
  have hγ_pos : 0 < γ := hH2.gamma_pos
  have hγ_pi : γ < Real.pi := hH2.gamma_lt_pi
  have hD_pos : 0 < D_inf := hH2.d_inf_pos
  have hη_pos : 0 < combRatio c := hH2.combRatio_pos
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hc_pos
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_pi
  have hsinγ_lt : Real.sin γ < γ := Real.sin_lt hγ_pos
  let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
  have ht_star_nn : 0 ≤ t_star := phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω
  have ht_ge : t_star ≤ t := orderInterval_subset_Ici Ψ Ω m K α θ ω t_star l ht
  have hF_bound :=
    (phaseEntrance_bounds_of_ge_phaseEntranceTime hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht_ge).2.2
  have hdE := (hasDerivWithinAt_freqEnergy_on_orderInterval c hsol ht_star_nn ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht)
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ,
    κ₂ = combRatio c * minEdgeWeight Ψ / (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c) :=
    ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c) :=
    ⟨_, rfl⟩
  obtain ⟨dF, hdF⟩ : ∃ dF : ℝ, dF = derivWithin (freqConvDiam c ω) J t := ⟨_, rfl⟩
  obtain ⟨d2F, hd2F⟩ : ∃ d2F : ℝ, d2F = derivWithin (derivWithin (freqConvDiam c ω) J) J t :=
    ⟨_, rfl⟩
  obtain ⟨dA, hdA⟩ : ∃ dA : ℝ, dA = derivWithin (accelConvDiam Ψ Ω m K α c θ ω) J t := ⟨_, rfl⟩
  obtain ⟨dB, hdB⟩ : ∃ dB : ℝ, dB = derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) J t := ⟨_, rfl⟩
  have hκ₂_pos : 0 < κ₂ := by rw [hκ₂]; positivity
  -- Interval differential bounds at t
  have hF_odi := freqConvDiam_second_order_odi hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht
  have hA_odi := accelConvDiam_first_order_odi_at hG hm hK hc2 hsol ht_star_nn ht
  have hB_odi := jerkConvDiam_first_order_odi hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht
  have hF_abs := abs_secondDerivWithin_freqConvDiam_le_jerkConvDiam hsol ht_star_nn hc1 ht
  change m * derivWithin (derivWithin (freqConvDiam c ω) J) J t +
    derivWithin (freqConvDiam c ω) J t ≤ _ at hF_odi
  change m * derivWithin (accelConvDiam Ψ Ω m K α c θ ω) J t + _ ≤ _ at hA_odi
  change m * derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) J t + _ ≤ _ at hB_odi
  change |derivWithin (derivWithin (freqConvDiam c ω) J) J t| ≤ _ at hF_abs
  rw [← hd2F, ← hdF] at hF_odi
  rw [← hd2F] at hF_abs
  rw [← hdA] at hA_odi
  rw [← hdB] at hB_odi
  have hF_odi' : m * d2F + dF ≤ -4 * (Λ * freqConvDiam c ω t) :=
    hF_odi.trans_eq (by rw [hΛ]; field_simp [hN_pos.ne', hS_pos.ne']; ring)
  have hF_neg : -(m * d2F) ≤ m * jerkConvDiam Ψ Ω m K α c θ ω t := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le.mp (neg_le_of_abs_le hF_abs)) hm.le
    exact (show -(m * d2F) = m * (-d2F) by ring).trans_le h1
  have hA_exp : (κ₂ * m) * dA + κ₂ * accelConvDiam Ψ Ω m K α c θ ω t ≤
      2 * (Λ * freqConvDiam c ω t) := by
    have hmul := mul_le_mul_of_nonneg_left hA_odi hκ₂_pos.le
    have hlhs : (κ₂ * m) * dA + κ₂ * accelConvDiam Ψ Ω m K α c θ ω t =
        κ₂ * (m * dA + accelConvDiam Ψ Ω m K α c θ ω t) := by ring
    have hrhs : κ₂ * (2 * K * maxEdgeWeight Ψ * (combRatio c)⁻¹ * freqConvDiam c ω t) =
        2 * (Λ * freqConvDiam c ω t) := by
      rw [hκ₂, hΛ]
      field_simp [hN_pos.ne', hψu_pos.ne', hS_pos.ne', hη_pos.ne']
    exact hlhs.trans_le (hmul.trans_eq hrhs)
  have hB_exp : 2 * m ^ 2 * dB + 2 * (m * jerkConvDiam Ψ Ω m K α c θ ω t) ≤
      (4 * m * K * maxEdgeWeight Ψ / combRatio c) * accelConvDiam Ψ Ω m K α c θ ω t +
        (4 * m * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2) *
          freqConvDiam c ω t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hB_odi (show 0 ≤ 2 * m by positivity)
    exact (show 2 * m ^ 2 * dB + 2 * (m * jerkConvDiam Ψ Ω m K α c θ ω t) =
        2 * m * (m * dB + jerkConvDiam Ψ Ω m K α c θ ω t) by ring).trans_le
      (hmul.trans_eq (by ring))
  -- Parameter smallness and coupling largeness from (H3)
  have hH3_all := couplingInertiaBound_iff.mp hH3
  have hmK_1 : m * K < combRatio c ^ 2 * minEdgeWeight Ψ * Real.sin γ /
      (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c * γ) :=
    (lt_min_iff.mp hH3_all.1).1
  have hmK_2 : m * K < (N : ℝ) * geomWeightSum N c / (2 * minEdgeWeight Ψ) :=
    (lt_min_iff.mp hH3_all.1).2
  have hK_5 := hH3_all.2.2
  -- Fact 1: Nonlinear F(t)^2 term is absorbed by Λ * F(t)
  have hF_quad_coeff :
      (4 * m * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2) *
        freqConvDiam c ω t ≤ Λ := by
    have hc_pos_fac : 0 ≤ 4 * m * K * maxEdgeWeight Ψ *
        (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2 := by positivity
    have hprod := mul_le_mul_of_nonneg_left hF_bound hc_pos_fac
    have hcancel : (4 * m * K * maxEdgeWeight Ψ *
          (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2) *
        (8 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) ^ 2 * maxEdgeWeight Ψ * geomWeightSum N c ^ 2 * γ ^ 2 /
          (m * K * combRatio c * minEdgeWeight Ψ ^ 2 * Real.cos α * Real.sin γ ^ 2)) =
        32 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (D_inf * Real.cos α + Real.sin α) * (N : ℝ) ^ 2 * maxEdgeWeight Ψ ^ 2 *
          geomWeightSum N c ^ 2 * γ ^ 2 /
          (combRatio c ^ 3 * minEdgeWeight Ψ ^ 2 * Real.cos α * Real.sin γ ^ 2) := by
      field_simp [hm.ne', hK.ne', hη_pos.ne', hψl_pos.ne', hcosα_pos.ne', hsinγ_pos.ne']
      ring
    have hlt_Λ : 32 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (D_inf * Real.cos α + Real.sin α) * (N : ℝ) ^ 2 * maxEdgeWeight Ψ ^ 2 *
          geomWeightSum N c ^ 2 * γ ^ 2 /
          (combRatio c ^ 3 * minEdgeWeight Ψ ^ 2 * Real.cos α * Real.sin γ ^ 2) < Λ := by
      have hmulK := mul_lt_mul_of_pos_right hK_5
        (show 0 < minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c) by positivity)
      have hlhs : 64 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
            (D_inf * Real.cos α + Real.sin α) * (N : ℝ) ^ 3 * maxEdgeWeight Ψ ^ 2 *
            geomWeightSum N c ^ 3 * γ ^ 2 /
            (combRatio c ^ 3 * minEdgeWeight Ψ ^ 3 * Real.cos α * Real.sin γ ^ 2) *
            (minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) =
          32 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
            (D_inf * Real.cos α + Real.sin α) * (N : ℝ) ^ 2 * maxEdgeWeight Ψ ^ 2 *
            geomWeightSum N c ^ 2 * γ ^ 2 /
            (combRatio c ^ 3 * minEdgeWeight Ψ ^ 2 * Real.cos α * Real.sin γ ^ 2) := by
        field_simp [hη_pos.ne', hψl_pos.ne', hcosα_pos.ne', hsinγ_pos.ne', hN_pos.ne', hS_pos.ne']
        ring
      have hrhs : K * (minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) = Λ := by
        rw [hΛ, mul_div_assoc]
      linarith
    exact (hprod.trans_eq hcancel).trans hlt_Λ.le
  have hF_nn : 0 ≤ freqConvDiam c ω t := by
    rw [freqConvDiam_def]; exact convexCombDiam_nonneg hc1 (ω t)
  have hA_nn : 0 ≤ accelConvDiam Ψ Ω m K α c θ ω t := by
    rw [accelConvDiam_def]; exact convexCombDiam_nonneg hc1 _
  have hB_nn : 0 ≤ jerkConvDiam Ψ Ω m K α c θ ω t := by
    rw [jerkConvDiam_def]; exact convexCombDiam_nonneg hc1 _
  have hF_quad_le :
      (4 * m * K * maxEdgeWeight Ψ * (D_inf * Real.cos α + Real.sin α) / combRatio c ^ 2) *
        freqConvDiam c ω t ^ 2 ≤ Λ * freqConvDiam c ω t := by
    have hmul := mul_le_mul_of_nonneg_right hF_quad_coeff hF_nn
    exact (show _ * freqConvDiam c ω t ^ 2 = (_ * freqConvDiam c ω t) * freqConvDiam c ω t by
      ring).trans_le hmul
  -- Fact 2: 4 * m * K * ψ_u / η ≤ κ₂ / 2
  have hA_dissip : 4 * m * K * maxEdgeWeight Ψ / combRatio c ≤ κ₂ / 2 := by
    have hsin_div_le : Real.sin γ / γ ≤ 1 := (div_le_one hγ_pos).mpr hsinγ_lt.le
    have hmK_1' : m * K ≤ combRatio c ^ 2 * minEdgeWeight Ψ /
        (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c) := by
      have hrew : combRatio c ^ 2 * minEdgeWeight Ψ * Real.sin γ /
          (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c * γ) =
          (combRatio c ^ 2 * minEdgeWeight Ψ /
            (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c)) * (Real.sin γ / γ) := by
        field_simp [hN_pos.ne', hψu_pos.ne', hS_pos.ne', hγ_pos.ne']
      exact hmK_1.le.trans (hrew.trans_le (mul_le_of_le_one_right (by positivity) hsin_div_le))
    have hmul := mul_le_mul_of_nonneg_left hmK_1'
      (show 0 ≤ 4 * maxEdgeWeight Ψ / combRatio c by positivity)
    have hlhs : 4 * maxEdgeWeight Ψ / combRatio c * (m * K) =
        4 * m * K * maxEdgeWeight Ψ / combRatio c := by ring
    have hrhs : 4 * maxEdgeWeight Ψ / combRatio c *
        (combRatio c ^ 2 * minEdgeWeight Ψ /
          (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c)) = κ₂ / 2 := by
      rw [hκ₂]
      field_simp [hη_pos.ne', hN_pos.ne', hψu_pos.ne', hS_pos.ne']
      ring
    linarith
  -- Fact 3: 2 * m * Λ ≤ 1
  have h2mΛ_le_one : 2 * m * Λ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hmK_2
    have hid : 2 * m * Λ = (m * K * minEdgeWeight Ψ) / ((N : ℝ) * geomWeightSum N c) := by
      rw [hΛ]; field_simp [hN_pos.ne', hS_pos.ne']
    rw [hid, div_le_one (by positivity)]
    linarith [mul_pos (mul_pos hm hK) hψl_pos]
  have hA_term_le : Λ * (κ₂ * m * accelConvDiam Ψ Ω m K α c θ ω t) ≤
      κ₂ * accelConvDiam Ψ Ω m K α c θ ω t -
        (4 * m * K * maxEdgeWeight Ψ / combRatio c) * accelConvDiam Ψ Ω m K α c θ ω t := by
    have h1 := mul_le_mul_of_nonneg_left h2mΛ_le_one (show 0 ≤ κ₂ / 2 by positivity)
    have hcoef : Λ * (κ₂ * m) ≤ κ₂ / 2 :=
      (show Λ * (κ₂ * m) = κ₂ / 2 * (2 * m * Λ) by ring).trans_le (by simpa using h1)
    have hcoef2 : κ₂ / 2 ≤ κ₂ - 4 * m * K * maxEdgeWeight Ψ / combRatio c := by linarith
    exact (show Λ * (κ₂ * m * accelConvDiam Ψ Ω m K α c θ ω t) =
        (Λ * (κ₂ * m)) * accelConvDiam Ψ Ω m K α c θ ω t by ring).trans_le
      ((mul_le_mul_of_nonneg_right (hcoef.trans hcoef2) hA_nn).trans_eq (by ring))
  have hB_term_le : Λ * (2 * m ^ 2 * jerkConvDiam Ψ Ω m K α c θ ω t) ≤
      m * jerkConvDiam Ψ Ω m K α c θ ω t := by
    have h1 := mul_le_mul_of_nonneg_left h2mΛ_le_one hm.le
    have hcoef : Λ * (2 * m ^ 2) ≤ m :=
      (show Λ * (2 * m ^ 2) = m * (2 * m * Λ) by ring).trans_le (by simpa using h1)
    exact (show Λ * (2 * m ^ 2 * jerkConvDiam Ψ Ω m K α c θ ω t) =
        (Λ * (2 * m ^ 2)) * jerkConvDiam Ψ Ω m K α c θ ω t by ring).trans_le
      (mul_le_mul_of_nonneg_right hcoef hB_nn)
  rw [hdE, freqEnergy_def, ← hdF, ← hdA, ← hdB, ← hκ₂, ← hΛ]
  linarith

/-- Right-hand derivative dissipation bound for $\mathcal{E}_2(t)$ at every time
$t \ge \mathrm{phaseEntranceTime}$. -/
theorem freqEnergy_right_deriv_le {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : phaseEntranceTime Ψ Ω m K α c γ θ ω ≤ t) :
    ∃ E₂' : ℝ,
      HasDerivWithinAt (freqEnergy Ψ Ω m K α c θ ω) E₂' (Set.Ici t) t ∧
        E₂' ≤ -(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) *
          freqEnergy Ψ Ω m K α c θ ω t := by
  let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
  have ht_star_nn : 0 ≤ t_star := phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω
  have hmem : t ∈ ⋃ l : ℕ, orderInterval Ψ Ω m K α θ ω t_star l := by
    rw [iUnion_orderInterval]; exact ht
  obtain ⟨l, htl⟩ := Set.mem_iUnion.mp hmem
  have hdI := hasDerivWithinAt_freqEnergy_on_orderInterval c hsol ht_star_nn htl
  have hright := (hasDerivWithinAt_Ici_of_orderInterval htl hdI).1
  have hd_eq : derivWithin (freqEnergy Ψ Ω m K α c θ ω)
      (orderInterval Ψ Ω m K α θ ω t_star l) t = _ :=
    hdI.derivWithin (uniqueDiffWithinAt_orderInterval htl)
  refine ⟨_, hright, ?_⟩
  rw [← hd_eq]
  exact freqEnergy_interval_deriv_le hG hm hK hα₀ hα hsol hH1 hH2 hH3 htl

/-- Almost-everywhere dissipative differential inequality for the hypocoercive frequency energy
$\mathcal{E}_2(t)$ after `phaseEntranceTime` (first part of Lemma 4.4). -/
theorem freqEnergy_ae_deriv_le {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    ∀ᵐ t ∂MeasureTheory.volume,
      phaseEntranceTime Ψ Ω m K α c γ θ ω ≤ t →
        DifferentiableAt ℝ (freqEnergy Ψ Ω m K α c θ ω) t ∧
          deriv (freqEnergy Ψ Ω m K α c θ ω) t ≤
            -(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) *
              freqEnergy Ψ Ω m K α c θ ω t := by
  let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
  have ht_star_nn : 0 ≤ t_star := phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω
  filter_upwards [ae_mem_interior_orderInterval Ψ Ω m K α θ ω t_star] with t hint ht_ge
  obtain ⟨l, htl⟩ := hint ht_ge
  have hdiff : DifferentiableAt ℝ (freqEnergy Ψ Ω m K α c θ ω) t :=
    differentiableAt_freqEnergy_of_mem_Ioo c hsol ht_star_nn htl
  obtain ⟨E₂', hright, hbound⟩ :=
    freqEnergy_right_deriv_le hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht_ge
  have hderiv_eq : deriv (freqEnergy Ψ Ω m K α c θ ω) t = E₂' := by
    have hu := uniqueDiffOn_Ici t t le_rfl
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hright.derivWithin hu)
  exact ⟨hdiff, hderiv_eq ▸ hbound⟩

/-- Exponential Grönwall decay of $\mathcal{E}_2(t)$ for all $t \ge \mathrm{phaseEntranceTime}$. -/
theorem freqEnergy_le_mul_exp {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : phaseEntranceTime Ψ Ω m K α c γ θ ω ≤ t) :
    let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
    freqEnergy Ψ Ω m K α c θ ω t ≤
      freqEnergy Ψ Ω m K α c θ ω t_star *
        Real.exp (-(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) * (t - t_star)) := by
  intro t_star
  have ht_star_nn : 0 ≤ t_star := phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω
  have hcont : ContinuousOn (freqEnergy Ψ Ω m K α c θ ω) (Set.Ici t_star) :=
    (continuousOn_freqEnergy hH2.c_pos hsol).mono (Set.Ici_subset_Ici.mpr ht_star_nn)
  exact le_mul_exp_of_right_deriv_neg_mul_Ici hcont
    (fun s hs ↦ freqEnergy_right_deriv_le hG hm hK hα₀ hα hsol hH1 hH2 hH3 hs) t ht

/-- Explicit exponential decay estimate for the frequency diameter $D_\omega(t)$ after
`phaseEntranceTime` (second part of Lemma 4.4):
$D_\omega(t) \le \frac{\mathcal{E}_2(t_*)}{\eta}
\exp\left(-\frac{K \psi_l}{2 N \sum_{n=0}^{N-1} c^n} (t - t_*)\right)$. -/
theorem oscDiameter_omega_le_exp_of_ge_phaseEntranceTime {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : phaseEntranceTime Ψ Ω m K α c γ θ ω ≤ t) :
    let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
    oscDiameter (ω t) ≤
      (freqEnergy Ψ Ω m K α c θ ω t_star / combRatio c) *
        Real.exp (-(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) * (t - t_star)) := by
  intro t_star
  have : NeZero N := hG.neZero
  have hc1 : 1 ≤ c := by linarith [hH2.two_lt_c]
  have hη_pos : 0 < combRatio c := hH2.combRatio_pos
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hH2.c_pos
  have hA_nn : 0 ≤ accelConvDiam Ψ Ω m K α c θ ω t := by
    rw [accelConvDiam_def]; exact convexCombDiam_nonneg hc1 _
  have hB_nn : 0 ≤ jerkConvDiam Ψ Ω m K α c θ ω t := by
    rw [jerkConvDiam_def]; exact convexCombDiam_nonneg hc1 _
  have hF_le_E : freqConvDiam c ω t ≤ freqEnergy Ψ Ω m K α c θ ω t := by
    rw [freqEnergy_def]
    have h1 : 0 ≤ (combRatio c * minEdgeWeight Ψ /
        (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c)) * m *
        accelConvDiam Ψ Ω m K α c θ ω t := by positivity
    have h2 : 0 ≤ 2 * m ^ 2 * jerkConvDiam Ψ Ω m K α c θ ω t := by positivity
    linarith
  have hD_le_F : oscDiameter (ω t) ≤ freqConvDiam c ω t / combRatio c :=
    (le_div_iff₀' hη_pos).mpr (freqConvDiam_bounds hH2.c_pos ω t).1
  have hE_exp := freqEnergy_le_mul_exp hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht
  exact hD_le_F.trans (((div_le_div_of_nonneg_right (hF_le_E.trans hE_exp) hη_pos.le)).trans_eq
    (div_mul_eq_mul_div _ _ _).symm)

/-- Combined statement of Lemma 4.4: almost-everywhere exponential dissipation of
$\mathcal{E}_2(t)$ and explicit exponential decay of $D_\omega(t)$ for all
$t \ge \mathrm{phaseEntranceTime}$. -/
theorem freqEnergy_ae_deriv_and_oscDiameter_omega_le_exp {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
    (∀ᵐ t ∂MeasureTheory.volume, t_star ≤ t →
      DifferentiableAt ℝ (freqEnergy Ψ Ω m K α c θ ω) t ∧
        deriv (freqEnergy Ψ Ω m K α c θ ω) t ≤
          -(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) *
            freqEnergy Ψ Ω m K α c θ ω t) ∧
    (∀ t ≥ t_star, oscDiameter (ω t) ≤
      (freqEnergy Ψ Ω m K α c θ ω t_star / combRatio c) *
        Real.exp (-(K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)) * (t - t_star))) :=
  ⟨freqEnergy_ae_deriv_le hG hm hK hα₀ hα hsol hH1 hH2 hH3,
    fun _ ht ↦ oscDiameter_omega_le_exp_of_ge_phaseEntranceTime hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht⟩

end FreqEnergyDecay

/-! ### 4. Main exponential frequency synchronization theorem and intended-domain non-vacuity -/

section MainTheorem

/-- Main theorem: under network symmetry and connectivity and Assumptions
$(\mathcal{H}1)$–$(\mathcal{H}3)$, there exist an entrance time $t_* \ge 0$ and positive constants
$C > 0$ and $\Lambda > 0$ such that $D_\omega(t) \le C e^{-\Lambda (t - t_*)}$ for all $t \ge t_*$.
-/
theorem exponential_freq_synchronization {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    ∃ t_star ≥ 0, ∃ C > 0, ∃ Λ > 0, ∀ t ≥ t_star,
      oscDiameter (ω t) ≤ C * Real.exp (-Λ * (t - t_star)) := by
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hH2.c_pos
  let t_star := phaseEntranceTime Ψ Ω m K α c γ θ ω
  let C : ℝ := max (freqEnergy Ψ Ω m K α c θ ω t_star / combRatio c) 1
  let Λ : ℝ := K * minEdgeWeight Ψ / (2 * (N : ℝ) * geomWeightSum N c)
  refine ⟨t_star, phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω, C,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), Λ, by dsimp [Λ]; positivity, fun t ht ↦ ?_⟩
  have hdecay := oscDiameter_omega_le_exp_of_ge_phaseEntranceTime hG hm hK hα₀ hα hsol hH1 hH2 hH3
    ht
  exact hdecay.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Under the hypotheses of `exponential_freq_synchronization`, the inertial Kuramoto system
exhibits asymptotic complete frequency synchronization (`IsAsymptoticFreqSync ω`). -/
theorem isAsymptoticFreqSync_of_assumptions {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    IsAsymptoticFreqSync ω := by
  have : NeZero N := hG.neZero
  obtain ⟨t_star, _, C, _, Λ, hΛ, hbound⟩ :=
    exponential_freq_synchronization hG hm hK hα₀ hα hsol hH1 hH2 hH3
  rw [isAsymptoticFreqSync_iff_tendsto_oscDiameter]
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -Λ * (t - t_star)) Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atTop_atBot.mpr fun b ↦ ⟨t_star + (-b) / Λ, fun t ht ↦ ?_⟩
    have hsub : (-b) / Λ ≤ t - t_star := le_sub_iff_add_le'.mpr ht
    have hmul : -b ≤ (t - t_star) * Λ := (div_le_iff₀ hΛ).mp hsub
    linarith
  have hexp : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-Λ * (t - t_star)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  exact squeeze_zero' (Filter.Eventually.of_forall fun t ↦ oscDiameter_nonneg (ω t))
    (Filter.eventually_atTop.mpr ⟨t_star, hbound⟩) hexp

/-- Concrete intended-domain joint non-vacuity witness on the locally coupled $3$-vertex path
network `pathThreeMatrix` ($0 - 1 - 2$, non-all-to-all): there exist non-identical natural
frequencies $\Omega$, non-synchronized initial phases $\theta_0$, initial velocities $\omega_0$,
positive system parameters, and a global solution $(\theta, \omega)$ simultaneously satisfying all
hypotheses of `exponential_freq_synchronization` and exhibiting exponential frequency
synchronization. -/
theorem exists_pathThreeMatrix_exponential_sync_solution :
    ∃ (Ω : Fin 3 → ℝ) (θ ω : ℝ → Fin 3 → ℝ) (m K α β γ D_inf δ c : ℝ),
      pathThreeMatrix 0 2 = 0 ∧ Ω 0 ≠ Ω 2 ∧ θ 0 0 ≠ θ 0 2 ∧
      IsSymmetricConnectedGraph pathThreeMatrix ∧
      0 < m ∧ 0 < K ∧ 0 < α ∧ α < Real.pi / 2 ∧
      IsInertialKuramotoSol pathThreeMatrix Ω m K α θ ω ∧
      InitialConfigBound pathThreeMatrix Ω (θ 0) (ω 0) m K α β ∧
      ConvexCombParamBound α β γ D_inf δ c ∧
      CouplingInertiaBound pathThreeMatrix Ω m K α c γ D_inf ∧
      IsAsymptoticFreqSync ω ∧
      ∃ t_star ≥ 0, ∃ C > 0, ∃ Λ > 0, ∀ t ≥ t_star,
        oscDiameter (ω t) ≤ C * Real.exp (-Λ * (t - t_star)) := by
  obtain ⟨Ω, θ₀, ω₀, m, K, α, β, γ, D_inf, δ, c, hΩ, hθ₀, hm, hK, hα₀, hα, hH1, hH2, hH3⟩ :=
    exists_params_pathThreeMatrix
  obtain ⟨θ, ω, hinit, _, hsol⟩ := exists_global_inertialKuramotoSol pathThreeMatrix Ω m K α θ₀ ω₀
  have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hinit
  have hω0 : ω 0 = ω₀ := congrArg Prod.snd hinit
  have hH1' : InitialConfigBound pathThreeMatrix Ω (θ 0) (ω 0) m K α β := hθ0 ▸ hω0 ▸ hH1
  refine ⟨Ω, θ, ω, m, K, α, β, γ, D_inf, δ, c, pathThreeMatrix_zero_two_eq_zero, hΩ,
    hθ0 ▸ hθ₀, isSymmetricConnectedGraph_pathThreeMatrix, hm, hK, hα₀, hα, hsol, hH1', hH2, hH3,
    isAsymptoticFreqSync_of_assumptions isSymmetricConnectedGraph_pathThreeMatrix hm hK hα₀ hα
      hsol hH1' hH2 hH3,
    exponential_freq_synchronization isSymmetricConnectedGraph_pathThreeMatrix hm hK hα₀ hα
      hsol hH1' hH2 hH3⟩

end MainTheorem

end Papers.arxiv_2404_18488
