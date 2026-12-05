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

public import Papers.arxiv_2404_18488.GraphSubadditivity
public import Papers.arxiv_2404_18488.OrderPartition

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Hypocoercive Phase-Energy Dissipation and Finite-Time Quarter-Circle Entrance

Interval differential inequalities for the sorted convex-combination diameters $Q(t)$, $A(t)$, and
$F(t)$, global bootstrap confinement of the phase diameter inside $(0, \gamma)$ via the
hypocoercive phase energy $\mathcal{E}_1(t)$, almost-everywhere dissipative Grönwall dynamics of
$\mathcal{E}_1(t)$, and finite-time entrance into a quarter-circle arc of diameter strictly below
$D^\infty < \pi/2$ with uniform frequency-diameter control.

## Main declarations

- **Concavity and monotonicity of $\sin x / x$**: `antitoneOn_sin_div_Ioc`,
  `sin_gamma_div_gamma_mul_le_sin`.
- **Interval differential inequalities for $Q$, $A$, and $F$**: `phaseConvDiam_second_order_odi`,
  `accelConvDiam_first_order_odi_at`, `accelConvDiam_first_order_odi`,
  `freqConvDiam_first_order_odi`.
- **Global half-circle bootstrap and $\mathcal{E}_1$ Grönwall dynamics**: `phaseEnergy_lt_beta`,
  `oscDiameter_theta_lt_gamma`, `phaseEnergy_right_deriv_le`, `phaseEnergy_ae_deriv_le`.
- **Finite-time quarter-circle entrance**: `phaseEntranceTime`, `phaseEntranceTime_nonneg`,
  `phaseEntrance_bounds_of_ge_phaseEntranceTime`, `exists_pos_time_phase_and_freq_bounds`.

## Source correspondence

Section 3 of `arXiv:2404.18488v1`:
- Lemma 3.2 (`\label{s_Q_dynamic}`, Eqs. `\label{H-1}`–`\label{H-3}`):
  `antitoneOn_sin_div_Ioc`, `sin_gamma_div_gamma_mul_le_sin`, `phaseConvDiam_second_order_odi`.
- Lemma 3.3 (`\label{f_A_dynamic}`, Eqs. `\label{K-1}`–`\label{K-3}`):
  `accelConvDiam_first_order_odi_at`, `accelConvDiam_first_order_odi`.
- Lemma 3.4 (`\label{f_F_dynamic}`, Eqs. `\label{J-1}`–`\label{J-3}`):
  `freqConvDiam_first_order_odi`.
- Lemma 3.5 (`\label{phs_sum_dynamics}`, Eqs. `\label{phs_sum_eq}`, `\label{E-2}`–`\label{M-3}`):
  `phaseEnergy_lt_beta`, `oscDiameter_theta_lt_gamma`, `phaseEnergy_right_deriv_le`,
  `phaseEnergy_ae_deriv_le`.
- Lemma 3.6 (`\label{small}`, Eqs. `\label{phs_bound}`–`\label{M-8}`):
  `phaseEntranceTime`, `phaseEntranceTime_nonneg`, `phaseEntrance_bounds_of_ge_phaseEntranceTime`,
  `exists_pos_time_phase_and_freq_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18488

/-! ### 1. Concavity lower bound for `Real.sin` and monotonicity of `sin x / x` on `(0, π]` -/

section SinConcavity

/-- The secant slope `x ↦ Real.sin x / x` is nonincreasing on `(0, π]`. -/
theorem antitoneOn_sin_div_Ioc : AntitoneOn (fun x ↦ Real.sin x / x) (Set.Ioc 0 Real.pi) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx.1
  have hy_pos : 0 < y := hy.1
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hy_pos.le, hy.2⟩ (sub_nonneg.mpr ((div_le_one hy_pos).mpr hxy))
    (div_nonneg hx_pos.le hy_pos.le) (sub_add_cancel 1 (x / y))
  simp only [Real.sin_zero, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hy_pos.ne'] at hconc
  rw [div_le_div_iff₀ hy_pos hx_pos]
  have hmul := mul_le_mul_of_nonneg_right hconc hy_pos.le
  have hcancel : x / y * Real.sin y * y = Real.sin y * x := by
    rw [mul_right_comm, div_mul_cancel₀ x hy_pos.ne', mul_comm]
  linarith

/-- Concavity lower bound for `Real.sin` on `[0, γ]` when `0 < γ < π`:
`(sin γ / γ) * x ≤ sin x`. -/
theorem sin_gamma_div_gamma_mul_le_sin {x γ : ℝ} (hx₀ : 0 ≤ x) (hxγ : x ≤ γ)
    (hγ₀ : 0 < γ) (hγπ : γ < Real.pi) :
    (Real.sin γ / γ) * x ≤ Real.sin x := by
  rcases hx₀.eq_or_lt with rfl | hx_pos
  · simp
  · exact (le_div_iff₀ hx_pos).mp
      (antitoneOn_sin_div_Ioc ⟨hx_pos, hxγ.trans hγπ.le⟩ ⟨hγ₀, hγπ.le⟩ hxγ)

end SinConcavity

/-! ### 2. Interval differential inequalities for $Q(t)$, $A(t)$, and $F(t)$ -/

section IntervalODIs

private lemma one_le_pow_sub_pow_of_lt {c : ℝ} {a b : ℕ} (hab : a < b) (hc : 2 < c) :
    1 ≤ c ^ b - c ^ a := by
  have hc1 : 1 ≤ c := by linarith
  have hsucc : c ^ (a + 1) ≤ c ^ b := pow_le_pow_right₀ hc1 hab
  have ha : 1 ≤ c ^ a := one_le_pow₀ hc1
  have hexp : c ^ (a + 1) - c ^ a = c ^ a * (c - 1) := by rw [pow_succ]; ring
  nlinarith

private lemma sum_mul_skewSymm_eq_filter_lt {N : ℕ} (w : Fin N → ℝ) (M : Fin N → Fin N → ℝ)
    (hskew : ∀ i j : Fin N, M j i = -M i j) :
    ∑ i : Fin N, w i * ∑ j : Fin N, M i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (w i - w j) * M i j := by
  have hdiag : ∀ i : Fin N, M i i = 0 := fun i ↦ by linarith [hskew i i]
  have hsplit : ∑ i : Fin N, w i * ∑ j : Fin N, M i j =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), w i * M i j) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), w i * M i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, hlt.not_gt]
    · simp [hdiag j]
    · simp [hgt, hgt.not_gt]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), w i * M i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), (-w j * M i j) := by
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

private lemma sum_mul_skewSymm_eq_filter_gt {N : ℕ} (w : Fin N → ℝ) (M : Fin N → Fin N → ℝ)
    (hskew : ∀ i j : Fin N, M j i = -M i j) :
    ∑ i : Fin N, w i * ∑ j : Fin N, M i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), (w i - w j) * M i j := by
  have hlt := sum_mul_skewSymm_eq_filter_lt w M hskew
  rw [hlt]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [hskew i j]; ring
  · rfl

private lemma weighted_diff_le_sub_of_bounds {N : ℕ} [NeZero N] {c L U : ℝ} (hc : 0 < c)
    {g : Fin N → ℝ} (hlo : ∀ i : Fin N, L ≤ g i) (hhi : ∀ i : Fin N, g i ≤ U) :
    (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g i ≤ U - L := by
  have hS : 0 < geomWeightSum N c := geomWeightSum_pos hc
  have hup : ∑ i : Fin N, c ^ (i : ℕ) * g i ≤ geomWeightSum N c * U :=
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hhi i) (pow_nonneg hc.le (i : ℕ))).trans_eq
      (by rw [← Finset.sum_mul, sum_fin_pow_eq_geomWeightSum])
  have hlow : geomWeightSum N c * L ≤ ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * g i :=
    (show geomWeightSum N c * L = ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * L by
      rw [← Finset.sum_mul, sum_fin_rev_pow_eq_geomWeightSum]).trans_le
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hlo i) (pow_nonneg hc.le (N - 1 - (i : ℕ))))
  have hsplit : ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g i =
      (∑ i : Fin N, c ^ (i : ℕ) * g i) - ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * g i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  rw [inv_mul_le_iff₀ hS, hsplit, mul_sub]
  exact sub_le_sub hup hlow

private lemma phaseConvDiam_second_order_odi_of_lt_gamma {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {l : ℕ}
    {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) (hDt : oscDiameter (θ t) < γ) :
    m * derivWithin (derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l))
        (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l) t ≤
      oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α -
        (2 * K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
          ((N : ℝ) * geomWeightSum N c * γ)) * phaseConvDiam c θ t := by
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc2 : 2 < c := hH2.two_lt_c
  have hc_pos : 0 < c := hH2.c_pos
  have hγ_pos : 0 < γ := hH2.gamma_pos
  have hγ_pi : γ < Real.pi := hH2.gamma_lt_pi
  have hDt_pi : oscDiameter (θ t) < Real.pi := hDt.trans hγ_pi
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hc_pos
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  obtain ⟨σ_θ, _, _, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  have hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (θ s ∘ σ_θ) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).1
  have hmono : Monotone (θ t ∘ σ_θ) := hσ t ht
  rw [mul_secondDerivWithin_add_derivWithin_phaseConvDiam_eq c hm.ne' hsol ht₀ hσ ht]
  let M : Fin N → Fin N → ℝ :=
    fun i j ↦ Ψ (σ_θ i) (σ_θ j) * Real.sin (θ t (σ_θ j) - θ t (σ_θ i))
  have hskew : ∀ i j : Fin N, M j i = -M i j := fun i j ↦ by
    dsimp [M]
    rw [hG.isSymm.apply (σ_θ j) (σ_θ i), ← neg_sub (θ t (σ_θ j)) (θ t (σ_θ i)), Real.sin_neg]
    ring
  have hsin_lt_nonpos : ∀ i j : Fin N, j < i → Real.sin (θ t (σ_θ j) - θ t (σ_θ i)) ≤ 0 :=
    fun i j hji ↦ by
      have hnn : 0 ≤ θ t (σ_θ i) - θ t (σ_θ j) := sub_nonneg.mpr (hmono hji.le)
      have hle : θ t (σ_θ i) - θ t (σ_θ j) ≤ Real.pi :=
        (sub_le_oscDiameter (θ t) (σ_θ i) (σ_θ j)).trans hDt_pi.le
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hnn hle
      rw [← neg_sub (θ t (σ_θ i)) (θ t (σ_θ j)), Real.sin_neg]
      linarith
  have hsin_gt_nonneg : ∀ i j : Fin N, i < j → 0 ≤ Real.sin (θ t (σ_θ j) - θ t (σ_θ i)) :=
    fun i j hij ↦
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hmono hij.le))
        ((sub_le_oscDiameter (θ t) (σ_θ j) (σ_θ i)).trans hDt_pi.le)
  -- Step 1: Upper combination bound
  have hup_sum_sin : ∑ i : Fin N, c ^ (i : ℕ) * ∑ j : Fin N, M i j ≤
      -minEdgeWeight Ψ * Real.sin (oscDiameter (θ t)) := by
    rw [sum_mul_skewSymm_eq_filter_lt (fun i : Fin N ↦ c ^ (i : ℕ)) M hskew]
    have hstep1 : ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (· < i), (c ^ (i : ℕ) - c ^ (j : ℕ)) * M i j ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), M i j := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      have hpow : 1 ≤ c ^ (i : ℕ) - c ^ (j : ℕ) := one_le_pow_sub_pow_of_lt hji hc2
      have hM_nonpos : M i j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hG.nonneg _ _) (hsin_lt_nonpos i j hji)
      nlinarith
    have hstep2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), M i j ≤
        minEdgeWeight Ψ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (σ_θ j, σ_θ i) ∈ posEdgeSet Ψ),
            Real.sin (θ t (σ_θ j) - θ t (σ_θ i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j < i
      · by_cases hedge : (σ_θ j, σ_θ i) ∈ posEdgeSet Ψ
        · simp only [hji, hedge, and_self, ↓reduceIte, M]
          exact mul_le_mul_of_nonpos_right
            (minEdgeWeight_le_of_pos (mem_posEdgeSet_iff.mp hedge)) (hsin_lt_nonpos i j hji)
        · simp only [hji, hedge, and_false, ↓reduceIte, M]
          have h0 : Ψ (σ_θ i) (σ_θ j) = 0 :=
            le_antisymm (not_lt.mp fun hp ↦ hedge (mem_posEdgeSet_iff.mpr hp)) (hG.nonneg _ _)
          simp [h0]
      · simp [hji]
    have hsubadd := sum_sin_sub_perm_le_neg_sin_oscDiameter hG hmono hDt_pi
    exact hstep1.trans (hstep2.trans (by nlinarith [hψl_pos]))
  have hupper : (geomWeightSum N c)⁻¹ * ∑ i : Fin N, c ^ (i : ℕ) *
        (Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
          Real.sin (θ t j - θ t (σ_θ i) + α)) ≤
      oscMax Ω + K * maxEdgeWeight Ψ * Real.sin α -
        (K * minEdgeWeight Ψ * Real.cos α / ((N : ℝ) * geomWeightSum N c)) *
          Real.sin (oscDiameter (θ t)) := by
    have hrow : ∀ i : Fin N,
        Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
            Real.sin (θ t j - θ t (σ_θ i) + α) ≤
          oscMax Ω + K * maxEdgeWeight Ψ * Real.sin α +
            (K * Real.cos α / (N : ℝ)) * ∑ j : Fin N, M i j := fun i ↦ by
      rw [← Equiv.sum_comp σ_θ (fun j ↦ Ψ (σ_θ i) j * Real.sin (θ t j - θ t (σ_θ i) + α))]
      have hsplit_j : ∑ j : Fin N, Ψ (σ_θ i) (σ_θ j) *
            Real.sin (θ t (σ_θ j) - θ t (σ_θ i) + α) ≤
          Real.cos α * (∑ j : Fin N, M i j) + (N : ℝ) * (maxEdgeWeight Ψ * Real.sin α) := by
        have hle_j : ∀ j : Fin N,
            Ψ (σ_θ i) (σ_θ j) * Real.sin (θ t (σ_θ j) - θ t (σ_θ i) + α) ≤
              Real.cos α * M i j + maxEdgeWeight Ψ * Real.sin α := fun j ↦ by
          rw [Real.sin_add]
          have hcos_le : Ψ (σ_θ i) (σ_θ j) *
              (Real.cos (θ t (σ_θ j) - θ t (σ_θ i)) * Real.sin α) ≤
              maxEdgeWeight Ψ * Real.sin α := by
            have h1 : Ψ (σ_θ i) (σ_θ j) * Real.cos (θ t (σ_θ j) - θ t (σ_θ i)) ≤
                maxEdgeWeight Ψ :=
              (mul_le_of_le_one_right (hG.nonneg _ _) (Real.cos_le_one _)).trans
                (le_maxEdgeWeight hG _ _)
            nlinarith [hsinα_pos]
          dsimp [M]
          linarith
        refine (Finset.sum_le_sum fun j _ ↦ hle_j j).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hmulK := mul_le_mul_of_nonneg_left hsplit_j (div_nonneg hK.le hN_pos.le)
      have hsimpK : (K / (N : ℝ)) *
          (Real.cos α * (∑ j : Fin N, M i j) + (N : ℝ) * (maxEdgeWeight Ψ * Real.sin α)) =
          K * maxEdgeWeight Ψ * Real.sin α +
            (K * Real.cos α / (N : ℝ)) * ∑ j : Fin N, M i j := by
        field_simp [hN_pos.ne']
        ring
      linarith [apply_le_oscMax Ω (σ_θ i)]
    have hsum_i : ∑ i : Fin N, c ^ (i : ℕ) *
          (Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
            Real.sin (θ t j - θ t (σ_θ i) + α)) ≤
        geomWeightSum N c * (oscMax Ω + K * maxEdgeWeight Ψ * Real.sin α) +
          (K * Real.cos α / (N : ℝ)) * (-minEdgeWeight Ψ * Real.sin (oscDiameter (θ t))) := by
      refine (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hrow i) (pow_nonneg hc_pos.le (i : ℕ))).trans ?_
      have heq_sum : ∑ i : Fin N, c ^ (i : ℕ) *
            (oscMax Ω + K * maxEdgeWeight Ψ * Real.sin α +
              (K * Real.cos α / (N : ℝ)) * ∑ j : Fin N, M i j) =
          geomWeightSum N c * (oscMax Ω + K * maxEdgeWeight Ψ * Real.sin α) +
            (K * Real.cos α / (N : ℝ)) * ∑ i : Fin N, c ^ (i : ℕ) * ∑ j : Fin N, M i j := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_fin_pow_eq_geomWeightSum,
          mul_left_comm _ (K * Real.cos α / (N : ℝ)), ← Finset.mul_sum]
      rw [heq_sum]
      have hcoef_nn : 0 ≤ K * Real.cos α / (N : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hup_sum_sin hcoef_nn]
    rw [inv_mul_le_iff₀ hS_pos]
    refine hsum_i.trans_eq ?_
    field_simp [hN_pos.ne', hS_pos.ne']
    ring
  -- Step 2: Lower combination bound
  have hlow_sum_sin : minEdgeWeight Ψ * Real.sin (oscDiameter (θ t)) ≤
      ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * ∑ j : Fin N, M i j := by
    rw [sum_mul_skewSymm_eq_filter_gt (fun i : Fin N ↦ c ^ (N - 1 - (i : ℕ))) M hskew]
    have hstep1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), M i j ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          (c ^ (N - 1 - (i : ℕ)) - c ^ (N - 1 - (j : ℕ))) * M i j := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hidx : N - 1 - (j : ℕ) < N - 1 - (i : ℕ) := by
        have := i.isLt; have := j.isLt; change (i : ℕ) < (j : ℕ) at hij; omega
      have hpow : 1 ≤ c ^ (N - 1 - (i : ℕ)) - c ^ (N - 1 - (j : ℕ)) :=
        one_le_pow_sub_pow_of_lt hidx hc2
      have hM_nn : 0 ≤ M i j := mul_nonneg (hG.nonneg _ _) (hsin_gt_nonneg i j hij)
      nlinarith
    have hstep2 : minEdgeWeight Ψ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (σ_θ j, σ_θ i) ∈ posEdgeSet Ψ),
            Real.sin (θ t (σ_θ j) - θ t (σ_θ i)) ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), M i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i < j
      · by_cases hedge : (σ_θ j, σ_θ i) ∈ posEdgeSet Ψ
        · simp only [hij, hedge, and_self, ↓reduceIte, M]
          exact mul_le_mul_of_nonneg_right
            (minEdgeWeight_le_of_pos (mem_posEdgeSet_iff.mp hedge)) (hsin_gt_nonneg i j hij)
        · simp only [hij, hedge, and_false, ↓reduceIte, M]
          have h0 : Ψ (σ_θ i) (σ_θ j) = 0 :=
            le_antisymm (not_lt.mp fun hp ↦ hedge (mem_posEdgeSet_iff.mpr hp)) (hG.nonneg _ _)
          simp [h0]
      · simp [hij]
    have hsubadd := sin_oscDiameter_le_sum_sin_sub_perm hG hmono hDt_pi
    exact (mul_le_mul_of_nonneg_left hsubadd hψl_pos.le).trans (hstep2.trans hstep1)
  have hlower : oscMin Ω - K * maxEdgeWeight Ψ * Real.sin α +
        (K * minEdgeWeight Ψ * Real.cos α / ((N : ℝ) * geomWeightSum N c)) *
          Real.sin (oscDiameter (θ t)) ≤
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) *
        (Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
          Real.sin (θ t j - θ t (σ_θ i) + α)) := by
    have hrow : ∀ i : Fin N,
        oscMin Ω - K * maxEdgeWeight Ψ * Real.sin α +
            (K * Real.cos α / (N : ℝ)) * ∑ j : Fin N, M i j ≤
          Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
            Real.sin (θ t j - θ t (σ_θ i) + α) := fun i ↦ by
      rw [← Equiv.sum_comp σ_θ (fun j ↦ Ψ (σ_θ i) j * Real.sin (θ t j - θ t (σ_θ i) + α))]
      have hsplit_j : Real.cos α * (∑ j : Fin N, M i j) -
            (N : ℝ) * (maxEdgeWeight Ψ * Real.sin α) ≤
          ∑ j : Fin N, Ψ (σ_θ i) (σ_θ j) *
            Real.sin (θ t (σ_θ j) - θ t (σ_θ i) + α) := by
        have hge_j : ∀ j : Fin N,
            Real.cos α * M i j - maxEdgeWeight Ψ * Real.sin α ≤
              Ψ (σ_θ i) (σ_θ j) * Real.sin (θ t (σ_θ j) - θ t (σ_θ i) + α) := fun j ↦ by
          rw [Real.sin_add]
          have hcos_ge : -maxEdgeWeight Ψ ≤
              Ψ (σ_θ i) (σ_θ j) * Real.cos (θ t (σ_θ j) - θ t (σ_θ i)) := by
            have h1 := mul_le_mul_of_nonneg_left
              (Real.neg_one_le_cos (θ t (σ_θ j) - θ t (σ_θ i))) (hG.nonneg (σ_θ i) (σ_θ j))
            linarith [le_maxEdgeWeight hG (σ_θ i) (σ_θ j)]
          dsimp [M]
          nlinarith [hsinα_pos]
        refine (show Real.cos α * (∑ j : Fin N, M i j) - (N : ℝ) * (maxEdgeWeight Ψ * Real.sin α) =
            ∑ j : Fin N, (Real.cos α * M i j - maxEdgeWeight Ψ * Real.sin α) by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]).trans_le (Finset.sum_le_sum fun j _ ↦ hge_j j)
      have hmulK := mul_le_mul_of_nonneg_left hsplit_j (div_nonneg hK.le hN_pos.le)
      have hsimpK : (K / (N : ℝ)) *
          (Real.cos α * (∑ j : Fin N, M i j) - (N : ℝ) * (maxEdgeWeight Ψ * Real.sin α)) =
          -K * maxEdgeWeight Ψ * Real.sin α +
            (K * Real.cos α / (N : ℝ)) * ∑ j : Fin N, M i j := by
        field_simp [hN_pos.ne']
        ring
      linarith [oscMin_le_apply Ω (σ_θ i)]
    have hsum_i : geomWeightSum N c * (oscMin Ω - K * maxEdgeWeight Ψ * Real.sin α) +
          (K * Real.cos α / (N : ℝ)) * (minEdgeWeight Ψ * Real.sin (oscDiameter (θ t))) ≤
        ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) *
          (Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
            Real.sin (θ t j - θ t (σ_θ i) + α)) := by
      refine (le_trans ?_ (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hrow i) (pow_nonneg hc_pos.le (N - 1 - (i : ℕ)))))
      have heq_sum : ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) *
            (oscMin Ω - K * maxEdgeWeight Ψ * Real.sin α +
              (K * Real.cos α / (N : ℝ)) * ∑ j : Fin N, M i j) =
          geomWeightSum N c * (oscMin Ω - K * maxEdgeWeight Ψ * Real.sin α) +
            (K * Real.cos α / (N : ℝ)) *
              ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) * ∑ j : Fin N, M i j := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_fin_rev_pow_eq_geomWeightSum, mul_left_comm _ (K * Real.cos α / (N : ℝ)),
          ← Finset.mul_sum]
      rw [heq_sum]
      have hcoef_nn : 0 ≤ K * Real.cos α / (N : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hlow_sum_sin hcoef_nn]
    rw [le_inv_mul_iff₀ hS_pos]
    exact le_of_eq_of_le (by field_simp [hN_pos.ne', hS_pos.ne']) hsum_i
  -- Step 3: Combine upper and lower bounds and apply concavity of sin
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_pi
  have hconc := sin_gamma_div_gamma_mul_le_sin (oscDiameter_nonneg (θ t)) hDt.le hγ_pos hγ_pi
  have hQ_le : (Real.sin γ / γ) * phaseConvDiam c θ t ≤ Real.sin (oscDiameter (θ t)) :=
    (mul_le_mul_of_nonneg_left (phaseConvDiam_bounds hc_pos θ t).2 (by positivity)).trans hconc
  have hcoef1_nn : 0 ≤ K * minEdgeWeight Ψ * Real.cos α / ((N : ℝ) * geomWeightSum N c) := by
    positivity
  have hmul_Q := mul_le_mul_of_nonneg_left hQ_le hcoef1_nn
  have hrew : 2 * ((K * minEdgeWeight Ψ * Real.cos α / ((N : ℝ) * geomWeightSum N c)) *
        ((Real.sin γ / γ) * phaseConvDiam c θ t)) =
      (2 * K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
        ((N : ℝ) * geomWeightSum N c * γ)) * phaseConvDiam c θ t := by
    field_simp [hN_pos.ne', hS_pos.ne', hγ_pos.ne']
  have hdiam_Ω : oscMax Ω - oscMin Ω = oscDiameter Ω := (oscDiameter_def Ω).symm
  linarith

/-- Second-order dissipative interval differential inequality for $Q(t)$:
whenever $D_\theta < \gamma$ on $I_l$, $m \ddot{Q}(t) + \dot{Q}(t)$ is bounded above by natural
frequency dispersion plus frustration forcing minus a positive multiple of $Q(t)$. -/
theorem phaseConvDiam_second_order_odi {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c) {l : ℕ}
    (hD : ∀ s ∈ orderInterval Ψ Ω m K α θ ω 0 l, oscDiameter (θ s) < γ)
    {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω 0 l) :
    m * derivWithin (derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω 0 l))
        (orderInterval Ψ Ω m K α θ ω 0 l) t +
      derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω 0 l) t ≤
      oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α -
        (2 * K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
          ((N : ℝ) * geomWeightSum N c * γ)) * phaseConvDiam c θ t :=
  phaseConvDiam_second_order_odi_of_lt_gamma hG hm hK hα₀ hα hsol hH2 le_rfl ht (hD t ht)

/-- First-order interval differential inequality for the acceleration convex-combination diameter
$A(t)$ on `orderInterval Ψ Ω m K α θ ω t₀ l` starting at any time `t₀ ≥ 0`. -/
theorem accelConvDiam_first_order_odi_at {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hc : 2 < c)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {l : ℕ}
    {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    m * derivWithin (accelConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      accelConvDiam Ψ Ω m K α c θ ω t ≤
      2 * K * maxEdgeWeight Ψ * (combRatio c)⁻¹ * freqConvDiam c ω t := by
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < c := by linarith
  have hη_pos : 0 < combRatio c := combRatio_pos_of_two_lt hc
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  obtain ⟨_, _, σ_a, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  have hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoAccel Ψ Ω m K α θ ω s ∘ σ_a) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.2.1
  rw [mul_derivWithin_add_accelConvDiam_eq c hm.ne' hsol ht₀ hσ ht]
  have habs : ∀ i : Fin N,
      |(K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_a i) j *
          Real.cos (θ t j - θ t (σ_a i) + α) * (ω t j - ω t (σ_a i))| ≤
        K * maxEdgeWeight Ψ * oscDiameter (ω t) := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (div_nonneg hK.le hN_pos.le)]
    have hterm : ∀ j : Fin N, |Ψ (σ_a i) j *
          Real.cos (θ t j - θ t (σ_a i) + α) * (ω t j - ω t (σ_a i))| ≤
        maxEdgeWeight Ψ * oscDiameter (ω t) := fun j ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hG.nonneg _ _)]
      have h1 : Ψ (σ_a i) j * |Real.cos (θ t j - θ t (σ_a i) + α)| ≤ maxEdgeWeight Ψ :=
        (mul_le_of_le_one_right (hG.nonneg _ _) (Real.abs_cos_le_one _)).trans
          (le_maxEdgeWeight hG _ _)
      exact mul_le_mul h1 (abs_sub_le_oscDiameter (ω t) j (σ_a i)) (abs_nonneg _) hψu_pos.le
    have hsum : |∑ j : Fin N, Ψ (σ_a i) j *
          Real.cos (θ t j - θ t (σ_a i) + α) * (ω t j - ω t (σ_a i))| ≤
        (N : ℝ) * (maxEdgeWeight Ψ * oscDiameter (ω t)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hK.le hN_pos.le)).trans_eq
      (by field_simp [hN_pos.ne'])
  have hbound := weighted_diff_le_sub_of_bounds hc_pos
    (fun i ↦ neg_le_of_abs_le (habs i)) (fun i ↦ le_of_abs_le (habs i))
  have hD_le : oscDiameter (ω t) ≤ (combRatio c)⁻¹ * freqConvDiam c ω t :=
    (le_inv_mul_iff₀ hη_pos).mpr (freqConvDiam_bounds hc_pos ω t).1
  have hmul := mul_le_mul_of_nonneg_left hD_le (show 0 ≤ 2 * K * maxEdgeWeight Ψ by positivity)
  linarith

/-- First-order interval differential inequality for $A(t)$:
$m \dot{A}(t) + A(t) \le 2 K \psi_u \eta^{-1} F(t)$ on $I_l$. -/
theorem accelConvDiam_first_order_odi {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hc : 2 < c)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    {l : ℕ} {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω 0 l) :
    m * derivWithin (accelConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω 0 l) t +
      accelConvDiam Ψ Ω m K α c θ ω t ≤
      2 * K * maxEdgeWeight Ψ * (combRatio c)⁻¹ * freqConvDiam c ω t :=
  accelConvDiam_first_order_odi_at hG hm hK hc hsol le_rfl ht

/-- First-order interval differential inequality for $F(t)$:
$m \dot{F}(t) + F(t) \le D(\Omega) + 2 K \psi_u \sin \alpha + 2 K \psi_u \cos \alpha \eta^{-1} Q(t)$
on $I_l$. -/
theorem freqConvDiam_first_order_odi {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2) (hc : 2 < c)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    {l : ℕ} {t : ℝ} (ht : t ∈ orderInterval Ψ Ω m K α θ ω 0 l) :
    m * derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω 0 l) t +
      freqConvDiam c ω t ≤
      oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α +
        2 * K * maxEdgeWeight Ψ * Real.cos α * (combRatio c)⁻¹ * phaseConvDiam c θ t := by
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < c := by linarith
  have hη_pos : 0 < combRatio c := combRatio_pos_of_two_lt hc
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  obtain ⟨_, σ_ω, _, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol le_rfl l
  have hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω 0 l, Monotone (ω s ∘ σ_ω) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.1
  rw [mul_derivWithin_add_freqConvDiam_eq c hm.ne' hsol le_rfl hσ ht]
  have habs_coup : ∀ i : Fin N,
      |(K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_ω i) j * Real.sin (θ t j - θ t (σ_ω i) + α)| ≤
        K * maxEdgeWeight Ψ * Real.sin α +
          K * maxEdgeWeight Ψ * Real.cos α * oscDiameter (θ t) := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (div_nonneg hK.le hN_pos.le)]
    have hterm : ∀ j : Fin N, |Ψ (σ_ω i) j * Real.sin (θ t j - θ t (σ_ω i) + α)| ≤
        maxEdgeWeight Ψ * (Real.sin α + Real.cos α * oscDiameter (θ t)) := fun j ↦ by
      rw [Real.sin_add, abs_mul, abs_of_nonneg (hG.nonneg _ _)]
      refine mul_le_mul (le_maxEdgeWeight hG _ _) ?_ (abs_nonneg _) hψu_pos.le
      have h1 := mul_le_mul_of_nonneg_right
        (Real.abs_sin_le_abs.trans (abs_sub_le_oscDiameter (θ t) j (σ_ω i))) hcosα_pos.le
      have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (θ t j - θ t (σ_ω i)))
        hsinα_pos.le
      have h3 := abs_add_le (Real.sin (θ t j - θ t (σ_ω i)) * Real.cos α)
        (Real.cos (θ t j - θ t (σ_ω i)) * Real.sin α)
      rw [abs_mul, abs_mul, abs_of_pos hcosα_pos, abs_of_pos hsinα_pos] at h3
      linarith
    have hsum : |∑ j : Fin N, Ψ (σ_ω i) j * Real.sin (θ t j - θ t (σ_ω i) + α)| ≤
        (N : ℝ) * (maxEdgeWeight Ψ * (Real.sin α + Real.cos α * oscDiameter (θ t))) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hK.le hN_pos.le)).trans_eq
      (by field_simp [hN_pos.ne'])
  have hbound : (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) *
        (Ω (σ_ω i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_ω i) j *
          Real.sin (θ t j - θ t (σ_ω i) + α)) ≤
      oscMax Ω + (K * maxEdgeWeight Ψ * Real.sin α +
        K * maxEdgeWeight Ψ * Real.cos α * oscDiameter (θ t)) -
      (oscMin Ω - (K * maxEdgeWeight Ψ * Real.sin α +
        K * maxEdgeWeight Ψ * Real.cos α * oscDiameter (θ t))) :=
    weighted_diff_le_sub_of_bounds hc_pos
      (fun i ↦ by linarith [oscMin_le_apply Ω (σ_ω i), neg_le_of_abs_le (habs_coup i)])
      (fun i ↦ by linarith [apply_le_oscMax Ω (σ_ω i), le_of_abs_le (habs_coup i)])
  have hD_le : oscDiameter (θ t) ≤ (combRatio c)⁻¹ * phaseConvDiam c θ t :=
    (le_inv_mul_iff₀ hη_pos).mpr (phaseConvDiam_bounds hc_pos θ t).1
  have hmul := mul_le_mul_of_nonneg_left hD_le
    (show 0 ≤ 2 * K * maxEdgeWeight Ψ * Real.cos α by positivity)
  have hdiam_Ω : oscMax Ω - oscMin Ω = oscDiameter Ω := (oscDiameter_def Ω).symm
  linarith

end IntervalODIs

/-! ### 3. Global half-circle bootstrap and Grönwall differential inequality for $\mathcal{E}_1$ -/

section PhaseEnergyBootstrap

private lemma combRatio_mul_oscDiameter_le_phaseEnergy {N : ℕ}
    {Ψ : Matrix (Fin N) (Fin N) ℝ} (hG : IsSymmetricConnectedGraph Ψ)
    (Ω : Fin N → ℝ) {m : ℝ} (hm : 0 ≤ m) (K α : ℝ) {c γ : ℝ} (hc : 2 < c)
    (hγ₀ : 0 < γ) (hγπ : γ < Real.pi) (θ ω : ℝ → Fin N → ℝ) (t : ℝ) :
    combRatio c * oscDiameter (θ t) ≤ phaseEnergy Ψ Ω m K α c γ θ ω t := by
  have : NeZero N := hG.neZero
  have hc_pos : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hη_pos : 0 < combRatio c := combRatio_pos_of_two_lt hc
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hc_pos
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ₀ hγπ
  have hQ := (phaseConvDiam_bounds hc_pos θ t).1
  have hF : 0 ≤ freqConvDiam c ω t := by
    rw [freqConvDiam_def]; exact convexCombDiam_nonneg hc1 (ω t)
  have hA : 0 ≤ accelConvDiam Ψ Ω m K α c θ ω t := by
    rw [accelConvDiam_def]; exact convexCombDiam_nonneg hc1 _
  have hF_term : 0 ≤ (combRatio c * minEdgeWeight Ψ * Real.sin γ /
      (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ)) * m * freqConvDiam c ω t := by
    positivity
  have hA_term : 0 ≤ 2 * m ^ 2 * accelConvDiam Ψ Ω m K α c θ ω t := by positivity
  rw [phaseEnergy_def]
  linarith

private lemma four_mul_forcing_div_rate_lt_combRatio_mul_d_inf {N : ℕ}
    {Ψ : Matrix (Fin N) (Fin N) ℝ} (hG : IsSymmetricConnectedGraph Ψ)
    {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
        (N : ℝ) * geomWeightSum N c * γ /
        (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ) <
      combRatio c * D_inf := by
  have : NeZero N := hG.neZero
  have hD_pos : 0 < D_inf := hH2.d_inf_pos
  have hη_pos : 0 < combRatio c := hH2.combRatio_pos
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hH2.gamma_pos hH2.gamma_lt_pi
  have h4 := (couplingInertiaBound_iff.mp hH3).2.1
  rw [div_lt_iff₀ (by positivity)] at h4 ⊢
  nlinarith

private lemma hasDerivWithinAt_phaseEnergy_Ici_of_lt_gamma {N : ℕ}
    {Ψ : Matrix (Fin N) (Fin N) ℝ} (hG : IsSymmetricConnectedGraph Ψ)
    {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (hDt : oscDiameter (θ t) < γ) :
    ∃ E₁' : ℝ,
      HasDerivWithinAt (phaseEnergy Ψ Ω m K α c γ θ ω) E₁' (Set.Ici t) t ∧
        E₁' ≤ 2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) -
          (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
            ((N : ℝ) * geomWeightSum N c * γ)) * phaseEnergy Ψ Ω m K α c γ θ ω t := by
  have : NeZero N := hG.neZero
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hG.two_le
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hc2 : 2 < c := hH2.two_lt_c
  have hc1 : 1 ≤ c := by linarith
  have hc_pos : 0 < c := hH2.c_pos
  have hγ_pos : 0 < γ := hH2.gamma_pos
  have hγ_pi : γ < Real.pi := hH2.gamma_lt_pi
  have hη_pos : 0 < combRatio c := hH2.combRatio_pos
  have hη_lt : combRatio c < 1 := hH2.combRatio_lt_one
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hψ_le : minEdgeWeight Ψ ≤ maxEdgeWeight Ψ := minEdgeWeight_le_maxEdgeWeight hG
  have hS_ge : 1 ≤ geomWeightSum N c := one_le_geomWeightSum hc_pos.le
  have hS_pos : 0 < geomWeightSum N c := lt_of_lt_of_le zero_lt_one hS_ge
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_pi
  have hsinγ_lt : Real.sin γ < γ := Real.sin_lt hγ_pos
  have hmem_union : t ∈ ⋃ l : ℕ, orderInterval Ψ Ω m K α θ ω 0 l := by
    rw [iUnion_orderInterval]; exact ht
  obtain ⟨l, htl⟩ := Set.mem_iUnion.mp hmem_union
  have hdI := hasDerivWithinAt_phaseEnergy_on_orderInterval c γ hsol le_rfl htl
  have hright := (hasDerivWithinAt_Ici_of_orderInterval htl hdI).1
  refine ⟨_, hright, ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = combRatio c * minEdgeWeight Ψ * Real.sin γ /
    (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
    ((N : ℝ) * geomWeightSum N c * γ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α := ⟨_, rfl⟩
  obtain ⟨dQ, hdQ⟩ : ∃ dQ : ℝ,
    dQ = derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω 0 l) t := ⟨_, rfl⟩
  obtain ⟨d2Q, hd2Q⟩ : ∃ d2Q : ℝ,
    d2Q = derivWithin (derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω 0 l))
      (orderInterval Ψ Ω m K α θ ω 0 l) t := ⟨_, rfl⟩
  obtain ⟨dF, hdF⟩ : ∃ dF : ℝ,
    dF = derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω 0 l) t := ⟨_, rfl⟩
  obtain ⟨dA, hdA⟩ : ∃ dA : ℝ,
    dA = derivWithin (accelConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω 0 l) t :=
      ⟨_, rfl⟩
  have hκ_pos : 0 < κ := by rw [hκ]; positivity
  have hR_nn : 0 ≤ R := by rw [hR]; have := oscDiameter_nonneg Ω; positivity
  -- Fact 1: κ ≤ 1
  have hκ_le_one : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]
    have hnum : combRatio c * minEdgeWeight Ψ * Real.sin γ ≤ 1 * maxEdgeWeight Ψ * γ :=
      mul_le_mul (mul_le_mul hη_lt.le hψ_le hψl_pos.le zero_le_one) hsinγ_lt.le hsinγ_pos.le
        (by positivity)
    have hden : 1 * maxEdgeWeight Ψ * γ ≤
        2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ := by
      refine mul_le_mul_of_nonneg_right ?_ hγ_pos.le
      have : 1 * maxEdgeWeight Ψ ≤ 2 * (N : ℝ) * maxEdgeWeight Ψ * 1 := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hS_ge (by positivity))
    exact hnum.trans hden
  -- Interval differential bounds at t
  have hQ_odi := phaseConvDiam_second_order_odi_of_lt_gamma hG hm hK hα₀ hα hsol hH2 le_rfl htl hDt
  have hF_odi := freqConvDiam_first_order_odi hG hm hK hα₀ hα hc2 hsol htl
  have hA_odi := accelConvDiam_first_order_odi hG hm hK hc2 hsol htl
  have hQ_abs := abs_secondDerivWithin_phaseConvDiam_le_accelConvDiam hsol le_rfl hc1 htl
  rw [← hd2Q, ← hdQ, ← hR] at hQ_odi
  rw [← hd2Q] at hQ_abs
  rw [← hdF, ← hR] at hF_odi
  rw [← hdA] at hA_odi
  have hQ_odi' : m * d2Q + dQ ≤ R - 2 * (μ * phaseConvDiam c θ t) :=
    hQ_odi.trans_eq (by rw [hμ]; ring)
  have hQ_neg : -(m * d2Q) ≤ m * accelConvDiam Ψ Ω m K α c θ ω t := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le.mp (neg_le_of_abs_le hQ_abs)) hm.le
    exact (show -(m * d2Q) = m * (-d2Q) by ring).trans_le h1
  have hF_exp : (κ * m) * dF + κ * freqConvDiam c ω t ≤ κ * R + μ * phaseConvDiam c θ t := by
    have hmul := mul_le_mul_of_nonneg_left hF_odi hκ_pos.le
    have hlhs : (κ * m) * dF + κ * freqConvDiam c ω t =
        κ * (m * dF + freqConvDiam c ω t) := by ring
    have hrhs : κ * (R + 2 * K * maxEdgeWeight Ψ * Real.cos α * (combRatio c)⁻¹ *
          phaseConvDiam c θ t) = κ * R + μ * phaseConvDiam c θ t := by
      rw [hκ, hμ]
      field_simp [hN_pos.ne', hψu_pos.ne', hS_pos.ne', hγ_pos.ne', hη_pos.ne']
    exact hlhs.trans_le (hmul.trans_eq hrhs)
  have hA_exp : 2 * m ^ 2 * dA + 2 * (m * accelConvDiam Ψ Ω m K α c θ ω t) ≤
      (4 * m * K * maxEdgeWeight Ψ * (combRatio c)⁻¹) * freqConvDiam c ω t := by
    have hmul := mul_le_mul_of_nonneg_left hA_odi (show 0 ≤ 2 * m by positivity)
    exact (show 2 * m ^ 2 * dA + 2 * (m * accelConvDiam Ψ Ω m K α c θ ω t) =
        2 * m * (m * dA + accelConvDiam Ψ Ω m K α c θ ω t) by ring).trans_le
      (hmul.trans_eq (by ring))
  -- Parameter smallness from (H3)
  have hmK_min := (couplingInertiaBound_iff.mp hH3).1
  have hmK_1 : m * K < combRatio c ^ 2 * minEdgeWeight Ψ * Real.sin γ /
      (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c * γ) := (lt_min_iff.mp hmK_min).1
  have hmK_2 : m * K < (N : ℝ) * geomWeightSum N c / (2 * minEdgeWeight Ψ) :=
    (lt_min_iff.mp hmK_min).2
  -- Fact 2: 4 * m * K * ψ_u * η⁻¹ ≤ κ / 2
  have hF_dissip : 4 * m * K * maxEdgeWeight Ψ * (combRatio c)⁻¹ ≤ κ / 2 := by
    have hmul := mul_lt_mul_of_pos_left hmK_1
      (show 0 < 4 * maxEdgeWeight Ψ * (combRatio c)⁻¹ by positivity)
    have hlhs : 4 * maxEdgeWeight Ψ * (combRatio c)⁻¹ * (m * K) =
        4 * m * K * maxEdgeWeight Ψ * (combRatio c)⁻¹ := by ring
    have hrhs : 4 * maxEdgeWeight Ψ * (combRatio c)⁻¹ *
        (combRatio c ^ 2 * minEdgeWeight Ψ * Real.sin γ /
          (16 * (N : ℝ) * maxEdgeWeight Ψ ^ 2 * geomWeightSum N c * γ)) = κ / 2 := by
      rw [hκ]
      field_simp [hη_pos.ne', hN_pos.ne', hψu_pos.ne', hS_pos.ne', hγ_pos.ne']
      ring
    linarith only [hmul, hlhs, hrhs]
  -- Fact 3: 2 * m * μ ≤ 1
  have h2mμ_le_one : 2 * m * μ ≤ 1 := by
    have hprod1_nn : 0 ≤ (m * K) * (2 * minEdgeWeight Ψ / ((N : ℝ) * geomWeightSum N c)) := by
      positivity
    have hprod1 : (m * K) * (2 * minEdgeWeight Ψ / ((N : ℝ) * geomWeightSum N c)) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hmK_2
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      linarith only [hmK_2]
    have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
    have hsin_div_le : Real.sin γ / γ ≤ 1 := (div_le_one hγ_pos).mpr hsinγ_lt.le
    have hprod2 : Real.cos α * (Real.sin γ / γ) ≤ 1 :=
      (mul_le_of_le_one_right hcosα_pos.le hsin_div_le).trans hcos_le
    have hid : 2 * m * μ =
        ((m * K) * (2 * minEdgeWeight Ψ / ((N : ℝ) * geomWeightSum N c))) *
          (Real.cos α * (Real.sin γ / γ)) := by
      rw [hμ]
      field_simp [hN_pos.ne', hS_pos.ne', hγ_pos.ne']
    rw [hid]
    exact (mul_le_of_le_one_right hprod1_nn hprod2).trans hprod1.le
  have hF_nn : 0 ≤ freqConvDiam c ω t := by
    rw [freqConvDiam_def]; exact convexCombDiam_nonneg hc1 (ω t)
  have hA_nn : 0 ≤ accelConvDiam Ψ Ω m K α c θ ω t := by
    rw [accelConvDiam_def]; exact convexCombDiam_nonneg hc1 _
  have hF_term_le : μ * (κ * m * freqConvDiam c ω t) ≤
      κ * freqConvDiam c ω t -
        (4 * m * K * maxEdgeWeight Ψ * (combRatio c)⁻¹) * freqConvDiam c ω t := by
    have h1 := mul_le_mul_of_nonneg_left h2mμ_le_one (show 0 ≤ κ / 2 by positivity)
    have hcoef : μ * (κ * m) ≤ κ / 2 :=
      (show μ * (κ * m) = κ / 2 * (2 * m * μ) by ring).trans_le (by simpa using h1)
    have hcoef2 : κ / 2 ≤ κ - 4 * m * K * maxEdgeWeight Ψ * (combRatio c)⁻¹ := by
      linarith only [hF_dissip]
    exact (show μ * (κ * m * freqConvDiam c ω t) = (μ * (κ * m)) * freqConvDiam c ω t by
      ring).trans_le ((mul_le_mul_of_nonneg_right (hcoef.trans hcoef2) hF_nn).trans_eq (by ring))
  have hA_term_le : μ * (2 * m ^ 2 * accelConvDiam Ψ Ω m K α c θ ω t) ≤
      m * accelConvDiam Ψ Ω m K α c θ ω t := by
    have h1 := mul_le_mul_of_nonneg_left h2mμ_le_one hm.le
    have hcoef : μ * (2 * m ^ 2) ≤ m :=
      (show μ * (2 * m ^ 2) = m * (2 * m * μ) by ring).trans_le (by simpa using h1)
    exact (show μ * (2 * m ^ 2 * accelConvDiam Ψ Ω m K α c θ ω t) =
        (μ * (2 * m ^ 2)) * accelConvDiam Ψ Ω m K α c θ ω t by ring).trans_le
      (mul_le_mul_of_nonneg_right hcoef hA_nn)
  have hR_step : R + κ * R ≤ 2 * R := by
    have h1 := mul_le_of_le_one_left hR_nn hκ_le_one
    linarith only [h1]
  rw [phaseEnergy_def, ← hdQ, ← hdF, ← hdA, ← hR, ← hμ, ← hκ, mul_add, mul_add]
  linarith only [hQ_odi', hQ_neg, hF_exp, hA_exp, hF_term_le, hA_term_le, hR_step]

/-- Global hypocoercive energy confinement: under $(\mathcal{H}1)$–$(\mathcal{H}3)$,
$\mathcal{E}_1(t) < \beta$ for all $t \ge 0$. -/
theorem phaseEnergy_lt_beta {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    phaseEnergy Ψ Ω m K α c γ θ ω t < β := by
  have : NeZero N := hG.neZero
  let E₁ := phaseEnergy Ψ Ω m K α c γ θ ω
  have hE₀ : E₁ 0 < β := phaseEnergy_zero_lt_beta hG hm hK hα₀ hα hH2.two_lt_c
    hH2.gamma_pos hH2.gamma_lt_pi θ ω (initialConfigBound_iff.mp hH1).2.2
  have hcont : ContinuousOn E₁ (Set.Ici 0) := continuousOn_phaseEnergy hH2.c_pos hsol
  by_contra! hge
  let S_bad : Set ℝ := {s ∈ Set.Icc 0 t | β ≤ E₁ s}
  have hS_nonempty : S_bad.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
  have hsub_t : Set.Icc 0 t ⊆ Set.Ici (0 : ℝ) := fun _ hs ↦ hs.1
  have hS_closed : IsClosed S_bad :=
    (hcont.mono hsub_t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_compact : IsCompact S_bad := isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ hs.1
  let T : ℝ := sInf S_bad
  have hT_mem : T ∈ S_bad := hS_compact.sInf_mem hS_nonempty
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ by
    rw [h0] at hE₀; linarith [hT_mem.2]
  have hlt_on_Ico : ∀ s ∈ Set.Ico 0 T, E₁ s < β := fun s hs ↦ by
    by_contra! hs_ge
    have hs_mem : s ∈ S_bad := ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hs_ge⟩
    exact not_le_of_gt hs.2 (csInf_le hS_compact.bddBelow hs_mem)
  have hD_lt_γ : ∀ s ∈ Set.Ico 0 T, oscDiameter (θ s) < γ := fun s hs ↦ by
    have hle := combRatio_mul_oscDiameter_le_phaseEnergy hG Ω hm.le K α hH2.two_lt_c
      hH2.gamma_pos hH2.gamma_lt_pi θ ω s
    have hβ_lt : β < combRatio c * γ :=
      (div_lt_iff₀ hH2.gamma_pos).mp hH2.beta_div_gamma_lt_combRatio
    have hprod_lt : combRatio c * oscDiameter (θ s) < combRatio c * γ :=
      (hle.trans_lt (hlt_on_Ico s hs)).trans hβ_lt
    exact lt_of_mul_lt_mul_left hprod_lt hH2.combRatio_pos.le
  let R2 : ℝ := 2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α)
  let μ : ℝ := K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
    ((N : ℝ) * geomWeightSum N c * γ)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hγ_pos : 0 < γ := hH2.gamma_pos
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hH2.c_pos
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hH2.gamma_lt_pi
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hderiv_Ico : ∀ s ∈ Set.Ico 0 T,
      ∃ E₁', HasDerivWithinAt E₁ E₁' (Set.Ici s) s ∧ E₁' ≤ R2 - μ * E₁ s :=
    fun s hs ↦ hasDerivWithinAt_phaseEnergy_Ici_of_lt_gamma hG hm hK hα₀ hα hsol hH2 hH3
      hs.1 (hD_lt_γ s hs)
  let M : ℝ := max (E₁ 0) (R2 / μ)
  have hsub_Ico : Set.Ico 0 T ⊆ Set.Ici (0 : ℝ) := fun _ hs ↦ hs.1
  have hsub_Icc : Set.Icc 0 T ⊆ Set.Ici (0 : ℝ) := fun _ hs ↦ hs.1
  have hle_M_Ico : Set.Ico 0 T ⊆ {s ∈ Set.Icc 0 T | E₁ s ≤ M} := fun s hs ↦
    ⟨Set.Ico_subset_Icc_self hs,
      le_max_of_right_deriv_Ico hμ_pos (hcont.mono hsub_Ico) hderiv_Ico s hs⟩
  have hclosed_M : IsClosed {s ∈ Set.Icc 0 T | E₁ s ≤ M} :=
    (hcont.mono hsub_Icc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hT_in_cl : T ∈ closure (Set.Ico 0 T) := by
    rw [closure_Ico hT_pos.ne]; exact ⟨hT_pos.le, le_rfl⟩
  have hET_le_M : E₁ T ≤ M := (closure_minimal hle_M_Ico hclosed_M hT_in_cl).2
  have hR2_div_lt : R2 / μ < β := by
    have h4 := four_mul_forcing_div_rate_lt_combRatio_mul_d_inf hG hK hα₀ hα hH2 hH3
    have hR2_le : R2 / μ ≤
        4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) * geomWeightSum N c * γ /
          (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ) := by
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
      have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
      have hΩ_nn : 0 ≤ oscDiameter Ω := oscDiameter_nonneg Ω
      have hR2_eq : R2 / μ =
          2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
            (N : ℝ) * geomWeightSum N c * γ /
            (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ) := by
        dsimp [R2, μ]
        field_simp [hK.ne', hψl_pos.ne', hcosα_pos.ne', hsinγ_pos.ne', hN_pos.ne',
          hS_pos.ne', hH2.gamma_pos.ne']
      rw [hR2_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hpos_fac : 0 ≤ (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) * geomWeightSum N c * γ := by
        have := hH2.gamma_pos; positivity
      linarith
    have hηD_lt : combRatio c * D_inf < β := by
      have h1 : combRatio c * D_inf ≤ 1 * D_inf :=
        mul_le_mul_of_nonneg_right hH2.combRatio_lt_one.le hH2.d_inf_pos.le
      linarith [hH2.d_inf_lt_beta]
    exact (hR2_le.trans_lt h4).trans hηD_lt
  have hM_lt_β : M < β := max_lt hE₀ hR2_div_lt
  linarith [hT_mem.2]

/-- Global half-circle confinement: under $(\mathcal{H}1)$–$(\mathcal{H}3)$,
$D_\theta(t) < \gamma < \pi$ for all $t \ge 0$. -/
theorem oscDiameter_theta_lt_gamma {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    oscDiameter (θ t) < γ ∧ γ < Real.pi := by
  refine ⟨?_, hH2.gamma_lt_pi⟩
  have hE := phaseEnergy_lt_beta hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht
  have hle := combRatio_mul_oscDiameter_le_phaseEnergy hG Ω hm.le K α hH2.two_lt_c
    hH2.gamma_pos hH2.gamma_lt_pi θ ω t
  have hβ_lt : β < combRatio c * γ :=
    (div_lt_iff₀ hH2.gamma_pos).mp hH2.beta_div_gamma_lt_combRatio
  exact lt_of_mul_lt_mul_left ((hle.trans_lt hE).trans hβ_lt) hH2.combRatio_pos.le

/-- Global right-hand derivative dissipation bound for $\mathcal{E}_1(t)$ at every $t \ge 0$ under
$(\mathcal{H}1)$–$(\mathcal{H}3)$. -/
theorem phaseEnergy_right_deriv_le {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ E₁' : ℝ,
      HasDerivWithinAt (phaseEnergy Ψ Ω m K α c γ θ ω) E₁' (Set.Ici t) t ∧
        E₁' ≤ 2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) -
          (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
            ((N : ℝ) * geomWeightSum N c * γ)) * phaseEnergy Ψ Ω m K α c γ θ ω t :=
  hasDerivWithinAt_phaseEnergy_Ici_of_lt_gamma hG hm hK hα₀ hα hsol hH2 hH3 ht
    (oscDiameter_theta_lt_gamma hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht).1

/-- Almost-everywhere Grönwall differential inequality for the hypocoercive phase energy
$\mathcal{E}_1(t)$. -/
theorem phaseEnergy_ae_deriv_le {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      DifferentiableAt ℝ (phaseEnergy Ψ Ω m K α c γ θ ω) t ∧
        deriv (phaseEnergy Ψ Ω m K α c γ θ ω) t ≤
          2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) -
            (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
              ((N : ℝ) * geomWeightSum N c * γ)) *
              phaseEnergy Ψ Ω m K α c γ θ ω t := by
  filter_upwards [ae_mem_interior_orderInterval Ψ Ω m K α θ ω 0] with t hint ht₀
  obtain ⟨l, htl⟩ := hint ht₀
  have hdiff : DifferentiableAt ℝ (phaseEnergy Ψ Ω m K α c γ θ ω) t :=
    differentiableAt_phaseEnergy_of_mem_Ioo c γ hsol le_rfl htl
  obtain ⟨E₁', hright, hbound⟩ :=
    phaseEnergy_right_deriv_le hG hm hK hα₀ hα hsol hH1 hH2 hH3 ht₀
  have hderiv_eq : deriv (phaseEnergy Ψ Ω m K α c γ θ ω) t = E₁' := by
    have hu := uniqueDiffOn_Ici t t le_rfl
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hright.derivWithin hu)
  exact ⟨hdiff, hderiv_eq ▸ hbound⟩

end PhaseEnergyBootstrap

/-! ### 4. Finite-time entrance into a quarter-circle arc and uniform frequency bound -/

section PhaseEntrance

/-- Explicit nonnegative finite-time entrance threshold $t_* \ge 0$ after which all oscillator
phases remain confined within diameter strictly below $D^\infty < \pi / 2$. -/
noncomputable def phaseEntranceTime {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α c γ : ℝ) (θ ω : ℝ → Fin N → ℝ) : ℝ :=
  max 0 ((phaseEnergy Ψ Ω m K α c γ θ ω 0 -
    4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
      (N : ℝ) * geomWeightSum N c * γ /
      (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ)) /
    (2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α)))

theorem phaseEntranceTime_def {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α c γ : ℝ) (θ ω : ℝ → Fin N → ℝ) :
    phaseEntranceTime Ψ Ω m K α c γ θ ω =
      max 0 ((phaseEnergy Ψ Ω m K α c γ θ ω 0 -
        4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) * geomWeightSum N c * γ /
          (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ)) /
        (2 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α))) := rfl

/-- The explicit phase-entrance threshold `phaseEntranceTime` is nonnegative. -/
theorem phaseEntranceTime_nonneg {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α c γ : ℝ) (θ ω : ℝ → Fin N → ℝ) :
    0 ≤ phaseEntranceTime Ψ Ω m K α c γ θ ω :=
  le_max_left _ _

/-- Sharp uniform bounds on $\mathcal{E}_1(t)$, $D_\theta(t)$, and $F(t)$ for all times
$t \ge \mathrm{phaseEntranceTime}$ (`\label{M-5}`–`\label{M-8}`). -/
theorem phaseEntrance_bounds_of_ge_phaseEntranceTime {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf)
    {t : ℝ} (ht : phaseEntranceTime Ψ Ω m K α c γ θ ω ≤ t) :
    phaseEnergy Ψ Ω m K α c γ θ ω t ≤
        4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) * geomWeightSum N c * γ /
          (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ) ∧
      (oscDiameter (θ t) < D_inf ∧ D_inf < Real.pi / 2) ∧
      freqConvDiam c ω t ≤
        8 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) ^ 2 * maxEdgeWeight Ψ * (geomWeightSum N c) ^ 2 * γ ^ 2 /
          (m * K * combRatio c * (minEdgeWeight Ψ) ^ 2 * Real.cos α * (Real.sin γ) ^ 2) := by
  have : NeZero N := hG.neZero
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc1 : 1 ≤ c := by linarith [hH2.two_lt_c]
  have hγ_pos : 0 < γ := hH2.gamma_pos
  have hη_pos : 0 < combRatio c := hH2.combRatio_pos
  have hψl_pos : 0 < minEdgeWeight Ψ := minEdgeWeight_pos hG
  have hψu_pos : 0 < maxEdgeWeight Ψ := maxEdgeWeight_pos hG
  have hS_pos : 0 < geomWeightSum N c := geomWeightSum_pos hH2.c_pos
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith [hα])
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀], hα⟩
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hH2.gamma_lt_pi
  let R : ℝ := oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α
  let μ : ℝ := K * minEdgeWeight Ψ * Real.cos α * Real.sin γ /
    ((N : ℝ) * geomWeightSum N c * γ)
  have hR_pos : 0 < R := by dsimp [R]; have := oscDiameter_nonneg Ω; positivity
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have h4R_eq : 4 * R / μ =
      4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
        (N : ℝ) * geomWeightSum N c * γ /
        (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ) := by
    dsimp [R, μ]
    field_simp [hK.ne', hψl_pos.ne', hcosα_pos.ne', hsinγ_pos.ne', hN_pos.ne',
      hS_pos.ne', hγ_pos.ne']
  rw [phaseEntranceTime_def, ← h4R_eq] at ht
  have hE_bound : phaseEnergy Ψ Ω m K α c γ θ ω t ≤ 4 * R / μ :=
    le_of_right_deriv_affine_after_time hμ_pos hR_pos
      (continuousOn_phaseEnergy hH2.c_pos hsol)
      (fun s hs ↦ phaseEnergy_right_deriv_le hG hm hK hα₀ hα hsol hH1 hH2 hH3 hs) t ht
  rw [h4R_eq] at hE_bound
  refine ⟨hE_bound, ⟨?_, hH2.d_inf_lt_pi_div_two⟩, ?_⟩
  · have hle := combRatio_mul_oscDiameter_le_phaseEnergy hG Ω hm.le K α hH2.two_lt_c
      hγ_pos hH2.gamma_lt_pi θ ω t
    have h4 := four_mul_forcing_div_rate_lt_combRatio_mul_d_inf hG hK hα₀ hα hH2 hH3
    exact lt_of_mul_lt_mul_left ((hle.trans hE_bound).trans_lt h4) hη_pos.le
  · have hQ_nn : 0 ≤ phaseConvDiam c θ t := by
      rw [phaseConvDiam_def]; exact convexCombDiam_nonneg hc1 (θ t)
    have hA_nn : 0 ≤ accelConvDiam Ψ Ω m K α c θ ω t := by
      rw [accelConvDiam_def]; exact convexCombDiam_nonneg hc1 _
    have hF_term_le : (combRatio c * minEdgeWeight Ψ * Real.sin γ /
          (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ)) * m * freqConvDiam c ω t ≤
        phaseEnergy Ψ Ω m K α c γ θ ω t := by
      rw [phaseEnergy_def]
      have : 0 ≤ 2 * m ^ 2 * accelConvDiam Ψ Ω m K α c θ ω t := by positivity
      linarith
    have hF_le := hF_term_le.trans hE_bound
    have hinv_pos : 0 < (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ) /
        (combRatio c * minEdgeWeight Ψ * Real.sin γ * m) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hF_le hinv_pos.le
    have hlhs : (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ) /
          (combRatio c * minEdgeWeight Ψ * Real.sin γ * m) *
          ((combRatio c * minEdgeWeight Ψ * Real.sin γ /
            (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ)) * m * freqConvDiam c ω t) =
        freqConvDiam c ω t := by
      field_simp [hN_pos.ne', hψu_pos.ne', hS_pos.ne', hγ_pos.ne', hη_pos.ne',
        hψl_pos.ne', hsinγ_pos.ne', hm.ne']
    have hrhs : (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ) /
          (combRatio c * minEdgeWeight Ψ * Real.sin γ * m) *
          (4 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
            (N : ℝ) * geomWeightSum N c * γ /
            (K * minEdgeWeight Ψ * Real.cos α * Real.sin γ)) =
        8 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
          (N : ℝ) ^ 2 * maxEdgeWeight Ψ * (geomWeightSum N c) ^ 2 * γ ^ 2 /
          (m * K * combRatio c * (minEdgeWeight Ψ) ^ 2 * Real.cos α * (Real.sin γ) ^ 2) := by
      field_simp [hN_pos.ne', hψu_pos.ne', hS_pos.ne', hγ_pos.ne', hη_pos.ne',
        hψl_pos.ne', hsinγ_pos.ne', hm.ne', hK.ne', hcosα_pos.ne']
      ring
    linarith

/-- Finite-time entrance into a quarter-circle arc and uniform frequency-diameter bound. -/
theorem exists_pos_time_phase_and_freq_bounds {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) {Ω : Fin N → ℝ} {m K α β γ D_inf δ c : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hα₀ : 0 < α) (hα : α < Real.pi / 2)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    (hH1 : InitialConfigBound Ψ Ω (θ 0) (ω 0) m K α β)
    (hH2 : ConvexCombParamBound α β γ D_inf δ c)
    (hH3 : CouplingInertiaBound Ψ Ω m K α c γ D_inf) :
    ∃ t_star > 0, ∀ t ≥ t_star,
      (oscDiameter (θ t) < D_inf ∧ D_inf < Real.pi / 2) ∧
        freqConvDiam c ω t ≤
          8 * (oscDiameter Ω + 2 * K * maxEdgeWeight Ψ * Real.sin α) *
            (N : ℝ) ^ 2 * maxEdgeWeight Ψ * (geomWeightSum N c) ^ 2 * γ ^ 2 /
            (m * K * combRatio c * (minEdgeWeight Ψ) ^ 2 * Real.cos α * (Real.sin γ) ^ 2) := by
  let t₀ := phaseEntranceTime Ψ Ω m K α c γ θ ω
  refine ⟨t₀ + 1, by linarith [phaseEntranceTime_nonneg Ψ Ω m K α c γ θ ω], fun t ht ↦ ?_⟩
  have h := phaseEntrance_bounds_of_ge_phaseEntranceTime hG hm hK hα₀ hα hsol hH1 hH2 hH3
    (show t₀ ≤ t by linarith)
  exact h.2

end PhaseEntrance

end Papers.arxiv_2404_18488
