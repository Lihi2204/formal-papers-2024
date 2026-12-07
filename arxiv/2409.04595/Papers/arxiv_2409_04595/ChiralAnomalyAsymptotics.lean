/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595v1,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04595.ChiralAnomaly
import Papers.arxiv_2409_04595.ChiralAnomalyShooting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-$|\kappa_y|$ Nonzero-Field Chiral Anomaly Band Asymptotics

Formalization of the nonzero-field ($F \neq 0$) large-$|\kappa_y|$ asymptotics of the $n = 0$
chiral anomaly dispersion band in Section III.C (`manuscript.tex`, lines 428–430) and
Figure 1(b). Using `Papers.arxiv_2409_04595.ChiralAnomalyShooting`, we prove:

* `eventually_existsUnique_rvDispersionDet_eq_zero_atTop` / `_atBot`: existence and uniqueness
  of a root $\varepsilon \in [-R, R]$ ($R > |F| L / 2$) of `rvDispersionDet v F κ_y ε L = 0` for
  all sufficiently large $|\kappa_y|$;
* `tendsto_rvDispersionDet_root_atTop` / `_atBot`: convergence
  $\varepsilon(\kappa_y) \to \pm \mathrm{sign}(v) F L / 2$ as $\kappa_y \to \pm\infty$;
* `exists_chiralAnomaly_band_nonzeroField`: full branch $\varepsilon_0$ passing through
  $\varepsilon_0(0) = 0$ with unit-normalized `electricModeSpinor` modes solving
  `SolvesCovariantDirac`;
* `tendsto_left_edge_prob_electricModeSpinor_K`, `_right_edge_...`: asymptotic $L^2$ edge
  concentration of actual $F \neq 0$ `electricModeSpinor` modes onto $x = \mp L/2$;
* `erratum_chiralAnomaly_band_sign_K_valley`: disproof of the reversed band-limit summary in
  `manuscript.tex` line 429 for valley $\mathbf{K}$.
-/

public section

open Filter Set Complex MeasureTheory

namespace Papers.arxiv_2409_04595

private lemma unique_rvDispersionDet_root_K_atTop {F : ℝ} (hF : F ≠ 0) {L R : ℝ}
    (hL : 0 < L) (hR : |F| * L / 2 < R) :
    ∀ᶠ κ_y : ℝ in atTop,
      ∃! ε : ℝ, ε ∈ Set.Icc (-R) R ∧ rvDispersionDet .K F κ_y ε L = 0 := by
  have hR_nn : 0 ≤ R := (by positivity : 0 ≤ |F| * L / 2).trans hR.le
  let δ₀ : ℝ := (R - |F| * L / 2) / 2
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  let M_R : ℝ := R + |F| * L / 2 + |F| * L
  have hMR_nn : 0 ≤ M_R := by positivity
  have hsign := shootB_right_sign_estimate hF hL hR_nn hδ₀
  have hK : ∀ᶠ κ_y : ℝ in atTop,
      1 ≤ κ_y ∧ M_R ^ 4 * L / (2 * κ_y ^ 3) ≤ 1 / 8 ∧ M_R ^ 2 / κ_y ^ 2 ≤ 1 / 8 := by
    refine ((eventually_ge_atTop 1).and ((eventually_ge_atTop (4 * M_R ^ 4 * L)).and
      (eventually_ge_atTop (8 * M_R ^ 2)))).mono fun κ_y ⟨hk1, hk2, hk3⟩ ↦ ⟨hk1, ?_, ?_⟩
    · have hk3' : 1 ≤ κ_y ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hk3' (by positivity : 0 ≤ M_R ^ 4 * L)]
    · have hk1' : κ_y ≤ κ_y ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith [hk3]
  refine (hsign.and hK).mono fun κ_y ⟨⟨hpos_est, hneg_est⟩, hκ1, hκr, hκb⟩ ↦ ?_
  have hκ0 : 0 < κ_y := by linarith
  have hFL_abs : |F * L / 2| = |F| * L / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hFL_lo : -(|F| * L / 2) ≤ F * L / 2 := by rw [← hFL_abs]; exact neg_abs_le _
  have hFL_hi : F * L / 2 ≤ |F| * L / 2 := by rw [← hFL_abs]; exact le_abs_self _
  let ε₁ : ℝ := F * L / 2 - δ₀
  let ε₂ : ℝ := F * L / 2 + δ₀
  have hε₁_mem : ε₁ ∈ Set.Icc (-R) R := ⟨by dsimp [ε₁, δ₀]; linarith, by dsimp [ε₁, δ₀]; linarith⟩
  have hε₂_mem : ε₂ ∈ Set.Icc (-R) R := ⟨by dsimp [ε₂, δ₀]; linarith, by dsimp [ε₂, δ₀]; linarith⟩
  have hb₁ : shootB F κ_y ε₁ L (L / 2) < 0 := hneg_est ε₁ hε₁_mem (by dsimp [ε₁]; linarith)
  have hb₂ : 0 < shootB F κ_y ε₂ L (L / 2) := hpos_est ε₂ hε₂_mem (by dsimp [ε₂]; linarith)
  obtain ⟨ε₀, hε₀_Icc, hε₀_zero⟩ := intermediate_value_Icc
    (by dsimp [ε₁, ε₂]; linarith : ε₁ ≤ ε₂)
    (continuous_shootB_right F κ_y L).continuousOn ⟨hb₁.le, hb₂.le⟩
  have hε₀_mem : ε₀ ∈ Set.Icc (-R) R :=
    ⟨hε₁_mem.1.trans hε₀_Icc.1, hε₀_Icc.2.trans hε₂_mem.2⟩
  refine ⟨ε₀, ⟨hε₀_mem, (shootB_at_half_eq_zero_iff hF κ_y ε₀ L).mp hε₀_zero⟩, ?_⟩
  rintro ε' ⟨hε'_mem, hε'_det⟩
  by_contra hne
  have hbc₀ : shootB F κ_y ε₀ L (L / 2) = 0 := hε₀_zero
  have hbc' : shootB F κ_y ε' L (L / 2) = 0 := (shootB_at_half_eq_zero_iff hF κ_y ε' L).mpr hε'_det
  let a₁ := shootA F κ_y ε₀ L; let b₁ := shootB F κ_y ε₀ L
  let a₂ := shootA F κ_y ε' L; let b₂ := shootB F κ_y ε' L
  have hab : -L / 2 ≤ L / 2 := by linarith
  have ha₁_cont := continuous_shootA hF κ_y ε₀ L; have hb₁_cont := continuous_shootB hF κ_y ε₀ L
  have ha₂_cont := continuous_shootA hF κ_y ε' L; have hb₂_cont := continuous_shootB hF κ_y ε' L
  have horth : ∫ x in (-L / 2)..(L / 2), (a₁ x * a₂ x + b₁ x * b₂ x) = 0 := by
    have hdw (x : ℝ) : HasDerivAt (fun t ↦ a₁ t * b₂ t - b₁ t * a₂ t)
        ((ε' - ε₀) * (a₁ x * a₂ x + b₁ x * b₂ x)) x := by
      refine (((hasDerivAt_shootA hF κ_y ε₀ L x).mul (hasDerivAt_shootB hF κ_y ε' L x)).sub
        ((hasDerivAt_shootB hF κ_y ε₀ L x).mul
          (hasDerivAt_shootA hF κ_y ε' L x))).congr_deriv ?_
      simp only [localPotential_def]; ring
    have hcont : Continuous fun x ↦ (ε' - ε₀) * (a₁ x * a₂ x + b₁ x * b₂ x) :=
      continuous_const.mul ((ha₁_cont.mul ha₂_cont).add (hb₁_cont.mul hb₂_cont))
    have hftc : ∫ x in (-L / 2)..(L / 2), (ε' - ε₀) * (a₁ x * a₂ x + b₁ x * b₂ x) =
        (a₁ (L / 2) * b₂ (L / 2) - b₁ (L / 2) * a₂ (L / 2)) -
          (a₁ (-L / 2) * b₂ (-L / 2) - b₁ (-L / 2) * a₂ (-L / 2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdw x)
        (hcont.intervalIntegrable (-L / 2) (L / 2))
    rw [intervalIntegral.integral_const_mul] at hftc
    have hz : a₁ (L / 2) * b₂ (L / 2) - b₁ (L / 2) * a₂ (L / 2) -
        (a₁ (-L / 2) * b₂ (-L / 2) - b₁ (-L / 2) * a₂ (-L / 2)) = 0 := by
      simp [b₁, b₂, hbc₀, hbc', shootB_at_neg_half hF]
    rw [hz] at hftc
    exact (mul_eq_zero.mp hftc).resolve_left (sub_ne_zero.mpr hne)
  let φ := shootPhi κ_y L
  let Φ2 := shootPhiSqInt κ_y L
  let c₁ := shootProjC F κ_y ε₀ L
  let c₂ := shootProjC F κ_y ε' L
  let r₁ := shootRem F κ_y ε₀ L
  let r₂ := shootRem F κ_y ε' L
  have hΦ2_pos := shootPhiSqInt_pos hκ0 hL
  have hφ_cont := continuous_shootPhi κ_y L
  have hr₁_cont : Continuous r₁ := continuous_shootRem hF κ_y ε₀ L
  have hr₂_cont : Continuous r₂ := continuous_shootRem hF κ_y ε' L
  obtain ⟨ha₁_pyth, hb₁_bd, hr₁_bd, _⟩ := shootAB_l2_estimates hF hL hκ0 hε₀_mem hbc₀
  obtain ⟨ha₂_pyth, hb₂_bd, hr₂_bd, _⟩ := shootAB_l2_estimates hF hL hκ0 hε'_mem hbc'
  obtain ⟨hc₁_pos, hc₁_lb⟩ := shootAB_c_pos hF hL hκ0 hκr hε₀_mem hbc₀
  obtain ⟨hc₂_pos, hc₂_lb⟩ := shootAB_c_pos hF hL hκ0 hκr hε'_mem hbc'
  have hr₁_orth : ∫ x in (-L / 2)..(L / 2), r₁ x * φ x = 0 := shootRem_orth hF hL hκ0
  have hr₂_orth : ∫ x in (-L / 2)..(L / 2), r₂ x * φ x = 0 := shootRem_orth hF hL hκ0
  have ha_inner : ∫ x in (-L / 2)..(L / 2), a₁ x * a₂ x =
      c₁ * c₂ * Φ2 + ∫ x in (-L / 2)..(L / 2), r₁ x * r₂ x := by
    have h1 : ∀ x : ℝ, a₁ x = c₁ * φ x + r₁ x := fun x ↦ by
      rw [show r₁ x = a₁ x - c₁ * φ x from shootRem_apply F κ_y ε₀ L x]; ring
    have h2 : ∀ x : ℝ, a₂ x = c₂ * φ x + r₂ x := fun x ↦ by
      rw [show r₂ x = a₂ x - c₂ * φ x from shootRem_apply F κ_y ε' L x]; ring
    have hfun : (fun x ↦ a₁ x * a₂ x) =
        fun x ↦ c₁ * c₂ * (φ x) ^ 2 + c₁ * (r₂ x * φ x) + c₂ * (r₁ x * φ x) + r₁ x * r₂ x := by
      ext x; rw [h1 x, h2 x]; ring
    have hi1 : IntervalIntegrable (fun x ↦ c₁ * c₂ * (φ x) ^ 2) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hφ_cont.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ c₁ * (r₂ x * φ x)) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hr₂_cont.mul hφ_cont)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun x ↦ c₂ * (r₁ x * φ x)) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hr₁_cont.mul hφ_cont)).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun x ↦ r₁ x * r₂ x) volume (-L / 2) (L / 2) :=
      (hr₁_cont.mul hr₂_cont).intervalIntegrable _ _
    have hΦ : ∫ x in (-L / 2)..(L / 2), (φ x) ^ 2 = Φ2 := (shootPhiSqInt_def κ_y L).symm
    rw [hfun, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hΦ, hr₁_orth, hr₂_orth]
    ring
  set Ia₁ := ∫ x in (-L / 2)..(L / 2), (a₁ x) ^ 2
  set Ia₂ := ∫ x in (-L / 2)..(L / 2), (a₂ x) ^ 2
  have hIa₁_pos : 0 < Ia₁ := by
    have hr1_nn : 0 ≤ ∫ x in (-L / 2)..(L / 2), (r₁ x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hmul₁ : 0 < c₁ ^ 2 * Φ2 := mul_pos (sq_pos_of_pos hc₁_pos) hΦ2_pos
    linarith only [ha₁_pyth, hmul₁, hr1_nn]
  have hIa₂_pos : 0 < Ia₂ := by
    have hr2_nn : 0 ≤ ∫ x in (-L / 2)..(L / 2), (r₂ x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hmul₂ : 0 < c₂ ^ 2 * Φ2 := mul_pos (sq_pos_of_pos hc₂_pos) hΦ2_pos
    linarith only [ha₂_pyth, hmul₂, hr2_nn]
  have hr_cs : |∫ x in (-L / 2)..(L / 2), r₁ x * r₂ x| ≤ 1 / 8 * Real.sqrt (Ia₁ * Ia₂) := by
    have h1 := intervalIntegral_mul_sq_le hab hr₁_cont hr₂_cont
    have h2 : (∫ x in (-L / 2)..(L / 2), (r₁ x) ^ 2) * (∫ x in (-L / 2)..(L / 2), (r₂ x) ^ 2) ≤
        (1 / 8 * Ia₁) * (1 / 8 * Ia₂) :=
      mul_le_mul (hr₁_bd.trans (mul_le_mul_of_nonneg_right hκr hIa₁_pos.le))
        (hr₂_bd.trans (mul_le_mul_of_nonneg_right hκr hIa₂_pos.le))
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _) (by positivity)
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∫ x in (-L / 2)..(L / 2), r₁ x * r₂ x) ^ 2)
        ≤ Real.sqrt ((1 / 8 * Ia₁) * (1 / 8 * Ia₂)) := Real.sqrt_le_sqrt (h1.trans h2)
      _ = Real.sqrt ((1 / 8) ^ 2 * (Ia₁ * Ia₂)) := by ring_nf
      _ = 1 / 8 * Real.sqrt (Ia₁ * Ia₂) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hb_cs : |∫ x in (-L / 2)..(L / 2), b₁ x * b₂ x| ≤ 1 / 8 * Real.sqrt (Ia₁ * Ia₂) := by
    have h1 := intervalIntegral_mul_sq_le hab hb₁_cont hb₂_cont
    have h2 : (∫ x in (-L / 2)..(L / 2), (b₁ x) ^ 2) * (∫ x in (-L / 2)..(L / 2), (b₂ x) ^ 2) ≤
        (1 / 8 * Ia₁) * (1 / 8 * Ia₂) :=
      mul_le_mul (hb₁_bd.trans (mul_le_mul_of_nonneg_right hκb hIa₁_pos.le))
        (hb₂_bd.trans (mul_le_mul_of_nonneg_right hκb hIa₂_pos.le))
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _) (by positivity)
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∫ x in (-L / 2)..(L / 2), b₁ x * b₂ x) ^ 2)
        ≤ Real.sqrt ((1 / 8 * Ia₁) * (1 / 8 * Ia₂)) := Real.sqrt_le_sqrt (h1.trans h2)
      _ = Real.sqrt ((1 / 8) ^ 2 * (Ia₁ * Ia₂)) := by ring_nf
      _ = 1 / 8 * Real.sqrt (Ia₁ * Ia₂) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hmain_lb : 1 / 2 * Real.sqrt (Ia₁ * Ia₂) ≤ c₁ * c₂ * Φ2 := by
    have hmul := mul_le_mul hc₁_lb hc₂_lb (by positivity) (by positivity)
    have hsq : (1 / 2 * Real.sqrt (Ia₁ * Ia₂)) ^ 2 ≤ (c₁ * c₂ * Φ2) ^ 2 := by
      calc (1 / 2 * Real.sqrt (Ia₁ * Ia₂)) ^ 2
          = 1 / 4 * (Ia₁ * Ia₂) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ = (1 / 2 * Ia₁) * (1 / 2 * Ia₂) := by ring
        _ ≤ (c₁ ^ 2 * Φ2) * (c₂ ^ 2 * Φ2) := hmul
        _ = (c₁ * c₂ * Φ2) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hpos_ip : 0 < ∫ x in (-L / 2)..(L / 2), (a₁ x * a₂ x + b₁ x * b₂ x) := by
    have hsplit_ip : ∫ x in (-L / 2)..(L / 2), (a₁ x * a₂ x + b₁ x * b₂ x) =
        (∫ x in (-L / 2)..(L / 2), a₁ x * a₂ x) + ∫ x in (-L / 2)..(L / 2), b₁ x * b₂ x :=
      intervalIntegral.integral_add
        ((ha₁_cont.mul ha₂_cont).intervalIntegrable (-L / 2) (L / 2))
        ((hb₁_cont.mul hb₂_cont).intervalIntegrable (-L / 2) (L / 2))
    rw [hsplit_ip, ha_inner]
    have hrt : 0 < Real.sqrt (Ia₁ * Ia₂) := Real.sqrt_pos.mpr (mul_pos hIa₁_pos hIa₂_pos)
    have hr_lb : -(1 / 8 * Real.sqrt (Ia₁ * Ia₂)) ≤ ∫ x in (-L / 2)..(L / 2), r₁ x * r₂ x :=
      (abs_le.mp hr_cs).1
    have hb_lb : -(1 / 8 * Real.sqrt (Ia₁ * Ia₂)) ≤ ∫ x in (-L / 2)..(L / 2), b₁ x * b₂ x :=
      (abs_le.mp hb_cs).1
    linarith only [hmain_lb, hr_lb, hb_lb, hrt]
  linarith only [horth, hpos_ip]

/-- **Existence and uniqueness of the $n = 0$ chiral anomaly dispersion root** at large
$|\kappa_y|$ (`atTop`): for every valley $v$, nonzero field $F \neq 0$, stripe width $L > 0$,
and energy window $R > |F| L / 2$, for all sufficiently large $\kappa_y > 0$ there is a unique
root $\varepsilon \in [-R, R]$ of `rvDispersionDet v F κ_y ε L = 0`. -/
theorem eventually_existsUnique_rvDispersionDet_eq_zero_atTop (v : Valley) {F : ℝ} (hF : F ≠ 0)
    {L R : ℝ} (hL : 0 < L) (hR : |F| * L / 2 < R) :
    ∀ᶠ κ_y : ℝ in atTop,
      ∃! ε : ℝ, ε ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y ε L = 0 := by
  cases v
  · exact unique_rvDispersionDet_root_K_atTop hF hL hR
  · refine (unique_rvDispersionDet_root_K_atTop hF hL hR).mono fun κ_y ⟨ε₀, hε₀, huniq⟩ ↦ ?_
    refine ⟨-ε₀, ⟨⟨by linarith [hε₀.1.2], by linarith [hε₀.1.1]⟩, ?_⟩, ?_⟩
    · rw [← Valley.flip_K, rvDispersionDet_flip_neg_energy, hε₀.2]; simp
    · rintro ε ⟨hmem, hdet⟩
      have hK : rvDispersionDet .K F κ_y (-ε) L = 0 := by
        have h := rvDispersionDet_flip_neg_energy .KPrime F κ_y ε L
        rw [Valley.flip_KPrime, hdet, map_zero, neg_zero] at h
        exact h
      have heq := huniq (-ε) ⟨⟨by linarith [hmem.2], by linarith [hmem.1]⟩, hK⟩
      linarith

/-- **Existence and uniqueness of the $n = 0$ chiral anomaly dispersion root** at large
$|\kappa_y|$ (`atBot`): for every valley $v$, $F \neq 0$, $L > 0$, and $R > |F| L / 2$, for all
sufficiently negative $\kappa_y$ there is a unique root $\varepsilon \in [-R, R]$ of
`rvDispersionDet v F κ_y ε L = 0`. -/
theorem eventually_existsUnique_rvDispersionDet_eq_zero_atBot (v : Valley) {F : ℝ} (hF : F ≠ 0)
    {L R : ℝ} (hL : 0 < L) (hR : |F| * L / 2 < R) :
    ∀ᶠ κ_y : ℝ in atBot,
      ∃! ε : ℝ, ε ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y ε L = 0 := by
  have hbot := tendsto_neg_atBot_atTop.eventually
    (eventually_existsUnique_rvDispersionDet_eq_zero_atTop v hF hL hR)
  refine hbot.mono fun κ_y ⟨ε₀, hε₀, huniq⟩ ↦ ?_
  refine ⟨-ε₀, ⟨⟨by linarith [hε₀.1.2], by linarith [hε₀.1.1]⟩, ?_⟩, ?_⟩
  · have h := rvDispersionDet_neg_ky_neg_energy v F (-κ_y) ε₀ L
    rw [neg_neg] at h
    rw [h, hε₀.2, neg_zero]
  · rintro ε ⟨hmem, hdet⟩
    have hneg : rvDispersionDet v F (-κ_y) (-ε) L = 0 := by
      rw [rvDispersionDet_neg_ky_neg_energy, hdet, neg_zero]
    have heq := huniq (-ε) ⟨⟨by linarith [hmem.2], by linarith [hmem.1]⟩, hneg⟩
    linarith

private lemma tendsto_rvDispersionDet_root_K_atTop {F L R : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hR : |F| * L / 2 < R) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atTop, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .K F κ_y (ε κ_y) L = 0) :
    Tendsto ε atTop (nhds (F * L / 2)) := by
  have hR_nn : 0 ≤ R := (by positivity : 0 ≤ |F| * L / 2).trans hR.le
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((shootB_right_sign_estimate hF hL hR_nn hδ).and (hmem.and hdet))
  refine ⟨K, fun κ_y hκ ↦ ?_⟩
  obtain ⟨⟨hpos_est, hneg_est⟩, hε_mem, hε_det⟩ := hK κ_y hκ
  have hb0 : shootB F κ_y (ε κ_y) L (L / 2) = 0 :=
    (shootB_at_half_eq_zero_iff hF κ_y (ε κ_y) L).mpr hε_det
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · by_contra! hle
    exact (hneg_est (ε κ_y) hε_mem (by linarith)).ne hb0
  · by_contra! hge
    exact (hpos_est (ε κ_y) hε_mem (by linarith)).ne' hb0

/-- **Convergence of the $n = 0$ chiral anomaly dispersion branch as $\kappa_y \to +\infty$**
(Section III.C, Fig. 1(b)): for every $F \neq 0$, $L > 0$, $R > |F| L / 2$, and any bounded-window
branch $\varepsilon(\kappa_y) \in [-R, R]$ solving `rvDispersionDet v F κ_y (ε κ_y) L = 0`,
$\varepsilon(\kappa_y) \to \mathrm{sign}(v) F L / 2$ as $\kappa_y \to +\infty$ ($+FL/2$ in valley
$\mathbf{K}$, $-FL/2$ in valley $\mathbf{K}'$). -/
theorem tendsto_rvDispersionDet_root_atTop (v : Valley) {F L R : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hR : |F| * L / 2 < R) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atTop, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet v F κ_y (ε κ_y) L = 0) :
    Tendsto ε atTop (nhds (v.sign * F * L / 2)) := by
  cases v
  · simpa using tendsto_rvDispersionDet_root_K_atTop hF hL hR hmem hdet
  · have hmem' : ∀ᶠ κ_y : ℝ in atTop, (-ε κ_y) ∈ Set.Icc (-R) R :=
      hmem.mono fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
    have hdet' : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .K F κ_y (-ε κ_y) L = 0 :=
      hdet.mono fun κ_y h ↦ by
        have hfl := rvDispersionDet_flip_neg_energy .KPrime F κ_y (ε κ_y) L
        rw [Valley.flip_KPrime, h, map_zero, neg_zero] at hfl
        exact hfl
    have ht := tendsto_rvDispersionDet_root_K_atTop hF hL hR hmem' hdet'
    simpa [Valley.sign_KPrime, mul_assoc, div_eq_mul_inv] using ht.neg

/-- **Convergence of the $n = 0$ chiral anomaly dispersion branch as $\kappa_y \to -\infty$**
(Section III.C, Fig. 1(b)): for every $F \neq 0$, $L > 0$, $R > |F| L / 2$, and any bounded-window
branch $\varepsilon(\kappa_y) \in [-R, R]$ solving `rvDispersionDet v F κ_y (ε κ_y) L = 0`,
$\varepsilon(\kappa_y) \to -\mathrm{sign}(v) F L / 2$ as $\kappa_y \to -\infty$ ($-FL/2$ in valley
$\mathbf{K}$, $+FL/2$ in valley $\mathbf{K}'$). -/
theorem tendsto_rvDispersionDet_root_atBot (v : Valley) {F L R : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hR : |F| * L / 2 < R) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atBot, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atBot, rvDispersionDet v F κ_y (ε κ_y) L = 0) :
    Tendsto ε atBot (nhds (-(v.sign * F * L / 2))) := by
  have hmem' : ∀ᶠ κ_y : ℝ in atTop, (-ε (-κ_y)) ∈ Set.Icc (-R) R :=
    (tendsto_neg_atTop_atBot.eventually hmem).mono fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hdet' : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet v F κ_y (-ε (-κ_y)) L = 0 :=
    (tendsto_neg_atTop_atBot.eventually hdet).mono fun κ_y h ↦ by
      have hneg := rvDispersionDet_neg_ky_neg_energy v F (-κ_y) (ε (-κ_y)) L
      rw [neg_neg] at hneg
      rw [hneg, h, neg_zero]
  exact ((tendsto_rvDispersionDet_root_atTop v hF hL hR hmem' hdet').comp
    tendsto_neg_atBot_atTop).neg |> fun ht ↦ by simpa using ht

/-- **Existence of an actual $F \neq 0$ chiral anomaly $n = 0$ band** passing through
$\varepsilon_0(0) = 0$ and converging to $\pm \mathrm{sign}(v) F L / 2$ as $\kappa_y \to \pm\infty$
with unit-normalized confined eigenmodes (`electricModeSpinor`) solving `SolvesCovariantDirac`. -/
theorem exists_chiralAnomaly_band_nonzeroField (v : Valley) {F : ℝ} (hF : F ≠ 0)
    {L : ℝ} (hL : 0 < L) :
    ∃ ε₀ : ℝ → ℝ,
      ε₀ 0 = 0 ∧
      IsValleyDiracMode v F 0 (ε₀ 0) L (zeroKyLadderSpinor F L 0) ∧
      (∀ᶠ κ_y : ℝ in atTop,
        rvDispersionDet v F κ_y (ε₀ κ_y) L = 0 ∧
        IsValleyDiracMode v F κ_y (ε₀ κ_y) L (electricModeSpinor v F κ_y (ε₀ κ_y) L) ∧
        SolvesCovariantDirac F (electricModeWavefunction v F κ_y (ε₀ κ_y) L) ∧
        ∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeSpinor v F κ_y (ε₀ κ_y) L) x = 1) ∧
      (∀ᶠ κ_y : ℝ in atBot,
        rvDispersionDet v F κ_y (ε₀ κ_y) L = 0 ∧
        IsValleyDiracMode v F κ_y (ε₀ κ_y) L (electricModeSpinor v F κ_y (ε₀ κ_y) L) ∧
        SolvesCovariantDirac F (electricModeWavefunction v F κ_y (ε₀ κ_y) L) ∧
        ∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeSpinor v F κ_y (ε₀ κ_y) L) x = 1) ∧
      Tendsto ε₀ atTop (nhds (v.sign * F * L / 2)) ∧
      Tendsto ε₀ atBot (nhds (-(v.sign * F * L / 2))) := by
  let R : ℝ := |F| * L / 2 + 1
  have hR : |F| * L / 2 < R := by dsimp [R]; linarith
  classical
  let ε₀ : ℝ → ℝ := fun κ_y ↦
    if κ_y = 0 then 0
    else if h : ∃ ε : ℝ, ε ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y ε L = 0 then
      Classical.choose h
    else 0
  have hε0 : ε₀ 0 = 0 := by dsimp [ε₀]; simp
  have hex_top : ∀ᶠ κ_y : ℝ in atTop,
      ε₀ κ_y ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y (ε₀ κ_y) L = 0 := by
    filter_upwards [eventually_existsUnique_rvDispersionDet_eq_zero_atTop v hF hL hR,
      eventually_gt_atTop (0 : ℝ)] with κ_y ⟨e, he, _⟩ hκ
    have hex : ∃ ε : ℝ, ε ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y ε L = 0 := ⟨e, he⟩
    by_cases h0 : κ_y = 0
    · exact absurd h0 hκ.ne'
    · simp only [ε₀, h0, ↓reduceIte, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
  have hex_bot : ∀ᶠ κ_y : ℝ in atBot,
      ε₀ κ_y ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y (ε₀ κ_y) L = 0 := by
    filter_upwards [eventually_existsUnique_rvDispersionDet_eq_zero_atBot v hF hL hR,
      eventually_lt_atBot (0 : ℝ)] with κ_y ⟨e, he, _⟩ hκ
    have hex : ∃ ε : ℝ, ε ∈ Set.Icc (-R) R ∧ rvDispersionDet v F κ_y ε L = 0 := ⟨e, he⟩
    by_cases h0 : κ_y = 0
    · exact absurd h0 hκ.ne
    · simp only [ε₀, h0, ↓reduceIte, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
  have hmode_of : ∀ κ_y : ℝ, rvDispersionDet v F κ_y (ε₀ κ_y) L = 0 →
      rvDispersionDet v F κ_y (ε₀ κ_y) L = 0 ∧
      IsValleyDiracMode v F κ_y (ε₀ κ_y) L (electricModeSpinor v F κ_y (ε₀ κ_y) L) ∧
      SolvesCovariantDirac F (electricModeWavefunction v F κ_y (ε₀ κ_y) L) ∧
      ∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeSpinor v F κ_y (ε₀ κ_y) L) x = 1 := by
    intro κ_y hdet
    have hM : modeProfileM v F κ_y (ε₀ κ_y) L (xiLower F (ε₀ κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hm := isValleyDiracMode_electricModeSpinor v hF κ_y (ε₀ κ_y) L hM
    exact ⟨hdet, hm.1, hm.2, integral_spinorNormSq_electricModeSpinor v hF κ_y (ε₀ κ_y) hL⟩
  refine ⟨ε₀, hε0, ?_, hex_top.mono fun κ_y h ↦ hmode_of κ_y h.2,
    hex_bot.mono fun κ_y h ↦ hmode_of κ_y h.2,
    tendsto_rvDispersionDet_root_atTop v hF hL hR (hex_top.mono fun _ h ↦ h.1)
      (hex_top.mono fun _ h ↦ h.2),
    tendsto_rvDispersionDet_root_atBot v hF hL hR (hex_bot.mono fun _ h ↦ h.1)
      (hex_bot.mono fun _ h ↦ h.2)⟩
  rw [hε0]
  exact (isValleyDiracMode_zeroKyLadderSpinor_zero v hF hL).1

private lemma spinorNormSq_eq_of_unit_isValleyDiracMode {v : Valley} {F κ_y ε L : ℝ}
    {ψ₁ ψ₂ : ℝ → Fin 2 → ℂ}
    (h₁ : IsValleyDiracMode v F κ_y ε L ψ₁) (h₂ : IsValleyDiracMode v F κ_y ε L ψ₂)
    (h1_norm : ∫ x in (-L / 2)..(L / 2), spinorNormSq ψ₁ x = 1)
    (h2_norm : ∫ x in (-L / 2)..(L / 2), spinorNormSq ψ₂ x = 1) (x : ℝ) :
    spinorNormSq ψ₁ x = spinorNormSq ψ₂ x := by
  obtain ⟨hsol₁, hbc₁_raw⟩ := (isValleyDiracMode_iff _ _ _ _ _ _).mp h₁
  obtain ⟨hsol₂, hbc₂_raw⟩ := (isValleyDiracMode_iff _ _ _ _ _ _).mp h₂
  have h1_ne : ψ₁ ≠ 0 := by intro hz; rw [hz] at h1_norm; simp at h1_norm
  have h2_ne : ψ₂ ≠ 0 := by intro hz; rw [hz] at h2_norm; simp at h2_norm
  have hbc₁ := (satisfiesHardWallBC_iff L ψ₁).mp hbc₁_raw
  have hbc₂ := (satisfiesHardWallBC_iff L ψ₂).mp hbc₂_raw
  have h2_at_ne : ψ₂ (-L / 2) ≠ 0 := fun h0 ↦ h2_ne (hsol₂.eq_zero_of_apply_eq_zero h0)
  have h20_ne : ψ₂ (-L / 2) 0 ≠ 0 := by
    intro h0; apply h2_at_ne; ext i; fin_cases i <;> simp [h0, hbc₂.1]
  let c : ℂ := ψ₁ (-L / 2) 0 / ψ₂ (-L / 2) 0
  have hEq : ψ₁ = fun t ↦ c • ψ₂ t := by
    refine hsol₁.eq_of_apply_eq (hsol₂.smul c) (x₀ := -L / 2) ?_
    ext i; fin_cases i
    · dsimp [c]; simp [div_mul_cancel₀ _ h20_ne]
    · simp [hbc₁.1, hbc₂.1]
  have hc_norm : ‖c‖ ^ 2 = 1 := by
    have hns : spinorNormSq ψ₁ = fun t ↦ ‖c‖ ^ 2 * spinorNormSq ψ₂ t := by
      ext t; rw [hEq]; exact spinorNormSq_smul c ψ₂ t
    rw [hns, intervalIntegral.integral_const_mul, h2_norm, mul_one] at h1_norm
    exact h1_norm
  rw [hEq, spinorNormSq_smul, hc_norm, one_mul]

private lemma isValleyDiracMode_comp_neg_K {F κ_y ε L : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : IsValleyDiracMode .K F κ_y ε L ψ) :
    IsValleyDiracMode .K F (-κ_y) (-ε) L (fun x ↦ ψ (-x)) := by
  obtain ⟨hsol, hbc⟩ := (isValleyDiracMode_iff _ _ _ _ _ _).mp h
  rw [isValleyDiracMode_iff]
  refine ⟨?_, ?_⟩
  · rw [solvesValleyDirac_iff_components]; intro x
    obtain ⟨φA', φB', hdA, hdB, heqA, heqB⟩ :=
      (solvesValleyDirac_iff_components .K F κ_y ε ψ).mp hsol (-x)
    refine ⟨-φA', -φB', ?_, ?_, ?_, ?_⟩
    · simpa [Function.comp_def] using hdA.scomp x (hasDerivAt_neg x)
    · simpa [Function.comp_def] using hdB.scomp x (hasDerivAt_neg x)
    · simp only [Valley.sign_K] at heqA ⊢
      have hre : ((-ε + F * x : ℝ) : ℂ) = -((ε + F * (-x) : ℝ) : ℂ) := by push_cast; ring
      rw [hre]; push_cast at heqA ⊢; linear_combination -heqA
    · simp only [Valley.sign_K] at heqB ⊢
      have hre : ((-ε + F * x : ℝ) : ℂ) = -((ε + F * (-x) : ℝ) : ℂ) := by push_cast; ring
      rw [hre]; push_cast at heqB ⊢; linear_combination -heqB
  · rw [satisfiesHardWallBC_iff] at hbc ⊢
    simpa [neg_div] using And.symm hbc

/-- **Asymptotic left-edge $L^2$ localization of actual $F \neq 0$ eigenmodes in valley
$\mathbf{K}$ as $\kappa_y \to +\infty$** (Section III.C, Fig. 1(b)): for any $F \neq 0$,
$L > 0$, edge strip $0 < \delta \le L$, and any bounded-window root branch
$\varepsilon(\kappa_y) \in [-R, R]$ of `rvDispersionDet .K F κ_y (ε κ_y) L = 0`, the $L^2$ weight
of `electricModeSpinor .K F κ_y (ε κ_y) L` concentrates in $[-L/2, -L/2 + \delta]$. -/
theorem tendsto_left_edge_prob_electricModeSpinor_K {F L R δ : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hδ0 : 0 < δ) (hδL : δ ≤ L) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atTop, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .K F κ_y (ε κ_y) L = 0) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (-L / 2)..(-L / 2 + δ),
          spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x)
      atTop (nhds 1) := by
  let M_R : ℝ := R + |F| * L / 2 + |F| * L
  have hcompl_tendsto : Tendsto (fun κ_y : ℝ ↦
      ∫ x in (-L / 2 + δ)..(L / 2),
        spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x)
      atTop (nhds 0) := by
    have hbound : ∀ᶠ κ_y : ℝ in atTop,
        0 ≤ ∫ x in (-L / 2 + δ)..(L / 2),
          spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x ∧
        ∫ x in (-L / 2 + δ)..(L / 2),
          spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x ≤
          2 * Real.exp (-2 * κ_y * δ) / (1 - Real.exp (-2 * κ_y * L)) +
            (2 * (M_R ^ 4 * L / (2 * κ_y ^ 3)) + M_R ^ 2 / κ_y ^ 2) * 2 := by
      have hK : ∀ᶠ κ_y : ℝ in atTop, 0 < κ_y ∧ M_R ^ 4 * L / (2 * κ_y ^ 3) ≤ 1 / 8 := by
        refine ((eventually_gt_atTop (0 : ℝ)).and
          (eventually_ge_atTop (max 1 (4 * M_R ^ 4 * L)))).mono fun κ_y ⟨hk0, hkm⟩ ↦ ⟨hk0, ?_⟩
        have hk1 : 1 ≤ κ_y := (le_max_left _ _).trans hkm
        have hk2 : 4 * M_R ^ 4 * L ≤ κ_y := (le_max_right _ _).trans hkm
        have hk_sq : 1 ≤ κ_y ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hk_sq (by positivity : 0 ≤ M_R ^ 4 * L)]
      filter_upwards [hmem, hdet, hK] with κ_y hε_mem hε_det ⟨hκ0, hκr⟩
      have hbc : shootB F κ_y (ε κ_y) L (L / 2) = 0 :=
        (shootB_at_half_eq_zero_iff hF κ_y (ε κ_y) L).mpr hε_det
      have hle_dom : -L / 2 ≤ -L / 2 + δ := by linarith
      have hle_dom2 : -L / 2 + δ ≤ L / 2 := by linarith
      refine ⟨intervalIntegral.integral_nonneg hle_dom2 fun x _ ↦ spinorNormSq_nonneg _ x, ?_⟩
      let a := shootA F κ_y (ε κ_y) L; let b := shootB F κ_y (ε κ_y) L
      let N : ℝ := ∫ x in (-L / 2)..(L / 2), ((a x) ^ 2 + (b x) ^ 2)
      have ha_cont := continuous_shootA hF κ_y (ε κ_y) L
      have hb_cont := continuous_shootB hF κ_y (ε κ_y) L
      let φ := shootPhi κ_y L; let Φ2 := shootPhiSqInt κ_y L
      let c := shootProjC F κ_y (ε κ_y) L; let r := shootRem F κ_y (ε κ_y) L
      have hΦ2_pos := shootPhiSqInt_pos hκ0 hL
      have hΦ2_eq := shootPhiSqInt_eq (L := L) hκ0
      obtain ⟨ha_pyth, hb_bd, hr_bd, _⟩ := shootAB_l2_estimates hF hL hκ0 hε_mem hbc
      obtain ⟨hc_pos, hc_lb⟩ := shootAB_c_pos hF hL hκ0 hκr hε_mem hbc
      have hφ_cont := continuous_shootPhi κ_y L
      have hr_cont : Continuous r := continuous_shootRem hF κ_y (ε κ_y) L
      have hIa_le_N : ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 ≤ N :=
        intervalIntegral.integral_mono_on (by linarith)
          ((ha_cont.pow 2).intervalIntegrable (-L / 2) (L / 2))
          (((ha_cont.pow 2).add (hb_cont.pow 2)).intervalIntegrable (-L / 2) (L / 2))
          fun x _ ↦ le_add_of_nonneg_right (sq_nonneg _)
      have hc2Φ_le : c ^ 2 * Φ2 ≤ N := by
        have hr_nn : 0 ≤ ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith : -L / 2 ≤ L / 2) fun x _ ↦ sq_nonneg (r x)
        linarith only [ha_pyth, hIa_le_N, hr_nn]
      have hN_pos : 0 < N := by
        have hmul : 0 < c ^ 2 * Φ2 := mul_pos (sq_pos_of_pos hc_pos) hΦ2_pos
        linarith only [hmul, hc2Φ_le]
      have hshot_mode : IsValleyDiracMode .K F κ_y (ε κ_y) L (shootingSpinor F κ_y (ε κ_y) L) :=
        (isValleyDiracMode_iff _ _ _ _ _ _).mpr
          ⟨solvesValleyDirac_shootingSpinor hF κ_y (ε κ_y) L,
            (satisfiesHardWallBC_iff L _).mpr ⟨by simp [shootingSpinor_at_neg_half hF],
              shootingSpinor_one_eq_zero_of_shootB_eq_zero hF κ_y (ε κ_y) L (L / 2) hbc⟩⟩
      let ψ_norm : ℝ → Fin 2 → ℂ := fun x ↦
        ((1 / Real.sqrt N : ℝ) : ℂ) • shootingSpinor F κ_y (ε κ_y) L x
      have hnorm_unit : ∫ x in (-L / 2)..(L / 2), spinorNormSq ψ_norm x = 1 := by
        have hfun : spinorNormSq ψ_norm = fun x ↦ (1 / N) * ((a x) ^ 2 + (b x) ^ 2) := by
          ext x
          change spinorNormSq (fun t ↦ ((1 / Real.sqrt N : ℝ) : ℂ) •
            shootingSpinor F κ_y (ε κ_y) L t) x = _
          rw [spinorNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
            Real.sq_sqrt hN_pos.le, spinorNormSq_shootingSpinor hF]
          dsimp [a, b]; rw [one_div]
        rw [hfun, intervalIntegral.integral_const_mul, one_div]
        exact inv_mul_cancel₀ hN_pos.ne'
      have hsn_eq : ∀ x : ℝ, spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x =
          ((a x) ^ 2 + (b x) ^ 2) / N := fun x ↦ by
        have hM : modeProfileM .K F κ_y (ε κ_y) L (xiLower F (ε κ_y) L) = 0 := by
          rwa [modeProfileM_xiLower_eq_rvDispersionDet]
        have heq := spinorNormSq_eq_of_unit_isValleyDiracMode
          (isValleyDiracMode_electricModeSpinor .K hF κ_y (ε κ_y) L hM).1
          (hshot_mode.smul _)
          (integral_spinorNormSq_electricModeSpinor .K hF κ_y (ε κ_y) hL) hnorm_unit x
        rw [heq, spinorNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
          Real.sq_sqrt hN_pos.le, spinorNormSq_shootingSpinor hF, inv_mul_eq_div]
      simp_rw [hsn_eq]
      have ha_sq_le : ∀ x : ℝ, (a x) ^ 2 ≤ 2 * (c ^ 2 * (φ x) ^ 2) + 2 * (r x) ^ 2 := fun x ↦ by
        have h : a x = c * φ x + r x := by
          rw [show r x = a x - c * φ x from shootRem_apply F κ_y (ε κ_y) L x]; ring
        rw [h]; nlinarith [sq_nonneg (c * φ x - r x)]
      have hint_compl_φ : ∫ x in (-L / 2 + δ)..(L / 2), (φ x) ^ 2 ≤
          Real.exp (-2 * κ_y * δ) / (2 * κ_y) := by
        have hd : ∀ x ∈ Set.uIcc (-L / 2 + δ) (L / 2),
            HasDerivAt (fun t ↦ -Real.exp (-2 * κ_y * (t + L / 2)) / (2 * κ_y))
              ((φ x) ^ 2) x := fun x _ ↦ by
          have hlin : HasDerivAt (fun t ↦ -2 * κ_y * (t + L / 2)) (-2 * κ_y) x := by
            simpa using ((hasDerivAt_id x).add_const (L / 2)).const_mul (-2 * κ_y)
          refine (hlin.exp.neg.div_const (2 * κ_y)).congr_deriv ?_
          have hsq : Real.exp (-2 * κ_y * (x + L / 2)) = (φ x) ^ 2 := by
            rw [show φ x = Real.exp (-κ_y * (x + L / 2)) from shootPhi_apply κ_y L x,
              ← Real.exp_nat_mul]
            congr 1; ring
          rw [hsq]; field_simp [hκ0.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((hφ_cont.pow 2).intervalIntegrable _ _)]
        rw [show -L / 2 + δ + L / 2 = δ by ring]
        simp only [neg_div]
        linarith [div_pos (Real.exp_pos (-2 * κ_y * (L / 2 + L / 2))) (by positivity : 0 < 2 * κ_y)]
      have hcompl_le : (∫ x in (-L / 2 + δ)..(L / 2), ((a x) ^ 2 + (b x) ^ 2)) ≤
          2 * c ^ 2 * (∫ x in (-L / 2 + δ)..(L / 2), (φ x) ^ 2) +
            2 * (∫ x in (-L / 2)..(L / 2), (r x) ^ 2) +
            (∫ x in (-L / 2)..(L / 2), (b x) ^ 2) := by
        have hi_phi : IntervalIntegrable (fun x ↦ 2 * c ^ 2 * (φ x) ^ 2)
            volume (-L / 2 + δ) (L / 2) :=
          (continuous_const.mul (hφ_cont.pow 2)).intervalIntegrable _ _
        have hi_r : IntervalIntegrable (fun x ↦ 2 * (r x) ^ 2) volume (-L / 2 + δ) (L / 2) :=
          (continuous_const.mul (hr_cont.pow 2)).intervalIntegrable _ _
        have hi_b : IntervalIntegrable (fun x ↦ (b x) ^ 2) volume (-L / 2 + δ) (L / 2) :=
          (hb_cont.pow 2).intervalIntegrable _ _
        have h1 : (∫ x in (-L / 2 + δ)..(L / 2), ((a x) ^ 2 + (b x) ^ 2)) ≤
            ∫ x in (-L / 2 + δ)..(L / 2), (2 * c ^ 2 * (φ x) ^ 2 + 2 * (r x) ^ 2 + (b x) ^ 2) :=
          intervalIntegral.integral_mono_on hle_dom2
            (((ha_cont.pow 2).add (hb_cont.pow 2)).intervalIntegrable _ _)
            ((hi_phi.add hi_r).add hi_b) fun x _ ↦ by linarith [ha_sq_le x]
        rw [intervalIntegral.integral_add (hi_phi.add hi_r) hi_b,
          intervalIntegral.integral_add hi_phi hi_r,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
        have hr_sub : (∫ x in (-L / 2 + δ)..(L / 2), (r x) ^ 2) ≤
            (∫ x in (-L / 2)..(L / 2), (r x) ^ 2) :=
          intervalIntegral.integral_mono_interval hle_dom hle_dom2 le_rfl
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((hr_cont.pow 2).intervalIntegrable _ _)
        have hb_sub : (∫ x in (-L / 2 + δ)..(L / 2), (b x) ^ 2) ≤
            (∫ x in (-L / 2)..(L / 2), (b x) ^ 2) :=
          intervalIntegral.integral_mono_interval hle_dom hle_dom2 le_rfl
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((hb_cont.pow 2).intervalIntegrable _ _)
        linarith only [h1, hr_sub, hb_sub]
      rw [intervalIntegral.integral_div, div_le_iff₀ hN_pos]
      have hterm1 : 2 * c ^ 2 * (∫ x in (-L / 2 + δ)..(L / 2), (φ x) ^ 2) ≤
          (2 * Real.exp (-2 * κ_y * δ) / (1 - Real.exp (-2 * κ_y * L))) * N := by
        have h1e_pos : 0 < 1 - Real.exp (-2 * κ_y * L) := by
          linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -2 * κ_y * L < 0)]
        have hdiv_eq : 2 * Real.exp (-2 * κ_y * δ) / (1 - Real.exp (-2 * κ_y * L)) * (c ^ 2 * Φ2) =
            2 * c ^ 2 * (Real.exp (-2 * κ_y * δ) / (2 * κ_y)) := by
          have h1e_ne' : 1 - Real.exp (-(2 * κ_y * L)) ≠ 0 := by
            simpa only [neg_mul] using h1e_pos.ne'
          dsimp [Φ2]; rw [hΦ2_eq]; field_simp [hκ0.ne', h1e_pos.ne', h1e_ne']
        calc 2 * c ^ 2 * (∫ x in (-L / 2 + δ)..(L / 2), (φ x) ^ 2)
            ≤ 2 * c ^ 2 * (Real.exp (-2 * κ_y * δ) / (2 * κ_y)) :=
              mul_le_mul_of_nonneg_left hint_compl_φ (by positivity)
          _ = (2 * Real.exp (-2 * κ_y * δ) / (1 - Real.exp (-2 * κ_y * L))) * (c ^ 2 * Φ2) :=
              hdiv_eq.symm
          _ ≤ (2 * Real.exp (-2 * κ_y * δ) / (1 - Real.exp (-2 * κ_y * L))) * N :=
              mul_le_mul_of_nonneg_left hc2Φ_le (by positivity)
      have hterm2 : 2 * (∫ x in (-L / 2)..(L / 2), (r x) ^ 2) +
          (∫ x in (-L / 2)..(L / 2), (b x) ^ 2) ≤
          ((2 * (M_R ^ 4 * L / (2 * κ_y ^ 3)) + M_R ^ 2 / κ_y ^ 2) * 2) * N := by
        have hIa_le : (∫ x in (-L / 2)..(L / 2), (a x) ^ 2) ≤ 2 * N := by
          linarith only [hc_lb, hc2Φ_le]
        calc 2 * (∫ x in (-L / 2)..(L / 2), (r x) ^ 2) + (∫ x in (-L / 2)..(L / 2), (b x) ^ 2)
            ≤ 2 * ((M_R ^ 4 * L / (2 * κ_y ^ 3)) * (∫ x in (-L / 2)..(L / 2), (a x) ^ 2)) +
              (M_R ^ 2 / κ_y ^ 2) * (∫ x in (-L / 2)..(L / 2), (a x) ^ 2) := by
              gcongr
          _ = (2 * (M_R ^ 4 * L / (2 * κ_y ^ 3)) + M_R ^ 2 / κ_y ^ 2) *
              (∫ x in (-L / 2)..(L / 2), (a x) ^ 2) := by ring
          _ ≤ (2 * (M_R ^ 4 * L / (2 * κ_y ^ 3)) + M_R ^ 2 / κ_y ^ 2) * (2 * N) := by gcongr
          _ = ((2 * (M_R ^ 4 * L / (2 * κ_y ^ 3)) + M_R ^ 2 / κ_y ^ 2) * 2) * N := by ring
      linarith only [hcompl_le, hterm1, hterm2]
    have ht_exp1 : Tendsto (fun κ_y : ℝ ↦
        2 * Real.exp (-2 * κ_y * δ) / (1 - Real.exp (-2 * κ_y * L)))
        atTop (nhds ((2 * 0) / (1 - 0))) := by
      refine Tendsto.div ?_ ?_ (by norm_num)
      · exact tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * δ < 0)).congr
            fun x ↦ by dsimp; ring))
      · exact tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * L < 0)).congr
            fun x ↦ by dsimp; ring))
    have ht_poly : Tendsto (fun κ_y : ℝ ↦
        (2 * (M_R ^ 4 * L / (2 * κ_y ^ 3)) + M_R ^ 2 / κ_y ^ 2) * 2) atTop (nhds 0) := by
      have h3 : Tendsto (fun κ_y : ℝ ↦ M_R ^ 4 * L / (2 * κ_y ^ 3)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num))
      have h2 : Tendsto (fun κ_y : ℝ ↦ M_R ^ 2 / κ_y ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using ((h3.const_mul 2).add h2).mul_const 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht_exp1.add ht_poly)
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hsplit : ∀ κ_y : ℝ,
      ∫ x in (-L / 2)..(-L / 2 + δ),
        spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x =
      1 - ∫ x in (-L / 2 + δ)..(L / 2),
        spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x := fun κ_y ↦ by
    have hint := intervalIntegrable_spinorNormSq_electricModeSpinor .K F κ_y (ε κ_y) L
    have hs1 : Set.uIcc (-L / 2) (-L / 2 + δ) ⊆ Set.uIcc (-L / 2) (L / 2) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hs2 : Set.uIcc (-L / 2 + δ) (L / 2) ⊆ Set.uIcc (-L / 2) (L / 2) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hs1) (hint.mono_set hs2)
    rw [integral_spinorNormSq_electricModeSpinor .K hF κ_y (ε κ_y) hL] at h1
    linarith
  simp_rw [hsplit]
  simpa using tendsto_const_nhds.sub hcompl_tendsto

/-- **Asymptotic right-edge $L^2$ localization of actual $F \neq 0$ eigenmodes in valley
$\mathbf{K}$ as $\kappa_y \to -\infty$** (Section III.C, Fig. 1(b)). -/
theorem tendsto_right_edge_prob_electricModeSpinor_K {F L R δ : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hδ0 : 0 < δ) (hδL : δ ≤ L) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atBot, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atBot, rvDispersionDet .K F κ_y (ε κ_y) L = 0) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (L / 2 - δ)..(L / 2),
          spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x)
      atBot (nhds 1) := by
  let ε' : ℝ → ℝ := fun κ_y ↦ -ε (-κ_y)
  have hmem' : ∀ᶠ κ_y : ℝ in atTop, ε' κ_y ∈ Set.Icc (-R) R :=
    (tendsto_neg_atTop_atBot.eventually hmem).mono fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hdet' : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .K F κ_y (ε' κ_y) L = 0 :=
    (tendsto_neg_atTop_atBot.eventually hdet).mono fun κ_y h ↦ by
      have hneg := rvDispersionDet_neg_ky_neg_energy .K F (-κ_y) (ε (-κ_y)) L
      rw [neg_neg] at hneg
      dsimp [ε']; rw [hneg, h, neg_zero]
  have ht := (tendsto_left_edge_prob_electricModeSpinor_K hF hL hδ0 hδL hmem' hdet').comp
    tendsto_neg_atBot_atTop
  have heq : ∀ᶠ κ_y : ℝ in atBot,
      ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) x =
      ∫ x in (-L / 2)..(-L / 2 + δ),
        spinorNormSq (electricModeSpinor .K F (-κ_y) (ε' (-κ_y)) L) x := by
    filter_upwards [hdet] with κ_y h
    have hM1 : modeProfileM .K F κ_y (ε κ_y) L (xiLower F (ε κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hdet_neg : rvDispersionDet .K F (-κ_y) (-ε κ_y) L = 0 := by
      rw [rvDispersionDet_neg_ky_neg_energy, h, neg_zero]
    have hM2 : modeProfileM .K F (-κ_y) (-ε κ_y) L (xiLower F (-ε κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hm1 := (isValleyDiracMode_electricModeSpinor .K hF κ_y (ε κ_y) L hM1).1
    have hm2 := (isValleyDiracMode_electricModeSpinor .K hF (-κ_y) (-ε κ_y) L hM2).1
    have hnorm1 := integral_spinorNormSq_electricModeSpinor .K hF κ_y (ε κ_y) hL
    have hnorm2 := integral_spinorNormSq_electricModeSpinor .K hF (-κ_y) (-ε κ_y) hL
    have hm1_flip := isValleyDiracMode_comp_neg_K hm1
    have hnorm1_flip : ∫ x in (-L / 2)..(L / 2),
        spinorNormSq (fun t ↦ electricModeSpinor .K F κ_y (ε κ_y) L (-t)) x = 1 := by
      have hc := intervalIntegral.integral_comp_neg
        (fun t ↦ spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) t) (a := -L / 2) (b := L / 2)
      rw [show (-(L / 2) : ℝ) = -L / 2 by ring, show (-(-L / 2) : ℝ) = L / 2 by ring] at hc
      have heq_f : (fun t ↦ spinorNormSq (fun s ↦ electricModeSpinor .K F κ_y (ε κ_y) L (-s)) t) =
          fun t ↦ spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) (-t) :=
        funext fun _ ↦ by rw [spinorNormSq_def, spinorNormSq_def]
      rw [heq_f, hc, hnorm1]
    have hpt : ∀ x : ℝ, spinorNormSq (electricModeSpinor .K F (-κ_y) (ε' (-κ_y)) L) x =
        spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) (-x) := fun x ↦ by
      dsimp [ε']; rw [neg_neg]
      exact (spinorNormSq_eq_of_unit_isValleyDiracMode hm2 hm1_flip hnorm2 hnorm1_flip x).trans
        (by rw [spinorNormSq_def, spinorNormSq_def])
    simp_rw [hpt]
    have hc := intervalIntegral.integral_comp_neg
      (fun t ↦ spinorNormSq (electricModeSpinor .K F κ_y (ε κ_y) L) t)
      (a := -L / 2) (b := -L / 2 + δ)
    rw [show -(-L / 2 + δ) = L / 2 - δ by ring, show -(-L / 2) = L / 2 by ring] at hc
    exact hc.symm
  exact ht.congr' (Filter.EventuallyEq.symm heq)

/-- **Asymptotic left-edge $L^2$ localization of actual $F \neq 0$ eigenmodes in valley
$\mathbf{K}'$ as $\kappa_y \to -\infty$** (Section III.C, Fig. 1(b)). -/
theorem tendsto_left_edge_prob_electricModeSpinor_KPrime {F L R δ : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hδ0 : 0 < δ) (hδL : δ ≤ L) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atBot, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atBot, rvDispersionDet .KPrime F κ_y (ε κ_y) L = 0) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (-L / 2)..(-L / 2 + δ),
          spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) x)
      atBot (nhds 1) := by
  let ε' : ℝ → ℝ := fun κ_y ↦ ε (-κ_y)
  have hmem' : ∀ᶠ κ_y : ℝ in atTop, ε' κ_y ∈ Set.Icc (-R) R :=
    tendsto_neg_atTop_atBot.eventually hmem
  have hdet' : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .K F κ_y (ε' κ_y) L = 0 :=
    (tendsto_neg_atTop_atBot.eventually hdet).mono fun κ_y h ↦ by
      have hfl := rvDispersionDet_flip_neg_energy .KPrime F (-κ_y) (ε (-κ_y)) L
      rw [Valley.flip_KPrime, h, map_zero, neg_zero] at hfl
      have hneg := rvDispersionDet_neg_ky_neg_energy .K F (-κ_y) (-ε (-κ_y)) L
      rw [neg_neg, neg_neg, hfl, neg_zero] at hneg
      exact hneg
  have ht := (tendsto_left_edge_prob_electricModeSpinor_K hF hL hδ0 hδL hmem' hdet').comp
    tendsto_neg_atBot_atTop
  have heq : ∀ᶠ κ_y : ℝ in atBot,
      ∫ x in (-L / 2)..(-L / 2 + δ), spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) x =
      ∫ x in (-L / 2)..(-L / 2 + δ),
        spinorNormSq (electricModeSpinor .K F (-κ_y) (ε' (-κ_y)) L) x := by
    filter_upwards [hdet] with κ_y h
    have hM1 : modeProfileM .KPrime F κ_y (ε κ_y) L (xiLower F (ε κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hfl := rvDispersionDet_flip_neg_energy .KPrime F κ_y (ε κ_y) L
    rw [Valley.flip_KPrime, h, map_zero, neg_zero] at hfl
    have hdet2 : rvDispersionDet .K F (-κ_y) (ε κ_y) L = 0 := by
      have hn := rvDispersionDet_neg_ky_neg_energy .K F (-κ_y) (ε κ_y) L
      rw [neg_neg, hfl, eq_comm, neg_eq_zero] at hn
      exact hn
    have hM2 : modeProfileM .K F (-κ_y) (ε κ_y) L (xiLower F (ε κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hm1 := (isValleyDiracMode_electricModeSpinor .KPrime hF κ_y (ε κ_y) L hM1).1
    have hm2 := (isValleyDiracMode_electricModeSpinor .K hF (-κ_y) (ε κ_y) L hM2).1
    have hnorm1 := integral_spinorNormSq_electricModeSpinor .KPrime hF κ_y (ε κ_y) hL
    have hnorm2 := integral_spinorNormSq_electricModeSpinor .K hF (-κ_y) (ε κ_y) hL
    have hm1_eq : IsValleyDiracMode .K F (-κ_y) (ε κ_y) L
        (electricModeSpinor .KPrime F κ_y (ε κ_y) L) := by
      simpa only [Valley.flip_KPrime] using
        (isValleyDiracMode_flip_neg_iff .KPrime F κ_y (ε κ_y) L _).mpr hm1
    have hpt : ∀ x : ℝ, spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) x =
        spinorNormSq (electricModeSpinor .K F (-κ_y) (ε' (-κ_y)) L) x := fun x ↦ by
      dsimp [ε']; rw [neg_neg]
      exact spinorNormSq_eq_of_unit_isValleyDiracMode hm1_eq hm2 hnorm1 hnorm2 x
    simp_rw [hpt]
  exact ht.congr' (Filter.EventuallyEq.symm heq)

/-- **Asymptotic right-edge $L^2$ localization of actual $F \neq 0$ eigenmodes in valley
$\mathbf{K}'$ as $\kappa_y \to +\infty$** (Section III.C, Fig. 1(b)). -/
theorem tendsto_right_edge_prob_electricModeSpinor_KPrime {F L R δ : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hδ0 : 0 < δ) (hδL : δ ≤ L) {ε : ℝ → ℝ}
    (hmem : ∀ᶠ κ_y : ℝ in atTop, ε κ_y ∈ Set.Icc (-R) R)
    (hdet : ∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .KPrime F κ_y (ε κ_y) L = 0) :
    Tendsto (fun κ_y : ℝ ↦
        ∫ x in (L / 2 - δ)..(L / 2),
          spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) x)
      atTop (nhds 1) := by
  let ε' : ℝ → ℝ := fun κ_y ↦ -ε (-κ_y)
  have hmem' : ∀ᶠ κ_y : ℝ in atBot, ε' κ_y ∈ Set.Icc (-R) R :=
    (tendsto_neg_atBot_atTop.eventually hmem).mono fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hdet' : ∀ᶠ κ_y : ℝ in atBot, rvDispersionDet .KPrime F κ_y (ε' κ_y) L = 0 :=
    (tendsto_neg_atBot_atTop.eventually hdet).mono fun κ_y h ↦ by
      have hneg := rvDispersionDet_neg_ky_neg_energy .KPrime F (-κ_y) (ε (-κ_y)) L
      rw [neg_neg] at hneg
      dsimp [ε']; rw [hneg, h, neg_zero]
  have ht := (tendsto_left_edge_prob_electricModeSpinor_KPrime hF hL hδ0 hδL hmem' hdet').comp
    tendsto_neg_atTop_atBot
  have heq : ∀ᶠ κ_y : ℝ in atTop,
      ∫ x in (L / 2 - δ)..(L / 2), spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) x =
      ∫ x in (-L / 2)..(-L / 2 + δ),
        spinorNormSq (electricModeSpinor .KPrime F (-κ_y) (ε' (-κ_y)) L) x := by
    filter_upwards [hdet] with κ_y h
    have hM1 : modeProfileM .KPrime F κ_y (ε κ_y) L (xiLower F (ε κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hdet_neg : rvDispersionDet .KPrime F (-κ_y) (-ε κ_y) L = 0 := by
      rw [rvDispersionDet_neg_ky_neg_energy, h, neg_zero]
    have hM2 : modeProfileM .KPrime F (-κ_y) (-ε κ_y) L (xiLower F (-ε κ_y) L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    have hm1 := (isValleyDiracMode_electricModeSpinor .KPrime hF κ_y (ε κ_y) L hM1).1
    have hm2 := (isValleyDiracMode_electricModeSpinor .KPrime hF (-κ_y) (-ε κ_y) L hM2).1
    have hnorm1 := integral_spinorNormSq_electricModeSpinor .KPrime hF κ_y (ε κ_y) hL
    have hnorm2 := integral_spinorNormSq_electricModeSpinor .KPrime hF (-κ_y) (-ε κ_y) hL
    have hm1_K : IsValleyDiracMode .K F (-κ_y) (ε κ_y) L
        (electricModeSpinor .KPrime F κ_y (ε κ_y) L) := by
      simpa only [Valley.flip_KPrime] using
        (isValleyDiracMode_flip_neg_iff .KPrime F κ_y (ε κ_y) L _).mpr hm1
    have hm1_flip : IsValleyDiracMode .KPrime F (-κ_y) (-ε κ_y) L
        (fun x ↦ electricModeSpinor .KPrime F κ_y (ε κ_y) L (-x)) := by
      have h1 := isValleyDiracMode_comp_neg_K hm1_K
      rw [neg_neg] at h1
      have h2 := (isValleyDiracMode_flip_neg_iff .KPrime F (-κ_y) (-ε κ_y) L
        (fun x ↦ electricModeSpinor .KPrime F κ_y (ε κ_y) L (-x))).mp
      rw [Valley.flip_KPrime, neg_neg] at h2
      exact h2 h1
    have hnorm1_flip : ∫ x in (-L / 2)..(L / 2),
        spinorNormSq (fun t ↦ electricModeSpinor .KPrime F κ_y (ε κ_y) L (-t)) x = 1 := by
      have hc := intervalIntegral.integral_comp_neg
        (fun t ↦ spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) t)
        (a := -L / 2) (b := L / 2)
      rw [show (-(L / 2) : ℝ) = -L / 2 by ring, show (-(-L / 2) : ℝ) = L / 2 by ring] at hc
      have heq_f : (fun t ↦ spinorNormSq
          (fun s ↦ electricModeSpinor .KPrime F κ_y (ε κ_y) L (-s)) t) =
          fun t ↦ spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) (-t) :=
        funext fun _ ↦ by rw [spinorNormSq_def, spinorNormSq_def]
      rw [heq_f, hc, hnorm1]
    have hpt : ∀ x : ℝ, spinorNormSq (electricModeSpinor .KPrime F (-κ_y) (ε' (-κ_y)) L) x =
        spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) (-x) := fun x ↦ by
      dsimp [ε']; rw [neg_neg]
      exact (spinorNormSq_eq_of_unit_isValleyDiracMode hm2 hm1_flip hnorm2 hnorm1_flip x).trans
        (by rw [spinorNormSq_def, spinorNormSq_def])
    simp_rw [hpt]
    have hc := intervalIntegral.integral_comp_neg
      (fun t ↦ spinorNormSq (electricModeSpinor .KPrime F κ_y (ε κ_y) L) t)
      (a := -L / 2) (b := -L / 2 + δ)
    rw [show -(-L / 2 + δ) = L / 2 - δ by ring, show -(-L / 2) = L / 2 by ring] at hc
    exact hc.symm
  exact ht.congr' (Filter.EventuallyEq.symm heq)

/-- **Erratum 6 counterexample (`manuscript.tex`, Section III.C, line 429)**: line 429 summarizes
that in valley $\mathbf{K}$ the $n = 0$ band changes from $+FL/2$ to $-FL/2$ as $\kappa_y$
increases from $-\infty$ to $+\infty$ (and conversely in $\mathbf{K}'$). At $F = 1 \neq 0$,
$L = 2 > 0$ (where $FL/2 = 1$ and $-FL/2 = -1$), for all sufficiently large $\kappa_y > 0$ no
dispersion root exists in $[-2, 0]$ (near $-FL/2 = -1$), and any bounded-window branch
$\varepsilon(\kappa_y) \in [-2, 2]$ of `rvDispersionDet .K 1 κ_y (ε κ_y) 2 = 0` converges to
$+1 = +FL/2$ (never $-1 = -FL/2$) as $\kappa_y \to +\infty$, and to $-1 = -FL/2$ (never $+1$) as
$\kappa_y \to -\infty$. -/
theorem erratum_chiralAnomaly_band_sign_K_valley :
    (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 2 ∧
      (∀ᶠ κ_y : ℝ in atTop, ∀ ε ∈ Set.Icc (-2 : ℝ) 0, rvDispersionDet .K 1 κ_y ε 2 ≠ 0) ∧
      (∀ ε : ℝ → ℝ,
        (∀ᶠ κ_y : ℝ in atTop, ε κ_y ∈ Set.Icc (-2 : ℝ) 2) →
        (∀ᶠ κ_y : ℝ in atTop, rvDispersionDet .K 1 κ_y (ε κ_y) 2 = 0) →
        Tendsto ε atTop (nhds 1) ∧ ¬ Tendsto ε atTop (nhds (-1))) ∧
      (∀ ε : ℝ → ℝ,
        (∀ᶠ κ_y : ℝ in atBot, ε κ_y ∈ Set.Icc (-2 : ℝ) 2) →
        (∀ᶠ κ_y : ℝ in atBot, rvDispersionDet .K 1 κ_y (ε κ_y) 2 = 0) →
        Tendsto ε atBot (nhds (-1)) ∧ ¬ Tendsto ε atBot (nhds 1)) := by
  have hR : |(1 : ℝ)| * 2 / 2 < 2 := by norm_num
  refine ⟨one_ne_zero, by norm_num, ?_, ?_, ?_⟩
  · have hsign := shootB_right_sign_estimate (F := 1) (L := 2) (R := 2) (δ := 1)
      one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    refine hsign.mono fun κ_y ⟨_, hneg_est⟩ ε hε hdet ↦ ?_
    have hb0 : shootB 1 κ_y ε 2 (2 / 2) = 0 :=
      (shootB_at_half_eq_zero_iff one_ne_zero κ_y ε 2).mpr hdet
    have hlt := hneg_est ε ⟨by linarith [hε.1], by linarith [hε.2]⟩ (by linarith [hε.2])
    exact hlt.ne hb0
  · intro ε hmem hdet
    have ht : Tendsto ε atTop (nhds 1) := by
      simpa using tendsto_rvDispersionDet_root_atTop .K one_ne_zero (by norm_num : (0 : ℝ) < 2) hR
        hmem hdet
    refine ⟨ht, fun hneg ↦ ?_⟩
    have := tendsto_nhds_unique ht hneg
    norm_num at this
  · intro ε hmem hdet
    have ht : Tendsto ε atBot (nhds (-1)) := by
      simpa using tendsto_rvDispersionDet_root_atBot .K one_ne_zero (by norm_num : (0 : ℝ) < 2) hR
        hmem hdet
    refine ⟨ht, fun hpos ↦ ?_⟩
    have := tendsto_nhds_unique ht hpos
    norm_num at this

end Papers.arxiv_2409_04595

end
