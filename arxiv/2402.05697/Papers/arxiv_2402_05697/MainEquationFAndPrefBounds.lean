module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationGreenKernelBound
public import Papers.arxiv_2402_05697.MainEquationTransfer

/-!
# Prefix Green-Kernel Bounds, Difference Estimates, and Uniform Bound on `scaledFLeft`

This module proves the uniform `ℓ^∞(V)` bound on the rescaled right-hand side `scaledFLeft`
over `[0, b]`, together with the finite-prefix/tail Green-kernel estimates and Cauchy difference
bounds on `greenKernelDEvalLeft` used in `MainEquationBounds` for Eq. `(3.4)` of V. A. Yurko,
*"Global Solution of the Inverse Spectral Problem for Differential Operators on a Finite Interval
with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `rho_tail_closedBall`: `P.rho k ∈ closedBall (P.rhot k) (1 / 4)` for `k ≥ K_s`.
* `phi_and_deriv_pref_bound`: uniform bounds on `φ(ρ_n², x)` and `φ'(ρ_n², x)` for `n < K_s`.
* `greenKernelDEvalLeft_rho_pref_ball_bound`: mixed prefix-tail Green-kernel bound on `[0, b]`.
* `scaledFLeft_uniform_bound`: uniform bound `‖scaledFLeft L₀ ... u x‖ ≤ C` on `[0, b]`.
* `greenKernelDEvalLeft_diff_fst`, `greenKernelDEvalLeft_diff_snd`,
  `greenKernelDEvalLeft_mixed_diff`: Cauchy first- and second-difference bounds on `[0, b]`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 360–398: rescaled
  estimates and Eq. `(3.4)` on `[0, b]`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

private lemma pair_lam_eq {L Ltilde : JumpSturmLiouville} (P : SpectralPairing L Ltilde) :
    (fun k ↦ P.rho k ^ 2) = P.lam :=
  funext P.rho_sq

private lemma pair_lamt_eq {L Ltilde : JumpSturmLiouville} (P : SpectralPairing L Ltilde) :
    (fun k ↦ P.rhot k ^ 2) = P.lamt :=
  funext P.rhot_sq

/-- Tail disk containment `P.rho k ∈ closedBall (P.rhot k) (1 / 4)` for `k ≥ K_s`. -/
theorem rho_tail_closedBall {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) :
    ∃ K_s : ℕ, ∀ k ≥ K_s, P.rho k ∈ closedBall (P.rhot k) (1 / 4) := by
  obtain ⟨C_ρ, hC_ρ, hrho⟩ := rho_sub_rhot_asymp hb ha₁ ha₂ hd₁ hT P
  refine ⟨Nat.ceil (4 * C_ρ) + 1, fun k hk ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  calc
    ‖P.rho k - P.rhot k‖ ≤ C_ρ / ((k : ℝ) + 1) := hrho k
    _ ≤ C_ρ / (4 * C_ρ + 1) := by
          by_cases hC0 : C_ρ = 0
          · simp [hC0]
          · have hC_pos : 0 < C_ρ := lt_of_le_of_ne hC_ρ (Ne.symm hC0)
            have hk_ge : 4 * C_ρ + 1 ≤ (k : ℝ) + 1 := by
              have hceil : (Nat.ceil (4 * C_ρ) : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (by omega : Nat.ceil (4 * C_ρ) ≤ k)
              linarith only [Nat.le_ceil (4 * C_ρ), hceil]
            exact div_le_div_of_nonneg_left hC_ρ (by positivity) hk_ge
    _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hC_ρ]

/-- Uniform prefix bounds on `L₀.phiLeft (P.rho n ^ 2) x` and `L₀.phiDerivLeft (P.rho n ^ 2) x`
for `n < K_s` and `x ∈ Icc 0 L₀.b`. -/
theorem phi_and_deriv_pref_bound {L Ltilde L₀ : JumpSturmLiouville} [IsRegularJumpSL L₀]
    (P : SpectralPairing L Ltilde) (K_s : ℕ) :
    ∃ M_φ ≥ (0 : ℝ), ∃ M_φ' ≥ (0 : ℝ), ∀ n < K_s, ∀ x ∈ Icc 0 L₀.b,
      ‖L₀.phiLeft (P.rho n ^ 2) x‖ ≤ M_φ ∧ ‖L₀.phiDerivLeft (P.rho n ^ 2) x‖ ≤ M_φ' := by
  let F₀ := canonicalBirkhoffSectorFSS L₀
  obtain ⟨C_φ, hC_φ, hphi⟩ := phi_expGrowth_bound_left L₀ F₀
  obtain ⟨C_φ', hC_φ', hphi'⟩ := phiDeriv_expGrowth_bound_left L₀ F₀
  set R_p : ℝ :=
    max 1 ((Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ ‖P.rho j‖))
  have hR_p : 1 ≤ R_p := le_max_left _ _
  set M_φ : ℝ := C_φ * Real.exp (R_p * ‖L₀.a₁‖ * L₀.b)
  set M_q : ℝ := (∫ t in (0 : ℝ)..L₀.b, ‖L₀.q t‖) + L₀.b * ‖L₀.a₁‖ ^ 2
  set M_small : ℝ := ‖L₀.h‖ + C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) * M_q
  set M_big : ℝ := C_φ' * R_p * Real.exp (R_p * ‖L₀.a₁‖ * L₀.b)
  have hMq_nn : 0 ≤ M_q :=
    add_nonneg (intervalIntegral.integral_nonneg L₀.hb_pos.le fun _ _ ↦ norm_nonneg _)
      (mul_nonneg L₀.hb_pos.le (sq_nonneg _))
  have hM_φ : 0 ≤ M_φ := mul_nonneg hC_φ.le (Real.exp_pos _).le
  have hM_small : 0 ≤ M_small :=
    add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC_φ.le (Real.exp_pos _).le) hMq_nn)
  have hM_big : 0 ≤ M_big :=
    mul_nonneg (mul_nonneg hC_φ'.le (zero_le_one.trans hR_p)) (Real.exp_pos _).le
  refine ⟨M_φ, hM_φ, max M_small M_big, le_trans hM_small (le_max_left _ _), fun n hn x hx ↦ ?_⟩
  have hn_le : ‖P.rho n‖ ≤ R_p :=
    (Finset.le_sup' (fun j ↦ ‖P.rho j‖) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hexp_n : ∀ t ∈ Icc 0 L₀.b, ‖expGrowthE L₀.a₁ (P.rho n) t‖ ≤
      Real.exp (R_p * ‖L₀.a₁‖ * L₀.b) := fun t ht ↦ by
    rw [norm_expGrowthE]
    refine Real.exp_le_exp.mpr ?_
    have him : |(P.rho n * L₀.a₁).im| ≤ R_p * ‖L₀.a₁‖ :=
      (Complex.abs_im_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hn_le (norm_nonneg _))
    exact mul_le_mul him ht.2 ht.1 (mul_nonneg (zero_le_one.trans hR_p) (norm_nonneg _))
  refine ⟨(hphi (P.rho n) x hx).trans (mul_le_mul_of_nonneg_left (hexp_n x hx) hC_φ.le), ?_⟩
  by_cases hn1 : 1 ≤ ‖P.rho n‖
  · calc
      ‖L₀.phiDerivLeft (P.rho n ^ 2) x‖
          ≤ C_φ' * ‖P.rho n‖ * ‖expGrowthE L₀.a₁ (P.rho n) x‖ := hphi' (P.rho n) hn1 x hx
      _ ≤ C_φ' * R_p * Real.exp (R_p * ‖L₀.a₁‖ * L₀.b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_le hC_φ'.le) (hexp_n x hx) (norm_nonneg _)
            (mul_nonneg hC_φ'.le (zero_le_one.trans hR_p))
      _ ≤ max M_small M_big := le_max_right _ _
  · push Not at hn1
    have hode := (L₀.phi_isJumpODESol (P.rho n ^ 2)).1
    have hint := hode.2.2.2 x hx
    rw [L₀.phiDerivLeft_zero] at hint
    have heq : L₀.phiDerivLeft (P.rho n ^ 2) x =
        L₀.h + ∫ t in (0 : ℝ)..x,
          (L₀.q t - P.rho n ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (P.rho n ^ 2) t := by
      linear_combination hint
    have hsub : Icc 0 x ⊆ Icc 0 L₀.b := Icc_subset_Icc le_rfl hx.2
    have hq_cx : IntervalIntegrable L₀.q volume 0 x :=
      L₀.hq_int_left.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le L₀.hb_pos.le]; exact hsub)
    have hphi_u : ContinuousOn (L₀.phiLeft (P.rho n ^ 2)) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]; exact hode.1.mono hsub
    have hf_int : IntervalIntegrable
        (fun t ↦ (L₀.q t - P.rho n ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (P.rho n ^ 2) t) volume 0 x :=
      (hq_cx.sub intervalIntegrable_const).mul_continuousOn hphi_u
    have hbound_t : ∀ t ∈ Icc 0 x,
        ‖(L₀.q t - P.rho n ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (P.rho n ^ 2) t‖ ≤
          (‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2) * (C_φ * Real.exp (‖L₀.a₁‖ * L₀.b)) := fun t ht ↦ by
      have ht_b : t ∈ Icc 0 L₀.b := hsub ht
      have hqt : ‖L₀.q t - P.rho n ^ 2 * L₀.a₁ ^ 2‖ ≤ ‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2 := by
        calc
          ‖L₀.q t - P.rho n ^ 2 * L₀.a₁ ^ 2‖ ≤ ‖L₀.q t‖ + ‖P.rho n ^ 2 * L₀.a₁ ^ 2‖ :=
            norm_sub_le _ _
          _ = ‖L₀.q t‖ + ‖P.rho n‖ ^ 2 * ‖L₀.a₁‖ ^ 2 := by rw [norm_mul, norm_pow, norm_pow]
          _ ≤ ‖L₀.q t‖ + 1 * ‖L₀.a₁‖ ^ 2 := by
            gcongr; exact (sq_le_one_iff₀ (norm_nonneg _)).mpr hn1.le
          _ = ‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2 := by ring
      have hexp_t : ‖expGrowthE L₀.a₁ (P.rho n) t‖ ≤ Real.exp (‖L₀.a₁‖ * L₀.b) := by
        rw [norm_expGrowthE]; refine Real.exp_le_exp.mpr ?_
        have him : |(P.rho n * L₀.a₁).im| ≤ ‖L₀.a₁‖ :=
          (Complex.abs_im_le_norm _).trans (by rw [norm_mul]; nlinarith [norm_nonneg L₀.a₁])
        exact mul_le_mul him ht_b.2 ht_b.1 (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_mul hqt ((hphi (P.rho n) t ht_b).trans (mul_le_mul_of_nonneg_left hexp_t
        hC_φ.le)) (norm_nonneg _) (by positivity)
    have hint_le : ‖∫ t in (0 : ℝ)..x,
        (L₀.q t - P.rho n ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (P.rho n ^ 2) t‖ ≤
        C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) * M_q := by
      calc
        ‖∫ t in (0 : ℝ)..x, _‖ ≤ ∫ t in (0 : ℝ)..x, ‖_‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ t in (0 : ℝ)..x,
            (‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2) * (C_φ * Real.exp (‖L₀.a₁‖ * L₀.b)) :=
          intervalIntegral.integral_mono_on hx.1 hf_int.norm
            ((hq_cx.norm.add intervalIntegrable_const).mul_const _) hbound_t
        _ = C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) * ((∫ t in (0 : ℝ)..x, ‖L₀.q t‖) +
            x * ‖L₀.a₁‖ ^ 2) := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hq_cx.norm
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring
        _ ≤ C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) * M_q := by
          have hq_mono : ∫ t in (0 : ℝ)..x, ‖L₀.q t‖ ≤ ∫ t in (0 : ℝ)..L₀.b, ‖L₀.q t‖ := by
            have h_adj := intervalIntegral.integral_add_adjacent_intervals hq_cx.norm
              (L₀.hq_int_left.norm.mono_set (by
                rw [uIcc_of_le hx.2, uIcc_of_le L₀.hb_pos.le]; exact Icc_subset_Icc hx.1 le_rfl))
            have hrem : 0 ≤ ∫ t in x..L₀.b, ‖L₀.q t‖ :=
              intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ norm_nonneg _
            linarith only [h_adj, hrem]
          have hconst_nn : 0 ≤ C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) := by positivity
          have hx_le : x * ‖L₀.a₁‖ ^ 2 ≤ L₀.b * ‖L₀.a₁‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
          dsimp only [M_q]; nlinarith only [hq_mono, hx_le, hconst_nn]
    have hcs : ‖L₀.phiDerivLeft (P.rho n ^ 2) x‖ ≤ M_small := by
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add le_rfl hint_le)
    exact hcs.trans (le_max_left _ _)

private lemma exists_rhot_tail_lower_bound {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (P : SpectralPairing L Ltilde) (R_min : ℝ) :
    ∃ (N_t : ℕ) (c_lb : ℝ), 0 < c_lb ∧ ∀ k ≥ N_t, ∀ z ∈ closedBall (P.rhot k) (1 / 2),
      R_min ≤ ‖z‖ ∧ c_lb * ((k : ℝ) + 1) ≤ ‖z‖ := by
  let Ft := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨k_ρt1, C_ρt1, hC_ρt1, hrhott1⟩ := rhoBranch1_asymptotics Ltilde Ft
  obtain ⟨k_ρt2, C_ρt2, hC_ρt2, hrhott2⟩ := rhoBranch2_asymptotics Ltilde Ft
  have ha₁_t : Ltilde.a₁ = (P.r₁ : ℂ) * Complex.exp (Complex.I * (P.φ₁ : ℂ)) :=
    ha₁.symm.trans P.ha₁_polar
  have ha₂_t : Ltilde.a₂ = (P.r₂ : ℂ) * Complex.exp (Complex.I * (P.φ₂ : ℂ)) :=
    ha₂.symm.trans P.ha₂_polar
  have hl₁_eq := shared_l1_eq hb
  have hl₂_eq := shared_l2_eq hT hb
  set s₁ : ℝ := Real.pi / (P.r₁ * L.l₁)
  set s₂ : ℝ := Real.pi / (P.r₂ * L.l₂)
  have hs₁ : 0 < s₁ := div_pos Real.pi_pos (mul_pos P.hr₁ L.hl₁_pos)
  have hs₂ : 0 < s₂ := div_pos Real.pi_pos (mul_pos P.hr₂ L.hl₂_pos)
  set s_min : ℝ := min s₁ s₂
  have hs_min : 0 < s_min := lt_min hs₁ hs₂
  set E₁ : ℝ := ‖shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ + C_ρt1 + 1 / 2
  set E₂ : ℝ := ‖shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ + C_ρt2 + 1 / 2
  set E_max : ℝ := max E₁ E₂
  have hE_max : 0 ≤ E_max := le_trans (by dsimp only [E₁]; positivity) (le_max_left _ _)
  set R_eff : ℝ := max R_min 1
  set M_t : ℕ :=
    max (max k_ρt1 k_ρt2)
      (max (P.K_init + 4) (Nat.ceil ((2 * E_max + R_eff + 2) / s_min) + 2))
  set N_t : ℕ := P.K_init + 2 * M_t + 4
  refine ⟨N_t, s_min / 8, by positivity, fun k hk z hz ↦ ?_⟩
  set m := (k - P.K_init) / 2
  have hm_req : M_t ≤ m := by omega
  have hm_k1 : k_ρt1 ≤ P.k₁ + m := by
    have : k_ρt1 ≤ M_t := (le_max_left _ _).trans (le_max_left _ _); omega
  have hm_k2 : k_ρt2 ≤ P.k₂ + m := by
    have : k_ρt2 ≤ M_t := (le_max_right _ _).trans (le_max_left _ _); omega
  have hm_K : P.K_init + 4 ≤ m := by
    have : P.K_init + 4 ≤ M_t := (le_max_left _ _).trans (le_max_right _ _); omega
  have hm_big : 2 * E_max + R_eff + 2 ≤ (m : ℝ) * s_min := by
    have hM_c : Nat.ceil ((2 * E_max + R_eff + 2) / s_min) + 2 ≤ M_t :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h1 : (Nat.ceil ((2 * E_max + R_eff + 2) / s_min) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((2 * E_max + R_eff + 2) / s_min) ≤ m)
    exact (div_le_iff₀ hs_min).mp ((Nat.le_ceil _).trans h1)
  have hm_norm : (m : ℝ) * s_min - E_max ≤ ‖z‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    by_cases hev : (k - P.K_init) % 2 = 0
    · have hk_eq : k = P.K_init + 2 * m := by omega
      rw [hk_eq, (P.rho_branch1 m).2.1] at hz
      have hρ := (hrhott1 (P.k₁ + m) hm_k1).2.2.2.1
      have hm1 : (1 : ℝ) ≤ ((P.k₁ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₁ + m)
      have hρ1 := hρ.trans (div_le_self hC_ρt1 hm1)
      have hc := Ltilde.asympRhoBranch1_eq_polar P.hr₁ ha₁_t (P.k₁ + m) (φ₂ := P.φ₂)
      rw [← hl₁_eq, ← ha₁, ← ha₂, ← hd₁, sectorTheta_one] at hc
      have hlead_norm : ((P.k₁ : ℝ) + (m : ℝ)) * s₁ ≤
          ‖Ltilde.asympRhoBranch1 (P.k₁ + m) - shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁‖ := by
        rw [hc, add_sub_cancel_right, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
          Real.norm_of_nonneg P.hr₁.le, Complex.norm_real, Real.norm_of_nonneg L.hl₁_pos.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        dsimp only [s₁]; push_cast; ring_nf; rfl
      have htri1 := norm_sub_norm_le (Ltilde.asympRhoBranch1 (P.k₁ + m) -
        shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁) (-shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri1
      have htri2 := norm_sub_norm_le (Ltilde.asympRhoBranch1 (P.k₁ + m))
        (-(Ltilde.rhoBranch1 (P.k₁ + m) - Ltilde.asympRhoBranch1 (P.k₁ + m)))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at htri2
      have htri3 := norm_sub_norm_le (Ltilde.rhoBranch1 (P.k₁ + m))
        (-(z - Ltilde.rhoBranch1 (P.k₁ + m)))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at htri3
      have hmin : (m : ℝ) * s_min ≤ ((P.k₁ : ℝ) + (m : ℝ)) * s₁ :=
        mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) P.k₁]) (min_le_left _ _) hs_min.le
          (by positivity)
      have hE1 : E₁ ≤ E_max := le_max_left _ _
      dsimp only [E₁] at hE1
      linarith only [hz, hρ1, hlead_norm, htri1, htri2, htri3, hmin, hE1]
    · have hk_eq : k = P.K_init + 2 * m + 1 := by omega
      rw [hk_eq, (P.rho_branch2 m).2.1] at hz
      have hρ := (hrhott2 (P.k₂ + m) hm_k2).2.2.2.1
      have hm1 : (1 : ℝ) ≤ ((P.k₂ + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.k₂ + m)
      have hρ1 := hρ.trans (div_le_self hC_ρt2 hm1)
      have hc := Ltilde.asympRhoBranch2_eq_polar P.hr₂ ha₂_t (P.k₂ + m) (φ₁ := P.φ₁)
      rw [← hl₂_eq, ← ha₁, ← ha₂, ← hd₁, sectorTheta_zero] at hc
      have hlead_norm : ((P.k₂ : ℝ) + (m : ℝ)) * s₂ ≤
          ‖Ltilde.asympRhoBranch2 (P.k₂ + m) - shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂‖ := by
        rw [hc, add_sub_cancel_right, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
          Real.norm_of_nonneg P.hr₂.le, Complex.norm_real, Real.norm_of_nonneg L.hl₂_pos.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        dsimp only [s₂]; push_cast; ring_nf; rfl
      have htri1 := norm_sub_norm_le (Ltilde.asympRhoBranch2 (P.k₂ + m) -
        shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂) (-shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri1
      have htri2 := norm_sub_norm_le (Ltilde.asympRhoBranch2 (P.k₂ + m))
        (-(Ltilde.rhoBranch2 (P.k₂ + m) - Ltilde.asympRhoBranch2 (P.k₂ + m)))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at htri2
      have htri3 := norm_sub_norm_le (Ltilde.rhoBranch2 (P.k₂ + m))
        (-(z - Ltilde.rhoBranch2 (P.k₂ + m)))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at htri3
      have hmin : (m : ℝ) * s_min ≤ ((P.k₂ : ℝ) + (m : ℝ)) * s₂ :=
        mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) P.k₂]) (min_le_right _ _) hs_min.le
          (by positivity)
      have hE2 : E₂ ≤ E_max := le_max_right _ _
      dsimp only [E₂] at hE2
      linarith only [hz, hρ1, hlead_norm, htri1, htri2, htri3, hmin, hE2]
  have hk_4m : (k : ℝ) + 1 ≤ 4 * (m : ℝ) := by
    have hnat : k + 1 ≤ 4 * m := by omega
    exact_mod_cast hnat
  have h1 : R_min ≤ R_eff := le_max_left _ _
  have h2 : 1 ≤ R_eff := le_max_right _ _
  refine ⟨by linarith only [hm_norm, hm_big, hE_max, h1, h2], ?_⟩
  calc
    (s_min / 8) * ((k : ℝ) + 1) ≤ (s_min / 8) * (4 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_4m (by positivity)
    _ = (m : ℝ) * s_min / 2 := by ring
    _ ≤ (m : ℝ) * s_min - E_max := by linarith only [hm_big, h2]
    _ ≤ ‖z‖ := hm_norm

/-- Mixed prefix-tail Green-kernel bound on `[0, b]` for `n < K_s` and
`z₂ ∈ closedBall (P.rhot k) (1 / 2)`. -/
theorem greenKernelDEvalLeft_rho_pref_ball_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) (K_s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ n < K_s, ∀ (k : ℕ) {z₂ : ℂ}, z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b,
        ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ ≤
          C * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
  obtain ⟨M_φ, hM_φ, M_φ', hM_φ', hpref_phi⟩ := phi_and_deriv_pref_bound (L₀ := L₀) P K_s
  obtain ⟨C_φ, hC_φ, hphi⟩ := phiLeft_ball_theta_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  obtain ⟨C_φ', hC_φ', hphi'⟩ := phiDerivLeft_ball_theta_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  set R_rho : ℝ :=
    max 1 ((Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j ↦ ‖P.rho j‖))
  obtain ⟨N_t, c_lb, hc_lb, ht_lb⟩ :=
    exists_rhot_tail_lower_bound hT hb ha₁ ha₂ hd₁ P (2 * R_rho + 2)
  set C_box : ℝ := ‖L₀.a₁‖ ^ 2 * L₀.b * M_φ * C_φ * ((K_s : ℝ) + (N_t : ℝ) + 1)
  have hC_box : 0 ≤ C_box := by
    have := L₀.hb_pos.le
    have := sq_nonneg ‖L₀.a₁‖
    positivity
  set C_tail : ℝ := 2 * ((M_φ * C_φ' + M_φ' * C_φ) * 2) * ((K_s : ℝ) + 1) / c_lb
  have hC_tail : 0 ≤ C_tail := by positivity
  refine ⟨max C_box C_tail, le_trans hC_box (le_max_left _ _), fun n hn k z₂ hz₂ x hx ↦ ?_⟩
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  by_cases hk_t : N_t ≤ k
  · obtain ⟨hz₂_big, hz₂_ck⟩ := ht_lb k hk_t z₂ hz₂
    have hn_rho : ‖P.rho n‖ ≤ R_rho :=
      (Finset.le_sup' (fun j ↦ ‖P.rho j‖) (Finset.mem_range.mpr (by omega))).trans
        (le_max_right _ _)
    have hR1 : 1 ≤ R_rho := le_max_left _ _
    have hz₂_ge1 : 1 ≤ ‖z₂‖ := by linarith only [hz₂_big, hR1]
    have hsq_low : (1 / 2 : ℝ) * ‖z₂‖ ^ 2 ≤ ‖P.rho n ^ 2 - z₂ ^ 2‖ := by
      have htri := norm_sub_norm_le (z₂ ^ 2) (P.rho n ^ 2)
      rw [norm_sub_rev, norm_pow, norm_pow] at htri
      nlinarith only [htri, hz₂_big, hn_rho, hR1, norm_nonneg (P.rho n), norm_nonneg z₂]
    have hdiff_le : |(n : ℝ) - (k : ℝ)| + 1 ≤ ((K_s : ℝ) + 1) * ((k : ℝ) + 1) := by
      have hn' : (n : ℝ) ≤ (K_s : ℝ) := by exact_mod_cast hn.le
      have h1 : |(n : ℝ) - (k : ℝ)| ≤ (K_s : ℝ) + (k : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hn', Nat.cast_nonneg (α := ℝ) n,
          Nat.cast_nonneg (α := ℝ) k]
      nlinarith only [h1, Nat.cast_nonneg (α := ℝ) K_s, Nat.cast_nonneg (α := ℝ) k]
    have hdiff_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
    have hwr_le : ‖wronskian (L₀.phiLeft (P.rho n ^ 2)) (L₀.phiDerivLeft (P.rho n ^ 2))
        (L₀.phiLeft (z₂ ^ 2)) (L₀.phiDerivLeft (z₂ ^ 2)) x‖ ≤
        (M_φ * C_φ' + M_φ' * C_φ) * 2 * ‖z₂‖ * P.theta k := by
      rw [wronskian_apply]
      obtain ⟨hp_n, hp'_n⟩ := hpref_phi n hn x hx
      have hp_k := hphi k hz₂ x hx
      have hp'_k := hphi' k hz₂ x hx
      have h1 : ‖L₀.phiLeft (P.rho n ^ 2) x * L₀.phiDerivLeft (z₂ ^ 2) x‖ ≤
          M_φ * C_φ' * (2 * ‖z₂‖) * P.theta k := by
        rw [norm_mul]
        calc
          _ ≤ M_φ * (C_φ' * (‖z₂‖ + 1) * P.theta k) :=
            mul_le_mul hp_n hp'_k (norm_nonneg _) hM_φ
          _ ≤ M_φ * (C_φ' * (2 * ‖z₂‖) * P.theta k) := by
            gcongr; linarith only [hz₂_ge1]
          _ = M_φ * C_φ' * (2 * ‖z₂‖) * P.theta k := by ring
      have h2 : ‖L₀.phiDerivLeft (P.rho n ^ 2) x * L₀.phiLeft (z₂ ^ 2) x‖ ≤
          M_φ' * C_φ * (2 * ‖z₂‖) * P.theta k := by
        rw [norm_mul]
        calc
          _ ≤ M_φ' * (C_φ * P.theta k) := mul_le_mul hp'_n hp_k (norm_nonneg _) hM_φ'
          _ ≤ M_φ' * (C_φ * P.theta k) * (2 * ‖z₂‖) :=
            le_mul_of_one_le_right (by positivity) (by linarith only [hz₂_ge1])
          _ = M_φ' * C_φ * (2 * ‖z₂‖) * P.theta k := by ring
      exact (norm_sub_le _ _).trans (by
        calc
          _ ≤ M_φ * C_φ' * (2 * ‖z₂‖) * P.theta k + M_φ' * C_φ * (2 * ‖z₂‖) * P.theta k :=
            add_le_add h1 h2
          _ = (M_φ * C_φ' + M_φ' * C_φ) * 2 * ‖z₂‖ * P.theta k := by ring)
    have hsub := sub_mul_greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x
    have hmul_le : (1 / 2 : ℝ) * ‖z₂‖ * (c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)) *
        ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ ≤
        (M_φ * C_φ' + M_φ' * C_φ) * 2 * ‖z₂‖ * P.theta k := by
      have hstep1 : c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1) ≤ ‖z₂‖ := by
        calc
          c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)
              ≤ c_lb / ((K_s : ℝ) + 1) * (((K_s : ℝ) + 1) * ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ = c_lb * ((k : ℝ) + 1) := by field_simp
          _ ≤ ‖z₂‖ := hz₂_ck
      have hlow : (1 / 2 : ℝ) * ‖z₂‖ * (c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)) ≤
          ‖P.rho n ^ 2 - z₂ ^ 2‖ := by
        calc
          _ ≤ (1 / 2 : ℝ) * ‖z₂‖ * ‖z₂‖ :=
              mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = (1 / 2 : ℝ) * ‖z₂‖ ^ 2 := by ring
          _ ≤ ‖P.rho n ^ 2 - z₂ ^ 2‖ := hsq_low
      calc
        _ ≤ ‖P.rho n ^ 2 - z₂ ^ 2‖ * ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ :=
              mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
        _ = ‖(P.rho n ^ 2 - z₂ ^ 2) * greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ :=
              (norm_mul _ _).symm
        _ ≤ (M_φ * C_φ' + M_φ' * C_φ) * 2 * ‖z₂‖ * P.theta k := by rw [hsub]; exact hwr_le
    have hcancel : (1 / 2 : ℝ) * (c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)) *
        ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ ≤
        (M_φ * C_φ' + M_φ' * C_φ) * 2 * P.theta k := by
      have h1 : ((1 / 2 : ℝ) * (c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)) *
          ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖) * ‖z₂‖ ≤
          ((M_φ * C_φ' + M_φ' * C_φ) * 2 * P.theta k) * ‖z₂‖ := by
        calc
          _ = (1 / 2 : ℝ) * ‖z₂‖ * (c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)) *
              ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ := by ring
          _ ≤ (M_φ * C_φ' + M_φ' * C_φ) * 2 * ‖z₂‖ * P.theta k := hmul_le
          _ = ((M_φ * C_φ' + M_φ' * C_φ) * 2 * P.theta k) * ‖z₂‖ := by ring
      exact le_of_mul_le_mul_right h1 (by linarith only [hz₂_ge1])
    rw [le_div_iff₀ hdiff_pos]
    have hc_den_pos : 0 < (1 / 2 : ℝ) * (c_lb / ((K_s : ℝ) + 1)) := by positivity
    calc
      ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖ * (|(n : ℝ) - (k : ℝ)| + 1)
          = ((1 / 2 : ℝ) * (c_lb / ((K_s : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1)) *
              ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x‖) /
              ((1 / 2 : ℝ) * (c_lb / ((K_s : ℝ) + 1))) := by
            field_simp [hc_den_pos.ne']
      _ ≤ ((M_φ * C_φ' + M_φ' * C_φ) * 2 * P.theta k) /
            ((1 / 2 : ℝ) * (c_lb / ((K_s : ℝ) + 1))) :=
            div_le_div_of_nonneg_right hcancel hc_den_pos.le
      _ = C_tail * P.theta k := by dsimp only [C_tail]; field_simp [hc_lb.ne']
      _ ≤ max C_box C_tail * P.theta k :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hthk
  · push Not at hk_t
    rw [greenKernelDEvalLeft_eq_integral L₀ (P.rho n ^ 2) (z₂ ^ 2) hx, norm_mul, norm_pow]
    have hsub : Icc 0 x ⊆ Icc 0 L₀.b := Icc_subset_Icc le_rfl hx.2
    have hcont : ContinuousOn
        (fun t ↦ L₀.phiLeft (P.rho n ^ 2) t * L₀.phiLeft (z₂ ^ 2) t) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      exact ((L₀.phi_isJumpODESol (P.rho n ^ 2)).1.1.mono hsub).mul
        ((L₀.phi_isJumpODESol (z₂ ^ 2)).1.1.mono hsub)
    have hint_le : ‖∫ t in (0 : ℝ)..x, L₀.phiLeft (P.rho n ^ 2) t * L₀.phiLeft (z₂ ^ 2) t‖ ≤
        ∫ _t in (0 : ℝ)..x, M_φ * (C_φ * P.theta k) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
        (intervalIntegral.integral_mono_on hx.1 (hcont.norm.intervalIntegrable (μ := volume))
          intervalIntegrable_const fun t ht ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hpref_phi n hn t (hsub ht)).1 (hphi k hz₂ t (hsub ht))
        (norm_nonneg _) hM_φ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hdiff_le : |(n : ℝ) - (k : ℝ)| + 1 ≤ (K_s : ℝ) + (N_t : ℝ) + 1 := by
      have hn' : (n : ℝ) ≤ (K_s : ℝ) := by exact_mod_cast hn.le
      have hk' : (k : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast hk_t.le
      have h1 : |(n : ℝ) - (k : ℝ)| ≤ (K_s : ℝ) + (N_t : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hn', hk', Nat.cast_nonneg (α := ℝ) n,
          Nat.cast_nonneg (α := ℝ) k]
      linarith only [h1]
    have hdiff_pos : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
    rw [le_div_iff₀ hdiff_pos]
    calc
      ‖L₀.a₁‖ ^ 2 * ‖∫ t in (0 : ℝ)..x, _‖ * (|(n : ℝ) - (k : ℝ)| + 1)
          ≤ ‖L₀.a₁‖ ^ 2 * (x * (M_φ * (C_φ * P.theta k))) * ((K_s : ℝ) + (N_t : ℝ) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)) hdiff_le hdiff_pos.le
              (mul_nonneg (sq_nonneg _)
                (mul_nonneg hx.1 (mul_nonneg hM_φ (mul_nonneg hC_φ.le hthk))))
      _ ≤ ‖L₀.a₁‖ ^ 2 * (L₀.b * (M_φ * (C_φ * P.theta k))) * ((K_s : ℝ) + (N_t : ℝ) + 1) := by
            gcongr; exact hx.2
      _ = C_box * P.theta k := by dsimp only [C_box]; ring
      _ ≤ max C_box C_tail * P.theta k := mul_le_mul_of_nonneg_right (le_max_left _ _) hthk

/-- **Uniform `ℓ^∞(V)` bound on `scaledFLeft`** (`main.tex`, lines 393–396). -/
theorem scaledFLeft_uniform_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ u : SpectralMapIdx, ∀ x ∈ Icc 0 L₀.b,
      ‖scaledFLeft L₀ P.lam P.lamt (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta)
        P.theta u x‖ ≤ C := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  obtain ⟨K_s, hball⟩ := rho_tail_closedBall hT hb ha₁ ha₂ hd₁ P
  obtain ⟨C_φ, hC_φ, hphi⟩ := phiLeft_ball_theta_bound hT hb ha₁ ha₂ hd₁ hb₀ ha₁₀ P
  obtain ⟨M_φ, hM_φ, _, _, hpref_phi⟩ := phi_and_deriv_pref_bound (L₀ := L₀) P K_s
  set C_pref : ℝ :=
    (Finset.range (K_s + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun j ↦ if xi j = 0 then 0 else (M_φ + C_φ * P.theta j) / (xi j * P.theta j))
  have hC_pref : 0 ≤ C_pref := by
    have h0 := Finset.le_sup'
      (fun j ↦ if xi j = 0 then 0 else (M_φ + C_φ * P.theta j) / (xi j * P.theta j))
      (Finset.mem_range.mpr (Nat.zero_lt_succ K_s))
    have h0_nn : 0 ≤ if xi 0 = 0 then 0 else (M_φ + C_φ * P.theta 0) / (xi 0 * P.theta 0) := by
      split_ifs with h0z
      · exact le_rfl
      · have hxi0 := xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta 0
        have hth0 := (P.theta_pos 0).le
        positivity
    exact h0_nn.trans h0
  set C_all : ℝ := max C_pref (4 * C_φ)
  have hC_all : 0 ≤ C_all := le_trans hC_pref (le_max_left _ _)
  refine ⟨C_all, hC_all, fun ⟨k, j⟩ x hx ↦ ?_⟩
  rw [← pair_lam_eq P, ← pair_lamt_eq P]
  have hthk : 0 < P.theta k := P.theta_pos k
  have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj_cases with rfl | rfl
  · rw [scaledFLeft_zero, phiPairLeft_apply, phiPairLeft_apply, zPair_zero, zPair_one]
    by_cases hξ : xi k = 0
    · dsimp only [xi] at hξ
      simp only [hξ, Complex.ofReal_zero, zero_mul, div_zero, norm_zero]
      exact hC_all
    · have hξ_pos : 0 < xi k :=
        lt_of_le_of_ne (xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta k) (Ne.symm hξ)
      have hden_pos : 0 < xi k * P.theta k := mul_pos hξ_pos hthk
      rw [norm_div, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hξ_pos.le, Real.norm_of_nonneg hthk.le]
      by_cases hk : k < K_s
      · have hnum : ‖L₀.phiLeft (P.rho k ^ 2) x - L₀.phiLeft (P.rhot k ^ 2) x‖ ≤
            M_φ + C_φ * P.theta k :=
          (norm_sub_le _ _).trans (add_le_add (hpref_phi k hk x hx).1
            (hphi k (mem_closedBall_self (by norm_num)) x hx))
        have hsup := Finset.le_sup'
          (fun j ↦ if xi j = 0 then 0 else (M_φ + C_φ * P.theta j) / (xi j * P.theta j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ] at hsup
        exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans (hsup.trans (le_max_left _ _))
      · push Not at hk
        have hball_k : P.rho k ∈ closedBall (P.rhot k) (1 / 4) := hball k hk
        have hdiff_le : ‖L₀.phiLeft (P.rho k ^ 2) x - L₀.phiLeft (P.rhot k ^ 2) x‖ ≤
            4 * C_φ * P.theta k * ‖P.rho k - P.rhot k‖ := by
          have hsub := norm_sub_le_of_ball_bound
            (g := fun z ↦ L₀.phiLeft (z ^ 2) x)
            ((L₀.differentiable_phiLeft hx).comp (differentiable_pow 2))
            (w₀ := P.rhot k) (w₁ := P.rho k) (R := 1 / 2) (M := C_φ * P.theta k)
            (by norm_num) (mul_nonneg hC_φ.le hthk.le)
            (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) / 2) hball_k)
            (fun z hz ↦ hphi k hz x hx)
          linarith only [hsub]
        have hρ_le_xi : ‖P.rho k - P.rhot k‖ ≤ xi k := by
          dsimp only [xi]; rw [xiSeq_apply]; linarith only [mul_nonneg (norm_nonneg (P.Mseq k -
            P.Mtseq k)) (sq_nonneg (P.theta k))]
        have h1 : ‖L₀.phiLeft (P.rho k ^ 2) x - L₀.phiLeft (P.rhot k ^ 2) x‖ ≤
            4 * C_φ * (xi k * P.theta k) := by
          calc
            _ ≤ 4 * C_φ * P.theta k * ‖P.rho k - P.rhot k‖ := hdiff_le
            _ ≤ 4 * C_φ * P.theta k * xi k :=
                mul_le_mul_of_nonneg_left hρ_le_xi (by positivity)
            _ = 4 * C_φ * (xi k * P.theta k) := by ring
        calc
          ‖L₀.phiLeft (P.rho k ^ 2) x - L₀.phiLeft (P.rhot k ^ 2) x‖ / (xi k * P.theta k)
              ≤ (4 * C_φ * (xi k * P.theta k)) / (xi k * P.theta k) :=
                div_le_div_of_nonneg_right h1 hden_pos.le
          _ = 4 * C_φ := mul_div_cancel_right₀ _ hden_pos.ne'
          _ ≤ C_all := le_max_right _ _
  · rw [scaledFLeft_one, phiPairLeft_apply, zPair_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hthk.le]
    have h1 := hphi k (mem_closedBall_self (by norm_num)) x hx
    calc
      ‖L₀.phiLeft (P.rhot k ^ 2) x‖ / P.theta k ≤ (C_φ * P.theta k) / P.theta k :=
        div_le_div_of_nonneg_right h1 hthk.le
      _ = C_φ := mul_div_cancel_right₀ _ hthk.ne'
      _ ≤ 4 * C_φ := by linarith only [hC_φ]
      _ ≤ C_all := le_max_right _ _

/-- First-argument Cauchy difference bound on `greenKernelDEvalLeft L₀ (z₁²) (z₂²) x`. -/
theorem greenKernelDEvalLeft_diff_fst {L Ltilde L₀ : JumpSturmLiouville}
    {P : SpectralPairing L Ltilde} {C_D : ℝ} (hC_D : 0 ≤ C_D)
    (hD : ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
        C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    {n k : ℕ} {z₂ : ℂ} {x : ℝ}
    (hn : P.rho n ∈ closedBall (P.rhot n) (1 / 4)) (hz₂ : z₂ ∈ closedBall (P.rhot k) (1 / 2))
    (hx : x ∈ Icc 0 L₀.b) :
    ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (z₂ ^ 2) x -
        greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (z₂ ^ 2) x‖ ≤
      (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
        xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta n := by
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  have hM : 0 ≤ C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by positivity
  have hsub := norm_sub_le_of_ball_bound
    (g := fun z₁ ↦ greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x)
    ((differentiable_greenKernelDEvalLeft_fst L₀ (z₂ ^ 2) hx).comp (differentiable_pow 2))
    (w₀ := P.rhot n) (w₁ := P.rho n) (R := 1 / 2)
    (M := C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (by norm_num) hM (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) / 2) hn)
    (fun z₁ hz₁ ↦ hD n k hz₁ hz₂ x hx)
  have hρ_le_xi : ‖P.rho n - P.rhot n‖ ≤ xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta n := by
    rw [xiSeq_apply]
    linarith only [mul_nonneg (norm_nonneg (P.Mseq n - P.Mtseq n)) (sq_nonneg (P.theta n))]
  calc
    ‖_‖ ≤ 2 * (C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) / (1 / 2) *
          ‖P.rho n - P.rhot n‖ := hsub
    _ = (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * ‖P.rho n - P.rhot n‖ := by
          ring
    _ ≤ (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
          xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta n :=
        mul_le_mul_of_nonneg_left hρ_le_xi (by positivity)

/-- Second-argument Cauchy difference bound on `greenKernelDEvalLeft L₀ (z₁²) (z₂²) x`. -/
theorem greenKernelDEvalLeft_diff_snd {L Ltilde L₀ : JumpSturmLiouville}
    {P : SpectralPairing L Ltilde} {C_D : ℝ} (hC_D : 0 ≤ C_D)
    (hD : ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
        C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    {n k : ℕ} {z₁ : ℂ} {x : ℝ}
    (hz₁ : z₁ ∈ closedBall (P.rhot n) (1 / 2)) (hk : P.rho k ∈ closedBall (P.rhot k) (1 / 4))
    (hx : x ∈ Icc 0 L₀.b) :
    ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (P.rho k ^ 2) x -
        greenKernelDEvalLeft L₀ (z₁ ^ 2) (P.rhot k ^ 2) x‖ ≤
      (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
        xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k := by
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  have hM : 0 ≤ C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by positivity
  have hsub := norm_sub_le_of_ball_bound
    (g := fun z₂ ↦ greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x)
    ((differentiable_greenKernelDEvalLeft_snd L₀ (z₁ ^ 2) hx).comp (differentiable_pow 2))
    (w₀ := P.rhot k) (w₁ := P.rho k) (R := 1 / 2)
    (M := C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    (by norm_num) hM (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) / 2) hk)
    (fun z₂ hz₂ ↦ hD n k hz₁ hz₂ x hx)
  have hρ_le_xi : ‖P.rho k - P.rhot k‖ ≤ xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k := by
    rw [xiSeq_apply]
    linarith only [mul_nonneg (norm_nonneg (P.Mseq k - P.Mtseq k)) (sq_nonneg (P.theta k))]
  calc
    ‖_‖ ≤ 2 * (C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) / (1 / 2) *
          ‖P.rho k - P.rhot k‖ := hsub
    _ = (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * ‖P.rho k - P.rhot k‖ := by
          ring
    _ ≤ (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
          xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k :=
        mul_le_mul_of_nonneg_left hρ_le_xi (by positivity)

/-- Mixed four-term Cauchy difference bound on `greenKernelDEvalLeft L₀ (z₁²) (z₂²) x`. -/
theorem greenKernelDEvalLeft_mixed_diff {L Ltilde L₀ : JumpSturmLiouville}
    {P : SpectralPairing L Ltilde} {C_D : ℝ} (hC_D : 0 ≤ C_D)
    (hD : ∀ (n k : ℕ) {z₁ z₂ : ℂ},
      z₁ ∈ closedBall (P.rhot n) (1 / 2) → z₂ ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖greenKernelDEvalLeft L₀ (z₁ ^ 2) (z₂ ^ 2) x‖ ≤
        C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1))
    {n k : ℕ} {x : ℝ}
    (hn : P.rho n ∈ closedBall (P.rhot n) (1 / 4))
    (hk : P.rho k ∈ closedBall (P.rhot k) (1 / 4))
    (hx : x ∈ Icc 0 L₀.b) :
    ‖greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
        greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x -
        (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x -
          greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x)‖ ≤
      (16 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
        xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta n *
        xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  have hthn : 0 ≤ P.theta n := (P.theta_pos n).le
  have hthk : 0 ≤ P.theta k := (P.theta_pos k).le
  have hxi_k : 0 ≤ xi k := xiSeq_nonneg P.rho P.rhot P.Mseq P.Mtseq P.theta k
  let g : ℂ → ℂ := fun z₁ ↦
    greenKernelDEvalLeft L₀ (z₁ ^ 2) (P.rho k ^ 2) x -
      greenKernelDEvalLeft L₀ (z₁ ^ 2) (P.rhot k ^ 2) x
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_greenKernelDEvalLeft_fst L₀ (P.rho k ^ 2) hx).comp
        (differentiable_pow 2)).sub
      ((differentiable_greenKernelDEvalLeft_fst L₀ (P.rhot k ^ 2) hx).comp
        (differentiable_pow 2))
  have hg_bound : ∀ z₁ ∈ closedBall (P.rhot n) (1 / 2),
      ‖g z₁‖ ≤ (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi k :=
    fun z₁ hz₁ ↦ greenKernelDEvalLeft_diff_snd hC_D hD hz₁ hk hx
  have hM : 0 ≤ (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi k := by
    positivity
  have hsub := norm_sub_le_of_ball_bound hg_diff (w₀ := P.rhot n) (w₁ := P.rho n) (R := 1 / 2)
    (M := (4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi k)
    (by norm_num) hM (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) / 2) hn)
    hg_bound
  have hρ_le_xi : ‖P.rho n - P.rhot n‖ ≤ xi n := by
    dsimp only [xi]; rw [xiSeq_apply]
    linarith only [mul_nonneg (norm_nonneg (P.Mseq n - P.Mtseq n)) (sq_nonneg (P.theta n))]
  have heq : greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rho k ^ 2) x -
      greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rho k ^ 2) x -
      (greenKernelDEvalLeft L₀ (P.rho n ^ 2) (P.rhot k ^ 2) x -
        greenKernelDEvalLeft L₀ (P.rhot n ^ 2) (P.rhot k ^ 2) x) =
      g (P.rho n) - g (P.rhot n) := by
    dsimp only [g]; ring
  rw [heq]
  calc
    ‖g (P.rho n) - g (P.rhot n)‖
        ≤ 2 * ((4 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi k) /
            (1 / 2) * ‖P.rho n - P.rhot n‖ := hsub
    _ = (16 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
          ‖P.rho n - P.rhot n‖ * xi k := by ring
    _ ≤ (16 * C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * xi n * xi k := by
          gcongr

end Papers.arxiv_2402_05697
