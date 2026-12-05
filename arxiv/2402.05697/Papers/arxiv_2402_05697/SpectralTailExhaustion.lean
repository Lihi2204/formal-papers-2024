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

public import Papers.arxiv_2402_05697.SpectrumAndUniqueness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rouché Zero-Count Matching and Asymptotic Tail Exhaustion

This module establishes the joint off-spectrum Rouché zero-count equality and the strict radial
norm monotonicity and large-eigenvalue tail exhaustion for regular discontinuous Sturm–Liouville
operators in V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential
Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `card_charDeltaZeroFinset_eq_of_joint_offSpectrum`: equality of simple eigenvalue counts inside
  large joint off-spectrum disks `ball 0 ((r N) ^ 2)` via `TauCeti.rouche`.
* `rhoBranch1_norm_strictMono_tail`, `rhoBranch2_norm_strictMono_tail`: strict asymptotic
  monotonicity of `‖rhoBranch1 k‖` and `‖rhoBranch2 k‖`.
* `large_zero_in_tail_branches`: every large zero `z ^ 2` of `charDelta` lies on `±rhoBranch1`
  or `±rhoBranch2`.
* `rhoBranch_pair_threshold_exists`: shared radial cutoffs on joint off-spectrum circles.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 354–367.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Shared Leading Constants and Rouché Cardinality Matching -/

theorem shared_l1_eq {L Ltilde : JumpSturmLiouville} (hb : L.b = Ltilde.b) :
    L.l₁ = Ltilde.l₁ := by
  rw [L.l₁_def, Ltilde.l₁_def, hb]

theorem shared_l2_eq {L Ltilde : JumpSturmLiouville} (hT : L.T = Ltilde.T)
    (hb : L.b = Ltilde.b) : L.l₂ = Ltilde.l₂ := by
  rw [L.l₂_def, Ltilde.l₂_def, hT, hb]

theorem shared_omegaPlus_eq {L Ltilde : JumpSturmLiouville} (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁) :
    L.omegaPlusL = Ltilde.omegaPlusL := by
  rw [JumpSturmLiouville.omegaPlusL_apply, JumpSturmLiouville.omegaPlusL_apply, ha₁, ha₂, hd₁]

theorem shared_omegaMinus_eq {L Ltilde : JumpSturmLiouville} (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁) :
    L.omegaMinusL = Ltilde.omegaMinusL := by
  rw [JumpSturmLiouville.omegaMinusL_apply, JumpSturmLiouville.omegaMinusL_apply, ha₁, ha₂, hd₁]

theorem shared_charDeltaLead_eq {L Ltilde : JumpSturmLiouville} (hT : L.T = Ltilde.T)
    (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂)
    (hd₁ : L.d₁ = Ltilde.d₁) (ρ : ℂ) :
    charDeltaLead L ρ = charDeltaLead Ltilde ρ := by
  rw [charDeltaLead_def, charDeltaLead_def, shared_omegaPlus_eq ha₁ ha₂ hd₁,
    shared_omegaMinus_eq ha₁ ha₂ hd₁, shared_l1_eq hb, shared_l2_eq hT hb, ha₁, ha₂]

theorem shared_asympRhoBranch1_eq {L Ltilde : JumpSturmLiouville} (hb : L.b = Ltilde.b)
    (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁) (k : ℕ) :
    L.asympRhoBranch1 k = Ltilde.asympRhoBranch1 k := by
  rw [JumpSturmLiouville.asympRhoBranch1_def, JumpSturmLiouville.asympRhoBranch1_def,
    shared_l1_eq hb, ha₁, ha₂, hd₁]

theorem shared_asympRhoBranch2_eq {L Ltilde : JumpSturmLiouville} (hT : L.T = Ltilde.T)
    (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂)
    (hd₁ : L.d₁ = Ltilde.d₁) (k : ℕ) :
    L.asympRhoBranch2 k = Ltilde.asympRhoBranch2 k := by
  rw [JumpSturmLiouville.asympRhoBranch2_def, JumpSturmLiouville.asympRhoBranch2_def,
    shared_l2_eq hT hb, ha₁, ha₂, hd₁]

/-- At a simple zero `z₀` of an analytic function `f : ℂ → ℂ`,
`analyticOrderNatAt f z₀ = 1`. -/
theorem analyticOrderNatAt_eq_one_of_eq_zero_of_deriv_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ = 0) (hd : deriv f z₀ ≠ 0) :
    analyticOrderNatAt f z₀ = 1 := by
  have hne_top : analyticOrderAt f z₀ ≠ ⊤ := by
    intro htop
    have hf0 : f =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := analyticOrderAt_eq_top.mp htop
    have hderiv : deriv f z₀ = deriv (fun _ : ℂ ↦ (0 : ℂ)) z₀ := Filter.EventuallyEq.deriv_eq hf0
    simp only [deriv_const] at hderiv
    exact hd hderiv
  obtain ⟨g, hg_an, hgz₀, hfac⟩ := hf.analyticOrderAt_ne_top.mp hne_top
  rcases h_n : analyticOrderNatAt f z₀ with _ | m
  · exfalso
    have heq := hfac.self_of_nhds
    simp only [h_n, pow_zero, one_smul] at heq
    exact hgz₀ (heq.symm.trans h0)
  · rcases m with _ | m'
    · rfl
    · exfalso
      rw [h_n] at hfac
      have hderiv_pow : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ (m' + 2))
          (((m' + 2 : ℕ) : ℂ) * (z₀ - z₀) ^ (m' + 1) * 1) z₀ :=
        ((hasDerivAt_id z₀).sub_const z₀).pow (m' + 2)
      have hderiv_prod := hderiv_pow.mul hg_an.differentiableAt.hasDerivAt
      have hderiv_zero : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ (m' + 2) * g z) 0 z₀ := by
        simpa [Pi.mul_def, sub_self, zero_pow (Nat.succ_ne_zero _)] using hderiv_prod
      have hf_eq : f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (m' + 2) * g z :=
        hfac.mono fun z hz ↦ by simpa [smul_eq_mul, add_assoc] using hz
      have hf_deriv : deriv f z₀ = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hf_eq]
        exact hderiv_zero.deriv
      exact hd hf_deriv

/-- For a function with only simple zeros inside `ball 0 R` and no zeros on `sphere 0 R`, the
zero-set cardinality `(charDeltaZeroFinset L R).card` equals the total multiplicity count
`∑ᶠ z ∈ ball 0 R, analyticOrderNatAt L.charDelta z`. -/
theorem card_charDeltaZeroFinset_eq_finsum_of_simple (L : JumpSturmLiouville) {R : ℝ}
    (hR : 0 < R) (hsph : ∀ z ∈ sphere 0 R, L.charDelta z ≠ 0)
    (hsimple : ∀ z ∈ ball 0 R, L.charDelta z = 0 → deriv L.charDelta z ≠ 0) :
    (charDeltaZeroFinset L R).card = ∑ᶠ z ∈ ball 0 R, analyticOrderNatAt L.charDelta z := by
  have han : AnalyticOnNhd ℂ L.charDelta (closedBall 0 R) :=
    fun z _ ↦ L.differentiable_charDelta.analyticAt z
  have hmem : (R : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hne : L.charDelta (R : ℂ) ≠ 0 := by
    refine hsph (R : ℂ) ?_
    rw [mem_sphere_iff_norm, sub_zero, Complex.norm_real, Real.norm_of_nonneg hR.le]
  obtain ⟨S, hS_iff, hsum⟩ :=
    han.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hmem hne
  have hS_eq : S = charDeltaZeroFinset L R := by
    ext z
    rw [hS_iff, mem_charDeltaZeroFinset L hR hsph]
  rw [← hS_eq, hsum]
  calc
    S.card = ∑ _z ∈ S, 1 := by simp
    _ = ∑ z ∈ S, analyticOrderNatAt L.charDelta z := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hz_ball, hz_zero⟩ := (hS_iff z).mp hz
      exact (analyticOrderNatAt_eq_one_of_eq_zero_of_deriv_ne_zero
        (L.differentiable_charDelta.analyticAt z) hz_zero (hsimple z hz_ball hz_zero)).symm

/-- Off-spectrum radial separation: if `ρ ∈ offSpectrumGDelta L δ` for every `ρ` on `sphere 0 r`,
then every root `z` of `L.charDelta (z ^ 2) = 0` satisfies `δ ≤ |r - ‖z‖|`. -/
theorem abs_sub_norm_ge_of_forall_sphere_mem_offSpectrumGDelta {L : JumpSturmLiouville} {δ r : ℝ}
    (hr : 0 ≤ r) (hsph : ∀ ρ : ℂ, ‖ρ‖ = r → ρ ∈ offSpectrumGDelta L δ)
    {z : ℂ} (hz : L.charDelta (z ^ 2) = 0) :
    δ ≤ |r - ‖z‖| := by
  by_cases hz0 : z = 0
  · have hρ := hsph (r : ℂ) (by simp [Complex.norm_real, abs_of_nonneg hr])
    rw [mem_offSpectrumGDelta] at hρ
    have h1 := hρ z hz
    rw [hz0, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h1
    rw [hz0, norm_zero, sub_zero, abs_of_nonneg hr]
    exact h1
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set ρ : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hρ_norm : ‖ρ‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hr,
        abs_of_pos hzn, div_mul_cancel₀ _ hzn.ne']
    have hρ := hsph ρ hρ_norm
    rw [mem_offSpectrumGDelta] at hρ
    have h1 := hρ z hz
    have hdiff : ρ - z = (((r / ‖z‖ - 1 : ℝ) : ℂ)) * z := by
      dsimp only [ρ]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show r / ‖z‖ - 1 = (r - ‖z‖) / ‖z‖ by field_simp [hzn.ne'],
      abs_div, abs_of_pos hzn, div_mul_cancel₀ _ hzn.ne'] at h1
    exact h1

/-- On any sufficiently large joint off-spectrum circle `sphere 0 (r ^ 2)`, `TauCeti.rouche` gives
exact equality of the simple zero counts `(charDeltaZeroFinset L (r ^ 2)).card` and
`(charDeltaZeroFinset Ltilde (r ^ 2)).card`. -/
theorem card_charDeltaZeroFinset_eq_of_joint_offSpectrum
    (L Ltilde : JumpSturmLiouville) [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R_rouche ≥ (1 : ℝ), ∀ r ≥ R_rouche,
      (∀ ρ : ℂ, ‖ρ‖ = r → ρ ∈ offSpectrumGDelta L δ ∩ offSpectrumGDelta Ltilde δ) →
      (∀ z ∈ sphere 0 (r ^ 2), L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0) ∧
        (charDeltaZeroFinset L (r ^ 2)).card = (charDeltaZeroFinset Ltilde (r ^ 2)).card := by
  let F := canonicalBirkhoffSectorFSS L
  let Ft := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨ρ₀_1, _, C_1, _, hΔ_1⟩ := charDelta_asymptotics L F
  obtain ⟨ρ₀_2, _, C_2, _, hΔ_2⟩ := charDelta_asymptotics Ltilde Ft
  obtain ⟨ρ₀_lo, _, c_lo, hc_lo, hlo⟩ :=
    charDelta_lower_bound_on_offSpectrumGDelta L F hδ
  set R_rouche : ℝ := max (max ρ₀_1 ρ₀_2) (max ρ₀_lo ((C_1 + C_2) / c_lo + 1))
  have hR_ge1 : 1 ≤ R_rouche := by
    have : ρ₀_1 ≤ R_rouche := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  refine ⟨R_rouche, hR_ge1, fun r hr hjoint ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR_ge1.trans hr)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hsph_ne : ∀ z ∈ sphere 0 (r ^ 2), L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0 := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero] at hz
    set ρ : ℂ := sqrtUpperHalf z
    have hρ_sq : ρ ^ 2 = z := sq_sqrtUpperHalf z
    have hρ_norm : ‖ρ‖ = r := by
      have hsq : ‖ρ‖ ^ 2 = r ^ 2 := by rw [← norm_pow, hρ_sq, hz]
      nlinarith [norm_nonneg ρ, hr_pos.le]
    have hmem := hjoint ρ hρ_norm
    refine ⟨?_, ?_⟩
    · rw [← hρ_sq]
      exact charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hmem.1
    · rw [← hρ_sq]
      exact charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hmem.2
  refine ⟨hsph_ne, ?_⟩
  have hanL : AnalyticOnNhd ℂ L.charDelta (closedBall 0 (r ^ 2)) :=
    fun z _ ↦ L.differentiable_charDelta.analyticAt z
  have hanLt : AnalyticOnNhd ℂ Ltilde.charDelta (closedBall 0 (r ^ 2)) :=
    fun z _ ↦ Ltilde.differentiable_charDelta.analyticAt z
  have hrouche_sph : ∀ z ∈ sphere 0 (r ^ 2),
      ‖L.charDelta z - Ltilde.charDelta z‖ < ‖L.charDelta z‖ := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero] at hz
    set ρ : ℂ := sqrtUpperHalf z
    have hρ_sq : ρ ^ 2 = z := sq_sqrtUpperHalf z
    have hρ_norm : ‖ρ‖ = r := by
      have hsq : ‖ρ‖ ^ 2 = r ^ 2 := by rw [← norm_pow, hρ_sq, hz]
      nlinarith [norm_nonneg ρ, hr_pos.le]
    have hr1 : ρ₀_1 ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hr
    have hr2 : ρ₀_2 ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans hr
    have hrlo : ρ₀_lo ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hr
    have hrC : (C_1 + C_2) / c_lo + 1 ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hr
    have hρ_memL : ρ ∈ offSpectrumGDelta L δ := (hjoint ρ hρ_norm).1
    set W : ℝ := ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖
    have hW_pos : 0 < W := by
      have h1 : 0 < ‖ρ‖ := by linarith
      have h2 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_pos_iff.mpr (expGrowthE_ne_zero _ _ _)
      have h3 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_pos_iff.mpr (expGrowthE_ne_zero _ _ _)
      exact mul_pos (mul_pos h1 h2) h3
    have hW_eq : W = ‖ρ‖ * ‖expGrowthE Ltilde.a₁ ρ Ltilde.l₁‖ *
        ‖expGrowthE Ltilde.a₂ ρ Ltilde.l₂‖ := by
      rw [← ha₁, ← ha₂, ← shared_l1_eq hb, ← shared_l2_eq hT hb]
    have h1 := hΔ_1 ρ hr1
    have h2 := hΔ_2 ρ hr2
    have hlead := shared_charDeltaLead_eq hT hb ha₁ ha₂ hd₁ ρ
    have hdiff : ‖L.charDelta z - Ltilde.charDelta z‖ ≤ ((C_1 + C_2) / ‖ρ‖) * W := by
      rw [← hρ_sq]
      have h1' : ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ ≤ (C_1 / ‖ρ‖) * W := by
        simpa only [W, mul_assoc] using h1
      have h2' : ‖Ltilde.charDelta (ρ ^ 2) - charDeltaLead Ltilde ρ‖ ≤ (C_2 / ‖ρ‖) * W := by
        rw [hW_eq]
        simpa only [mul_assoc] using h2
      calc
        ‖L.charDelta (ρ ^ 2) - Ltilde.charDelta (ρ ^ 2)‖
            = ‖(L.charDelta (ρ ^ 2) - charDeltaLead L ρ) -
                (Ltilde.charDelta (ρ ^ 2) - charDeltaLead Ltilde ρ)‖ := by rw [hlead]; ring_nf
        _ ≤ ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ +
              ‖Ltilde.charDelta (ρ ^ 2) - charDeltaLead Ltilde ρ‖ := norm_sub_le _ _
        _ ≤ (C_1 / ‖ρ‖) * W + (C_2 / ‖ρ‖) * W := add_le_add h1' h2'
        _ = ((C_1 + C_2) / ‖ρ‖) * W := by ring
    have hlow : c_lo * W ≤ ‖L.charDelta z‖ := by
      rw [← hρ_sq]
      simpa only [W, mul_assoc] using hlo ρ hρ_memL hrlo
    have hlt_coeff : (C_1 + C_2) / ‖ρ‖ < c_lo := by
      rw [div_lt_iff₀ (by linarith : 0 < ‖ρ‖)]
      have h1' : (C_1 + C_2) / c_lo < ‖ρ‖ := by linarith
      exact ((div_lt_iff₀ hc_lo).mp h1').trans_eq (mul_comm _ _)
    calc
      ‖L.charDelta z - Ltilde.charDelta z‖ ≤ ((C_1 + C_2) / ‖ρ‖) * W := hdiff
      _ < c_lo * W := mul_lt_mul_of_pos_right hlt_coeff hW_pos
      _ ≤ ‖L.charDelta z‖ := hlow
  have hcount := TauCeti.rouche hanL hanLt hrouche_sph
  rw [card_charDeltaZeroFinset_eq_finsum_of_simple L hr2_pos (fun z hz ↦ (hsph_ne z hz).1)
      (fun z _ hz0 ↦ hsimple z hz0),
    card_charDeltaZeroFinset_eq_finsum_of_simple Ltilde hr2_pos (fun z hz ↦ (hsph_ne z hz).2)
      (fun z _ hz0 ↦ hsimple_tilde z hz0)]
  exact hcount

/-! ### Part 2: Strict Norm Monotonicity on Both Asymptotic Tails -/

private lemma linear_ray_norm_step_ge (u C₀ : ℂ) (hu : u ≠ 0) :
    ∃ K : ℕ, ∀ k ≥ K, ‖u‖ / 3 ≤ ‖((k + 1 : ℂ) * u + C₀)‖ - ‖((k : ℂ) * u + C₀)‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set K : ℕ := Nat.ceil ((4 * ‖C₀‖ + 2) / ‖u‖) + 2
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1 : 1 ≤ k := by omega
    exact_mod_cast h1
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have h1 : 2 ≤ k := (Nat.le_add_left 2 _).trans hk
    exact_mod_cast h1
  have hk_bound : (4 * ‖C₀‖ + 2) / ‖u‖ < (k : ℝ) := by
    have hcast : ((Nat.ceil ((4 * ‖C₀‖ + 2) / ‖u‖) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show Nat.ceil ((4 * ‖C₀‖ + 2) / ‖u‖) + 1 ≤ k by omega)
    linarith [Nat.le_ceil ((4 * ‖C₀‖ + 2) / ‖u‖)]
  have hku : 4 * ‖C₀‖ + 2 < (k : ℝ) * ‖u‖ := ((div_lt_iff₀ hu_pos).mp hk_bound).trans_eq rfl
  let z0 : ℂ := (k : ℂ) * u + C₀
  let z1 : ℂ := (k + 1 : ℂ) * u + C₀
  have hsq_diff : ‖z1‖ ^ 2 - ‖z0‖ ^ 2 =
      (2 * (k : ℝ) + 1) * ‖u‖ ^ 2 + 2 * (u.re * C₀.re + u.im * C₀.im) := by
    have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hn z1, hn z0, hn u]
    simp only [z1, z0, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
    ring
  have hcross : |2 * (u.re * C₀.re + u.im * C₀.im)| ≤ 4 * ‖u‖ * ‖C₀‖ := by
    have hre_u : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
    have him_u : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    have hre_C : |C₀.re| ≤ ‖C₀‖ := Complex.abs_re_le_norm C₀
    have him_C : |C₀.im| ≤ ‖C₀‖ := Complex.abs_im_le_norm C₀
    calc
      |2 * (u.re * C₀.re + u.im * C₀.im)|
          = 2 * |u.re * C₀.re + u.im * C₀.im| := by rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (|u.re * C₀.re| + |u.im * C₀.im|) := by gcongr; exact abs_add_le _ _
      _ = 2 * (|u.re| * |C₀.re| + |u.im| * |C₀.im|) := by rw [abs_mul, abs_mul]
      _ ≤ 2 * (‖u‖ * ‖C₀‖ + ‖u‖ * ‖C₀‖) := by gcongr
      _ = 4 * ‖u‖ * ‖C₀‖ := by ring
  have hsq_lower : (k : ℝ) * ‖u‖ ^ 2 ≤ ‖z1‖ ^ 2 - ‖z0‖ ^ 2 := by
    have h4C : 4 * ‖u‖ * ‖C₀‖ ≤ (k : ℝ) * ‖u‖ ^ 2 := by
      have : 4 * ‖C₀‖ ≤ (k : ℝ) * ‖u‖ := by linarith
      nlinarith
    have hneg : -(4 * ‖u‖ * ‖C₀‖) ≤ 2 * (u.re * C₀.re + u.im * C₀.im) := by
      linarith [neg_abs_le (2 * (u.re * C₀.re + u.im * C₀.im))]
    rw [hsq_diff]
    nlinarith [sq_nonneg ‖u‖]
  have hz0_up : ‖z0‖ ≤ (k : ℝ) * ‖u‖ + ‖C₀‖ := by
    calc
      ‖z0‖ ≤ ‖(k : ℂ) * u‖ + ‖C₀‖ := norm_add_le _ _
      _ = (k : ℝ) * ‖u‖ + ‖C₀‖ := by rw [norm_mul, Complex.norm_natCast]
  have hz1_up : ‖z1‖ ≤ ((k : ℝ) + 1) * ‖u‖ + ‖C₀‖ := by
    calc
      ‖z1‖ ≤ ‖((k + 1 : ℂ)) * u‖ + ‖C₀‖ := norm_add_le _ _
      _ = ((k : ℝ) + 1) * ‖u‖ + ‖C₀‖ := by
        rw [norm_mul, show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_up : ‖z1‖ + ‖z0‖ ≤ 3 * (k : ℝ) * ‖u‖ := by
    have h1 : ‖u‖ ≤ ((k : ℝ) / 2) * ‖u‖ := by nlinarith
    have h2 : 2 * ‖C₀‖ ≤ ((k : ℝ) / 2) * ‖u‖ := by linarith
    nlinarith
  have hsum_pos : 0 < ‖z1‖ + ‖z0‖ := by
    have h0 : 0 < ‖z1‖ ^ 2 - ‖z0‖ ^ 2 := lt_of_lt_of_le (by positivity) hsq_lower
    have hlt : ‖z0‖ < ‖z1‖ := by nlinarith [norm_nonneg z0, norm_nonneg z1]
    linarith [norm_nonneg z0]
  have hmul_eq : (‖z1‖ - ‖z0‖) * (‖z1‖ + ‖z0‖) = ‖z1‖ ^ 2 - ‖z0‖ ^ 2 := by ring
  rw [div_le_iff₀ zero_lt_three]
  calc
    ‖u‖ = ((k : ℝ) * ‖u‖ ^ 2) / ((k : ℝ) * ‖u‖) := by
      field_simp [hk_pos.ne', hu_pos.ne']
    _ = 3 * ((k : ℝ) * ‖u‖ ^ 2) / (3 * (k : ℝ) * ‖u‖) := by ring
    _ ≤ 3 * (‖z1‖ ^ 2 - ‖z0‖ ^ 2) / (‖z1‖ + ‖z0‖) := by
      have hnn : 0 ≤ 3 * (‖z1‖ ^ 2 - ‖z0‖ ^ 2) := by
        have hku2 : 0 ≤ (k : ℝ) * ‖u‖ ^ 2 := by positivity
        linarith
      exact div_le_div₀ hnn (by linarith) hsum_pos hsum_up
    _ = (‖z1‖ - ‖z0‖) * 3 := by rw [← hmul_eq]; field_simp [hsum_pos.ne']

theorem rhoBranch1_norm_strictMono_tail (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ K : ℕ, ∃ s_step > (0 : ℝ),
      ∀ k ≥ K, s_step ≤ ‖L.rhoBranch1 (k + 1)‖ - ‖L.rhoBranch1 k‖ := by
  set u₁ : ℂ := -((Real.pi : ℂ) / (L.a₁ * (L.l₁ : ℂ)))
  have hu₁ : u₁ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero L.ha₁_ne (Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne')))
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  obtain ⟨K_lin, hlin⟩ := linear_ray_norm_step_ge u₁ C₁ hu₁
  obtain ⟨k_ρ, C_ρ, hC_ρ, hrho⟩ := rhoBranch1_asymptotics L F
  set K : ℕ := max (max K_lin k_ρ) (Nat.ceil (12 * C_ρ / ‖u₁‖) + 1)
  refine ⟨K, ‖u₁‖ / 6, by positivity, fun k hk ↦ ?_⟩
  have hk_lin : K_lin ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_ρ : k_ρ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1 : 1 ≤ k := (Nat.le_add_left 1 _).trans ((le_max_right _ _).trans hk)
    exact_mod_cast h1
  have hk_C : 12 * C_ρ / ‖u₁‖ < (k : ℝ) := by
    have hnat : Nat.ceil (12 * C_ρ / ‖u₁‖) + 1 ≤ k := (le_max_right _ _).trans hk
    have hcast : ((Nat.ceil (12 * C_ρ / ‖u₁‖) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (12 * C_ρ / ‖u₁‖)]
  have hC_k : C_ρ / (k : ℝ) ≤ ‖u₁‖ / 12 := by
    rw [div_le_iff₀ hk_pos]
    have h1 : 12 * C_ρ ≤ (k : ℝ) * ‖u₁‖ := ((div_lt_iff₀ hu₁_pos).mp hk_C).le
    linarith
  have hC_k1 : C_ρ / ((k + 1 : ℕ) : ℝ) ≤ ‖u₁‖ / 12 := by
    refine le_trans (div_le_div_of_nonneg_left hC_ρ hk_pos ?_) hC_k
    exact_mod_cast Nat.le_succ k
  have hc_eq (m : ℕ) : L.asympRhoBranch1 m = (m : ℂ) * u₁ + C₁ := by
    rw [L.asympRhoBranch1_def]; dsimp only [u₁]; ring
  have hstep : ‖u₁‖ / 3 ≤ ‖L.asympRhoBranch1 (k + 1)‖ - ‖L.asympRhoBranch1 k‖ := by
    have h0 := hlin k hk_lin
    rw [show (k : ℂ) * u₁ + C₁ = L.asympRhoBranch1 k from (hc_eq k).symm,
      show (k + 1 : ℂ) * u₁ + C₁ = L.asympRhoBranch1 (k + 1) by rw [hc_eq (k + 1)]; push_cast; ring]
      at h0
    exact h0
  have he1 : ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ ≤ ‖u₁‖ / 12 :=
    (hrho k hk_ρ).2.2.2.1.trans hC_k
  have he2 : ‖L.rhoBranch1 (k + 1) - L.asympRhoBranch1 (k + 1)‖ ≤ ‖u₁‖ / 12 :=
    (hrho (k + 1) (Nat.le_succ_of_le hk_ρ)).2.2.2.1.trans hC_k1
  have htri1 : ‖L.asympRhoBranch1 (k + 1)‖ - ‖L.rhoBranch1 (k + 1)‖ ≤ ‖u₁‖ / 12 :=
    (norm_sub_norm_le _ _).trans (by simpa only [norm_sub_rev] using he2)
  have htri2 : ‖L.rhoBranch1 k‖ - ‖L.asympRhoBranch1 k‖ ≤ ‖u₁‖ / 12 :=
    (norm_sub_norm_le _ _).trans he1
  linarith

theorem rhoBranch2_norm_strictMono_tail (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ K : ℕ, ∃ s_step > (0 : ℝ),
      ∀ k ≥ K, s_step ≤ ‖L.rhoBranch2 (k + 1)‖ - ‖L.rhoBranch2 k‖ := by
  set u₂ : ℂ := (Real.pi : ℂ) / (L.a₂ * (L.l₂ : ℂ))
  have hu₂ : u₂ ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero L.ha₂_ne (Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'))
  have hu₂_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  obtain ⟨K_lin, hlin⟩ := linear_ray_norm_step_ge u₂ C₂ hu₂
  obtain ⟨k_ρ, C_ρ, hC_ρ, hrho⟩ := rhoBranch2_asymptotics L F
  set K : ℕ := max (max K_lin k_ρ) (Nat.ceil (12 * C_ρ / ‖u₂‖) + 1)
  refine ⟨K, ‖u₂‖ / 6, by positivity, fun k hk ↦ ?_⟩
  have hk_lin : K_lin ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_ρ : k_ρ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1 : 1 ≤ k := (Nat.le_add_left 1 _).trans ((le_max_right _ _).trans hk)
    exact_mod_cast h1
  have hk_C : 12 * C_ρ / ‖u₂‖ < (k : ℝ) := by
    have hnat : Nat.ceil (12 * C_ρ / ‖u₂‖) + 1 ≤ k := (le_max_right _ _).trans hk
    have hcast : ((Nat.ceil (12 * C_ρ / ‖u₂‖) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (12 * C_ρ / ‖u₂‖)]
  have hC_k : C_ρ / (k : ℝ) ≤ ‖u₂‖ / 12 := by
    rw [div_le_iff₀ hk_pos]
    have h1 : 12 * C_ρ ≤ (k : ℝ) * ‖u₂‖ := ((div_lt_iff₀ hu₂_pos).mp hk_C).le
    linarith
  have hC_k1 : C_ρ / ((k + 1 : ℕ) : ℝ) ≤ ‖u₂‖ / 12 := by
    refine le_trans (div_le_div_of_nonneg_left hC_ρ hk_pos ?_) hC_k
    exact_mod_cast Nat.le_succ k
  have hc_eq (m : ℕ) : L.asympRhoBranch2 m = (m : ℂ) * u₂ + C₂ := by
    rw [L.asympRhoBranch2_def]; dsimp only [u₂]; ring
  have hstep : ‖u₂‖ / 3 ≤ ‖L.asympRhoBranch2 (k + 1)‖ - ‖L.asympRhoBranch2 k‖ := by
    have h0 := hlin k hk_lin
    rw [show (k : ℂ) * u₂ + C₂ = L.asympRhoBranch2 k from (hc_eq k).symm,
      show (k + 1 : ℂ) * u₂ + C₂ = L.asympRhoBranch2 (k + 1) by rw [hc_eq (k + 1)]; push_cast; ring]
      at h0
    exact h0
  have he1 : ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ ≤ ‖u₂‖ / 12 :=
    (hrho k hk_ρ).2.2.2.1.trans hC_k
  have he2 : ‖L.rhoBranch2 (k + 1) - L.asympRhoBranch2 (k + 1)‖ ≤ ‖u₂‖ / 12 :=
    (hrho (k + 1) (Nat.le_succ_of_le hk_ρ)).2.2.2.1.trans hC_k1
  have htri1 : ‖L.asympRhoBranch2 (k + 1)‖ - ‖L.rhoBranch2 (k + 1)‖ ≤ ‖u₂‖ / 12 :=
    (norm_sub_norm_le _ _).trans (by simpa only [norm_sub_rev] using he2)
  have htri2 : ‖L.rhoBranch2 k‖ - ‖L.asympRhoBranch2 k‖ ≤ ‖u₂‖ / 12 :=
    (norm_sub_norm_le _ _).trans he1
  linarith

theorem tail_norm_strictMono_and_tendsto {f : ℕ → ℝ} {K : ℕ} {s : ℝ} (hs : 0 < s)
    (hstep : ∀ k ≥ K, s ≤ f (k + 1) - f k) :
    (∀ k ≥ K, f K + ((k - K : ℕ) : ℝ) * s ≤ f k) ∧
      (∀ ⦃a b : ℕ⦄, K ≤ a → a < b → f a < f b) ∧
      Tendsto f atTop atTop := by
  have hbound : ∀ m : ℕ, f K + (m : ℝ) * s ≤ f (K + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (K + m) (Nat.le_add_right K m)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [← Nat.add_assoc, hcast]
      linarith
  have hbound' : ∀ k ≥ K, f K + ((k - K : ℕ) : ℝ) * s ≤ f k := by
    intro k hk
    have h1 := hbound (k - K)
    rwa [Nat.add_sub_of_le hk] at h1
  have hmono : ∀ ⦃a b : ℕ⦄, K ≤ a → a < b → f a < f b := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => linarith [hstep a ha]
    | succ d ih =>
      have hprev := ih (by omega)
      have h1 := hstep (a + 1 + d) (by omega)
      rw [show a + 1 + d = a + d + 1 by omega] at h1
      rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega]
      linarith
  have htend : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨K + Nat.ceil (max (M - f K) 0 / s) + 1, fun k hk ↦ ?_⟩
    have hkK : K ≤ k := by omega
    have h1 := hbound' k hkK
    have hm : max (M - f K) 0 / s ≤ ((k - K : ℕ) : ℝ) := by
      have hnat : Nat.ceil (max (M - f K) 0 / s) ≤ k - K := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    have h2 : M - f K ≤ ((k - K : ℕ) : ℝ) * s := by
      calc
        M - f K ≤ max (M - f K) 0 := le_max_left _ _
        _ = (max (M - f K) 0 / s) * s := by field_simp [hs.ne']
        _ ≤ ((k - K : ℕ) : ℝ) * s := mul_le_mul_of_nonneg_right hm hs.le
    linarith
  exact ⟨hbound', hmono, htend⟩

/-! ### Part 3: Exhaustion of All Large Eigenvalues and Shared Off-Spectrum Cutoffs -/

theorem large_zero_in_tail_branches (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ (R_tail : ℝ) (K₁ K₂ : ℕ), 1 ≤ R_tail ∧
      (∀ z : ℂ, R_tail ≤ ‖z‖ → L.charDelta (z ^ 2) = 0 →
        (∃ m ≥ K₁, L.rhoBranch1 m = z ∨ L.rhoBranch1 m = -z) ∨
        (∃ m ≥ K₂, L.rhoBranch2 m = z ∨ L.rhoBranch2 m = -z)) := by
  obtain ⟨R₀, _, C, hC, hnear⟩ := charDelta_large_zero_near_asymp L F
  obtain ⟨kb1, M_im1, _, _, _, _, huniqb1⟩ := branch1_tail_properties L F rfl
  obtain ⟨kb2, _, _, huniqb2⟩ := branch2_tail_properties_im L F rfl
  set M_im : ℝ := M_im1 + |(shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁ * L.a₁).im| + C * ‖L.a₁‖ + 1
  have hM_im : 0 ≤ M_im := by positivity
  obtain ⟨R_th, hmem1⟩ :=
    mem_branch1_of_bounded_im_large_neg_re L F rfl kb1 huniqb1 M_im hM_im
  obtain ⟨M_th, hmem2⟩ := mem_branch2_of_large_im L F rfl kb2 huniqb2
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  set u₁ : ℂ := -((Real.pi : ℂ) / (L.a₁ * (L.l₁ : ℂ)))
  set u₂ : ℂ := (Real.pi : ℂ) / (L.a₂ * (L.l₂ : ℂ))
  have him_q : 0 < (L.a₁ / L.a₂).im := im_a1_div_a2_pos L
  set μ₂ : ℝ := (Real.pi / L.l₂) * (L.a₁ / L.a₂).im
  have hμ₂ : 0 < μ₂ := mul_pos (div_pos Real.pi_pos L.hl₂_pos) him_q
  have hc1_im : ∀ k : ℕ, |(L.asympRhoBranch1 k * L.a₁).im| = |(C₁ * L.a₁).im| := by
    intro k
    have hmul : L.asympRhoBranch1 k * L.a₁ =
        ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C₁ * L.a₁ := by
      rw [L.asympRhoBranch1_def, add_mul]
      have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
      push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
    rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
  have hc1_neg_re : ∀ k : ℕ,
      -(L.asympRhoBranch1 k * L.a₁).re = (k : ℝ) * (Real.pi / L.l₁) - (C₁ * L.a₁).re := by
    intro k
    have hmul : L.asympRhoBranch1 k * L.a₁ =
        ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C₁ * L.a₁ := by
      rw [L.asympRhoBranch1_def, add_mul]
      have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
      push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
    rw [hmul, Complex.add_re, Complex.ofReal_re]; ring
  have hc2_im : ∀ k : ℕ,
      (L.asympRhoBranch2 k * L.a₁).im = μ₂ * (k : ℝ) + (C₂ * L.a₁).im := by
    intro k
    have hmul : L.asympRhoBranch2 k * L.a₁ =
        (((k : ℝ) * (Real.pi / L.l₂) : ℝ) : ℂ) * (L.a₁ / L.a₂) + C₂ * L.a₁ := by
      rw [L.asympRhoBranch2_def, add_mul]
      have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
      push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
    rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [μ₂]; ring
  set k_req1 : ℕ :=
    Nat.ceil (max 0 ((R_th + |(C₁ * L.a₁).re| + C * ‖L.a₁‖ + 1) / (Real.pi / L.l₁))) + 1
  set k_req2 : ℕ :=
    Nat.ceil (max 0 ((M_th + |(C₂ * L.a₁).im| + C * ‖L.a₁‖ + 1) / μ₂)) + 1
  set R_c1 : ℝ := (k_req1 : ℝ) * ‖u₁‖ + ‖C₁‖
  set R_c2 : ℝ := (k_req2 : ℝ) * ‖u₂‖ + ‖C₂‖
  set R_tail : ℝ := max (max R₀ 1) (max R_c1 R_c2 + C + 1)
  refine ⟨R_tail, kb1, kb2, le_trans (le_max_right _ _) (le_max_left _ _), fun z hz hz0 ↦ ?_⟩
  have hzR₀ : R₀ ≤ ‖z‖ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hz)
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hz)
  have hz_rc1 : R_c1 + C + 1 ≤ ‖z‖ :=
    le_trans (by linarith [le_max_left R_c1 R_c2]) (le_trans (le_max_right _ _) hz)
  have hz_rc2 : R_c2 + C + 1 ≤ ‖z‖ :=
    le_trans (by linarith [le_max_right R_c1 R_c2]) (le_trans (le_max_right _ _) hz)
  have hbranch1_step : ∀ w : ℂ, 1 ≤ ‖w‖ → R_c1 + C + 1 ≤ ‖w‖ → L.charDelta (w ^ 2) = 0 →
      ∀ k : ℕ, ‖w - L.asympRhoBranch1 k‖ ≤ C / ‖w‖ →
      ∃ m ≥ kb1, L.rhoBranch1 m = w := by
    intro w hw1 hw_rc hw0 k hk
    have hwC : C / ‖w‖ ≤ C := div_le_self hC hw1
    have hk_ge : k_req1 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hc_le : ‖L.asympRhoBranch1 k‖ ≤ R_c1 := by
        rw [L.asympRhoBranch1_def]
        calc
          ‖-((k : ℂ) * Real.pi / (L.a₁ * ↑L.l₁)) + C₁‖
              ≤ ‖((k : ℂ) * u₁)‖ + ‖C₁‖ := by
                rw [show -((k : ℂ) * Real.pi / (L.a₁ * ↑L.l₁)) = (k : ℂ) * u₁ by
                  dsimp only [u₁]; ring]
                exact norm_add_le _ _
          _ = (k : ℝ) * ‖u₁‖ + ‖C₁‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ (k_req1 : ℝ) * ‖u₁‖ + ‖C₁‖ := by gcongr
      have htri : ‖w‖ ≤ ‖L.asympRhoBranch1 k‖ + C / ‖w‖ := by
        calc
          ‖w‖ = ‖L.asympRhoBranch1 k + (w - L.asympRhoBranch1 k)‖ := by ring_nf
          _ ≤ ‖L.asympRhoBranch1 k‖ + ‖w - L.asympRhoBranch1 k‖ := norm_add_le _ _
          _ ≤ ‖L.asympRhoBranch1 k‖ + C / ‖w‖ := add_le_add le_rfl hk
      linarith
    have hre_ge : R_th ≤ -(w * L.a₁).re := by
      have hdiff : -(w * L.a₁).re =
          -(L.asympRhoBranch1 k * L.a₁).re - ((w - L.asympRhoBranch1 k) * L.a₁).re := by
        have : w * L.a₁ = L.asympRhoBranch1 k * L.a₁ + (w - L.asympRhoBranch1 k) * L.a₁ := by ring
        rw [this, Complex.add_re]; ring
      have herr : |((w - L.asympRhoBranch1 k) * L.a₁).re| ≤ C * ‖L.a₁‖ := by
        calc
          |((w - L.asympRhoBranch1 k) * L.a₁).re| ≤ ‖(w - L.asympRhoBranch1 k) * L.a₁‖ :=
            Complex.abs_re_le_norm _
          _ = ‖w - L.asympRhoBranch1 k‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ (C / ‖w‖) * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
          _ ≤ C * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hwC (norm_nonneg _)
      have hpi_pos : 0 < Real.pi / L.l₁ := div_pos Real.pi_pos L.hl₁_pos
      have hk_real : (R_th + |(C₁ * L.a₁).re| + C * ‖L.a₁‖ + 1) / (Real.pi / L.l₁) ≤ (k : ℝ) := by
        have h1 : (Nat.ceil (max 0 ((R_th + |(C₁ * L.a₁).re| + C * ‖L.a₁‖ + 1) /
            (Real.pi / L.l₁))) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hk_ge
        exact (le_max_right _ _).trans ((Nat.le_ceil _).trans h1)
      have hk_mul : R_th + |(C₁ * L.a₁).re| + C * ‖L.a₁‖ + 1 ≤ (k : ℝ) * (Real.pi / L.l₁) :=
        ((div_le_iff₀ hpi_pos).mp hk_real).trans_eq rfl
      rw [hdiff, hc1_neg_re]
      linarith [le_abs_self (C₁ * L.a₁).re, le_abs_self ((w - L.asympRhoBranch1 k) * L.a₁).re]
    have him_le : |(w * L.a₁).im| ≤ M_im := by
      have hdiff : (w * L.a₁).im =
          (L.asympRhoBranch1 k * L.a₁).im + ((w - L.asympRhoBranch1 k) * L.a₁).im := by
        have : w * L.a₁ = L.asympRhoBranch1 k * L.a₁ + (w - L.asympRhoBranch1 k) * L.a₁ := by ring
        rw [this, Complex.add_im]
      have herr : |((w - L.asympRhoBranch1 k) * L.a₁).im| ≤ C * ‖L.a₁‖ := by
        calc
          |((w - L.asympRhoBranch1 k) * L.a₁).im| ≤ ‖(w - L.asympRhoBranch1 k) * L.a₁‖ :=
            Complex.abs_im_le_norm _
          _ = ‖w - L.asympRhoBranch1 k‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ C * ‖L.a₁‖ := mul_le_mul_of_nonneg_right (hk.trans hwC) (norm_nonneg _)
      rw [hdiff]
      calc
        |(L.asympRhoBranch1 k * L.a₁).im + ((w - L.asympRhoBranch1 k) * L.a₁).im|
            ≤ |(L.asympRhoBranch1 k * L.a₁).im| + |((w - L.asympRhoBranch1 k) * L.a₁).im| :=
              abs_add_le _ _
        _ ≤ |(C₁ * L.a₁).im| + C * ‖L.a₁‖ := by rw [hc1_im]; exact add_le_add le_rfl herr
        _ ≤ M_im := by dsimp only [M_im]; linarith
    exact hmem1 w hre_ge him_le hw0
  have hbranch2_step : ∀ w : ℂ, 1 ≤ ‖w‖ → R_c2 + C + 1 ≤ ‖w‖ → L.charDelta (w ^ 2) = 0 →
      ∀ k : ℕ, ‖w - L.asympRhoBranch2 k‖ ≤ C / ‖w‖ →
      ∃ m ≥ kb2, L.rhoBranch2 m = w := by
    intro w hw1 hw_rc hw0 k hk
    have hwC : C / ‖w‖ ≤ C := div_le_self hC hw1
    have hk_ge : k_req2 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hc_le : ‖L.asympRhoBranch2 k‖ ≤ R_c2 := by
        rw [L.asympRhoBranch2_def]
        calc
          ‖(k : ℂ) * Real.pi / (L.a₂ * ↑L.l₂) + C₂‖
              ≤ ‖((k : ℂ) * u₂)‖ + ‖C₂‖ := by
                rw [show (k : ℂ) * Real.pi / (L.a₂ * ↑L.l₂) = (k : ℂ) * u₂ by
                  dsimp only [u₂]; ring]
                exact norm_add_le _ _
          _ = (k : ℝ) * ‖u₂‖ + ‖C₂‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ (k_req2 : ℝ) * ‖u₂‖ + ‖C₂‖ := by gcongr
      have htri : ‖w‖ ≤ ‖L.asympRhoBranch2 k‖ + C / ‖w‖ := by
        calc
          ‖w‖ = ‖L.asympRhoBranch2 k + (w - L.asympRhoBranch2 k)‖ := by ring_nf
          _ ≤ ‖L.asympRhoBranch2 k‖ + ‖w - L.asympRhoBranch2 k‖ := norm_add_le _ _
          _ ≤ ‖L.asympRhoBranch2 k‖ + C / ‖w‖ := add_le_add le_rfl hk
      linarith
    have him_ge : M_th ≤ (w * L.a₁).im := by
      have hdiff : (w * L.a₁).im =
          (L.asympRhoBranch2 k * L.a₁).im + ((w - L.asympRhoBranch2 k) * L.a₁).im := by
        have : w * L.a₁ = L.asympRhoBranch2 k * L.a₁ + (w - L.asympRhoBranch2 k) * L.a₁ := by ring
        rw [this, Complex.add_im]
      have herr : |((w - L.asympRhoBranch2 k) * L.a₁).im| ≤ C * ‖L.a₁‖ := by
        calc
          |((w - L.asympRhoBranch2 k) * L.a₁).im| ≤ ‖(w - L.asympRhoBranch2 k) * L.a₁‖ :=
            Complex.abs_im_le_norm _
          _ = ‖w - L.asympRhoBranch2 k‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ C * ‖L.a₁‖ := mul_le_mul_of_nonneg_right (hk.trans hwC) (norm_nonneg _)
      have hk_real : (M_th + |(C₂ * L.a₁).im| + C * ‖L.a₁‖ + 1) / μ₂ ≤ (k : ℝ) := by
        have h1 : (Nat.ceil (max 0 ((M_th + |(C₂ * L.a₁).im| + C * ‖L.a₁‖ + 1) / μ₂)) : ℝ) ≤
            (k : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hk_ge
        exact (le_max_right _ _).trans ((Nat.le_ceil _).trans h1)
      have hk_mul : M_th + |(C₂ * L.a₁).im| + C * ‖L.a₁‖ + 1 ≤ μ₂ * (k : ℝ) := by
        nlinarith [((div_le_iff₀ hμ₂).mp hk_real)]
      rw [hdiff, hc2_im]
      linarith [neg_abs_le (C₂ * L.a₁).im, neg_abs_le ((w - L.asympRhoBranch2 k) * L.a₁).im]
    exact hmem2 w him_ge hw0
  rcases hnear z hzR₀ hz0 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, hm, hmeq⟩ := hbranch1_step z hz1 hz_rc1 hz0 k hk
    exact Or.inl ⟨m, hm, Or.inl hmeq⟩
  · have hk' : ‖(-z) - L.asympRhoBranch1 k‖ ≤ C / ‖-z‖ := by
      simpa only [norm_neg, show (-z) - L.asympRhoBranch1 k = -(z - -L.asympRhoBranch1 k) by ring]
        using hk
    obtain ⟨m, hm, hmeq⟩ := hbranch1_step (-z) (by simpa using hz1) (by simpa using hz_rc1)
      (by simpa [neg_sq] using hz0) k hk'
    exact Or.inl ⟨m, hm, Or.inr hmeq⟩
  · obtain ⟨m, hm, hmeq⟩ := hbranch2_step z hz1 hz_rc2 hz0 k hk
    exact Or.inr ⟨m, hm, Or.inl hmeq⟩
  · have hk' : ‖(-z) - L.asympRhoBranch2 k‖ ≤ C / ‖-z‖ := by
      simpa only [norm_neg, show (-z) - L.asympRhoBranch2 k = -(z - -L.asympRhoBranch2 k) by ring]
        using hk
    obtain ⟨m, hm, hmeq⟩ := hbranch2_step (-z) (by simpa using hz1) (by simpa using hz_rc2)
      (by simpa [neg_sq] using hz0) k hk'
    exact Or.inr ⟨m, hm, Or.inr hmeq⟩

theorem rhoBranch_pair_threshold_exists (L Ltilde : JumpSturmLiouville)
    {f ft : ℕ → ℂ} {δ r : ℝ} (hδ : 0 < δ) (hr1 : 1 ≤ r)
    (hoff : ∀ ρ : ℂ, ‖ρ‖ = r → ρ ∈ offSpectrumGDelta L δ ∩ offSpectrumGDelta Ltilde δ)
    (K_cut k_ρ k_ρt : ℕ)
    (hmono : ∀ ⦃a b : ℕ⦄, K_cut ≤ a → a < b → ‖f a‖ < ‖f b‖)
    (htend : Tendsto (fun k ↦ ‖f k‖) atTop atTop)
    (hzero : ∀ k ≥ k_ρ, L.charDelta ((f k) ^ 2) = 0)
    (hzerot : ∀ k ≥ k_ρt, Ltilde.charDelta ((ft k) ^ 2) = 0)
    (hkcut_ρ : k_ρ ≤ K_cut ∧ k_ρt ≤ K_cut)
    (hdiff : ∀ k ≥ K_cut, ‖f k - ft k‖ < δ)
    (hcut_lt : ∀ k ≤ K_cut, ‖f k‖ < r ∧ ‖ft k‖ < r) :
    ∃ m ≥ K_cut + 1, ∀ k : ℕ, (‖f k‖ < r ↔ k < m) ∧ (‖ft k‖ < r ↔ k < m) := by
  classical
  have hoffL : ∀ ρ : ℂ, ‖ρ‖ = r → ρ ∈ offSpectrumGDelta L δ := fun ρ hρ ↦ (hoff ρ hρ).1
  have hoffLt : ∀ ρ : ℂ, ‖ρ‖ = r → ρ ∈ offSpectrumGDelta Ltilde δ := fun ρ hρ ↦ (hoff ρ hρ).2
  have hex : ∃ k : ℕ, r < ‖f k‖ :=
    (tendsto_atTop.mp htend (r + 1)).exists.imp fun k hk ↦ by linarith
  set m : ℕ := Nat.find hex
  have hm_gt : r < ‖f m‖ := Nat.find_spec hex
  have hm_cut : K_cut + 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have := (hcut_lt m (Nat.le_of_lt_succ hlt)).1
    linarith
  have hm_L : ∀ k : ℕ, ‖f k‖ < r ↔ k < m := by
    intro k
    constructor
    · intro hk_lt
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have := hmono (by omega : K_cut ≤ m) hlt
        linarith
    · intro hk_lt
      by_contra hge
      push Not at hge
      have hnot := Nat.find_min hex hk_lt
      push Not at hnot
      have hk_ρ : k_ρ ≤ k := by
        by_contra hlt'
        push Not at hlt'
        have := (hcut_lt k (hlt'.le.trans hkcut_ρ.1)).1
        linarith
      have hsep :=
        abs_sub_norm_ge_of_forall_sphere_mem_offSpectrumGDelta (by linarith) hoffL (hzero k hk_ρ)
      have hne : ‖f k‖ ≠ r := fun heq ↦ by rw [heq, sub_self, abs_zero] at hsep; linarith
      exact hne (le_antisymm hnot hge)
  have hm_Lt : ∀ k : ℕ, ‖ft k‖ < r ↔ k < m := by
    intro k
    by_cases hk_cut : k ≤ K_cut
    · exact ⟨fun _ ↦ lt_of_le_of_lt hk_cut (by omega), fun _ ↦ (hcut_lt k hk_cut).2⟩
    · push Not at hk_cut
      have hk_ge : K_cut ≤ k := hk_cut.le
      have hsep_L := abs_sub_norm_ge_of_forall_sphere_mem_offSpectrumGDelta (by linarith) hoffL
        (hzero k (hkcut_ρ.1.trans hk_ge))
      have hsep_Lt := abs_sub_norm_ge_of_forall_sphere_mem_offSpectrumGDelta (by linarith) hoffLt
        (hzerot k (hkcut_ρ.2.trans hk_ge))
      have hnorm_diff : |‖f k‖ - ‖ft k‖| < δ := (abs_norm_sub_norm_le _ _).trans_lt (hdiff k hk_ge)
      rw [← hm_L k]
      constructor <;> intro h
      · by_contra hge
        push Not at hge
        have : ‖f k‖ ≠ r := fun h' ↦ by rw [h', sub_self, abs_zero] at hsep_L; linarith
        rw [abs_sub_comm] at hsep_L
        have h1 : δ ≤ ‖f k‖ - r := by
          linarith [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hge this.symm))]
        have h2 : δ ≤ r - ‖ft k‖ := by linarith [abs_of_pos (sub_pos.mpr h)]
        linarith [le_abs_self (‖f k‖ - ‖ft k‖)]
      · by_contra hge
        push Not at hge
        have h1 : δ ≤ r - ‖f k‖ := by linarith [abs_of_pos (sub_pos.mpr h)]
        have : ‖ft k‖ ≠ r := fun h' ↦ by rw [h', sub_self, abs_zero] at hsep_Lt; linarith
        rw [abs_sub_comm] at hsep_Lt
        have h2 : δ ≤ ‖ft k‖ - r := by
          linarith [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hge this.symm))]
        linarith [neg_le_abs (‖f k‖ - ‖ft k‖)]
  exact ⟨m, hm_cut, fun k ↦ ⟨hm_L k, hm_Lt k⟩⟩

end Papers.arxiv_2402_05697
