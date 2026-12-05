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

public import Papers.arxiv_2402_05697.MainEquationKernelEstimates

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green Kernel Representation and Ray Separation on `[0, b]`

This module proves the uniform `θ_k`-scaled disk bound on `φ'(z², x)`, the global integral
representation of `greenKernelDEvalLeft L lam mu x` for all `(lam, mu) ∈ ℂ²` (including `lam = mu`),
and the spectral ray quadratic separation estimates used to bound `D(x, z₁², z₂²)` on `[0, b]`
for V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `phiDerivLeft_ball_theta_bound`: uniform `θ_k`-scaled disk bound on `φ'(z², x)` on `[0, b]`.
* `greenKernelDEvalLeft_eq_integral`: `D(x, λ, μ) = a₁² ∫₀ˣ φ(λ, t) φ(μ, t) dt` for all `λ, μ`.
* `same_branch_sq_sep`, `cross_branch_sq_sep`: ray quadratic separation bounds for `z₁² - z₂²`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 360–398: estimates on
  `φ`, `φ'`, and `D(x, λ, μ)` leading to Eq. `(3.4)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-- Uniform `θ_k`-scaled disk bound on `L₀.phiDerivLeft (z ^ 2) x` for
`z ∈ closedBall (P.rhot k) (1 / 2)`. -/
theorem phiDerivLeft_ball_theta_bound {L Ltilde L₀ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₀]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₀ : L₀.b = L.b) (ha₁₀ : L₀.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) :
    ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) {z : ℂ}, z ∈ closedBall (P.rhot k) (1 / 2) →
      ∀ x ∈ Icc 0 L₀.b, ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C * (‖z‖ + 1) * P.theta k := by
  obtain ⟨C_φ', hC_φ', hphi'⟩ := phiDeriv_expGrowth_bound_left L₀ (canonicalBirkhoffSectorFSS L₀)
  obtain ⟨C_φ, hC_φ, hphi⟩ := phi_expGrowth_bound_left L₀ (canonicalBirkhoffSectorFSS L₀)
  obtain ⟨C_e, hC_e, hexp⟩ := theta_expGrowth_bound hT hb ha₁ ha₂ hd₁ P
  set M_q : ℝ := (∫ t in (0 : ℝ)..L₀.b, ‖L₀.q t‖) + L₀.b * ‖L₀.a₁‖ ^ 2
  set C_small : ℝ := ‖L₀.h‖ + C_φ * (Real.exp (‖L₀.a₁‖ * L₀.b)) * M_q
  set C_big : ℝ := C_φ' * C_e
  have hMq_nn : 0 ≤ M_q :=
    add_nonneg (intervalIntegral.integral_nonneg L₀.hb_pos.le fun _ _ ↦ norm_nonneg _)
      (mul_nonneg L₀.hb_pos.le (sq_nonneg _))
  have hC_sm : 0 ≤ C_small :=
    add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC_φ.le (Real.exp_pos _).le) hMq_nn)
  have hC_bg : 0 ≤ C_big := mul_nonneg hC_φ'.le hC_e.le
  refine ⟨max C_small C_big, le_trans hC_sm (le_max_left _ _), fun k z hz x hx ↦ ?_⟩
  by_cases hz1 : 1 ≤ ‖z‖
  · have h1 := hphi' z hz1 x hx
    have h2 := hexp k hz x (by rwa [hb₀] at hx)
    rw [← ha₁₀] at h2
    calc
      ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C_φ' * ‖z‖ * ‖expGrowthE L₀.a₁ z x‖ := h1
      _ ≤ C_φ' * (‖z‖ + 1) * (C_e * P.theta k) := by
        have hz_pos : 0 ≤ ‖z‖ := norm_nonneg z
        have he_nn : 0 ≤ ‖expGrowthE L₀.a₁ z x‖ := norm_nonneg _
        have hmul := mul_le_mul (by linarith : ‖z‖ ≤ ‖z‖ + 1) h2 he_nn (by positivity)
        nlinarith [hC_φ'.le]
      _ = C_big * (‖z‖ + 1) * P.theta k := by dsimp only [C_big]; ring
      _ ≤ max C_small C_big * (‖z‖ + 1) * P.theta k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (P.theta_pos k).le
  · push Not at hz1
    have hode := (L₀.phi_isJumpODESol (z ^ 2)).1
    have hint := hode.2.2.2 x hx
    rw [L₀.phiDerivLeft_zero] at hint
    have heq : L₀.phiDerivLeft (z ^ 2) x =
        L₀.h + ∫ t in (0 : ℝ)..x, (L₀.q t - z ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (z ^ 2) t := by
      linear_combination hint
    have hsub : Icc 0 x ⊆ Icc 0 L₀.b := Icc_subset_Icc le_rfl hx.2
    have hq_cx : IntervalIntegrable L₀.q volume 0 x :=
      L₀.hq_int_left.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le L₀.hb_pos.le]; exact hsub)
    have hphi_u : ContinuousOn (L₀.phiLeft (z ^ 2)) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]; exact hode.1.mono hsub
    have hf_int : IntervalIntegrable
        (fun t ↦ (L₀.q t - z ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (z ^ 2) t) volume 0 x :=
      (hq_cx.sub intervalIntegrable_const).mul_continuousOn hphi_u
    have hbound_t : ∀ t ∈ Icc 0 x,
        ‖(L₀.q t - z ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (z ^ 2) t‖ ≤
          (‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2) * (C_φ * Real.exp (‖L₀.a₁‖ * L₀.b)) := by
      intro t ht
      have ht_b : t ∈ Icc 0 L₀.b := hsub ht
      have hqt : ‖L₀.q t - z ^ 2 * L₀.a₁ ^ 2‖ ≤ ‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2 := by
        calc
          ‖L₀.q t - z ^ 2 * L₀.a₁ ^ 2‖ ≤ ‖L₀.q t‖ + ‖z ^ 2 * L₀.a₁ ^ 2‖ := norm_sub_le _ _
          _ = ‖L₀.q t‖ + ‖z‖ ^ 2 * ‖L₀.a₁‖ ^ 2 := by rw [norm_mul, norm_pow, norm_pow]
          _ ≤ ‖L₀.q t‖ + 1 * ‖L₀.a₁‖ ^ 2 := by
            gcongr; exact (sq_le_one_iff₀ (norm_nonneg z)).mpr hz1.le
          _ = ‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2 := by ring
      have hexp_t : ‖expGrowthE L₀.a₁ z t‖ ≤ Real.exp (‖L₀.a₁‖ * L₀.b) := by
        rw [norm_expGrowthE]
        refine Real.exp_le_exp.mpr ?_
        have him : |(z * L₀.a₁).im| ≤ ‖L₀.a₁‖ :=
          (Complex.abs_im_le_norm _).trans (by rw [norm_mul]; nlinarith [norm_nonneg L₀.a₁])
        exact mul_le_mul him ht_b.2 ht_b.1 (norm_nonneg _)
      have hphi_t : ‖L₀.phiLeft (z ^ 2) t‖ ≤ C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) :=
        (hphi z t ht_b).trans (mul_le_mul_of_nonneg_left hexp_t hC_φ.le)
      rw [norm_mul]
      exact mul_le_mul hqt hphi_t (norm_nonneg _) (by positivity)
    have hg_int : IntervalIntegrable
        (fun t ↦ (‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2) * (C_φ * Real.exp (‖L₀.a₁‖ * L₀.b))) volume 0 x :=
      (hq_cx.norm.add intervalIntegrable_const).mul_const _
    have hint_le : ‖∫ t in (0 : ℝ)..x,
        (L₀.q t - z ^ 2 * L₀.a₁ ^ 2) * L₀.phiLeft (z ^ 2) t‖ ≤
        C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) * M_q := by
      calc
        ‖∫ t in (0 : ℝ)..x, _‖ ≤ ∫ t in (0 : ℝ)..x, ‖_‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ t in (0 : ℝ)..x,
            (‖L₀.q t‖ + ‖L₀.a₁‖ ^ 2) * (C_φ * Real.exp (‖L₀.a₁‖ * L₀.b)) :=
          intervalIntegral.integral_mono_on hx.1 hf_int.norm hg_int hbound_t
        _ = (C_φ * Real.exp (‖L₀.a₁‖ * L₀.b)) * ((∫ t in (0 : ℝ)..x, ‖L₀.q t‖) +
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
            linarith
          have hconst_nn : 0 ≤ C_φ * Real.exp (‖L₀.a₁‖ * L₀.b) := by positivity
          have hx_le : x * ‖L₀.a₁‖ ^ 2 ≤ L₀.b * ‖L₀.a₁‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
          dsimp only [M_q]; nlinarith
    have hcs_le : ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C_small := by
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hint_le)
    have hth_ge : 1 ≤ P.theta k := by
      have hth_case : P.theta k = 1 ∨ ∃ m : ℕ, k = P.K_init + 2 * m + 1 := by
        by_cases hk : k < P.K_init
        · exact Or.inl (P.rho_prefix k hk)
        · by_cases hev : (k - P.K_init) % 2 = 0
          · exact Or.inl (P.rho_branch1 ((k - P.K_init) / 2) |>.2.2 |> fun h ↦ by
              rwa [show P.K_init + 2 * ((k - P.K_init) / 2) = k by omega] at h)
          · exact Or.inr ⟨(k - P.K_init) / 2, by omega⟩
      rcases hth_case with h1 | ⟨m, rfl⟩
      · rw [h1]
      · rw [(P.rho_branch2 m).2.2, Real.one_le_exp_iff]
        have hcos := cos_alphaAngle_neg P.hφ₂ P.hφ₁₂ P.hφ₁
        have h1 : 0 ≤ (P.k₂ + m : ℝ) * Real.pi * P.r₁ * L.l₁ / (P.r₂ * L.l₂) := by
          have := P.hr₁.le; have := P.hr₂; have := L.hl₁_pos; have := L.hl₂_pos; positivity
        nlinarith
    calc
      ‖L₀.phiDerivLeft (z ^ 2) x‖ ≤ C_small := hcs_le
      _ ≤ C_small * (‖z‖ + 1) * P.theta k := by
        have h1 : 1 ≤ (‖z‖ + 1) * P.theta k := by nlinarith [norm_nonneg z]
        nlinarith
      _ ≤ max C_small C_big * (‖z‖ + 1) * P.theta k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (P.theta_pos k).le

/-- Exact integral representation of `greenKernelDEvalLeft L lam mu x` for ALL `lam, mu : ℂ`
and `x ∈ Icc 0 L.b` (including the diagonal `lam = mu`). -/
theorem greenKernelDEvalLeft_eq_integral (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (lam mu : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    greenKernelDEvalLeft L lam mu x =
      L.a₁ ^ 2 * ∫ t in (0 : ℝ)..x, L.phiLeft lam t * L.phiLeft mu t := by
  have heq_ne : ∀ {z : ℂ}, z ≠ mu →
      greenKernelDEvalLeft L z mu x =
        L.a₁ ^ 2 * ∫ t in (0 : ℝ)..x, L.phiLeft z t * L.phiLeft mu t := by
    intro z hzne
    have hsub : z - mu ≠ 0 := sub_ne_zero.mpr hzne
    have h1 := sub_mul_greenKernelDEvalLeft L z mu x
    have hlag := wronskian_lagrange_on_Icc L.hq_int_left
      (L.phi_isJumpODESol z).1 (L.phi_isJumpODESol mu).1 hx
    have hw0 : wronskian (L.phiLeft z) (L.phiDerivLeft z) (L.phiLeft mu) (L.phiDerivLeft mu) 0 =
        0 := by
      simp only [wronskian_apply, L.phiLeft_zero, L.phiDerivLeft_zero]; ring
    rw [hw0, sub_zero] at hlag
    have hmul : (z - mu) * greenKernelDEvalLeft L z mu x =
        (z - mu) * (L.a₁ ^ 2 * ∫ t in (0 : ℝ)..x, L.phiLeft z t * L.phiLeft mu t) := by
      rw [h1, hlag]; ring
    exact mul_left_cancel₀ hsub hmul
  by_cases hne : lam = mu
  · subst hne
    have hcont1 : ContinuousAt (fun z ↦ greenKernelDEvalLeft L z lam x) lam :=
      (differentiable_greenKernelDEvalLeft_fst L lam hx).continuous.continuousAt
    obtain ⟨C_φ, _, hphi⟩ := phi_expGrowth_bound_left L (canonicalBirkhoffSectorFSS L)
    set R_b : ℝ := Real.sqrt (‖lam‖ + 1)
    set M_left : ℝ := C_φ * Real.exp (‖L.a₁‖ * R_b * L.b)
    have hsub : Icc 0 x ⊆ Icc 0 L.b := Icc_subset_Icc le_rfl hx.2
    have hphi_mu_u : ContinuousOn (L.phiLeft lam) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]; exact (L.phi_isJumpODESol lam).1.1.mono hsub
    have hcont2 : Tendsto (fun z : ℂ ↦ L.a₁ ^ 2 * ∫ t in (0 : ℝ)..x,
        L.phiLeft z t * L.phiLeft lam t)
        (𝓝 lam) (𝓝 (L.a₁ ^ 2 * ∫ t in (0 : ℝ)..x, L.phiLeft lam t * L.phiLeft lam t)) := by
      refine tendsto_const_nhds.mul ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun t ↦ M_left * ‖L.phiLeft lam t‖)
        (Eventually.of_forall fun z ↦ ?_)
        (Filter.Eventually.mono (ball_mem_nhds lam zero_lt_one)
          fun z hz ↦ ae_of_all volume fun t ht ↦ ?_)
        (hphi_mu_u.norm.intervalIntegrable.const_mul M_left)
        (ae_of_all volume fun t ht ↦ ?_)
      · have hphi_z_u : ContinuousOn (L.phiLeft z) (uIcc 0 x) := by
          rw [uIcc_of_le hx.1]; exact (L.phi_isJumpODESol z).1.1.mono hsub
        have hcont : ContinuousOn (fun t ↦ L.phiLeft z t * L.phiLeft lam t) (Ι 0 x) :=
          (hphi_z_u.mul hphi_mu_u).mono uIoc_subset_uIcc
        exact hcont.aestronglyMeasurable measurableSet_uIoc
      · rw [uIoc_of_le hx.1] at ht
        have ht_b : t ∈ Icc 0 L.b := hsub ⟨ht.1.le, ht.2⟩
        set ρ := sqrtUpperHalf z
        have hρ_sq : ρ ^ 2 = z := sq_sqrtUpperHalf z
        have hρ_norm : ‖ρ‖ ≤ R_b := by
          rw [dist_eq_norm] at hz
          have hz_le : ‖z‖ ≤ ‖lam‖ + 1 := by
            have := norm_add_le (z - lam) lam
            rw [sub_add_cancel] at this; linarith
          have hsq : ‖ρ‖ ^ 2 ≤ R_b ^ 2 := by
            rw [← norm_pow, hρ_sq, Real.sq_sqrt (by positivity)]; exact hz_le
          exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
        have hexp_t : ‖expGrowthE L.a₁ ρ t‖ ≤ Real.exp (‖L.a₁‖ * R_b * L.b) := by
          rw [norm_expGrowthE]
          refine Real.exp_le_exp.mpr ?_
          have him : |(ρ * L.a₁).im| ≤ ‖L.a₁‖ * R_b := by
            calc
              |(ρ * L.a₁).im| ≤ ‖ρ * L.a₁‖ := Complex.abs_im_le_norm _
              _ = ‖ρ‖ * ‖L.a₁‖ := norm_mul _ _
              _ ≤ R_b * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hρ_norm (norm_nonneg _)
              _ = ‖L.a₁‖ * R_b := mul_comm _ _
          exact mul_le_mul him ht_b.2 ht_b.1 (by positivity)
        have hphi_t : ‖L.phiLeft z t‖ ≤ M_left := by
          rw [← hρ_sq]
          exact (hphi ρ t ht_b).trans (mul_le_mul_of_nonneg_left hexp_t (by positivity))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hphi_t (norm_nonneg _)
      · rw [uIoc_of_le hx.1] at ht
        exact ((L.differentiable_phiLeft (hsub ⟨ht.1.le, ht.2⟩)).continuous.continuousAt.tendsto.mul
          tendsto_const_nhds)
    have h1' : Tendsto (fun z ↦ greenKernelDEvalLeft L z lam x) (𝓝[≠] lam)
        (𝓝 (greenKernelDEvalLeft L lam lam x)) := hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have h2' : Tendsto (fun z ↦ greenKernelDEvalLeft L z lam x) (𝓝[≠] lam)
        (𝓝 (L.a₁ ^ 2 * ∫ t in (0 : ℝ)..x, L.phiLeft lam t * L.phiLeft lam t)) := by
      refine (hcont2.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (heq_ne hz).symm
    exact tendsto_nhds_unique h1' h2'
  · exact heq_ne hne

/-- Quadratic separation lower bound on `‖z₁ ^ 2 - z₂ ^ 2‖` for two points near the same
asymptotic ray with spacing `s` and ray angle `ϑ`. -/
theorem same_branch_sq_sep {s E k_b m₁ m₂ : ℝ} {ϑ : ℝ} {z₁ z₂ err₁ err₂ : ℂ}
    (hs : 0 < s) (hE : 0 ≤ E) (hk_b : 0 ≤ k_b) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (he₁ : ‖err₁‖ ≤ E) (he₂ : ‖err₂‖ ≤ E)
    (hz₁ : z₁ = (((k_b + m₁) * s : ℝ) : ℂ) * Complex.exp (Complex.I * ↑ϑ) + err₁)
    (hz₂ : z₂ = (((k_b + m₂) * s : ℝ) : ℂ) * Complex.exp (Complex.I * ↑ϑ) + err₂)
    (hdiff : 4 * E / s + 2 ≤ |m₁ - m₂|)
    (hm₁_big : 4 * E + 2 ≤ m₁ * s) (hm₂_big : 4 * E + 2 ≤ m₂ * s) :
    (s / 12) * (‖z₁‖ + ‖z₂‖ + 1) * (2 * |m₁ - m₂| + 1) ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := by
  have h1_unit : ‖Complex.exp (Complex.I * (ϑ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hsub_ge : (s / 2) * |m₁ - m₂| ≤ ‖z₁ - z₂‖ := by
    have hsplit : z₁ - z₂ = (((m₁ - m₂) * s : ℝ) : ℂ) * Complex.exp (Complex.I * ↑ϑ) +
        (err₁ - err₂) := by
      rw [hz₁, hz₂]; push_cast; ring
    have hlead : ‖(((m₁ - m₂) * s : ℝ) : ℂ) * Complex.exp (Complex.I * ↑ϑ)‖ = |m₁ - m₂| * s := by
      rw [norm_mul, Complex.norm_real, h1_unit, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hs]
    have herr : ‖err₁ - err₂‖ ≤ 2 * E := by
      have := norm_sub_le err₁ err₂; linarith
    have htri := norm_sub_norm_le ((((m₁ - m₂) * s : ℝ) : ℂ) * Complex.exp (Complex.I * ↑ϑ))
      (-(err₁ - err₂))
    rw [sub_neg_eq_add, ← hsplit, norm_neg, hlead] at htri
    have h2E : 2 * E ≤ (s / 2) * |m₁ - m₂| := by
      have h1 : 4 * E / s ≤ |m₁ - m₂| := by linarith
      have h2 := (div_le_iff₀ hs).mp h1
      linarith
    linarith
  have h2m_ge : (s / 6) * (2 * |m₁ - m₂| + 1) ≤ ‖z₁ - z₂‖ := by
    have h2 : 2 ≤ |m₁ - m₂| := by
      have : 0 ≤ 4 * E / s := by positivity
      linarith
    have h3 : 2 * |m₁ - m₂| + 1 ≤ 3 * |m₁ - m₂| := by linarith
    nlinarith
  have hz_sum_le : ‖z₁‖ + ‖z₂‖ + 1 ≤ (2 * k_b + m₁ + m₂) * s + (2 * E + 1) := by
    have h1 : ‖z₁‖ ≤ (k_b + m₁) * s + E := by
      rw [hz₁]
      refine (norm_add_le _ _).trans (add_le_add ?_ he₁)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h1_unit, mul_one]
    have h2 : ‖z₂‖ ≤ (k_b + m₂) * s + E := by
      rw [hz₂]
      refine (norm_add_le _ _).trans (add_le_add ?_ he₂)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h1_unit, mul_one]
    linarith
  have hadd_ge : (1 / 2 : ℝ) * (‖z₁‖ + ‖z₂‖ + 1) ≤ ‖z₁ + z₂‖ := by
    have hsplit : z₁ + z₂ = (((2 * k_b + m₁ + m₂) * s : ℝ) : ℂ) *
        Complex.exp (Complex.I * ↑ϑ) + (err₁ + err₂) := by
      rw [hz₁, hz₂]; push_cast; ring
    have hlead : ‖(((2 * k_b + m₁ + m₂) * s : ℝ) : ℂ) * Complex.exp (Complex.I * ↑ϑ)‖ =
        (2 * k_b + m₁ + m₂) * s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h1_unit, mul_one]
    have herr : ‖err₁ + err₂‖ ≤ 2 * E := (norm_add_le err₁ err₂).trans (by linarith)
    have htri := norm_sub_norm_le ((((2 * k_b + m₁ + m₂) * s : ℝ) : ℂ) *
        Complex.exp (Complex.I * ↑ϑ)) (-(err₁ + err₂))
    rw [sub_neg_eq_add, ← hsplit, norm_neg, hlead] at htri
    have hbig : 6 * E + 1 ≤ (2 * k_b + m₁ + m₂) * s := by
      have : 0 ≤ 2 * k_b * s := by positivity
      linarith
    linarith
  have hsq : z₁ ^ 2 - z₂ ^ 2 = (z₁ - z₂) * (z₁ + z₂) := by ring
  rw [hsq, norm_mul]
  calc
    (s / 12) * (‖z₁‖ + ‖z₂‖ + 1) * (2 * |m₁ - m₂| + 1)
        = ((s / 6) * (2 * |m₁ - m₂| + 1)) * ((1 / 2 : ℝ) * (‖z₁‖ + ‖z₂‖ + 1)) := by ring
    _ ≤ ‖z₁ - z₂‖ * ‖z₁ + z₂‖ := mul_le_mul h2m_ge hadd_ge (by positivity) (norm_nonneg _)

/-- Quadratic separation lower bound on `‖z₁ ^ 2 - z₂ ^ 2‖` across the two distinct
asymptotic spectral branches. -/
theorem cross_branch_sq_sep {c_sep s₁ s₂ s_min E K_init k₁ k₂ m₁ m₂ n k φ₁ φ₂ : ℝ}
    {z₁ z₂ err₁ err₂ : ℂ}
    (hc_sep : 0 < c_sep) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs_min : 0 < s_min)
    (hs1_min : s_min ≤ s₁) (hs2_min : s_min ≤ s₂) (hE : 0 ≤ E)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hn0 : 0 ≤ n) (hk0 : 0 ≤ k)
    (he₁ : ‖err₁‖ ≤ E) (he₂ : ‖err₂‖ ≤ E)
    (hz₁ : z₁ = (((k₁ + m₁) * s₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(Real.pi - φ₁)) + err₁)
    (hz₂ : z₂ = (((k₂ + m₂) * s₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(-φ₂)) + err₂)
    (hn_le : n ≤ K_init + 2 * m₁ + 1) (hk_le : k ≤ K_init + 2 * m₂ + 1)
    (hm_sum : K_init + 2 ≤ m₁ + m₂)
    (hm₁_big : 8 * E + 4 * E ^ 2 + 2 ≤ c_sep * (m₁ * s_min))
    (hm₂_big : 8 * E + 4 * E ^ 2 + 2 ≤ c_sep * (m₂ * s_min))
    (hm_E : 2 * E + 1 ≤ (m₁ + m₂) * s_min)
    (hray : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
      c_sep * (s + t) ≤ ‖(s : ℂ) * Complex.exp (2 * Complex.I * (↑Real.pi - ↑φ₁)) -
        (t : ℂ) * Complex.exp (-2 * Complex.I * ↑φ₂)‖) :
    (c_sep * s_min / 32) * (‖z₁‖ + ‖z₂‖ + 1) * (|n - k| + 1) ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := by
  set A₁ : ℝ := (k₁ + m₁) * s₁
  set A₂ : ℝ := (k₂ + m₂) * s₂
  have hA₁_ge : m₁ * s_min ≤ A₁ :=
    mul_le_mul (by linarith only [hk₁]) hs1_min hs_min.le (by positivity)
  have hA₂_ge : m₂ * s_min ≤ A₂ :=
    mul_le_mul (by linarith only [hk₂]) hs2_min hs_min.le (by positivity)
  have hcA₁ : 8 * E + 4 * E ^ 2 + 2 ≤ c_sep * A₁ := by
    have hmul : c_sep * (m₁ * s_min) ≤ c_sep * A₁ := mul_le_mul_of_nonneg_left hA₁_ge hc_sep.le
    linarith only [hm₁_big, hmul]
  have hcA₂ : 8 * E + 4 * E ^ 2 + 2 ≤ c_sep * A₂ := by
    have hmul : c_sep * (m₂ * s_min) ≤ c_sep * A₂ := mul_le_mul_of_nonneg_left hA₂_ge hc_sep.le
    linarith only [hm₂_big, hmul]
  have hc_le2 : c_sep ≤ 2 := by
    have h := hray 1 0 zero_le_one le_rfl
    simp only [add_zero, mul_one, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, sub_zero,
      one_mul] at h
    have hnorm : ‖Complex.exp (2 * Complex.I * (↑Real.pi - ↑φ₁))‖ = 1 := by
      have hid : 2 * Complex.I * (↑Real.pi - ↑φ₁) =
          ((2 * (Real.pi - φ₁) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hid, Complex.norm_exp_ofReal_mul_I]
    linarith only [h, hnorm]
  have hA₁_ge1 : 1 ≤ A₁ := by
    have hnn : 0 ≤ 8 * E + 4 * E ^ 2 := by positivity
    have hA1_nn : 0 ≤ A₁ := by positivity
    nlinarith only [hcA₁, hc_le2, hnn, hA1_nn, hc_sep.le]
  have hA₂_ge1 : 1 ≤ A₂ := by
    have hnn : 0 ≤ 8 * E + 4 * E ^ 2 := by positivity
    have hA2_nn : 0 ≤ A₂ := by positivity
    nlinarith only [hcA₂, hc_le2, hnn, hA2_nn, hc_sep.le]
  have he_b1 : 2 * E * A₁ + E ^ 2 ≤ (c_sep / 2) * A₁ ^ 2 := by
    have h8E : 8 * E ≤ c_sep * A₁ := by
      have hnn : 0 ≤ 4 * E ^ 2 + 2 := by positivity
      linarith only [hcA₁, hnn]
    have h1 : 8 * E * A₁ ≤ c_sep * A₁ ^ 2 := by
      have : (8 * E) * A₁ ≤ (c_sep * A₁) * A₁ := mul_le_mul_of_nonneg_right h8E (by positivity)
      linarith only [this]
    have h2 : 4 * E ^ 2 ≤ c_sep * A₁ ^ 2 := by
      have hsub : 4 * E ^ 2 ≤ c_sep * A₁ := by
        have hnn : 0 ≤ 8 * E + 2 := by positivity
        linarith only [hcA₁, hnn]
      have hcA_nn : 0 ≤ c_sep * A₁ := by positivity
      nlinarith only [hsub, hA₁_ge1, hcA_nn]
    linarith only [h1, h2]
  have he_b2 : 2 * E * A₂ + E ^ 2 ≤ (c_sep / 2) * A₂ ^ 2 := by
    have h8E : 8 * E ≤ c_sep * A₂ := by
      have hnn : 0 ≤ 4 * E ^ 2 + 2 := by positivity
      linarith only [hcA₂, hnn]
    have h1 : 8 * E * A₂ ≤ c_sep * A₂ ^ 2 := by
      have : (8 * E) * A₂ ≤ (c_sep * A₂) * A₂ := mul_le_mul_of_nonneg_right h8E (by positivity)
      linarith only [this]
    have h2 : 4 * E ^ 2 ≤ c_sep * A₂ ^ 2 := by
      have hsub : 4 * E ^ 2 ≤ c_sep * A₂ := by
        have hnn : 0 ≤ 8 * E + 2 := by positivity
        linarith only [hcA₂, hnn]
      have hcA_nn : 0 ≤ c_sep * A₂ := by positivity
      nlinarith only [hsub, hA₂_ge1, hcA_nn]
    linarith only [h1, h2]
  set u₁ : ℂ := Complex.exp (Complex.I * ↑(Real.pi - φ₁))
  set u₂ : ℂ := Complex.exp (Complex.I * ↑(-φ₂))
  have hu₁ : ‖u₁‖ = 1 := by dsimp only [u₁]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hu₂ : ‖u₂‖ = 1 := by dsimp only [u₂]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hsq1 : z₁ ^ 2 - z₂ ^ 2 =
      ((A₁ ^ 2 : ℂ) * Complex.exp (2 * Complex.I * (↑Real.pi - ↑φ₁)) -
        (A₂ ^ 2 : ℂ) * Complex.exp (-2 * Complex.I * ↑φ₂)) +
      ((2 * (A₁ : ℂ) * u₁ * err₁ + err₁ ^ 2) - (2 * (A₂ : ℂ) * u₂ * err₂ + err₂ ^ 2)) := by
    have h1 : u₁ ^ 2 = Complex.exp (2 * Complex.I * (↑Real.pi - ↑φ₁)) := by
      dsimp only [u₁]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : u₂ ^ 2 = Complex.exp (-2 * Complex.I * ↑φ₂) := by
      dsimp only [u₂]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hz1' : z₁ = (A₁ : ℂ) * u₁ + err₁ := hz₁
    have hz2' : z₂ = (A₂ : ℂ) * u₂ + err₂ := hz₂
    rw [hz1', hz2']
    calc
      ((A₁ : ℂ) * u₁ + err₁) ^ 2 - ((A₂ : ℂ) * u₂ + err₂) ^ 2
          = ((A₁ : ℂ) ^ 2 * u₁ ^ 2 - (A₂ : ℂ) ^ 2 * u₂ ^ 2) +
              ((2 * (A₁ : ℂ) * u₁ * err₁ + err₁ ^ 2) -
                (2 * (A₂ : ℂ) * u₂ * err₂ + err₂ ^ 2)) := by ring
      _ = ((A₁ ^ 2 : ℂ) * Complex.exp (2 * Complex.I * (↑Real.pi - ↑φ₁)) -
            (A₂ ^ 2 : ℂ) * Complex.exp (-2 * Complex.I * ↑φ₂)) +
          ((2 * (A₁ : ℂ) * u₁ * err₁ + err₁ ^ 2) -
            (2 * (A₂ : ℂ) * u₂ * err₂ + err₂ ^ 2)) := by
          rw [h1, h2]
  have herr_tot : ‖(2 * (A₁ : ℂ) * u₁ * err₁ + err₁ ^ 2) -
      (2 * (A₂ : ℂ) * u₂ * err₂ + err₂ ^ 2)‖ ≤ (c_sep / 2) * (A₁ ^ 2 + A₂ ^ 2) := by
    have hA1_nn : 0 ≤ A₁ := by positivity
    have hA2_nn : 0 ≤ A₂ := by positivity
    have h1 : ‖2 * (A₁ : ℂ) * u₁ * err₁ + err₁ ^ 2‖ ≤ 2 * E * A₁ + E ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hA1_nn, hu₁, mul_one]
        nlinarith only [he₁, hA1_nn]
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) he₁ 2
    have h2 : ‖2 * (A₂ : ℂ) * u₂ * err₂ + err₂ ^ 2‖ ≤ 2 * E * A₂ + E ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hA2_nn, hu₂, mul_one]
        nlinarith only [he₂, hA2_nn]
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) he₂ 2
    have hadd := (norm_sub_le _ _).trans (add_le_add h1 h2)
    linarith only [hadd, he_b1, he_b2]
  have hmain_low : (c_sep / 4) * (A₁ + A₂) ^ 2 ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := by
    have hsep := hray (A₁ ^ 2) (A₂ ^ 2) (sq_nonneg _) (sq_nonneg _)
    push_cast at hsep
    have htri := norm_sub_norm_le
      ((A₁ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * (↑Real.pi - ↑φ₁)) -
        (A₂ : ℂ) ^ 2 * Complex.exp (-2 * Complex.I * ↑φ₂))
      (-((2 * (A₁ : ℂ) * u₁ * err₁ + err₁ ^ 2) - (2 * (A₂ : ℂ) * u₂ * err₂ + err₂ ^ 2)))
    rw [sub_neg_eq_add, ← hsq1, norm_neg] at htri
    have hsq_sum : (A₁ + A₂) ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ ^ 2) := by nlinarith only [sq_nonneg (A₁ - A₂)]
    have hc_sep_nn : 0 ≤ c_sep := hc_sep.le
    nlinarith only [hsep, htri, herr_tot, hsq_sum, hc_sep_nn]
  have hz_sum_le : ‖z₁‖ + ‖z₂‖ + 1 ≤ 2 * (A₁ + A₂) := by
    have h1 : ‖z₁‖ ≤ A₁ + E := by
      have hz1' : z₁ = (A₁ : ℂ) * u₁ + err₁ := hz₁
      rw [hz1']; refine (norm_add_le _ _).trans (add_le_add ?_ he₁)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu₁, mul_one]
    have h2 : ‖z₂‖ ≤ A₂ + E := by
      have hz2' : z₂ = (A₂ : ℂ) * u₂ + err₂ := hz₂
      rw [hz2']; refine (norm_add_le _ _).trans (add_le_add ?_ he₂)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu₂, mul_one]
    have hm_sum_A : (m₁ + m₂) * s_min ≤ A₁ + A₂ := by rw [add_mul]; exact add_le_add hA₁_ge hA₂_ge
    linarith only [h1, h2, hm_E, hm_sum_A]
  have hdiff_le : |n - k| + 1 ≤ (4 / s_min) * (A₁ + A₂) := by
    have h1 : |n - k| ≤ n + k := by
      rw [abs_le]; constructor <;> linarith only [hn0, hk0]
    have hnk : |n - k| + 1 ≤ 4 * (m₁ + m₂) := by
      linarith only [h1, hn_le, hk_le, hm_sum]
    have hm_sum_A : (m₁ + m₂) * s_min ≤ A₁ + A₂ := by rw [add_mul]; exact add_le_add hA₁_ge hA₂_ge
    calc
      |n - k| + 1 ≤ 4 * (m₁ + m₂) := hnk
      _ = (4 / s_min) * ((m₁ + m₂) * s_min) := by field_simp [hs_min.ne']
      _ ≤ (4 / s_min) * (A₁ + A₂) := mul_le_mul_of_nonneg_left hm_sum_A (by positivity)
  calc
    (c_sep * s_min / 32) * (‖z₁‖ + ‖z₂‖ + 1) * (|n - k| + 1)
        ≤ (c_sep * s_min / 32) * (2 * (A₁ + A₂)) * ((4 / s_min) * (A₁ + A₂)) := by
          gcongr
    _ = (c_sep / 4) * (A₁ + A₂) ^ 2 := by field_simp [hs_min.ne']; ring
    _ ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := hmain_low

end Papers.arxiv_2402_05697
