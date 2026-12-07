module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.AugmentedSystem
public import Papers.arxiv_2405_18363.AugmentedSystemFL

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multi-Step Convergence of Augmented System Iterative Refinement (Section 4.3)

Formalization of Björck's coupled geometric convergence theorem and limiting accuracy bounds for
QR-based augmented system iterative refinement from Section 4.3 of Carson and Daužickaitė,
*A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems*
(`arXiv:2405.18363v2`):

1. `augmentedSystem_coupled_x_r_step`, `augmentedSystem_coupled_x_r_step_twoSided`, &
   `augmentedSystem_coupled_error_step`: one-step component bounds and contraction of the coupled
   error measure $E_i = \chi^{-1} \|A\|_2 \|x^* - x_i\|_2 + \|r^* - r_i\|_2$ with linear-in-$\chi$
   contraction factor $(24 \varepsilon \chi + 18 u_r \chi) / (1 - u)$, proved both for symmetric
   and two-sided saddle perturbations (`Matrix.bjorck_symmSaddle_perturbation` and
   `Matrix.bjorck_twoSidedSaddle_perturbation`).
2. `augmentedSystem_initial_rate_of_improvement`: linear-in-$\kappa_2(A)$ initial contraction
   rate independent of $\|r^*\|_2$, including the Householder-QR instantiation
   $\varepsilon = m n^{3/2} \tilde{\gamma}_m$.
3. `augmentedSystem_multistep_convergence` & `augmentedSystem_fl_qr_multistep_convergence`:
   unrolled multi-step convergence for both $\|x^* - x_i\|_2 / \|x^*\|_2$ and
   $\|r^* - r_i\|_2 / \|r^*\|_2$, achieving $\mathcal{O}(u)$ asymptotic accuracy under
   `AugmentedXConvCond` (Eqs. (50)–(51)) and `AugmentedRConvCond` (Eq. (52)), with
   `augmentedSystem_fl_qr_multistep_convergence` instantiated end-to-end on concrete
   floating-point iterates (`flResidual`, `flVecSub`, `flMatVec`, `flAugmentedQRSolve`, `flVecAdd`).

## Source correspondence

- `main_final.tex`: Section 4.3 (`lines 660–710`, Eqs. (50)–(52)).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

private lemma norm_toEuclideanLin_le_conv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  simpa only [show (EuclideanSpace.equiv m ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v from rfl]
    using M.l2_opNorm_mulVec v

private lemma aug_conv_setup {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1) :
    0 < ‖A‖ ∧ A ≠ 0 ∧ 1 ≤ rectCondNumber A /
      Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hA_pos : 0 < ‖A‖ :=
    (A.minSingularValue_pos_of_mulVec_injective hA).trans_le A.minSingularValue_le_opNorm
  have hAne : A ≠ 0 := norm_pos_iff.mp hA_pos
  have hβ_nn : 0 ≤ (Real.sqrt 2 + 1) * ε * rectCondNumber A :=
    mul_nonneg (mul_nonneg (by positivity) hε) (rectCondNumber_nonneg A)
  have hχ_ge : 1 ≤ rectCondNumber A /
      Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) :=
    (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).1.trans
      (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).2
  exact ⟨hA_pos, hAne, hχ_ge⟩

/-- **One-step component bounds for QR-based augmented iterative refinement**:
separates the coupled perturbation into individual one-step bounds for
`(1 - u) * (‖A‖ * ‖x* - x_next‖)` and `(1 - u) * ‖r* - r_next‖` in terms of
`E_curr := χ⁻¹ ‖A‖ ‖x* - x_i‖ + ‖r* - r_i‖`. -/
theorem augmentedSystem_coupled_x_r_step {m n : ℕ} [NeZero n]
    {A E : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r_i r_next δr_hat Δf_res f_hat e_r : EuclideanSpace ℝ (Fin m))
    (x_i x_next δx_hat Δg_res g_hat e_x : EuclideanSpace ℝ (Fin n))
    {ε u u_r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (hE : ‖E‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1)
    (hεχ : ε * (rectCondNumber A /
      Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) + 1) ≤ 1 / 4)
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - ((augmentedResidual A b (r_i, x_i)).1 + Δf_res)‖ ≤
      ε * (‖f_hat‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - ((augmentedResidual A b (r_i, x_i)).2 + Δg_res)‖ ≤
      ε * ‖A‖ * ‖δr_hat‖)
    (hΔf_res : ‖Δf_res‖ ≤ u_r * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ +
      ‖A‖ * ‖trueSol A b - x_i‖ + ‖trueResidual A b - r_i‖))
    (hΔg_res : ‖Δg_res‖ ≤ u_r * ‖A‖ * (‖trueResidual A b‖ + ‖trueResidual A b - r_i‖))
    (hr_next : r_next = r_i + δr_hat + e_r) (hx_next : x_next = x_i + δx_hat + e_x)
    (her : ‖e_r‖ ≤ u * ‖r_next‖) (hex : ‖e_x‖ ≤ u * ‖x_next‖) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    let E_curr := χ⁻¹ * (‖A‖ * ‖trueSol A b - x_i‖) + ‖trueResidual A b - r_i‖
    (1 - u) * (‖A‖ * ‖trueSol A b - x_next‖) ≤
      (12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) * E_curr +
        3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
        u * ‖A‖ * ‖trueSol A b‖ ∧
    (1 - u) * ‖trueResidual A b - r_next‖ ≤
      (12 * ε * χ + 9 * u_r * χ) * E_curr +
        3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
        u * ‖trueResidual A b‖ := by
  intro β χ E_curr
  obtain ⟨hA_pos, hAne, hχ_ge⟩ := aug_conv_setup hA hε hβ
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ_ge
  let δr := trueResidual A b - r_i
  let δx := trueSol A b - x_i
  let f := (augmentedResidual A b (r_i, x_i)).1
  let g := (augmentedResidual A b (r_i, x_i)).2
  have hunpert : augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp := by
    have hsub : (δr, δx) = augmentedExactCorrection A b (r_i, x_i) :=
      (augmentedExactCorrection_eq_sub hA b (r_i, x_i)).symm
    rw [show δr = (augmentedExactCorrection A b (r_i, x_i)).1 from congrArg Prod.fst hsub,
      show δx = (augmentedExactCorrection A b (r_i, x_i)).2 from congrArg Prod.snd hsub]
    exact augmentedMatrix_mulVec_augmentedExactCorrection hA b (r_i, x_i)
  have hpert' : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim (f + (f_hat - f)).ofLp (g + (g_hat - g)).ofLp := by
    simpa only [add_sub_cancel] using hpert
  obtain ⟨hbx, hbr⟩ := Matrix.bjorck_symmSaddle_perturbation hA hε hE hβ hunpert hpert'
  set T : ℝ := (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖)
  have hf_eq : f = δr + A.toEuclideanLin δx := by
    dsimp only [f, δr, δx]; rw [augmentedResidual_fst, trueResidual_def, map_sub]; abel
  have hE_nn : 0 ≤ E_curr := by dsimp [E_curr]; positivity
  have hf_le : ‖f‖ ≤ χ * E_curr := by
    have h1 : ‖f‖ ≤ ‖δr‖ + ‖A‖ * ‖δx‖ :=
      hf_eq ▸ (norm_add_le δr _).trans (add_le_add le_rfl (norm_toEuclideanLin_le_conv A δx))
    have h2 : ‖A‖ * ‖δx‖ = χ * (χ⁻¹ * (‖A‖ * ‖δx‖)) := by field_simp [hχ_pos.ne']
    have h3 : ‖δr‖ ≤ χ * ‖δr‖ := le_mul_of_one_le_left (norm_nonneg _) hχ_ge
    have h4 : χ * (χ⁻¹ * (‖A‖ * ‖δx‖)) + χ * ‖δr‖ = χ * E_curr := by
      dsimp only [E_curr]; ring
    linarith only [h1, h2, h3, h4]
  have hAx_le : ‖A‖ * ‖δx‖ ≤ χ * E_curr := by
    have h1 : χ⁻¹ * (‖A‖ * ‖δx‖) ≤ E_curr := le_add_of_nonneg_right (norm_nonneg _)
    calc ‖A‖ * ‖δx‖ = χ * (χ⁻¹ * (‖A‖ * ‖δx‖)) := by field_simp [hχ_pos.ne']
      _ ≤ χ * E_curr := mul_le_mul_of_nonneg_left h1 hχ_pos.le
  have hδr_le : ‖δr‖ ≤ E_curr := le_add_of_nonneg_left (by positivity)
  have hε_le : ε ≤ 1 / 8 := by
    have hχ1 : (2 : ℝ) ≤ χ + 1 := by linarith only [hχ_ge]
    have h2ε : ε * 2 ≤ ε * (χ + 1) := mul_le_mul_of_nonneg_left hχ1 hε
    have hχ_eq : χ = rectCondNumber A /
        Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := rfl
    rw [← hχ_eq] at hεχ
    linarith only [h2ε, hεχ]
  have hf_sub_le : ‖f_hat - f‖ ≤ (8 / 7) * (ε * (2 * χ * E_curr + T) + ‖Δf_res‖) := by
    have h1 : ‖f_hat - f‖ ≤ ‖f_hat - (f + Δf_res)‖ + ‖Δf_res‖ := by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using
        norm_add_le (f_hat - (f + Δf_res)) Δf_res
    have hfh : ‖f_hat‖ ≤ ‖f‖ + ‖f_hat - f‖ := by
      simpa only [add_sub_cancel] using norm_add_le f (f_hat - f)
    have hdrh : ‖δr_hat‖ ≤ ‖δr‖ + T := by
      have h0 := norm_add_le δr (δr_hat - δr)
      rw [add_sub_cancel] at h0; linarith only [h0, hbr]
    have hbound : ‖f_hat‖ + ‖δr_hat‖ ≤ ‖f‖ + ‖f_hat - f‖ + ‖δr‖ + T := by
      linarith only [hfh, hdrh]
    have h2 : ‖f_hat - f‖ ≤ ε * (‖f‖ + ‖f_hat - f‖ + ‖δr‖ + T) + ‖Δf_res‖ :=
      h1.trans (add_le_add (hf_hat.trans (mul_le_mul_of_nonneg_left hbound hε)) le_rfl)
    have hδr_χ : ‖δr‖ ≤ χ * E_curr := hδr_le.trans (le_mul_of_one_le_left hE_nn hχ_ge)
    have hfd : ‖f‖ + ‖δr‖ ≤ 2 * χ * E_curr := by linarith only [hf_le, hδr_χ]
    have hmul : ε * (‖f‖ + ‖f_hat - f‖ + ‖δr‖ + T) ≤
        ε * (2 * χ * E_curr + T + ‖f_hat - f‖) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfd]) hε
    have hexp : ε * (2 * χ * E_curr + T + ‖f_hat - f‖) =
        ε * (2 * χ * E_curr + T) + ε * ‖f_hat - f‖ := by ring
    have hsub_eps : (7 / 8 : ℝ) * ‖f_hat - f‖ ≤ (1 - ε) * ‖f_hat - f‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_le]) (norm_nonneg _)
    linarith only [h2, hmul, hexp, hsub_eps]
  have hg_sub_le : ‖g_hat - g‖ / ‖A‖ ≤ ε * (‖δr‖ + T) + ‖Δg_res‖ / ‖A‖ := by
    have h1 : ‖g_hat - g‖ ≤ ‖g_hat - (g + Δg_res)‖ + ‖Δg_res‖ := by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using
        norm_add_le (g_hat - (g + Δg_res)) Δg_res
    have hdrh : ‖δr_hat‖ ≤ ‖δr‖ + T := by
      have h0 := norm_add_le δr (δr_hat - δr); rw [add_sub_cancel] at h0; linarith only [h0, hbr]
    have h2 : ‖g_hat - g‖ ≤ ε * ‖A‖ * (‖δr‖ + T) + ‖Δg_res‖ :=
      h1.trans (add_le_add (hg_hat.trans (mul_le_mul_of_nonneg_left hdrh (by positivity))) le_rfl)
    rw [div_le_iff₀ hA_pos]
    exact h2.trans_eq (by rw [add_mul, div_mul_cancel₀ _ hA_pos.ne']; ring)
  have hT_le : T ≤ 12 * (ε * χ) * E_curr + 3 * (‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖)) := by
    have hεAx : ε * ‖A‖ * ‖δx‖ ≤ ε * χ * E_curr := by
      calc ε * ‖A‖ * ‖δx‖ = ε * (‖A‖ * ‖δx‖) := by ring
        _ ≤ ε * (χ * E_curr) := mul_le_mul_of_nonneg_left hAx_le hε
        _ = ε * χ * E_curr := by ring
    have hχεr : χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) ≤
        χ * (ε * (E_curr + T) + ‖Δg_res‖ / ‖A‖ + ε * E_curr) := by
      refine mul_le_mul_of_nonneg_left ?_ hχ_pos.le
      have hεr1 := mul_le_mul_of_nonneg_left hδr_le hε
      have hεr2 := mul_le_mul_of_nonneg_left (add_le_add hδr_le le_rfl : ‖δr‖ + T ≤ E_curr + T) hε
      linarith only [hg_sub_le, hεr1, hεr2]
    have hχεE_nn : 0 ≤ ε * χ * E_curr := mul_nonneg (mul_nonneg hε hχ_pos.le) hE_nn
    have hT_raw : T ≤ ((8 / 7 : ℝ) + χ) * ε * T + (6 * ε * χ) * E_curr +
        (8 / 7 : ℝ) * ‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖) := by
      have h1 : χ * (ε * (E_curr + T) + ‖Δg_res‖ / ‖A‖ + ε * E_curr) =
          χ * ε * T + 2 * (ε * χ) * E_curr + χ * (‖Δg_res‖ / ‖A‖) := by ring
      have h2 : (8 / 7 : ℝ) * (ε * (2 * χ * E_curr + T) + ‖Δf_res‖) =
          (8 / 7 : ℝ) * ε * T + (16 / 7 : ℝ) * (ε * χ) * E_curr + (8 / 7 : ℝ) * ‖Δf_res‖ := by ring
      have hTdef : T = ‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖ + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := rfl
      linarith only [hTdef, hf_sub_le, hεAx, hχεr, h1, h2, hχεE_nn]
    have hεT : ((8 / 7 : ℝ) + χ) * ε * T ≤ (1 / 2 : ℝ) * T := by
      have hT_nn : 0 ≤ T := by dsimp [T]; positivity
      have hcoeff : ((8 / 7 : ℝ) + χ) * ε ≤ 1 / 2 := by
        have hχ_eq : χ = rectCondNumber A / Real.sqrt (1 - (Real.sqrt 2 + 1) * ε *
            rectCondNumber A) := rfl
        rw [← hχ_eq] at hεχ
        linarith only [hε_le, hεχ]
      exact mul_le_mul_of_nonneg_right hcoeff hT_nn
    have hres_nn : 0 ≤ ‖Δf_res‖ := norm_nonneg _
    have hg_nn : 0 ≤ χ * (‖Δg_res‖ / ‖A‖) := by positivity
    linarith only [hT_raw, hεT, hres_nn, hg_nn]
  have hres_comb : 3 * (‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖)) ≤
      9 * u_r * χ * E_curr + 3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
    have hAx_x : ‖A‖ * ‖trueSol A b - x_i‖ + ‖trueResidual A b - r_i‖ ≤ 2 * χ * E_curr := by
      have h1 : ‖A‖ * ‖trueSol A b - x_i‖ ≤ χ * E_curr := hAx_le
      have h2 : ‖trueResidual A b - r_i‖ ≤ χ * E_curr :=
        hδr_le.trans (le_mul_of_one_le_left hE_nn hχ_ge)
      linarith only [h1, h2]
    have hf_r : ‖Δf_res‖ ≤ u_r * (‖A‖ * ‖trueSol A b‖) + u_r * ‖trueResidual A b‖ +
        2 * (u_r * χ * E_curr) := by
      have h1 : ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x_i‖ +
          ‖trueResidual A b - r_i‖ ≤
          ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + 2 * χ * E_curr := by
        linarith only [hAx_x]
      exact (hΔf_res.trans (mul_le_mul_of_nonneg_left h1 hur)).trans_eq (by ring)
    have hg_r : χ * (‖Δg_res‖ / ‖A‖) ≤ u_r * χ * ‖trueResidual A b‖ + u_r * χ * E_curr := by
      have hg1 : ‖Δg_res‖ / ‖A‖ ≤ u_r * (‖trueResidual A b‖ + ‖δr‖) := by
        rw [div_le_iff₀ hA_pos]; exact hΔg_res.trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_left hg1 hχ_pos.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hδr_le) hur)
          hχ_pos.le)).trans_eq (by ring)
    have hrx_nn : 0 ≤ u_r * ‖trueResidual A b‖ := by positivity
    have hrx_le : u_r * ‖trueResidual A b‖ ≤ u_r * χ * ‖trueResidual A b‖ := by
      calc u_r * ‖trueResidual A b‖ = (u_r * ‖trueResidual A b‖) * 1 := by ring
        _ ≤ (u_r * ‖trueResidual A b‖) * χ := mul_le_mul_of_nonneg_left hχ_ge hrx_nn
        _ = u_r * χ * ‖trueResidual A b‖ := by ring
    calc 3 * (‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖))
        ≤ 3 * ((u_r * (‖A‖ * ‖trueSol A b‖) + u_r * ‖trueResidual A b‖ + 2 * (u_r * χ * E_curr)) +
            (u_r * χ * ‖trueResidual A b‖ + u_r * χ * E_curr)) :=
          mul_le_mul_of_nonneg_left (add_le_add hf_r hg_r) (by norm_num)
      _ = 9 * u_r * χ * E_curr + 3 * u_r * (‖A‖ * ‖trueSol A b‖) +
            3 * (u_r * ‖trueResidual A b‖) + 3 * (u_r * χ * ‖trueResidual A b‖) := by ring
      _ ≤ 9 * u_r * χ * E_curr + 3 * u_r * (‖A‖ * ‖trueSol A b‖) +
            3 * (u_r * χ * ‖trueResidual A b‖) + 3 * (u_r * χ * ‖trueResidual A b‖) := by
          have h3rx := mul_le_mul_of_nonneg_left hrx_le (by norm_num : (0 : ℝ) ≤ 3)
          linarith only [h3rx]
      _ = 9 * u_r * χ * E_curr + 3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
          ring
  have hT_tot : T ≤ (12 * ε * χ + 9 * u_r * χ) * E_curr +
      3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
    linarith only [hT_le, hres_comb]
  have hx_next_err : (1 - u) * (‖A‖ * ‖trueSol A b - x_next‖) ≤
      χ * T + u * ‖A‖ * ‖trueSol A b‖ := by
    have hsub : trueSol A b - x_next = (δx - δx_hat) - e_x := by
      rw [hx_next]; dsimp only [δx]; rw [← sub_sub, ← sub_sub]
    have hn : ‖trueSol A b - x_next‖ ≤
        ‖δx_hat - δx‖ + u * (‖trueSol A b‖ + ‖trueSol A b - x_next‖) := by
      have hxn : ‖x_next‖ ≤ ‖trueSol A b‖ + ‖trueSol A b - x_next‖ := by
        have h0 := norm_sub_le (trueSol A b) (trueSol A b - x_next)
        rwa [sub_sub_cancel] at h0
      have hex_le := hex.trans (mul_le_mul_of_nonneg_left hxn hu)
      have hdx : ‖(δx - δx_hat) - e_x‖ ≤ ‖δx_hat - δx‖ + ‖e_x‖ :=
        (norm_sub_le (δx - δx_hat) e_x).trans_eq (by rw [norm_sub_rev δx δx_hat])
      calc ‖trueSol A b - x_next‖ = ‖(δx - δx_hat) - e_x‖ := congrArg norm hsub
        _ ≤ ‖δx_hat - δx‖ + ‖e_x‖ := hdx
        _ ≤ ‖δx_hat - δx‖ + u * (‖trueSol A b‖ + ‖trueSol A b - x_next‖) :=
            add_le_add le_rfl hex_le
    have hbx_T : ‖A‖ * ‖δx_hat - δx‖ ≤ χ * T := by
      have hχ_eq : χ = rectCondNumber A / Real.sqrt (1 - (Real.sqrt 2 + 1) * ε *
          rectCondNumber A) := rfl
      have hT_eq : T = (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := rfl
      calc ‖A‖ * ‖δx_hat - δx‖
          ≤ χ * (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ ^ 2 * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := by
            rw [hχ_eq]; exact hbx
        _ = χ * T := by rw [hT_eq]; ring
    have hmul := mul_le_mul_of_nonneg_left hn hA_pos.le
    linarith only [hmul, hbx_T]
  have hr_next_err : (1 - u) * ‖trueResidual A b - r_next‖ ≤ T + u * ‖trueResidual A b‖ := by
    have hsub : trueResidual A b - r_next = (δr - δr_hat) - e_r := by
      rw [hr_next]; dsimp only [δr]; rw [← sub_sub, ← sub_sub]
    have hrn : ‖r_next‖ ≤ ‖trueResidual A b‖ + ‖trueResidual A b - r_next‖ := by
      have h0 := norm_sub_le (trueResidual A b) (trueResidual A b - r_next)
      rwa [sub_sub_cancel] at h0
    have hdr : ‖(δr - δr_hat) - e_r‖ ≤ ‖δr_hat - δr‖ + ‖e_r‖ :=
      (norm_sub_le (δr - δr_hat) e_r).trans_eq (by rw [norm_sub_rev δr δr_hat])
    have h1 : ‖trueResidual A b - r_next‖ ≤
        T + u * (‖trueResidual A b‖ + ‖trueResidual A b - r_next‖) :=
      calc ‖trueResidual A b - r_next‖ = ‖(δr - δr_hat) - e_r‖ := congrArg norm hsub
        _ ≤ ‖δr_hat - δr‖ + ‖e_r‖ := hdr
        _ ≤ T + u * (‖trueResidual A b‖ + ‖trueResidual A b - r_next‖) :=
            add_le_add hbr (her.trans (mul_le_mul_of_nonneg_left hrn hu))
    linarith only [h1]
  refine ⟨?_, ?_⟩
  · have hχT := mul_le_mul_of_nonneg_left hT_tot hχ_pos.le
    have h1 : (1 - u) * (‖A‖ * ‖trueSol A b - x_next‖) ≤
        χ * ((12 * ε * χ + 9 * u_r * χ) * E_curr +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)) +
        u * ‖A‖ * ‖trueSol A b‖ := by linarith only [hx_next_err, hχT]
    exact h1.trans_eq (by ring)
  · linarith only [hr_next_err, hT_tot]

/-- **One-step coupled error contraction for QR-based augmented iterative refinement**:
for `E_i := χ⁻¹ ‖A‖ ‖x* - x_i‖ + ‖r* - r_i‖`, a perturbed Householder-QR solve with backward
stability parameter `ε` (`ε * (χ + 1) ≤ 1/4`), residual error `u_r`, and update rounding `u ≤ 1/2`
contracts `E_i` linearly in `χ` (i.e. `O(ε χ + u_r χ)`). -/
theorem augmentedSystem_coupled_error_step {m n : ℕ} [NeZero n]
    {A E : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r_i r_next δr_hat Δf_res f_hat e_r : EuclideanSpace ℝ (Fin m))
    (x_i x_next δx_hat Δg_res g_hat e_x : EuclideanSpace ℝ (Fin n))
    {ε u u_r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2) (hur : 0 ≤ u_r)
    (hE : ‖E‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1)
    (hεχ : ε * (rectCondNumber A /
      Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) + 1) ≤ 1 / 4)
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - ((augmentedResidual A b (r_i, x_i)).1 + Δf_res)‖ ≤
      ε * (‖f_hat‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - ((augmentedResidual A b (r_i, x_i)).2 + Δg_res)‖ ≤
      ε * ‖A‖ * ‖δr_hat‖)
    (hΔf_res : ‖Δf_res‖ ≤ u_r * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ +
      ‖A‖ * ‖trueSol A b - x_i‖ + ‖trueResidual A b - r_i‖))
    (hΔg_res : ‖Δg_res‖ ≤ u_r * ‖A‖ * (‖trueResidual A b‖ + ‖trueResidual A b - r_i‖))
    (hr_next : r_next = r_i + δr_hat + e_r) (hx_next : x_next = x_i + δx_hat + e_x)
    (her : ‖e_r‖ ≤ u * ‖r_next‖) (hex : ‖e_x‖ ≤ u * ‖x_next‖) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    let E_curr := χ⁻¹ * (‖A‖ * ‖trueSol A b - x_i‖) + ‖trueResidual A b - r_i‖
    let E_next := χ⁻¹ * (‖A‖ * ‖trueSol A b - x_next‖) + ‖trueResidual A b - r_next‖
    let η := u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖) +
      6 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)
    E_next ≤ ((24 * ε * χ + 18 * u_r * χ) / (1 - u)) * E_curr + η / (1 - u) := by
  intro β χ E_curr E_next η
  obtain ⟨hA_pos, hAne, hχ_ge⟩ := aug_conv_setup hA hε hβ
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ_ge
  have h1u_pos : 0 < 1 - u := by linarith only [hu_half]
  obtain ⟨hx_step, hr_step⟩ := augmentedSystem_coupled_x_r_step hA b r_i r_next δr_hat Δf_res f_hat
    e_r x_i x_next δx_hat Δg_res g_hat e_x hε hu hur hE hβ hεχ hpert hf_hat hg_hat
    hΔf_res hΔg_res hr_next hx_next her hex
  have hx_scaled : (1 - u) * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x_next‖)) ≤
      (12 * ε * χ + 9 * u_r * χ) * E_curr +
        3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
        u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖) := by
    have hmul := mul_le_mul_of_nonneg_left hx_step (inv_nonneg.mpr hχ_pos.le)
    have hne : χ ≠ 0 := hχ_pos.ne'
    calc (1 - u) * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x_next‖))
        = χ⁻¹ * ((1 - u) * (‖A‖ * ‖trueSol A b - x_next‖)) := by ring
      _ ≤ χ⁻¹ * ((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) * E_curr +
            3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
            u * ‖A‖ * ‖trueSol A b‖) := hmul
      _ = (12 * ε * χ + 9 * u_r * χ) * E_curr +
            3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
            u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖) := by field_simp [hne]
  have hcomb : (1 - u) * E_next ≤ (24 * ε * χ + 18 * u_r * χ) * E_curr + η := by
    dsimp only [E_next, η]; linarith only [hx_scaled, hr_step]
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1u_pos]
  exact hcomb.trans_eq' (by ring)

/-- **Initial rate of improvement for QR-based augmented iterative refinement (Section 4.3)**:
before reaching the limiting accuracy floor (`η / (1 - u) ≤ q_eff * E_curr`), each step contracts
the coupled error `E_curr` at rate at most `2 * q_eff`, which is linear in `κ₂(A)` and
independent of `‖r*‖₂`. For Householder QR with `ε = m * n^(3/2) * gammaTilde c m u` and
`β ≤ 1 / 2`, this rate is bounded explicitly by
`192 * √2 * c * m^2 * n^(3/2) * u * κ₂(A) + 144 * √2 * u_r * κ₂(A)`. -/
theorem augmentedSystem_initial_rate_of_improvement {m n : ℕ} [NeZero n]
    {A E : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r_i r_next δr_hat Δf_res f_hat e_r : EuclideanSpace ℝ (Fin m))
    (x_i x_next δx_hat Δg_res g_hat e_x : EuclideanSpace ℝ (Fin n))
    {ε u u_r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2) (hur : 0 ≤ u_r)
    (hE : ‖E‖ ≤ ε * ‖A‖)
    (hβ_half : (Real.sqrt 2 + 1) * ε * rectCondNumber A ≤ 1 / 2)
    (hεχ : ε * (rectCondNumber A /
      Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) + 1) ≤ 1 / 4)
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - ((augmentedResidual A b (r_i, x_i)).1 + Δf_res)‖ ≤
      ε * (‖f_hat‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - ((augmentedResidual A b (r_i, x_i)).2 + Δg_res)‖ ≤
      ε * ‖A‖ * ‖δr_hat‖)
    (hΔf_res : ‖Δf_res‖ ≤ u_r * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ +
      ‖A‖ * ‖trueSol A b - x_i‖ + ‖trueResidual A b - r_i‖))
    (hΔg_res : ‖Δg_res‖ ≤ u_r * ‖A‖ * (‖trueResidual A b‖ + ‖trueResidual A b - r_i‖))
    (hr_next : r_next = r_i + δr_hat + e_r) (hx_next : x_next = x_i + δx_hat + e_x)
    (her : ‖e_r‖ ≤ u * ‖r_next‖) (hex : ‖e_x‖ ≤ u * ‖x_next‖) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    let E_curr := χ⁻¹ * (‖A‖ * ‖trueSol A b - x_i‖) + ‖trueResidual A b - r_i‖
    let E_next := χ⁻¹ * (‖A‖ * ‖trueSol A b - x_next‖) + ‖trueResidual A b - r_next‖
    let q_eff := (24 * ε * χ + 18 * u_r * χ) / (1 - u)
    let η := u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖) +
      6 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)
    q_eff ≤ 2 * (24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A ∧
      (0 < E_curr → η / (1 - u) ≤ q_eff * E_curr →
        E_next / E_curr ≤
          4 * (24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A) ∧
      (∀ {c : ℝ}, 0 ≤ c → c * (m : ℝ) * u ≤ 1 / 2 →
        ε = (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u →
        0 < E_curr → η / (1 - u) ≤ q_eff * E_curr →
        E_next / E_curr ≤
          (192 * Real.sqrt 2 * c * (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u +
            144 * Real.sqrt 2 * u_r) * rectCondNumber A) := by
  intro β χ E_curr E_next q_eff η
  have hβ : β < 1 := lt_of_le_of_lt hβ_half (by norm_num)
  have hstep := augmentedSystem_coupled_error_step hA b r_i r_next δr_hat Δf_res f_hat e_r
    x_i x_next δx_hat Δg_res g_hat e_x hε hu hu_half hur hE hβ hεχ hpert hf_hat hg_hat
    hΔf_res hΔg_res hr_next hx_next her hex
  have hχ_le : χ ≤ Real.sqrt 2 * rectCondNumber A := by
    have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (1 - β) := by
      rw [show (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
      exact Real.sqrt_le_sqrt (by linarith only [hβ_half])
    have hsqrt_pos : 0 < 1 / Real.sqrt 2 := by positivity
    calc χ = rectCondNumber A / Real.sqrt (1 - β) := rfl
      _ ≤ rectCondNumber A / (1 / Real.sqrt 2) :=
          div_le_div_of_nonneg_left (rectCondNumber_nonneg A) hsqrt_pos hsqrt_ge
      _ = Real.sqrt 2 * rectCondNumber A := by rw [div_div_eq_mul_div, div_one]; ring
  have hq_le : q_eff ≤ 2 * (24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A := by
    have hnum : 24 * ε * χ + 18 * u_r * χ ≤
        (24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A := by
      have h1 : (24 * ε + 18 * u_r) * χ ≤ (24 * ε + 18 * u_r) * (Real.sqrt 2 * rectCondNumber A) :=
        mul_le_mul_of_nonneg_left hχ_le (by positivity)
      linarith only [h1]
    have h1u : (1 / 2 : ℝ) ≤ 1 - u := by linarith only [hu_half]
    calc q_eff = (24 * ε * χ + 18 * u_r * χ) / (1 - u) := rfl
      _ ≤ ((24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A) / (1 / 2) :=
          div_le_div₀ (mul_nonneg (by positivity) (rectCondNumber_nonneg A))
            hnum (by norm_num) h1u
      _ = 2 * (24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A := by ring
  refine ⟨hq_le, fun hE_pos hdom ↦ ?_, fun {c} hc hcm_u hε_eq hE_pos hdom ↦ ?_⟩
  · have hE_le : E_next ≤ 2 * q_eff * E_curr := by linarith only [hstep, hdom]
    exact (div_le_iff₀ hE_pos).mpr (hE_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq_le zero_le_two) hE_pos.le)) |>.trans_eq (by ring)
  · have hE_le : E_next ≤ 2 * q_eff * E_curr := by linarith only [hstep, hdom]
    have hbase : E_next / E_curr ≤
        4 * (24 * Real.sqrt 2 * ε + 18 * Real.sqrt 2 * u_r) * rectCondNumber A :=
      (div_le_iff₀ hE_pos).mpr (hE_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_le zero_le_two) hE_pos.le)) |>.trans_eq (by ring)
    have hγ : FloatingPoint.gammaTilde c m u ≤ 2 * (c * (m : ℝ) * u) := by
      simpa only [mul_assoc] using FloatingPoint.gammaTilde_le_two_mul hc hu hcm_u
    have hε_le : ε ≤ 2 * c * (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by
      rw [hε_eq]
      calc (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u
          ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (2 * (c * (m : ℝ) * u)) :=
              mul_le_mul_of_nonneg_left hγ (by positivity)
        _ = 2 * c * (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by ring
    have hε' : 4 * (24 * Real.sqrt 2 * ε) ≤
        192 * Real.sqrt 2 * c * (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u :=
      ((mul_le_mul_of_nonneg_left hε_le
        (by positivity : 0 ≤ 4 * (24 * Real.sqrt 2))).trans_eq' (by ring)).trans_eq (by ring)
    have hsr_ur : 0 ≤ Real.sqrt 2 * u_r := by positivity
    refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (rectCondNumber_nonneg A))
    linarith only [hε', hsr_ur]

private lemma geom_unroll_succ {q η E0 : ℝ} (hq : q ≠ 1) (k : ℕ) :
    q * (q ^ k * E0 + η * ((1 - q ^ k) / (1 - q))) + η =
      q ^ (k + 1) * E0 + η * ((1 - q ^ (k + 1)) / (1 - q)) := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [pow_succ']; field_simp; ring

/-- **Multi-step convergence of QR-based augmented iterative refinement (Section 4.3)**:
unrolling a sequence `(r_k, x_k)` satisfying `augmentedSystem_coupled_x_r_step` yields:
1. linear-in-`χ` geometric contraction `q_eff = (24 ε χ + 18 u_r χ) / (1 - u) < 1`;
2. explicit geometric decay + floor bounds for `‖x* - x_i‖ / ‖x*‖` and `‖r* - r_i‖ / ‖r*‖`;
3. `O(u)` asymptotic convergence for `‖x* - x_{k+1}‖ / ‖x*‖` under `AugmentedXConvCond A b χ c₁`
   (`u_r ≤ c₁ * u`, `12 * ε + 9 * u_r ≤ c₁`, and `u_r * χ ≤ u`, matching Eqs. (50)–(51));
4. `O(u)` asymptotic convergence for `‖r* - r_{k+1}‖ / ‖r*‖` under `AugmentedRConvCond A b c₂`
   (`u_r * c₂ ≤ u`, `(12 * ε + 9 * u_r) * c₂ ≤ 1`, and `u_r * χ ≤ u`, matching Eq. (52)). -/
theorem augmentedSystem_multistep_convergence {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (hr : trueResidual A b ≠ 0)
    (r : ℕ → EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    {ε u u_r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1)
    (hconv : u + 24 * ε * (rectCondNumber A /
        Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A)) +
      18 * u_r * (rectCondNumber A /
        Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A)) < 1)
    (hstep : ∀ k : ℕ,
      let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
      let χ := rectCondNumber A / Real.sqrt (1 - β)
      let E_k := χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖
      (1 - u) * (‖A‖ * ‖trueSol A b - x (k + 1)‖) ≤
        (12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) * E_k +
          3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖A‖ * ‖trueSol A b‖ ∧
      (1 - u) * ‖trueResidual A b - r (k + 1)‖ ≤
        (12 * ε * χ + 9 * u_r * χ) * E_k +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖trueResidual A b‖) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    let q_eff := (24 * ε * χ + 18 * u_r * χ) / (1 - u)
    let η := u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖) +
      6 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)
    let E0 := χ⁻¹ * (‖A‖ * ‖trueSol A b - x 0‖) + ‖trueResidual A b - r 0‖
    let floor := η / (1 - u - 24 * ε * χ - 18 * u_r * χ)
    0 ≤ q_eff ∧ q_eff < 1 ∧
      (∀ i : ℕ,
        ‖trueSol A b - x i‖ / ‖trueSol A b‖ ≤
          (χ / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ i * E0 + floor) ∧
        ‖trueResidual A b - r i‖ / ‖trueResidual A b‖ ≤
          (1 / ‖trueResidual A b‖) * (q_eff ^ i * E0 + floor)) ∧
      (u + 24 * ε * χ + 18 * u_r * χ ≤ 1 / 2 →
        (∀ {c₁ : ℝ}, 0 < c₁ → u_r ≤ c₁ * u → 12 * ε + 9 * u_r ≤ c₁ → u_r * χ ≤ u →
          AugmentedXConvCond A b χ c₁ →
          ∀ k : ℕ, ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖ ≤
            ((24 * ε * χ ^ 2 + 18 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ k * E0) +
              44 * u) ∧
        (∀ {c₂ : ℝ}, 0 < c₂ → u_r * c₂ ≤ u → (12 * ε + 9 * u_r) * c₂ ≤ 1 → u_r * χ ≤ u →
          AugmentedRConvCond A b c₂ →
          ∀ k : ℕ, ‖trueResidual A b - r (k + 1)‖ / ‖trueResidual A b‖ ≤
            ((24 * ε * χ + 18 * u_r * χ) / ‖trueResidual A b‖) * (q_eff ^ k * E0) + 44 * u)) := by
  intro β χ q_eff η E0 floor
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hA_pos : 0 < ‖A‖ :=
    (A.minSingularValue_pos_of_mulVec_injective hA).trans_le A.minSingularValue_le_opNorm
  have hAne : A ≠ 0 := norm_pos_iff.mp hA_pos
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hr_pos : 0 < ‖trueResidual A b‖ := norm_pos_iff.mpr hr
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (by positivity) hε) (rectCondNumber_nonneg A)
  have hχ_ge : 1 ≤ χ := (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).1.trans
    (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).2
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ_ge
  have h24_nn : 0 ≤ 24 * ε * χ := mul_nonneg (mul_nonneg (by norm_num) hε) hχ_pos.le
  have h18_nn : 0 ≤ 18 * u_r * χ := mul_nonneg (mul_nonneg (by norm_num) hur) hχ_pos.le
  have h1u_pos : 0 < 1 - u := by
    dsimp [χ, β] at h24_nn h18_nn; linarith only [hconv, h24_nn, h18_nn]
  have hq_nn : 0 ≤ q_eff := div_nonneg (by positivity) h1u_pos.le
  have hq_lt1 : q_eff < 1 := by
    dsimp [q_eff]; rw [div_lt_one h1u_pos]; dsimp [χ, β] at *; linarith only [hconv]
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hcoupled : ∀ k : ℕ,
      (χ⁻¹ * (‖A‖ * ‖trueSol A b - x (k + 1)‖) + ‖trueResidual A b - r (k + 1)‖) ≤
        q_eff * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) + η / (1 - u) := by
    intro k
    obtain ⟨hxk, hrk⟩ := hstep k
    have hxk' : (1 - u) * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x (k + 1)‖)) ≤
        (12 * ε * χ + 9 * u_r * χ) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖) := by
      have hmul := mul_le_mul_of_nonneg_left hxk (inv_nonneg.mpr hχ_pos.le)
      have hne : χ ≠ 0 := hχ_pos.ne'
      calc (1 - u) * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x (k + 1)‖))
          = χ⁻¹ * ((1 - u) * (‖A‖ * ‖trueSol A b - x (k + 1)‖)) := by ring
        _ ≤ χ⁻¹ * ((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) *
                (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
              3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
              u * ‖A‖ * ‖trueSol A b‖) := hmul
        _ = (12 * ε * χ + 9 * u_r * χ) *
                (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
              3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
              u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖) := by field_simp [hne]
    have hcomb : (1 - u) *
          (χ⁻¹ * (‖A‖ * ‖trueSol A b - x (k + 1)‖) + ‖trueResidual A b - r (k + 1)‖) ≤
        (24 * ε * χ + 18 * u_r * χ) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) + η := by
      dsimp only [η]; linarith only [hxk', hrk]
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1u_pos]
    exact hcomb.trans_eq' (by ring)
  have hgeo : ∀ i : ℕ,
      χ⁻¹ * (‖A‖ * ‖trueSol A b - x i‖) + ‖trueResidual A b - r i‖ ≤
        q_eff ^ i * E0 + floor := by
    intro i
    have h1 : ∀ k : ℕ, χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖ ≤
        q_eff ^ k * E0 + (η / (1 - u)) * ((1 - q_eff ^ k) / (1 - q_eff)) := by
      intro k; induction k with
      | zero => simp [E0]
      | succ k ih =>
        exact (hcoupled k).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hq_nn) le_rfl).trans_eq
          (geom_unroll_succ hq_lt1.ne k))
    have hden_eq : (1 - u) * (1 - q_eff) = 1 - u - 24 * ε * χ - 18 * u_r * χ := by
      dsimp [q_eff]; field_simp [h1u_pos.ne']; ring
    have hqpow_nn : 0 ≤ q_eff ^ i := pow_nonneg hq_nn i
    have hdiv_le : (1 - q_eff ^ i) / (1 - q_eff) ≤ 1 / (1 - q_eff) :=
      div_le_div_of_nonneg_right (sub_le_self 1 hqpow_nn) (sub_pos.mpr hq_lt1).le
    have hfloor_eq : (η / (1 - u)) * (1 / (1 - q_eff)) = floor := by
      dsimp [floor]; rw [div_mul_div_comm, mul_one, hden_eq]
    exact (h1 i).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hη_nn h1u_pos.le)).trans_eq hfloor_eq))
  refine ⟨hq_nn, hq_lt1, fun i ↦ ?_, fun hhalf ↦ ⟨fun {c₁} hc₁ hurc₁ hεc₁ hurχ hxc k ↦ ?_,
      fun {c₂} hc₂ hurc₂ hεc₂ hurχ hrc k ↦ ?_⟩⟩
  · have hEi := hgeo i
    have hx_le : ‖trueSol A b - x i‖ / ‖trueSol A b‖ ≤
        (χ / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ i * E0 + floor) := by
      have h1 : ‖trueSol A b - x i‖ ≤
          (χ / ‖A‖) * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x i‖) + ‖trueResidual A b - r i‖) := by
        have hnonneg : 0 ≤ ‖trueResidual A b - r i‖ := norm_nonneg _
        have heq : (χ / ‖A‖) * (χ⁻¹ * (‖A‖ * ‖trueSol A b - x i‖)) = ‖trueSol A b - x i‖ := by
          field_simp [hA_pos.ne', hχ_pos.ne']
        nlinarith [div_nonneg hχ_pos.le hA_pos.le]
      exact (div_le_div_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left hEi (div_nonneg hχ_pos.le hA_pos.le)))
        hx_pos.le).trans_eq (by ring)
    have hr_le : ‖trueResidual A b - r i‖ / ‖trueResidual A b‖ ≤
        (1 / ‖trueResidual A b‖) * (q_eff ^ i * E0 + floor) := by
      have h1 : ‖trueResidual A b - r i‖ ≤
          χ⁻¹ * (‖A‖ * ‖trueSol A b - x i‖) + ‖trueResidual A b - r i‖ :=
        le_add_of_nonneg_left (by positivity)
      exact (div_le_div_of_nonneg_right (h1.trans hEi) hr_pos.le).trans_eq (by ring)
    exact ⟨hx_le, hr_le⟩
  · have hAx_pos : 0 < ‖A‖ * ‖trueSol A b‖ := mul_pos hA_pos hx_pos
    have h1u_ge : (1 / 2 : ℝ) ≤ 1 - u := by
      dsimp [χ, β] at hhalf; linarith only [hhalf, h24_nn, h18_nn]
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - u - 24 * ε * χ - 18 * u_r * χ := by
      dsimp [χ, β] at hhalf ⊢; linarith only [hhalf, hu]
    have hα_le : 12 * ε * χ + 9 * u_r * χ ≤ 1 / 4 := by
      dsimp [χ, β] at hhalf ⊢; linarith only [hhalf, hu]
    have hfloor_le : floor ≤ 2 * η := by
      dsimp [floor]
      exact (div_le_div_of_nonneg_left hη_nn (by norm_num : (0 : ℝ) < 1 / 2) hden_ge).trans_eq
        (by ring)
    have hEk := (hgeo k).trans (add_le_add le_rfl hfloor_le)
    obtain ⟨hxk, -⟩ := hstep k
    have hxk_div : ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖ ≤
        2 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
          3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖A‖ * ‖trueSol A b‖) / (‖A‖ * ‖trueSol A b‖)) := by
      have h1 : (1 / 2 : ℝ) * (‖A‖ * ‖trueSol A b - x (k + 1)‖) ≤
          (1 - u) * (‖A‖ * ‖trueSol A b - x (k + 1)‖) :=
        mul_le_mul_of_nonneg_right h1u_ge (by positivity)
      have h2 := div_le_div_of_nonneg_right (h1.trans hxk) hAx_pos.le
      calc ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖
          = 2 * ((1 / 2 : ℝ) * (‖A‖ * ‖trueSol A b - x (k + 1)‖) / (‖A‖ * ‖trueSol A b‖)) := by
              field_simp [hA_pos.ne', hx_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 zero_le_two
    have hα_η : ((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * η ≤ 6 * u := by
      set ρ := ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)
      have hρ_nn : 0 ≤ ρ := by positivity
      have hxc_le : χ ^ 2 * ρ ≤ c₁⁻¹ := augmentedXConvCond_iff.mp hxc
      have h1 : (12 * ε + 9 * u_r) * (χ ^ 2 * ρ) ≤ 1 := by
        calc (12 * ε + 9 * u_r) * (χ ^ 2 * ρ)
            ≤ c₁ * c₁⁻¹ := mul_le_mul hεc₁ hxc_le (by positivity) hc₁.le
          _ = 1 := mul_inv_cancel₀ hc₁.ne'
      have h2 : u_r * χ ^ 2 * ρ ≤ u := by
        calc u_r * χ ^ 2 * ρ = u_r * (χ ^ 2 * ρ) := by ring
          _ ≤ (c₁ * u) * c₁⁻¹ := mul_le_mul hurc₁ hxc_le (by positivity) (by positivity)
          _ = u := by field_simp [hc₁.ne']
      have hsplit : ((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * η =
          (12 * ε * χ + 9 * u_r * χ) * u +
          u * ((12 * ε + 9 * u_r) * (χ ^ 2 * ρ)) +
          6 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ) +
          12 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ ^ 2 * ρ) := by
        dsimp only [η, ρ]; field_simp [hA_pos.ne', hx_pos.ne', hχ_pos.ne']; ring
      rw [hsplit]
      have ht1 : (12 * ε * χ + 9 * u_r * χ) * u ≤ (1 / 4) * u :=
        mul_le_mul_of_nonneg_right hα_le hu
      have ht2 : u * ((12 * ε + 9 * u_r) * (χ ^ 2 * ρ)) ≤ u := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hu
      have ht3 : 6 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ) ≤ (3 / 2) * u := by
        calc 6 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ)
            ≤ 6 * (1 / 4) * u := mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num))
                hurχ (by positivity) (by norm_num)
          _ = (3 / 2) * u := by ring
      have ht4 : 12 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ ^ 2 * ρ) ≤ 3 * u := by
        calc 12 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ ^ 2 * ρ)
            ≤ 12 * (1 / 4) * u := mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num))
                h2 (by positivity) (by norm_num)
          _ = 3 * u := by ring
      linarith only [ht1, ht2, ht3, ht4, hu]
    have hxc_u : u_r * χ ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ u := by
      have h1 := mul_le_mul_of_nonneg_left (augmentedXConvCond_iff.mp hxc) hur
      have h2 : u_r * c₁⁻¹ ≤ u := by
        rw [← div_eq_mul_inv, div_le_iff₀ hc₁]; linarith only [hurc₁]
      exact (h1.trans h2).trans_eq' (by ring)
    have hEk_mul := mul_le_mul_of_nonneg_left hEk
      (by positivity : 0 ≤ (12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖))
    have hsplit2 : 2 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
          3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖A‖ * ‖trueSol A b‖) / (‖A‖ * ‖trueSol A b‖)) =
        2 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) *
          (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖)) +
        6 * (u_r * χ) +
        12 * (u_r * χ ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))) +
        2 * u := by
      field_simp [hA_pos.ne', hx_pos.ne']; ring
    have h2Ek : 2 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) *
          (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖)) ≤
        ((24 * ε * χ ^ 2 + 18 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ k * E0) +
          24 * u := by
      have h3 : ((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) *
            (q_eff ^ k * E0 + 2 * η) =
          ((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ k * E0) +
            2 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * η) := by ring
      have h4 : 2 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖)) ≤
          ((24 * ε * χ ^ 2 + 18 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ k * E0) +
            4 * (((12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) * η) :=
        (mul_le_mul_of_nonneg_left (hEk_mul.trans_eq h3) zero_le_two).trans_eq (by ring)
      linarith only [h4, hα_η, hu]
    rw [hsplit2] at hxk_div
    linarith only [hxk_div, h2Ek, hurχ, hxc_u]
  · have h1u_ge : (1 / 2 : ℝ) ≤ 1 - u := by
      dsimp [χ, β] at hhalf; linarith only [hhalf, h24_nn, h18_nn]
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - u - 24 * ε * χ - 18 * u_r * χ := by
      dsimp [χ, β] at hhalf ⊢; linarith only [hhalf, hu]
    have hα_le : 12 * ε * χ + 9 * u_r * χ ≤ 1 / 4 := by
      dsimp [χ, β] at hhalf ⊢; linarith only [hhalf, hu]
    have hfloor_le : floor ≤ 2 * η := by
      dsimp [floor]
      exact (div_le_div_of_nonneg_left hη_nn (by norm_num : (0 : ℝ) < 1 / 2) hden_ge).trans_eq
        (by ring)
    have hEk := (hgeo k).trans (add_le_add le_rfl hfloor_le)
    obtain ⟨-, hrk⟩ := hstep k
    have hrk_div : ‖trueResidual A b - r (k + 1)‖ / ‖trueResidual A b‖ ≤
        2 * (((12 * ε * χ + 9 * u_r * χ) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖trueResidual A b‖) / ‖trueResidual A b‖) := by
      have h1 : (1 / 2 : ℝ) * ‖trueResidual A b - r (k + 1)‖ ≤
          (1 - u) * ‖trueResidual A b - r (k + 1)‖ :=
        mul_le_mul_of_nonneg_right h1u_ge (norm_nonneg _)
      have h2 := div_le_div_of_nonneg_right (h1.trans hrk) hr_pos.le
      calc ‖trueResidual A b - r (k + 1)‖ / ‖trueResidual A b‖
          = 2 * ((1 / 2 : ℝ) * ‖trueResidual A b - r (k + 1)‖ / ‖trueResidual A b‖) := by
              field_simp [hr_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 zero_le_two
    have hrc_u : u_r * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖) ≤ u :=
      (mul_le_mul_of_nonneg_left (augmentedRConvCond_iff.mp hrc) hur).trans hurc₂
    have hε_rc : (12 * ε + 9 * u_r) * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (augmentedRConvCond_iff.mp hrc) (by positivity)).trans hεc₂
    have hα_η : ((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) * η ≤ 6 * u := by
      have hsplit : ((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) * η =
          u * ((12 * ε + 9 * u_r) * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖)) +
          (12 * ε * χ + 9 * u_r * χ) * u +
          6 * (12 * ε * χ + 9 * u_r * χ) * (u_r * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖)) +
          12 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ) := by
        dsimp only [η]; field_simp [hr_pos.ne', hχ_pos.ne']; ring
      rw [hsplit]
      have ht1 : u * ((12 * ε + 9 * u_r) * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖)) ≤ u := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hε_rc hu
      have ht2 : (12 * ε * χ + 9 * u_r * χ) * u ≤ (1 / 4) * u :=
        mul_le_mul_of_nonneg_right hα_le hu
      have ht3 : 6 * (12 * ε * χ + 9 * u_r * χ) *
            (u_r * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖)) ≤ (3 / 2) * u := by
        calc 6 * (12 * ε * χ + 9 * u_r * χ) *
              (u_r * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖))
            ≤ 6 * (1 / 4) * u := mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num))
                hrc_u (by positivity) (by norm_num)
          _ = (3 / 2) * u := by ring
      have ht4 : 12 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ) ≤ 3 * u := by
        calc 12 * (12 * ε * χ + 9 * u_r * χ) * (u_r * χ)
            ≤ 12 * (1 / 4) * u := mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num))
                hurχ (by positivity) (by norm_num)
          _ = 3 * u := by ring
      linarith only [ht1, ht2, ht3, ht4, hu]
    have hEk_mul := mul_le_mul_of_nonneg_left hEk
      (by positivity : 0 ≤ (12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖)
    have hsplit2 : 2 * (((12 * ε * χ + 9 * u_r * χ) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖) +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖trueResidual A b‖) / ‖trueResidual A b‖) =
        2 * (((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) *
          (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖)) +
        6 * (u_r * ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖)) +
        12 * (u_r * χ) +
        2 * u := by
      field_simp [hr_pos.ne']; ring
    have h2Ek : 2 * (((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) *
          (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖)) ≤
        ((24 * ε * χ + 18 * u_r * χ) / ‖trueResidual A b‖) * (q_eff ^ k * E0) + 24 * u := by
      have h3 : ((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) * (q_eff ^ k * E0 + 2 * η) =
          ((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) * (q_eff ^ k * E0) +
            2 * (((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) * η) := by ring
      have h4 : 2 * (((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) *
            (χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖)) ≤
          ((24 * ε * χ + 18 * u_r * χ) / ‖trueResidual A b‖) * (q_eff ^ k * E0) +
            4 * (((12 * ε * χ + 9 * u_r * χ) / ‖trueResidual A b‖) * η) :=
        (mul_le_mul_of_nonneg_left (hEk_mul.trans_eq h3) zero_le_two).trans_eq (by ring)
      linarith only [h4, hα_η, hu]
    rw [hsplit2] at hrk_div
    linarith only [hrk_div, h2Ek, hrc_u, hurχ]

/-- **Two-sided saddle-point coupled one-step bounds for QR-based augmented IR**:
generalizes `augmentedSystem_coupled_x_r_step` from symmetric `augmentedMatrix (A + E)` to the
faithful two-sided saddle perturbation `twoSidedSaddleMatrix (A + E₁) (A + E₂)` (Higham Theorem
20.4) via `Matrix.bjorck_twoSidedSaddle_perturbation`, proving the identical `12 ε χ + 9 u_r χ`
contraction coefficients under `ε * (χ + 1) ≤ 1 / 12`. -/
theorem augmentedSystem_coupled_x_r_step_twoSided {m n : ℕ} [NeZero n]
    {A E₁ E₂ : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r_i r_next δr_hat Δf_res f_hat e_r : EuclideanSpace ℝ (Fin m))
    (x_i x_next δx_hat Δg_res g_hat e_x : EuclideanSpace ℝ (Fin n))
    {ε u u_r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (hu4 : u ≤ 1 / 4) (hur : 0 ≤ u_r)
    (hE₁ : ‖E₁‖ ≤ ε * ‖A‖) (hE₂ : ‖E₂‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1)
    (hεχ : ε * (rectCondNumber A /
      Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) + 1) ≤ 1 / 12)
    (hpert : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ
      Sum.elim δr_hat.ofLp δx_hat.ofLp = Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - ((augmentedResidual A b (r_i, x_i)).1 + Δf_res)‖ ≤
      ε * (‖(augmentedResidual A b (r_i, x_i)).1 + Δf_res‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - ((augmentedResidual A b (r_i, x_i)).2 + Δg_res)‖ ≤
      ε * ‖A‖ * ‖δr_hat‖)
    (hΔf_res : ‖Δf_res‖ ≤ u_r * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ +
      ‖A‖ * ‖trueSol A b - x_i‖ + ‖trueResidual A b - r_i‖))
    (hΔg_res : ‖Δg_res‖ ≤ u_r * ‖A‖ * (‖trueResidual A b‖ + ‖trueResidual A b - r_i‖))
    (hr_next : r_next = r_i + δr_hat + e_r) (hx_next : x_next = x_i + δx_hat + e_x)
    (her : ‖e_r‖ ≤ u * ‖r_i + δr_hat‖) (hex : ‖e_x‖ ≤ u * ‖x_i + δx_hat‖) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    let E_curr := χ⁻¹ * (‖A‖ * ‖trueSol A b - x_i‖) + ‖trueResidual A b - r_i‖
    (1 - u) * (‖A‖ * ‖trueSol A b - x_next‖) ≤
      (12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) * E_curr +
        3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
        u * ‖A‖ * ‖trueSol A b‖ ∧
    (1 - u) * ‖trueResidual A b - r_next‖ ≤
      (12 * ε * χ + 9 * u_r * χ) * E_curr +
        3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
        u * ‖trueResidual A b‖ := by
  intro β χ E_curr
  obtain ⟨hA_pos, hAne, hχ_ge⟩ := aug_conv_setup hA hε hβ
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ_ge
  let δr := trueResidual A b - r_i
  let δx := trueSol A b - x_i
  let f := (augmentedResidual A b (r_i, x_i)).1
  let g := (augmentedResidual A b (r_i, x_i)).2
  have hunpert : augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp := by
    have hsub : (δr, δx) = augmentedExactCorrection A b (r_i, x_i) :=
      (augmentedExactCorrection_eq_sub hA b (r_i, x_i)).symm
    rw [show δr = (augmentedExactCorrection A b (r_i, x_i)).1 from congrArg Prod.fst hsub,
      show δx = (augmentedExactCorrection A b (r_i, x_i)).2 from congrArg Prod.snd hsub]
    exact augmentedMatrix_mulVec_augmentedExactCorrection hA b (r_i, x_i)
  have hpert' : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ
      Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim (f + (f_hat - f)).ofLp (g + (g_hat - g)).ofLp := by
    simpa only [add_sub_cancel] using hpert
  obtain ⟨hbx, -, hbr⟩ :=
    Matrix.bjorck_twoSidedSaddle_perturbation hA hε hE₁ hE₂ hβ hunpert hpert'
  set T : ℝ := (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖)
  have hf_eq : f = δr + A.toEuclideanLin δx := by
    dsimp only [f, δr, δx]; rw [augmentedResidual_fst, trueResidual_def, map_sub]; abel
  have hE_nn : 0 ≤ E_curr := by dsimp [E_curr]; positivity
  have hf_le : ‖f‖ ≤ χ * E_curr := by
    have h1 : ‖f‖ ≤ ‖δr‖ + ‖A‖ * ‖δx‖ :=
      hf_eq ▸ (norm_add_le δr _).trans (add_le_add le_rfl (norm_toEuclideanLin_le_conv A δx))
    have h2 : ‖A‖ * ‖δx‖ = χ * (χ⁻¹ * (‖A‖ * ‖δx‖)) := by field_simp [hχ_pos.ne']
    have h3 : ‖δr‖ ≤ χ * ‖δr‖ := le_mul_of_one_le_left (norm_nonneg _) hχ_ge
    have h4 : χ * (χ⁻¹ * (‖A‖ * ‖δx‖)) + χ * ‖δr‖ = χ * E_curr := by
      dsimp only [E_curr]; ring
    linarith only [h1, h2, h3, h4]
  have hAx_le : ‖A‖ * ‖δx‖ ≤ χ * E_curr := by
    have h1 : χ⁻¹ * (‖A‖ * ‖δx‖) ≤ E_curr := le_add_of_nonneg_right (norm_nonneg _)
    calc ‖A‖ * ‖δx‖ = χ * (χ⁻¹ * (‖A‖ * ‖δx‖)) := by field_simp [hχ_pos.ne']
      _ ≤ χ * E_curr := mul_le_mul_of_nonneg_left h1 hχ_pos.le
  have hδr_le : ‖δr‖ ≤ E_curr := le_add_of_nonneg_left (by positivity)
  have hε_le : ε ≤ 1 / 24 := by
    have hχ1 : (2 : ℝ) ≤ χ + 1 := by linarith only [hχ_ge]
    have h2ε : ε * 2 ≤ ε * (χ + 1) := mul_le_mul_of_nonneg_left hχ1 hε
    have hχ_eq : χ = rectCondNumber A /
        Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := rfl
    rw [← hχ_eq] at hεχ
    linarith only [h2ε, hεχ]
  have hεχ_le : ε * χ ≤ 1 / 12 := by
    have h1 : ε * χ ≤ ε * (χ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε
    have hχ_eq : χ = rectCondNumber A /
        Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := rfl
    rw [← hχ_eq] at hεχ
    linarith only [h1, hεχ]
  have hT_def : ‖δr_hat - δr‖ ≤ T + 2 * ε * χ * ‖δr_hat‖ := by
    have hχ_eq : χ = rectCondNumber A /
        Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := rfl
    have h1 : ‖δr_hat - δr‖ ≤ (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) +
        χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖ + 2 * ε * ‖δr_hat‖) := hχ_eq ▸ hbr
    linarith only [h1]
  have hdrh : ‖δr_hat‖ ≤ (6 / 5 : ℝ) * (‖δr‖ + T) := by
    have h0 := norm_add_le δr (δr_hat - δr)
    rw [add_sub_cancel] at h0
    have h1 : ‖δr_hat‖ ≤ ‖δr‖ + T + 2 * (ε * χ) * ‖δr_hat‖ := by linarith only [h0, hT_def]
    have h2 : 2 * (ε * χ) * ‖δr_hat‖ ≤ (1 / 6 : ℝ) * ‖δr_hat‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hεχ_le]) (norm_nonneg _)
    linarith only [h1, h2]
  have hf_sub_le : ‖f_hat - f‖ ≤
      (11 / 5 : ℝ) * (ε * χ) * E_curr + (6 / 5 : ℝ) * ε * T + (25 / 24 : ℝ) * ‖Δf_res‖ := by
    have h1 : ‖f_hat - f‖ ≤ ‖f_hat - (f + Δf_res)‖ + ‖Δf_res‖ := by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using
        norm_add_le (f_hat - (f + Δf_res)) Δf_res
    have hfd : ‖f + Δf_res‖ ≤ ‖f‖ + ‖Δf_res‖ := norm_add_le f Δf_res
    have hδr_χ : ‖δr‖ ≤ χ * E_curr := hδr_le.trans (le_mul_of_one_le_left hE_nn hχ_ge)
    have hsum : ‖f‖ + ‖Δf_res‖ + (6 / 5 : ℝ) * (‖δr‖ + T) ≤
        (11 / 5 : ℝ) * χ * E_curr + (6 / 5 : ℝ) * T + ‖Δf_res‖ := by
      linarith only [hf_le, hδr_χ]
    have h2 : ‖f_hat - f‖ ≤
        ε * ((11 / 5 : ℝ) * χ * E_curr + (6 / 5 : ℝ) * T + ‖Δf_res‖) + ‖Δf_res‖ := by
      have ha : ‖f + Δf_res‖ + ‖δr_hat‖ ≤
          (11 / 5 : ℝ) * χ * E_curr + (6 / 5 : ℝ) * T + ‖Δf_res‖ := by
        linarith only [hfd, hdrh, hsum]
      exact h1.trans (add_le_add (hf_hat.trans (mul_le_mul_of_nonneg_left ha hε)) le_rfl)
    have h3 : ε * ‖Δf_res‖ ≤ (1 / 24 : ℝ) * ‖Δf_res‖ :=
      mul_le_mul_of_nonneg_right hε_le (norm_nonneg _)
    linarith only [h2, h3]
  have hg_sub_le : ‖g_hat - g‖ / ‖A‖ ≤ (6 / 5 : ℝ) * ε * (‖δr‖ + T) + ‖Δg_res‖ / ‖A‖ := by
    have h1 : ‖g_hat - g‖ ≤ ‖g_hat - (g + Δg_res)‖ + ‖Δg_res‖ := by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using
        norm_add_le (g_hat - (g + Δg_res)) Δg_res
    have h2 : ‖g_hat - g‖ ≤ ε * ‖A‖ * ((6 / 5 : ℝ) * (‖δr‖ + T)) + ‖Δg_res‖ :=
      h1.trans (add_le_add (hg_hat.trans (mul_le_mul_of_nonneg_left hdrh (by positivity))) le_rfl)
    rw [div_le_iff₀ hA_pos]
    exact h2.trans_eq (by rw [add_mul, div_mul_cancel₀ _ hA_pos.ne']; ring)
  have hT_le : T ≤ 6 * (ε * χ) * E_curr + 2 * (‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖)) := by
    have hεAx : ε * ‖A‖ * ‖δx‖ ≤ ε * χ * E_curr := by
      calc ε * ‖A‖ * ‖δx‖ = ε * (‖A‖ * ‖δx‖) := by ring
        _ ≤ ε * (χ * E_curr) := mul_le_mul_of_nonneg_left hAx_le hε
        _ = ε * χ * E_curr := by ring
    have hχεr : χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) ≤
        χ * ((6 / 5 : ℝ) * ε * (E_curr + T) + ‖Δg_res‖ / ‖A‖ + ε * E_curr) := by
      refine mul_le_mul_of_nonneg_left ?_ hχ_pos.le
      have hεr1 := mul_le_mul_of_nonneg_left hδr_le hε
      have hεr2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hδr_le le_rfl : ‖δr‖ + T ≤ E_curr + T) hε)
        (by norm_num : (0 : ℝ) ≤ 6 / 5)
      linarith only [hg_sub_le, hεr1, hεr2]
    have hT_raw : T ≤ (6 / 5 : ℝ) * (1 + χ) * ε * T + (27 / 5 : ℝ) * (ε * χ) * E_curr +
        (25 / 24 : ℝ) * ‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖) := by
      have h1 : χ * ((6 / 5 : ℝ) * ε * (E_curr + T) + ‖Δg_res‖ / ‖A‖ + ε * E_curr) =
          (6 / 5 : ℝ) * χ * ε * T + (11 / 5 : ℝ) * (ε * χ) * E_curr +
            χ * (‖Δg_res‖ / ‖A‖) := by ring
      have hTdef : T = ‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖ + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := rfl
      linarith only [hTdef, hf_sub_le, hεAx, hχεr, h1]
    have hεT : (6 / 5 : ℝ) * (1 + χ) * ε * T ≤ (1 / 10 : ℝ) * T := by
      have hT_nn : 0 ≤ T := by dsimp [T]; positivity
      have hcoeff : (6 / 5 : ℝ) * (1 + χ) * ε ≤ 1 / 10 := by
        have hχ_eq : χ = rectCondNumber A /
            Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := rfl
        rw [← hχ_eq] at hεχ
        nlinarith only [hεχ]
      exact mul_le_mul_of_nonneg_right hcoeff hT_nn
    have hres_nn : 0 ≤ ‖Δf_res‖ := norm_nonneg _
    have hg_nn : 0 ≤ χ * (‖Δg_res‖ / ‖A‖) := by positivity
    linarith only [hT_raw, hεT, hres_nn, hg_nn]
  have hres_comb : ‖Δf_res‖ + χ * (‖Δg_res‖ / ‖A‖) ≤
      3 * u_r * χ * E_curr + u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
    have hAx_x : ‖A‖ * ‖trueSol A b - x_i‖ + ‖trueResidual A b - r_i‖ ≤ 2 * χ * E_curr := by
      have h1 : ‖A‖ * ‖trueSol A b - x_i‖ ≤ χ * E_curr := hAx_le
      have h2 : ‖trueResidual A b - r_i‖ ≤ χ * E_curr :=
        hδr_le.trans (le_mul_of_one_le_left hE_nn hχ_ge)
      linarith only [h1, h2]
    have hf_r : ‖Δf_res‖ ≤ u_r * (‖A‖ * ‖trueSol A b‖) + u_r * ‖trueResidual A b‖ +
        2 * (u_r * χ * E_curr) := by
      have h1 : ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x_i‖ +
          ‖trueResidual A b - r_i‖ ≤
          ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + 2 * χ * E_curr := by
        linarith only [hAx_x]
      exact (hΔf_res.trans (mul_le_mul_of_nonneg_left h1 hur)).trans_eq (by ring)
    have hg_r : χ * (‖Δg_res‖ / ‖A‖) ≤ u_r * χ * ‖trueResidual A b‖ + u_r * χ * E_curr := by
      have hg1 : ‖Δg_res‖ / ‖A‖ ≤ u_r * (‖trueResidual A b‖ + ‖δr‖) := by
        rw [div_le_iff₀ hA_pos]; exact hΔg_res.trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_left hg1 hχ_pos.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hδr_le) hur)
          hχ_pos.le)).trans_eq (by ring)
    have hrx_nn : 0 ≤ u_r * ‖trueResidual A b‖ := by positivity
    have hrx_le : u_r * ‖trueResidual A b‖ ≤ u_r * χ * ‖trueResidual A b‖ := by
      calc u_r * ‖trueResidual A b‖ = (u_r * ‖trueResidual A b‖) * 1 := by ring
        _ ≤ (u_r * ‖trueResidual A b‖) * χ := mul_le_mul_of_nonneg_left hχ_ge hrx_nn
        _ = u_r * χ * ‖trueResidual A b‖ := by ring
    linarith only [hf_r, hg_r, hrx_le]
  have hT_tot : T ≤ (6 * ε * χ + 6 * u_r * χ) * E_curr +
      2 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
    linarith only [hT_le, hres_comb]
  have hT_tot3 : T ≤ (12 * ε * χ + 9 * u_r * χ) * E_curr +
      3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
    have hnn1 : 0 ≤ ε * χ * E_curr := by positivity
    have hnn2 : 0 ≤ u_r * χ * E_curr := by positivity
    have hnn3 : 0 ≤ u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by positivity
    linarith only [hT_tot, hnn1, hnn2, hnn3]
  refine ⟨?_, ?_⟩
  · have hsub : trueSol A b - x_next = (δx - δx_hat) - e_x := by
      rw [hx_next]; dsimp only [δx]; rw [← sub_sub, ← sub_sub]
    have hx_mid : x_i + δx_hat = trueSol A b - (δx - δx_hat) := by dsimp only [δx]; abel
    have hn : ‖trueSol A b - x_next‖ ≤ (1 + u) * ‖δx_hat - δx‖ + u * ‖trueSol A b‖ := by
      have hxn : ‖x_i + δx_hat‖ ≤ ‖trueSol A b‖ + ‖δx_hat - δx‖ :=
        (congrArg norm hx_mid).trans_le
          ((norm_sub_le (trueSol A b) (δx - δx_hat)).trans_eq (by rw [norm_sub_rev δx δx_hat]))
      have hex_le := hex.trans (mul_le_mul_of_nonneg_left hxn hu)
      have hdx : ‖(δx - δx_hat) - e_x‖ ≤ ‖δx_hat - δx‖ + ‖e_x‖ :=
        (norm_sub_le (δx - δx_hat) e_x).trans_eq (by rw [norm_sub_rev δx δx_hat])
      calc ‖trueSol A b - x_next‖ = ‖(δx - δx_hat) - e_x‖ := congrArg norm hsub
        _ ≤ ‖δx_hat - δx‖ + ‖e_x‖ := hdx
        _ ≤ ‖δx_hat - δx‖ + u * (‖trueSol A b‖ + ‖δx_hat - δx‖) := add_le_add le_rfl hex_le
        _ = (1 + u) * ‖δx_hat - δx‖ + u * ‖trueSol A b‖ := by ring
    have hbx_T : ‖A‖ * ‖δx_hat - δx‖ ≤ χ * T := by
      have hχ_eq : χ = rectCondNumber A /
          Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A) := rfl
      have hT_eq : T = (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := rfl
      calc ‖A‖ * ‖δx_hat - δx‖
          ≤ χ * (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ ^ 2 * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := by
            rw [hχ_eq]; exact hbx
        _ = χ * T := by rw [hT_eq]; ring
    have hmul := mul_le_mul_of_nonneg_left hn hA_pos.le
    have hx_1u : ‖A‖ * ‖trueSol A b - x_next‖ ≤
        (1 + u) * (χ * T) + u * ‖A‖ * ‖trueSol A b‖ := by
      have h2 := mul_le_mul_of_nonneg_left hbx_T (by linarith only [hu] : 0 ≤ 1 + u)
      linarith only [hmul, h2]
    have h1u_sub : (1 - u) * (‖A‖ * ‖trueSol A b - x_next‖) ≤ ‖A‖ * ‖trueSol A b - x_next‖ :=
      mul_le_of_le_one_left (by positivity) (by linarith only [hu])
    have h54 : (1 + u) * (χ * T) ≤ (5 / 4 : ℝ) * (χ * T) :=
      mul_le_mul_of_nonneg_right (by linarith only [hu4])
        (mul_nonneg hχ_pos.le (by dsimp [T]; positivity))
    have h54_T : (5 / 4 : ℝ) * (χ * T) ≤
        (12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) * E_curr +
          3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
      have h54_raw : (5 / 4 : ℝ) * T ≤ (15 / 2 : ℝ) * (ε * χ) * E_curr +
          (15 / 2 : ℝ) * (u_r * χ) * E_curr +
          (5 / 2 : ℝ) * (u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)) := by
        linarith only [mul_le_mul_of_nonneg_left hT_tot (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      have hnn1 : 0 ≤ ε * χ * E_curr := by positivity
      have hnn2 : 0 ≤ u_r * χ * E_curr := by positivity
      have hnn3 : 0 ≤ u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by positivity
      have h54_ub : (5 / 4 : ℝ) * T ≤ (12 * ε * χ + 9 * u_r * χ) * E_curr +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
        linarith only [h54_raw, hnn1, hnn2, hnn3]
      have hmulχ := mul_le_mul_of_nonneg_left h54_ub hχ_pos.le
      calc (5 / 4 : ℝ) * (χ * T) = χ * ((5 / 4 : ℝ) * T) := by ring
        _ ≤ χ * ((12 * ε * χ + 9 * u_r * χ) * E_curr +
              3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)) := hmulχ
        _ = (12 * ε * χ ^ 2 + 9 * u_r * χ ^ 2) * E_curr +
              3 * u_r * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by ring
    linarith only [h1u_sub, hx_1u, h54, h54_T]
  · have hsub : trueResidual A b - r_next = (δr - δr_hat) - e_r := by
      rw [hr_next]; dsimp only [δr]; rw [← sub_sub, ← sub_sub]
    have hT_nn : 0 ≤ T := by dsimp [T]; positivity
    have hδr_diff : ‖δr_hat - δr‖ ≤
        ((48 / 5 : ℝ) * (ε * χ) + (36 / 5 : ℝ) * (u_r * χ)) * E_curr +
          (12 / 5 : ℝ) * (u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)) := by
      have h1 : ‖δr_hat - δr‖ ≤ T + (12 / 5 : ℝ) * (ε * χ) * (‖δr‖ + T) := by
        have hmul := mul_le_mul_of_nonneg_left hdrh (by positivity : 0 ≤ 2 * ε * χ)
        linarith only [hT_def, hmul]
      have h2 : (12 / 5 : ℝ) * (ε * χ) * T ≤ (1 / 5 : ℝ) * T :=
        mul_le_mul_of_nonneg_right (by linarith only [hεχ_le]) hT_nn
      have h3 : (12 / 5 : ℝ) * (ε * χ) * ‖δr‖ ≤ (12 / 5 : ℝ) * (ε * χ) * E_curr :=
        mul_le_mul_of_nonneg_left hδr_le (by positivity)
      have h4 : ‖δr_hat - δr‖ ≤ (6 / 5 : ℝ) * T + (12 / 5 : ℝ) * (ε * χ) * E_curr := by
        linarith only [h1, h2, h3]
      have h5 : (6 / 5 : ℝ) * T ≤ (36 / 5 : ℝ) * (ε * χ) * E_curr +
          (36 / 5 : ℝ) * (u_r * χ) * E_curr +
          (12 / 5 : ℝ) * (u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)) := by
        linarith only [mul_le_mul_of_nonneg_left hT_tot (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      linarith only [h4, h5]
    have hr_mid : r_i + δr_hat = trueResidual A b - (δr - δr_hat) := by dsimp only [δr]; abel
    have hn : ‖trueResidual A b - r_next‖ ≤
        (1 + u) * ‖δr_hat - δr‖ + u * ‖trueResidual A b‖ := by
      have hrn : ‖r_i + δr_hat‖ ≤ ‖trueResidual A b‖ + ‖δr_hat - δr‖ :=
        (congrArg norm hr_mid).trans_le
          ((norm_sub_le (trueResidual A b) (δr - δr_hat)).trans_eq
            (by rw [norm_sub_rev δr δr_hat]))
      have her_le := her.trans (mul_le_mul_of_nonneg_left hrn hu)
      have hdr : ‖(δr - δr_hat) - e_r‖ ≤ ‖δr_hat - δr‖ + ‖e_r‖ :=
        (norm_sub_le (δr - δr_hat) e_r).trans_eq (by rw [norm_sub_rev δr δr_hat])
      calc ‖trueResidual A b - r_next‖ = ‖(δr - δr_hat) - e_r‖ := congrArg norm hsub
        _ ≤ ‖δr_hat - δr‖ + ‖e_r‖ := hdr
        _ ≤ ‖δr_hat - δr‖ + u * (‖trueResidual A b‖ + ‖δr_hat - δr‖) :=
            add_le_add le_rfl her_le
        _ = (1 + u) * ‖δr_hat - δr‖ + u * ‖trueResidual A b‖ := by ring
    have h1u_sub : (1 - u) * ‖trueResidual A b - r_next‖ ≤ ‖trueResidual A b - r_next‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hu])
    have h54 : (1 + u) * ‖δr_hat - δr‖ ≤ (5 / 4 : ℝ) * ‖δr_hat - δr‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hu4]) (norm_nonneg _)
    have h54_r : (5 / 4 : ℝ) * ‖δr_hat - δr‖ ≤
        (12 * ε * χ + 9 * u_r * χ) * E_curr +
          3 * u_r * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) := by
      linarith only [mul_le_mul_of_nonneg_left hδr_diff (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    linarith only [h1u_sub, hn, h54, h54_r]

private lemma norm_toLp_abs_conv {m : ℕ} (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (fun i ↦ |v i|) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  simp [EuclideanSpace.norm_eq]

private lemma norm_le_of_abs_le_nonneg_conv {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hxy : ∀ i, |x.ofLp i| ≤ y.ofLp i) : ‖x‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hy0 : 0 ≤ y.ofLp i := (abs_nonneg (x.ofLp i)).trans (hxy i)
  simpa only [Real.norm_eq_abs, sq_abs, abs_of_nonneg hy0] using
    (sq_le_sq₀ (abs_nonneg (x.ofLp i)) hy0).mpr (hxy i)

section ConcreteMultiStepConvergence

/-- Full per-step IEEE-style floating-point rounding schedule for Algorithm 4.1 (`flResidual`,
`flVecSub`, `flMatVec`, `flAugmentedQRSolve`, and `flVecAdd`). -/
structure AugmentedIRStepRound (m n : ℕ) where
  /-- Multiplicative perturbations for `flResidual b A x_i`. -/
  δF : Fin m → Fin n → ℝ
  /-- Additive perturbations for `flResidual b A x_i`. -/
  ηF : Fin m → Fin n → ℝ
  /-- Outer subtraction perturbations for `flResidual b A x_i`. -/
  ζF : Fin m → ℝ
  /-- Subtraction perturbations for `flVecSub r_b_ax r_i`. -/
  ζF2 : Fin m → ℝ
  /-- Multiplicative perturbations for `flMatVec Aᵀ r_i`. -/
  δG : Fin n → Fin m → ℝ
  /-- Additive perturbations for `flMatVec Aᵀ r_i`. -/
  ηG : Fin n → Fin m → ℝ
  /-- Inner Björck 4-step QR augmented solve rounding schedule. -/
  qrSolve : AugmentedQRSolveRound m n
  /-- Update addition perturbations for `flVecAdd r_i δr_hat`. -/
  δEr : Fin m → ℝ
  /-- Update addition perturbations for `flVecAdd x_i δx_hat`. -/
  δEx : Fin n → ℝ

/-- Unit-roundoff bounds for an Algorithm 4.1 step: residual-precision `u_r` on `(δF, ηF, ζF,
ζF2, δG, ηG)` and working-precision `u` on `(qrSolve, δEr, δEx)`. -/
@[expose] def AugmentedIRStepRound.BoundedBy {m n : ℕ} (ρ : AugmentedIRStepRound m n)
    (u u_r : ℝ) : Prop :=
  (∀ i j, |ρ.δF i j| ≤ u_r) ∧ (∀ i j, |ρ.ηF i j| ≤ u_r) ∧ (∀ i, |ρ.ζF i| ≤ u_r) ∧
    (∀ i, |ρ.ζF2 i| ≤ u_r) ∧ (∀ i j, |ρ.δG i j| ≤ u_r) ∧ (∀ i j, |ρ.ηG i j| ≤ u_r) ∧
    ρ.qrSolve.BoundedBy u ∧ (∀ i, |ρ.δEr i| ≤ u) ∧ (∀ i, |ρ.δEx i| ≤ u)

/-- Concrete floating-point Algorithm 4.1 step `(r_i, x_i) ↦ (r_{i+1}, x_{i+1})`:
computes `f̂_i = flVecSub (flResidual b A x_i) r_i` and `ĝ_i = -flMatVec Aᵀ r_i` at residual
precision `u_r`, solves `(δr̂_i, δx̂_i) = flAugmentedQRSolve A f̂_i ĝ_i` at working precision `u`,
and updates `(r_{i+1}, x_{i+1}) = (flVecAdd r_i δr̂_i, flVecAdd x_i δx̂_i)` at working
precision `u`. -/
@[expose] noncomputable def flAugmentedIRStep {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (rx : (Fin m → ℝ) × (Fin n → ℝ)) (ρ : AugmentedIRStepRound m n) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  let r_b_ax := FloatingPoint.flResidual b A rx.2 ρ.δF ρ.ηF ρ.ζF
  let f_hat := FloatingPoint.flVecSub r_b_ax rx.1 ρ.ζF2
  let g_hat := -(FloatingPoint.flMatVec Aᵀ rx.1 ρ.δG ρ.ηG)
  let sol := flAugmentedQRSolve hnm A f_hat g_hat ρ.qrSolve
  (FloatingPoint.flVecAdd rx.1 sol.1 ρ.δEr, FloatingPoint.flVecAdd rx.2 sol.2 ρ.δEx)

/-- **End-to-end concrete floating-point multi-step convergence (Section 4.3)**:
runs the concrete IEEE-style Algorithm 4.1 recurrence `flAugmentedIRStep` from any initial
`(r₀, x₀)` using `flResidual`, `flVecSub`, `flMatVec`, `flAugmentedQRSolve` (Higham Theorem 20.4),
and `flVecAdd`, deriving all contraction, floor, and `O(u)` `AugmentedXConvCond` /
`AugmentedRConvCond` guarantees without any external `E`, `hpert`, or `hstep` hypotheses. -/
theorem augmentedSystem_fl_qr_multistep_convergence {m n : ℕ} [NeZero n] (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (hr : trueResidual A b ≠ 0)
    (r₀ : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ : ℕ → AugmentedIRStepRound m n) {u u_r : ℝ}
    (hu : 0 ≤ u) (hur : 0 ≤ u_r) (hm_u : 1800 * (m : ℝ) * u < 1)
    (h2n_ur : 2 * (n : ℝ) * u_r ≤ 1 / 2) (hm_ur : (m : ℝ) * u_r ≤ 1 / 2)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) *
      rectCondNumber A < 1)
    (hconv :
      let ε := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u
      let χ := rectCondNumber A / Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A)
      let u_r_eff := (12 * (n : ℝ) ^ ((3 : ℝ) / 2) + 2 * (m : ℝ) * Real.sqrt n + 1) * u_r
      u + 24 * ε * χ + 18 * u_r_eff * χ < 1)
    (hρ : ∀ k, (ρ k).BoundedBy u u_r) :
    let seq : ℕ → (Fin m → ℝ) × (Fin n → ℝ) :=
      Nat.rec (r₀.ofLp, x₀.ofLp) (fun k cur ↦ flAugmentedIRStep hnm A b.ofLp cur (ρ k))
    let r : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (seq k).1
    let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (seq k).2
    let ε := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u
    let χ := rectCondNumber A / Real.sqrt (1 - (Real.sqrt 2 + 1) * ε * rectCondNumber A)
    let u_r_eff := (12 * (n : ℝ) ^ ((3 : ℝ) / 2) + 2 * (m : ℝ) * Real.sqrt n + 1) * u_r
    let q_eff := (24 * ε * χ + 18 * u_r_eff * χ) / (1 - u)
    let η := u * (χ⁻¹ * ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖) +
      6 * u_r_eff * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖)
    let E0 := χ⁻¹ * (‖A‖ * ‖trueSol A b - x₀‖) + ‖trueResidual A b - r₀‖
    let floor := η / (1 - u - 24 * ε * χ - 18 * u_r_eff * χ)
    0 ≤ q_eff ∧ q_eff < 1 ∧
      (∀ i : ℕ,
        ‖trueSol A b - x i‖ / ‖trueSol A b‖ ≤
          (χ / (‖A‖ * ‖trueSol A b‖)) * (q_eff ^ i * E0 + floor) ∧
        ‖trueResidual A b - r i‖ / ‖trueResidual A b‖ ≤
          (1 / ‖trueResidual A b‖) * (q_eff ^ i * E0 + floor)) ∧
      (u + 24 * ε * χ + 18 * u_r_eff * χ ≤ 1 / 2 →
        (∀ {c₁ : ℝ}, 0 < c₁ → u_r_eff ≤ c₁ * u → 12 * ε + 9 * u_r_eff ≤ c₁ →
          u_r_eff * χ ≤ u → AugmentedXConvCond A b χ c₁ →
          ∀ k : ℕ, ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖ ≤
            ((24 * ε * χ ^ 2 + 18 * u_r_eff * χ ^ 2) / (‖A‖ * ‖trueSol A b‖)) *
              (q_eff ^ k * E0) + 44 * u) ∧
        (∀ {c₂ : ℝ}, 0 < c₂ → u_r_eff * c₂ ≤ u → (12 * ε + 9 * u_r_eff) * c₂ ≤ 1 →
          u_r_eff * χ ≤ u → AugmentedRConvCond A b c₂ →
          ∀ k : ℕ, ‖trueResidual A b - r (k + 1)‖ / ‖trueResidual A b‖ ≤
            ((24 * ε * χ + 18 * u_r_eff * χ) / ‖trueResidual A b‖) *
              (q_eff ^ k * E0) + 44 * u)) := by
  intro seq r x ε χ u_r_eff q_eff η E0 floor
  have hn_pos : 0 < n := NeZero.pos n
  have hm_ge1 : 1 ≤ m := Nat.lt_of_lt_of_le hn_pos hnm
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde 1800 m u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu hm_u
  have hε_nn : 0 ≤ ε := by positivity
  have hur_eff_nn : 0 ≤ u_r_eff := by dsimp [u_r_eff]; positivity
  have hβ_nn : 0 ≤ (Real.sqrt 2 + 1) * ε * rectCondNumber A :=
    mul_nonneg (mul_nonneg (by positivity) hε_nn) (rectCondNumber_nonneg A)
  have hχ_ge : 1 ≤ χ :=
    (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).1.trans
      (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).2
  have hεχ_le : ε * (χ + 1) ≤ 1 / 12 := by
    have h24 : 24 * ε * χ < 1 := by
      dsimp only [ε, χ] at hconv ⊢
      have h18_nn : 0 ≤ 18 * u_r_eff * χ := mul_nonneg (mul_nonneg (by norm_num) hur_eff_nn)
        (le_trans zero_le_one hχ_ge)
      linarith only [hconv, hu, h18_nn]
    have h2εχ : ε * (χ + 1) ≤ 2 * (ε * χ) := by nlinarith only [hε_nn, hχ_ge]
    linarith only [h24, h2εχ]
  have hstep : ∀ k : ℕ,
      let E_k := χ⁻¹ * (‖A‖ * ‖trueSol A b - x k‖) + ‖trueResidual A b - r k‖
      (1 - u) * (‖A‖ * ‖trueSol A b - x (k + 1)‖) ≤
        (12 * ε * χ ^ 2 + 9 * u_r_eff * χ ^ 2) * E_k +
          3 * u_r_eff * χ * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖A‖ * ‖trueSol A b‖ ∧
      (1 - u) * ‖trueResidual A b - r (k + 1)‖ ≤
        (12 * ε * χ + 9 * u_r_eff * χ) * E_k +
          3 * u_r_eff * (‖A‖ * ‖trueSol A b‖ + 2 * χ * ‖trueResidual A b‖) +
          u * ‖trueResidual A b‖ := by
    intro k
    obtain ⟨hδf, hηf, hζf, hζf2, hδg, hηg, hqr_ρ, hδer, hδex⟩ := hρ k
    let r_b_ax := FloatingPoint.flResidual b.ofLp A (x k).ofLp
      (ρ k).δF (ρ k).ηF (ρ k).ζF
    let f_res : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (FloatingPoint.flVecSub r_b_ax (r k).ofLp (ρ k).ζF2)
    let g_res : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (-(FloatingPoint.flMatVec Aᵀ (r k).ofLp (ρ k).δG (ρ k).ηG))
    let sol := flAugmentedQRSolve hnm A f_res.ofLp g_res.ofLp (ρ k).qrSolve
    let δr_hat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 sol.1
    let δx_hat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 sol.2
    obtain ⟨E₁, E₂, Δf_raw, Δg_raw, hE₁, hE₂, hΔf_raw, hΔg_raw, hsaddle⟩ :=
      flAugmentedQRSolve_backward_error hnm hA f_res.ofLp g_res.ofLp (ρ k).qrSolve
        hu hm_u hβ hqr_ρ
    let f_hat : EuclideanSpace ℝ (Fin m) := f_res + WithLp.toLp 2 Δf_raw
    let g_hat : EuclideanSpace ℝ (Fin n) := g_res + WithLp.toLp 2 Δg_raw
    let Δf_res : EuclideanSpace ℝ (Fin m) := f_res - (augmentedResidual A b (r k, x k)).1
    let Δg_res : EuclideanSpace ℝ (Fin n) := g_res - (augmentedResidual A b (r k, x k)).2
    let e_r : EuclideanSpace ℝ (Fin m) := r (k + 1) - (r k + δr_hat)
    let e_x : EuclideanSpace ℝ (Fin n) := x (k + 1) - (x k + δx_hat)
    have hr_next_eq : r (k + 1) = r k + δr_hat + e_r := by dsimp only [e_r]; abel
    have hx_next_eq : x (k + 1) = x k + δx_hat + e_x := by dsimp only [e_x]; abel
    have her_le : ‖e_r‖ ≤ u * ‖r k + δr_hat‖ := by
      have hraw := FloatingPoint.norm_flVecAdd_sub_le (r k).ofLp δr_hat.ofLp (ρ k).δEr hu hδer
      have he_eq : (WithLp.toLp 2 (FloatingPoint.flVecAdd (r k).ofLp δr_hat.ofLp (ρ k).δEr) -
          (WithLp.toLp 2 (r k).ofLp + WithLp.toLp 2 δr_hat.ofLp) :
          EuclideanSpace ℝ (Fin m)) = e_r := rfl
      have hrk1_eq : (WithLp.toLp 2 (r k).ofLp + WithLp.toLp 2 δr_hat.ofLp :
          EuclideanSpace ℝ (Fin m)) = r k + δr_hat := rfl
      rwa [he_eq, hrk1_eq] at hraw
    have hex_le : ‖e_x‖ ≤ u * ‖x k + δx_hat‖ := by
      have hraw := FloatingPoint.norm_flVecAdd_sub_le (x k).ofLp δx_hat.ofLp (ρ k).δEx hu hδex
      have he_eq : (WithLp.toLp 2 (FloatingPoint.flVecAdd (x k).ofLp δx_hat.ofLp (ρ k).δEx) -
          (WithLp.toLp 2 (x k).ofLp + WithLp.toLp 2 δx_hat.ofLp) :
          EuclideanSpace ℝ (Fin n)) = e_x := rfl
      have hxk1_eq : (WithLp.toLp 2 (x k).ofLp + WithLp.toLp 2 δx_hat.ofLp :
          EuclideanSpace ℝ (Fin n)) = x k + δx_hat := rfl
      rwa [he_eq, hxk1_eq] at hraw
    have hpert' : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ
        Sum.elim δr_hat.ofLp δx_hat.ofLp = Sum.elim f_hat.ofLp g_hat.ofLp := hsaddle
    have hf_hat' : ‖f_hat - ((augmentedResidual A b (r k, x k)).1 + Δf_res)‖ ≤
        ε * (‖(augmentedResidual A b (r k, x k)).1 + Δf_res‖ + ‖δr_hat‖) := by
      have hf1 : f_hat - ((augmentedResidual A b (r k, x k)).1 + Δf_res) =
          WithLp.toLp 2 Δf_raw := by
        dsimp only [f_hat, Δf_res]; abel
      have hf2 : (augmentedResidual A b (r k, x k)).1 + Δf_res = f_res := by
        dsimp only [Δf_res]; abel
      rw [hf1, hf2]
      exact hΔf_raw
    have hg_hat' : ‖g_hat - ((augmentedResidual A b (r k, x k)).2 + Δg_res)‖ ≤
        ε * ‖A‖ * ‖δr_hat‖ := by
      have hg1 : g_hat - ((augmentedResidual A b (r k, x k)).2 + Δg_res) =
          WithLp.toLp 2 Δg_raw := by
        dsimp only [g_hat, Δg_res]; abel
      rw [hg1]
      exact hΔg_raw
    have hur_half : u_r ≤ 1 / 2 := by
      have h1 : u_r ≤ (m : ℝ) * u_r := le_mul_of_one_le_left hur (Nat.one_le_cast.mpr hm_ge1)
      linarith only [h1, hm_ur]
    have hΔf_res' : ‖Δf_res‖ ≤ u_r_eff * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ +
        ‖A‖ * ‖trueSol A b - x k‖ + ‖trueResidual A b - r k‖) := by
      let f_ex := (b.ofLp - A *ᵥ (x k).ofLp) - (r k).ofLp
      let err_res := r_b_ax - (b.ofLp - A *ᵥ (x k).ofLp)
      have hcomp : ∀ i : Fin m,
          |Δf_res.ofLp i| ≤ (1 + u_r) * |err_res i| + u_r * |f_ex i| := by
        intro i
        have hi : Δf_res.ofLp i =
            err_res i * (1 + (ρ k).ζF2 i) + f_ex i * (ρ k).ζF2 i := by
          have hsub : Δf_res.ofLp i =
              FloatingPoint.flVecSub r_b_ax (r k).ofLp (ρ k).ζF2 i -
                (b.ofLp i - (r k).ofLp i - (A *ᵥ (x k).ofLp) i) := by
            simp only [Δf_res, f_res, augmentedResidual_fst, WithLp.ofLp_sub, Pi.sub_apply]
            rfl
          rw [hsub, FloatingPoint.flVecSub_apply]
          simp only [err_res, f_ex, Pi.sub_apply]
          ring
        have h1 := abs_add_le (err_res i * (1 + (ρ k).ζF2 i)) (f_ex i * (ρ k).ζF2 i)
        rw [abs_mul, abs_mul] at h1
        have hz := hζf2 i
        have h1z : |1 + (ρ k).ζF2 i| ≤ 1 + u_r :=
          (abs_add_le 1 ((ρ k).ζF2 i)).trans (by simp only [abs_one]; exact add_le_add le_rfl hz)
        calc |Δf_res.ofLp i|
            ≤ |err_res i| * |1 + (ρ k).ζF2 i| + |f_ex i| * |(ρ k).ζF2 i| := by
              rw [hi]; exact h1
          _ ≤ |err_res i| * (1 + u_r) + |f_ex i| * u_r :=
              add_le_add (mul_le_mul_of_nonneg_left h1z (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
          _ = (1 + u_r) * |err_res i| + u_r * |f_ex i| := by ring
      have hnorm_tri : ‖Δf_res‖ ≤
          (1 + u_r) * ‖(WithLp.toLp 2 err_res : EuclideanSpace ℝ (Fin m))‖ +
          u_r * ‖(WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m))‖ := by
        have hv1 : ‖Δf_res‖ ≤ ‖(1 + u_r) •
            (WithLp.toLp 2 (fun i ↦ |err_res i|) : EuclideanSpace ℝ (Fin m)) +
            u_r • (WithLp.toLp 2 (fun i ↦ |f_ex i|) : EuclideanSpace ℝ (Fin m))‖ := by
          refine norm_le_of_abs_le_nonneg_conv fun i ↦ ?_
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
            using hcomp i
        have hnorm_abs_e : ‖(WithLp.toLp 2 (fun i ↦ |err_res i|) : EuclideanSpace ℝ (Fin m))‖ =
            ‖(WithLp.toLp 2 err_res : EuclideanSpace ℝ (Fin m))‖ :=
          norm_toLp_abs_conv err_res
        have hnorm_abs_f : ‖(WithLp.toLp 2 (fun i ↦ |f_ex i|) : EuclideanSpace ℝ (Fin m))‖ =
            ‖(WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m))‖ :=
          norm_toLp_abs_conv f_ex
        calc ‖Δf_res‖
            ≤ ‖(1 + u_r) • (WithLp.toLp 2 (fun i ↦ |err_res i|) : EuclideanSpace ℝ (Fin m))‖ +
                ‖u_r • (WithLp.toLp 2 (fun i ↦ |f_ex i|) : EuclideanSpace ℝ (Fin m))‖ :=
              hv1.trans (norm_add_le _ _)
          _ = (1 + u_r) * ‖(WithLp.toLp 2 err_res : EuclideanSpace ℝ (Fin m))‖ +
                u_r * ‖(WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m))‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hur]),
                Real.norm_of_nonneg hur, hnorm_abs_e, hnorm_abs_f]
      have herr_le : ‖(WithLp.toLp 2 err_res : EuclideanSpace ℝ (Fin m))‖ ≤
          4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r * (‖A‖ * ‖x k‖ + ‖b‖) := by
        have hraw := FloatingPoint.norm_sub_flResidual_le b.ofLp A (x k).ofLp
          (ρ k).δF (ρ k).ηF (ρ k).ζF hur hn_pos (by linarith only [h2n_ur]) hδf hηf hζf
        have heq : ‖(WithLp.toLp 2 err_res : EuclideanSpace ℝ (Fin m))‖ =
            ‖WithLp.toLp 2 ((b.ofLp - A *ᵥ (x k).ofLp) - r_b_ax)‖ := by
          rw [← norm_neg]; congr 1; apply WithLp.ofLp_injective 2; ext i; simp [err_res]
        rw [heq]
        have hγ2 : FloatingPoint.gammaTilde 2 n u_r ≤ 4 * (n : ℝ) * u_r :=
          (FloatingPoint.gammaTilde_le_two_mul (by norm_num) hur h2n_ur).trans_eq (by ring)
        have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt n * (n : ℝ) := by
          rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num,
            Real.rpow_add (Nat.cast_pos.mpr hn_pos), Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]
        calc ‖WithLp.toLp 2 ((b.ofLp - A *ᵥ (x k).ofLp) - r_b_ax)‖
            ≤ Real.sqrt n * FloatingPoint.gammaTilde 2 n u_r * (‖A‖ * ‖x k‖ + ‖b‖) := hraw
          _ ≤ Real.sqrt n * (4 * (n : ℝ) * u_r) * (‖A‖ * ‖x k‖ + ‖b‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hγ2 (Real.sqrt_nonneg _)) (by positivity)
          _ = 4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r * (‖A‖ * ‖x k‖ + ‖b‖) := by rw [hn32]; ring
      have hb_le : ‖b‖ ≤ ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ :=
        norm_le_opNorm_mul_trueSol_add_trueResidual A b
      have hxk_le : ‖x k‖ ≤ ‖trueSol A b‖ + ‖trueSol A b - x k‖ := by
        have h0 := norm_sub_le (trueSol A b) (trueSol A b - x k)
        rwa [sub_sub_cancel] at h0
      have hAxb_le : ‖A‖ * ‖x k‖ + ‖b‖ ≤
          2 * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
            ‖trueResidual A b - r k‖) := by
        have hmul := (mul_le_mul_of_nonneg_left hxk_le (norm_nonneg A)).trans_eq (mul_add _ _ _)
        linarith only [hb_le, hmul, norm_nonneg (trueResidual A b),
          norm_nonneg (trueResidual A b - r k),
          mul_nonneg (norm_nonneg A) (norm_nonneg (trueSol A b)),
          mul_nonneg (norm_nonneg A) (norm_nonneg (trueSol A b - x k))]
      have hfex_le : ‖(WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m))‖ ≤
          ‖A‖ * ‖trueSol A b - x k‖ + ‖trueResidual A b - r k‖ := by
        have hfex_eq : (WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m)) =
            (trueResidual A b - r k) + A.toEuclideanLin (trueSol A b - x k) := by
          apply WithLp.ofLp_injective 2
          ext i
          simp only [f_ex, trueResidual_def, map_sub, WithLp.ofLp_add,
            WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
          have hAx_x : (A.toEuclideanLin (x k)).ofLp i = (A *ᵥ (x k).ofLp) i := rfl
          have hAx_s : (A.toEuclideanLin (trueSol A b)).ofLp i =
              (A *ᵥ (trueSol A b).ofLp) i := rfl
          rw [hAx_s, hAx_x]
          ring
        rw [hfex_eq]
        exact (norm_add_le _ _).trans (by
          linarith only [norm_toEuclideanLin_le_conv A (trueSol A b - x k)])
      have hfex_le2 : ‖(WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m))‖ ≤
          ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
            ‖trueResidual A b - r k‖ := by
        linarith only [hfex_le,
          mul_nonneg (norm_nonneg A) (norm_nonneg (trueSol A b)),
          norm_nonneg (trueResidual A b)]
      have h1u : (1 + u_r) * (4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r * (‖A‖ * ‖x k‖ + ‖b‖)) ≤
          12 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r *
            (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
              ‖trueResidual A b - r k‖) := by
        have h1 : 1 + u_r ≤ 3 / 2 := by linarith only [hur_half]
        have h2 : (1 + u_r) * (4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r) ≤
            6 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r :=
          (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
        calc (1 + u_r) * (4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r * (‖A‖ * ‖x k‖ + ‖b‖))
            = ((1 + u_r) * (4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r)) * (‖A‖ * ‖x k‖ + ‖b‖) := by ring
          _ ≤ (6 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r) *
                (2 * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
                  ‖trueResidual A b - r k‖)) :=
              mul_le_mul h2 hAxb_le (by positivity) (by positivity)
          _ = 12 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r *
                (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
                  ‖trueResidual A b - r k‖) := by ring
      have h_mr_nn : 0 ≤ (m : ℝ) * Real.sqrt n * u_r *
          (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
            ‖trueResidual A b - r k‖) := by positivity
      calc ‖Δf_res‖
          ≤ (1 + u_r) * ‖(WithLp.toLp 2 err_res : EuclideanSpace ℝ (Fin m))‖ +
              u_r * ‖(WithLp.toLp 2 f_ex : EuclideanSpace ℝ (Fin m))‖ := hnorm_tri
        _ ≤ (1 + u_r) * (4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r * (‖A‖ * ‖x k‖ + ‖b‖)) +
              u_r * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
                ‖trueResidual A b - r k‖) :=
            add_le_add (mul_le_mul_of_nonneg_left herr_le (by linarith only [hur]))
              (mul_le_mul_of_nonneg_left hfex_le2 hur)
        _ ≤ 12 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r *
              (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
                ‖trueResidual A b - r k‖) +
              u_r * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
                ‖trueResidual A b - r k‖) :=
            add_le_add h1u le_rfl
        _ ≤ u_r_eff * (‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ + ‖A‖ * ‖trueSol A b - x k‖ +
              ‖trueResidual A b - r k‖) := by
            dsimp only [u_r_eff]; linarith only [h_mr_nn]
    have hΔg_res' : ‖Δg_res‖ ≤ u_r_eff * ‖A‖ *
        (‖trueResidual A b‖ + ‖trueResidual A b - r k‖) := by
      have hraw := FloatingPoint.norm_transpose_mulVec_sub_flMatVec_le A (r k).ofLp
        (ρ k).δG (ρ k).ηG hur (by linarith only [hm_ur]) hδg hηg
      have hneg : ‖Δg_res‖ =
          ‖WithLp.toLp 2 (Aᵀ *ᵥ (r k).ofLp -
            FloatingPoint.flMatVec Aᵀ (r k).ofLp (ρ k).δG (ρ k).ηG)‖ := by
        congr 1; apply WithLp.ofLp_injective 2; ext j
        change (-(FloatingPoint.flMatVec Aᵀ (r k).ofLp (ρ k).δG (ρ k).ηG j)) -
            (-(Aᵀ *ᵥ (r k).ofLp) j) =
          (Aᵀ *ᵥ (r k).ofLp) j - FloatingPoint.flMatVec Aᵀ (r k).ofLp (ρ k).δG (ρ k).ηG j
        ring
      have htri : FloatingPoint.triGammaConst m u_r ≤ 2 * (m : ℝ) * u_r :=
        FloatingPoint.triGammaConst_le_two_mul hur hm_ur
      have hrk_le : ‖r k‖ ≤ ‖trueResidual A b‖ + ‖trueResidual A b - r k‖ := by
        have h0 := norm_sub_le (trueResidual A b) (trueResidual A b - r k)
        rwa [sub_sub_cancel] at h0
      have hmn_le : Real.sqrt n * FloatingPoint.triGammaConst m u_r ≤
          2 * (m : ℝ) * Real.sqrt n * u_r := by
        calc Real.sqrt n * FloatingPoint.triGammaConst m u_r
            ≤ Real.sqrt n * (2 * (m : ℝ) * u_r) :=
              mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
          _ = 2 * (m : ℝ) * Real.sqrt n * u_r := by ring
      have h_coeff : 2 * (m : ℝ) * Real.sqrt n * u_r ≤ u_r_eff := by
        dsimp only [u_r_eff]
        have hn32_nn : 0 ≤ 12 * (n : ℝ) ^ ((3 : ℝ) / 2) * u_r := by positivity
        linarith only [hn32_nn, hur]
      rw [hneg]
      calc ‖WithLp.toLp 2 (Aᵀ *ᵥ (r k).ofLp -
              FloatingPoint.flMatVec Aᵀ (r k).ofLp (ρ k).δG (ρ k).ηG)‖
          ≤ Real.sqrt n * FloatingPoint.triGammaConst m u_r * ‖A‖ * ‖r k‖ := hraw
        _ ≤ (2 * (m : ℝ) * Real.sqrt n * u_r) * ‖A‖ *
              (‖trueResidual A b‖ + ‖trueResidual A b - r k‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmn_le (norm_nonneg A)) hrk_le
              (norm_nonneg _) (by positivity)
        _ ≤ u_r_eff * ‖A‖ * (‖trueResidual A b‖ + ‖trueResidual A b - r k‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_coeff (norm_nonneg A))
              (by positivity)
    have hu4 : u ≤ 1 / 4 := by
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_ge1
      have h1800 : 1800 * u ≤ 1800 * (m : ℝ) * u := by nlinarith only [hu, hm1]
      linarith only [h1800, hm_u]
    exact augmentedSystem_coupled_x_r_step_twoSided hA b (r k) (r (k + 1)) δr_hat Δf_res f_hat e_r
      (x k) (x (k + 1)) δx_hat Δg_res g_hat e_x hε_nn hu hu4 hur_eff_nn hE₁ hE₂ hβ hεχ_le
      hpert' hf_hat' hg_hat' hΔf_res' hΔg_res' hr_next_eq hx_next_eq her_le hex_le
  exact augmentedSystem_multistep_convergence hA hx hr r x hε_nn hu hur_eff_nn hβ hconv hstep

end ConcreteMultiStepConvergence

end Papers.arxiv_2405_18363
