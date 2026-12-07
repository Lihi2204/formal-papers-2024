module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v2), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11362.DiscreteFrameSlice

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Discrete Boostlet Frames (Theorem 4.1)

This module formalizes Theorem 4.1 and its Parseval specialization and non-vacuity witness from
Section 4.2 and Appendix F of Zea, Laudato, and Andén (`arXiv:2403.11362v2`):

* Theorem 4.1 (`thm_frame`, Eq. 39, Appendix F): if $\hat{\psi}$ is supported inside an open disk
  of diameter $1$ (radius $1/2$) and the discrete Littlewood–Paley sum
  $\sum_{\ell, n \in \mathbb{Z}} (|\hat{\psi}(D_{2^\ell} B_{n\delta}\xi)|^2 +
  |\hat{\psi}^*(D_{2^\ell} B_{n\delta}\xi)|^2)$ lies in $[A, B]$ almost everywhere with
  $0 < A \le B$, then $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}$ forms a frame for
  $L^2(\mathbb{R}^2)$ with frame bounds $A$ and $B$ (`thm_frame`, `thm_frame_isBoostletFrame`,
  `thm_parseval_boostlet_frame`, Eq. 40), accompanied by the unconditional joint non-vacuity witness
  `exists_boostletFrame_witness`.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11362



/-- Theorem 4.1 (Eq. 39, Appendix F): if $\psi \in L^2(\mathbb{R}^2)$ has Fourier transform
supported a.e. inside an open ball of diameter $1$ ($\mathrm{supp}(\hat{\psi}) \subseteq
B(\xi_0, 1/2)$), $\delta \ge 0$, and there exist constants $0 < A \le B$ such that
$A \le \sum_{\ell, n \in \mathbb{Z}} (|\hat{\psi}(D_{2^\ell} B_{n\delta}\xi)|^2 +
|\hat{\psi}^*(D_{2^\ell} B_{n\delta}\xi)|^2) \le B$ for almost every $\xi \in \mathbb{R}^2$,
then $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}_{\ell, n \in \mathbb{Z}, m \in \mathbb{Z}^2}$
forms a frame for $L^2(\mathbb{R}^2)$ with frame bounds $A$ and $B$. -/
theorem thm_frame
    {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    {ξ₀ : SpaceTime}
    (hsupp : ∀ᵐ η : SpaceTime ∂volume,
      η ∉ Metric.ball ξ₀ (1 / 2) → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0)
    {δ A B : ℝ} (hδ : 0 ≤ δ) (hA : 0 < A) (hAB : A ≤ B)
    (hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      A ≤ ∑' p : ℤ × ℤ,
        (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) ≤ B) :
    HasFrameBounds (discreteBoostletSystem ψ δ) A B := by
  have hB_pos : 0 < B := hA.trans_le hAB
  have hψ_top : MemLp (⇑(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))) ⊤ volume := by
    refine memLp_top_of_bound (Lp.memLp (𝓕 ψ : Lp ℂ 2 volume)).aestronglyMeasurable
      (Real.sqrt B) ?_
    filter_upwards [hLP] with ξ ⟨hsumm, _, hleB⟩
    have h00 : matAction (dilationBoostMatrix ((2 : ℝ) ^ (0 : ℤ)) (((0 : ℤ) : ℝ) * δ)) ξ =
        ξ := by
      simp [dilationBoostMatrix_one_zero, matAction_one_mat]
    have hle0 : ‖(𝓕 ψ : Lp ℂ 2 volume) ξ‖ ^ 2 + ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        B := by
      have hterm := hsumm.le_tsum (0, 0) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [h00] at hterm
      exact hterm.trans hleB
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 volume) ξ‖])
  have hflip_top :
      MemLp (⇑(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))) ⊤ volume := by
    refine memLp_top_of_bound
      (Lp.memLp (𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 volume)).aestronglyMeasurable (Real.sqrt B) ?_
    filter_upwards [hLP] with ξ ⟨hsumm, _, hleB⟩
    have h00 : matAction (dilationBoostMatrix ((2 : ℝ) ^ (0 : ℤ)) (((0 : ℤ) : ℝ) * δ)) ξ =
        ξ := by
      simp [dilationBoostMatrix_one_zero, matAction_one_mat]
    have hle0 : ‖(𝓕 ψ : Lp ℂ 2 volume) ξ‖ ^ 2 + ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        B := by
      have hterm := hsumm.le_tsum (0, 0) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [h00] at hterm
      exact hterm.trans hleB
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(𝓕 ψ : Lp ℂ 2 volume) ξ‖])
  have hqmp_swap : QuasiMeasurePreserving swapST (volume : Measure SpaceTime) volume :=
    ⟨swapST.continuous.measurable.aemeasurable, by rw [map_swapST_volume]⟩
  have hsupp_flip : ∀ᵐ η : SpaceTime ∂volume,
      η ∉ Metric.ball (swapST ξ₀) (1 / 2) →
        (𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0 := by
    have hcomp_supp : ∀ᵐ η : SpaceTime ∂volume,
        swapST η ∉ Metric.ball ξ₀ (1 / 2) → (𝓕 ψ : Lp ℂ 2 volume) (swapST η) = 0 :=
      hqmp_swap.tendsto_ae.eventually hsupp
    filter_upwards [coeFn_fourier_farFieldFlipLp ψ, hcomp_supp] with η h1 h2 hη
    rw [h1]
    apply h2
    intro hmem
    apply hη
    rw [Metric.mem_ball] at hmem ⊢
    have hdist : dist (swapST η) ξ₀ = dist η (swapST ξ₀) := by
      have hsq : dist (swapST η) ξ₀ ^ 2 = dist η (swapST ξ₀) ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, norm_sq_spaceTime_eq, norm_sq_spaceTime_eq]
        simp only [PiLp.sub_apply, swapST_apply_zero, swapST_apply_one]
        ring
      nlinarith [dist_nonneg (x := swapST η) (y := ξ₀), dist_nonneg (x := η) (y := swapST ξ₀)]
    rwa [← hdist]
  obtain ⟨ψhat, B₁, hψhat_meas, hB₁_nonneg, hψhat_bdd, _, hψhat_ae⟩ :=
    bounded_measurable_fourier_rep hψ_top hsupp
  obtain ⟨ψhat_flip, B₂, hflip_meas, hB₂_nonneg, hflip_bdd, _, hflip_ae⟩ :=
    bounded_measurable_fourier_rep hflip_top hsupp_flip
  let Bmax : ℝ := max B₁ B₂
  have hBmax_nonneg : 0 ≤ Bmax := le_max_of_le_left hB₁_nonneg
  have hψhat_bdd' : ∀ η : SpaceTime, ‖ψhat η‖ ≤ Bmax := fun η ↦
    (hψhat_bdd η).trans (le_max_left _ _)
  have hflip_bdd' : ∀ η : SpaceTime, ‖ψhat_flip η‖ ≤ Bmax := fun η ↦
    (hflip_bdd η).trans (le_max_right _ _)
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  let fhat : SpaceTime → ℂ := ⇑(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
  have hf2_aem : AEMeasurable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.aemeasurable.norm.pow_const 2
  have hf2_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable).mp
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  have hnorm_fhat : ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 = ‖f‖ ^ 2 := by
    change ∫ ξ : SpaceTime, ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 = ‖f‖ ^ 2
    rw [integral_norm_sq_coeFn_lp (𝓕 f : Lp ℂ 2 volume), Lp.norm_fourier_eq]
  let W : (ℤ × ℤ) → SpaceTime → ℝ := fun p ξ ↦
    ‖ψhat (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
      ‖ψhat_flip (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2
  have hW_meas : ∀ p : ℤ × ℤ, Measurable (W p) := by
    intro p
    have hact_cont : Continuous fun ξ : SpaceTime ↦
        matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ :=
      (dilationBoostCLE ((2 : ℝ) ^ p.1)
        (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1).ne' ((p.2 : ℝ) * δ)).continuous
    exact ((hψhat_meas.comp hact_cont.measurable).norm.pow_const 2).add
      ((hflip_meas.comp hact_cont.measurable).norm.pow_const 2)
  have hW_match_all : ∀ᵐ ξ : SpaceTime ∂volume, ∀ p : ℤ × ℤ,
      W p ξ =
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 := by
    rw [ae_all_iff]
    intro p
    have hqmp_p := qmp_dilationBoostMatrix
      (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1) ((p.2 : ℝ) * δ)
    filter_upwards [hqmp_p.ae_eq_comp hψhat_ae, hqmp_p.ae_eq_comp hflip_ae] with ξ h1 h2
    simp only [Function.comp_apply] at h1 h2
    dsimp only [W]
    rw [h1, h2]
  have hLP_W : ∀ᵐ ξ : SpaceTime ∂volume,
      Summable (fun p : ℤ × ℤ ↦ W p ξ) ∧
        A ≤ (∑' p : ℤ × ℤ, W p ξ) ∧ (∑' p : ℤ × ℤ, W p ξ) ≤ B := by
    filter_upwards [hLP, hW_match_all] with ξ ⟨hsumm, hA', hB'⟩ hmatch
    simp only [hmatch]
    exact ⟨hsumm, hA', hB'⟩
  have hslice_hasSum : ∀ p : ℤ × ℤ,
      HasSum
        (fun m : Fin 2 → ℤ ↦
          ‖inner ℂ (discreteBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2 +
            ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2)
        (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * W p ξ) := by
    intro p
    have h1 := sum_m_sq_inner_discreteBoostletAtomLp_eq hψ_top hsupp f hδ p.1 p.2
    have h2 := sum_m_sq_inner_discreteBoostletAtomLp_eq hflip_top hsupp_flip f hδ p.1 p.2
    have hqmp_p := qmp_dilationBoostMatrix
      (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1) ((p.2 : ℝ) * δ)
    have h1_rw :
        (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 *
          ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) =
        ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 *
          ‖ψhat (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hqmp_p.ae_eq_comp hψhat_ae] with ξ hξ
      simp only [Function.comp_apply] at hξ
      rw [hξ]
    have h2_rw :
        (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 *
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) =
        ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 *
          ‖ψhat_flip (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hqmp_p.ae_eq_comp hflip_ae] with ξ hξ
      simp only [Function.comp_apply] at hξ
      rw [hξ]
    rw [h1_rw] at h1
    rw [h2_rw] at h2
    have hact_cont : Continuous fun ξ : SpaceTime ↦
        matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ :=
      (dilationBoostCLE ((2 : ℝ) ^ p.1)
        (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1).ne' ((p.2 : ℝ) * δ)).continuous
    have hi1 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖ψhat (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)
        volume := by
      refine (hf2_int.const_mul (Bmax ^ 2)).mono'
        ((hf2_aem.mul
          ((hψhat_meas.comp hact_cont.measurable).norm.pow_const 2).aemeasurable
          ).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr <| by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hBmax_nonneg]
          exact hψhat_bdd' _)
        (sq_nonneg _)
    have hi2 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖ψhat_flip (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)
        volume := by
      refine (hf2_int.const_mul (Bmax ^ 2)).mono'
        ((hf2_aem.mul
          ((hflip_meas.comp hact_cont.measurable).norm.pow_const 2).aemeasurable
          ).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr <| by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hBmax_nonneg]
          exact hflip_bdd' _)
        (sq_nonneg _)
    have hcomb : (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖ψhat (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖fhat ξ‖ ^ 2 *
          ‖ψhat_flip (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) =
        fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 * W p ξ := by
      ext ξ
      dsimp only [W]
      ring
    have hsum := h1.add h2
    rw [← integral_add hi1 hi2, hcomb] at hsum
    simp_rw [discreteFarFieldBoostletAtomLp_def]
    exact hsum
  let S_slice : ℤ × ℤ → ℝ := fun p ↦
    ∑' m : Fin 2 → ℤ,
      (‖inner ℂ (discreteBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2 +
        ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ p.1 p.2 m) f‖ ^ 2)
  have hS_slice_eq : ∀ p : ℤ × ℤ, S_slice p = ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * W p ξ :=
    fun p ↦ (hslice_hasSum p).tsum_eq
  have hW_sum_meas : Measurable fun ξ : SpaceTime ↦ ∑' p : ℤ × ℤ, W p ξ :=
    Measurable.tsum hW_meas
  have hW_sum_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) volume := by
    refine (hf2_int.const_mul B).mono'
      (hf2_aem.mul hW_sum_meas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hLP_W] with ξ ⟨_, _, hleB⟩
    have hnonneg_sum : 0 ≤ ∑' p : ℤ × ℤ, W p ξ := tsum_nonneg fun p ↦ by dsimp only [W]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnonneg_sum), mul_comm]
    exact mul_le_mul_of_nonneg_right hleB (sq_nonneg _)
  have hS_enn_eq : (∑' p : ℤ × ℤ, ENNReal.ofReal (S_slice p)) =
      ENNReal.ofReal (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) := by
    have hstep : ∀ p : ℤ × ℤ, ENNReal.ofReal (S_slice p) =
        ∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖fhat ξ‖ ^ 2 * W p ξ) := by
      intro p
      rw [hS_slice_eq p,
        ofReal_integral_eq_lintegral_ofReal
          (by
            refine (hf2_int.const_mul (2 * Bmax ^ 2)).mono'
              (hf2_aem.mul (hW_meas p).aemeasurable).aestronglyMeasurable
              (Eventually.of_forall fun ξ ↦ ?_)
            have hW_nonneg : 0 ≤ W p ξ := by dsimp only [W]; positivity
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hW_nonneg), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            dsimp only [W]
            have h1' :
                ‖ψhat (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 ≤
                  Bmax ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hBmax_nonneg]
                exact hψhat_bdd' _)
            have h2' :
                ‖ψhat_flip
                    (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 ≤
                  Bmax ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hBmax_nonneg]
                exact hflip_bdd' _)
            linarith)
          (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (by dsimp only [W]; positivity))]
    simp_rw [hstep]
    have hterm_aem : ∀ p : ℤ × ℤ,
        AEMeasurable (fun ξ : SpaceTime ↦ ENNReal.ofReal (‖fhat ξ‖ ^ 2 * W p ξ)) volume :=
      fun p ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hf2_aem.mul (hW_meas p).aemeasurable)
    have hrhs_ofReal :
        ENNReal.ofReal (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) =
          ∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ) :=
      ofReal_integral_eq_lintegral_ofReal hW_sum_int
        (Eventually.of_forall fun ξ ↦
          mul_nonneg (sq_nonneg _) (tsum_nonneg fun p ↦ by dsimp only [W]; positivity))
    rw [← lintegral_tsum hterm_aem, hrhs_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [hLP_W] with ξ ⟨hsumm_W, _, _⟩
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hsumm_W]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.tsum_mul_left
  have hS_nonneg : ∀ p : ℤ × ℤ, 0 ≤ S_slice p :=
    fun _ ↦ tsum_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS_summable : Summable S_slice := by
    have hs1 := ENNReal.summable_toReal (f := fun p : ℤ × ℤ ↦ ENNReal.ofReal (S_slice p))
      (by rw [hS_enn_eq]; exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (hS_nonneg _)] using hs1
  have hS_tsum : (∑' p : ℤ × ℤ, S_slice p) =
      ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * ∑' p : ℤ × ℤ, W p ξ := by
    have h1 := hS_enn_eq
    rw [← ENNReal.ofReal_tsum_of_nonneg hS_nonneg hS_summable] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg hS_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun ξ ↦
        mul_nonneg (sq_nonneg _) (tsum_nonneg fun p ↦ by dsimp only [W]; positivity))] at h2
    exact h2
  let e_grid' : (ℤ × ℤ ⊕ ℤ × ℤ) × (Fin 2 → ℤ) ≃ BoostletGridIdx :=
    ((Equiv.boolProdEquivSum (ℤ × ℤ)).symm.prodCongr (Equiv.refl (Fin 2 → ℤ))).trans
      ((Equiv.prodAssoc Bool (ℤ × ℤ) (Fin 2 → ℤ)).trans
        ((Equiv.refl Bool).prodCongr (Equiv.prodAssoc ℤ ℤ (Fin 2 → ℤ))))
  have hfull_hasSum : HasSum
      (fun γ : BoostletGridIdx ↦ ‖frameAnalysis (discreteBoostletSystem ψ δ) f γ‖ ^ 2)
      (∑' p : ℤ × ℤ, S_slice p) := by
    rw [← e_grid'.hasSum_iff]
    let f_slice : (ℤ × ℤ) → ℝ := fun p ↦ ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * W p ξ
    let g_sigma : (Σ _ : ℤ × ℤ, Fin 2 → ℤ) → ℝ := fun q ↦
      ‖inner ℂ (discreteBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2 +
        ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2
    have hS_int_hasSum : HasSum f_slice (∑' p : ℤ × ℤ, S_slice p) :=
      hS_summable.hasSum.congr_fun fun p ↦ (hS_slice_eq p).symm
    have hsig_summable : Summable g_sigma :=
      (summable_sigma_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
        ⟨fun p ↦ (hslice_hasSum p).summable,
          hS_int_hasSum.summable.congr fun p ↦ (hslice_hasSum p).tsum_eq.symm⟩
    have hsig : HasSum g_sigma (∑' p : ℤ × ℤ, S_slice p) := by
      convert hsig_summable.hasSum using 1
      rw [hsig_summable.tsum_sigma]
    have hpair_hasSum : HasSum
        (fun q : (ℤ × ℤ) × (Fin 2 → ℤ) ↦
          ‖inner ℂ (discreteBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2 +
            ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2)
        (∑' p : ℤ × ℤ, S_slice p) :=
      (Equiv.sigmaEquivProd (ℤ × ℤ) (Fin 2 → ℤ)).hasSum_iff.mp hsig
    let f1 : (ℤ × ℤ) × (Fin 2 → ℤ) → ℝ := fun q ↦
      ‖inner ℂ (discreteBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2
    let f2 : (ℤ × ℤ) × (Fin 2 → ℤ) → ℝ := fun q ↦
      ‖inner ℂ (discreteFarFieldBoostletAtomLp ψ δ q.1.1 q.1.2 q.2) f‖ ^ 2
    have h1' : Summable f1 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun q ↦ le_add_of_nonneg_right (sq_nonneg _)) hpair_hasSum.summable
    have h2' : Summable f2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun q ↦ le_add_of_nonneg_left (sq_nonneg _)) hpair_hasSum.summable
    have h1_ext : HasSum
        (Sum.elim f1 (fun _ : (ℤ × ℤ) × (Fin 2 → ℤ) ↦ (0 : ℝ))) (∑' q, f1 q) :=
      (Sum.inl_injective.hasSum_iff (f := Sum.elim f1 (fun _ ↦ (0 : ℝ)))
        (by rintro (_ | y) hy <;> [simp at hy; rfl])).mp h1'.hasSum
    have h2_ext : HasSum
        (Sum.elim (fun _ : (ℤ × ℤ) × (Fin 2 → ℤ) ↦ (0 : ℝ)) f2) (∑' q, f2 q) :=
      (Sum.inr_injective.hasSum_iff (f := Sum.elim (fun _ ↦ (0 : ℝ)) f2)
        (by rintro (y | _) hy <;> [rfl; simp at hy])).mp h2'.hasSum
    have hsum_lr' : HasSum (Sum.elim f1 f2) (∑' p : ℤ × ℤ, S_slice p) := by
      have hadd : HasSum (Sum.elim f1 f2) ((∑' q, f1 q) + ∑' q, f2 q) := by
        convert h1_ext.add h2_ext using 1
        funext x
        rcases x with q | q <;> simp
      rwa [← h1'.tsum_add h2', hpair_hasSum.tsum_eq] at hadd
    have hsum_equiv :=
      (Equiv.sumProdDistrib (ℤ × ℤ) (ℤ × ℤ) (Fin 2 → ℤ)).hasSum_iff.mpr hsum_lr'
    refine hsum_equiv.congr_fun fun x ↦ ?_
    rcases x with ⟨⟨ℓ, n⟩ | ⟨ℓ, n⟩, m⟩
    · simp [e_grid', f1, frameAnalysis_def, discreteBoostletSystem_false]
    · simp [e_grid', f2, frameAnalysis_def, discreteBoostletSystem_true]
  refine ⟨hfull_hasSum.summable, ?_, ?_⟩
  · rw [hfull_hasSum.tsum_eq, hS_tsum, ← hnorm_fhat, ← integral_const_mul]
    refine integral_mono_ae (hf2_int.const_mul A) hW_sum_int ?_
    filter_upwards [hLP_W] with ξ ⟨_, hgeA, _⟩
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left hgeA (sq_nonneg _)
  · rw [hfull_hasSum.tsum_eq, hS_tsum, ← hnorm_fhat, ← integral_const_mul]
    refine integral_mono_ae hW_sum_int (hf2_int.const_mul B) ?_
    filter_upwards [hLP_W] with ξ ⟨_, _, hleB⟩
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hleB (sq_nonneg _)

/-- Corollary of Theorem 4.1: under the diameter-1 Fourier support condition and Littlewood–Paley
bounds $0 < A \le B$, the mother boostlet $\psi \in L^2(\mathbb{R}^2)$ generates a discrete
boostlet frame (`IsBoostletFrame`). -/
theorem thm_frame_isBoostletFrame
    {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    {ξ₀ : SpaceTime}
    (hsupp : ∀ᵐ η : SpaceTime ∂volume,
      η ∉ Metric.ball ξ₀ (1 / 2) → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0)
    {δ A B : ℝ} (hδ : 0 ≤ δ) (hA : 0 < A) (hAB : A ≤ B)
    (hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      A ≤ ∑' p : ℤ × ℤ,
        (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) ≤ B) :
    IsBoostletFrame ψ δ :=
  ⟨A, B, thm_frame hsupp hδ hA hAB hLP⟩

/-- Parseval frame specialization of Theorem 4.1 (Eq. 40): when $A = B = 1$ almost everywhere,
the discrete boostlet system $\{\psi_{\ell, n, m}, \psi^*_{\ell, n, m}\}$ is a Parseval frame for
$L^2(\mathbb{R}^2)$. -/
theorem thm_parseval_boostlet_frame
    {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    {ξ₀ : SpaceTime}
    (hsupp : ∀ᵐ η : SpaceTime ∂volume,
      η ∉ Metric.ball ξ₀ (1 / 2) → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
        ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) = 1) :
    IsParsevalBoostletFrame ψ δ := by
  refine thm_frame hsupp hδ zero_lt_one le_rfl ?_
  filter_upwards [hLP] with ξ ⟨hsumm, heq⟩
  exact ⟨hsumm, le_of_eq heq.symm, le_of_eq heq⟩

private def frameWitnessWin : Set SpaceTime :=
  {η : SpaceTime | η ∈ nearFieldCone ∧ (1 / 16 : ℝ) ≤ coneScale η ∧
    coneScale η ≤ 1 / 8 ∧ |coneBoost η| ≤ 1 / 2}

private lemma measurableSet_frameWitnessWin : MeasurableSet frameWitnessWin := by
  have hnear_meas : MeasurableSet nearFieldCone := by
    rw [nearFieldCone_def]
    exact measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.norm
  have hconeScale_meas : Measurable coneScale := by
    rw [show coneScale = fun ξ : SpaceTime ↦ Real.sqrt ((ξ 0) ^ 2 - (ξ 1) ^ 2) from rfl]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2)).sqrt
  have hconeBoost_meas : Measurable coneBoost := by
    rw [show coneBoost = fun ξ : SpaceTime ↦
        Real.log (Real.sqrt ((1 + ξ 1 / ξ 0) / (1 - ξ 1 / ξ 0))) from rfl]
    have hq : Measurable (fun ξ : SpaceTime ↦ ξ 1 / ξ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.div
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
    exact Real.measurable_log.comp
      (((measurable_const.add hq).div (measurable_const.sub hq)).sqrt)
  exact hnear_meas.inter ((measurableSet_le measurable_const hconeScale_meas).inter
    ((measurableSet_le hconeScale_meas measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hconeBoost_meas) measurable_const)))

private lemma frameWitnessWin_subset_ball :
    frameWitnessWin ⊆ Metric.ball (0 : SpaceTime) (1 / 2) := by
  rintro η ⟨hnear, _, hs_le, hb⟩
  rw [nearFieldCone_def, mem_ofPred_eq] at hnear
  have h0_pos : 0 < |η 0| := (abs_nonneg _).trans_lt hnear
  have h0_ne : η 0 ≠ 0 := abs_pos.mp h0_pos
  let r : ℝ := η 1 / η 0
  have hr_abs : |r| < 1 := by
    dsimp only [r]; rw [abs_div]; exact (div_lt_one h0_pos).mpr hnear
  have hr_mem : r ∈ Ioo (-1) 1 := abs_lt.mp hr_abs
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by norm_num, Real.exp_neg]
    calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  have hcosh : Real.cosh (coneBoost η) ≤ 2 := by
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    rw [Real.cosh_eq]
    have he1 : Real.exp (coneBoost η) ≤ 2 := (Real.exp_le_exp.mpr hbu).trans hexp_half
    have he2 : Real.exp (-coneBoost η) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
    linarith
  have hr_sq : 1 / 4 ≤ 1 - r ^ 2 := by
    have hpos_r2 : 0 < 1 - r ^ 2 := by nlinarith [sq_abs r, hr_abs, abs_nonneg r]
    have hpos_s : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos_r2
    have h1 : 1 / Real.sqrt (1 - r ^ 2) ≤ 2 := by
      rw [← Real.cosh_artanh hr_mem]; exact hcosh
    rw [div_le_iff₀ hpos_s] at h1
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - r ^ 2) := by linarith
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ Real.sqrt (1 - r ^ 2) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - r ^ 2)]
      _ = 1 - r ^ 2 := Real.sq_sqrt hpos_r2.le
  have h0_sq : (η 0) ^ 2 ≤ 1 / 16 := by
    have hsc_sq : (coneScale η) ^ 2 = (η 0) ^ 2 * (1 - r ^ 2) := by
      rw [show coneScale η = Real.sqrt ((η 0) ^ 2 - (η 1) ^ 2) from rfl,
        Real.sq_sqrt (sub_nonneg.mpr (sq_lt_sq.mpr hnear).le)]
      dsimp only [r]; field_simp [h0_ne]
    have hsc_le : (coneScale η) ^ 2 ≤ 1 / 64 := by
      nlinarith [Real.sqrt_nonneg ((η 0) ^ 2 - (η 1) ^ 2), hs_le]
    nlinarith [sq_nonneg (η 0)]
  have h1_sq : (η 1) ^ 2 ≤ 1 / 16 := by
    have : (η 1) ^ 2 ≤ (η 0) ^ 2 := (sq_lt_sq.mpr hnear).le
    linarith
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm_sq : ‖η‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [norm_sq_spaceTime_eq]; linarith
  nlinarith [norm_nonneg η]

private lemma ball_subset_frameWitnessWin :
    Metric.ball (mkST (1 / 10) 0) (1 / 100) ⊆ frameWitnessWin := by
  intro η hη
  rw [Metric.mem_ball, dist_eq_norm] at hη
  have h0_bd : |η 0 - 1 / 10| < 1 / 100 := by
    have hle : ‖(η - mkST (1 / 10) 0) 0‖ ≤ ‖η - mkST (1 / 10) 0‖ := PiLp.norm_apply_le _ 0
    simpa [mkST_zero] using hle.trans_lt hη
  have h1_bd : |η 1| < 1 / 100 := by
    have hle : ‖(η - mkST (1 / 10) 0) 1‖ ≤ ‖η - mkST (1 / 10) 0‖ := PiLp.norm_apply_le _ 1
    simpa [mkST_one] using hle.trans_lt hη
  obtain ⟨h0_gt, h0_lt⟩ := abs_lt.mp h0_bd
  obtain ⟨h1_gt, h1_lt⟩ := abs_lt.mp h1_bd
  have hnear : η ∈ nearFieldCone := by
    rw [nearFieldCone_def, mem_ofPred_eq, abs_of_pos (show 0 < η 0 by linarith), abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hsc_ge : (1 / 16 : ℝ) ≤ coneScale η := by
    rw [show coneScale η = Real.sqrt ((η 0) ^ 2 - (η 1) ^ 2) from rfl]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hsc_le : coneScale η ≤ 1 / 8 := by
    rw [show coneScale η = Real.sqrt ((η 0) ^ 2 - (η 1) ^ 2) from rfl,
      Real.sqrt_le_left (by norm_num)]; nlinarith
  have hboost_le : |coneBoost η| ≤ 1 / 2 := by
    let r : ℝ := η 1 / η 0
    have h0_pos : 0 < η 0 := by linarith
    have hr_gt : -(1 / 9 : ℝ) < r := by rw [lt_div_iff₀ h0_pos]; linarith
    have hr_lt : r < 1 / 9 := by rw [div_lt_iff₀ h0_pos]; linarith
    have hr_mem : r ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
    have hexp_ge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hq_le : (1 + r) / (1 - r) ≤ 5 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hq_ge : (4 / 5 : ℝ) ≤ (1 + r) / (1 - r) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hexp_b : Real.exp (coneBoost η) = Real.sqrt ((1 + r) / (1 - r)) :=
      Real.exp_artanh hr_mem
    have hup : coneBoost η ≤ 1 / 2 := by
      rw [← Real.exp_le_exp, hexp_b, Real.sqrt_le_left (Real.exp_pos _).le]
      exact hq_le.trans (by nlinarith [hexp_ge])
    have hlo : -(1 / 2 : ℝ) ≤ coneBoost η := by
      rw [← Real.exp_le_exp, Real.exp_neg, hexp_b]
      refine Real.le_sqrt_of_sq_le ?_
      have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ 2 / 3 := by
        calc (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
          _ = 2 / 3 := by norm_num
      calc ((Real.exp (1 / 2 : ℝ))⁻¹) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
            nlinarith [inv_nonneg.mpr (Real.exp_pos (1 / 2 : ℝ)).le]
        _ ≤ 4 / 5 := by norm_num
        _ ≤ (1 + r) / (1 - r) := hq_ge
    exact abs_le.mpr ⟨hlo, hup⟩
  exact ⟨hnear, hsc_ge, hsc_le, hboost_le⟩

/-- Joint non-vacuity witness for `thm_frame` and `thm_frame_isBoostletFrame`: there exist a
nonzero mother boostlet $\psi \in L^2(\mathbb{R}^2)$, center $\xi_0 = 0$, boost step
$\delta = 1/2 > 0$, and frame bounds $0 < A \le B$ simultaneously satisfying the diameter-1
Fourier support hypothesis, the discrete Littlewood–Paley bounds a.e., `HasFrameBounds`, and
`IsBoostletFrame`. -/
theorem exists_boostletFrame_witness :
    ∃ (ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (ξ₀ : SpaceTime) (δ A B : ℝ),
      ψ ≠ 0 ∧ 0 < δ ∧ 0 < A ∧ A ≤ B ∧
      (∀ᵐ η : SpaceTime ∂volume,
        η ∉ Metric.ball ξ₀ (1 / 2) → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0) ∧
      (∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
        Summable (fun p : ℤ × ℤ ↦
          ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
        A ≤ ∑' p : ℤ × ℤ,
          (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
            ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2) ∧
        (∑' p : ℤ × ℤ,
          (‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2 +
            ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * δ)) ξ)‖ ^ 2)) ≤ B) ∧
      HasFrameBounds (discreteBoostletSystem ψ δ) A B ∧
      IsBoostletFrame ψ δ := by
  have hS_win_meas := measurableSet_frameWitnessWin
  have hS_sub_ball := frameWitnessWin_subset_ball
  have hball_sub_S := ball_subset_frameWitnessWin
  have hvol_lt : volume frameWitnessWin < ⊤ :=
    (measure_mono hS_sub_ball).trans_lt measure_ball_lt_top
  have hvol_pos : 0 < volume frameWitnessWin :=
    (Metric.measure_ball_pos volume (mkST (1 / 10) 0) (by norm_num)).trans_le
      (measure_mono hball_sub_S)
  let ψhat_win : SpaceTime → ℂ := frameWitnessWin.indicator (fun _ ↦ (1 : ℂ))
  have hψhat_win_meas : Measurable ψhat_win := measurable_const.indicator hS_win_meas
  have hmem : MemLp ψhat_win 2 volume := by
    have hsq_eq : (fun η : SpaceTime ↦ ‖ψhat_win η‖ ^ 2) =
        frameWitnessWin.indicator (fun _ ↦ (1 : ℝ)) := by
      ext η; by_cases h : η ∈ frameWitnessWin <;> simp [ψhat_win, h]
    have hint_sq : Integrable (fun η : SpaceTime ↦ ‖ψhat_win η‖ ^ 2) volume := by
      rw [hsq_eq]
      exact (integrableOn_const (hs := hvol_lt.ne)).integrable_indicator hS_win_meas
    exact (memLp_two_iff_integrable_sq_norm hψhat_win_meas.aestronglyMeasurable).mpr hint_sq
  let ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime) :=
    (Lp.fourierTransformₗᵢ SpaceTime ℂ).symm (hmem.toLp ψhat_win)
  have hψ0_fourier : (𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime)) = hmem.toLp ψhat_win :=
    (Lp.fourierTransformₗᵢ SpaceTime ℂ).apply_symm_apply _
  have hψ0_ae : ⇑(𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume] ψhat_win := by
    rw [hψ0_fourier]; exact hmem.coeFn_toLp
  have hψ0_ne : ψ₀ ≠ 0 := by
    intro h0
    have hzero : ⇑(𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume] 0 := by
      have hfz : (𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime)) = 0 := by
        rw [h0]; exact map_zero (Lp.fourierTransformₗᵢ SpaceTime ℂ)
      rw [hfz]; exact Lp.coeFn_zero ℂ 2 volume
    have hzero_win : ∀ᵐ η : SpaceTime ∂volume, η ∉ frameWitnessWin := by
      filter_upwards [hψ0_ae, hzero] with η h1 h2 hmem
      simp only [ψhat_win, indicator_of_mem hmem] at h1
      exact one_ne_zero (h1.symm.trans h2)
    exact hvol_pos.ne' (by simpa [ae_iff] using hzero_win)
  have hsupp : ∀ᵐ η : SpaceTime ∂volume,
      η ∉ Metric.ball (0 : SpaceTime) (1 / 2) →
        (𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0 := by
    filter_upwards [hψ0_ae] with η h1 hη
    rw [h1]
    exact indicator_of_notMem (fun hmem ↦ hη (hS_sub_ball hmem)) _
  have hqmp_swap : QuasiMeasurePreserving swapST (volume : Measure SpaceTime) volume :=
    ⟨swapST.continuous.measurable.aemeasurable, by rw [map_swapST_volume]⟩
  have hflip_ae :
      ⇑(𝓕 (farFieldFlipLp ψ₀) : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume]
        fun η : SpaceTime ↦ ψhat_win (swapST η) := by
    filter_upwards [coeFn_fourier_farFieldFlipLp ψ₀, hqmp_swap.ae_eq_comp hψ0_ae] with η h1 h2
    exact h1.trans h2
  have h_ae_all : ∀ᵐ ξ : SpaceTime ∂volume,
      (ξ ∈ nearFieldCone ∪ farFieldCone) ∧
      ∀ p : ℤ × ℤ,
        (𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ) =
          ψhat_win
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ) ∧
        (𝓕 (farFieldFlipLp ψ₀) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ) =
          ψhat_win (swapST
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)) := by
    refine ae_mem_nearFieldCone_union_farFieldCone.and (ae_all_iff.mpr fun p ↦ ?_)
    have hqmp_p :=
      qmp_dilationBoostMatrix (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))
    exact (hqmp_p.ae_eq_comp hψ0_ae).and (hqmp_p.ae_eq_comp hflip_ae)
  have hLP : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      Summable (fun p : ℤ × ℤ ↦
        ‖(𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2 +
        ‖(𝓕 (farFieldFlipLp ψ₀) : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2) ∧
      (1 : ℝ) ≤ ∑' p : ℤ × ℤ,
        (‖(𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ₀) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2) ∧
      (∑' p : ℤ × ℤ,
        (‖(𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ₀) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2)) ≤
        (6 : ℝ) := by
    filter_upwards [h_ae_all] with ξ ⟨hξ_cone, hξ_ae⟩
    classical
    let ζ : SpaceTime := if ξ ∈ nearFieldCone then ξ else swapST ξ
    have hζ_near : ζ ∈ nearFieldCone := by
      dsimp only [ζ]
      split_ifs with hn
      · exact hn
      · exact swapST_mem_nearFieldCone_iff.mpr (hξ_cone.resolve_left hn)
    let w_ind : SpaceTime → ℝ := frameWitnessWin.indicator (fun _ ↦ (1 : ℝ))
    let g : ℤ × ℤ → ℝ := fun p ↦
      w_ind (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ζ)
    have hind_norm_sq : ∀ y : SpaceTime, ‖ψhat_win y‖ ^ 2 = w_ind y := by
      intro y
      by_cases hy : y ∈ frameWitnessWin <;> simp [ψhat_win, w_ind, hy]
    have hterm_eq : ∀ p : ℤ × ℤ,
        ‖(𝓕 ψ₀ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2 +
          ‖(𝓕 (farFieldFlipLp ψ₀) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))) ξ)‖ ^ 2 =
          g p := by
      intro p
      let M_p := dilationBoostMatrix ((2 : ℝ) ^ p.1) ((p.2 : ℝ) * (1 / 2 : ℝ))
      obtain ⟨h1, h2⟩ := hξ_ae p
      rw [h1, h2]
      have hcomm : swapST (matAction M_p ξ) = matAction M_p (swapST ξ) := by
        apply spaceTime_ext <;>
          simp [M_p, matAction_def, dilationBoostMatrix_def, swapST_apply_zero,
            swapST_apply_one] <;> ring
      have hdisj : ∀ η : SpaceTime, η ∈ nearFieldCone → swapST η ∉ frameWitnessWin := by
        intro η hη hmem
        have hfar := swapST_mem_farFieldCone_iff.mpr hη
        have hmn := hmem.1
        rw [nearFieldCone_def, mem_ofPred_eq] at hmn
        rw [farFieldCone_def, mem_ofPred_eq] at hfar
        linarith
      by_cases hn : ξ ∈ nearFieldCone
      · simp only [g, ζ, hn, ↓reduceIte]
        have hact : matAction M_p ξ ∈ nearFieldCone :=
          dilationBoost_mem_nearFieldCone (zpow_ne_zero _ (by norm_num)) _ hn
        rw [show ψhat_win (swapST (matAction M_p ξ)) = 0 from indicator_of_notMem (hdisj _ hact) _]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact hind_norm_sq (matAction M_p ξ)
      · simp only [g, ζ, hn, ↓reduceIte]
        have hswap_near : swapST ξ ∈ nearFieldCone :=
          swapST_mem_nearFieldCone_iff.mpr (hξ_cone.resolve_left hn)
        have hact_swap : matAction M_p (swapST ξ) ∈ nearFieldCone :=
          dilationBoost_mem_nearFieldCone (zpow_ne_zero _ (by norm_num)) _ hswap_near
        have hnot : matAction M_p ξ ∉ frameWitnessWin := by
          intro hmem
          have hmn := hmem.1
          rw [nearFieldCone_def, mem_ofPred_eq] at hmn hact_swap
          rw [← hcomm, swapST_apply_zero, swapST_apply_one] at hact_swap
          linarith
        rw [show ψhat_win (matAction M_p ξ) = 0 from indicator_of_notMem hnot _, hcomm]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact hind_norm_sq (matAction M_p (swapST ξ))
    simp_rw [hterm_eq]
    have ha₀ : 0 < coneScale ζ := by
      have hzn := hζ_near
      rw [nearFieldCone_def, mem_ofPred_eq] at hzn
      rw [show coneScale ζ = Real.sqrt ((ζ 0) ^ 2 - (ζ 1) ^ 2) from rfl]
      exact Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr hzn))
    have hcb_near : ∀ {a : ℝ} (ha : 0 < a) (θ : ℝ) {v : SpaceTime},
        v ∈ nearFieldCone →
          coneBoost (matAction (dilationBoostMatrix a θ) v) = coneBoost v - θ := by
      intro a ha θ v hv
      rcases lt_trichotomy (v 0) 0 with hneg | hz | hpos
      · have hneg_v : -v ∈ posNearFieldCone := by
          rw [nearFieldCone_def, mem_ofPred_eq] at hv
          exact ⟨by simpa using hneg, by simpa [abs_of_neg hneg] using hv⟩
        have hcb1 : coneBoost (-v) = coneBoost v := by
          rw [coneBoost_def, coneBoost_def]
          simp only [PiLp.neg_apply, neg_div_neg_eq]
        have hlin : matAction (dilationBoostMatrix a θ) (-v) =
            -(matAction (dilationBoostMatrix a θ) v) := by
          apply spaceTime_ext <;> simp [matAction_def] <;> ring
        have hcb2 : coneBoost (matAction (dilationBoostMatrix a θ) (-v)) =
            coneBoost (matAction (dilationBoostMatrix a θ) v) := by
          rw [hlin, coneBoost_def, coneBoost_def]
          simp only [PiLp.neg_apply, neg_div_neg_eq]
        rw [← hcb2, coneBoost_dilationBoost ha θ hneg_v, hcb1]
      · rw [nearFieldCone_def, mem_ofPred_eq, hz, abs_zero] at hv
        linarith [abs_nonneg (v 1)]
      · exact coneBoost_dilationBoost ha θ
          ⟨hpos, by rwa [nearFieldCone_def, mem_ofPred_eq, abs_of_pos hpos] at hv⟩
    let ℓ₀ : ℤ := ⌊Real.log (1 / (8 * coneScale ζ)) / Real.log 2⌋
    let n₀ : ℤ := ⌊2 * coneBoost ζ⌋
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2l0_le : (2 : ℝ) ^ ℓ₀ * coneScale ζ ≤ 1 / 8 := by
      have hfl : (ℓ₀ : ℝ) ≤ Real.log (1 / (8 * coneScale ζ)) / Real.log 2 := Int.floor_le _
      have hmul : (ℓ₀ : ℝ) * Real.log 2 ≤ Real.log (1 / (8 * coneScale ζ)) :=
        (le_div_iff₀ hlog2_pos).mp hfl
      have hexp : (2 : ℝ) ^ ℓ₀ ≤ 1 / (8 * coneScale ζ) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        exact (Real.exp_le_exp.mpr hmul).trans_eq
          (Real.exp_log (div_pos one_pos (by positivity)))
      rw [le_div_iff₀ (by positivity)] at hexp
      linarith
    have h2l0_gt : 1 / 16 < (2 : ℝ) ^ ℓ₀ * coneScale ζ := by
      have hfl : Real.log (1 / (8 * coneScale ζ)) / Real.log 2 - 1 < (ℓ₀ : ℝ) :=
        Int.sub_one_lt_floor _
      have hmul : Real.log (1 / (16 * coneScale ζ)) < (ℓ₀ : ℝ) * Real.log 2 := by
        have h1 : Real.log (1 / (8 * coneScale ζ)) - Real.log 2 < (ℓ₀ : ℝ) * Real.log 2 := by
          have := mul_lt_mul_of_pos_right hfl hlog2_pos
          rwa [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at this
        rwa [← Real.log_div (div_pos one_pos (by positivity)).ne' (by norm_num),
          div_div, show 8 * coneScale ζ * 2 = 16 * coneScale ζ by ring] at h1
      have hexp : 1 / (16 * coneScale ζ) < (2 : ℝ) ^ ℓ₀ := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (Real.exp_log (div_pos one_pos (by positivity))).symm.trans_lt
          (Real.exp_lt_exp.mpr <| by rw [mul_comm (Real.log 2)]; exact hmul)
      rw [div_lt_iff₀ (by positivity)] at hexp
      linarith
    have hn0_lo : 2 * coneBoost ζ - 1 < (n₀ : ℝ) := Int.sub_one_lt_floor _
    have hn0_hi : (n₀ : ℝ) ≤ 2 * coneBoost ζ := Int.floor_le _
    have hp0_mem :
        matAction (dilationBoostMatrix ((2 : ℝ) ^ ℓ₀) ((n₀ : ℝ) * (1 / 2 : ℝ))) ζ ∈
          frameWitnessWin := by
      refine ⟨dilationBoost_mem_nearFieldCone (zpow_ne_zero _ (by norm_num)) _ hζ_near, ?_, ?_, ?_⟩
      · rw [coneScale_dilationBoost (zpow_pos (by norm_num) ℓ₀) _ ζ]; exact h2l0_gt.le
      · rw [coneScale_dilationBoost (zpow_pos (by norm_num) ℓ₀) _ ζ]; exact h2l0_le
      · rw [hcb_near (zpow_pos (by norm_num) ℓ₀) _ hζ_near]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    let F : Finset (ℤ × ℤ) := Finset.Icc (ℓ₀ - 1) ℓ₀ ×ˢ Finset.Icc (n₀ - 1) (n₀ + 1)
    have hp0_F : (ℓ₀, n₀) ∈ F := by
      simp only [F, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by omega, le_rfl⟩, ⟨by omega, by omega⟩⟩
    have hsupp_F : ∀ p : ℤ × ℤ, p ∉ F → g p = 0 := by
      intro p hpF
      refine indicator_of_notMem (fun hm ↦ hpF ?_) _
      have hsc_lo : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ p.1 * coneScale ζ := by
        simpa [coneScale_dilationBoost (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1)] using hm.2.1
      have hsc_hi : (2 : ℝ) ^ p.1 * coneScale ζ ≤ 1 / 8 := by
        simpa [coneScale_dilationBoost (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1)] using hm.2.2.1
      have hbo : |coneBoost ζ - (p.2 : ℝ) * (1 / 2 : ℝ)| ≤ 1 / 2 := by
        simpa [hcb_near (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1) _ hζ_near] using hm.2.2.2
      have hpow_hi : (2 : ℝ) ^ p.1 < (2 : ℝ) ^ (ℓ₀ + 1) := by
        have h21 : (2 : ℝ) ^ (ℓ₀ + 1) * coneScale ζ = 2 * ((2 : ℝ) ^ ℓ₀ * coneScale ζ) := by
          rw [zpow_add₀ (by norm_num), zpow_one]; ring
        have hmul : (2 : ℝ) ^ p.1 * coneScale ζ < (2 : ℝ) ^ (ℓ₀ + 1) * coneScale ζ := by linarith
        exact (mul_lt_mul_iff_left₀ ha₀).mp hmul
      have hpow_lo : (2 : ℝ) ^ (ℓ₀ - 1) ≤ (2 : ℝ) ^ p.1 := by
        have h2m : (2 : ℝ) ^ (ℓ₀ - 1) * coneScale ζ = ((2 : ℝ) ^ ℓ₀ * coneScale ζ) / 2 := by
          rw [zpow_sub₀ (by norm_num), zpow_one]; ring
        have hmul : (2 : ℝ) ^ (ℓ₀ - 1) * coneScale ζ ≤ (2 : ℝ) ^ p.1 * coneScale ζ := by linarith
        exact (mul_le_mul_iff_left₀ ha₀).mp hmul
      have hp1_lt : p.1 < ℓ₀ + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_hi
      have hp1_ge : ℓ₀ - 1 ≤ p.1 :=
        (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lo
      obtain ⟨hbl, hbu⟩ := abs_le.mp hbo
      have hp2_ge : n₀ - 1 ≤ p.2 := by
        have hcast : ((n₀ - 1 : ℤ) : ℝ) ≤ (p.2 : ℝ) := by push_cast; linarith
        exact Int.cast_le.mp hcast
      have hp2_lt : p.2 < n₀ + 2 := by
        have hcast : (p.2 : ℝ) < ((n₀ + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp hcast
      simp only [F, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp1_ge, by omega⟩, ⟨hp2_ge, by omega⟩⟩
    have hsumm : Summable g := summable_of_ne_finset_zero hsupp_F
    have htsum_F : (∑' p : ℤ × ℤ, g p) = ∑ p ∈ F, g p := tsum_eq_sum hsupp_F
    refine ⟨hsumm, ?_, ?_⟩
    · rw [htsum_F]
      have h1_eq : (1 : ℝ) = g (ℓ₀, n₀) := (indicator_of_mem hp0_mem (fun _ ↦ (1 : ℝ))).symm
      refine le_trans (le_of_eq h1_eq) ?_
      have hg_nonneg : ∀ p : ℤ × ℤ, 0 ≤ g p := fun p ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      exact Finset.single_le_sum (fun p _ ↦ hg_nonneg p) hp0_F
    · rw [htsum_F]
      have hcard : F.card ≤ 6 := by
        simp only [F, Finset.card_product, Int.card_Icc]
        have h1 : (ℓ₀ + 1 - (ℓ₀ - 1)).toNat = 2 := by omega
        have h2 : (n₀ + 1 + 1 - (n₀ - 1)).toNat = 3 := by omega
        rw [h1, h2]
      have hw_le : ∀ y : SpaceTime, w_ind y ≤ 1 := by
        intro y
        by_cases hy : y ∈ frameWitnessWin <;> simp [w_ind, hy]
      calc ∑ p ∈ F, g p
          ≤ ∑ _p ∈ F, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hw_le _
        _ = (F.card : ℝ) := by simp
        _ ≤ (6 : ℝ) := by exact_mod_cast hcard
  exact ⟨ψ₀, 0, 1 / 2, 1, 6, hψ0_ne, by norm_num, zero_lt_one, by norm_num, hsupp, hLP,
    thm_frame hsupp (by norm_num) zero_lt_one (by norm_num) hLP,
    thm_frame_isBoostletFrame hsupp (by norm_num) zero_lt_one (by norm_num) hLP⟩

end Papers.arxiv_2403_11362
