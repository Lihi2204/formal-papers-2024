module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00838.FoundationGammaCompactness
public import Papers.arxiv_2403_00838.RecoverySequence

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sharp-Interface $\Gamma$-Limit with Elastic Foundation (Section 3)

This module establishes the sequential $\Gamma$-convergence half of Proposition 3
(`\label{prop3}`) from Section 3 of Healey, Paroni, and Rosakis (`arXiv:2403.00838`):

* Combining the free-bar $\Gamma$-`liminf` inequality (`sharpFreeBarEnergy_le_liminf`), the
  `H¹(0, λ) ↪ C([0, λ])` continuity of the foundation coupling
  `(μ / 2) ∫_0^λ h'(y) (y - λ h(y))² dy`, and the smooth Modica--Mortola recovery sequence
  (`exists_smooth_recovery_seq`) lifted to `H²(0, λ)` establishes
  `GammaConverges (rescaledFoundationEnergy W · mu lam hlam0)`
  `(sharpFoundationEnergy W mu lam hlam0)` (`proposition_3_gamma_convergence`).

## Main declarations

* `Papers.«arxiv-2403.00838».proposition_3_gamma_convergence`: sequential $\Gamma$-convergence
  `V_ε → V` in the strong `H¹(0, λ)` topology (`\label{prop3}`).

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{eq10}`–`\label{eq11}` and `\label{prop3}` (lines 713–764):
  `proposition_3_gamma_convergence`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-- **Proposition 3 (`\label{prop3}`, sequential $\Gamma$-convergence)**: For `λ ≥ 1` and
`μ > 0`, under the growth condition `\label{eq8}`, the rescaled foundation-coupled energy
functionals `{V_ε}_{ε > 0}` (`\label{eq10}`) $\Gamma$-converge in the strong `H¹(0, λ)`
topology to the sharp-interface functional `V` (`\label{eq11}`). -/
theorem proposition_3_gamma_convergence {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 1 ≤ lam) :
    let hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    GammaConverges (rescaledFoundationEnergy W · mu lam hlam0)
      (sharpFoundationEnergy W mu lam hlam0) := by
  intro hlam0
  classical
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 lam)) := ⟨by simp [Real.volume_Ioo]⟩
  refine ⟨?_, ?_⟩
  · intro h eps hSeq heps_pos heps_lim hh_lim
    by_cases htop :
        liminf (fun n ↦ rescaledFoundationEnergy W (eps n) mu lam hlam0 (hSeq n)) atTop = ⊤
    · rw [htop]; exact le_top
    · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
      induction y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top => exact le_top
      | coe K =>
        have hfreq : ∃ᶠ n in atTop,
            rescaledFoundationEnergy W (eps n) mu lam hlam0 (hSeq n) < (K : EReal) :=
          frequently_lt_of_liminf_lt
            (hu := isCoboundedUnder_ge_of_le atTop (x := (⊤ : EReal)) (fun _ ↦ le_top)) hy
        obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
        have hK : 0 ≤ K := by
          have h0 := (hφ_lt 0).le
          rw [rescaledFoundationEnergy_def] at h0
          split_ifs at h0
          · exact EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans h0)
          · exact absurd h0 (not_le_of_gt (EReal.coe_lt_top K))
        have hbc_sub : ∀ k,
            TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k)) ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 ∧
            TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k))
              ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1 := by
          intro k
          have hk := (hφ_lt k).le
          rw [rescaledFoundationEnergy_def] at hk
          split_ifs at hk with hex
          · exact ⟨hex.2.choose_spec.2.2.1, hex.2.choose_spec.2.2.2⟩
          · exact absurd hk (not_le_of_gt (EReal.coe_lt_top K))
        have hmem1_sub : ∀ k,
            MemLp (TauCeti.W1p.gradient (hSeq (φ k))) 1 (volume.restrict (Ioo 0 lam)) := fun k ↦
          (Lp.memLp (TauCeti.W1p.gradient (hSeq (φ k)))).mono_exponent (by norm_num)
        let HSub : ℕ → L1Interval lam := fun k ↦
          (hmem1_sub k).toLp (TauCeti.W1p.gradient (hSeq (φ k)))
        have hHSub_ae : ∀ k,
            (TauCeti.W1p.gradient (hSeq (φ k)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HSub k :=
          fun k ↦ (MemLp.coeFn_toLp (hmem1_sub k)).symm
        have hStar_mem1 : MemLp (TauCeti.W1p.gradient h) 1 (volume.restrict (Ioo 0 lam)) :=
          (Lp.memLp (TauCeti.W1p.gradient h)).mono_exponent (by norm_num)
        let HStar : L1Interval lam := hStar_mem1.toLp (TauCeti.W1p.gradient h)
        have hHStar_ae : (TauCeti.W1p.gradient h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HStar :=
          (MemLp.coeFn_toLp hStar_mem1).symm
        have hHSub_lim : Tendsto HSub atTop (𝓝 HStar) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hg_sub_lim : Tendsto (fun k ↦ TauCeti.W1p.gradient (hSeq (φ k))) atTop
              (𝓝 (TauCeti.W1p.gradient h)) := by
            simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
              (TauCeti.W1p.gradientL.continuous.tendsto h).comp (hh_lim.comp hφ_mono.tendsto_atTop)
          have hbound : ∀ k, ‖HSub k - HStar‖ ≤
              Real.sqrt lam * ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖ := by
            intro k
            have hint1 : IntervalIntegrable
                (fun y ↦ |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient h y|)
                volume 0 lam := by
              rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le]
              exact (memLp_one_iff_integrable.mp
                ((Lp.memLp (TauCeti.W1p.gradient (hSeq (φ k)) -
                  TauCeti.W1p.gradient h)).mono_exponent (by norm_num))).norm.congr (by
                    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq (φ k)))
                      (TauCeti.W1p.gradient h)] with y hy
                    rw [hy, Pi.sub_apply, Real.norm_eq_abs])
            have hint2 : IntervalIntegrable
                (fun y ↦ |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient h y| ^ 2)
                volume 0 lam := by
              rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlam0.le]
              exact (Lp.memLp (TauCeti.W1p.gradient (hSeq (φ k)) -
                TauCeti.W1p.gradient h)).integrable_norm_rpow
                (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
                |>.congr (by
                  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq (φ k)))
                    (TauCeti.W1p.gradient h)] with y hy
                  rw [hy, Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two])
            have hcs := integral_sq_ge_sq_integral_div hlam0 hint1 hint2
            rw [sub_zero, intervalIntegral.integral_of_le hlam0.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo,
              intervalIntegral.integral_of_le hlam0.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcs
            have hl1_eq : (∫ y in Ioo 0 lam,
                |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient h y|) =
                ‖HSub k - HStar‖ := by
              rw [L1.norm_eq_integral_norm]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (HSub k) HStar, MemLp.coeFn_toLp (hmem1_sub k),
                MemLp.coeFn_toLp hStar_mem1] with y hy_sub hy1 hy2
              rw [hy_sub, Pi.sub_apply, Real.norm_eq_abs, hy1, hy2]
            have hl2_eq : (∫ y in Ioo 0 lam,
                |TauCeti.W1p.gradient (hSeq (φ k)) y - TauCeti.W1p.gradient h y| ^ 2) =
                ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖ ^ 2 := by
              rw [lp_two_norm_sq_eq_integral]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq (φ k)))
                (TauCeti.W1p.gradient h)] with y hy
              rw [hy, Pi.sub_apply, sq_abs]
            rw [hl1_eq, hl2_eq] at hcs
            have hcs' : ‖HSub k - HStar‖ ^ 2 ≤
                (Real.sqrt lam *
                  ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖) ^ 2 := by
              calc
                ‖HSub k - HStar‖ ^ 2 ≤
                    lam *
                      ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖ ^ 2 := hcs
                _ = (Real.sqrt lam) ^ 2 *
                      ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖ ^ 2 := by
                        rw [Real.sq_sqrt hlam0.le]
                _ = (Real.sqrt lam *
                      ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖) ^ 2 := by ring
            exact (abs_le_of_sq_le_sq' hcs' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
          have hrhs_lim : Tendsto
              (fun k ↦ Real.sqrt lam * ‖TauCeti.W1p.gradient (hSeq (φ k)) - TauCeti.W1p.gradient h‖)
              atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hg_sub_lim)
          exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
        have hI_liminf := sharpFreeBarEnergy_le_liminf hW hgrowth hlam
          (fun k ↦ heps_pos (φ k)) (heps_lim.comp hφ_mono.tendsto_atTop) hHSub_lim
        have hI_le : sharpFreeBarEnergy W lam HStar ≤ (K : EReal) :=
          hI_liminf.trans (liminf_le_of_frequently_le'
            (Frequently.of_forall fun k ↦ (rescaledFreeBarEnergy_le_rescaledFoundationEnergy hW
              hmu hlam0 (hSeq (φ k)) (HSub k) (hHSub_ae k)).trans (hφ_lt k).le))
        have hI_fin := lt_of_le_of_lt hI_le (EReal.coe_lt_top K)
        rw [sharpFreeBarEnergy_def] at hI_fin
        split_ifs at hI_fin with hcond
        · obtain ⟨hPC_HStar, h01_HStar, hmean_HStar⟩ := hcond
          have hPC_h : IsPiecewiseAffineOnInterval lam h :=
            (isPiecewiseConstantOnInterval_congr_ae hHStar_ae).mpr hPC_HStar
          have h01_h : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
              TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1 := by
            filter_upwards [hHStar_ae, h01_HStar] with y hy1 hy2
            rwa [hy1]
          have hbc0_h :
              TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 := by
            have hlim0 : Tendsto
                (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k))
                  ⟨0, ⟨le_rfl, hlam0.le⟩⟩)
                atTop (𝓝 (TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨0, ⟨le_rfl, hlam0.le⟩⟩)) :=
              ((continuous_eval_Icc ⟨0, ⟨le_rfl, hlam0.le⟩⟩).comp
                (TauCeti.W1p.intervalRepresentativeL hlam0).continuous).tendsto h |>.comp
                  (hh_lim.comp hφ_mono.tendsto_atTop)
            have hconst0 : Tendsto
                (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k))
                  ⟨0, ⟨le_rfl, hlam0.le⟩⟩)
                atTop (𝓝 0) :=
              tendsto_const_nhds.congr fun k ↦ (hbc_sub k).1.symm
            exact tendsto_nhds_unique hlim0 hconst0
          have hbc1_h : TauCeti.W1p.intervalRepresentativeL hlam0 h
              ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1 := by
            have hlim1 : Tendsto
                (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k))
                  ⟨lam, ⟨hlam0.le, le_rfl⟩⟩)
                atTop (𝓝 (TauCeti.W1p.intervalRepresentativeL hlam0 h
                  ⟨lam, ⟨hlam0.le, le_rfl⟩⟩)) :=
              ((continuous_eval_Icc ⟨lam, ⟨hlam0.le, le_rfl⟩⟩).comp
                (TauCeti.W1p.intervalRepresentativeL hlam0).continuous).tendsto h |>.comp
                  (hh_lim.comp hφ_mono.tendsto_atTop)
            have hconst1 : Tendsto
                (fun k ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq (φ k))
                  ⟨lam, ⟨hlam0.le, le_rfl⟩⟩)
                atTop (𝓝 1) :=
              tendsto_const_nhds.congr fun k ↦ (hbc_sub k).2.symm
            exact tendsto_nhds_unique hlim1 hconst1
          have hjmp_eq : jumpCount lam (TauCeti.W1p.gradient h) = jumpCount lam HStar :=
            jumpCount_congr_ae hHStar_ae
          have hsharp_eq : sharpFoundationEnergy W mu lam hlam0 h =
              ((surfaceEnergyConst W * (jumpCount lam HStar : ℝ) +
                (mu / 2) * ∫ y in (0 : ℝ)..lam,
                  TauCeti.W1p.gradient h y *
                    (y - lam * TauCeti.W1p.value h y) ^ 2 : ℝ) : EReal) := by
            rw [sharpFoundationEnergy_def,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hPC_h, h01_h, hbc0_h, hbc1_h⟩ h, hjmp_eq]
          rw [hsharp_eq]
          let B : ℕ → ℝ := fun k ↦ (mu / 2) * ∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient (hSeq (φ k)) y *
              (y - lam * TauCeti.W1p.value (hSeq (φ k)) y) ^ 2
          let B₀ : ℝ := (mu / 2) * ∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2
          have hB_lim : Tendsto B atTop (𝓝 B₀) :=
            tendsto_foundation_coupling hlam0 (hh_lim.comp hφ_mono.tendsto_atTop)
          have hfree_le_sub : ∀ k,
              rescaledFreeBarEnergy W (eps (φ k)) lam (HSub k) ≤ ((K - B k : ℝ) : EReal) := by
            intro k
            have hk_le := (hφ_lt k).le
            have hk_copy := hk_le
            rw [rescaledFoundationEnergy_def] at hk_copy
            split_ifs at hk_copy with hex_k
            · obtain ⟨heps_k, w_k, hwh_k, hpos_k, hbc0_k, hbc1_k⟩ := hex_k
              rw [rescaledFoundationEnergy_eq_of_w2p W hlam0 heps_k w_k (hSeq (φ k))
                hwh_k hpos_k hbc0_k hbc1_k, ← max_eq_left hK, ← EReal.coe_ennreal_ofReal] at hk_le
              have hfg_le :
                  (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
                    ((eps (φ k) / 2) * (TauCeti.Wkp.iteratedGradient 1 w_k y 1) ^ 2 +
                      (1 / eps (φ k)) *
                        inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq (φ k)) y) +
                      (mu * TauCeti.W1p.gradient (hSeq (φ k)) y / 2) *
                        (y - lam * TauCeti.W1p.value (hSeq (φ k)) y) ^ 2)) ≤ ENNReal.ofReal K :=
                EReal.coe_ennreal_le_coe_ennreal_iff.mp hk_le
              let u_k : H1Interval lam := TauCeti.Wkp.derivW1pL 0 lam 2 w_k
              have hu_val : TauCeti.W1p.value u_k = TauCeti.W1p.gradient (hSeq (φ k)) := by
                rw [TauCeti.Wkp.value_derivW1pL w_k]
                have hlo : TauCeti.Wkp.lowerOrder 1 w_k = hSeq (φ k) := by
                  rw [← hwh_k, TauCeti.Wkp.firstOrder_one]
                rw [hlo]
              have hadm_k : IsAdmissibleFreeBar lam u_k := by
                refine ⟨?_, ?_⟩
                · rw [hu_val]; filter_upwards [hpos_k] with y hy using hy.le
                · rw [hu_val]
                  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam0
                    (hSeq (φ k)) ⟨0, ⟨le_rfl, hlam0.le⟩⟩ ⟨lam, ⟨hlam0.le, le_rfl⟩⟩
                  rw [hbc0_k, hbc1_k] at hftc
                  linarith
              have huH_k :
                  (TauCeti.W1p.value u_k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HSub k := by
                rw [hu_val]; exact hHSub_ae k
              rw [rescaledFreeBarEnergy_eq_of_w1p W heps_k u_k (HSub k) huH_k hadm_k]
              let f_k : ℝ → ℝ := fun y ↦
                (eps (φ k) / 2) * (TauCeti.Wkp.iteratedGradient 1 w_k y 1) ^ 2 +
                (1 / eps (φ k)) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq (φ k)) y)
              let g_k : ℝ → ℝ := fun y ↦
                (mu * TauCeti.W1p.gradient (hSeq (φ k)) y / 2) *
                  (y - lam * TauCeti.W1p.value (hSeq (φ k)) y) ^ 2
              have hf_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (f_k y))
                  (volume.restrict (Ioo 0 lam)) := by
                have hcW : Continuous (fun t : ℝ ↦ inverseStoredEnergy W (max t 0)) :=
                  (continuousOn_inverseStoredEnergy hW).comp_continuous
                    (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ 0)
                have hW_meas : AEMeasurable
                    (fun y ↦ inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq (φ k)) y))
                    (volume.restrict (Ioo 0 lam)) := by
                  refine (hcW.measurable.comp_aemeasurable
                    (Lp.aestronglyMeasurable
                      (TauCeti.W1p.gradient (hSeq (φ k)))).aemeasurable).congr ?_
                  filter_upwards [hpos_k] with y hy
                  simp [max_eq_left hy.le]
                have h1m : AEMeasurable
                    (fun y ↦ (eps (φ k) / 2) * (TauCeti.Wkp.iteratedGradient 1 w_k y 1) ^ 2)
                    (volume.restrict (Ioo 0 lam)) :=
                  (((continuous_pow 2).comp_aestronglyMeasurable
                    ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u_k)).congr
                      (TauCeti.Wkp.gradient_derivW1pL_ae w_k))).const_mul
                    (eps (φ k) / 2)).aemeasurable
                exact ENNReal.measurable_ofReal.comp_aemeasurable
                  (h1m.add (hW_meas.const_mul (1 / eps (φ k))))
              have hg_nonneg : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 ≤ g_k y := by
                filter_upwards [hpos_k] with y hy
                have : 0 ≤ mu * TauCeti.W1p.gradient (hSeq (φ k)) y / 2 := by positivity
                exact mul_nonneg this (sq_nonneg _)
              have hsplit_lint :
                  (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y + g_k y)) =
                    (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y)) +
                    (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (g_k y)) := by
                have hadd := lintegral_add_left' hf_meas (fun y ↦ ENNReal.ofReal (g_k y))
                refine (lintegral_congr_ae ?_).trans hadd
                filter_upwards [hpos_k, hg_nonneg] with y hy_pos hy_g
                have hf0 : 0 ≤ f_k y :=
                  add_nonneg (mul_nonneg (half_pos (heps_pos (φ k))).le (sq_nonneg _))
                    (mul_nonneg (one_div_nonneg.mpr (heps_pos (φ k)).le)
                      (inverseStoredEnergy_nonneg hW _))
                exact ENNReal.ofReal_add hf0 hy_g
              have hfu_eq :
                  (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
                    ((eps (φ k) / 2) * (TauCeti.W1p.gradient u_k y) ^ 2 +
                      (1 / eps (φ k)) * inverseStoredEnergy W (TauCeti.W1p.value u_k y))) =
                  ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y) := by
                refine lintegral_congr_ae ?_
                filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w_k] with y hy_g
                have hval_y : TauCeti.W1p.value u_k y = TauCeti.W1p.gradient (hSeq (φ k)) y := by
                  rw [hu_val]
                have hgrad_y :
                    TauCeti.W1p.gradient u_k y = TauCeti.Wkp.iteratedGradient 1 w_k y 1 :=
                  hy_g
                dsimp [f_k]
                rw [hval_y, hgrad_y]
              have hg_lint_eq :
                  (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (g_k y)) = ENNReal.ofReal (B k) := by
                have hB_eq : B k = ∫ y in Ioo 0 lam, g_k y := by
                  dsimp [B, g_k]
                  rw [intervalIntegral.integral_of_le hlam0.le,
                    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
                  refine integral_congr_ae ?_
                  filter_upwards with y; ring
                have hg_meas : AEStronglyMeasurable g_k (volume.restrict (Ioo 0 lam)) := by
                  have h1 : AEStronglyMeasurable
                      (fun y ↦ mu * TauCeti.W1p.gradient (hSeq (φ k)) y / 2)
                      (volume.restrict (Ioo 0 lam)) :=
                    (((Lp.aestronglyMeasurable
                      (TauCeti.W1p.gradient (hSeq (φ k)))).const_mul mu).mul_const
                      (2 : ℝ)⁻¹).congr (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm)
                  have h2 : AEStronglyMeasurable
                      (fun y ↦ (y - lam * TauCeti.W1p.value (hSeq (φ k)) y) ^ 2)
                      (volume.restrict (Ioo 0 lam)) :=
                    (continuous_id.aestronglyMeasurable.sub
                      ((Lp.aestronglyMeasurable
                        (TauCeti.W1p.value (hSeq (φ k)))).const_mul lam)).pow 2
                  exact h1.mul h2
                have hfg_lt : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y + g_k y)) < ⊤ :=
                  lt_of_le_of_lt hfg_le ENNReal.ofReal_lt_top
                have hg_lt : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (g_k y)) < ⊤ := by
                  rw [hsplit_lint] at hfg_lt
                  exact lt_of_le_of_lt le_add_self hfg_lt
                have hg_int : Integrable g_k (volume.restrict (Ioo 0 lam)) := by
                  refine ⟨hg_meas, ?_⟩
                  change (∫⁻ y in Ioo 0 lam, ‖g_k y‖ₑ) < ⊤
                  have hcongr : (∫⁻ y in Ioo 0 lam, ‖g_k y‖ₑ) =
                      ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (g_k y) := by
                    refine lintegral_congr_ae ?_
                    filter_upwards [hg_nonneg] with y hy
                    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
                  rwa [hcongr]
                rw [hB_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg]
              have hsum_enn :
                  (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y)) + ENNReal.ofReal (B k) ≤
                    ENNReal.ofReal K := by
                rw [← hg_lint_eq, ← hsplit_lint]
                exact hfg_le
              have hf_fin : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y)) ≠ ⊤ := by
                intro htop_f
                rw [htop_f, top_add] at hsum_enn
                exact not_lt_of_ge hsum_enn ENNReal.ofReal_lt_top
              have hB_nonneg : 0 ≤ B k := by
                have hB_eq : B k = ∫ y in Ioo 0 lam, g_k y := by
                  dsimp [B, g_k]
                  rw [intervalIntegral.integral_of_le hlam0.le,
                    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
                  refine integral_congr_ae ?_
                  filter_upwards with y; ring
                rw [hB_eq]
                exact integral_nonneg_of_ae hg_nonneg
              have htoReal_le :
                  (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_k y)).toReal ≤ K - B k := by
                have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
                rw [ENNReal.toReal_add hf_fin ENNReal.ofReal_ne_top,
                  ENNReal.toReal_ofReal hB_nonneg, ENNReal.toReal_ofReal hK] at h1
                linarith
              rw [hfu_eq, ← ENNReal.ofReal_toReal hf_fin, EReal.coe_ennreal_ofReal,
                max_eq_left ENNReal.toReal_nonneg]
              exact EReal.coe_le_coe_iff.mpr htoReal_le
            · exact absurd hk_copy (not_le_of_gt (EReal.coe_lt_top K))
          have hliminf_rhs :
              liminf (fun k ↦ ((K - B k : ℝ) : EReal)) atTop = ((K - B₀ : ℝ) : EReal) := by
            have hcont : Continuous (fun r : ℝ ↦ (r : EReal)) := continuous_coe_real_ereal
            have ht : Tendsto (fun k ↦ ((K - B k : ℝ) : EReal)) atTop
                (𝓝 ((K - B₀ : ℝ) : EReal)) :=
              (hcont.tendsto (K - B₀)).comp (tendsto_const_nhds.sub hB_lim)
            exact ht.liminf_eq
          have hsharp_eq_HStar : sharpFreeBarEnergy W lam HStar =
              ((surfaceEnergyConst W * (jumpCount lam HStar : ℝ) : ℝ) : EReal) := by
            rw [sharpFreeBarEnergy_def,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hPC_HStar, h01_HStar, hmean_HStar⟩ h]
          have hcomb_ereal :
              ((surfaceEnergyConst W * (jumpCount lam HStar : ℝ) : ℝ) : EReal) ≤
                ((K - B₀ : ℝ) : EReal) := by
            rw [← hsharp_eq_HStar, ← hliminf_rhs]
            exact hI_liminf.trans (liminf_le_liminf (Eventually.of_forall hfree_le_sub))
          have hcomb_real :
              surfaceEnergyConst W * (jumpCount lam HStar : ℝ) + B₀ ≤ K := by
            have := EReal.coe_le_coe_iff.mp hcomb_ereal
            linarith
          exact EReal.coe_le_coe_iff.mpr hcomb_real
        · exact absurd hI_fin (not_lt_of_ge le_top)
  · intro h eps heps_pos heps_lim
    by_cases hfin_h : IsPiecewiseAffineOnInterval lam h ∧
        (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
          TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) ∧
        TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 ∧
        TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1
    · obtain ⟨hPC, h01, hbc0, hbc1⟩ := hfin_h
      obtain ⟨m, t, c, hm, ht, ht0, htm, hc01, hcalt, _, hae_step, hjump_cnt⟩ :=
        exists_alternating_partition_of_pc_zero_one hPC h01
      have hsum_mean : ∑ i : Fin m, c i * (t i.succ - t i.castSucc) = 1 := by
        have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam0 h
          ⟨0, ⟨le_rfl, hlam0.le⟩⟩ ⟨lam, ⟨hlam0.le, le_rfl⟩⟩
        rw [hbc0, hbc1, sub_zero] at hftc
        have h1 : (∫ y in (0 : ℝ)..lam, stepFun t c y) = 1 := by
          rw [← hftc, intervalIntegral.integral_of_le hlam0.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hlam0.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact integral_congr_ae hae_step.symm
        obtain ⟨_, h2⟩ := intervalIntegral_stepFun ht c m le_rfl
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by
          ext i; simp
        have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [hfilt, ht0, hlast_eq, htm] at h2
        linarith
      obtain ⟨uSeq, deltaSeq, hu_c1, hdelta_bnd, hu_bnd, hu_int1, hu_pt, hu_limsup⟩ :=
        exists_smooth_recovery_seq hW hlam hm ht ht0 htm hc01 hcalt hsum_mean heps_pos heps_lim
      let wFun : ℕ → ℝ → ℝ := fun n y ↦ ∫ s in (0 : ℝ)..y, uSeq n s
      have hw_deriv : ∀ n y, HasDerivAt (wFun n) (uSeq n y) y := fun n y ↦
        intervalIntegral.integral_hasDerivAt_right ((hu_c1 n).continuous.intervalIntegrable 0 y)
          ((hu_c1 n).continuous.stronglyMeasurableAtFilter volume (𝓝 y))
          (hu_c1 n).continuous.continuousAt
      have hex_w : ∀ n, ∃ w : H2Interval lam,
          (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
            wFun n ∧
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ)
            =ᵐ[volume.restrict (Ioo 0 lam)] uSeq n ∧
          (fun y ↦ TauCeti.Wkp.iteratedGradient 1 w y 1) =ᵐ[volume.restrict (Ioo 0 lam)]
            deriv (uSeq n) := by
        intro n
        have hd1_eq : deriv (wFun n) = uSeq n := funext fun y ↦ (hw_deriv n y).deriv
        have hw_c2 : ContDiff ℝ 2 (wFun n) :=
          (contDiff_succ_iff_deriv (n := 1)).mpr
            ⟨fun y ↦ (hw_deriv n y).differentiableAt, fun h ↦ by simp at h, hd1_eq ▸ hu_c1 n⟩
        have hd2_eq : iteratedDeriv 2 (wFun n) = deriv (uSeq n) := by
          ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq]
        have hm0 : MemLp (wFun n) 2 (volume.restrict (Ioo 0 lam)) :=
          (hw_c2.continuous.continuousOn).memLp_restrict_of_subset_isCompact
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
        have hm1 : MemLp (deriv (wFun n)) 2 (volume.restrict (Ioo 0 lam)) := by
          rw [hd1_eq]
          exact (hu_c1 n).continuous.continuousOn.memLp_restrict_of_subset_isCompact
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
        have hm2 : MemLp (iteratedDeriv 2 (wFun n)) 2 (volume.restrict (Ioo 0 lam)) := by
          rw [hd2_eq]
          have hd_cont : Continuous (deriv (uSeq n)) := (contDiff_one_iff_deriv.mp (hu_c1 n)).2
          exact hd_cont.continuousOn.memLp_restrict_of_subset_isCompact
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
        obtain ⟨w, hw0, hw1, hw2⟩ :=
          TauCeti.Wkp.exists_two_of_contDiffOn hw_c2.contDiffOn hm0 hm1 hm2
        rw [hd1_eq] at hw1
        rw [hd2_eq] at hw2
        refine ⟨w, ?_, ?_, hw2⟩
        · rw [TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.value_lowerOrder_one]
          exact hw0
        · rw [TauCeti.Wkp.firstOrder_one]
          exact hw1
      choose wSeq hw_val hw_grad hw_grad2 using hex_w
      let hSeq : ℕ → H1Interval lam := fun n ↦ TauCeti.Wkp.firstOrder 1 (wSeq n)
      have hh_bc : ∀ n,
          TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨0, ⟨le_rfl, hlam0.le⟩⟩ = 0 ∧
          TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ = 1 := by
        intro n
        have hw_val' : (TauCeti.W1p.value (hSeq n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
            fun y ↦ wFun n (Set.projIcc 0 lam hlam0.le y).1 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_val n] with y hy hyv
          have hproj : (Set.projIcc 0 lam hlam0.le y).1 = y := by
            simp [Set.projIcc, max_eq_right hy.1.le, min_eq_right hy.2.le]
          rw [hproj]
          exact hyv
        have hrep_eq := (TauCeti.W1p.intervalRepresentativeL_eq_iff hlam0 (hSeq n)
          ⟨fun y ↦ wFun n y,
            (intervalIntegral.continuous_primitive (fun a b ↦
              (hu_c1 n).continuous.intervalIntegrable a b) 0).comp
              continuous_subtype_val⟩).mpr hw_val'
        have h0 : TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨0, ⟨le_rfl, hlam0.le⟩⟩ =
            wFun n 0 := congrArg (fun f ↦ f ⟨0, ⟨le_rfl, hlam0.le⟩⟩) hrep_eq
        have h1 : TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨lam, ⟨hlam0.le, le_rfl⟩⟩ =
            wFun n lam := congrArg (fun f ↦ f ⟨lam, ⟨hlam0.le, le_rfl⟩⟩) hrep_eq
        rw [h0, h1]
        exact ⟨intervalIntegral.integral_same, hu_int1 n⟩
      have hg_tendsto : Tendsto (fun n ↦ TauCeti.W1p.gradient (hSeq n)) atTop
          (𝓝 (TauCeti.W1p.gradient h)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq_lim : Tendsto
            (fun n ↦ ‖TauCeti.W1p.gradient (hSeq n) - TauCeti.W1p.gradient h‖ ^ 2)
            atTop (𝓝 0) := by
          have hdom : Tendsto (fun n ↦ ∫ y in Ioo 0 lam, (uSeq n y - stepFun t c y) ^ 2)
              atTop (𝓝 0) := by
            suffices h : Tendsto (fun n ↦ ∫ y in Ioo 0 lam, (uSeq n y - stepFun t c y) ^ 2)
                atTop (𝓝 (∫ _ in Ioo 0 lam, (0 : ℝ))) by
              simpa using h
            refine tendsto_integral_filter_of_dominated_convergence
              (l := atTop)
              (F := fun n y ↦ (uSeq n y - stepFun t c y) ^ 2) (bound := fun _ ↦ (4 : ℝ))
              ?_ ?_ (integrableOn_const (C := (4 : ℝ)) (s := Ioo 0 lam) (μ := volume)
                (hs := measure_Ioo_lt_top.ne)) ?_
            · exact Eventually.of_forall fun n ↦
                (((hu_c1 n).continuous.aestronglyMeasurable.sub
                  ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient h)).congr hae_step)).pow
                  2)
            · refine Eventually.of_forall fun n ↦ ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
              rw [Real.norm_eq_abs, abs_sq]
              have hb1 := hu_bnd n y
              have hb2 : 0 ≤ stepFun t c y ∧ stepFun t c y ≤ 1 := by
                by_cases hex : ∃ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ)
                · obtain ⟨i, hi⟩ := hex
                  rw [stepFun_eq_of_mem_Ioo ht c i hi]
                  rcases hc01 i with h0 | h1
                  · simp [h0]
                  · simp [h1]
                · rw [stepFun_def, dite_eq_right_iff.mpr fun h ↦ absurd h hex]
                  exact ⟨le_rfl, zero_le_one⟩
              have habs : |uSeq n y - stepFun t c y| ≤ 2 := by
                rw [abs_le]; constructor <;> linarith [(hdelta_bnd n).1]
              rw [← sq_abs (uSeq n y - stepFun t c y)]
              calc
                |uSeq n y - stepFun t c y| ^ 2 ≤ (2 : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) habs 2
                _ = 4 := by norm_num
            · have hnull_range : volume (Set.range t) = 0 :=
                (Set.countable_range t).measure_zero volume
              have hnull_restrict : volume.restrict (Ioo 0 lam) (Set.range t) = 0 :=
                (Measure.restrict_apply' measurableSet_Ioo).trans
                  (measure_mono_null Set.inter_subset_left hnull_range)
              have hae_not_range : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
                  y ∈ Ioo 0 lam \ Set.range t := by
                filter_upwards [ae_restrict_mem measurableSet_Ioo,
                  compl_mem_ae_iff.mpr hnull_restrict] with y hy1 hy2
                exact ⟨hy1, hy2⟩
              filter_upwards [hae_not_range] with y hy
              have hsub_lim : Tendsto (fun n ↦ uSeq n y - stepFun t c y) atTop (𝓝 0) := by
                simpa using (hu_pt y hy).sub (tendsto_const_nhds (x := stepFun t c y))
              simpa using (hsub_lim.pow 2)
          refine hdom.congr fun n ↦ ?_
          rw [lp_two_norm_sq_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (hSeq n)) (TauCeti.W1p.gradient h),
            hw_grad n, hae_step] with y hy_sub hy_g hy_st
          rw [hy_sub, Pi.sub_apply, hy_g, hy_st]
        have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖TauCeti.W1p.gradient (hSeq n) -
            TauCeti.W1p.gradient h‖ ^ 2)) atTop (𝓝 0) := by
          have h := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
          simpa only [Function.comp_def, Real.sqrt_zero] using h
        refine hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
      obtain ⟨hStar, hhSeq_lim, hgStar_eq⟩ :=
        h1_tendsto_of_l2_gradient_tendsto hlam0 (fun n ↦ (hh_bc n).1) hg_tendsto
      have hhStar_eq_h : hStar = h := by
        have hlim0 : Tendsto
            (fun n ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨0, ⟨le_rfl, hlam0.le⟩⟩)
            atTop (𝓝 (TauCeti.W1p.intervalRepresentativeL hlam0 hStar ⟨0, ⟨le_rfl, hlam0.le⟩⟩)) :=
          ((continuous_eval_Icc ⟨0, ⟨le_rfl, hlam0.le⟩⟩).comp
            (TauCeti.W1p.intervalRepresentativeL hlam0).continuous).tendsto hStar |>.comp hhSeq_lim
        have hconst0 : Tendsto
            (fun n ↦ TauCeti.W1p.intervalRepresentativeL hlam0 (hSeq n) ⟨0, ⟨le_rfl, hlam0.le⟩⟩)
            atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun n ↦ (hh_bc n).1.symm
        have h0_eq : TauCeti.W1p.intervalRepresentativeL hlam0 hStar ⟨0, ⟨le_rfl, hlam0.le⟩⟩ =
            TauCeti.W1p.intervalRepresentativeL hlam0 h ⟨0, ⟨le_rfl, hlam0.le⟩⟩ :=
          (tendsto_nhds_unique hlim0 hconst0).trans hbc0.symm
        refine TauCeti.W1p.intervalRepresentativeL_injective hlam0 (DFunLike.ext _ _ fun t ↦ ?_)
        have hftc1 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
          hlam0 hStar ⟨0, ⟨le_rfl, hlam0.le⟩⟩ t
        have hftc2 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
          hlam0 h ⟨0, ⟨le_rfl, hlam0.le⟩⟩ t
        rw [hgStar_eq] at hftc1
        linarith
      rw [hhStar_eq_h] at hhSeq_lim
      refine ⟨hSeq, hhSeq_lim, ?_⟩
      have hsharp_eq : sharpFoundationEnergy W mu lam hlam0 h =
          ((surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ) : ℝ) : EReal) +
          (((mu / 2) * ∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 : ℝ) : EReal) := by
        rw [sharpFoundationEnergy_def,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hPC, h01, hbc0, hbc1⟩ h, hjump_cnt, EReal.coe_add]
      rw [hsharp_eq]
      let A : ℕ → EReal := fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
        ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (uSeq n y)))
      let B : ℕ → ℝ := fun n ↦ (mu / 2) * ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient (hSeq n) y * (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2
      let B₀ : ℝ := (mu / 2) * ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2
      have hB_lim : Tendsto B atTop (𝓝 B₀) := tendsto_foundation_coupling hlam0 hhSeq_lim
      have hres_eq : ∀ n,
          rescaledFoundationEnergy W (eps n) mu lam hlam0 (hSeq n) =
            A n + ((B n : ℝ) : EReal) := by
        intro n
        have hpos_n : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
            0 < TauCeti.W1p.gradient (hSeq n) y := by
          filter_upwards [hw_grad n] with y hy
          rw [hy]
          exact lt_of_lt_of_le (hdelta_bnd n).1 (hu_bnd n y).1
        rw [rescaledFoundationEnergy_eq_of_w2p W hlam0 (heps_pos n) (wSeq n) (hSeq n)
          rfl hpos_n (hh_bc n).1 (hh_bc n).2]
        let f_n : ℝ → ℝ := fun y ↦
          (eps n / 2) * (deriv (uSeq n) y) ^ 2 + (1 / eps n) * inverseStoredEnergy W (uSeq n y)
        let g_n : ℝ → ℝ := fun y ↦
          (mu * TauCeti.W1p.gradient (hSeq n) y / 2) *
            (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2
        have hf_cont : Continuous f_n := by
          have hd_cont : Continuous (deriv (uSeq n)) := (contDiff_one_iff_deriv.mp (hu_c1 n)).2
          refine (continuous_const.mul (hd_cont.pow 2)).add (continuous_const.mul ?_)
          exact (continuousOn_inverseStoredEnergy hW).comp_continuous (hu_c1 n).continuous
            (fun y ↦ le_trans (hdelta_bnd n).1.le (hu_bnd n y).1)
        have hf_int : IntegrableOn f_n (Ioo 0 lam) :=
          hf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hg_nonneg : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 ≤ g_n y := by
          filter_upwards [hpos_n] with y hy
          have : 0 ≤ mu * TauCeti.W1p.gradient (hSeq n) y / 2 := by positivity
          exact mul_nonneg this (sq_nonneg _)
        have hg_int : Integrable g_n (volume.restrict (Ioo 0 lam)) := by
          have hrep_ae_n : (TauCeti.W1p.value (hSeq n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
              wFun n := hw_val n
          have hg_ae_cont : g_n =ᵐ[volume.restrict (Ioo 0 lam)]
              fun y ↦ (mu * uSeq n y / 2) * (y - lam * wFun n y) ^ 2 := by
            filter_upwards [hw_grad n, hrep_ae_n] with y hyg hyv
            dsimp [g_n]; rw [hyg, hyv]
          have hc_g : Continuous (fun y : ℝ ↦ (mu * uSeq n y / 2) * (y - lam * wFun n y) ^ 2) := by
            have hw_cont : Continuous (wFun n) :=
              intervalIntegral.continuous_primitive (fun a b ↦
                (hu_c1 n).continuous.intervalIntegrable a b) 0
            exact ((continuous_const.mul (hu_c1 n).continuous).div_const 2).mul
              ((continuous_id.sub (continuous_const.mul hw_cont)).pow 2)
          exact (hc_g.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr
            hg_ae_cont.symm
        have hlint_eq :
            (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
              ((eps n / 2) * (TauCeti.Wkp.iteratedGradient 1 (wSeq n) y 1) ^ 2 +
                (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.gradient (hSeq n) y) +
                (mu * TauCeti.W1p.gradient (hSeq n) y / 2) *
                  (y - lam * TauCeti.W1p.value (hSeq n) y) ^ 2)) =
            (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_n y)) +
              (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (g_n y)) := by
          have hadd := lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable
            hf_int.aestronglyMeasurable.aemeasurable) (fun y ↦ ENNReal.ofReal (g_n y))
          refine (lintegral_congr_ae ?_).trans hadd
          filter_upwards [hw_grad n, hw_grad2 n, hg_nonneg] with y hyg hyg2 hy_g
          have hf0 : 0 ≤ f_n y :=
            add_nonneg (mul_nonneg (half_pos (heps_pos n)).le (sq_nonneg _))
              (mul_nonneg (one_div_nonneg.mpr (heps_pos n).le) (inverseStoredEnergy_nonneg hW _))
          dsimp [f_n, g_n] at hy_g ⊢
          rw [hyg] at hy_g
          rw [hyg, hyg2]
          exact ENNReal.ofReal_add hf0 hy_g
        have hA_eq : A n = ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_n y)) : EReal) := by
          have hfn_nn : ∀ y, (0 : ℝ) ≤ f_n y := fun y ↦
            add_nonneg (mul_nonneg (half_pos (heps_pos n)).le (sq_nonneg _))
              (mul_nonneg (one_div_nonneg.mpr (heps_pos n).le) (inverseStoredEnergy_nonneg hW _))
          have h1 : ENNReal.ofReal (∫ y in (0 : ℝ)..lam, f_n y) =
              ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (f_n y) := by
            rw [intervalIntegral.integral_of_le hlam0.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hfn_nn)]
          exact congrArg (fun x : ℝ≥0∞ ↦ (x : EReal)) h1
        have hB_eq : ((B n : ℝ) : EReal) =
            ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal (g_n y)) : EReal) := by
          have hB_int : B n = ∫ y in Ioo 0 lam, g_n y := by
            dsimp [B, g_n]
            rw [intervalIntegral.integral_of_le hlam0.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards with y; ring
          have hB_nn : 0 ≤ ∫ y in Ioo 0 lam, g_n y := integral_nonneg_of_ae hg_nonneg
          rw [hB_int, ← max_eq_left hB_nn, ← EReal.coe_ennreal_ofReal,
            ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg]
        rw [hlint_eq, EReal.coe_ennreal_add, hA_eq, hB_eq]
      simp_rw [hres_eq]
      have hB_ereal_lim : Tendsto (fun n ↦ ((B n : ℝ) : EReal)) atTop (𝓝 ((B₀ : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto B₀).comp hB_lim
      have hsubadd :
          limsup (fun n ↦ A n + ((B n : ℝ) : EReal)) atTop ≤
            limsup A atTop + ((B₀ : ℝ) : EReal) := by
        rw [← hB_ereal_lim.limsup_eq]
        exact EReal.limsup_add_le
          (Or.inr (by rw [hB_ereal_lim.limsup_eq]; exact EReal.coe_ne_top B₀))
          (Or.inr (by rw [hB_ereal_lim.limsup_eq]; exact EReal.coe_ne_bot B₀))
      have hA_limsup :
          limsup A atTop ≤ ((surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ) : ℝ) : EReal) := by
        have hcomm :
            ((limsup (fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
              ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
                (1 / eps n) * inverseStoredEnergy W (uSeq n y)))) atTop : ℝ≥0∞) : EReal) =
              limsup A atTop :=
          Monotone.map_limsup_of_continuousAt
            (a := fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
              ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
                (1 / eps n) * inverseStoredEnergy W (uSeq n y))))
            (F := atTop)
            (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
            continuous_coe_ennreal_ereal.continuousAt
            (bdd_above := isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
            (cobdd := ⟨⊥, fun _ _ ↦ bot_le⟩)
        rwa [hcomm] at hu_limsup
      exact hsubadd.trans (add_le_add_left hA_limsup ((B₀ : ℝ) : EReal))
    · refine ⟨fun _ ↦ h, tendsto_const_nhds, ?_⟩
      have htop : sharpFoundationEnergy W mu lam hlam0 h = ⊤ := by
        rw [sharpFoundationEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin_h]
      rw [htop]
      exact le_top

end Papers.arxiv_2403_00838
