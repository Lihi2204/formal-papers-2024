module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.ElectronStability.DampingX
public import Papers.arxiv_2401_17102.ElectronStability.DampingY

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Electron Acoustic/Irrotational Growth Estimate, Theorem `\ref{eepth:uqp}`, and Remark 1.2

This module proves the global-in-time `⟨t⟩^{1/2}` growth bound `\eqref{eepfl:qut}`, the combined
statement of Theorem `\ref{eepth:uqp}`, and the negative-order Sobolev `H^{-r}` extension of
Remark 1.2 for `ElectronLinearizedSolution`.

## Main declarations

* `Papers.«arxiv-2401.17102».electron_uqp_qut`: `⟨t⟩^{1/2}` growth bound `\eqref{eepfl:qut}` for
  `stripVecL2Norm (s.helmholtzQ t) + √(1/m_-) ‖s.etaLp t‖`.
* `Papers.«arxiv-2401.17102».electron_uqp`: combined Theorem `\ref{eepth:uqp}`
  (`\eqref{eepfl:pux}`–`\eqref{eepfl:qut}`).
* `Papers.«arxiv-2401.17102».electron_uqp_qut_negSobolev_of_nonneg`,
  `Papers.«arxiv-2401.17102».electron_uqp_qut_negSobolev`: negative-order Sobolev `H^{-r}`
  extensions (Remark 1.2) for `0 ≤ r` and `1/2 < r`.

## Source correspondence

* Section 1 (`\label{se:1}`), Theorem `\ref{eepth:uqp}` (`\eqref{eepfl:qut}`), Remark 1.2, and
  Section 4 (`\label{se:4}`) ↔ `electron_uqp_qut`, `electron_uqp`,
  `electron_uqp_qut_negSobolev_of_nonneg`, `electron_uqp_qut_negSobolev`.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology Interval

section GrowthAndRemark

/-- Irrotational velocity and density growth estimate `\eqref{eepfl:qut}` for the linearized
electron Euler–Poisson system (`t : ℝ`). -/
theorem electron_uqp_qut (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 1 2 (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 1 2 (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev (-(1 / 2 : ℝ)) 0 (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖ ≤
      electronQutC p * Real.sqrt (stripBracket t) *
        (‖StripSobolev.ofFun
            (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
            (memStripSobolev_const_mul _
              (memStripAnisoSobolev_to_iso (s' := (0 : ℝ))
                (by norm_num) (by norm_num) (by norm_num) hη))‖ +
          ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (-1 : ℝ))
              (by norm_num) (by norm_num) (by norm_num) hψ)‖ +
          ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (1 : ℝ)) le_rfl (by norm_num) (by norm_num)
              (electron_memStripAnisoSobolev_initSum s hη hω))‖) := by
  have hm := p.hm_neg
  have hpi := Real.pi_pos
  have hbt := stripBracket_pos t
  have hU := electronNormUpperC_pos p
  have hsum12 := electron_memStripAnisoSobolev_initSum s hη hω
  have hη₀ := memStripAnisoSobolev_to_iso (s' := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hη
  have hψ₁ := memStripAnisoSobolev_to_iso (s' := (-1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hψ
  have hf₁ := memStripAnisoSobolev_to_iso (s' := (1 : ℝ))
    le_rfl (by norm_num) (by norm_num) hsum12
  obtain ⟨hη_int, hη_sum, hη_tsum⟩ := electron_iso_eta_data s hη₀
  obtain ⟨hψ_int, hψ_sum, hψ_tsum⟩ := electron_iso_psi_data s hψ₁
  obtain ⟨hf_int, hf_sum, hf_tsum⟩ := electron_iso_sum_data s hf₁
  have hqt := electron_qt_eta_normSq_eq s havg_eta havg_psi havg_omega t
  set C_iso : ℝ := (16 + 64 * Real.pi ^ 2) * electronNormUpperC p
  set wη : ℝ := 8 * electronNormUpperC p * stripBracket t * (1 / p.m_neg)
  set wψ : ℝ := 16 * electronNormUpperC p * stripBracket t
  set wf : ℝ := 64 * Real.pi ^ 2 * electronNormUpperC p * stripBracket t
  let g₁ : ℤ → ℝ → ℝ := fun k ξ ↦
    wη * (stripBracket₂ (k : ℝ) ξ ^ (2 * (0 : ℝ)) * ‖s.fourierLagEta 0 k ξ‖ ^ 2)
  let g₂ : ℤ → ℝ → ℝ := fun k ξ ↦
    wψ * (stripBracket₂ (k : ℝ) ξ ^ (2 * (-1 : ℝ)) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2)
  let g₃ : ℤ → ℝ → ℝ := fun k ξ ↦
    wf * (stripBracket₂ (k : ℝ) ξ ^ (2 * (1 : ℝ)) *
      ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
  let g : ℤ → ℝ → ℝ := fun k ξ ↦ g₁ k ξ + g₂ k ξ + g₃ k ξ
  have hg_int : ∀ k : ℤ, Integrable (g k) volume := fun k ↦
    ((hη_int k).const_mul wη).add ((hψ_int k).const_mul wψ) |>.add ((hf_int k).const_mul wf)
  have hg_part : ∀ k : ℤ, ∫ ξ : ℝ, g k ξ =
      wη * (∫ ξ : ℝ, stripBracket₂ (k : ℝ) ξ ^ (2 * (0 : ℝ)) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
      wψ * (∫ ξ : ℝ, stripBracket₂ (k : ℝ) ξ ^ (2 * (-1 : ℝ)) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
      wf * (∫ ξ : ℝ, stripBracket₂ (k : ℝ) ξ ^ (2 * (1 : ℝ)) *
        ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := fun k ↦ by
    have h1_int : Integrable (g₁ k) volume := (hη_int k).const_mul wη
    have h2_int : Integrable (g₂ k) volume := (hψ_int k).const_mul wψ
    have h3_int : Integrable (g₃ k) volume := (hf_int k).const_mul wf
    have h12_int : Integrable (fun ξ : ℝ ↦ g₁ k ξ + g₂ k ξ) volume := h1_int.add h2_int
    calc ∫ ξ : ℝ, g k ξ
        = (∫ ξ : ℝ, g₁ k ξ + g₂ k ξ) + ∫ ξ : ℝ, g₃ k ξ :=
          integral_add h12_int h3_int
      _ = (∫ ξ : ℝ, g₁ k ξ) + (∫ ξ : ℝ, g₂ k ξ) + ∫ ξ : ℝ, g₃ k ξ := by
          rw [integral_add h1_int h2_int]
      _ = _ := by
          dsimp only [g₁, g₂, g₃]
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hg_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, g k ξ) := by
    refine ((hη_sum.mul_left wη).add (hψ_sum.mul_left wψ)).add (hf_sum.mul_left wf) |>.congr
      fun k ↦ (hg_part k).symm
  have hpt : ∀ k ξ,
      (if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) ≤
        (1 / 2 : ℝ) * g k ξ := by
    intro k ξ
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, g, g₁, g₂, g₃]
      have hwη : 0 ≤ wη := by positivity
      have hwψ : 0 ≤ wψ := by positivity
      have hwf : 0 ≤ wf := by positivity
      have hb2_nn : 0 ≤ stripBracket₂ ((0 : ℤ) : ℝ) ξ := (stripBracket₂_pos _ _).le
      refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg ?_ ?_) ?_)
      · exact mul_nonneg hwη (mul_nonneg (Real.rpow_nonneg hb2_nn _) (sq_nonneg _))
      · exact mul_nonneg hwψ (mul_nonneg (Real.rpow_nonneg hb2_nn _) (sq_nonneg _))
      · exact mul_nonneg hwf (mul_nonneg (Real.rpow_nonneg hb2_nn _) (sq_nonneg _))
    · simp only [hk, ite_false]
      have hα0 := stripAlpha_pos 0 hk ξ
      have hb2 := stripBracket₂_pos (k : ℝ) ξ
      have hsq_αt := sqrt_stripAlpha_le t k ξ
      have hv_bd := electron_symmVec_normSq_le p s hk ξ t
      have hbk2_bd := stripBracket₂_le_sqrt_two_mul_sqrt_stripAlpha_zero hk ξ
      have hbk2_sq : stripBracket₂ (k : ℝ) ξ ^ 2 ≤ 2 * stripAlpha 0 k ξ := by
        have hsq := pow_le_pow_left₀ hb2.le hbk2_bd 2
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hα0.le] at hsq
        exact hsq
      have hα_half : stripBracket₂ (k : ℝ) ξ * stripAlpha 0 k ξ ^ (-(1 / 2 : ℝ)) ≤
          Real.sqrt 2 := by
        have hsq_pos : 0 < Real.sqrt (stripAlpha 0 k ξ) := Real.sqrt_pos.2 hα0
        rw [Real.rpow_neg hα0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ hsq_pos]
        simpa [mul_comm] using hbk2_bd
      have hα_32 : stripBracket₂ (k : ℝ) ξ * stripAlpha 0 k ξ ^ (-(3 / 2 : ℝ)) ≤
          2 * Real.sqrt 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ := by
        have h1 : (stripAlpha 0 k ξ)⁻¹ ≤ 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ := by
          calc (stripAlpha 0 k ξ)⁻¹
              ≤ (stripBracket₂ (k : ℝ) ξ ^ 2 / 2)⁻¹ :=
                inv_anti₀ (div_pos (sq_pos_of_pos hb2) zero_lt_two) (by linarith)
            _ = 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ := by
                rw [inv_div, div_eq_mul_inv, mul_comm]
        have hsplit_pow : stripAlpha 0 k ξ ^ (-(3 / 2 : ℝ)) =
            (stripAlpha 0 k ξ)⁻¹ * stripAlpha 0 k ξ ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hα0]
          congr 1; norm_num
        rw [hsplit_pow]
        calc stripBracket₂ (k : ℝ) ξ *
              ((stripAlpha 0 k ξ)⁻¹ * stripAlpha 0 k ξ ^ (-(1 / 2 : ℝ)))
            = (stripAlpha 0 k ξ)⁻¹ *
                (stripBracket₂ (k : ℝ) ξ * stripAlpha 0 k ξ ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ (2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹) * Real.sqrt 2 := by
              gcongr
          _ = _ := by ring
      have hsym0_mul : stripBracket₂ (k : ℝ) ξ * symmNormSq (s.symmVec k ξ 0) ≤
          Real.sqrt 2 * (1 / p.m_neg) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
            2 * Real.sqrt 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ * ‖s.fourierLagPsi 0 k ξ‖ ^ 2 := by
        rw [electron_symmNormSq_symmVec_eq p s hk ξ 0, mul_add]
        calc stripBracket₂ (k : ℝ) ξ *
              ((1 / p.m_neg) * stripAlpha 0 k ξ ^ (-(1 / 2 : ℝ)) *
                ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
            stripBracket₂ (k : ℝ) ξ *
              (stripAlpha 0 k ξ ^ (-(3 / 2 : ℝ)) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2)
            = (1 / p.m_neg) * (stripBracket₂ (k : ℝ) ξ * stripAlpha 0 k ξ ^ (-(1 / 2 : ℝ))) *
                ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
              (stripBracket₂ (k : ℝ) ξ * stripAlpha 0 k ξ ^ (-(3 / 2 : ℝ))) *
                ‖s.fourierLagPsi 0 k ξ‖ ^ 2 := by ring
          _ ≤ (1 / p.m_neg) * Real.sqrt 2 * ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
                (2 * Real.sqrt 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹) *
                  ‖s.fourierLagPsi 0 k ξ‖ ^ 2 := by gcongr
          _ = _ := by ring
      have hbk2_le_sq : stripBracket₂ (k : ℝ) ξ ≤ stripBracket₂ (k : ℝ) ξ ^ 2 := by
        have h1 : 1 ≤ stripBracket₂ (k : ℝ) ξ := one_le_stripBracket₂ (k : ℝ) ξ
        nlinarith
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [← sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_two, Real.sq_sqrt zero_le_two]
        norm_num
      have hbd2 : (Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ) *
            (2 * electronNormUpperC p * symmNormSq (s.symmVec k ξ 0) +
              16 * Real.pi ^ 2 * electronNormUpperC p *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ≤
          (1 / 2 : ℝ) * g k ξ := by
        have hb0 : stripBracket₂ (k : ℝ) ξ ^ (2 * (0 : ℝ)) = 1 := by norm_num
        have hbn2 : stripBracket₂ (k : ℝ) ξ ^ (2 * (-1 : ℝ)) =
            (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ := by
          rw [show (2 * (-1 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg hb2.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hb2_pow : stripBracket₂ (k : ℝ) ξ ^ (2 * (1 : ℝ)) = stripBracket₂ (k : ℝ) ξ ^ 2 := by
          norm_num
        dsimp only [g, g₁, g₂, g₃, wη, wψ, wf]
        rw [hb0, hbn2, hb2_pow]
        have hp1 : (Real.sqrt 2 * stripBracket t) * (2 * electronNormUpperC p) *
              (Real.sqrt 2 * (1 / p.m_neg) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) =
            (1 / 2 : ℝ) * (8 * electronNormUpperC p * stripBracket t * (1 / p.m_neg) *
              (1 * ‖s.fourierLagEta 0 k ξ‖ ^ 2)) := by
          calc (Real.sqrt 2 * stripBracket t) * (2 * electronNormUpperC p) *
                (Real.sqrt 2 * (1 / p.m_neg) * ‖s.fourierLagEta 0 k ξ‖ ^ 2)
              = 2 * (Real.sqrt 2 * Real.sqrt 2) * electronNormUpperC p * stripBracket t *
                  (1 / p.m_neg) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 := by ring
            _ = _ := by rw [Real.mul_self_sqrt zero_le_two]; ring
        have hp2 : (Real.sqrt 2 * stripBracket t) * (2 * electronNormUpperC p) *
              (2 * Real.sqrt 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ *
                ‖s.fourierLagPsi 0 k ξ‖ ^ 2) =
            (1 / 2 : ℝ) * (16 * electronNormUpperC p * stripBracket t *
              ((stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ * ‖s.fourierLagPsi 0 k ξ‖ ^ 2)) := by
          calc (Real.sqrt 2 * stripBracket t) * (2 * electronNormUpperC p) *
                (2 * Real.sqrt 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ *
                  ‖s.fourierLagPsi 0 k ξ‖ ^ 2)
              = 4 * (Real.sqrt 2 * Real.sqrt 2) * electronNormUpperC p * stripBracket t *
                  ((stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) := by ring
            _ = _ := by rw [Real.mul_self_sqrt zero_le_two]; ring
        have hp3 : (Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ) *
              (16 * Real.pi ^ 2 * electronNormUpperC p *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ≤
            (1 / 2 : ℝ) * (64 * Real.pi ^ 2 * electronNormUpperC p * stripBracket t *
              (stripBracket₂ (k : ℝ) ξ ^ 2 *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)) := by
          calc (Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ) *
                (16 * Real.pi ^ 2 * electronNormUpperC p *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
              ≤ (2 * stripBracket t * stripBracket₂ (k : ℝ) ξ ^ 2) *
                  (16 * Real.pi ^ 2 * electronNormUpperC p *
                    ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
                gcongr
            _ = _ := by ring
        calc (Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ) *
              (2 * electronNormUpperC p * symmNormSq (s.symmVec k ξ 0) +
                16 * Real.pi ^ 2 * electronNormUpperC p *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
            = (Real.sqrt 2 * stripBracket t) * (2 * electronNormUpperC p) *
                  (stripBracket₂ (k : ℝ) ξ * symmNormSq (s.symmVec k ξ 0)) +
                (Real.sqrt 2 * stripBracket t * stripBracket₂ (k : ℝ) ξ) *
                  (16 * Real.pi ^ 2 * electronNormUpperC p *
                    ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by ring
          _ ≤ (Real.sqrt 2 * stripBracket t) * (2 * electronNormUpperC p) *
                  (Real.sqrt 2 * (1 / p.m_neg) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
                    2 * Real.sqrt 2 * (stripBracket₂ (k : ℝ) ξ ^ 2)⁻¹ *
                      ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
                (1 / 2 : ℝ) * (64 * Real.pi ^ 2 * electronNormUpperC p * stripBracket t *
                  (stripBracket₂ (k : ℝ) ξ ^ 2 *
                    ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)) := by
                gcongr
          _ = _ := by rw [mul_add, hp1, hp2]; ring
      exact (mul_le_mul hsq_αt hv_bd (symmNormSq_nonneg _) (by positivity)).trans hbd2
  have htsum_le : (∑' k : ℤ, ∫ ξ : ℝ,
      if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) ≤
      (1 / 2 : ℝ) * ∑' k : ℤ, ∫ ξ : ℝ, g k ξ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hqt.2.1 (hg_sum.mul_left (1 / 2 : ℝ))
    rw [← integral_const_mul]
    exact integral_mono (hqt.1 k) ((hg_int k).const_mul (1 / 2 : ℝ)) (hpt k)
  have hg_tsum_eq : (∑' k : ℤ, ∫ ξ : ℝ, g k ξ) =
      wη * ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη₀‖ ^ 2 +
        wψ * ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy) hψ₁‖ ^ 2 +
        wf * ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf₁‖ ^ 2 := by
    simp_rw [hg_part]
    rw [((hη_sum.mul_left wη).add (hψ_sum.mul_left wψ)).tsum_add (hf_sum.mul_left wf),
      (hη_sum.mul_left wη).tsum_add (hψ_sum.mul_left wψ),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, ← hη_tsum, ← hψ_tsum, ← hf_tsum]
  set Nη := ‖StripSobolev.ofFun
      (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
      (memStripSobolev_const_mul _ hη₀)‖
  set Nψ := ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy) hψ₁‖
  set Nf := ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf₁‖
  have hNη_nn : 0 ≤ Nη := norm_nonneg _
  have hNψ_nn : 0 ≤ Nψ := norm_nonneg _
  have hNf_nn : 0 ≤ Nf := norm_nonneg _
  have hNη_sq : Nη ^ 2 = (1 / p.m_neg) * ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη₀‖ ^ 2 := by
    dsimp only [Nη]
    rw [electron_norm_const_sqrt_inv_iso s hη₀, mul_pow, Real.sq_sqrt (one_div_pos.2 hm).le]
  have h_final_sq :
      (stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖) ^ 2 ≤
        (electronQutC p * Real.sqrt (stripBracket t) * (Nη + Nψ + Nf)) ^ 2 := by
    rw [mul_pow, mul_pow, electronQutC_def, Real.sq_sqrt (by positivity), Real.sq_sqrt hbt.le]
    calc (stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖) ^ 2
        ≤ 2 * (stripVecL2Norm (s.helmholtzQ t) ^ 2 +
            (Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖) ^ 2) := by
          nlinarith [sq_nonneg (stripVecL2Norm (s.helmholtzQ t) -
            Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖)]
      _ = 2 * (stripVecL2Norm (s.helmholtzQ t) ^ 2 + (1 / p.m_neg) * ‖s.etaLp t‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (one_div_pos.2 hm).le]
      _ ≤ 2 * ((1 / 2 : ℝ) * ∑' k : ℤ, ∫ ξ : ℝ, g k ξ) := by
          rw [hqt.2.2]; exact mul_le_mul_of_nonneg_left htsum_le zero_le_two
      _ = 8 * electronNormUpperC p * stripBracket t * Nη ^ 2 +
            16 * electronNormUpperC p * stripBracket t * Nψ ^ 2 +
            64 * Real.pi ^ 2 * electronNormUpperC p * stripBracket t * Nf ^ 2 := by
          rw [hg_tsum_eq, hNη_sq]; dsimp only [wη, wψ, wf, Nψ, Nf]; ring
      _ ≤ (C_iso * stripBracket t) * Nη ^ 2 + (C_iso * stripBracket t) * Nψ ^ 2 +
            (C_iso * stripBracket t) * Nf ^ 2 := by
          dsimp only [C_iso]
          have hbt_nn := hbt.le
          have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
          have hU_nn := hU.le
          gcongr <;> linarith
      _ = C_iso * stripBracket t * (Nη ^ 2 + Nψ ^ 2 + Nf ^ 2) := by ring
      _ ≤ C_iso * stripBracket t * (Nη + Nψ + Nf) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg hNη_nn hNψ_nn, mul_nonneg hNη_nn hNf_nn,
            mul_nonneg hNψ_nn hNf_nn]
  exact le_of_sq_le_sq h_final_sq
    (mul_nonneg (mul_nonneg (electronQutC_pos p).le (Real.sqrt_nonneg _)) (by positivity))

/-- Combined statement of Theorem `\ref{eepth:uqp}` (`\eqref{eepfl:pux}`–`\eqref{eepfl:qut}`)
valid for all `t : ℝ`. -/
theorem electron_uqp (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 1 2 (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 1 2 (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev (-(1 / 2 : ℝ)) 0 (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    (‖(s.helmholtzP t).1‖ + ‖s.phiLp t‖ ≤
      electronPuxC p *
        (Real.sqrt p.m_neg / Real.sqrt (stripBracket t) *
            (‖StripAnisoSobolev.ofFun
                (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
                (memStripAnisoSobolev_const_mul _
                  (memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (0 : ℝ))
                    (by norm_num) (by norm_num) hη))‖ +
              ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
                (memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (1 / 2 : ℝ))
                  (by norm_num) (by norm_num)
                  (electron_memStripAnisoSobolev_initSum s hη hω))‖) +
          (1 / stripBracket t) *
            ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
              (memStripAnisoSobolev_mono (r₁ := (-1 : ℝ)) (s₁ := (1 : ℝ))
                (by norm_num) (by norm_num)
                (electron_memStripAnisoSobolev_initSum s hη hω))‖ +
          Real.sqrt p.m_neg / Real.sqrt (stripBracket t) *
            ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy)
              (memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (-1 : ℝ))
                le_rfl (by norm_num) hψ)‖)) ∧
    (‖(s.helmholtzP t).2‖ ≤
      electronPuyC p *
        (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) *
            (‖StripAnisoSobolev.ofFun
                (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
                (memStripAnisoSobolev_const_mul _
                  (memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (1 : ℝ))
                    (by norm_num) (by norm_num) hη))‖ +
              ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
                (memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (3 / 2 : ℝ))
                  (by norm_num) (by norm_num)
                  (electron_memStripAnisoSobolev_initSum s hη hω))‖) +
          (1 / stripBracket t ^ 2) *
            ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
              (memStripAnisoSobolev_mono (r₁ := (-1 : ℝ)) (s₁ := (2 : ℝ))
                (by norm_num) (by norm_num)
                (electron_memStripAnisoSobolev_initSum s hη hω))‖ +
          Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) *
            ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy)
              (memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (0 : ℝ))
                le_rfl le_rfl hψ)‖)) ∧
    (stripVecL2Norm (s.helmholtzQ t) + Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖ ≤
      electronQutC p * Real.sqrt (stripBracket t) *
        (‖StripSobolev.ofFun
            (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
            (memStripSobolev_const_mul _
              (memStripAnisoSobolev_to_iso (s' := (0 : ℝ))
                (by norm_num) (by norm_num) (by norm_num) hη))‖ +
          ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (-1 : ℝ))
              (by norm_num) (by norm_num) (by norm_num) hψ)‖ +
          ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (1 : ℝ)) le_rfl (by norm_num) (by norm_num)
              (electron_memStripAnisoSobolev_initSum s hη hω))‖)) :=
  ⟨electron_uqp_pux p s havg_eta havg_psi havg_omega hη hω hψ t,
   electron_uqp_puy p s havg_eta havg_psi havg_omega hη hω hψ t,
   electron_uqp_qut p s havg_eta havg_psi havg_omega hη hω hψ t⟩

/-- Remark 1.2 negative-order Sobolev `H^{-r}` extension of `\eqref{eepfl:qut}` for all `0 ≤ r`. -/
theorem electron_uqp_qut_negSobolev_of_nonneg (p : ElectronParams)
    (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 1 2 (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 1 2 (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev (-(1 / 2 : ℝ)) 0 (stripInitDivC s.ux s.uy))
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    Real.sqrt (‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.helmholtzQ t).1‖ ^ 2 +
        ‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.helmholtzQ t).2‖ ^ 2) +
      Real.sqrt (1 / p.m_neg) * ‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.etaLp t)‖ ≤
      electronQutC p * Real.sqrt (stripBracket t) *
        (‖StripSobolev.ofFun
            (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
            (memStripSobolev_const_mul _
              (memStripAnisoSobolev_to_iso (s' := (0 : ℝ))
                (by norm_num) (by norm_num) (by norm_num) hη))‖ +
          ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (-1 : ℝ))
              (by norm_num) (by norm_num) (by norm_num) hψ)‖ +
          ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (1 : ℝ)) le_rfl (by norm_num) (by norm_num)
              (electron_memStripAnisoSobolev_initSum s hη hω))‖) := by
  have hq1 := norm_lpToStripSobolevCLM_le (by linarith : -r ≤ 0) (s.helmholtzQ t).1
  have hq2 := norm_lpToStripSobolevCLM_le (by linarith : -r ≤ 0) (s.helmholtzQ t).2
  have hη_bd := norm_lpToStripSobolevCLM_le (by linarith : -r ≤ 0) (s.etaLp t)
  have hq_sq : Real.sqrt (‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.helmholtzQ t).1‖ ^ 2 +
      ‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.helmholtzQ t).2‖ ^ 2) ≤
      stripVecL2Norm (s.helmholtzQ t) := by
    rw [stripVecL2Norm_apply]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (norm_nonneg _) hq1 2
    · exact pow_le_pow_left₀ (norm_nonneg _) hq2 2
  have hη_mul : Real.sqrt (1 / p.m_neg) *
      ‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.etaLp t)‖ ≤
      Real.sqrt (1 / p.m_neg) * ‖s.etaLp t‖ :=
    mul_le_mul_of_nonneg_left hη_bd (Real.sqrt_nonneg _)
  exact (add_le_add hq_sq hη_mul).trans
    (electron_uqp_qut p s havg_eta havg_psi havg_omega hη hω hψ t)

/-- Remark 1.2 negative-order Sobolev `H^{-r}` extension of `\eqref{eepfl:qut}` for `1 / 2 < r`. -/
theorem electron_uqp_qut_negSobolev (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 1 2 (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 1 2 (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev (-(1 / 2 : ℝ)) 0 (stripInitDivC s.ux s.uy))
    {r : ℝ} (hr : 1 / 2 < r) (t : ℝ) :
    Real.sqrt (‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.helmholtzQ t).1‖ ^ 2 +
        ‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.helmholtzQ t).2‖ ^ 2) +
      Real.sqrt (1 / p.m_neg) * ‖lpToStripSobolevCLM (by linarith : -r ≤ 0) (s.etaLp t)‖ ≤
      electronQutC p * Real.sqrt (stripBracket t) *
        (‖StripSobolev.ofFun
            (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
            (memStripSobolev_const_mul _
              (memStripAnisoSobolev_to_iso (s' := (0 : ℝ))
                (by norm_num) (by norm_num) (by norm_num) hη))‖ +
          ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (-1 : ℝ))
              (by norm_num) (by norm_num) (by norm_num) hψ)‖ +
          ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy)
            (memStripAnisoSobolev_to_iso (s' := (1 : ℝ)) le_rfl (by norm_num) (by norm_num)
              (electron_memStripAnisoSobolev_initSum s hη hω))‖) :=
  electron_uqp_qut_negSobolev_of_nonneg p s havg_eta havg_psi havg_omega hη hω hψ
    (by linarith : 0 ≤ r) t

end GrowthAndRemark

end Papers.arxiv_2401_17102

end
