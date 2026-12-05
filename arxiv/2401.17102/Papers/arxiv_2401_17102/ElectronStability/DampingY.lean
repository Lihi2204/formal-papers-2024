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

public import Papers.arxiv_2401_17102.ElectronStability.Helpers

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Electron Vertical Inviscid Damping (`\eqref{eepfl:puy}`)

This module proves the global-in-time `⟨t⟩^{-3/2}` / `⟨t⟩^{-2}` decay estimate
`\eqref{eepfl:puy}` for `‖(s.helmholtzP t).2‖` in `ElectronLinearizedSolution`.

## Main declarations

* `Papers.«arxiv-2401.17102».electron_uqp_puy`: global-in-time decay estimate
  `\eqref{eepfl:puy}` for `P[u_-]^y(t)`.

## Source correspondence

* Section 1 (`\label{se:1}`), Theorem `\ref{eepth:uqp}` eq. `\eqref{eepfl:puy}`, and
  Section 4 (`\label{se:4}`) ↔ `electron_uqp_puy`.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology Interval

section VerticalDamping

private lemma sum_sq_le_sq_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

private lemma sum_sq_three_le_sq_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

private lemma integral_add4_const_mul {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hf₃ : Integrable f₃ volume) (hf₄ : Integrable f₄ volume) (w₁ w₂ w₃ w₄ : ℝ) :
    ∫ ξ : ℝ, w₁ * f₁ ξ + w₂ * f₂ ξ + w₃ * f₃ ξ + w₄ * f₄ ξ =
      w₁ * (∫ ξ : ℝ, f₁ ξ) + w₂ * (∫ ξ : ℝ, f₂ ξ) +
        w₃ * (∫ ξ : ℝ, f₃ ξ) + w₄ * (∫ ξ : ℝ, f₄ ξ) := by
  have h1 := hf₁.const_mul w₁
  have h2 := hf₂.const_mul w₂
  have h3 := hf₃.const_mul w₃
  have h4 := hf₄.const_mul w₄
  have h12 : Integrable (fun ξ ↦ w₁ * f₁ ξ + w₂ * f₂ ξ) volume := h1.add h2
  have h123 : Integrable (fun ξ ↦ w₁ * f₁ ξ + w₂ * f₂ ξ + w₃ * f₃ ξ) volume := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma dampingY_final_sq {lhs rhs C_sym A B C : ℝ}
    (hC_sym : 0 ≤ C_sym) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h_le : lhs ^ 2 ≤ 16 * B ^ 2 + C_sym * rhs + C_sym * C ^ 2)
    (hrhs : rhs ≤ A ^ 2) :
    lhs ^ 2 ≤ (Real.sqrt (16 + C_sym) * (A + B + C)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have h1 : 16 * B ^ 2 + C_sym * rhs + C_sym * C ^ 2 ≤
      16 * B ^ 2 + C_sym * A ^ 2 + C_sym * C ^ 2 := by gcongr
  have h2 : 16 * B ^ 2 + C_sym * A ^ 2 + C_sym * C ^ 2 ≤
      (16 + C_sym) * (A ^ 2 + B ^ 2 + C ^ 2) := by
    nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
  have h3 := sum_sq_three_le_sq_sum hA hB hC
  nlinarith

/-- Solenoidal vertical velocity decay `\eqref{eepfl:puy}` for the linearized electron
Euler–Poisson system (`t : ℝ`). -/
theorem electron_uqp_puy (p : ElectronParams) (s : ElectronLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (hη : MemStripAnisoSobolev 1 2 (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev 1 2 (stripInitOmegaC s.ux s.uy))
    (hψ : MemStripAnisoSobolev (-(1 / 2 : ℝ)) 0 (stripInitDivC s.ux s.uy))
    (t : ℝ) :
    ‖(s.helmholtzP t).2‖ ≤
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
                le_rfl le_rfl hψ)‖) := by
  have hm := p.hm_neg
  have hpi := Real.pi_pos
  have hbt := stripBracket_pos t
  have hU := electronNormUpperC_pos p
  have hzero := s.zero_x_mean_of_div_curl havg_eta havg_psi havg_omega
  have hfn := s.helmholtz_normSq_formulas t
  have hsum12 := electron_memStripAnisoSobolev_initSum s hη hω
  have hη₁ := memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (1 : ℝ))
    (by norm_num) (by norm_num) hη
  have hsum_32 := memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (3 / 2 : ℝ))
    (by norm_num) (by norm_num) hsum12
  have hsum_2 := memStripAnisoSobolev_mono (r₁ := (-1 : ℝ)) (s₁ := (2 : ℝ))
    (by norm_num) (by norm_num) hsum12
  have hψ₀ := memStripAnisoSobolev_mono (r₁ := -(1 / 2 : ℝ)) (s₁ := (0 : ℝ))
    le_rfl le_rfl hψ
  obtain ⟨hη_int, hη_sum, hη_tsum⟩ := electron_aniso_eta_data s hη₁
  obtain ⟨hsh_int, hsh_sum, hsh_tsum⟩ := electron_aniso_sum_data s hsum_32
  obtain ⟨hs2_int, hs2_sum, hs2_tsum⟩ := electron_aniso_sum_data s hsum_2
  obtain ⟨hψ_int, hψ_sum, hψ_tsum⟩ := electron_aniso_psi_data s hψ₀
  set C_sym : ℝ := (16 + 128 * Real.pi ^ 2) * electronNormUpperC p
  set w₁ : ℝ := 16 * (1 / stripBracket t ^ 4)
  set w₂ : ℝ := C_sym * (1 / stripBracket t ^ 3)
  set w₃ : ℝ := C_sym * (p.m_neg / stripBracket t ^ 3)
  let f : ℤ → ℝ → ℝ := fun k ξ ↦ if k = 0 then 0 else
    ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagOmega t k ξ‖ ^ 2
  let g₁ : ℤ → ℝ → ℝ := fun k ξ ↦
    w₁ * (stripBracket (k : ℝ) ^ (2 * (-1 : ℝ)) * stripBracket ξ ^ (2 * (2 : ℝ)) *
      ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
  let g₂ : ℤ → ℝ → ℝ := fun k ξ ↦
    w₂ * (stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) * stripBracket ξ ^ (2 * (1 : ℝ)) *
      ‖s.fourierLagEta 0 k ξ‖ ^ 2)
  let g₃ : ℤ → ℝ → ℝ := fun k ξ ↦
    w₃ * (stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) * stripBracket ξ ^ (2 * (3 / 2 : ℝ)) *
      ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
  let g₄ : ℤ → ℝ → ℝ := fun k ξ ↦
    w₃ * (stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) * stripBracket ξ ^ (2 * (0 : ℝ)) *
      ‖s.fourierLagPsi 0 k ξ‖ ^ 2)
  let g : ℤ → ℝ → ℝ := fun k ξ ↦ g₁ k ξ + g₂ k ξ + g₃ k ξ + g₄ k ξ
  have hf_nn : ∀ k ξ, 0 ≤ f k ξ := fun k ξ ↦ by dsimp [f]; split_ifs <;> positivity
  have hg_int : ∀ k : ℤ, Integrable (g k) volume := fun k ↦
    (((hs2_int k).const_mul w₁).add ((hη_int k).const_mul w₂)).add
      ((hsh_int k).const_mul w₃) |>.add ((hψ_int k).const_mul w₃)
  have hg_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, g k ξ) := by
    refine (((hs2_sum.mul_left w₁).add (hη_sum.mul_left w₂)).add
      (hsh_sum.mul_left w₃)).add (hψ_sum.mul_left w₃) |>.congr fun k ↦ ?_
    dsimp only [g, g₁, g₂, g₃, g₄]
    exact (integral_add4_const_mul (hs2_int k) (hη_int k) (hsh_int k) (hψ_int k) w₁ w₂ w₃ w₃).symm
  have hpt : ∀ k ξ, f k ξ ≤ g k ξ := fun k ξ ↦ by
    by_cases hk : k = 0
    · subst hk; simp only [f, ite_true, g, g₁, g₂, g₃, g₄]
      have hw1 : 0 ≤ w₁ := by positivity
      have hw2 : 0 ≤ w₂ := by positivity
      have hw3 : 0 ≤ w₃ := by positivity
      have hb0 : 0 ≤ stripBracket ((0 : ℤ) : ℝ) := (stripBracket_pos _).le
      have hbξ : 0 ≤ stripBracket ξ := (stripBracket_pos _).le
      positivity
    · simp only [f, hk, ite_false]
      have hα := stripAlpha_pos t hk ξ
      have hbk := stripBracket_pos (k : ℝ)
      have hbξ := stripBracket_pos ξ
      have hω_eq : s.fourierLagOmega t k ξ =
          (s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) - s.fourierLagEta t k ξ :=
        eq_sub_of_add_eq (s.fourierLagEta_add_omega_eq t k ξ)
      have hω_sq : ‖s.fourierLagOmega t k ξ‖ ^ 2 ≤
          2 * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 +
            2 * ‖s.fourierLagEta t k ξ‖ ^ 2 := by
        rw [hω_eq]
        have htri : ‖(s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) - s.fourierLagEta t k ξ‖ ≤
            ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ + ‖s.fourierLagEta t k ξ‖ :=
          norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ -
          ‖s.fourierLagEta t k ξ‖)]
      have h1 : ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
          (2 * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ≤ g₁ k ξ := by
        have hsqd := sq_div_stripAlpha_sq_le hk t ξ
        have hb1 : stripBracket (k : ℝ) ^ (2 * (-1 : ℝ)) = (stripBracket (k : ℝ) ^ 2)⁻¹ := by
          rw [show (2 * (-1 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
            zpow_neg, zpow_two, ← sq]
        have hb2 : stripBracket ξ ^ (2 * (2 : ℝ)) = stripBracket ξ ^ 4 := by norm_num
        dsimp only [g₁, w₁]
        rw [hb1, hb2]
        calc ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
              (2 * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2)
            ≤ (8 * stripBracket ξ ^ 4 / (stripBracket t ^ 4 * stripBracket (k : ℝ) ^ 2)) *
                (2 * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
              gcongr
          _ = 16 * (1 / stripBracket t ^ 4) *
                ((stripBracket (k : ℝ) ^ 2)⁻¹ * stripBracket ξ ^ 4 *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
              field_simp [hbt.ne', hbk.ne']; ring
      have hη_v := electron_fourierLagEta_normSq_le_symmVec p s hk ξ t
      have hsq32 := sq_div_stripAlpha_three_halves_le hk t ξ
      have hcoeff : ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
            (2 * (p.m_neg * Real.sqrt (stripAlpha t k ξ))) =
          2 * p.m_neg * ((k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) := by
        have hsq : Real.sqrt (stripAlpha t k ξ) ≠ 0 := (Real.sqrt_pos.2 hα).ne'
        have hrw : Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ) ^ 2 =
            1 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) := by
          rw [div_eq_div_iff (pow_ne_zero 2 hα.ne') (mul_ne_zero hα.ne' hsq)]
          calc Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))
              = stripAlpha t k ξ * (Real.sqrt (stripAlpha t k ξ)) ^ 2 := by ring
            _ = stripAlpha t k ξ * stripAlpha t k ξ := by rw [Real.sq_sqrt hα.le]
            _ = 1 * (stripAlpha t k ξ) ^ 2 := by ring
        calc ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
              (2 * (p.m_neg * Real.sqrt (stripAlpha t k ξ)))
            = 2 * p.m_neg * ((k : ℝ) ^ 2 *
                (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ) ^ 2)) := by ring
          _ = _ := by rw [hrw]; ring
      have hv_bd := electron_symmVec_normSq_le p s hk ξ t
      have hv0_bd := electron_symmNormSq_zero_le p s hk ξ
      have hsym_bd : symmNormSq (s.symmVec k ξ t) ≤
          2 * electronNormUpperC p * (1 / p.m_neg) * stripBracket ξ ^ (-1 : ℝ) *
            ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
          2 * electronNormUpperC p * stripBracket ξ ^ (-3 : ℝ) *
            ‖s.fourierLagPsi 0 k ξ‖ ^ 2 +
          16 * Real.pi ^ 2 * electronNormUpperC p *
            ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
        calc symmNormSq (s.symmVec k ξ t)
            ≤ 2 * electronNormUpperC p * symmNormSq (s.symmVec k ξ 0) +
                16 * Real.pi ^ 2 * electronNormUpperC p *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := hv_bd
          _ ≤ 2 * electronNormUpperC p *
                  ((1 / p.m_neg) * stripBracket ξ ^ (-1 : ℝ) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
                    stripBracket ξ ^ (-3 : ℝ) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) +
                16 * Real.pi ^ 2 * electronNormUpperC p *
                  ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
              gcongr
          _ = _ := by ring
      have h2_v : ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * (2 * ‖s.fourierLagEta t k ξ‖ ^ 2) ≤
          8 * p.m_neg * (stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ))) *
            symmNormSq (s.symmVec k ξ t) := by
        calc ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * (2 * ‖s.fourierLagEta t k ξ‖ ^ 2)
            ≤ ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
                (2 * (p.m_neg * Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t))) := by
              gcongr
          _ = (((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
                (2 * (p.m_neg * Real.sqrt (stripAlpha t k ξ)))) *
                symmNormSq (s.symmVec k ξ t) := by ring
          _ = 2 * p.m_neg * ((k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) *
                symmNormSq (s.symmVec k ξ t) := by rw [hcoeff]
          _ ≤ 2 * p.m_neg * (4 * stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ))) *
                symmNormSq (s.symmVec k ξ t) := by
              have hs_nn := symmNormSq_nonneg (s.symmVec k ξ t)
              gcongr
          _ = _ := by ring
      have hbk_inv : stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) = (stripBracket (k : ℝ))⁻¹ := by
        rw [show (2 * (-(1 / 2 : ℝ))) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      have hbξ_2 : stripBracket ξ ^ (2 * (1 : ℝ)) = stripBracket ξ ^ 2 := by norm_num
      have hbξ_3 : stripBracket ξ ^ (2 * (3 / 2 : ℝ)) = stripBracket ξ ^ 3 := by norm_num
      have hbξ_0 : stripBracket ξ ^ (2 * (0 : ℝ)) = 1 := by norm_num
      have h_rhs :
          8 * p.m_neg * (stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ))) *
            (2 * electronNormUpperC p * (1 / p.m_neg) * stripBracket ξ ^ (-1 : ℝ) *
                ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
              2 * electronNormUpperC p * stripBracket ξ ^ (-3 : ℝ) *
                ‖s.fourierLagPsi 0 k ξ‖ ^ 2 +
              16 * Real.pi ^ 2 * electronNormUpperC p *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ≤
          g₂ k ξ + g₃ k ξ + g₄ k ξ := by
        have hterm1 :
            8 * p.m_neg * (stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ))) *
              (2 * electronNormUpperC p * (1 / p.m_neg) * stripBracket ξ ^ (-1 : ℝ) *
                ‖s.fourierLagEta 0 k ξ‖ ^ 2) =
            (16 * electronNormUpperC p) * (1 / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * stripBracket ξ ^ 2 * ‖s.fourierLagEta 0 k ξ‖ ^ 2) := by
          rw [Real.rpow_neg_one]
          field_simp [hm.ne', hbt.ne', hbk.ne', hbξ.ne']
          ring
        have hterm2 :
            8 * p.m_neg * (stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ))) *
              (2 * electronNormUpperC p * stripBracket ξ ^ (-3 : ℝ) *
                ‖s.fourierLagPsi 0 k ξ‖ ^ 2) =
            (16 * electronNormUpperC p) * (p.m_neg / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * 1 * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) := by
          rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
          norm_cast
          field_simp [hbt.ne', hbk.ne', hbξ.ne']
          ring
        have hterm3 :
            8 * p.m_neg * (stripBracket ξ ^ 3 / (stripBracket t ^ 3 * stripBracket (k : ℝ))) *
              (16 * Real.pi ^ 2 * electronNormUpperC p *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) =
            (128 * Real.pi ^ 2 * electronNormUpperC p) * (p.m_neg / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * stripBracket ξ ^ 3 *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
          field_simp [hbt.ne', hbk.ne']
          ring
        simp only [mul_add]
        rw [hterm1, hterm2, hterm3]
        dsimp only [g₂, g₃, g₄, w₂, w₃]
        rw [hbk_inv, hbξ_0, hbξ_2, hbξ_3]
        have hc1 : 16 * electronNormUpperC p ≤ C_sym := by
          dsimp only [C_sym]
          rw [show (16 + 128 * Real.pi ^ 2) * electronNormUpperC p =
            16 * electronNormUpperC p + 128 * Real.pi ^ 2 * electronNormUpperC p by ring]
          exact le_add_of_nonneg_right (by positivity)
        have hc2 : 128 * Real.pi ^ 2 * electronNormUpperC p ≤ C_sym := by
          dsimp only [C_sym]
          rw [show (16 + 128 * Real.pi ^ 2) * electronNormUpperC p =
            16 * electronNormUpperC p + 128 * Real.pi ^ 2 * electronNormUpperC p by ring]
          exact le_add_of_nonneg_left (by positivity)
        have hle1 : (16 * electronNormUpperC p) * (1 / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * stripBracket ξ ^ 2 * ‖s.fourierLagEta 0 k ξ‖ ^ 2) ≤
            C_sym * (1 / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * stripBracket ξ ^ 2 * ‖s.fourierLagEta 0 k ξ‖ ^ 2) := by
          gcongr
        have hle2 : (16 * electronNormUpperC p) * (p.m_neg / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * 1 * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) ≤
            C_sym * (p.m_neg / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * 1 * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) := by
          gcongr
        have hle3 :
            (128 * Real.pi ^ 2 * electronNormUpperC p) * (p.m_neg / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * stripBracket ξ ^ 3 *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ≤
            C_sym * (p.m_neg / stripBracket t ^ 3) *
              ((stripBracket (k : ℝ))⁻¹ * stripBracket ξ ^ 3 *
                ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
          gcongr
        linarith
      have h2_all := h2_v.trans (mul_le_mul_of_nonneg_left hsym_bd (by positivity)) |>.trans h_rhs
      have hsplit : ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagOmega t k ξ‖ ^ 2 ≤
          ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
              (2 * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) +
            ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * (2 * ‖s.fourierLagEta t k ξ‖ ^ 2) := by
        have hnn : 0 ≤ (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2 := by positivity
        calc ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) * ‖s.fourierLagOmega t k ξ‖ ^ 2
            ≤ ((k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2) *
                (2 * ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 +
                  2 * ‖s.fourierLagEta t k ξ‖ ^ 2) := by gcongr
          _ = _ := by ring
      dsimp only [g]
      linarith
  have hm_f : ∀ k : ℤ, AEStronglyMeasurable (f k) volume := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [f, aestronglyMeasurable_const]
    · simp only [f, hk, ite_false]
      exact ((continuous_const.div ((electron_continuous_stripAlpha_xi t k).pow 2) fun ξ ↦
          pow_ne_zero 2 (stripAlpha_pos t hk ξ).ne').mul
        ((s.continuous_fourierLagOmega t k).norm.pow 2)).aestronglyMeasurable
  have hc := tsum_integral_mono_of_nonneg hf_nn hpt hm_f hg_int hg_sum
  have hp2_tsum : ‖(s.helmholtzP t).2‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, f k ξ := by
    rw [hfn.2.2.2.2.1]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagOmega t 0 ξ = 0 := fun ξ ↦ (hzero.1 t ξ).2.1
      simp_rw [h0, f]
      simp
    · simp only [f, hk, ite_false]
  have hg_tsum_eq : (∑' k : ℤ, ∫ ξ : ℝ, g k ξ) =
      w₁ * ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hsum_2‖ ^ 2 +
        w₂ * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη₁‖ ^ 2 +
        w₃ * ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hsum_32‖ ^ 2 +
        w₃ * ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ₀‖ ^ 2 := by
    have hg_part : ∀ k : ℤ, ∫ ξ : ℝ, g k ξ =
        w₁ * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (-1 : ℝ)) * stripBracket ξ ^ (2 * (2 : ℝ)) *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) +
        w₂ * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) *
          stripBracket ξ ^ (2 * (1 : ℝ)) * ‖s.fourierLagEta 0 k ξ‖ ^ 2) +
        w₃ * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) *
          stripBracket ξ ^ (2 * (3 / 2 : ℝ)) *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) +
        w₃ * (∫ ξ : ℝ, stripBracket (k : ℝ) ^ (2 * (-(1 / 2 : ℝ))) *
          stripBracket ξ ^ (2 * (0 : ℝ)) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) := fun k ↦ by
      dsimp only [g, g₁, g₂, g₃, g₄]
      exact integral_add4_const_mul (hs2_int k) (hη_int k) (hsh_int k) (hψ_int k) w₁ w₂ w₃ w₃
    simp_rw [hg_part]
    rw [((hs2_sum.mul_left w₁).add (hη_sum.mul_left w₂)).add (hsh_sum.mul_left w₃) |>.tsum_add
        (hψ_sum.mul_left w₃),
      ((hs2_sum.mul_left w₁).add (hη_sum.mul_left w₂)).tsum_add (hsh_sum.mul_left w₃),
      (hs2_sum.mul_left w₁).tsum_add (hη_sum.mul_left w₂),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      ← hs2_tsum, ← hη_tsum, ← hsh_tsum, ← hψ_tsum]
  set Nη := ‖StripAnisoSobolev.ofFun
      (fun q ↦ (Real.sqrt (1 / p.m_neg) : ℂ) * stripInitEtaC s.eta q)
      (memStripAnisoSobolev_const_mul _ hη₁)‖
  set Nh := ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hsum_32‖
  set N2 := ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hsum_2‖
  set Nψ := ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ₀‖
  have hNη_sq : (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nη) ^ 2 =
      (1 / stripBracket t ^ 3) * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη₁‖ ^ 2 := by
    dsimp only [Nη]
    rw [electron_norm_const_sqrt_inv_aniso s hη₁, mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hm.le, Real.sq_sqrt hbt.le, Real.sq_sqrt (one_div_pos.2 hm).le]
    field_simp [hm.ne', hbt.ne']
  have hNh_sq : (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nh) ^ 2 =
      (p.m_neg / stripBracket t ^ 3) * Nh ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hbt.le]
    ring
  have hN2_sq : ((1 / stripBracket t ^ 2) * N2) ^ 2 = (1 / stripBracket t ^ 4) * N2 ^ 2 := by
    ring
  have hNψ_sq : (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nψ) ^ 2 =
      (p.m_neg / stripBracket t ^ 3) * Nψ ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hbt.le]
    ring
  set A : ℝ := Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * (Nη + Nh)
  set B : ℝ := (1 / stripBracket t ^ 2) * N2
  set C : ℝ := Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nψ
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hC_sym_nn : 0 ≤ C_sym := by positivity
  have hAB_sq :
      (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nη) ^ 2 +
        (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nh) ^ 2 ≤ A ^ 2 := by
    dsimp only [A]
    rw [mul_pow, mul_pow, mul_pow, ← mul_add]
    exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_add (norm_nonneg _) (norm_nonneg _))
      (by positivity)
  have h_le : ‖(s.helmholtzP t).2‖ ^ 2 ≤
      16 * B ^ 2 +
        C_sym *
          ((Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nη) ^ 2 +
            (Real.sqrt p.m_neg / (stripBracket t * Real.sqrt (stripBracket t)) * Nh) ^ 2) +
        C_sym * C ^ 2 := by
    calc ‖(s.helmholtzP t).2‖ ^ 2
        ≤ ∑' k : ℤ, ∫ ξ : ℝ, g k ξ := by rw [hp2_tsum]; exact hc.2.2
      _ = 16 * ((1 / stripBracket t ^ 4) * N2 ^ 2) +
            C_sym * ((1 / stripBracket t ^ 3) *
              ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη₁‖ ^ 2) +
            C_sym * ((p.m_neg / stripBracket t ^ 3) * Nh ^ 2) +
            C_sym * ((p.m_neg / stripBracket t ^ 3) * Nψ ^ 2) := by
          rw [hg_tsum_eq]; dsimp only [w₁, w₂, w₃, Nh, N2, Nψ]; ring
      _ = _ := by
          rw [← hNη_sq, ← hNh_sq, ← hN2_sq, ← hNψ_sq]; ring
  have h_final_sq : ‖(s.helmholtzP t).2‖ ^ 2 ≤ (electronPuyC p * (A + B + C)) ^ 2 := by
    rw [electronPuyC_def]
    exact dampingY_final_sq hC_sym_nn hA_nn hB_nn hC_nn h_le hAB_sq
  exact le_of_sq_le_sq h_final_sq (mul_nonneg (electronPuyC_pos p).le (by positivity))

end VerticalDamping

end Papers.arxiv_2401_17102

end
