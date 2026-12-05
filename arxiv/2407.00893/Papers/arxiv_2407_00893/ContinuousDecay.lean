module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00893.ContinuousBarriers
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuous Mittag-Leffler Decay for Time-Dependent Fractional Equations

Formalizes Sections 1–2 of Wen Dong and Dongling Wang, *Mittag-Leffler stability of complete
monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*,
arXiv:2407.00893, under standard Lean axioms.

## Main declarations
- `homogeneous_fode_lower`, `homogeneous_fode_upper`, `homogeneous_fode_decay`: homogeneous decay.
- `nonhomogeneous_fode_upper_ineq`, `nonhomogeneous_fode_upper`,
  `not_nonhomogeneous_fode_lower_unconditional`, `nonhomogeneous_fode_lower_of_threshold`,
  `nonhomogeneous_fode_lower_of_sublinear_large_init`, `nonhomogeneous_fode_lower_of_nonneg_source`,
  `nonhomogeneous_fode_decay_of_sublinear_large_init`, `nonhomogeneous_fode_decay_of_nonneg_source`:
  nonhomogeneous FODE bounds, erratum counterexample, and repaired two-sided bounds.
- `lp_norm_rpow_eq_integral`, `lp_pde_decay_of_measure`, `nonhomogeneous_pde_decay`,
  `nonhomogeneous_pde_decay_global_coercive`, `continuousComparison_witness`,
  `nonhomogeneous_fode_decay_witness`, `nonhomogeneous_pde_decay_witness`:
  $L^s(\Omega)$ PDE decay and non-vacuity benchmarks.

## Source correspondence & errata (`CM-preserving_final.tex`, Sections 1–2)
Eq. `\eqref{fode}`, Lemma `\ref{l-c-decay}`, Theorem `\ref{t-nonli-f}`, Eqs. `\eqref{pde_f}`,
`\eqref{str-ass1}`, `\eqref{f_esti}`, Corollary `\ref{c-decay-f-N}`.
Theorem `\ref{t-nonli-f}` lower bound fails for arbitrary $\varphi_0 > 0$, $\gamma > 0$, $K > 0$
(line 201 overwrites $\varphi_0^\gamma$ and divides by $1-\gamma$ at $\gamma=1$); its upper bound
holds unconditionally, and the lower bound is repaired under the initial-datum threshold or
$f \ge 0$. Corollary `\ref{c-decay-f-N}` lines 318/326/331 omit $C_N$ from `\eqref{str-ass1}`
(giving effective rate $\nu / C_N$) and line 329 splits $\|u(t)\|_{L^s}=0$ without proving the
zero-point Caputo sign inequality (supplied via `caputoDeriv_nonpos_of_nonneg_of_eq_zero`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_00893

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ c := by rw [ae_iff]; simp

/-! ### Homogeneous and Nonhomogeneous Fractional ODE Decay -/

section FODEDecay

private lemma fode_lower_core {α β γ ν K φ₀ : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hK : 0 ≤ K)
    (hφ₀ : 0 < φ₀) (hφ0 : φ 0 = φ₀) (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (h_case : K = 0 ∨ (K ≤ ν * φ₀ ^ γ ∧ 4 * ν * Real.Gamma (1 - α) ≤ φ₀ ^ (1 - γ)))
    (hφ_sup : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      -K * t ^ β / (t + 1) ^ (α + β) ≤ caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t := by
  have hp : 0 < α + β := by linarith
  have hq : 0 < (α + β) / γ := div_pos hp hγ
  have hG1β : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  have hG1αβ : 0 < Real.Gamma (1 + α + β) := Real.Gamma_pos_of_pos (by linarith)
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let R : ℝ := Real.Gamma (1 + β) / (Real.Gamma (1 + α + β) * Real.Gamma (1 - α))
  have hR : 0 < R := by positivity
  let C_star : ℝ := min (R ^ (1 / γ)) (1 / 2)
  have hC_pos : 0 < C_star := lt_min (Real.rpow_pos_of_pos hR _) (by norm_num)
  have hC_le_half : C_star ≤ 1 / 2 := min_le_right _ _
  have hC_rpow : C_star ^ γ ≤ R := by
    have h2 := Real.rpow_le_rpow hC_pos.le (min_le_left _ _ : C_star ≤ R ^ (1 / γ)) hγ.le
    rwa [← Real.rpow_mul hR.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
  let c₁ : ℝ := 2 * ν * φ₀ ^ γ * Real.Gamma (1 + β) / Real.Gamma (1 + α + β)
  have hc₁ : 0 < c₁ := by have := Real.rpow_pos_of_pos hφ₀ γ; positivity
  let eps : ℝ := ((1 - C_star) * φ₀ ^ (1 - γ) * Real.Gamma (1 + α + β) /
    (2 * ν * Real.Gamma (1 + β))) ^ (1 / (α + β))
  have h1C_pos : 0 < 1 - C_star := by linarith
  have heps : 0 < eps := by have := Real.rpow_pos_of_pos hφ₀ (1 - γ); positivity
  have heps_pow : eps ^ (α + β) =
      (1 - C_star) * φ₀ ^ (1 - γ) * Real.Gamma (1 + α + β) / (2 * ν * Real.Gamma (1 + β)) := by
    have hφ_nn' : 0 ≤ φ₀ ^ (1 - γ) := Real.rpow_nonneg hφ₀.le (1 - γ)
    dsimp only [eps]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne',
      Real.rpow_one]
  have hrem_eq : φ₀ - c₁ * eps ^ (α + β) = C_star * φ₀ := by
    have hφ_split : φ₀ ^ γ * φ₀ ^ (1 - γ) = φ₀ := by
      rw [← Real.rpow_add hφ₀, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
    dsimp only [c₁]; rw [heps_pow]
    rw [show φ₀ - (2 * ν * φ₀ ^ γ * Real.Gamma (1 + β) / Real.Gamma (1 + α + β)) *
        ((1 - C_star) * φ₀ ^ (1 - γ) * Real.Gamma (1 + α + β) / (2 * ν * Real.Gamma (1 + β))) =
        φ₀ - (1 - C_star) * (φ₀ ^ γ * φ₀ ^ (1 - γ)) by
      field_simp [hν.ne', hG1β.ne', hG1αβ.ne'], hφ_split]; ring
  have hrem_pos : 0 < φ₀ - c₁ * eps ^ (α + β) := by rw [hrem_eq]; exact mul_pos hC_pos hφ₀
  let u : ℝ → ℝ := subBarrier φ₀ c₁ eps (α + β) ((α + β) / γ)
  obtain ⟨hu_bds, ⟨C₁, hC₁_pos, hC₁_bound⟩⟩ := subBarrier_bounds hc₁.le heps hp hq hrem_pos
  let g : ℝ → ℝ → ℝ := fun t z ↦ ν * t ^ β * (max z 0) ^ γ + K * t ^ β / (t + 1) ^ (α + β)
  have hg_mono : ∀ t : ℝ, 0 < t → Monotone (g t) := fun t ht z₁ z₂ hz ↦ by
    dsimp only [g]; linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max hz le_rfl) hγ.le) (mul_nonneg hν.le (Real.rpow_nonneg ht.le β))]
  have hu_sub : ∀ᵐ t ∂(volume.restrict (Ioi 0)), caputoDeriv α 0 u t + g t (u t) ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_ne_volume eps] with t ht_ne ht_pos
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    dsimp only [g]; rw [max_eq_left (hu_bds t ht0.le).1.le]
    have htb_nn : 0 ≤ t ^ β := Real.rpow_nonneg ht0.le β
    have hK_le : K * t ^ β / (t + 1) ^ (α + β) ≤ K * t ^ β :=
      div_le_self (mul_nonneg hK htb_nn) (Real.one_le_rpow (by linarith) hp.le)
    have hK_init : K ≤ ν * φ₀ ^ γ := by
      rcases h_case with rfl | ⟨hKb, -⟩
      exacts [mul_nonneg hν.le (Real.rpow_nonneg hφ₀.le γ), hKb]
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hcap_simp : caputoDeriv α 0 u t = -2 * ν * φ₀ ^ γ * t ^ β := by
        change caputoDeriv α 0 (subBarrier φ₀ c₁ eps (α + β) ((α + β) / γ)) t = _
        rw [subBarrier_caputoDeriv_of_lt (α := α) (a₀ := φ₀) (c₁ := c₁) (q := (α + β) / γ)
          hα1 heps hp ht0 hlt]; dsimp only [c₁]
        rw [show 1 + (α + β) - α = 1 + β by ring, show α + β - α = β by ring,
          show 1 + (α + β) = 1 + α + β by ring]; field_simp [hG1β.ne', hG1αβ.ne']
      have h2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hu_bds t ht0.le).1.le (hu_bds t ht0.le).2 hγ.le)
        (mul_nonneg hν.le htb_nn)
      have h3 := mul_le_mul_of_nonneg_right hK_init htb_nn
      rw [hcap_simp]; linarith
    · have hcap_le' : caputoDeriv α 0 u t ≤ -(2 * ν * φ₀ ^ γ * eps ^ (α + β) * R) * t ^ (-α) := by
        refine (subBarrier_caputoDeriv_le_of_gt (α := α) (a₀ := φ₀) (c₁ := c₁)
          (q := (α + β) / γ) hα0 hα1 hc₁.le heps hp hq hrem_pos.le hgt).trans_eq ?_
        dsimp only [c₁, R]; field_simp [hG1αβ.ne', hG1α.ne']
      have hu_pow : (u t) ^ γ = C_star ^ γ * φ₀ ^ γ * eps ^ (α + β) * t ^ (-(α + β)) := by
        have hu_eq : u t = C_star * φ₀ * eps ^ ((α + β) / γ) * t ^ (-((α + β) / γ)) := by
          dsimp only [u]; rw [subBarrier_apply_gt hgt, hrem_eq]
        have heq_nn : 0 ≤ eps ^ ((α + β) / γ) := Real.rpow_nonneg heps.le ((α + β) / γ)
        rw [hu_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le _),
          Real.mul_rpow (by positivity) heq_nn, Real.mul_rpow hC_pos.le hφ₀.le,
          ← Real.rpow_mul heps.le, ← Real.rpow_mul ht0.le, div_mul_cancel₀ _ hγ.ne',
          show -((α + β) / γ) * γ = -(α + β) by field_simp [hγ.ne']]
      have htb_split : t ^ β * t ^ (-(α + β)) = t ^ (-α) := by
        rw [← Real.rpow_add ht0, show β + -(α + β) = -α by ring]
      have hsec : ν * t ^ β * (u t) ^ γ = ν * C_star ^ γ * φ₀ ^ γ * eps ^ (α + β) * t ^ (-α) := by
        rw [hu_pow, show ν * t ^ β * (C_star ^ γ * φ₀ ^ γ * eps ^ (α + β) * t ^ (-(α + β))) =
          ν * C_star ^ γ * φ₀ ^ γ * eps ^ (α + β) * (t ^ β * t ^ (-(α + β))) by ring, htb_split]
      have htail_bound : K * t ^ β / (t + 1) ^ (α + β) ≤
          ν * φ₀ ^ γ * eps ^ (α + β) * (2 * R - C_star ^ γ) * t ^ (-α) := by
        rcases h_case with rfl | ⟨hKb, h_thresh⟩
        · have h2R : 0 ≤ 2 * R - C_star ^ γ := by linarith
          have hεp_nn : 0 ≤ eps ^ (α + β) := Real.rpow_nonneg heps.le (α + β)
          have hφγ_nn : 0 ≤ φ₀ ^ γ := Real.rpow_nonneg hφ₀.le γ
          have ht_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht0.le (-α)
          rw [zero_mul, zero_div]; positivity
        · have hbr_ge1 : 1 ≤ eps ^ (α + β) * (2 * R - C_star ^ γ) := by
            have h1 := mul_le_mul_of_nonneg_left (by linarith : R ≤ 2 * R - C_star ^ γ)
              (Real.rpow_nonneg heps.le (α + β))
            have h2 : eps ^ (α + β) * R =
                (1 - C_star) * φ₀ ^ (1 - γ) / (2 * ν * Real.Gamma (1 - α)) := by
              rw [heps_pow]; dsimp only [R]; field_simp [hν.ne', hG1β.ne', hG1αβ.ne', hG1α.ne']
            have hφ1γ_nn : 0 ≤ φ₀ ^ (1 - γ) := Real.rpow_nonneg hφ₀.le (1 - γ)
            have h3 := le_mul_of_one_le_left
              (show 0 ≤ φ₀ ^ (1 - γ) / (4 * ν * Real.Gamma (1 - α)) by positivity)
              (by linarith : 1 ≤ 2 * (1 - C_star))
            rw [show 2 * (1 - C_star) * (φ₀ ^ (1 - γ) / (4 * ν * Real.Gamma (1 - α))) =
              (1 - C_star) * φ₀ ^ (1 - γ) / (2 * ν * Real.Gamma (1 - α)) by ring] at h3
            linarith [(one_le_div (by positivity : 0 < 4 * ν * Real.Gamma (1 - α))).mpr h_thresh]
          have ht_inv : t ^ β / (t + 1) ^ (α + β) ≤ t ^ (-α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ t + 1), ← htb_split]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)) htb_nn
          have hK_tail : K * t ^ β / (t + 1) ^ (α + β) ≤ ν * φ₀ ^ γ * t ^ (-α) :=
            ((mul_le_mul_of_nonneg_left ht_inv hK).trans_eq' (by ring)).trans
              (mul_le_mul_of_nonneg_right hKb (Real.rpow_nonneg ht0.le _))
          have hφγ_nn : 0 ≤ φ₀ ^ γ := Real.rpow_nonneg hφ₀.le γ
          have ht_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht0.le (-α)
          exact hK_tail.trans ((le_mul_of_one_le_right (by positivity) hbr_ge1).trans_eq (by ring))
      linarith
  have hφ_sup' : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ caputoDeriv α 0 φ t + g t (φ t) := by
    filter_upwards [hφ_sup, ae_restrict_mem measurableSet_Ioi] with t ht ht_pos
    dsimp only [g]; rw [max_eq_left (hφ_nn t (mem_Ioi.mp ht_pos).le)]
    linarith [show -K * t ^ β / (t + 1) ^ (α + β) = -(K * t ^ β / (t + 1) ^ (α + β)) by ring]
  exact ⟨C₁, hC₁_pos, fun t ht ↦ (hC₁_bound t ht).trans (fractionalComparison_on_nonneg hα0 hα1
    hg_mono (fun T hT ↦ (subBarrier_ac_and_deriv heps hp).1 T hT) hφ_ac
    ((subBarrier_zero heps hp).trans hφ0.symm).le hu_sub hφ_sup' t ht)⟩

/-- Lower decay bound for nonnegative supersolutions of the homogeneous fractional ODE
$D_{0^+}^\alpha y(t) + \nu t^\beta y(t)^\gamma \ge 0$ with $y(0) = y_0 > 0$. -/
theorem homogeneous_fode_lower {α β γ ν y₀ : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀)
    (hy0 : y 0 = y₀) (hy_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ y t)
    (hy_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval y 0 T)
    (hy_sup : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      0 ≤ caputoDeriv α 0 y t + ν * t ^ β * (y t) ^ γ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ ((α + β) / γ)) ≤ y t :=
  fode_lower_core hα0 hα1 hβ hγ hν le_rfl hy₀ hy0 hy_nn hy_ac (Or.inl rfl)
    (by filter_upwards [hy_sup] with t ht; simpa using ht)

/-- Unconditional upper decay bound for nonnegative subsolutions of
${}^C D_{0^+}^\alpha \varphi(t) + \nu t^\beta \varphi(t)^\gamma \le
K t^\beta / (t+1)^{\alpha+\beta}$. -/
theorem nonhomogeneous_fode_upper_ineq {α β γ ν K : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hK : 0 ≤ K)
    (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hφ_ineq : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ ≤ K * t ^ β / (t + 1) ^ (α + β)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t → φ t ≤ C₂ / (1 + t ^ ((α + β) / γ)) := by
  have hp : 0 < α + β := by linarith
  have hq : 0 < (α + β) / γ := div_pos hp hγ
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let M₀ : ℝ := (2 * K / ν + 1) ^ (1 / γ); let M : ℝ := max (φ 0) M₀
  have hM_base : 0 < 2 * K / ν + 1 := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_base _) (le_max_right _ _)
  have hM_pow : 2 * K / ν + 1 ≤ M ^ γ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM_base.le _) (le_max_right (φ 0) M₀) hγ.le
    dsimp only [M₀] at h2
    rwa [← Real.rpow_mul hM_base.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
  have hνM_ge : 2 * K ≤ ν * M ^ γ :=
    (by linarith [show 2 * K + ν = ν * (2 * K / ν + 1) by field_simp [hν.ne']] :
      2 * K ≤ ν * (2 * K / ν + 1)).trans (mul_le_mul_of_nonneg_left hM_pow hν.le)
  let q : ℝ := (α + β) / γ
  let A : ℝ := 2 ^ (α + 1) * M / (ν * M ^ γ) *
    (1 / Real.Gamma (1 - α) + q / Real.Gamma (2 - α))
  have hA_nn : 0 ≤ A := by have := Real.rpow_pos_of_pos hM_pos γ; positivity
  let t₀ : ℝ := (max 1 A) ^ (1 / (α + β))
  have ht₀_ge1 : 1 ≤ t₀ := Real.one_le_rpow (le_max_left 1 A) (by positivity)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
  have ht₀_pow : t₀ ^ (α + β) = max 1 A := by
    dsimp only [t₀]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hA_le : M * 2 ^ α / Real.Gamma (1 - α) + M * q * 2 ^ α / Real.Gamma (2 - α) ≤
      (ν / 2) * M ^ γ * t₀ ^ (α + β) := by
    have h2α_split : (2 : ℝ) ^ (α + 1) = 2 * 2 ^ α := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
    have hMγ_pos : 0 < ν * M ^ γ := mul_pos hν (Real.rpow_pos_of_pos hM_pos γ)
    exact (mul_le_mul_of_nonneg_left (ht₀_pow ▸ le_max_right 1 A) (by positivity)).trans_eq'
      (by dsimp only [A]; rw [h2α_split]; field_simp [hMγ_pos.ne'])
  let w : ℝ → ℝ := superBarrier M t₀ q
  let g : ℝ → ℝ → ℝ := fun t z ↦ ν * t ^ β * (max z 0) ^ γ - K * t ^ β / (t + 1) ^ (α + β)
  have hg_mono : ∀ t : ℝ, 0 < t → Monotone (g t) := fun t ht z₁ z₂ hz ↦ by
    dsimp only [g]; linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max hz le_rfl) hγ.le) (mul_nonneg hν.le (Real.rpow_nonneg ht.le β))]
  have hφ_sub : ∀ᵐ t ∂(volume.restrict (Ioi 0)), caputoDeriv α 0 φ t + g t (φ t) ≤ 0 := by
    filter_upwards [hφ_ineq, ae_restrict_mem measurableSet_Ioi] with t ht ht_pos
    dsimp only [g]; rw [max_eq_left (hφ_nn t (mem_Ioi.mp ht_pos).le)]; linarith
  have hw_sup : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ caputoDeriv α 0 w t + g t (w t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_ne_volume t₀] with t ht_ne ht_pos
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    dsimp only [g]; rw [max_eq_left (superBarrier_nonneg hM_pos.le ht₀_pos t)]
    have htb_nn : 0 ≤ t ^ β := Real.rpow_nonneg ht0.le β
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hK_le : K * t ^ β / (t + 1) ^ (α + β) ≤ K * t ^ β :=
        div_le_self (mul_nonneg hK htb_nn) (Real.one_le_rpow (by linarith) hp.le)
      have hnu_ge : K * t ^ β ≤ ν * t ^ β * M ^ γ :=
        (by nlinarith : K * t ^ β ≤ 2 * K * t ^ β).trans
          ((mul_le_mul_of_nonneg_right hνM_ge htb_nn).trans_eq (by ring))
      have hw_eq : superBarrier M t₀ q t = M := superBarrier_apply_le hlt.le
      rw [superBarrier_caputoDeriv_of_lt ht₀_pos hlt, hw_eq]; linarith
    · have hw_pow : (w t) ^ γ = M ^ γ * t₀ ^ (α + β) * t ^ (-(α + β)) := by
        have hw_val : w t = M * t₀ ^ q * t ^ (-q) := superBarrier_apply_gt hgt
        rw [hw_val, Real.mul_rpow (mul_nonneg hM_pos.le (Real.rpow_nonneg ht₀_pos.le q))
            (Real.rpow_nonneg ht0.le (-q)), Real.mul_rpow hM_pos.le (Real.rpow_nonneg ht₀_pos.le q),
          ← Real.rpow_mul ht₀_pos.le, ← Real.rpow_mul ht0.le]
        dsimp only [q]
        rw [div_mul_cancel₀ _ hγ.ne', show -((α + β) / γ) * γ = -(α + β) by field_simp [hγ.ne']]
      have htb_split : t ^ β * t ^ (-(α + β)) = t ^ (-α) := by
        rw [← Real.rpow_add ht0, show β + -(α + β) = -α by ring]
      have hw_term : ν * t ^ β * (w t) ^ γ =
          ((ν / 2) * M ^ γ * t₀ ^ (α + β)) * t ^ (-α) +
          ((ν / 2) * M ^ γ * t₀ ^ (α + β)) * t ^ β * t ^ (-(α + β)) := by
        rw [hw_pow, show ν * t ^ β * (M ^ γ * t₀ ^ (α + β) * t ^ (-(α + β))) =
          ((ν / 2) * M ^ γ * t₀ ^ (α + β)) * (t ^ β * t ^ (-(α + β))) +
          ((ν / 2) * M ^ γ * t₀ ^ (α + β)) * t ^ β * t ^ (-(α + β)) by ring, htb_split]
      have htail : K * t ^ β / (t + 1) ^ (α + β) ≤
          ((ν / 2) * M ^ γ * t₀ ^ (α + β)) * t ^ β * t ^ (-(α + β)) := by
        have hK_half : K ≤ (ν / 2) * M ^ γ * t₀ ^ (α + β) :=
          (by linarith : K ≤ (ν / 2) * M ^ γ * 1).trans
            (mul_le_mul_of_nonneg_left (ht₀_pow ▸ le_max_left 1 A) (by positivity))
        rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ t + 1)]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0 (by linarith : t ≤ t + 1)
          (by linarith : -(α + β) ≤ 0)) (mul_nonneg hK htb_nn)).trans ?_
        rw [mul_assoc K, mul_assoc ((ν / 2) * M ^ γ * t₀ ^ (α + β))]
        exact mul_le_mul_of_nonneg_right hK_half (mul_nonneg htb_nn (Real.rpow_nonneg ht0.le _))
      have hcap_ge : -((ν / 2) * M ^ γ * t₀ ^ (α + β)) * t ^ (-α) ≤ caputoDeriv α 0 w t := by
        have ht_neg_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht0.le (-α)
        have h2α_nn : (0 : ℝ) ≤ 2 ^ α := Real.rpow_nonneg zero_le_two α
        rcases le_or_gt t (2 * t₀) with hle2 | hgt2
        · have h1 := superBarrier_caputoDeriv_ge_of_le_two hα0 hα1 hM_pos.le ht₀_pos hq hgt hle2
          have h2 : M * q * 2 ^ α / Real.Gamma (2 - α) ≤ (ν / 2) * M ^ γ * t₀ ^ (α + β) := by
            linarith [show 0 ≤ M * 2 ^ α / Real.Gamma (1 - α) by positivity]
          nlinarith
        · have h1 := superBarrier_caputoDeriv_ge_of_two_lt hα0 hα1 hM_pos.le ht₀_pos hq hgt2
          nlinarith
      rw [hw_term]; linarith
  have ht₀_q_nn : 0 ≤ t₀ ^ q := Real.rpow_nonneg ht₀_pos.le q
  exact ⟨M * (1 + 2 * t₀ ^ q), by positivity, fun t ht ↦
    (fractionalComparison_on_nonneg hα0 hα1 hg_mono hφ_ac
      (fun T hT ↦ (superBarrier_ac_and_deriv ht₀_pos).1 T hT)
      (by rw [show superBarrier M t₀ q 0 = M from superBarrier_zero ht₀_pos]
          exact le_max_left _ _)
      hφ_sub hw_sup t ht).trans (superBarrier_upper_decay hM_pos.le ht₀_ge1 hq t ht)⟩

/-- Unconditional upper decay bound for nonnegative solutions of
${}^C D_{0^+}^\alpha \varphi(t) + \nu t^\beta \varphi(t)^\gamma = f(t)$ when
$|f(t)| \le K t^\beta / (t+1)^{\alpha+\beta}$. -/
theorem nonhomogeneous_fode_upper {α β γ ν K : ℝ} {φ f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hK : 0 < K)
    (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hφ_sol : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ = f t)
    (hf : ∀ t : ℝ, 0 < t → |f t| ≤ K * t ^ β / (t + 1) ^ (α + β)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t → φ t ≤ C₂ / (1 + t ^ ((α + β) / γ)) :=
  nonhomogeneous_fode_upper_ineq hα0 hα1 hβ hγ hν hK.le hφ_nn hφ_ac
    (by filter_upwards [hφ_sol, ae_restrict_mem measurableSet_Ioi] with t ht ht_pos
        rw [ht]; exact (le_abs_self (f t)).trans (hf t ht_pos))

/-- Upper decay bound for nonnegative subsolutions of
$D_{0^+}^\alpha y(t) + \nu t^\beta y(t)^\gamma \le 0$. -/
theorem homogeneous_fode_upper {α β γ ν : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hy_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ y t)
    (hy_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval y 0 T)
    (hy_sub : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 y t + ν * t ^ β * (y t) ^ γ ≤ 0) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t → y t ≤ C₂ / (1 + t ^ ((α + β) / γ)) :=
  nonhomogeneous_fode_upper_ineq hα0 hα1 hβ hγ hν le_rfl hy_nn hy_ac
    (by filter_upwards [hy_sub] with t ht; simpa using ht)

/-- Two-sided algebraic decay for nonnegative solutions of
${}^C D_{0^+}^\alpha y(t) + \nu t^\beta y(t)^\gamma = 0$ with $y(0) = y_0 > 0$. -/
theorem homogeneous_fode_decay {α β γ ν y₀ : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀)
    (hy0 : y 0 = y₀) (hy_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ y t)
    (hy_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval y 0 T)
    (hy_sol : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 y t + ν * t ^ β * (y t) ^ γ = 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t →
      C₁ / (1 + t ^ ((α + β) / γ)) ≤ y t ∧ y t ≤ C₂ / (1 + t ^ ((α + β) / γ)) := by
  obtain ⟨C₁, hC₁, hlo⟩ := homogeneous_fode_lower hα0 hα1 hβ hγ hν hy₀ hy0 hy_nn hy_ac
    (by filter_upwards [hy_sol] with t ht; exact ge_of_eq ht)
  obtain ⟨C₂, hC₂, hup⟩ := homogeneous_fode_upper hα0 hα1 hβ hγ hν hy_nn hy_ac
    (by filter_upwards [hy_sol] with t ht; exact le_of_eq ht)
  exact ⟨C₁, C₂, hC₁, hC₂, fun t ht ↦ ⟨hlo t ht, hup t ht⟩⟩

private noncomputable def counterexamplePhi (t : ℝ) : ℝ :=
  (1 + t) ^ (-(3 / 2 : ℝ))

private lemma counterexamplePhi_hasDerivAt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt counterexamplePhi (-(3 / 2 : ℝ) * (1 + s) ^ (-(5 / 2 : ℝ))) s :=
  (((hasDerivAt_id' s).const_add (1 : ℝ)).rpow_const (p := -(3 / 2 : ℝ))
    (Or.inl (by linarith : 1 + s ≠ 0))).congr_deriv
    (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by ring]; ring)

private lemma counterexamplePhi_ac {T : ℝ} (hT : 0 < T) :
    AbsolutelyContinuousOnInterval counterexamplePhi 0 T := by
  have hcd : ContDiffOn ℝ 1 counterexamplePhi (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact ContDiffOn.rpow_const_of_ne (contDiffOn_const.add contDiffOn_id)
      fun s hs ↦ by dsimp; linarith [hs.1]
  exact hcd.absolutelyContinuousOnInterval

private lemma counterexamplePhi_caputoDeriv {t : ℝ} (ht : 0 < t) :
    caputoDeriv (1 / 2) 0 counterexamplePhi t =
      -(Real.sqrt t * (3 + t)) / (Real.sqrt Real.pi * (1 + t) ^ 2) := by
  have h1t : 0 < 1 + t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  have hcongr : (∫ s in Ioo 0 t,
        ((t - s) ^ ((1 - (1 / 2 : ℝ)) - 1) / Real.Gamma (1 - 1 / 2)) •
          deriv counterexamplePhi s) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ s in Ioo 0 t, -(3 / 2 : ℝ) * ((t - s) ^ (-(1 / 2 : ℝ)) * (1 + s) ^ (-(5 / 2 : ℝ))) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, (counterexamplePhi_hasDerivAt hs.1.le).deriv,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]; ring
  let g : ℝ → ℝ := fun v ↦ (t - v ^ 2) / (1 + v ^ 2)
  have hg_deriv : ∀ v ∈ Ioo 0 (Real.sqrt t),
      HasDerivWithinAt g (-(2 * v * (1 + t)) / (1 + v ^ 2) ^ 2) (Ioo 0 (Real.sqrt t)) v := by
    intro v _; have hden : 1 + v ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ ↦ t - x ^ 2) (-(2 * v)) v :=
      ((hasDerivAt_pow 2 v).const_sub t).congr_deriv (by simp)
    have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * v) v :=
      ((hasDerivAt_pow 2 v).const_add (1 : ℝ)).congr_deriv (by simp)
    exact ((hnum.div hden_d hden).congr_deriv (by field_simp [hden]; ring)).hasDerivWithinAt
  have hg_anti : AntitoneOn g (Ioo 0 (Real.sqrt t)) := fun v₁ hv₁ v₂ _ hv12 ↦ by
    dsimp only [g]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hv₁.1.le hv12 2]
  have hg_img : g '' Ioo 0 (Real.sqrt t) = Ioo 0 t := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩
      have hlt_sq : v ^ 2 < t :=
        (pow_lt_pow_left₀ hv.2 hv.1.le two_ne_zero).trans_eq (Real.sq_sqrt ht.le)
      exact ⟨div_pos (sub_pos.mpr hlt_sq) (by positivity),
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sq_pos_iff.mpr hv.1.ne', ht])⟩
    · intro hu
      have hp : 0 < (t - u) / (1 + u) := div_pos (sub_pos.mpr hu.2) (by linarith [hu.1])
      have hlt : (t - u) / (1 + u) < t :=
        (div_lt_iff₀ (by linarith [hu.1])).mpr (by nlinarith [hu.1])
      refine ⟨Real.sqrt ((t - u) / (1 + u)), ⟨Real.sqrt_pos.mpr hp, Real.sqrt_lt_sqrt hp.le hlt⟩,
        ?_⟩
      dsimp only [g]; rw [Real.sq_sqrt hp.le]
      field_simp [show (1 + u) ≠ 0 by linarith [hu.1], h1t.ne']; ring
  have hcov := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo hg_deriv
    hg_anti (fun s : ℝ ↦ -(3 / 2 : ℝ) * ((t - s) ^ (-(1 / 2 : ℝ)) * (1 + s) ^ (-(5 / 2 : ℝ))))
  rw [hg_img] at hcov
  have hsimp : ∫ v in Ioo 0 (Real.sqrt t), (-(-(2 * v * (1 + t)) / (1 + v ^ 2) ^ 2)) •
        (-(3 / 2 : ℝ) * ((t - g v) ^ (-(1 / 2 : ℝ)) * (1 + g v) ^ (-(5 / 2 : ℝ)))) =
      ∫ v in Ioo 0 (Real.sqrt t), (-(3 : ℝ) / (1 + t) ^ 2) * (1 + v ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hden : 0 < 1 + v ^ 2 := by positivity
    have hts : t - g v = (1 + t) * v ^ 2 / (1 + v ^ 2) := by
      dsimp only [g]; field_simp [hden.ne']; ring
    have hr1 : (t - g v) ^ (-(1 / 2 : ℝ)) =
        (1 + t) ^ (-(1 / 2 : ℝ)) * v⁻¹ * (1 + v ^ 2) ^ (1 / 2 : ℝ) := by
      rw [hts, div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hden.le),
        Real.mul_rpow h1t.le (sq_nonneg v), Real.rpow_neg (sq_nonneg v),
        Real.inv_rpow hden.le, ← Real.rpow_neg hden.le, neg_neg,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hv.1.le]
    have hr2 : (1 + g v) ^ (-(5 / 2 : ℝ)) =
        (1 + t) ^ (-(5 / 2 : ℝ)) * (1 + v ^ 2) ^ (5 / 2 : ℝ) := by
      rw [show 1 + g v = (1 + t) / (1 + v ^ 2) by dsimp only [g]; field_simp [hden.ne']; ring,
        div_eq_mul_inv, Real.mul_rpow h1t.le (inv_nonneg.mpr hden.le),
        Real.inv_rpow hden.le, ← Real.rpow_neg hden.le, neg_neg]
    have hp1 : (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(5 / 2 : ℝ)) * (1 + t) =
        ((1 + t) ^ 2)⁻¹ := by
      nth_rw 3 [← Real.rpow_one (1 + t)]; rw [← Real.rpow_add h1t, ← Real.rpow_add h1t,
        show -(1 / 2 : ℝ) + -(5 / 2 : ℝ) + 1 = -(2 : ℕ) by norm_num, Real.rpow_neg h1t.le,
        Real.rpow_natCast]
    have hp2 : (1 + v ^ 2) ^ (1 / 2 : ℝ) * (1 + v ^ 2) ^ (5 / 2 : ℝ) = (1 + v ^ 2) ^ 3 := by
      rw [← Real.rpow_add hden, show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [smul_eq_mul, neg_div, neg_neg, hr1, hr2, show (2 * v * (1 + t) / (1 + v ^ 2) ^ 2) *
        (-(3 / 2 : ℝ) * (((1 + t) ^ (-(1 / 2 : ℝ)) * v⁻¹ * (1 + v ^ 2) ^ (1 / 2 : ℝ)) *
          ((1 + t) ^ (-(5 / 2 : ℝ)) * (1 + v ^ 2) ^ (5 / 2 : ℝ)))) =
      -3 * (v * v⁻¹) * ((1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(5 / 2 : ℝ)) * (1 + t)) *
        (((1 + v ^ 2) ^ (1 / 2 : ℝ) * (1 + v ^ 2) ^ (5 / 2 : ℝ)) / (1 + v ^ 2) ^ 2) by ring,
      mul_inv_cancel₀ hv.1.ne', hp1, hp2]; field_simp [h1t.ne', hden.ne']
  have hpoly : ∫ v in Ioo 0 (Real.sqrt t), (-(-(2 * v * (1 + t)) / (1 + v ^ 2) ^ 2)) •
        (-(3 / 2 : ℝ) * ((t - g v) ^ (-(1 / 2 : ℝ)) * (1 + g v) ^ (-(5 / 2 : ℝ)))) =
      -(Real.sqrt t * (3 + t)) / (1 + t) ^ 2 := by
    have hd : ∀ v ∈ uIcc 0 (Real.sqrt t),
        HasDerivAt (fun x : ℝ ↦ x + x ^ 3 / 3) (1 + v ^ 2) v := fun v _ ↦
      ((hasDerivAt_id' v).add ((hasDerivAt_pow 3 v).div_const 3)).congr_deriv (by push_cast; ring)
    rw [hsimp, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_const.add (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hst.le),
      show (Real.sqrt t) ^ 3 = Real.sqrt t * t by rw [pow_succ, Real.sq_sqrt ht.le]; ring]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      sub_zero]; ring
  rw [hcongr, hcov, hpoly]; field_simp [Real.pi_pos.ne', h1t.ne']

private lemma counterexamplePhi_source_bound (t : ℝ) (ht : 0 ≤ t) :
    let f : ℝ → ℝ := fun r ↦ if r ≤ 0 then 1 else
      -(Real.sqrt r * (3 + r)) / (Real.sqrt Real.pi * (1 + r) ^ 2) + (1 + r) ^ (-(3 / 2 : ℝ))
    |f t| < 4 * t ^ (0 : ℝ) / (t + 1) ^ ((1 / 2 : ℝ) + 0) := by
  intro f
  have h1t_pos : 0 < t + 1 := by linarith
  have h1t_ge1 : 1 ≤ t + 1 := by linarith
  rw [Real.rpow_zero, mul_one, show (1 / 2 : ℝ) + 0 = 1 / 2 by norm_num]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num [f]
  · dsimp only [f]; simp only [not_le.mpr ht_pos, ↓reduceIte]
    have hsqrt_pi : 1 < Real.sqrt Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
    have hsqrt_t : Real.sqrt t ≤ (t + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have hpow2 : (1 + t) ^ 2 = (1 + t) * ((t + 1) ^ (1 / 2 : ℝ) * (t + 1) ^ (1 / 2 : ℝ)) := by
      rw [← Real.rpow_add h1t_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]; ring
    have hterm1 : Real.sqrt t * (3 + t) / (Real.sqrt Real.pi * (1 + t) ^ 2) <
        3 / (t + 1) ^ (1 / 2 : ℝ) := by
      have hnum : Real.sqrt t * (3 + t) ≤ 3 * (1 + t) * (t + 1) ^ (1 / 2 : ℝ) :=
        (mul_le_mul hsqrt_t (by linarith : 3 + t ≤ 3 * (1 + t))
          (by positivity) (by positivity)).trans_eq (by ring)
      have hlt1 : Real.sqrt t * (3 + t) / (1 + t) ^ 2 ≤ 3 / (t + 1) ^ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos h1t_pos _), hpow2]
        nlinarith [Real.rpow_pos_of_pos h1t_pos (1 / 2 : ℝ)]
      have hnum_pos : 0 < Real.sqrt t * (3 + t) / (1 + t) ^ 2 := by
        have := Real.sqrt_pos.mpr ht_pos; positivity
      have hlt2 := mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ hsqrt_pi) hnum_pos
      rw [mul_one] at hlt2
      exact (hlt2.trans_eq' (by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        h1t_pos.ne'])).trans_le hlt1
    have hterm2 : (1 + t) ^ (-(3 / 2 : ℝ)) ≤ 1 / (t + 1) ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg h1t_pos.le, show 1 + t = t + 1 by ring]
      exact Real.rpow_le_rpow_of_exponent_le h1t_ge1 (by norm_num)
    have h1_pos : 0 < Real.sqrt t * (3 + t) / (Real.sqrt Real.pi * (1 + t) ^ 2) := by
      have := Real.sqrt_pos.mpr ht_pos; positivity
    have h2_pos : 0 < (1 + t) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    calc |-(Real.sqrt t * (3 + t)) / (Real.sqrt Real.pi * (1 + t) ^ 2) +
          (1 + t) ^ (-(3 / 2 : ℝ))|
        ≤ Real.sqrt t * (3 + t) / (Real.sqrt Real.pi * (1 + t) ^ 2) +
          (1 + t) ^ (-(3 / 2 : ℝ)) := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [neg_div, abs_neg, abs_of_pos h1_pos, abs_of_pos h2_pos]
      _ < 3 / (t + 1) ^ (1 / 2 : ℝ) + 1 / (t + 1) ^ (1 / 2 : ℝ) :=
          add_lt_add_of_lt_of_le hterm1 hterm2
      _ = 4 / (t + 1) ^ (1 / 2 : ℝ) := by ring

/-- **Erratum counterexample for the nonhomogeneous fractional ODE lower bound**:
$\alpha = 1/2$, $\beta = 0$, $\gamma = 1$, $\nu = 1$, $K = 4$, $\varphi_0 = 1$, and
$\varphi(t) = (1 + t)^{-3/2}$ give a smooth positive solution satisfying
$|f(t)| < K t^\beta / (t + 1)^{\alpha + \beta}$ with no lower bound
$C_1 / (1 + t^{(\alpha+\beta)/\gamma}) \le \varphi(t)$. -/
theorem not_nonhomogeneous_fode_lower_unconditional :
    ∃ (α β γ ν K φ₀ : ℝ) (φ f : ℝ → ℝ),
      0 < α ∧ α < 1 ∧ -α < β ∧ 0 < γ ∧ 0 < ν ∧ 0 < K ∧ 0 < φ₀ ∧
      φ 0 = φ₀ ∧ (∀ t : ℝ, 0 ≤ t → 0 < φ t) ∧
      (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T) ∧
      (∀ t : ℝ, 0 < t → caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ = f t) ∧
      (∀ t : ℝ, 0 ≤ t → |f t| < K * t ^ β / (t + 1) ^ (α + β)) ∧
      ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else
    -(Real.sqrt t * (3 + t)) / (Real.sqrt Real.pi * (1 + t) ^ 2) + (1 + t) ^ (-(3 / 2 : ℝ))
  refine ⟨1 / 2, 0, 1, 1, 4, 1, counterexamplePhi, f, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by simp [counterexamplePhi],
    fun t ht ↦ Real.rpow_pos_of_pos (by linarith) _, fun T hT ↦ counterexamplePhi_ac hT,
    fun t ht ↦ ?_, fun t ht ↦ counterexamplePhi_source_bound t ht, ?_⟩
  · rw [counterexamplePhi_caputoDeriv ht, Real.rpow_zero, Real.rpow_one, mul_one, one_mul]
    dsimp only [f, counterexamplePhi]; simp only [not_le.mpr ht, ↓reduceIte]
  · rintro ⟨C₁, hC₁, hbound⟩
    let t : ℝ := max 1 (4 / C₁)
    have ht1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have h := hbound t ht_pos.le
    rw [show ((1 / 2 : ℝ) + 0) / 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h1t_pos : 0 < 1 + t := by linarith
    dsimp only [counterexamplePhi] at h; rw [div_le_iff₀ (by positivity)] at h
    have hrhs_le := mul_le_mul_of_nonneg_left
      (by linarith [Real.one_le_sqrt.mpr ht1] : 1 + Real.sqrt t ≤ 2 * Real.sqrt t)
      (Real.rpow_nonneg h1t_pos.le (-(3 / 2 : ℝ)))
    have hpow_gt : t * Real.sqrt t < (1 + t) ^ (3 / 2 : ℝ) := by
      rw [show (1 + t) ^ (3 / 2 : ℝ) = (1 + t) * Real.sqrt (1 + t) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1t_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]]
      nlinarith [Real.sqrt_lt_sqrt ht_pos.le (by linarith : t < 1 + t)]
    have hprod_lt : (1 + t) ^ (-(3 / 2 : ℝ)) * (2 * Real.sqrt t) < 2 / t := by
      rw [Real.rpow_neg h1t_pos.le, inv_mul_eq_div,
        div_lt_div_iff₀ (Real.rpow_pos_of_pos h1t_pos _) ht_pos]; nlinarith
    have h4_le : 4 ≤ C₁ * t := (div_le_iff₀' hC₁).mp (le_max_right 1 (4 / C₁))
    linarith [(lt_div_iff₀ ht_pos).mp (lt_of_le_of_lt (h.trans hrhs_le) hprod_lt)]

/-- Repaired lower bound for ${}^C D_{0^+}^\alpha \varphi(t) + \nu t^\beta \varphi(t)^\gamma \ge
-K t^\beta / (t+1)^{\alpha+\beta}$ under $K \le \nu \varphi_0^\gamma$ and
$4\nu \Gamma(1 - \alpha) \le \varphi_0^{1 - \gamma}$. -/
theorem nonhomogeneous_fode_lower_of_threshold {α β γ ν K φ₀ : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hK : 0 ≤ K)
    (hφ₀ : 0 < φ₀) (hφ0 : φ 0 = φ₀) (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hK_bound : K ≤ ν * φ₀ ^ γ) (h_thresh : 4 * ν * Real.Gamma (1 - α) ≤ φ₀ ^ (1 - γ))
    (hφ_sup : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      -K * t ^ β / (t + 1) ^ (α + β) ≤ caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t :=
  fode_lower_core hα0 hα1 hβ hγ hν hK hφ₀ hφ0 hφ_nn hφ_ac (Or.inr ⟨hK_bound, h_thresh⟩) hφ_sup

/-- Repaired lower bound for $0 < \gamma < 1$ under
$\max\{K/\nu, (4\nu \Gamma(1 - \alpha))^{\gamma / (1 - \gamma)}\} \le \varphi_0^\gamma$. -/
theorem nonhomogeneous_fode_lower_of_sublinear_large_init {α β γ ν K φ₀ : ℝ} {φ f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hν : 0 < ν) (hK : 0 < K) (hφ₀ : 0 < φ₀) (hφ0 : φ 0 = φ₀)
    (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hinit : max (K / ν) ((4 * ν * Real.Gamma (1 - α)) ^ (γ / (1 - γ))) ≤ φ₀ ^ γ)
    (hφ_sol : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ = f t)
    (hf : ∀ t : ℝ, 0 < t → |f t| ≤ K * t ^ β / (t + 1) ^ (α + β)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t := by
  have h1γ : 0 < 1 - γ := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h_thresh : 4 * ν * Real.Gamma (1 - α) ≤ φ₀ ^ (1 - γ) := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
      ((le_max_right _ _).trans hinit) (div_pos h1γ hγ0).le
    rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul hφ₀.le,
      show γ / (1 - γ) * ((1 - γ) / γ) = 1 by field_simp [hγ0.ne', h1γ.ne'],
      show γ * ((1 - γ) / γ) = 1 - γ by field_simp [hγ0.ne'], Real.rpow_one] at h2
  refine nonhomogeneous_fode_lower_of_threshold hα0 hα1 hβ hγ0 hν hK.le hφ₀ hφ0 hφ_nn hφ_ac
    ((div_le_iff₀' hν).mp ((le_max_left _ _).trans hinit)) h_thresh ?_
  filter_upwards [hφ_sol, ae_restrict_mem measurableSet_Ioi] with t ht ht_pos
  have hle := neg_abs_le (f t)
  have hft := hf t ht_pos
  rw [show -K * t ^ β / (t + 1) ^ (α + β) = -(K * t ^ β / (t + 1) ^ (α + β)) by ring]; linarith

/-- Repaired lower bound for arbitrary $\gamma > 0$ and $\varphi_0 > 0$ when $f \ge 0$ a.e. -/
theorem nonhomogeneous_fode_lower_of_nonneg_source {α β γ ν φ₀ : ℝ} {φ f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hφ₀ : 0 < φ₀)
    (hφ0 : φ 0 = φ₀) (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hφ_sol : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ = f t)
    (hf_nn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ f t) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t :=
  homogeneous_fode_lower hα0 hα1 hβ hγ hν hφ₀ hφ0 hφ_nn hφ_ac
    (by filter_upwards [hφ_sol, hf_nn] with t ht_sol ht_nn; linarith)

/-- Two-sided algebraic decay for $0 < \gamma < 1$ under the large initial-datum threshold. -/
theorem nonhomogeneous_fode_decay_of_sublinear_large_init {α β γ ν K φ₀ : ℝ} {φ f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hν : 0 < ν) (hK : 0 < K) (hφ₀ : 0 < φ₀) (hφ0 : φ 0 = φ₀)
    (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hinit : max (K / ν) ((4 * ν * Real.Gamma (1 - α)) ^ (γ / (1 - γ))) ≤ φ₀ ^ γ)
    (hφ_sol : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ = f t)
    (hf : ∀ t : ℝ, 0 < t → |f t| ≤ K * t ^ β / (t + 1) ^ (α + β)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t →
      C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t ∧ φ t ≤ C₂ / (1 + t ^ ((α + β) / γ)) := by
  obtain ⟨C₁, hC₁, hlo⟩ := nonhomogeneous_fode_lower_of_sublinear_large_init hα0 hα1 hβ hγ0 hγ1
    hν hK hφ₀ hφ0 hφ_nn hφ_ac hinit hφ_sol hf
  obtain ⟨C₂, hC₂, hup⟩ := nonhomogeneous_fode_upper hα0 hα1 hβ hγ0 hν hK hφ_nn hφ_ac hφ_sol hf
  exact ⟨C₁, C₂, hC₁, hC₂, fun t ht ↦ ⟨hlo t ht, hup t ht⟩⟩

/-- Two-sided algebraic decay when $f \ge 0$ a.e. and
$f(t) \le K t^\beta / (t+1)^{\alpha+\beta}$. -/
theorem nonhomogeneous_fode_decay_of_nonneg_source {α β γ ν K φ₀ : ℝ} {φ f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hK : 0 < K)
    (hφ₀ : 0 < φ₀) (hφ0 : φ 0 = φ₀) (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T)
    (hφ_sol : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + ν * t ^ β * (φ t) ^ γ = f t)
    (hf_nn : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ f t)
    (hf : ∀ t : ℝ, 0 < t → f t ≤ K * t ^ β / (t + 1) ^ (α + β)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t →
      C₁ / (1 + t ^ ((α + β) / γ)) ≤ φ t ∧ φ t ≤ C₂ / (1 + t ^ ((α + β) / γ)) := by
  obtain ⟨C₁, hC₁, hlo⟩ := nonhomogeneous_fode_lower_of_nonneg_source hα0 hα1 hβ hγ hν hφ₀ hφ0
    hφ_nn hφ_ac hφ_sol hf_nn
  obtain ⟨C₂, hC₂, hup⟩ := nonhomogeneous_fode_upper_ineq hα0 hα1 hβ hγ hν hK.le hφ_nn hφ_ac
    (by filter_upwards [hφ_sol, ae_restrict_mem measurableSet_Ioi] with t ht ht_pos
        rw [ht]; exact hf t ht_pos)
  exact ⟨C₁, C₂, hC₁, hC₂, fun t ht ↦ ⟨hlo t ht, hup t ht⟩⟩

end FODEDecay

section PDEDecayAndWitnesses

/-- Express `‖g‖ ^ s` as `∫ x, |g x| ^ s ∂μ` for `g ∈ L^s(μ)` when `s > 0`. -/
lemma lp_norm_rpow_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 0 < s) (g : Lp ℝ (ENNReal.ofReal s) μ) :
    ‖g‖ ^ s = ∫ x, |(g : X → ℝ) x| ^ s ∂μ := by
  rw [show ‖g‖ = (∫ x, |(g : X → ℝ) x| ^ s ∂μ) ^ s⁻¹ by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g),
      ENNReal.toReal_ofReal hs.le]; simp_rw [Real.norm_eq_abs]]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hs.ne'

private lemma holder_nonneg_rpow_sub_one_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 1 < s) [Fact (1 ≤ ENNReal.ofReal s)]
    (w g : Lp ℝ (ENNReal.ofReal s) μ) (hw : 0 ≤ᵐ[μ] (w : X → ℝ)) :
    ∫ x, ((w : X → ℝ) x) ^ (s - 1) * (g : X → ℝ) x ∂μ ≤ ‖w‖ ^ (s - 1) * ‖g‖ := by
  let p : ℝ≥0∞ := ENNReal.ofReal s; let q : ℝ := Real.conjExponent s
  let q_enn : ℝ≥0∞ := ENNReal.ofReal q; have hpq := Real.HolderConjugate.conjExponent hs
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  let ψ : X → ℝ := fun x ↦ |(w : X → ℝ) x| ^ (s - 2) * (w : X → ℝ) x
  have hψ_eq : ∀ᵐ x ∂μ, ((w : X → ℝ) x) ^ (s - 1) = ψ x := by
    filter_upwards [hw] with x hx; dsimp only [ψ]
    rcases eq_or_lt_of_le hx with h0 | hpos
    · rw [← h0]; simp [Real.zero_rpow (by linarith : s - 1 ≠ 0)]
    · rw [abs_of_pos hpos]; nth_rw 3 [← Real.rpow_one ((w : X → ℝ) x)]
      rw [← Real.rpow_add hpos]; ring_nf
  have hψ_pow : ∀ x : X, |ψ x| ^ q = |(w : X → ℝ) x| ^ s := fun x ↦ by
    have h1 : |ψ x| = |(w : X → ℝ) x| ^ (s - 1) := by
      dsimp only [ψ]; rcases eq_or_ne ((w : X → ℝ) x) 0 with h0 | hy
      · rw [h0]; simp [Real.zero_rpow (by linarith : s - 1 ≠ 0)]
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        nth_rw 2 [← Real.rpow_one |(w : X → ℝ) x|]; rw [← Real.rpow_add (abs_pos.mpr hy)]; ring_nf
    rw [h1, ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
  have hψ_meas : AEStronglyMeasurable ψ μ :=
    (((continuous_abs.measurable.pow_const (s - 2)).mul measurable_id).comp_aemeasurable
      (Lp.aestronglyMeasurable w).aemeasurable).aestronglyMeasurable
  have hψ_memLp : MemLp ψ q_enn μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hψ_meas, ENNReal.toReal_ofReal hq0.le]
    have hcongr : ∫⁻ x, ‖ψ x‖ₑ ^ q ∂μ = ∫⁻ x, ‖(w : X → ℝ) x‖ₑ ^ s ∂μ := lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs0.le, hψ_pow x]
    have hpow_w : ∫⁻ x, ‖(w : X → ℝ) x‖ₑ ^ s ∂μ = (eLpNorm w p μ) ^ s := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs0).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable w), ENNReal.toReal_ofReal hs0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
    rw [hcongr, hpow_w]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.rpow_ne_top_of_nonneg hs0.le (Lp.eLpNorm_ne_top w))
  have hψ_lpNorm : (∫ x, ‖ψ x‖ ^ q ∂μ) ^ (1 / q) = ‖w‖ ^ (s - 1) := by
    rw [show (∫ x, ‖ψ x‖ ^ q ∂μ) = ∫ x, |(w : X → ℝ) x| ^ s ∂μ from
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, hψ_pow x]),
      ← lp_norm_rpow_eq_integral hs0 w, ← Real.rpow_mul (norm_nonneg _), mul_one_div,
      hpq.div_conj_eq_sub_one]
  have hg_lpNorm : (∫ x, ‖(g : X → ℝ) x‖ ^ s ∂μ) ^ (1 / s) = ‖g‖ := by
    simp_rw [Real.norm_eq_abs]; rw [one_div, ← lp_norm_rpow_eq_integral hs0 g,
      ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hs0.ne', Real.rpow_one]
  rw [integral_congr_ae (by filter_upwards [hψ_eq] with x hx; rw [hx])]
  calc ∫ x, ψ x * (g : X → ℝ) x ∂μ
      ≤ ∫ x, |ψ x * (g : X → ℝ) x| ∂μ := (le_abs_self _).trans abs_integral_le_integral_abs
    _ = ∫ x, ‖ψ x‖ * ‖(g : X → ℝ) x‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp_rw [Real.norm_eq_abs, abs_mul])
    _ ≤ (∫ x, ‖ψ x‖ ^ q ∂μ) ^ (1 / q) * (∫ x, ‖(g : X → ℝ) x‖ ^ s ∂μ) ^ (1 / s) :=
        integral_mul_norm_le_Lp_mul_Lq hpq.symm hψ_memLp (Lp.memLp g)
    _ = ‖w‖ ^ (s - 1) * ‖g‖ := by rw [hψ_lpNorm, hg_lpNorm]

/-- Abstract measure-space $L^s$-norm decay theorem for nonnegative weak solutions of
${}^C D_{0^+}^\alpha u + \nu t^\beta \mathcal{N}(u) = f$. -/
theorem lp_pde_decay_of_measure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α β γ ν C_N K s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ)
    (hν : 0 < ν) (hCN : 0 < C_N) (hK : 0 ≤ K) (hs : 1 < s) [Fact (1 ≤ ENNReal.ofReal s)]
    {u u' : ℝ → Lp ℝ (ENNReal.ofReal s) μ} {N : Lp ℝ (ENNReal.ofReal s) μ → X → ℝ}
    {f : ℝ → Lp ℝ (ENNReal.ofReal s) μ}
    (hu : ∀ T : ℝ, 0 < T → HasIntegrableTimeDerivOn u u' 0 T)
    (hu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ᵐ[μ] (u t : X → ℝ))
    (h_str : ∀ t : ℝ, 0 < t →
      ‖u t‖ ^ (s - 1 + γ) ≤ C_N * ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * N (u t) x ∂μ)
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ K * t ^ β / (t + 1) ^ (α + β))
    (h_pde : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, ((u t : X → ℝ) x) ^ (s - 1) *
          (caputoDeriv α 0 u t : Lp ℝ (ENNReal.ofReal s) μ) x ∂μ +
        ν * t ^ β * ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * N (u t) x ∂μ =
      ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * (f t : X → ℝ) x ∂μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ C / (1 + t ^ ((α + β) / γ)) := by
  let φ : ℝ → ℝ := fun t ↦ ‖u t‖
  have hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun _ _ ↦ norm_nonneg _
  have hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T :=
    fun T hT ↦ (hu T hT).norm_absolutelyContinuousOnInterval hT.le
  have h_ineq : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + (ν / C_N) * t ^ β * (φ t) ^ γ ≤ K * t ^ β / (t + 1) ^ (α + β) := by
    refine ae_restrict_Ioi_of_forall_Ioo fun T hT ↦ ?_
    have hu_nn_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ᵐ[μ] (u t : X → ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioo]; exact Eventually.of_forall fun t ht ↦ hu_nn t ht.1.le
    filter_upwards [caputoDeriv_norm_Lp_le_of_nonneg hα0 hα1 hT hs (hu T hT) hu_nn_ae,
      h_pde T hT, ae_restrict_mem measurableSet_Ioo] with t ht_lp ht_pde ht_mem
    have ht0 : 0 < t := ht_mem.1
    rcases eq_or_lt_of_le (norm_nonneg (u t)) with h0 | hpos
    · have hφ0 : φ t = 0 := h0.symm
      have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht0.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht_mem.2.le
      have hcap0 := caputoDeriv_nonpos_of_nonneg_of_eq_zero hα0 hα1 ht0
        ((hφ_ac T hT).mono hsub) (fun _ _ ↦ norm_nonneg _) hφ0
      rw [hφ0, Real.zero_rpow hγ.ne', mul_zero, add_zero]
      have htb_nn : 0 ≤ t ^ β := Real.rpow_nonneg ht0.le β
      have htp_nn : 0 ≤ (t + 1) ^ (α + β) := Real.rpow_nonneg (by linarith : 0 ≤ t + 1) (α + β)
      exact hcap0.trans (div_nonneg (mul_nonneg hK htb_nn) htp_nn)
    · have hN_le : (ν / C_N) * t ^ β * ‖u t‖ ^ (s - 1 + γ) ≤
          ν * t ^ β * ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * N (u t) x ∂μ :=
        (mul_le_mul_of_nonneg_left ((div_le_iff₀' hCN).mpr (h_str t ht0))
          (mul_nonneg hν.le (Real.rpow_nonneg ht0.le β))).trans_eq' (by ring)
      have hrhs_le : ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * (f t : X → ℝ) x ∂μ ≤
          ‖u t‖ ^ (s - 1) * (K * t ^ β / (t + 1) ^ (α + β)) :=
        (holder_nonneg_rpow_sub_one_mul_le hs (u t) (f t) (hu_nn t ht0.le)).trans
          (mul_le_mul_of_nonneg_left (hf t ht0) (Real.rpow_nonneg (norm_nonneg _) _))
      have hcomb : ‖u t‖ ^ (s - 1) * (caputoDeriv α 0 φ t + (ν / C_N) * t ^ β * (φ t) ^ γ) ≤
          ‖u t‖ ^ (s - 1) * (K * t ^ β / (t + 1) ^ (α + β)) := by
        dsimp only [φ]
        calc ‖u t‖ ^ (s - 1) * (caputoDeriv α 0 (fun r ↦ ‖u r‖) t +
                (ν / C_N) * t ^ β * ‖u t‖ ^ γ)
            = ‖u t‖ ^ (s - 1) * caputoDeriv α 0 (fun r ↦ ‖u r‖) t +
                (ν / C_N) * t ^ β * ‖u t‖ ^ (s - 1 + γ) := by
              rw [Real.rpow_add hpos (s - 1) γ]; ring
          _ ≤ ∫ x, ((u t : X → ℝ) x) ^ (s - 1) *
                  (caputoDeriv α 0 u t : Lp ℝ (ENNReal.ofReal s) μ) x ∂μ +
                ν * t ^ β * ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * N (u t) x ∂μ :=
              add_le_add ht_lp hN_le
          _ = ∫ x, ((u t : X → ℝ) x) ^ (s - 1) * (f t : X → ℝ) x ∂μ := ht_pde
          _ ≤ ‖u t‖ ^ (s - 1) * (K * t ^ β / (t + 1) ^ (α + β)) := hrhs_le
      exact le_of_mul_le_mul_left hcomb (Real.rpow_pos_of_pos hpos (s - 1))
  exact nonhomogeneous_fode_upper_ineq hα0 hα1 hβ hγ (div_pos hν hCN) hK hφ_nn hφ_ac h_ineq

/-- Algebraic $L^s(\Omega)$ decay estimate for nonnegative weak solutions of
${}^C D_{0^+}^\alpha u + \nu t^\beta \mathcal{N}(u) = f$ on $\Omega \subset \mathbb{R}^d$. -/
theorem nonhomogeneous_pde_decay {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α β γ ν C_N K s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ)
    (hν : 0 < ν) (hCN : 0 < C_N) (hK : 0 < K) (hs : 1 < s) [Fact (1 ≤ ENNReal.ofReal s)]
    {u u' : ℝ → Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω)}
    {N : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω)}
    (hu : ∀ T : ℝ, 0 < T → HasIntegrableTimeDerivOn u u' 0 T)
    (hu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ᵐ[volume.restrict Ω] (u t : EuclideanSpace ℝ (Fin d) → ℝ))
    (h_str : ∀ t : ℝ, 0 < t → ‖u t‖ ^ (s - 1 + γ) ≤
      C_N * ∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) * N (u t) x)
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ K * t ^ β / (t + 1) ^ (α + β))
    (h_pde : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) *
          (caputoDeriv α 0 u t : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω)) x) +
        ν * t ^ β * (∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) * N (u t) x) =
      ∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) *
        (f t : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ C / (1 + t ^ ((α + β) / γ)) :=
  lp_pde_decay_of_measure hα0 hα1 hβ hγ hν hCN hK.le hs hu hu_nn h_str hf h_pde

/-- Specialization of `nonhomogeneous_pde_decay` for globally coercive $\mathcal{N}$ on
nonnegative elements of $L^s(\Omega)$. -/
theorem nonhomogeneous_pde_decay_global_coercive {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α β γ ν C_N K s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ)
    (hν : 0 < ν) (hCN : 0 < C_N) (hK : 0 < K) (hs : 1 < s) [Fact (1 ≤ ENNReal.ofReal s)]
    {u u' : ℝ → Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω)}
    {N : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω)}
    (hu : ∀ T : ℝ, 0 < T → HasIntegrableTimeDerivOn u u' 0 T)
    (hu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ᵐ[volume.restrict Ω] (u t : EuclideanSpace ℝ (Fin d) → ℝ))
    (h_str : ∀ w : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω),
      0 ≤ᵐ[volume.restrict Ω] (w : EuclideanSpace ℝ (Fin d) → ℝ) → ‖w‖ ^ (s - 1 + γ) ≤
        C_N * ∫ x in Ω, ((w : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) * N w x)
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ K * t ^ β / (t + 1) ^ (α + β))
    (h_pde : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) *
          (caputoDeriv α 0 u t : Lp ℝ (ENNReal.ofReal s) (volume.restrict Ω)) x) +
        ν * t ^ β * (∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) * N (u t) x) =
      ∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ (s - 1) *
        (f t : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ C / (1 + t ^ ((α + β) / γ)) :=
  nonhomogeneous_pde_decay hα0 hα1 hβ hγ hν hCN hK hs hu hu_nn
    (fun t ht ↦ h_str (u t) (hu_nn t ht.le)) hf h_pde

/-- Non-vacuity benchmark for `fractionalComparison_autonomous`: $u(t) = 0 \le t = w(t)$ on
$[0, 1]$ with $\alpha = 1/2$ and $g = \mathrm{id}$. -/
theorem continuousComparison_witness : ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ t := by
  refine fractionalComparison_autonomous (α := 1 / 2) (T := 1) (g := id)
    (by norm_num) (by norm_num) zero_lt_one monotone_id
    contDiffOn_const.absolutelyContinuousOnInterval contDiffOn_id.absolutelyContinuousOnInterval
    le_rfl ?_ ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun _ _ ↦ by simp [caputoDeriv_const]
  · rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun t ht ↦ ?_
    have heq : caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ s - 0) t =
        caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) t := by
      rw [caputoDeriv_def, caputoDeriv_def]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by simp [Real.rpow_one]
    rw [heq, caputoDeriv_sub_rpow (α := 1 / 2) (β := 1) (a := 0) (x := t)
      (by norm_num) one_pos ht.1]
    dsimp only [id]
    linarith [mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1)).le
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1 - 1 / 2)).le)
      (Real.rpow_nonneg (sub_pos.mpr ht.1).le (1 - (1 / 2 : ℝ))), ht.1]

/-- Non-vacuity benchmark for `nonhomogeneous_fode_upper`: $\varphi(t) = (1 + t)^{-3/2}$. -/
theorem nonhomogeneous_fode_decay_witness :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (-(3 / 2 : ℝ)) ≤ C₂ / (1 + t ^ (1 / 2 : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else
    -(Real.sqrt t * (3 + t)) / (Real.sqrt Real.pi * (1 + t) ^ 2) + (1 + t) ^ (-(3 / 2 : ℝ))
  have hbound := nonhomogeneous_fode_upper (α := 1 / 2) (β := 0) (γ := 1) (ν := 1) (K := 4)
    (φ := counterexamplePhi) (f := f) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht ↦ (Real.rpow_pos_of_pos (by linarith) _).le)
    (fun T hT ↦ counterexamplePhi_ac hT) ?_ (fun t ht ↦ (counterexamplePhi_source_bound t ht.le).le)
  · simpa [counterexamplePhi, show ((1 / 2 : ℝ) + 0) / 1 = 1 / 2 by norm_num] using hbound
  · rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun t ht ↦ ?_
    rw [counterexamplePhi_caputoDeriv ht, Real.rpow_zero, Real.rpow_one, mul_one, one_mul]
    dsimp only [f, counterexamplePhi]; simp only [not_le.mpr ht, ↓reduceIte]

/-- Non-vacuity benchmark for `nonhomogeneous_pde_decay` on $\Omega = B(0, 1) \subset \mathbb{R}^1$
with $s = 2$, $u(t) = (1 + t)^{-3/2} \mathbf{1}_\Omega$, $\mathcal{N}(w) = w$. -/
theorem nonhomogeneous_pde_decay_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let p : ℝ≥0∞ := ENNReal.ofReal 2
    let _ : Fact (1 ≤ p) := ⟨by simp [p]⟩
    ∃ (u : ℝ → Lp ℝ p (volume.restrict Ω)) (C : ℝ),
      0 < C ∧ (∀ t : ℝ, 0 ≤ t → u t ≠ 0) ∧
      ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ C / (1 + t ^ (1 / 2 : ℝ)) := by
  intro Ω p _
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
  have hvol : volume Ω = ENNReal.ofReal 2 := by
    simp only [Ω, EuclideanSpace.volume_ball (ι := Fin 1) 0 1, Fintype.card_fin, Nat.cast_one,
      ENNReal.ofReal_one, one_mul, pow_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.Gamma_one_half_eq]
    congr 1; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, hvol]⟩
  let e : Lp ℝ p μ := (memLp_const (1 : ℝ)).toLp _
  have he_ae : (e : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hvol_real : μ.real univ = 2 := by
    rw [Measure.real_def, show μ univ = volume Ω from by simp [μ], hvol,
      ENNReal.toReal_ofReal zero_le_two]
  have he_norm : ‖e‖ = Real.sqrt 2 := by
    have hsq := lp_norm_rpow_eq_integral zero_lt_two e
    have hc : ∫ x, |(e : EuclideanSpace ℝ (Fin 1) → ℝ) x| ^ (2 : ℝ) ∂μ =
        ∫ _ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂μ :=
      integral_congr_ae (by filter_upwards [he_ae] with x hx; simp [hx])
    rw [hc, integral_const, smul_eq_mul, hvol_real, mul_one] at hsq
    rw [← Real.sqrt_sq (norm_nonneg e), show ‖e‖ ^ 2 = 2 by simpa [Real.rpow_natCast] using hsq]
  have he_ne : e ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at he_norm; linarith [Real.sqrt_pos.mpr zero_lt_two]
  let φ := counterexamplePhi; let φ' : ℝ → ℝ := fun t ↦ -(3 / 2 : ℝ) * (1 + t) ^ (-(5 / 2 : ℝ))
  let f₀ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else
    -(Real.sqrt t * (3 + t)) / (Real.sqrt Real.pi * (1 + t) ^ 2) + (1 + t) ^ (-(3 / 2 : ℝ))
  let u : ℝ → Lp ℝ p μ := fun t ↦ φ t • e; let u' : ℝ → Lp ℝ p μ := fun t ↦ φ' t • e
  let f : ℝ → Lp ℝ p μ := fun t ↦ f₀ t • e
  let N : Lp ℝ p μ → EuclideanSpace ℝ (Fin 1) → ℝ := fun w x ↦ (w : EuclideanSpace ℝ (Fin 1) → ℝ) x
  have hu_td : ∀ T : ℝ, 0 < T → HasIntegrableTimeDerivOn u u' 0 T := fun T _ ↦ by
    have hcont_φ' : ContinuousOn φ' (Icc 0 T) := continuousOn_const.mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        fun t ht ↦ Or.inl (by linarith [ht.1]))
    refine ⟨(hcont_φ'.smul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self,
      fun t ht ↦ ?_, ?_⟩
    · rw [integral_smul_const φ' e, show ∫ s in Ioo 0 t, φ' s = φ t - φ 0 by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ counterexamplePhi_hasDerivAt (uIcc_of_le ht.1 ▸ hs).1)
          ((hcont_φ'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1),
        sub_smul, add_sub_cancel]
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ (counterexamplePhi_hasDerivAt ht.1.le).smul_const e
  have hu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ᵐ[μ] (u t : EuclideanSpace ℝ (Fin 1) → ℝ) := fun t ht ↦ by
    filter_upwards [Lp.coeFn_smul (φ t) e, he_ae] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, mul_one]; exact Real.rpow_nonneg (by linarith) _
  have h_str : ∀ t : ℝ, 0 < t → ‖u t‖ ^ ((2 : ℝ) - 1 + 1) ≤
      1 * ∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ ((2 : ℝ) - 1) * N (u t) x :=
    fun t _ ↦ by
      rw [show (2 : ℝ) - 1 + 1 = 2 by ring, one_mul, lp_norm_rpow_eq_integral zero_lt_two (u t)]
      exact le_of_eq (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [N]; rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_two, sq_abs,
          ← sq]))
  have hf_bd : ∀ t : ℝ, 0 < t →
      ‖f t‖ ≤ (4 * Real.sqrt 2) * t ^ (0 : ℝ) / (t + 1) ^ ((1 / 2 : ℝ) + 0) := fun t ht ↦ by
    rw [show ‖f t‖ = |f₀ t| * Real.sqrt 2 by
      dsimp only [f]; rw [norm_smul, Real.norm_eq_abs, he_norm]]
    exact (mul_le_mul_of_nonneg_right (counterexamplePhi_source_bound t ht.le).le
      (Real.sqrt_nonneg 2)).trans_eq (by ring)
  have hint_pair : ∀ t b : ℝ,
      ∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ ((2 : ℝ) - 1) * ((b • e : Lp ℝ p μ) x) =
        2 * (φ t * b) := fun t b ↦ by
    have hc : ∫ x, ((u t : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ ((2 : ℝ) - 1) *
          ((b • e : Lp ℝ p μ) x) ∂μ = ∫ _ : EuclideanSpace ℝ (Fin 1), φ t * b ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (φ t) e, Lp.coeFn_smul b e, he_ae] with x hxu hxb hxe
      rw [hxu, hxb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hxe, mul_one,
        mul_one, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    rw [hc, integral_const, smul_eq_mul, hvol_real]
  have h_pde : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ ((2 : ℝ) - 1) *
          (caputoDeriv (1 / 2) 0 u t : Lp ℝ p μ) x) + 1 * t ^ (0 : ℝ) * (∫ x in Ω,
          ((u t : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ ((2 : ℝ) - 1) * N (u t) x) =
      ∫ x in Ω, ((u t : EuclideanSpace ℝ (Fin 1) → ℝ) x) ^ ((2 : ℝ) - 1) *
        (f t : EuclideanSpace ℝ (Fin 1) → ℝ) x := fun T _ ↦ by
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun t ht ↦ ?_
    have hcap_u : caputoDeriv (1 / 2) 0 u t = (caputoDeriv (1 / 2) 0 φ t) • e := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      have h1 : ∫ s in Ioo 0 t,
            ((t - s) ^ ((1 - (1 / 2 : ℝ)) - 1) / Real.Gamma (1 - 1 / 2)) • deriv u s =
          ∫ s in Ioo 0 t,
            (((t - s) ^ ((1 - (1 / 2 : ℝ)) - 1) / Real.Gamma (1 - 1 / 2)) * φ' s) • e :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [((counterexamplePhi_hasDerivAt hs.1.le).smul_const e).deriv, smul_smul]
      have h2 : ∫ s in Ioo 0 t,
            ((t - s) ^ ((1 - (1 / 2 : ℝ)) - 1) / Real.Gamma (1 - 1 / 2)) • deriv φ s =
          ∫ s in Ioo 0 t,
            ((t - s) ^ ((1 - (1 / 2 : ℝ)) - 1) / Real.Gamma (1 - 1 / 2)) * φ' s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [(counterexamplePhi_hasDerivAt hs.1.le).deriv, smul_eq_mul]
      rw [h1, integral_smul_const, h2]
    dsimp only [N]
    rw [hcap_u, hint_pair t (caputoDeriv (1 / 2) 0 φ t), hint_pair t (φ t), hint_pair t (f₀ t),
      Real.rpow_zero, one_mul]
    have hsol : caputoDeriv (1 / 2) 0 φ t + φ t = f₀ t := by
      rw [counterexamplePhi_caputoDeriv ht.1]
      dsimp only [f₀, φ, counterexamplePhi]; simp only [not_le.mpr ht.1, ↓reduceIte]
    linear_combination 2 * φ t * hsol
  obtain ⟨C, hC, hbound⟩ := nonhomogeneous_pde_decay (Ω := Ω) (α := 1 / 2) (β := 0) (γ := 1)
    (ν := 1) (C_N := 1) (K := 4 * Real.sqrt 2) (s := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) one_lt_two
    hu_td hu_nn h_str hf_bd h_pde
  exact ⟨u, C, hC, fun t ht ↦ smul_ne_zero
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + t) _).ne' he_ne, fun t ht ↦ by
    simpa [show ((1 / 2 : ℝ) + 0) / 1 = 1 / 2 by norm_num] using hbound t ht⟩

end PDEDecayAndWitnesses

end Papers.arxiv_2407_00893
