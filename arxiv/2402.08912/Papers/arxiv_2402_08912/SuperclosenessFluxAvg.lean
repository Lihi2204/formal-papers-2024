module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.SuperclosenessFlux

import Mathlib.Tactic.GCongr
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-! # Section 5 First-Derivative Average Bounds `|ε ∑ {η'}_j [ξ]_j|` (Method A & Method B)

This module completes the Section 5 estimates for the first-derivative average term
`ℳ_{2,\mathrm{avg}} = ε ∑_{j=0}^N {η'}_j [ξ]_j` in both the Theorem 3 regime (`lines 895–932`,
weighted penalty Cauchy–Schwarz / Method A) and the Theorem 4 regime (`lines 1277–1286`, coarse
`L^\infty`-to-`L^2` inverse inequality / Method B) under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_08912.superM2AvgConstThm3`, `abs_M2_avgDeriv_le_thm3`: Method A bound
  `C (N⁻¹ ln N)^{k + 1/2} ‖ξ‖_E`.
- `Papers.arxiv_2402_08912.superM2AvgConstThm4`, `abs_M2_avgDeriv_le_thm4`: Method B bound
  `C (N⁻¹ ln N)^{k + 1} ‖ξ‖_E`.

## Source correspondence
Section 5 (`lines 895–932` and `lines 1277–1286`).

## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

section AvgDerivTerm

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

private lemma sqrt_log_mul_inv_log_le_one {N : ℕ} (hN : 4 ≤ N) :
    Real.sqrt (Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹ ≤ 1 := by
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog
  nth_rw 2 [← Real.mul_self_sqrt hlog_pos.le]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hlog_pos).ne', one_mul]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hlog.le)

/-- Explicit constant for the Theorem 3 `ℳ_{2,\mathrm{avg}}` bound (`lines 895–932`). -/
noncomputable def superM2AvgConstThm3 (k : ℕ) (α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f : ℝ) : ℝ :=
  Real.sqrt (2 / c_lo_c) * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
    (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
      (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
        shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) +
    Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg

/-- Unfolded definition of `superM2AvgConstThm3`. -/
theorem superM2AvgConstThm3_def (k : ℕ) (α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f : ℝ) :
    superM2AvgConstThm3 k α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f =
      Real.sqrt (2 / c_lo_c) * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
        (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
          (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
            shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) +
        Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg := by rfl

/-- Method A bound on `|ε ∑_{j=0}^N {η'}_j [ξ]_j|` in the Theorem 3 regime (`lines 895–932`):
bounded by `C (N⁻¹ ln N)^{k + 1/2} ‖ξ‖_E`. -/
theorem abs_M2_avgDeriv_le_thm3 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_lo_c c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_coarse : ∀ j : Fin (N / 2), c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ ≤ β0 ⟨j.val, by omega⟩)
    (hβ0_mid : c_lo_m ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ j| ≤
      superM2AvgConstThm3 k α σ θ C_reg C_ε c_lo_c c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
  intro P η
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlog.le
  have hLpos := inv_mul_log_pos_of_four_le hN
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hCD_nn : 0 ≤ shishkinCoarseUpwindDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindDerivConst_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def]
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hTD_nn : 0 ≤ shishkinTransDerivInfConst k α σ C_reg := by
    rw [shishkinTransDerivInfConst_def]
    have := (gaussLobattoErrInfConst1_pos hk).le
    have := (gaussLobattoStabConst_pos hk).le; positivity
  have hε_le_Cε : ε ≤ C_ε := by nlinarith
  have hN_rate : (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) ≤
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le, Real.inv_rpow hp.le]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog.le (by positivity))
  have hlog_pow : Real.sqrt (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hlog.le (by linarith : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 / 2)
  let sCoarse := Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2)
  let sMid : Finset (Fin (N + 1)) := {⟨N / 2, by omega⟩}
  let sFine := Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val)
  have hsplit : ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ j =
      ε * ∑ j ∈ sCoarse, nodeAvg P (deriv η) j * nodeJump P ξ j +
      ε * ∑ j ∈ sMid, nodeAvg P (deriv η) j * nodeJump P ξ j +
      ε * ∑ j ∈ sFine, nodeAvg P (deriv η) j * nodeJump P ξ j := by
    rw [sum_split_coarse_mid_fine hN (fun j ↦ nodeAvg P (deriv η) j * nodeJump P ξ j),
      Finset.sum_singleton]; ring
  have hCoarse : |ε * ∑ j ∈ sCoarse, nodeAvg P (deriv η) j * nodeJump P ξ j| ≤
      Real.sqrt (2 / c_lo_c) * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
    let Bc := shishkinCoarseUpwindDerivConst k θ C_reg *
      (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))
    let Wc := (2 / c_lo_c) * ε ^ 2
    have hBc : 0 ≤ Bc := by positivity
    have hWc : 0 ≤ Wc := by positivity
    have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ β0 hβ0 sCoarse
      (fun j hj ↦ by
        simp only [sCoarse, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact lt_of_lt_of_le (by positivity) (hβ0_coarse ⟨j.val, hj⟩))
      (fun j ↦ nodeAvg P (deriv η) j) (W := Wc) (B := Bc) hWc hBc
      (fun j hj ↦ by
        simp only [sCoarse, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact coarse_deriv_inf_bound hN hEven hε hα hσ hτ hk hσk hθ₁ hθ₂ hdecomp hj)
      (fun j hj ↦ by
        simp only [sCoarse, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hms : P.minStep j ≤ 2 / (N : ℝ) := by
          rw [shishkinMesh_minStep_of_lt_half hN hEven hε hα hσ hτ hj]
          exact div_le_div_of_nonneg_right (by linarith [shishkinTau_pos hN hε hα hσ]) hp.le
        have hc := hβ0_coarse ⟨j.val, hj⟩
        have hdiv := div_le_div_of_nonneg_left (a := ε * P.minStep j)
          (mul_nonneg hε.le (P.minStep_nonneg j)) (by positivity) hc
        have hnum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hms hε.le)
          (show 0 ≤ c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ by positivity)
        refine (hdiv.trans hnum).trans_eq ?_
        dsimp [Wc]; field_simp [hc_c.ne', hε.ne', hp.ne']) ξ
    have hsw : (sCoarse.card : ℝ) * Wc ≤ (2 / c_lo_c) * ε ^ 2 * (N : ℝ) := by
      refine (mul_le_mul_of_nonneg_right (card_filter_lt_half_le hN) hWc).trans_eq ?_
      dsimp [Wc]; ring
    have hrt : Real.sqrt ((sCoarse.card : ℝ) * Wc) ≤
        Real.sqrt (2 / c_lo_c) * ε * Real.sqrt (N : ℝ) :=
      (Real.sqrt_le_sqrt hsw).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le])
    have hterm : ε * Real.sqrt (N : ℝ) * (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
        (2 * C_ε + 1) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      have h1' : ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ)) ≤
          C_ε * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by
        have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ)) =
            (N : ℝ) * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by
          calc Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ))
              = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) := by rw [Real.sqrt_eq_rpow]
            _ = (N : ℝ) ^ (1 / 2 + -(k : ℝ)) := (Real.rpow_add hp _ _).symm
            _ = (N : ℝ) ^ ((1 : ℝ) + -((k : ℝ) + 1 / 2)) := by congr 1; ring
            _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := Real.rpow_add hp _ _
            _ = (N : ℝ) * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by rw [Real.rpow_one]
        calc
          ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ))
            = (ε * (N : ℝ)) * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by rw [mul_assoc ε, hpow]; ring
          _ ≤ C_ε * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
              mul_le_mul_of_nonneg_right hεN (Real.rpow_nonneg hp.le _)
      have h2' : ε * Real.sqrt (N : ℝ) * (ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
          (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by
        have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (1 / 2 - σ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]; congr 1
        have hN_le : (N : ℝ) ^ (1 / 2 - σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * Real.sqrt (N : ℝ) * (ε⁻¹ * (N : ℝ) ^ (-σ))
            = (ε * ε⁻¹) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (-σ)) := by ring
          _ = (N : ℝ) ^ (1 / 2 - σ) := by rw [mul_inv_cancel₀ hε.ne', one_mul, hpow]
          _ ≤ _ := hN_le
      nlinarith [h1', h2', hN_rate]
    have hcomb : Real.sqrt ((sCoarse.card : ℝ) * Wc) * Bc ≤
        Real.sqrt (2 / c_lo_c) * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      have hm := mul_le_mul_of_nonneg_right hrt hBc
      have hfac := mul_le_mul_of_nonneg_left hterm
        (show 0 ≤ Real.sqrt (2 / c_lo_c) * shishkinCoarseUpwindDerivConst k θ C_reg by positivity)
      exact hm.trans ((by dsimp [Bc]; ring :
        Real.sqrt (2 / c_lo_c) * ε * Real.sqrt (N : ℝ) * Bc =
          Real.sqrt (2 / c_lo_c) * shishkinCoarseUpwindDerivConst k θ C_reg *
            (ε * Real.sqrt (N : ℝ) * (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)))).le.trans
        (hfac.trans_eq (by ring)))
    exact hcs.trans (mul_le_mul_of_nonneg_right hcomb (ddgEnergyNorm_nonneg P ε γ β0 ξ))
  have hMid : |ε * ∑ j ∈ sMid, nodeAvg P (deriv η) j * nodeJump P ξ j| ≤
      (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
        (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
          shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
    let Bm := (1 / 2 : ℝ) * (shishkinCoarseUpwindDerivConst k θ C_reg *
        (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) +
      shishkinTransDerivInfConst k α σ C_reg *
        (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k +
          ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)))
    let Wm := (2 * σ / (α * c_lo_m)) * ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ)
    have hBm : 0 ≤ Bm := by have := pow_nonneg hLpos.le k; positivity
    have hWm : 0 ≤ Wm := by positivity
    have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ β0 hβ0 sMid
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact lt_of_lt_of_le hc_m hβ0_mid)
      (fun j ↦ nodeAvg P (deriv η) j) (W := Wm) (B := Bm) hWm hBm
      (fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]
        exact mid_deriv_avg_bound hN hEven hε hα hσ hτ hk hσk hθ₁ hθ₂ hdecomp)
      (fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj, shishkinMesh_minStep_half hN hEven hε hα hσ hτ,
          shishkinTau_def]
        refine (div_le_div_of_nonneg_left (a := ε * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)))
          (by positivity) hc_m hβ0_mid).trans_eq ?_
        dsimp [Wm]; field_simp [hα.ne', hc_m.ne', hp.ne']) ξ
    have hrt : Real.sqrt ((sMid.card : ℝ) * Wm) ≤
        Real.sqrt (2 * σ / (α * c_lo_m)) * ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (Real.log (N : ℝ)) := by
      have hcard1 : (sMid.card : ℝ) * Wm = Wm := by simp [sMid]
      rw [hcard1]
      have hNhalf : (N : ℝ)⁻¹ = ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hp.le, ← Real.rpow_neg_one (N : ℝ)]
        congr 1; ring
      dsimp [Wm]
      rw [hNhalf, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le,
        Real.sqrt_sq (Real.rpow_nonneg hp.le _)]
    have hmul_pow : (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) * Real.sqrt (Real.log (N : ℝ)) ≤
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le, Real.inv_rpow hp.le]
      exact mul_le_mul_of_nonneg_left hlog_pow (inv_nonneg.mpr (Real.rpow_nonneg hp.le _))
    have hB1 : ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
        (2 * C_ε + 1) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      have ht1 : ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
            (N : ℝ) ^ (-(k : ℝ)) ≤
          C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hNsum : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) =
            (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) * (N : ℝ) ^ (-(k : ℝ))
            = ε * ((N : ℝ) ^ (-((k : ℝ) + 1 / 2)) * Real.sqrt (Real.log (N : ℝ))) := by
              rw [← hNsum]; ring
          _ ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
              mul_le_mul hε_le_Cε hmul_pow (by positivity) hCε
      have ht2 : ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
            (ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hN_le : (N : ℝ) ^ (-((1 / 2 : ℝ) + σ)) ≤ (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        have hNsum : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-σ) =
            (N : ℝ) ^ (-((1 / 2 : ℝ) + σ)) := by rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) * (ε⁻¹ * (N : ℝ) ^ (-σ))
            = (ε * ε⁻¹) * ((N : ℝ) ^ (-((1 / 2 : ℝ) + σ)) * Real.sqrt (Real.log (N : ℝ))) := by
              rw [← hNsum]; ring
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
              rw [mul_inv_cancel₀ hε.ne', one_mul]
              exact (mul_le_mul_of_nonneg_right hN_le (Real.sqrt_nonneg _)).trans hmul_pow
      linarith
    have hB2 : ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
          (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k +
            ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) ≤
        (C_ε + 1) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      have ht1 : ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k ≤
          C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) =
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le,
            Real.inv_rpow hp.le, Real.sqrt_eq_rpow]
        have heq : (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k =
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
          rw [h1, ← Real.rpow_natCast ((N : ℝ)⁻¹ * Real.log (N : ℝ)) k,
            ← Real.rpow_add hLpos, add_comm (1 / 2 : ℝ) (k : ℝ)]
        calc
          ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k
            = ε * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
                ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k) := by ring
          _ = ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by rw [heq]
          _ ≤ _ := mul_le_mul_of_nonneg_right hε_le_Cε (Real.rpow_nonneg hLpos.le _)
      have ht2 : ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
            (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hNsum : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) * (N : ℝ) ^ (-σ) =
            (N : ℝ) ^ (1 / 2 - σ) := by
          nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
        have hN_le : (N : ℝ) ^ (1 / 2 - σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ)) *
              (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ))
            = (ε * ε⁻¹) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) * (N : ℝ) ^ (-σ)) *
                (Real.sqrt (Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ 1 * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) * 1 := by
              rw [mul_inv_cancel₀ hε.ne', hNsum]
              exact mul_le_mul (by simpa using hN_le) (sqrt_log_mul_inv_log_le_one hN)
                (by positivity) (by positivity)
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by simpa using hN_rate
      linarith
    have hcomb : Real.sqrt ((sMid.card : ℝ) * Wm) * Bm ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
          (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
            shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      have hm := mul_le_mul_of_nonneg_right hrt hBm
      have hlin := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hB1 hCD_nn) (mul_le_mul_of_nonneg_left hB2 hTD_nn))
        (show 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) by positivity)
      exact hm.trans ((by dsimp [Bm]; ring :
        Real.sqrt (2 * σ / (α * c_lo_m)) * ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (Real.log (N : ℝ)) * Bm = _).le.trans (hlin.trans_eq (by ring)))
    exact hcs.trans (mul_le_mul_of_nonneg_right hcomb (ddgEnergyNorm_nonneg P ε γ β0 ξ))
  have hFine := abs_eps_sum_fine_nodeAvg_deriv_le (θ := θ) hN hEven hε hα hγ hσ hτ hk hc_f
    (Or.inl rfl) β0 hβ0 (fun j hj ↦ by simpa using hβ0_fine j hj) hdecomp ξ
  dsimp only at hFine
  rw [show (k : ℝ) + (1 : ℝ) / 2 = (k : ℝ) + 1 / 2 from rfl] at hFine
  rw [hsplit, superM2AvgConstThm3_def]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hCoarse hMid)) hFine)).trans_eq (by ring)

/-- Explicit constant for the Theorem 4 `ℳ_{2,\mathrm{avg}}` bound (`lines 1277–1286`). -/
noncomputable def superM2AvgConstThm4 (k : ℕ) (α γ σ θ C_reg C_ε c_lo_m c_lo_f : ℝ) : ℝ :=
  2 * ((k : ℝ) + 1) / Real.sqrt γ * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
    (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
      (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
        shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) +
    Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg

/-- Unfolded definition of `superM2AvgConstThm4`. -/
theorem superM2AvgConstThm4_def (k : ℕ) (α γ σ θ C_reg C_ε c_lo_m c_lo_f : ℝ) :
    superM2AvgConstThm4 k α γ σ θ C_reg C_ε c_lo_m c_lo_f =
      2 * ((k : ℝ) + 1) / Real.sqrt γ * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
        (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
          (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
            shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) +
        Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg := by rfl

/-- Method B bound on `|ε ∑_{j=0}^N {η'}_j [ξ]_j|` in the Theorem 4 regime (`lines 1277–1286`):
uses coarse `L^\infty`-to-`L^2` inverse inequalities on `j < N / 2` (requiring no lower bound on
`β_{0,j}` on the coarse mesh) to reach `C (N⁻¹ ln N)^{k + 1} ‖ξ‖_E`. -/
theorem abs_M2_avgDeriv_le_thm4 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 < γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hσk : (k + 2 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε)
    (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_mid : c_lo_m * (N : ℝ)⁻¹ ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ 2 ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ.1 j| ≤
      superM2AvgConstThm4 k α γ σ θ C_reg C_ε c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hLpos := inv_mul_log_pos_of_four_le hN
  have hσk1 : (k + 1 : ℝ) ≤ σ := by linarith
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hCD_nn : 0 ≤ shishkinCoarseUpwindDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindDerivConst_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def]
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hTD_nn : 0 ≤ shishkinTransDerivInfConst k α σ C_reg := by
    rw [shishkinTransDerivInfConst_def]
    have := (gaussLobattoErrInfConst1_pos hk).le
    have := (gaussLobattoStabConst_pos hk).le; positivity
  have hε_le_CεN2 : ε ≤ C_ε * (N : ℝ) ^ (-2 : ℝ) :=
    ((le_div_iff₀ (sq_pos_of_pos hp)).mpr hεN2).trans_eq (by
      rw [div_eq_mul_inv, Real.rpow_neg hp.le, Real.rpow_two])
  have hN_rate : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
    have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
    rwa [show ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1) =
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) by norm_cast] at this
  let sCoarse := Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2)
  let sMid : Finset (Fin (N + 1)) := {⟨N / 2, by omega⟩}
  let sFine := Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val)
  have hsplit : ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ.1 j =
      ε * ∑ j ∈ sCoarse, nodeAvg P (deriv η) j * nodeJump P ξ.1 j +
      ε * ∑ j ∈ sMid, nodeAvg P (deriv η) j * nodeJump P ξ.1 j +
      ε * ∑ j ∈ sFine, nodeAvg P (deriv η) j * nodeJump P ξ.1 j := by
    rw [sum_split_coarse_mid_fine hN (fun j ↦ nodeAvg P (deriv η) j * nodeJump P ξ.1 j),
      Finset.sum_singleton]; ring
  have hCoarse : |ε * ∑ j ∈ sCoarse, nodeAvg P (deriv η) j * nodeJump P ξ.1 j| ≤
      2 * ((k : ℝ) + 1) / Real.sqrt γ * shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hsum_coarse : ∑ j ∈ sCoarse, nodeAvg P (deriv η) j * nodeJump P ξ.1 j =
        ∑ j : Fin (N / 2), nodeAvg P (deriv η) ⟨j.val, by omega⟩ *
          nodeJump P ξ.1 ⟨j.val, by omega⟩ := by
      let f_emb : Fin (N / 2) ↪ Fin (N + 1) :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hmap : Finset.univ.map f_emb = sCoarse := by
        ext j; simp only [sCoarse, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact i.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩⟩
      rw [← hmap, Finset.sum_map Finset.univ f_emb]; rfl
    have htr : ∀ j : Fin (N / 2),
        |rightLim ξ.1 (P.node ⟨j.val, by omega⟩)| ≤
          ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 ∧
        |leftLim ξ.1 (P.node ⟨j.val + 1, by omega⟩)| ≤
          ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 := fun j ↦ by
      let jc : Fin N := ⟨j.val, j.isLt.trans h2⟩
      have hinv : (P.cellLen jc) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.rpow_neg (P.cellLen_pos jc).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
        exact Real.sqrt_le_sqrt (inv_le_of_inv_le₀ hp
          ((one_div (N : ℝ)).symm ▸
            one_div_le_shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ j.isLt))
      have hr := abs_rightLim_dgSpace_le_cellNorm P ξ jc
      have hl := abs_leftLim_dgSpace_le_cellNorm P ξ jc
      refine ⟨hr.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv (by positivity)) (cellNorm_nonneg P jc _)), ?_⟩
      simpa [jc, Fin.succ] using hl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by positivity)) (cellNorm_nonneg P jc _))
    have hjmp_sum : ∑ j : Fin (N / 2), |nodeJump P ξ.1 ⟨j.val, by omega⟩| ≤
        2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
          ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 := by
      have hterm : ∀ j : Fin (N / 2), |nodeJump P ξ.1 ⟨j.val, by omega⟩| ≤
          ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 +
          (if h0 : 0 < j.val then ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            cellNorm P ⟨j.val - 1, by omega⟩ ξ.1 else 0) := fun j ↦ by
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · have h0 : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
          rw [h0, nodeJump_zero, dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
          have := (htr j).1; rwa [h0, P.node_zero_eq] at this
        · have hp0 : 0 < j.val := Nat.pos_of_ne_zero hj0
          rw [nodeJump_interior P _ hp0 (by dsimp; omega), dite_eq_left_of_eq_true (eq_true hp0)]
          have hR := (htr j).1
          have hL := (htr ⟨j.val - 1, by omega⟩).2
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨j.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at hL
          exact (abs_sub _ _).trans (add_le_add hR hL)
      let g : Fin (N / 2) → ℝ := fun j ↦
        ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1
      have hshift : ∑ j : Fin (N / 2), (if h0 : 0 < j.val then g ⟨j.val - 1, by omega⟩ else 0) ≤
          ∑ j : Fin (N / 2), g j := by
        have hfilt : ∑ j : Fin (N / 2), (if h0 : 0 < j.val then g ⟨j.val - 1, by omega⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (N / 2) ↦ 0 < j.val),
              g ⟨j.val - 1, by omega⟩ := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (N / 2) ↦ 0 < j.val),
              g ⟨j.val - 1, by omega⟩ =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (N / 2) ↦ i.val + 1 < N / 2), g i := by
          refine Finset.sum_nbij' (fun j ↦ ⟨j.val - 1, by omega⟩)
            (fun i ↦ ⟨(i.val + 1) % (N / 2), Nat.mod_lt _ (by omega)⟩)
            (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              rw [Nat.mod_eq_of_lt hi]; omega)
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              ext; dsimp; rw [Nat.sub_add_cancel hj, Nat.mod_eq_of_lt j.isLt])
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              ext; dsimp; rw [Nat.mod_eq_of_lt hi]; omega)
            (fun j _ ↦ rfl)
        rw [hfilt, hbij]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
          mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (cellNorm_nonneg P _ _)
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [Finset.sum_add_distrib]
      have h2eq : 2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
          ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 =
        2 * ∑ j : Fin (N / 2), g j := by dsimp [g]; rw [← Finset.mul_sum]; ring
      linarith [hshift, h2eq]
    have hcs_xi : ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 ≤
        Real.sqrt (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 := by
      have hcs := cs_finset_sum Finset.univ (fun _ : Fin (N / 2) ↦ (1 : ℝ))
        (fun j : Fin (N / 2) ↦ cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, cellNorm_sq] at hcs
      have hcard : Real.sqrt ((N / 2 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self N 2)
      have hE_c : Real.sqrt (∑ j : Fin (N / 2), cellNormSq P ⟨j.val, j.isLt.trans h2⟩ ξ.1) ≤
          (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 :=
        (Real.sqrt_le_sqrt (by
          rw [Partition1D.sum_cells_split (N / 2) h2 (fun j ↦ cellNormSq P j ξ.1)]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))).trans
          (sqrt_sum_l2_le_ddgEnergyNorm P hε.le hγ hβ0 ξ.1)
      exact hcs.trans ((mul_le_mul hcard hE_c (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    have hbd_all : |ε * ∑ j ∈ sCoarse, nodeAvg P (deriv η) j * nodeJump P ξ.1 j| ≤
        ε * (shishkinCoarseUpwindDerivConst k θ C_reg *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))) *
          (2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            (Real.sqrt (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1)) := by
      rw [hsum_coarse, abs_mul, abs_of_pos hε]
      have hsum_bd : |∑ j : Fin (N / 2), nodeAvg P (deriv η) ⟨j.val, by omega⟩ *
            nodeJump P ξ.1 ⟨j.val, by omega⟩| ≤
          (shishkinCoarseUpwindDerivConst k θ C_reg *
            (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))) *
            ∑ j : Fin (N / 2), |nodeJump P ξ.1 ⟨j.val, by omega⟩| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (coarse_deriv_inf_bound hN hEven hε hα hσ hτ hk hσk1 hθ₁ hθ₂ hdecomp j.isLt)
          (abs_nonneg _)
      have htot := hsum_bd.trans (mul_le_mul_of_nonneg_left (hjmp_sum.trans
        (mul_le_mul_of_nonneg_left hcs_xi (by positivity))) (by positivity))
      exact (mul_le_mul_of_nonneg_left htot hε.le).trans_eq (by ring)
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hp.le
    have hterm_rate : ε * (N : ℝ) * (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
        (2 * C_ε + 1) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      have h1' : ε * (N : ℝ) * (N : ℝ) ^ (-(k : ℝ)) ≤ C_ε * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
        have hpow : (N : ℝ) * (N : ℝ) ^ (-(k : ℝ)) = (N : ℝ) ^ 2 * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hp]
          nth_rw 1 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε * (N : ℝ) * (N : ℝ) ^ (-(k : ℝ))
            = (ε * (N : ℝ) ^ 2) * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
              rw [mul_assoc ε (N : ℝ), hpow]; ring
          _ ≤ C_ε * (N : ℝ) ^ (-((k : ℝ) + 1)) := mul_le_mul_of_nonneg_right hεN2 (by positivity)
      have h2' : ε * (N : ℝ) * (ε⁻¹ * (N : ℝ) ^ (-σ)) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) := by
        have hNsum : (N : ℝ) * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (1 - σ) := by
          nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1
        have hle : (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * (N : ℝ) * (ε⁻¹ * (N : ℝ) ^ (-σ))
            = (ε * ε⁻¹) * ((N : ℝ) * (N : ℝ) ^ (-σ)) := by ring
          _ = (N : ℝ) ^ (1 - σ) := by rw [mul_inv_cancel₀ hε.ne', one_mul, hNsum]
          _ ≤ _ := hle
      nlinarith [h1', h2', hN_rate]
    refine hbd_all.trans ?_
    have hlhs_eq : ε * (shishkinCoarseUpwindDerivConst k θ C_reg *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))) *
          (2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            (Real.sqrt (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1)) =
        (2 * ((k : ℝ) + 1) / Real.sqrt γ * shishkinCoarseUpwindDerivConst k θ C_reg) *
          (ε * (N : ℝ) * (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))) *
          ddgEnergyNorm P ε γ β0 ξ.1 := by
      rw [div_eq_mul_inv]
      calc
        ε * (shishkinCoarseUpwindDerivConst k θ C_reg *
              (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))) *
              (2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
                (Real.sqrt (N : ℝ) * (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1))
          = (2 * ((k : ℝ) + 1) * (Real.sqrt γ)⁻¹ * shishkinCoarseUpwindDerivConst k θ C_reg) *
              (ε * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ))) *
              ddgEnergyNorm P ε γ β0 ξ.1 := by ring
        _ = _ := by rw [hsqN]
    rw [hlhs_eq]
    have hE_nn := ddgEnergyNorm_nonneg P ε γ β0 ξ.1
    have hfac := mul_le_mul_of_nonneg_left hterm_rate
      (show 0 ≤ 2 * ((k : ℝ) + 1) / Real.sqrt γ * shishkinCoarseUpwindDerivConst k θ C_reg by
        positivity)
    exact (mul_le_mul_of_nonneg_right hfac hE_nn).trans_eq (by ring)
  have hMid : |ε * ∑ j ∈ sMid, nodeAvg P (deriv η) j * nodeJump P ξ.1 j| ≤
      (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
        (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
          shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    let Bm := (1 / 2 : ℝ) * (shishkinCoarseUpwindDerivConst k θ C_reg *
        (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) +
      shishkinTransDerivInfConst k α σ C_reg *
        (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k +
          ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)))
    let Wm := (2 * σ / (α * c_lo_m)) * ε ^ 2 * Real.log (N : ℝ)
    have hBm : 0 ≤ Bm := by have := pow_nonneg hLpos.le k; positivity
    have hWm : 0 ≤ Wm := by positivity
    have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ.le β0 hβ0 sMid
      (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact lt_of_lt_of_le (by positivity) hβ0_mid)
      (fun j ↦ nodeAvg P (deriv η) j) (W := Wm) (B := Bm) hWm hBm
      (fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]
        exact mid_deriv_avg_bound hN hEven hε hα hσ hτ hk hσk1 hθ₁ hθ₂ hdecomp)
      (fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj, shishkinMesh_minStep_half hN hEven hε hα hσ hτ,
          shishkinTau_def]
        have hdiv := div_le_div_of_nonneg_left
          (a := ε * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)))
          (by positivity) (by positivity) hβ0_mid
        refine hdiv.trans_eq ?_
        dsimp [Wm]; field_simp [hα.ne', hc_m.ne', hp.ne']) ξ.1
    have hrt : Real.sqrt ((sMid.card : ℝ) * Wm) ≤
        Real.sqrt (2 * σ / (α * c_lo_m)) * ε * Real.sqrt (Real.log (N : ℝ)) := by
      have hcard1 : (sMid.card : ℝ) * Wm = Wm := by simp [sMid]
      rw [hcard1]; dsimp [Wm]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
    have hlog_bd : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
        _ = Real.log (N : ℝ) := Real.rpow_one _
    have hlog_pow : Real.sqrt (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (k + 1) :=
      hlog_bd.trans (le_self_pow₀ hlog.le (by omega))
    have hB1 : ε * Real.sqrt (Real.log (N : ℝ)) *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
        (2 * C_ε + 1) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      have ht1 : ε * Real.sqrt (Real.log (N : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) ≤
          C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hN_pow : (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) =
            (N : ℝ) ^ (-((k : ℝ) + 2)) := by rw [← Real.rpow_add hp]; congr 1; ring
        have hN_le : (N : ℝ) ^ (-((k : ℝ) + 2)) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * Real.sqrt (Real.log (N : ℝ)) * (N : ℝ) ^ (-(k : ℝ))
            ≤ (C_ε * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-(k : ℝ)) *
                Real.sqrt (Real.log (N : ℝ)) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hε_le_CεN2 (Real.sqrt_nonneg _))
                (Real.rpow_nonneg hp.le _)).trans_eq (by ring)
          _ = C_ε * ((N : ℝ) ^ (-((k : ℝ) + 2)) * Real.sqrt (Real.log (N : ℝ))) := by
              rw [mul_assoc C_ε, hN_pow]; ring
          _ ≤ C_ε * ((N : ℝ) ^ (-((k : ℝ) + 1)) * (Real.log (N : ℝ)) ^ (k + 1)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul hN_le hlog_pow (Real.sqrt_nonneg _)
                (Real.rpow_nonneg hp.le _)) hCε
          _ = C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
              rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k + 1),
                ← Real.rpow_neg hp.le]; norm_cast
      have ht2 : ε * Real.sqrt (Real.log (N : ℝ)) * (ε⁻¹ * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hN_le : (N : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * Real.sqrt (Real.log (N : ℝ)) * (ε⁻¹ * (N : ℝ) ^ (-σ))
            = (ε * ε⁻¹) * ((N : ℝ) ^ (-σ) * Real.sqrt (Real.log (N : ℝ))) := by ring
          _ ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) * (Real.log (N : ℝ)) ^ (k + 1) := by
              rw [mul_inv_cancel₀ hε.ne', one_mul]
              exact mul_le_mul hN_le hlog_pow (Real.sqrt_nonneg _) (Real.rpow_nonneg hp.le _)
          _ = ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
              rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k + 1),
                ← Real.rpow_neg hp.le]; norm_cast
      linarith
    have hB2 : ε * Real.sqrt (Real.log (N : ℝ)) *
          (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k +
            ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) ≤
        (C_ε + 1) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      have ht1 : ε * Real.sqrt (Real.log (N : ℝ)) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k ≤
          C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hε_N : ε ≤ C_ε * (N : ℝ)⁻¹ :=
          hε_le_CεN2.trans (mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)).trans_eq
              (Real.rpow_neg_one N)) hCε)
        have hprod : ε * Real.sqrt (Real.log (N : ℝ)) ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) := by
          refine (mul_le_mul hε_N hlog_bd (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_; ring
        calc
          ε * Real.sqrt (Real.log (N : ℝ)) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k
            ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right hprod (pow_nonneg hLpos.le k)
          _ = C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by rw [pow_succ']; ring
      have ht2 : ε * Real.sqrt (Real.log (N : ℝ)) *
            (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have hNsum : (N : ℝ) * (N : ℝ) ^ (-σ) = (N : ℝ) ^ (1 - σ) := by
          nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1
        have hN_le : (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * Real.sqrt (Real.log (N : ℝ)) *
              (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ))
            = (ε * ε⁻¹) * ((N : ℝ) * (N : ℝ) ^ (-σ)) *
                (Real.sqrt (Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ 1 * (N : ℝ) ^ (-((k : ℝ) + 1)) * 1 := by
              rw [mul_inv_cancel₀ hε.ne', hNsum]
              exact mul_le_mul (by simpa using hN_le) (sqrt_log_mul_inv_log_le_one hN)
                (by positivity) (by positivity)
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by simpa using hN_rate
      linarith
    have hcomb : Real.sqrt ((sMid.card : ℝ) * Wm) * Bm ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) *
          (shishkinCoarseUpwindDerivConst k θ C_reg * (2 * C_ε + 1) +
            shishkinTransDerivInfConst k α σ C_reg * (C_ε + 1)) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      have hm := mul_le_mul_of_nonneg_right hrt hBm
      have hlin := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hB1 hCD_nn) (mul_le_mul_of_nonneg_left hB2 hTD_nn))
        (show 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * σ / (α * c_lo_m)) by positivity)
      exact hm.trans ((by dsimp [Bm]; ring :
        Real.sqrt (2 * σ / (α * c_lo_m)) * ε * Real.sqrt (Real.log (N : ℝ)) * Bm = _).le.trans
        (hlin.trans_eq (by ring)))
    exact hcs.trans (mul_le_mul_of_nonneg_right hcomb (ddgEnergyNorm_nonneg P ε γ β0 ξ.1))
  have hFine := abs_eps_sum_fine_nodeAvg_deriv_le (θ := θ) hN hEven hε hα hγ.le hσ hτ hk hc_f
    (Or.inr rfl) β0 hβ0 (fun j hj ↦ by simpa using hβ0_fine j hj) hdecomp ξ.1
  dsimp only at hFine
  rw [show (k : ℝ) + (2 : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at hFine
  rw [hsplit, superM2AvgConstThm4_def]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hCoarse hMid)) hFine)).trans_eq (by ring)

end AvgDerivTerm

end Papers.arxiv_2402_08912
