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

public import Papers.arxiv_2402_08912.SecondDerivTraceHelpers

import Mathlib.Tactic.GCongr
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-! # Section 5 Unified Fine `ℳ_{2,\mathrm{jmp2}}` Bound and Theorem 3 `ℳ_{2,\mathrm{jmp2}}` Bound

This module formalizes the unified fine-mesh `ℳ_{2,\mathrm{jmp2}}` Cauchy–Schwarz estimate for
`β_{0,j} ≥ c_lo_f N^{r_exp}` (`r_exp ∈ {1, 2}`), together with the Theorem 3
(`(N⁻¹ ln N)^{k + 1/2}`) estimate for the interior second-derivative jump term
`ℳ_{2,\mathrm{jmp2}}`, under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_08912.abs_eps_sum_fine_jump2_le`: unified fine-mesh `ℳ_{2,\mathrm{jmp2}}`
  estimate on `N / 2 < j < N`.
- `Papers.arxiv_2402_08912.superM2Jmp2ConstThm3`,
  `Papers.arxiv_2402_08912.abs_M2_jump2_le_thm3`: Theorem 3 bound on `ℳ_{2,\mathrm{jmp2}}`
  of order `(N⁻¹ ln N)^{k + 1/2}`.

## Source correspondence
Section 5 (`lines 933–976`).

## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Unified Fine `ℳ_{2,\mathrm{jmp2}}` Bound and Theorem 3 Estimate -/

section Jump2AndThm3

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Unified fine-mesh second-derivative jump bound on `N / 2 < j < N` when
`β_{0,j} ≥ c_lo_f * N^{r_exp}` with `r_exp ∈ {1, 2}`: bounded by
`4 |β_1| (σ / α) √(2 σ / (α c_lo_f)) C_inf'' (N⁻¹ ln N)^{k + r_exp / 2} ‖ξ‖_E`. -/
theorem abs_eps_sum_fine_jump2_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk2 : 2 ≤ k)
    {c_lo_f r_exp : ℝ} (hc_f : 0 < c_lo_f) (hr_exp : r_exp = 1 ∨ r_exp = 2)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ r_exp ≤ β0 j)
    (β1 : ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    let sF := Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N)
    |ε * ∑ j ∈ sF, (β1 * P.minStep j * nodeJump P (deriv (deriv η)) j) * nodeJump P ξ j| ≤
      4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
        shishkinFineDeriv2InfConst k α σ C_reg *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + r_exp / 2) * ddgEnergyNorm P ε γ β0 ξ := by
  intro P η sF
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := hlog_pos.le
  have hLpos := inv_mul_log_pos_of_four_le hN
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hCF2_nn : 0 ≤ shishkinFineDeriv2InfConst k α σ C_reg := by
    rw [shishkinFineDeriv2InfConst_def]
    have := (gaussLobattoErrInfConst2_pos (by omega : 1 ≤ k)).le; positivity
  let wFun : Fin (N + 1) → ℝ := fun j ↦ β1 * P.minStep j * nodeJump P (deriv (deriv η)) j
  let Bf := 4 * |β1| * (σ / α) * shishkinFineDeriv2InfConst k α σ C_reg * ε⁻¹ *
    ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k
  let Wf := (2 * σ / (α * c_lo_f)) * ε ^ 2 * (N : ℝ) ^ (-(r_exp + 1)) * Real.log (N : ℝ)
  have hBf : 0 ≤ Bf := by have := pow_nonneg hLpos.le k; positivity
  have hWf : 0 ≤ Wf := by positivity
  have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ β0 hβ0 sF
    (fun j hj ↦ by
      simp only [sF, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact lt_of_lt_of_le (by positivity) (hβ0_fine j hj.1))
    wFun (W := Wf) (B := Bf) hWf hBf
    (fun j hj ↦ by
      simp only [sF, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hms : P.minStep j = 2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ) := by
        rw [shishkinMesh_minStep_of_gt_half hN hEven hε hα hσ hτ hj.1, shishkinTau_def]
      have hjb := fine_deriv2_jump_bound (θ := θ) hN hEven hε hα hσ hτ hk2 hdecomp hj.1 hj.2
      dsimp [wFun]
      rw [abs_mul, abs_mul, abs_of_pos (P.minStep_pos j), hms]
      refine (mul_le_mul_of_nonneg_left hjb (by positivity)).trans_eq ?_
      have hLpow : ((N : ℝ)⁻¹ * Real.log (N : ℝ)) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) =
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hε_eq : ε * (ε ^ 2)⁻¹ = ε⁻¹ := by field_simp [hε.ne']
      dsimp [Bf]
      calc
        |β1| * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)) *
            (2 * (shishkinFineDeriv2InfConst k α σ C_reg * (ε ^ 2)⁻¹ *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1)))
          = 4 * |β1| * (σ / α) * shishkinFineDeriv2InfConst k α σ C_reg * (ε * (ε ^ 2)⁻¹) *
              (((N : ℝ)⁻¹ * Real.log (N : ℝ)) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1)) := by
            ring
        _ = _ := by rw [hε_eq, hLpow])
    (fun j hj ↦ by
      simp only [sF, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [shishkinMesh_minStep_of_gt_half hN hEven hε hα hσ hτ hj.1, shishkinTau_def]
      have hdiv := div_le_div_of_nonneg_left
        (a := ε * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)))
        (by positivity) (by positivity) (hβ0_fine j hj.1)
      refine hdiv.trans_eq ?_
      have hNs : (N : ℝ) ^ (-(r_exp + 1)) = ((N : ℝ) * (N : ℝ) ^ r_exp)⁻¹ := by
        rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one,
          mul_comm ((N : ℝ) ^ r_exp) (N : ℝ)]
      dsimp [Wf]; rw [hNs]; ring) ξ
  have hsw : (sF.card : ℝ) * Wf ≤
      (2 * σ / (α * c_lo_f)) * ε ^ 2 * (N : ℝ) ^ (-r_exp) * Real.log (N : ℝ) := by
    refine (mul_le_mul_of_nonneg_right card_filter_interior_fine_le hWf).trans_eq ?_
    have hNs : (N : ℝ) * (N : ℝ) ^ (-(r_exp + 1)) = (N : ℝ) ^ (-r_exp) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hp]; congr 1; ring
    dsimp [Wf]
    calc
      (N : ℝ) * ((2 * σ / (α * c_lo_f)) * ε ^ 2 * (N : ℝ) ^ (-(r_exp + 1)) * Real.log (N : ℝ))
        = (2 * σ / (α * c_lo_f)) * ε ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-(r_exp + 1))) *
            Real.log (N : ℝ) := by ring
      _ = _ := by rw [hNs]
  have hrt : Real.sqrt ((sF.card : ℝ) * Wf) ≤
      Real.sqrt (2 * σ / (α * c_lo_f)) * ε * (N : ℝ) ^ (-(r_exp / 2)) *
        Real.sqrt (Real.log (N : ℝ)) := by
    have hNsq : (N : ℝ) ^ (-r_exp) = ((N : ℝ) ^ (-(r_exp / 2))) ^ 2 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hp.le]; congr 1; ring
    refine (Real.sqrt_le_sqrt hsw).trans_eq ?_
    rw [hNsq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le,
      Real.sqrt_sq (Real.rpow_nonneg hp.le _)]
  have hlog_bd : Real.sqrt (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (r_exp / 2) := by
    rw [Real.sqrt_eq_rpow]
    rcases hr_exp with rfl | rfl
    · exact le_rfl
    · exact Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
  have hpow_comb : (N : ℝ) ^ (-(r_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k ≤
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + r_exp / 2) := by
    have h1 : (N : ℝ) ^ (-(r_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) ≤
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (r_exp / 2) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le, Real.inv_rpow hp.le]
      exact mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    calc
      (N : ℝ) ^ (-(r_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k
        ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (r_exp / 2) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k : ℝ) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hLpos.le k)
      _ = ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + r_exp / 2) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
  have hcomb : Real.sqrt ((sF.card : ℝ) * Wf) * Bf ≤
      4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
        shishkinFineDeriv2InfConst k α σ C_reg *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + r_exp / 2) := by
    have hm := mul_le_mul_of_nonneg_right hrt hBf
    have hpre : Real.sqrt (2 * σ / (α * c_lo_f)) * ε * (N : ℝ) ^ (-(r_exp / 2)) *
          Real.sqrt (Real.log (N : ℝ)) * Bf =
        4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
          shishkinFineDeriv2InfConst k α σ C_reg *
          ((N : ℝ) ^ (-(r_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k) := by
      dsimp [Bf]
      calc
        Real.sqrt (2 * σ / (α * c_lo_f)) * ε * (N : ℝ) ^ (-(r_exp / 2)) *
            Real.sqrt (Real.log (N : ℝ)) *
            (4 * |β1| * (σ / α) * shishkinFineDeriv2InfConst k α σ C_reg * ε⁻¹ *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k)
          = 4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
              shishkinFineDeriv2InfConst k α σ C_reg * (ε * ε⁻¹) *
              ((N : ℝ) ^ (-(r_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
                ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hε.ne', mul_one]
    exact hm.trans (hpre.le.trans (mul_le_mul_of_nonneg_left hpow_comb (by positivity)))
  exact hcs.trans (mul_le_mul_of_nonneg_right hcomb (ddgEnergyNorm_nonneg P ε γ β0 ξ))

/-- Explicit constant for the Theorem 3 `ℳ_{2,\mathrm{jmp2}}` bound (`lines 933–976`). -/
noncomputable def superM2Jmp2ConstThm3
    (k : ℕ) (α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f : ℝ) : ℝ :=
  4 * |β1| * Real.sqrt (2 / c_lo_c) * C_ε *
      (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) +
    |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
      (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
          shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
          shishkinTransDeriv2InfConst k α σ C_reg) +
        C_reg + shishkinTransDeriv2InfConst k α σ C_reg) +
    4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
      shishkinFineDeriv2InfConst k α σ C_reg

/-- Unfolded definition of `superM2Jmp2ConstThm3`. -/
theorem superM2Jmp2ConstThm3_def
    (k : ℕ) (α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f : ℝ) :
    superM2Jmp2ConstThm3 k α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f =
      4 * |β1| * Real.sqrt (2 / c_lo_c) * C_ε *
          (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) +
        |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
          (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
              shishkinTransDeriv2InfConst k α σ C_reg) +
            C_reg + shishkinTransDeriv2InfConst k α σ C_reg) +
        4 * |β1| * (σ / α) * Real.sqrt (2 * σ / (α * c_lo_f)) *
          shishkinFineDeriv2InfConst k α σ C_reg := by rfl

/-- Bound on `|ε ∑_{j=1}^{N-1} β_1 Δh_j [η'']_j [ξ]_j|` in the Theorem 3 regime (`lines 933–976`):
bounded by `C (N⁻¹ ln N)^{k + 1/2} ‖ξ‖_E`. -/
theorem abs_M2_jump2_le_thm3 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_lo_c c_lo_m c_lo_f : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hc_c : 0 < c_lo_c) (hc_m : 0 < c_lo_m) (hc_f : 0 < c_lo_f)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_coarse : ∀ j : Fin (N / 2), c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ ≤ β0 ⟨j.val, by omega⟩)
    (hβ0_mid : c_lo_m ≤ β0 ⟨N / 2, by omega⟩)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ≤ β0 j)
    (β1 : ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then
        β1 * P.minStep j * nodeJump P (deriv (deriv η)) j else 0) * nodeJump P ξ j| ≤
      superM2Jmp2ConstThm3 k α σ θ β1 C_reg C_ε c_lo_c c_lo_m c_lo_f *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
  intro P η
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := hlog_pos.le
  have hLpos := inv_mul_log_pos_of_four_le hN
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hCS2_nn : 0 ≤ shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg := by
    rw [shishkinCoarseUpwindSmoothDeriv2Const_def]
    have := (upwindBiasedErrInfConst2_pos k hθ₁ hθ₂).le; positivity
  have hCE2_nn : 0 ≤ shishkinCoarseUpwindLayerDeriv2Const k θ C_reg := by
    rw [shishkinCoarseUpwindLayerDeriv2Const_def]
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hE_nn := ddgEnergyNorm_nonneg P ε γ β0 ξ
  have hL_nn : 0 ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
    Real.rpow_nonneg hLpos.le _
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hzero : ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then
        β1 * P.minStep j * nodeJump P (deriv (deriv η)) j else 0) * nodeJump P ξ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hj
        · rw [nodeJump_deriv_deriv_eta_eq_zero_of_k_one hN hEven hε hα hσ hτ θ
            (hdecomp.mono hε le_rfl le_rfl) hj.1 hj.2, mul_zero, zero_mul]
        · rw [zero_mul]
    rw [hzero, mul_zero, abs_zero, superM2Jmp2ConstThm3_def]
    have hCT2_nn : 0 ≤ shishkinTransDeriv2InfConst 1 α σ C_reg := by
      rw [shishkinTransDeriv2InfConst_def]
      have := (gaussLobattoErrInfConst2_pos (k := 1) le_rfl).le
      have := (gaussLobattoStabConst_pos (k := 1) le_rfl).le; positivity
    have hCF2_nn : 0 ≤ shishkinFineDeriv2InfConst 1 α σ C_reg := by
      rw [shishkinFineDeriv2InfConst_def]
      have := (gaussLobattoErrInfConst2_pos (k := 1) le_rfl).le; positivity
    positivity
  · have hCT2_nn : 0 ≤ shishkinTransDeriv2InfConst k α σ C_reg := by
      rw [shishkinTransDeriv2InfConst_def]
      have := (gaussLobattoErrInfConst2_pos (by omega : 1 ≤ k)).le
      have := (gaussLobattoStabConst_pos (by omega : 1 ≤ k)).le; positivity
    have hε_le_Cε : ε ≤ C_ε := by nlinarith
    have hN_rate : (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) ≤
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le, Real.inv_rpow hp.le]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog.le (by positivity))
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog_32_pow : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hlog.le (by linarith)
    have hlog_32_eq : Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ) =
        (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (Real.log (N : ℝ))]
      rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
    let wFun : Fin (N + 1) → ℝ := fun j ↦ β1 * P.minStep j * nodeJump P (deriv (deriv η)) j
    let sC := Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < j.val ∧ j.val < N / 2)
    let sM : Finset (Fin (N + 1)) := {⟨N / 2, by omega⟩}
    let sF := Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N)
    have hsplit : ε * ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then wFun j else 0) *
          nodeJump P ξ j =
        ε * ∑ j ∈ sC, wFun j * nodeJump P ξ j +
        ε * ∑ j ∈ sM, wFun j * nodeJump P ξ j +
        ε * ∑ j ∈ sF, wFun j * nodeJump P ξ j := by
      have hite : ∀ j : Fin (N + 1),
          (if 0 < j.val ∧ j.val < N then wFun j else 0) * nodeJump P ξ j =
          if 0 < j.val ∧ j.val < N then wFun j * nodeJump P ξ j else 0 := fun j ↦ by
        split_ifs <;> simp
      simp_rw [hite, sum_interior_split_coarse_mid_fine hN (fun j ↦ wFun j * nodeJump P ξ j)]
      simp only [sM, Finset.sum_singleton]; ring
    have hCoarse : |ε * ∑ j ∈ sC, wFun j * nodeJump P ξ j| ≤
        4 * |β1| * Real.sqrt (2 / c_lo_c) * C_ε *
          (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
      let Bc := 4 * |β1| * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (-(k : ℝ)) +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - σ))
      let Wc := (2 / c_lo_c) * ε ^ 2
      have hBc : 0 ≤ Bc := by positivity
      have hWc : 0 ≤ Wc := by positivity
      have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ β0 hβ0 sC
        (fun j hj ↦ by
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact lt_of_lt_of_le (by positivity) (hβ0_coarse ⟨j.val, hj.2⟩))
        wFun (W := Wc) (B := Bc) hWc hBc
        (fun j hj ↦ by
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hms : P.minStep j ≤ 2 / (N : ℝ) := by
            rw [shishkinMesh_minStep_of_lt_half hN hEven hε hα hσ hτ hj.2]
            exact div_le_div_of_nonneg_right (by linarith [shishkinTau_pos hN hε hα hσ]) hp.le
          have hjb := coarse_deriv2_jump_bound hN hEven hε hα hσ hτ hk hθ₁ hθ₂ hdecomp
            hj.1 hj.2
          dsimp [wFun]
          rw [abs_mul, abs_mul, abs_of_pos (P.minStep_pos j)]
          have hm1 : |β1| * P.minStep j * |nodeJump P (deriv (deriv η)) j| ≤
              |β1| * (2 / (N : ℝ)) * (2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg *
                (N : ℝ) ^ (1 - (k : ℝ)) +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hms (abs_nonneg _)) hjb (abs_nonneg _)
              (by positivity)
          refine hm1.trans_eq ?_
          have hN1 : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 - (k : ℝ)) = (N : ℝ) ^ (-(k : ℝ)) := by
            nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]
            rw [← Real.rpow_add hp]; congr 1; ring
          have hN2 : (N : ℝ)⁻¹ * (N : ℝ) ^ (2 - σ) = (N : ℝ) ^ (1 - σ) := by
            nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]
            rw [← Real.rpow_add hp]; congr 1; ring
          dsimp [Bc]; rw [div_eq_mul_inv]
          calc
            |β1| * (2 * (N : ℝ)⁻¹) * (2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg *
                  (N : ℝ) ^ (1 - (k : ℝ)) +
                  shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ)))
              = 4 * |β1| * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg *
                    ((N : ℝ)⁻¹ * (N : ℝ) ^ (1 - (k : ℝ))) +
                  shishkinCoarseUpwindLayerDeriv2Const k θ C_reg *
                    ((N : ℝ)⁻¹ * (N : ℝ) ^ (2 - σ))) := by ring
            _ = _ := by rw [hN1, hN2])
        (fun j hj ↦ by
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hms : P.minStep j ≤ 2 / (N : ℝ) := by
            rw [shishkinMesh_minStep_of_lt_half hN hEven hε hα hσ hτ hj.2]
            exact div_le_div_of_nonneg_right (by linarith [shishkinTau_pos hN hε hα hσ]) hp.le
          have hc := hβ0_coarse ⟨j.val, hj.2⟩
          have hdiv := div_le_div_of_nonneg_left (a := ε * P.minStep j)
            (mul_nonneg hε.le (P.minStep_nonneg j)) (by positivity) hc
          have hnum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hms hε.le)
            (show 0 ≤ c_lo_c * ε⁻¹ * (N : ℝ)⁻¹ by positivity)
          refine (hdiv.trans hnum).trans_eq ?_
          dsimp [Wc]; field_simp [hc_c.ne', hε.ne', hp.ne']) ξ
      have hsw : (sC.card : ℝ) * Wc ≤ (2 / c_lo_c) * ε ^ 2 * (N : ℝ) := by
        refine (mul_le_mul_of_nonneg_right (card_filter_interior_coarse_le hN) hWc).trans_eq ?_
        dsimp [Wc]; ring
      have hrt : Real.sqrt ((sC.card : ℝ) * Wc) ≤ Real.sqrt (2 / c_lo_c) * ε * Real.sqrt (N : ℝ) :=
        (Real.sqrt_le_sqrt hsw).trans_eq (by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le])
      have ht1 : ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ)) ≤
          C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ)) =
            (N : ℝ) * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp,
            show (1 / 2 : ℝ) + -(k : ℝ) = 1 + -((k : ℝ) + 1 / 2) by ring, Real.rpow_add hp,
            Real.rpow_one]
        calc
          ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ))
            = (ε * (N : ℝ)) * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by rw [mul_assoc ε, hpow]; ring
          _ ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
              mul_le_mul hεN hN_rate (by positivity) hCε
      have ht2 : ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 - σ) ≤
          C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 - σ) = (N : ℝ) * (N : ℝ) ^ (1 / 2 - σ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp,
            show (1 / 2 : ℝ) + (1 - σ) = 1 + (1 / 2 - σ) by ring, Real.rpow_add hp, Real.rpow_one]
        have hle : (N : ℝ) ^ (1 / 2 - σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 - σ)
            = (ε * (N : ℝ)) * (N : ℝ) ^ (1 / 2 - σ) := by rw [mul_assoc ε, hpow]; ring
          _ ≤ C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
              mul_le_mul hεN (hle.trans hN_rate) (by positivity) hCε
      have hcomb : Real.sqrt ((sC.card : ℝ) * Wc) * Bc ≤
          4 * |β1| * Real.sqrt (2 / c_lo_c) * C_ε *
            (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hm := mul_le_mul_of_nonneg_right hrt hBc
        have hlin : (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg *
              (ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(k : ℝ))) +
            shishkinCoarseUpwindLayerDeriv2Const k θ C_reg *
              (ε * Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 - σ))) ≤
            (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg) *
              (C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2)) := by
          have := mul_le_mul_of_nonneg_left ht1 hCS2_nn
          have := mul_le_mul_of_nonneg_left ht2 hCE2_nn
          linarith
        have hfac := mul_le_mul_of_nonneg_left hlin
          (show 0 ≤ 4 * |β1| * Real.sqrt (2 / c_lo_c) by positivity)
        exact hm.trans ((by dsimp [Bc]; ring :
          Real.sqrt (2 / c_lo_c) * ε * Real.sqrt (N : ℝ) * Bc = _).le.trans
          (hfac.trans_eq (by ring)))
      exact hcs.trans (mul_le_mul_of_nonneg_right hcomb hE_nn)
    have hMid : |ε * ∑ j ∈ sM, wFun j * nodeJump P ξ j| ≤
        |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
          (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
              shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
              shishkinTransDeriv2InfConst k α σ C_reg) +
            C_reg + shishkinTransDeriv2InfConst k α σ C_reg) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) * ddgEnergyNorm P ε γ β0 ξ := by
      let Jm := shishkinTransDeriv2InfConst k α σ C_reg *
          (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) +
            (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) +
        shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) +
        C_reg * (ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ)
      let Bm := |β1| * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)) * Jm
      let Wm := (2 * σ / (α * c_lo_m)) * ε ^ 2 * (N : ℝ)⁻¹ * Real.log (N : ℝ)
      have hJm : 0 ≤ Jm := by have := pow_nonneg hLpos.le (k - 1); positivity
      have hBm : 0 ≤ Bm := by positivity
      have hWm : 0 ≤ Wm := by positivity
      have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ β0 hβ0 sM
        (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact lt_of_lt_of_le hc_m hβ0_mid)
        wFun (W := Wm) (B := Bm) hWm hBm
        (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj]
          have hms : P.minStep ⟨N / 2, by omega⟩ =
              2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ) := by
            rw [shishkinMesh_minStep_half hN hEven hε hα hσ hτ, shishkinTau_def]
          have hjb := mid_deriv2_jump_bound hN hEven hε hα hσ hτ hk2 hθ₁ hθ₂ hdecomp
          dsimp [wFun, Bm]
          rw [abs_mul, abs_mul, abs_of_pos (P.minStep_pos ⟨N / 2, by omega⟩), hms]
          exact mul_le_mul_of_nonneg_left hjb (by positivity))
        (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj, shishkinMesh_minStep_half hN hEven hε hα hσ hτ,
            shishkinTau_def]
          refine (div_le_div_of_nonneg_left
            (a := ε * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)))
            (by positivity) hc_m hβ0_mid).trans_eq ?_
          dsimp [Wm]; field_simp [hα.ne', hc_m.ne', hp.ne']) ξ
      have hrt : Real.sqrt ((sM.card : ℝ) * Wm) ≤
          Real.sqrt (2 * σ / (α * c_lo_m)) * ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (Real.log (N : ℝ)) := by
        have hcard1 : (sM.card : ℝ) * Wm = Wm := by simp [sM]
        rw [hcard1]
        have hNhalf : (N : ℝ)⁻¹ = ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hp.le,
            ← Real.rpow_neg_one (N : ℝ)]
          congr 1; ring
        dsimp [Wm]
        rw [hNhalf, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le,
          Real.sqrt_sq (Real.rpow_nonneg hp.le _)]
      have hF_eq : (ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ))) *
            (ε * (N : ℝ)⁻¹ * Real.log (N : ℝ)) =
          ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
        have hNpow : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹ = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
          nth_rw 1 [← Real.rpow_neg_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1; ring
        calc
          (ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (N : ℝ))) *
              (ε * (N : ℝ)⁻¹ * Real.log (N : ℝ))
            = ε ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹) *
                (Real.sqrt (Real.log (N : ℝ)) * Real.log (N : ℝ)) := by ring
          _ = _ := by rw [hNpow, hlog_32_eq]
      have hF_rate : ∀ {r : ℝ}, ((k : ℝ) + 1 / 2) ≤ r →
          (N : ℝ) ^ (-r) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := fun {r} hr ↦ by
        have hNr : (N : ℝ) ^ (-r) ≤ (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.inv_rpow hp.le,
          ← Real.rpow_neg hp.le]
        exact mul_le_mul hNr hlog_32_pow (by positivity) (by positivity)
      have hε2 : ε ^ 2 ≤ C_ε ^ 2 := pow_le_pow_left₀ hε.le hε_le_Cε 2
      have hT_S : ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            (N : ℝ) ^ (1 - (k : ℝ)) ≤
          C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hNpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (1 - (k : ℝ)) =
            (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) := by rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              (N : ℝ) ^ (1 - (k : ℝ))
            = ε ^ 2 * ((N : ℝ) ^ (-((k : ℝ) + 1 / 2)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [← hNpow]; ring
          _ ≤ C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
              mul_le_mul hε2 (hF_rate le_rfl) (by positivity) (by positivity)
      have hT_E2 : ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            (N : ℝ) ^ (2 - σ) ≤
          C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hNpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (2 - σ) =
            (N : ℝ) ^ (-(σ - 1 / 2)) := by rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (2 - σ)
            = ε ^ 2 * ((N : ℝ) ^ (-(σ - 1 / 2)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [← hNpow]; ring
          _ ≤ C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
              mul_le_mul hε2 (hF_rate (by linarith)) (by positivity) (by positivity)
      have hT_pt : ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            ((ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hNpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (-σ) =
            (N : ℝ) ^ (-(σ + 3 / 2)) := by rw [← Real.rpow_add hp]; congr 1; ring
        calc
          ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              ((ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ))
            = (ε ^ 2 * (ε ^ 2)⁻¹) *
                ((N : ℝ) ^ (-(σ + 3 / 2)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              rw [← hNpow]; ring
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
              rw [mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_mul]
              exact hF_rate (by linarith)
      have hT_tr1 : ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) ≤
          C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hL_eq : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) =
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le,
            Real.inv_rpow hp.le]
        have hexp : ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) =
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
          rw [← Real.rpow_natCast ((N : ℝ)⁻¹ * Real.log (N : ℝ)) (k - 1), ← Real.rpow_add hLpos,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          congr 1; ring
        calc
          ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1)
            = ε ^ 2 * (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
                ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1)) := by
              rw [mul_assoc (ε ^ 2), hL_eq]; ring
          _ = ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by rw [hexp]
          _ ≤ C_ε ^ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
              mul_le_mul_of_nonneg_right hε2 hL_nn
      have hT_tr2 : ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
            ((ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hNpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-σ) =
            (N : ℝ) ^ (-(σ - 1 / 2)) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1; ring
        have hlog_inv : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2)⁻¹ ≤ 1 := by
          have h1 : (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2]
            exact Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
            (le_of_eq (mul_inv_cancel₀ (sq_pos_of_pos hlog_pos).ne'))
        have hNr : (N : ℝ) ^ (-(σ - 1 / 2)) ≤ (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
        calc
          ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) *
              ((ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ))
            = (ε ^ 2 * (ε ^ 2)⁻¹) *
                ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-σ)) *
                ((Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2)⁻¹) := by
              rw [mul_pow, inv_pow, div_pow, div_eq_mul_inv]; ring
          _ ≤ 1 * (N : ℝ) ^ (-((k : ℝ) + 1 / 2)) * 1 := by
              rw [mul_inv_cancel₀ (sq_pos_of_pos hε).ne', hNpow]
              exact mul_le_mul (by simpa using hNr) hlog_inv (by positivity) (by positivity)
          _ ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by simpa using hN_rate
      have hcomb : Real.sqrt ((sM.card : ℝ) * Wm) * Bm ≤
          |β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α) *
            (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
                shishkinTransDeriv2InfConst k α σ C_reg) +
              C_reg + shishkinTransDeriv2InfConst k α σ C_reg) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hm := mul_le_mul_of_nonneg_right hrt hBm
        have hpre : Real.sqrt (2 * σ / (α * c_lo_m)) * ε * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (Real.log (N : ℝ)) * Bm =
            (|β1| * Real.sqrt (2 * σ / (α * c_lo_m)) * (2 * σ / α)) *
              ((ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) * Jm) := by
          rw [← hF_eq]; dsimp [Bm]; ring
        have hJm_bd :
            (ε ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) * Jm ≤
            (C_ε ^ 2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg +
                shishkinCoarseUpwindLayerDeriv2Const k θ C_reg +
                shishkinTransDeriv2InfConst k α σ C_reg) +
              C_reg + shishkinTransDeriv2InfConst k α σ C_reg) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
          have := mul_le_mul_of_nonneg_left (add_le_add hT_tr1 hT_tr2) hCT2_nn
          have := mul_le_mul_of_nonneg_left hT_S hCS2_nn
          have := mul_le_mul_of_nonneg_left hT_E2 hCE2_nn
          have := mul_le_mul_of_nonneg_left hT_pt hC0
          dsimp [Jm]; linarith
        exact hm.trans (hpre.le.trans ((mul_le_mul_of_nonneg_left hJm_bd
          (by positivity)).trans_eq (by ring)))
      exact hcs.trans (mul_le_mul_of_nonneg_right hcomb hE_nn)
    have hFine := abs_eps_sum_fine_jump2_le (θ := θ) hN hEven hε hα hγ hσ hτ hk2 hc_f
      (Or.inl rfl) β0 hβ0 (fun j hj ↦ by simpa using hβ0_fine j hj) β1 hdecomp ξ
    dsimp only at hFine
    rw [show (k : ℝ) + (1 : ℝ) / 2 = (k : ℝ) + 1 / 2 from rfl] at hFine
    rw [hsplit, superM2Jmp2ConstThm3_def]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hCoarse hMid)) hFine)).trans_eq (by ring)

end Jump2AndThm3

end Papers.arxiv_2402_08912
