module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.CumulantGrowth

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Log-Concave Coupling Theorems (Theorems 4 and 1)

Formalizes **Theorem 4 (`\label{LogConcaveMarginal}`, Section 4.4 eqs. 691--709)** and
**Theorem 1 (`\label{paper_main_thm}`, Section 3.2 eqs. 297--319)** of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`).

## Main declarations

- `Papers.«arxiv-2411.17667».constA3` (`eq. 702`) and
  `Papers.«arxiv-2411.17667».constA3Paper` (`eq. 303`): dimensional threshold constants.
- `Papers.«arxiv-2411.17667».marginalEllStar`: continuous optimal Hölder exponent `ℓ*` (`eq. 727`).
- `Papers.«arxiv-2411.17667».two_le_beta_mul_N_of_log_ineq`: derives `2 ≤ β * N` from Theorem 1's
  dimensional log condition `K * (log(2 K d) + log(1 / δ)) ≤ β * N` (`eq. 307`).
- `Papers.«arxiv-2411.17667».logConcaveMarginal_variance_le_ratio`,
  `Papers.«arxiv-2411.17667».logConcaveMarginal_variance_le`,
  `Papers.«arxiv-2411.17667».isLogConcaveDensity_constrainedMarginalDensity`, and
  `Papers.«arxiv-2411.17667».strictConcaveOn_log_constrainedMarginalDensity`:
  **Theorem 4 (`\label{LogConcaveMarginal}`, eqs. 691--709)**.
- `Papers.«arxiv-2411.17667».logConcaveCoupling_main`:
  **Theorem 1 (`\label{paper_main_thm}`, eqs. 297--319)**.

## Source correspondence

- Section 4.4, Theorem 4 (`\label{LogConcaveMarginal}`, eqs. 691--709 & 727--748).
- Section 3.2, Theorem 1 (`\label{paper_main_thm}`, eqs. 297--319); uses `constA3` (`eq. 702`),
  as documented in `README.md#formalization-notes` and `ReplicationAndWitnesses`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2411_17667

/-! ### 1. Dimensional Threshold Constants and Optimal Hölder Exponent -/

/-- Dimensional threshold constant `A₃` from Theorem 4 (`eq. 702`):
`8 √e a₂ C_N V [A₁ C_N V + 2 A₂ √(1.4 C_N V) + 1 / (β N)]`. -/
def constA3 (a₁ a₂ C_N V β : ℝ) (N : ℕ) : ℝ :=
  8 * √(Real.exp 1) * a₂ * C_N * V *
    (constA1 a₁ a₂ * C_N * V + 2 * constA2 a₂ * √(1.4 * C_N * V) + 1 / (β * (N : ℝ)))

theorem constA3_def (a₁ a₂ C_N V β : ℝ) (N : ℕ) :
    constA3 a₁ a₂ C_N V β N =
      8 * √(Real.exp 1) * a₂ * C_N * V *
        (constA1 a₁ a₂ * C_N * V + 2 * constA2 a₂ * √(1.4 * C_N * V) + 1 / (β * (N : ℝ))) := rfl

/-- Dimensional threshold constant `A₃` as printed in Theorem 1 (`eq. 303`):
`8 √e a₂ (C_N V)^{3/2} [A₁ + 2 √a₂ (C_N V)^{1/2}]`. -/
def constA3Paper (a₁ a₂ C_N V : ℝ) : ℝ :=
  8 * √(Real.exp 1) * a₂ * (C_N * V) ^ ((3 : ℝ) / 2) *
    (constA1 a₁ a₂ + 2 * √a₂ * (C_N * V) ^ ((1 : ℝ) / 2))

theorem constA3Paper_def (a₁ a₂ C_N V : ℝ) :
    constA3Paper a₁ a₂ C_N V =
      8 * √(Real.exp 1) * a₂ * (C_N * V) ^ ((3 : ℝ) / 2) *
        (constA1 a₁ a₂ + 2 * √a₂ * (C_N * V) ^ ((1 : ℝ) / 2)) := rfl

/-- Continuous optimal Hölder exponent `ℓ*` (`eq. 727`):
`A₁ C_N V β N + 2 A₂ √(C_N V β N log(2 K d / δ)) √(1.4 K)`. -/
def marginalEllStar (a₁ a₂ C_N V β : ℝ) (N K d : ℕ) (δ : ℝ) : ℝ :=
  constA1 a₁ a₂ * C_N * V * β * (N : ℝ) +
    2 * constA2 a₂ *
      √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) *
      √(1.4 * (K : ℝ))

theorem marginalEllStar_def (a₁ a₂ C_N V β : ℝ) (N K d : ℕ) (δ : ℝ) :
    marginalEllStar a₁ a₂ C_N V β N K d δ =
      constA1 a₁ a₂ * C_N * V * β * (N : ℝ) +
        2 * constA2 a₂ *
          √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) *
          √(1.4 * (K : ℝ)) := rfl

theorem constA3_nonneg {a₁ a₂ C_N V β : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hC : 0 ≤ C_N) (hV : 0 ≤ V) (hβ : 0 ≤ β) (N : ℕ) :
    0 ≤ constA3 a₁ a₂ C_N V β N := by
  rw [constA3]
  have hA1 := constA1_nonneg ha₁ ha₂
  have hA2 := constA2_nonneg a₂
  positivity

theorem marginalEllStar_nonneg {a₁ a₂ C_N V β : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hC : 0 ≤ C_N) (hV : 0 ≤ V) (hβ : 0 ≤ β) (N K d : ℕ) (δ : ℝ) :
    0 ≤ marginalEllStar a₁ a₂ C_N V β N K d δ := by
  rw [marginalEllStar]
  have hA1 := constA1_nonneg ha₁ ha₂
  have hA2 := constA2_nonneg a₂
  positivity

/-- Theorem 1's assumption `2 ≤ β * N` follows automatically from `K ≥ 2`, `d ≥ 2`, `0 < δ ≤ 0.05`,
and `K * (log(2 K d) + log(1 / δ)) ≤ β * N` (`eq. 307`). -/
theorem two_le_beta_mul_N_of_log_ineq {K d N : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.05)
    (hK_ineq : (K : ℝ) * (Real.log (2 * (K : ℝ) * (d : ℝ)) + Real.log (1 / δ)) ≤ β * (N : ℝ)) :
    2 ≤ β * (N : ℝ) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have harg : (160 : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) / δ := by
    have hnum : (8 : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) := by nlinarith
    exact le_trans (by norm_num) (div_le_div₀ (by positivity) hnum hδ0 hδ)
  have hexp : Real.exp 1 < 160 := by linarith [Real.exp_one_lt_d9]
  have hlog : 1 ≤ Real.log (2 * (K : ℝ) * (d : ℝ) / δ) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) (hexp.trans_le harg)
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hlog_eq : Real.log (2 * (K : ℝ) * (d : ℝ) / δ) =
      Real.log (2 * (K : ℝ) * (d : ℝ)) + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  rw [← hlog_eq] at hK_ineq
  nlinarith

/-! ### 2. Theorem 4 (`\label{LogConcaveMarginal}`, eqs. 691--709) -/

/-- **Theorem 4 variance ratio bound (`eqs. 708, 720--745`)**: Under `0 < δ ≤ 0.116`, `d ≥ 2`,
`K ≥ 2`, and `K log(2 K d / δ) ≤ β N`, for `ρ = 2 ρ₀`, every `ξ ∈ B`, and every unit vector
`u ∈ ℝ^{NK}`, `ρ Var_{p*}[⟪u, X w⟫ | ξ] ≤ A₃ (β N)^2 / (K d)`. -/
theorem logConcaveMarginal_variance_le_ratio {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    (hK_log : (K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) ≤ β * (N : ℝ))
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)}
    (hξ : ξ ∈ constraintSetB (K := K) x (rhoChoice a₂ β (residualBound y a₀ V) V K) δ)
    {u : EuclideanSpace ℝ (Fin N × Fin K)} (hu : ‖u‖ = 1) :
    rhoChoice a₂ β (residualBound y a₀ V) V K *
      variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
        (constrainedReverseMeasure x y c ψ β
          (rhoChoice a₂ β (residualBound y a₀ V) V K) δ ξ) ≤
      (constA3 a₁ a₂ (residualBound y a₀ V) V β N * (β * (N : ℝ)) ^ 2) /
        ((K : ℝ) * (d : ℝ)) := by
  set C_N : ℝ := residualBound y a₀ V
  have ha₁ : 0 ≤ a₁ := (abs_nonneg (deriv ψ 0)).trans (hψ₁ 0 ⟨by norm_num, by norm_num⟩)
  have hCN_pos : 0 < C_N := residualBound_pos y ha₀ hV
  set ρ : ℝ := rhoChoice a₂ β C_N V K
  have hρ_pos : 0 < ρ := rhoChoice_pos ha₂ hβ hCN_pos hV (by omega)
  have hδ1 : δ < 1 := by linarith
  set ℓstar : ℝ := marginalEllStar a₁ a₂ C_N V β N K d δ
  have hℓstar_nn : 0 ≤ ℓstar :=
    marginalEllStar_nonneg ha₁ ha₂.le hCN_pos.le hV.le hβ.le N K d δ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_e_pos : 0 < √(Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have harg_gt1 : 1 ≤ 2 * (K : ℝ) * (d : ℝ) / δ := by
    rw [one_le_div hδ0]
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hlog_nn : 0 ≤ Real.log (2 * (K : ℝ) * (d : ℝ) / δ) := Real.log_nonneg harg_gt1
  have hnum_eq :
      constA1 a₁ a₂ * C_N * V * β * (N : ℝ) +
        constA2 a₂ * √(C_N * V * β * (N : ℝ)) *
          √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ)) ≤ ℓstar := by
    have hsqrt_le2 : √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) ≤
        2 * √(Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsqrt2 : √2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (Real.log (2 * (K : ℝ) * (d : ℝ) / δ))]
    have hsqrt_split : √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) =
        √(C_N * V * β * (N : ℝ)) * √(Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) :=
      Real.sqrt_mul (by positivity) _
    dsimp only [ℓstar, marginalEllStar]
    rw [hsqrt_split]
    have hA2_nn := constA2_nonneg a₂
    have h1_nn : 0 ≤ constA2 a₂ * √(C_N * V * β * (N : ℝ)) := by positivity
    have h2_nn : 0 ≤ √(1.4 * (K : ℝ)) := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le2 h1_nn) h2_nn
    linarith
  -- Unified variance bound `(4 √e N / d) * (ℓ* + 1)` using `ℓ = ⌈ℓ*⌉` for `1 < ℓ*` and
  -- `ℓ = 2` for `ℓ* ≤ 1`.
  have hvar_bound : variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
      (constrainedReverseMeasure x y c ψ β ρ δ ξ) ≤
      (4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓstar + 1) := by
    by_cases hℓstar_gt : 1 < ℓstar
    · let ℓ : ℕ := Nat.ceil ℓstar
      have hℓ_ge2 : 2 ≤ ℓ := by
        dsimp only [ℓ]
        have h1 : 1 < Nat.ceil ℓstar := Nat.lt_ceil.mpr (by exact_mod_cast hℓstar_gt)
        omega
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hℓ_ge_star : ℓstar ≤ (ℓ : ℝ) := Nat.le_ceil ℓstar
      have hℓ_lt_star1 : (ℓ : ℝ) < ℓstar + 1 := Nat.ceil_lt_add_one hℓstar_nn
      have hcgf_le_one :
          (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
              revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
            revCGF x y c ψ β ρ δ ξ 1 ≤ 1 := by
        have h6 := revCGF_diff_le hN hK hd hℓ_ge2 hψ hβ hV ha₀ ha₂ hδ0 hδ hx hc hψ₀ hψ₁ hξ
        calc (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
                revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
              revCGF x y c ψ β ρ δ ξ 1
            ≤ (1 / (ℓ : ℝ)) *
                (constA1 a₁ a₂ * C_N * V * β * (N : ℝ) +
                  constA2 a₂ * √(C_N * V * β * (N : ℝ)) *
                    √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))) := h6
          _ ≤ (1 / (ℓ : ℝ)) * ℓstar := mul_le_mul_of_nonneg_left hnum_eq (by positivity)
          _ ≤ (1 / (ℓ : ℝ)) * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hℓ_ge_star (by positivity)
          _ = 1 := one_div_mul_cancel hℓ_pos.ne'
      have h4 := variance_le_rpow_moment_mul_exp_revCGF hN (by omega) (by omega) hℓ_ge2
        x y c hψ.continuous β hρ_pos hδ0 hδ1 ξ
        ((innerSL ℝ u).continuous.comp (dataLinearMap x).continuous)
      have h5 := prior_moment_dataLinearMap_le hN (by omega : 1 ≤ d) (by omega : 1 ≤ ℓ) hx hu
      have hexp_le : Real.exp ((((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
          revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
          revCGF x y c ψ β ρ δ ξ 1) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr hcgf_le_one
      have h5' : (∫ w, ((innerSL ℝ u).comp (dataLinearMap x)) w ^ (2 * ℓ)
            ∂continuousPriorMeasure K d) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
          4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by
        simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h5
      have hmul_eq : (4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ))) * Real.exp 1 =
          (4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓ : ℝ) := by
        have he_eq : Real.exp 1 = √(Real.exp 1) * √(Real.exp 1) :=
          (Real.mul_self_sqrt (Real.exp_pos 1).le).symm
        calc (4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ))) * Real.exp 1
            = (4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ))) *
                (√(Real.exp 1) * √(Real.exp 1)) := by rw [← he_eq]
          _ = (4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓ : ℝ) := by
              field_simp [hd_pos.ne', hsqrt_e_pos.ne']
      calc variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
              (constrainedReverseMeasure x y c ψ β ρ δ ξ)
          ≤ (4 * (ℓ : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ))) * Real.exp 1 :=
            h4.trans (mul_le_mul h5' hexp_le (Real.exp_pos _).le (by positivity))
        _ = (4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓ : ℝ) := hmul_eq
        _ ≤ (4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓstar + 1) :=
            mul_le_mul_of_nonneg_left hℓ_lt_star1.le (by positivity)
    · have hℓstar_le1 : ℓstar ≤ 1 := le_of_not_gt hℓstar_gt
      have hcgf_le_half :
          (((2 : ℝ) - 1) / (2 : ℝ)) *
              revCGF x y c ψ β ρ δ ξ ((2 : ℝ) / ((2 : ℝ) - 1)) -
            revCGF x y c ψ β ρ δ ξ 1 ≤ ℓstar / 2 := by
        have h6 := revCGF_diff_le hN hK hd (le_refl 2) hψ hβ hV ha₀ ha₂ hδ0 hδ hx hc
          hψ₀ hψ₁ hξ
        calc (((2 : ℝ) - 1) / (2 : ℝ)) *
                revCGF x y c ψ β ρ δ ξ ((2 : ℝ) / ((2 : ℝ) - 1)) -
              revCGF x y c ψ β ρ δ ξ 1
            ≤ (1 / (2 : ℝ)) *
                (constA1 a₁ a₂ * C_N * V * β * (N : ℝ) +
                  constA2 a₂ * √(C_N * V * β * (N : ℝ)) *
                    √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))) := by
              simpa using h6
          _ ≤ (1 / (2 : ℝ)) * ℓstar := mul_le_mul_of_nonneg_left hnum_eq (by positivity)
          _ = ℓstar / 2 := by ring
      have h4 := variance_le_rpow_moment_mul_exp_revCGF hN (by omega) (by omega) (le_refl 2)
        x y c hψ.continuous β hρ_pos hδ0 hδ1 ξ
        ((innerSL ℝ u).continuous.comp (dataLinearMap x).continuous)
      have h5 := prior_moment_dataLinearMap_le hN (by omega : 1 ≤ d) (by norm_num : 1 ≤ 2) hx hu
      have h5' : (∫ w, ((innerSL ℝ u).comp (dataLinearMap x)) w ^ (2 * 2)
            ∂continuousPriorMeasure K d) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) ≤
          4 * ((2 : ℕ) : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by
        simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h5
      have hexp_half : Real.exp (ℓstar / 2) ≤ ℓstar + 1 := by
        have h1mt_pos : 0 < 1 - ℓstar / 2 := by linarith
        have hadd : 1 - ℓstar / 2 ≤ Real.exp (-(ℓstar / 2)) := by
          linarith [Real.add_one_le_exp (-(ℓstar / 2))]
        have hprod1 : Real.exp (ℓstar / 2) * (1 - ℓstar / 2) ≤ 1 := by
          calc Real.exp (ℓstar / 2) * (1 - ℓstar / 2)
              ≤ Real.exp (ℓstar / 2) * Real.exp (-(ℓstar / 2)) :=
                mul_le_mul_of_nonneg_left hadd (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hprod2 : 1 ≤ (ℓstar + 1) * (1 - ℓstar / 2) := by
          nlinarith [mul_nonneg hℓstar_nn (sub_nonneg.mpr hℓstar_le1)]
        exact le_of_mul_le_mul_right (hprod1.trans hprod2) h1mt_pos
      have hcoef_le :
          4 * ((2 : ℕ) : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) ≤
            4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ) := by
        have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h_eq : 4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ) =
            4 * Real.exp 1 * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by
          have he_eq : Real.exp 1 = √(Real.exp 1) * √(Real.exp 1) :=
            (Real.mul_self_sqrt (Real.exp_pos 1).le).symm
          calc 4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)
              = 4 * (√(Real.exp 1) * √(Real.exp 1)) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by
                field_simp [hd_pos.ne', hsqrt_e_pos.ne']
            _ = 4 * Real.exp 1 * (N : ℝ) / (√(Real.exp 1) * (d : ℝ)) := by rw [← he_eq]
        rw [h_eq]
        norm_num
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hexp_le : Real.exp ((((2 : ℝ) - 1) / (2 : ℝ)) *
          revCGF x y c ψ β ρ δ ξ ((2 : ℝ) / ((2 : ℝ) - 1)) -
          revCGF x y c ψ β ρ δ ξ 1) ≤ Real.exp (ℓstar / 2) :=
        Real.exp_le_exp.mpr hcgf_le_half
      calc variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
              (constrainedReverseMeasure x y c ψ β ρ δ ξ)
          ≤ (4 * ((2 : ℕ) : ℝ) * (N : ℝ) / (√(Real.exp 1) * (d : ℝ))) *
              Real.exp (ℓstar / 2) := by
            refine h4.trans (mul_le_mul h5' ?_ (Real.exp_pos _).le (by positivity))
            simpa using hexp_le
        _ ≤ (4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓstar + 1) :=
            mul_le_mul hcoef_le hexp_half (Real.exp_pos _).le (by positivity)
  -- Multiply by `ρ = 2 a₂ β C_N V / K` and simplify `eqs. 732--745`
  have hprod_eq : ρ * ((4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓstar + 1)) =
      8 * √(Real.exp 1) * a₂ * C_N * V * (N : ℝ) / ((K : ℝ) * (d : ℝ)) * (β * (ℓstar + 1)) := by
    dsimp only [ρ]; rw [rhoChoice_def, rhoBase_def]
    field_simp [hK_pos.ne', hd_pos.ne']
    ring
  have hKlog_ratio : √((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ))) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr hK_log)
  have hℓ_bound : ℓstar + 1 ≤
      (β * (N : ℝ)) * (constA1 a₁ a₂ * C_N * V + 2 * constA2 a₂ * √(1.4 * C_N * V) +
        1 / (β * (N : ℝ))) := by
    have hsqrt_rew : √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) *
        √(1.4 * (K : ℝ)) =
        (β * (N : ℝ)) * √(1.4 * C_N * V) *
          √((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ))) := by
      have harg : C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) * (1.4 * (K : ℝ)) =
          (β * (N : ℝ)) ^ 2 * ((1.4 * C_N * V) *
            ((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ)))) := by
        field_simp [(by positivity : β * (N : ℝ) ≠ 0)]
      calc √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))
          = √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) *
              (1.4 * (K : ℝ))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = √((β * (N : ℝ)) ^ 2 * ((1.4 * C_N * V) *
              ((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ))))) := by
            rw [harg]
        _ = √((β * (N : ℝ)) ^ 2) * √((1.4 * C_N * V) *
              ((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ)))) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = (β * (N : ℝ)) * (√(1.4 * C_N * V) *
              √((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ)))) := by
            rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
        _ = _ := by ring
    have hA2_nn := constA2_nonneg a₂
    have hterm2_le : 2 * constA2 a₂ *
        √(C_N * V * β * (N : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ)) ≤
        (β * (N : ℝ)) * (2 * constA2 a₂ * √(1.4 * C_N * V)) := by
      rw [mul_assoc (2 * constA2 a₂), hsqrt_rew]
      calc 2 * constA2 a₂ *
              ((β * (N : ℝ)) * √(1.4 * C_N * V) *
                √((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ))))
          = ((β * (N : ℝ)) * (2 * constA2 a₂ * √(1.4 * C_N * V))) *
              √((K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) / (β * (N : ℝ))) := by ring
        _ ≤ ((β * (N : ℝ)) * (2 * constA2 a₂ * √(1.4 * C_N * V))) * 1 :=
              mul_le_mul_of_nonneg_left hKlog_ratio (by positivity)
        _ = (β * (N : ℝ)) * (2 * constA2 a₂ * √(1.4 * C_N * V)) := by ring
    have h1_eq : (β * (N : ℝ)) * (1 / (β * (N : ℝ))) = 1 :=
      mul_one_div_cancel (by positivity)
    dsimp only [ℓstar, marginalEllStar]
    linarith
  calc ρ * variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
          (constrainedReverseMeasure x y c ψ β ρ δ ξ)
      ≤ ρ * ((4 * √(Real.exp 1) * (N : ℝ) / (d : ℝ)) * (ℓstar + 1)) :=
        mul_le_mul_of_nonneg_left hvar_bound hρ_pos.le
    _ = 8 * √(Real.exp 1) * a₂ * C_N * V * (N : ℝ) / ((K : ℝ) * (d : ℝ)) *
          (β * (ℓstar + 1)) := hprod_eq
    _ ≤ 8 * √(Real.exp 1) * a₂ * C_N * V * (N : ℝ) / ((K : ℝ) * (d : ℝ)) *
          (β * ((β * (N : ℝ)) * (constA1 a₁ a₂ * C_N * V +
            2 * constA2 a₂ * √(1.4 * C_N * V) + 1 / (β * (N : ℝ))))) := by
        gcongr
    _ = (constA3 a₁ a₂ C_N V β N * (β * (N : ℝ)) ^ 2) / ((K : ℝ) * (d : ℝ)) := by
        rw [constA3]
        field_simp [hK_pos.ne', hd_pos.ne']

/-- **Theorem 4 variance bound (`eqs. 708, 720`)**: Under `0 < δ ≤ 0.116`, `d ≥ 2`, `K ≥ 2`,
`K log(2 K d / δ) ≤ β N`, and `K d ≥ A₃ (β N)^2`, for `ρ = 2 ρ₀` and every `ξ ∈ B` and unit
vector `u ∈ ℝ^{NK}`, `ρ Var_{p*}[⟪u, X w⟫ | ξ] ≤ 1`. -/
theorem logConcaveMarginal_variance_le {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    (hK_log : (K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) ≤ β * (N : ℝ))
    (hKd : constA3 a₁ a₂ (residualBound y a₀ V) V β N * (β * (N : ℝ)) ^ 2 ≤
      (K : ℝ) * (d : ℝ))
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)}
    (hξ : ξ ∈ constraintSetB (K := K) x (rhoChoice a₂ β (residualBound y a₀ V) V K) δ)
    {u : EuclideanSpace ℝ (Fin N × Fin K)} (hu : ‖u‖ = 1) :
    rhoChoice a₂ β (residualBound y a₀ V) V K *
      variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
        (constrainedReverseMeasure x y c ψ β
          (rhoChoice a₂ β (residualBound y a₀ V) V K) δ ξ) ≤ 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (logConcaveMarginal_variance_le_ratio hN hK hd hψ hβ hV ha₀ ha₂ hδ0 hδ hx hc
    hψ₀ hψ₁ hK_log hξ hu).trans ((div_le_one (by positivity)).mpr hKd)

/-- **Theorem 4 (`\label{LogConcaveMarginal}`, eq. 708)**: Under the hypotheses of
`logConcaveMarginal_variance_le`, the constrained marginal density `p*(ξ)` is log-concave with
convex support `B`. -/
theorem isLogConcaveDensity_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    (hK_log : (K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) ≤ β * (N : ℝ))
    (hKd : constA3 a₁ a₂ (residualBound y a₀ V) V β N * (β * (N : ℝ)) ^ 2 ≤
      (K : ℝ) * (d : ℝ)) :
    IsLogConcaveDensity
      (constrainedMarginalDensity x y c ψ β (rhoChoice a₂ β (residualBound y a₀ V) V K) δ) := by
  set C_N : ℝ := residualBound y a₀ V
  have hCN_pos : 0 < C_N := residualBound_pos y ha₀ hV
  have hρ_pos : 0 < rhoChoice a₂ β C_N V K := rhoChoice_pos ha₂ hβ hCN_pos hV (by omega)
  have hδ1 : δ < 1 := by linarith
  refine isLogConcaveDensity_constrainedMarginalDensity_of_variance_le hN (by omega) (by omega)
    x y c hψ.continuous β hρ_pos hδ0 hδ1 fun ξ hξ u hu ↦ ?_
  exact logConcaveMarginal_variance_le hN hK hd hψ hβ hV ha₀ ha₂ hδ0 hδ hx hc hψ₀ hψ₁
    hK_log hKd (interior_subset hξ) hu

/-- **Theorem 4 strict log-concavity (`\label{LogConcaveMarginal}`, line 708)**: Under strict
`K d > A₃ (β N)^2`, `log ∘ p*(ξ)` is strictly concave on the convex support `B`. -/
theorem strictConcaveOn_log_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    (hK_log : (K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) ≤ β * (N : ℝ))
    (hKd : constA3 a₁ a₂ (residualBound y a₀ V) V β N * (β * (N : ℝ)) ^ 2 <
      (K : ℝ) * (d : ℝ)) :
    StrictConcaveOn ℝ (constraintSetB (K := K) x (rhoChoice a₂ β (residualBound y a₀ V) V K) δ)
      (Real.log ∘
        constrainedMarginalDensity x y c ψ β (rhoChoice a₂ β (residualBound y a₀ V) V K) δ) := by
  set C_N : ℝ := residualBound y a₀ V
  have hCN_pos : 0 < C_N := residualBound_pos y ha₀ hV
  have hρ_pos : 0 < rhoChoice a₂ β C_N V K := rhoChoice_pos ha₂ hβ hCN_pos hV (by omega)
  have hδ1 : δ < 1 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine strictConcaveOn_log_constrainedMarginalDensity_of_variance_lt hN (by omega) (by omega)
    x y c hψ.continuous β hρ_pos hδ0 hδ1 fun ξ hξ u hu ↦ ?_
  exact (logConcaveMarginal_variance_le_ratio hN hK hd hψ hβ hV ha₀ ha₂ hδ0 hδ hx hc
    hψ₀ hψ₁ hK_log hξ hu).trans_lt ((div_lt_one (by positivity)).mpr hKd)

/-! ### 3. Main Log-Concave Coupling Theorem (Theorem 1, `\label{paper_main_thm}`) -/

/-- **Theorem 1 (`\label{paper_main_thm}`, eqs. 297--319)**: For a single-hidden-layer neural
network with `d ≥ 2`, `K ≥ 2`, `0 < δ ≤ 0.05`, `K [log(2 K d) + log(1 / δ)] ≤ β N` (which implies
`β N ≥ 2` by `two_le_beta_mul_N_of_log_ineq`), and `K d ≥ A₃ (β N)^2` with `ρ = 2 ρ₀`, the
posterior density `p(w)` admits the mixture decomposition `p(w) = ∫ p*(w | ξ) p*(ξ) dξ` where
`p*(w | ξ)` is log-concave on `(S^d_1)^K` for every `ξ ∈ B`, `p*(ξ)` is log-concave on `B`, and
`p*(ξ)` is strictly log-concave on `B` whenever `K d > A₃ (β N)^2`. -/
theorem logConcaveCoupling_main {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.05)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    (hK_ineq : (K : ℝ) * (Real.log (2 * (K : ℝ) * (d : ℝ)) + Real.log (1 / δ)) ≤ β * (N : ℝ))
    (hKd : constA3 a₁ a₂ (residualBound y a₀ V) V β N * (β * (N : ℝ)) ^ 2 ≤
      (K : ℝ) * (d : ℝ)) :
    let ρ := rhoChoice a₂ β (residualBound y a₀ V) V K
    (∀ w, posteriorDensity x y c ψ β w =
      ∫ ξ, constrainedReverseDensity x y c ψ β ρ δ ξ w *
        constrainedMarginalDensity x y c ψ β ρ δ ξ) ∧
    (∀ ξ ∈ constraintSetB (K := K) x ρ δ,
      IsLogConcaveDensity (constrainedReverseDensity x y c ψ β ρ δ ξ)) ∧
    IsLogConcaveDensity (constrainedMarginalDensity x y c ψ β ρ δ) ∧
    (constA3 a₁ a₂ (residualBound y a₀ V) V β N * (β * (N : ℝ)) ^ 2 < (K : ℝ) * (d : ℝ) →
      StrictConcaveOn ℝ (constraintSetB (K := K) x ρ δ)
        (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ)) := by
  set C_N : ℝ := residualBound y a₀ V
  have hCN_pos : 0 < C_N := residualBound_pos y ha₀ hV
  set ρ : ℝ := rhoChoice a₂ β C_N V K
  have hρ_pos : 0 < ρ := rhoChoice_pos ha₂ hβ hCN_pos hV (by omega)
  have hδ1 : δ < 1 := by linarith
  have hK_log : (K : ℝ) * Real.log (2 * (K : ℝ) * (d : ℝ) / δ) ≤ β * (N : ℝ) := by
    have hlog_eq : Real.log (2 * (K : ℝ) * (d : ℝ) / δ) =
        Real.log (2 * (K : ℝ) * (d : ℝ)) + Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    rwa [hlog_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    exact posteriorDensity_eq_integral_constrained hN (by omega) (by omega)
      hx y c hψ.continuous β hρ_pos hδ0 hδ1 w
  · intro ξ hξ
    exact isLogConcaveDensity_constrainedReverseDensity hN (by omega) (by omega)
      hψ hβ hV ha₀ ha₂ hδ0 (hδ.trans (by norm_num)) hx hc hψ₀ hψ₂ hξ
  · exact isLogConcaveDensity_constrainedMarginalDensity hN hK hd hψ hβ hV ha₀ ha₂
      hδ0 (hδ.trans (by norm_num)) hx hc hψ₀ hψ₁ hK_log hKd
  · intro hKd_strict
    exact strictConcaveOn_log_constrainedMarginalDensity hN hK hd hψ hβ hV ha₀ ha₂
      hδ0 (hδ.trans (by norm_num)) hx hc hψ₀ hψ₁ hK_log hKd_strict


end Papers.arxiv_2411_17667

end
