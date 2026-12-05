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

public import Papers.arxiv_2411_17667.CumulantOscillation
public import PaperLib.Probability.LogSobolev.HolleyStroock

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cumulant Generating Function Growth and Alternative Variance Comparison

Formalizes Section 4.4 **Lemma 6 (`\label{CGF_Growth}`, eqs. 666, 1258)** and **Appendix
Section 7.5 (`\label{Alternative_app}`, line 1404)** of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`).

## Main declarations

- `Papers.«arxiv-2411.17667».revCGF_diff_le_of_rhoDelta` and
  `Papers.«arxiv-2411.17667».revCGF_diff_le`: **Lemma 6 (`\label{CGF_Growth}`,
  eqs. 666, 1258)** bounding `((ℓ - 1) / ℓ) Γ_ξ(ℓ / (ℓ - 1)) - Γ_ξ(1)` for `ξ ∈ B` and `ℓ ≥ 2`.
- `Papers.«arxiv-2411.17667».variance_constrainedReverseMeasure_le_div`:
  **Appendix Section 7.5 (`\label{Alternative_app}`, line 1404)** bounding
  `Var_{p*}[f(w) | ξ] ≤ Var_p[f(w) | ξ] / (1 - δ)` for `ξ ∈ B`.

## Source correspondence

- Section 4.4 & Appendix Section 7.3, Lemma 6 (`\label{CGF_Growth}`, eqs. 658--667, 1241--1268).
- Appendix Section 7.5 (`\label{Alternative_app}`, line 1404).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

private lemma revCGF_diff_le_of_osc {N K d ℓ : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (M_osc : ℝ)
    (hosc_pair : ∀ {w w₀ : EuclideanSpace ℝ (Fin K × Fin d)},
      w ∈ productL1Ball K d → w₀ ∈ productL1Ball K d →
      revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ ≤ M_osc) :
    (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
        revCGF x y c ψ β ρ δ ξ 1 ≤ (1 / (ℓ : ℝ)) * M_osc := by
  let P₀ := continuousPriorMeasure K d
  have hw_int : Integrable (revLogWeight x y c ψ β ρ δ ξ) P₀ :=
    integrable_revLogWeight hN hK hd x y c hψ β hρ hδ0 hδ1 ξ
  have hcent_le {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
      centeredRevLogWeight x y c ψ β ρ δ ξ w ≤ M_osc := by
    have hsub_int : Integrable (fun w₀ ↦ revLogWeight x y c ψ β ρ δ ξ w -
        revLogWeight x y c ψ β ρ δ ξ w₀) P₀ := (integrable_const _).sub hw_int
    have hmono := integral_mono_ae hsub_int (integrable_const M_osc)
      ((ae_mem_productL1Ball_continuousPriorMeasure K d).mono fun w₀ hw₀ ↦ hosc_pair hw hw₀)
    rw [integral_sub (integrable_const _) hw_int, integral_const, integral_const,
      probReal_univ, one_smul, one_smul] at hmono
    simpa [centeredRevLogWeight_def] using hmono
  have hint_exp (τ : ℝ) :
      Integrable (fun w ↦ Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w)) P₀ :=
    integrable_exp_mul_centeredRevLogWeight hN hK hd x y c hψ β hρ hδ0 hδ1 ξ τ
  have hpos_exp (τ : ℝ) : 0 < ∫ w, Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w) ∂P₀ :=
    integral_exp_pos (hint_exp τ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hsub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  set q : ℝ := (ℓ : ℝ) / ((ℓ : ℝ) - 1)
  have hpt_exp : ∀ᵐ w ∂P₀, Real.exp (q * centeredRevLogWeight x y c ψ β ρ δ ξ w) ≤
      Real.exp (M_osc / ((ℓ : ℝ) - 1)) *
        Real.exp (1 * centeredRevLogWeight x y c ψ β ρ δ ξ w) := by
    filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hq_split : q * centeredRevLogWeight x y c ψ β ρ δ ξ w =
        (1 / ((ℓ : ℝ) - 1)) * centeredRevLogWeight x y c ψ β ρ δ ξ w +
          1 * centeredRevLogWeight x y c ψ β ρ δ ξ w := by
      dsimp only [q]
      field_simp [hsub_pos.ne']
      ring
    rw [hq_split]
    have hmul := mul_le_mul_of_nonneg_left (hcent_le hw) (by positivity : 0 ≤ 1 / ((ℓ : ℝ) - 1))
    rw [one_div_mul_eq_div, one_div_mul_eq_div] at hmul
    rw [one_div_mul_eq_div]
    linarith
  have hint_q_le : (∫ w, Real.exp (q * centeredRevLogWeight x y c ψ β ρ δ ξ w) ∂P₀) ≤
      Real.exp (M_osc / ((ℓ : ℝ) - 1)) *
        ∫ w, Real.exp (1 * centeredRevLogWeight x y c ψ β ρ δ ξ w) ∂P₀ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hint_exp q) ((hint_exp 1).const_mul _) hpt_exp
  have hlog_q_le : revCGF x y c ψ β ρ δ ξ q ≤ M_osc / ((ℓ : ℝ) - 1) + revCGF x y c ψ β ρ δ ξ 1 := by
    rw [revCGF_def, revCGF_def]
    calc Real.log (∫ w, Real.exp (q * centeredRevLogWeight x y c ψ β ρ δ ξ w) ∂P₀)
        ≤ Real.log (Real.exp (M_osc / ((ℓ : ℝ) - 1)) *
            ∫ w, Real.exp (1 * centeredRevLogWeight x y c ψ β ρ δ ξ w) ∂P₀) :=
          Real.log_le_log (hpos_exp q) hint_q_le
      _ = M_osc / ((ℓ : ℝ) - 1) +
            Real.log (∫ w, Real.exp (1 * centeredRevLogWeight x y c ψ β ρ δ ξ w) ∂P₀) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (hpos_exp 1).ne', Real.log_exp]
  have hcgf1_nn : 0 ≤ revCGF x y c ψ β ρ δ ξ 1 :=
    revCGF_one_nonneg hN hK hd x y c hψ β hρ hδ0 hδ1 ξ
  have hmul_le : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * revCGF x y c ψ β ρ δ ξ q ≤
      (1 / (ℓ : ℝ)) * M_osc + (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * revCGF x y c ψ β ρ δ ξ 1 := by
    have h := mul_le_mul_of_nonneg_left hlog_q_le (by positivity : 0 ≤ ((ℓ : ℝ) - 1) / (ℓ : ℝ))
    have hsimp : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (M_osc / ((ℓ : ℝ) - 1)) = (1 / (ℓ : ℝ)) * M_osc := by
      field_simp [hℓ_pos.ne', hsub_pos.ne']
    linarith
  have hrem : (1 / (ℓ : ℝ)) * revCGF x y c ψ β ρ δ ξ 1 ≥ 0 := by positivity
  have hid : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * revCGF x y c ψ β ρ δ ξ 1 -
      revCGF x y c ψ β ρ δ ξ 1 = -((1 / (ℓ : ℝ)) * revCGF x y c ψ β ρ δ ξ 1) := by
    field_simp [hℓ_pos.ne']
    ring
  linarith

/-- **Refined Lemma 6 (`eq. 1258`)**: Cumulant generating function growth bound for
`ρ = ρ_δ = rhoDelta a₂ β C_N V δ K`. -/
theorem revCGF_diff_le_of_rhoDelta {N K d ℓ : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116) (hH : revH δ < 1)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)}
    (hξ : ξ ∈ constraintSetB (K := K) x (rhoDelta a₂ β (residualBound y a₀ V) V δ K) δ) :
    (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        revCGF x y c ψ β (rhoDelta a₂ β (residualBound y a₀ V) V δ K) δ ξ
          ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
        revCGF x y c ψ β (rhoDelta a₂ β (residualBound y a₀ V) V δ K) δ ξ 1 ≤
      (1 / (ℓ : ℝ)) *
        (constA1Delta a₁ a₂ δ * residualBound y a₀ V * V * β * (N : ℝ) +
          constA2Delta a₂ δ * √(residualBound y a₀ V * V * β * (N : ℝ)) *
            √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))) := by
  set C_N : ℝ := residualBound y a₀ V
  have hCN_pos : 0 < C_N := residualBound_pos y ha₀ hV
  set ρ : ℝ := rhoDelta a₂ β C_N V δ K
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; rw [rhoDelta_def]
    exact div_pos (rhoBase_pos ha₂ hβ hCN_pos hV (by omega)) (by linarith)
  have hδ1 : δ < 1 := by linarith
  let M_osc : ℝ :=
    constA1Delta a₁ a₂ δ * C_N * V * β * (N : ℝ) +
      constA2Delta a₂ δ * √(C_N * V * β * (N : ℝ)) *
        √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))
  have hosc_pair {w w₀ : EuclideanSpace ℝ (Fin K × Fin d)}
      (hw : w ∈ productL1Ball K d) (hw₀ : w₀ ∈ productL1Ball K d) :
      revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ ≤ M_osc := by
    have hgen := revLogWeight_sub_le_general hN hK hd x y c hψ hβ hV.le hρ_pos hδ0 hδ hx hc
      hψ₀ hψ₁ hξ hw hw₀
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1d_pos : 0 < 1 / (1 - revH δ) := by positivity
    have hρK : ρ * (K : ℝ) = (1 / (1 - revH δ)) * a₂ * β * C_N * V := by
      dsimp only [ρ]; rw [rhoDelta_def, rhoBase_def]
      field_simp [hK_ne]
    have hterm1 : 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * ρ * (K : ℝ) * (N : ℝ) =
        constA1Delta a₁ a₂ δ * C_N * V * β * (N : ℝ) := by
      rw [constA1Delta_def]
      calc 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * ρ * (K : ℝ) * (N : ℝ)
          = 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * (ρ * (K : ℝ)) * (N : ℝ) := by ring
        _ = 2 * a₁ * C_N * V * β * (N : ℝ) +
              4 * ((1 / (1 - revH δ)) * a₂ * β * C_N * V) * (N : ℝ) := by rw [hρK]
        _ = (2 * a₁ + 4 * (1 / (1 - revH δ)) * a₂) * C_N * V * β * (N : ℝ) := by ring
    have hterm2 : 2 * √(ρ * (N : ℝ) * (K : ℝ)) =
        constA2Delta a₂ δ * √(C_N * V * β * (N : ℝ)) := by
      rw [constA2Delta_def]
      have harg : ρ * (N : ℝ) * (K : ℝ) =
          ((1 / (1 - revH δ)) * a₂) * (C_N * V * β * (N : ℝ)) := by
        calc ρ * (N : ℝ) * (K : ℝ) = (ρ * (K : ℝ)) * (N : ℝ) := by ring
          _ = ((1 / (1 - revH δ)) * a₂) * (C_N * V * β * (N : ℝ)) := by rw [hρK]; ring
      rw [harg, Real.sqrt_mul (by positivity), ← mul_assoc]
    change revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ ≤ M_osc
    dsimp only [M_osc]
    rw [← hterm1, ← hterm2]
    exact hgen
  exact revCGF_diff_le_of_osc hN (by omega) (by omega) hℓ x y c hψ.continuous β hρ_pos hδ0 hδ1
    ξ M_osc hosc_pair

/-- **Lemma 6 (`\label{CGF_Growth}`, eq. 666)**: Cumulant generating function growth bound for
`ρ = 2 * ρ_0 = rhoChoice a₂ β C_N V K` and `0 < δ ≤ 0.116`, `d ≥ 2`, `K ≥ 2`, `ℓ ≥ 2`. -/
theorem revCGF_diff_le {N K d ℓ : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₁ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)}
    (hξ : ξ ∈ constraintSetB (K := K) x (rhoChoice a₂ β (residualBound y a₀ V) V K) δ) :
    (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        revCGF x y c ψ β (rhoChoice a₂ β (residualBound y a₀ V) V K) δ ξ
          ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
        revCGF x y c ψ β (rhoChoice a₂ β (residualBound y a₀ V) V K) δ ξ 1 ≤
      (1 / (ℓ : ℝ)) *
        (constA1 a₁ a₂ * residualBound y a₀ V * V * β * (N : ℝ) +
          constA2 a₂ * √(residualBound y a₀ V * V * β * (N : ℝ)) *
            √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))) := by
  set C_N : ℝ := residualBound y a₀ V
  have hCN_pos : 0 < C_N := residualBound_pos y ha₀ hV
  set ρ : ℝ := rhoChoice a₂ β C_N V K
  have hρ_pos : 0 < ρ := rhoChoice_pos ha₂ hβ hCN_pos hV (by omega)
  have hδ1 : δ < 1 := by linarith
  let M_osc : ℝ :=
    constA1 a₁ a₂ * C_N * V * β * (N : ℝ) +
      constA2 a₂ * √(C_N * V * β * (N : ℝ)) *
        √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ))
  have hosc_pair {w w₀ : EuclideanSpace ℝ (Fin K × Fin d)}
      (hw : w ∈ productL1Ball K d) (hw₀ : w₀ ∈ productL1Ball K d) :
      revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ ≤ M_osc := by
    have hgen := revLogWeight_sub_le_general hN hK hd x y c hψ hβ hV.le hρ_pos hδ0 hδ hx hc
      hψ₀ hψ₁ hξ hw hw₀
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hρK : ρ * (K : ℝ) = 2 * a₂ * β * C_N * V := by
      dsimp only [ρ]; rw [rhoChoice_def, rhoBase_def]
      field_simp [hK_ne]
    have hterm1 : 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * ρ * (K : ℝ) * (N : ℝ) =
        constA1 a₁ a₂ * C_N * V * β * (N : ℝ) := by
      rw [constA1_def]
      calc 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * ρ * (K : ℝ) * (N : ℝ)
          = 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * (ρ * (K : ℝ)) * (N : ℝ) := by ring
        _ = 2 * a₁ * C_N * V * β * (N : ℝ) + 4 * (2 * a₂ * β * C_N * V) * (N : ℝ) := by
              rw [hρK]
        _ = (2 * a₁ + 8 * a₂) * C_N * V * β * (N : ℝ) := by ring
    have hterm2 : 2 * √(ρ * (N : ℝ) * (K : ℝ)) =
        constA2 a₂ * √(C_N * V * β * (N : ℝ)) := by
      rw [constA2_def]
      have harg : ρ * (N : ℝ) * (K : ℝ) = (2 * a₂) * (C_N * V * β * (N : ℝ)) := by
        calc ρ * (N : ℝ) * (K : ℝ) = (ρ * (K : ℝ)) * (N : ℝ) := by ring
          _ = (2 * a₂) * (C_N * V * β * (N : ℝ)) := by rw [hρK]; ring
      rw [harg, Real.sqrt_mul (by positivity), ← mul_assoc]
    change revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ ≤ M_osc
    dsimp only [M_osc]
    rw [← hterm1, ← hterm2]
    exact hgen
  exact revCGF_diff_le_of_osc hN (by omega) (by omega) hℓ x y c hψ.continuous β hρ_pos hδ0 hδ1
    ξ M_osc hosc_pair

/-! ### 4. Appendix Section 7.5 Conditional Variance Comparison (`\label{Alternative_app}`) -/

/-- **Appendix Section 7.5 (`\label{Alternative_app}`, line 1404)**: For any continuous
functional `f(w)` on `(S^d_1)^K`, `Var_{p*}[f(w) | ξ] ≤ Var_p[f(w) | ξ] / (1 - δ)`. -/
theorem variance_constrainedReverseMeasure_le_div {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K))
    {f : EuclideanSpace ℝ (Fin K × Fin d) → ℝ} (hf : Continuous f) :
    variance f (constrainedReverseMeasure x y c ψ β ρ δ ξ) ≤
      variance f (unconstrainedReverseMeasure x y c ψ β ρ ξ) / (1 - δ) := by
  have : IsProbabilityMeasure (posteriorMeasure x y c ψ β) :=
    isProbabilityMeasure_posteriorMeasure x y c hψ β
  let P_unc := unconstrainedReverseMeasure x y c ψ β ρ ξ
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le).continuous
  have hint_quad : Integrable (fun w ↦ Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2))
      (posteriorMeasure x y c ψ β) := by
    obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (Real.continuous_exp.comp (by fun_prop : Continuous fun w ↦
        -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2)).continuousOn
    refine Integrable.of_mem_Icc (-M) M
      (Real.continuous_exp.comp (by fun_prop : Continuous fun w ↦
        -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2)).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_posteriorMeasure x y c ψ β] with w hw
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  have hprob_unc : IsProbabilityMeasure P_unc := by
    dsimp only [P_unc]
    rw [unconstrainedReverseMeasure_def]
    exact isProbabilityMeasure_tilted hint_quad
  have htilted_eq : constrainedReverseMeasure x y c ψ β ρ δ ξ =
      P_unc.tilted (fun w ↦ -logCouplingNormConst x ρ δ w) := by
    dsimp only [P_unc]
    rw [constrainedReverseMeasure_def, unconstrainedReverseMeasure_def, tilted_tilted hint_quad]
    congr 1
  have h_ae_unc : ∀ᵐ w ∂P_unc, w ∈ productL1Ball K d :=
    (tilted_absolutelyContinuous (posteriorMeasure x y c ψ β)
      (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2)).ae_le
      (ae_mem_productL1Ball_posteriorMeasure x y c ψ β)
  have hosc : ∀ᵐ w ∂P_unc,
      -logCouplingNormConst x ρ δ w ∈ Set.Icc (0 : ℝ) (-Real.log (1 - δ)) := by
    filter_upwards [h_ae_unc] with w hw
    obtain ⟨h1, h2⟩ := log_one_sub_le_logCouplingNormConst hN hK h₁ hx hρ hδ0 hδ1 hw
    exact ⟨by linarith, by linarith⟩
  obtain ⟨M_f, hM_f⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn hf.continuousOn
  have hf_mem2 : MemLp f 2 P_unc := MemLp.of_bound hf.aestronglyMeasurable M_f
    (h_ae_unc.mono fun w hw ↦ hM_f w hw)
  have hvar_le := Measure.variance_tilted_le hZ_cont.neg.aestronglyMeasurable hosc hf_mem2
  rw [htilted_eq]
  have hexp_eq : Real.exp (-Real.log (1 - δ) - 0) * variance f P_unc =
      variance f P_unc / (1 - δ) := by
    rw [sub_zero, Real.exp_neg, Real.exp_log (by linarith)]
    ring
  rwa [hexp_eq] at hvar_le

end Papers.arxiv_2411_17667

end
