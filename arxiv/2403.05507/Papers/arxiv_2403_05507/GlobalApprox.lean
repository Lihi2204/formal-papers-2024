/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "The Michaelis--Menten reaction at low
substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation",
arXiv:2403.05507 (2024-03-08), https://arxiv.org/abs/2403.05507. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_05507.Comparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Linear Solution and Global $O(s_0^2)$ Error Estimate

Formalization of Section 2.2 (`\eqref{nicelinsol}`, Proposition `\ref{baseprop}` parts (a)–(e)):

1. **Closed-form solution `\eqref{nicelinsol}`**: `mmNiceLinSol` and its exact agreement with
   `matrixMulVecSol` for `mmLinMatrix` (`prop2a_linSol_eq_mmNiceLinSol`), `mmLowerMatrix` with
   `K_M ↦ K_M + s₀` (`prop2b_lowerSol_eq_mmNiceLinSol`), and `mmUpperMatrix` with
   `K_S ↦ K_S + s₀` (`prop2c_upperSol_eq_mmNiceLinSol`).
2. **Global bracketing (`\eqref{niceests}`, Proposition `\ref{baseprop}`(d))**: for `s₀ < K` and
   all `t ≥ 0`, both the nonlinear irreversible Michaelis--Menten solution `(s, c)` and the linear
   approximation `(s^*, c^*)` lie componentwise between `(s_low, c_low)` and `(s_up, c_up)`.
3. **Uniform global quadratic error bound (Proposition `\ref{baseprop}`(e))**: for any nonempty
   compact subset `M ⊆ ℝ⁴_{>0}`, with `K^* = min { k₂ / k₁ | π ∈ M }`, there exists `C > 0`
   depending only on `M` such that `|(s - s^*)/s₀| ≤ C * s₀` and `|(c - c^*)/s₀| ≤ C * s₀` hold
   uniformly for all `π ∈ M`, `0 < s₀ ≤ K^* / 2`, and `t ≥ 0`.

## Main declarations

- `Papers.arxiv_2403_05507.mmNiceLinSol`
- `Papers.arxiv_2403_05507.prop2a_linSol_eq_mmNiceLinSol`,
  `Papers.arxiv_2403_05507.prop2b_lowerSol_eq_mmNiceLinSol`,
  `Papers.arxiv_2403_05507.prop2c_upperSol_eq_mmNiceLinSol`
- `Papers.arxiv_2403_05507.prop2d_global_estimates`
- `Papers.arxiv_2403_05507.prop2e_uniform_quadratic_error`

## Source correspondence

- Source: `sm_5.tex` (`arXiv:2403.05507`, 2024-03-08).
- Section 2.2 (`\eqref{nicelinsol}`, `\eqref{niceests}`).

## Formalization Notes

None in the formalized proposition statements; Remark 3's inequality `s₀ / K_S < s₀ / K_M` is
documented in `README.md#formalization-notes` and `Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2403_05507

open ODE

/-! ### 1. Closed-Form Solution `\eqref{nicelinsol}` and Proposition 2(a)–(c) -/

section NiceLinSol

/-- Explicit closed-form formula `\eqref{nicelinsol}` for the linear Michaelis--Menten system
starting at `(s₀, 0)` with derived constants `K_S`, `K_M`. -/
def mmNiceLinSol (k₁ KS KM e₀ s₀ t : ℝ) : Fin 2 → ℝ :=
  let d := Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀)
  let e₁ := Real.exp (-((KM + e₀ - d) * k₁ * t / 2))
  let e₂ := Real.exp (-((KM + e₀ + d) * k₁ * t / 2))
  ![s₀ * e₁ / (2 * d) * (KM - e₀ + d) + s₀ * e₂ / (2 * d) * (-(KM - e₀) + d),
    s₀ * e₁ / (2 * d) * (2 * e₀) + s₀ * e₂ / (2 * d) * (-2 * e₀)]

/-- Defining equality for `Papers.arxiv_2403_05507.mmNiceLinSol`. -/
theorem mmNiceLinSol_def (k₁ KS KM e₀ s₀ t : ℝ) :
    mmNiceLinSol k₁ KS KM e₀ s₀ t =
      let d := Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀)
      let e₁ := Real.exp (-((KM + e₀ - d) * k₁ * t / 2))
      let e₂ := Real.exp (-((KM + e₀ + d) * k₁ * t / 2))
      ![s₀ * e₁ / (2 * d) * (KM - e₀ + d) + s₀ * e₂ / (2 * d) * (-(KM - e₀) + d),
        s₀ * e₁ / (2 * d) * (2 * e₀) + s₀ * e₂ / (2 * d) * (-2 * e₀)] := rfl

/-- Equivalence between `placeholderSol (k₁ * e₀) (k₁ * KS) (k₁ * KM)` and `mmNiceLinSol`. -/
theorem placeholderSol_eq_mmNiceLinSol {k₁ : ℝ} (hk₁ : 0 < k₁) {KS KM e₀ : ℝ}
    (hd : 0 < (KM - e₀) ^ 2 + 4 * KS * e₀) (s₀ t : ℝ) :
    placeholderSol (k₁ * e₀) (k₁ * KS) (k₁ * KM) s₀ t = mmNiceLinSol k₁ KS KM e₀ s₀ t := by
  have hdisc_eq :
      placeholderDisc (k₁ * e₀) (k₁ * KS) (k₁ * KM) =
        k₁ ^ 2 * ((KM - e₀) ^ 2 + 4 * KS * e₀) := by
    rw [placeholderDisc_def]; ring
  have hsqrt_eq :
      Real.sqrt (placeholderDisc (k₁ * e₀) (k₁ * KS) (k₁ * KM)) =
        k₁ * Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀) := by
    rw [hdisc_eq, Real.sqrt_mul (sq_nonneg k₁), Real.sqrt_sq hk₁.le]
  have heig1 :
      placeholderEigvalPlus (k₁ * e₀) (k₁ * KS) (k₁ * KM) * t =
        -((KM + e₀ - Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀)) * k₁ * t / 2) := by
    rw [placeholderEigvalPlus_def, hsqrt_eq]; ring
  have heig2 :
      placeholderEigvalMinus (k₁ * e₀) (k₁ * KS) (k₁ * KM) * t =
        -((KM + e₀ + Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀)) * k₁ * t / 2) := by
    rw [placeholderEigvalMinus_def, hsqrt_eq]; ring
  have hd_ne : Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀) ≠ 0 := Real.sqrt_ne_zero'.mpr hd
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [placeholderSol_def, mmNiceLinSol, Matrix.cons_val_zero, hsqrt_eq, heig1, heig2]
    field_simp [hk₁.ne', hd_ne]
    ring
  · simp only [placeholderSol_def, mmNiceLinSol, Matrix.cons_val_one, Matrix.cons_val_zero,
      hsqrt_eq, heig1, heig2]
    field_simp [hk₁.ne', hd_ne]
    ring

/-- **Proposition 2(a)**: the solution of the linear Michaelis--Menten system `\eqref{eqmmlin}`
with initial value `(s₀, 0)` equals `mmNiceLinSol` (`\eqref{nicelinsol}`). -/
theorem prop2a_linSol_eq_mmNiceLinSol {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (s₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmLinMatrix k₁ km₁ k₂ e₀) ![s₀, 0] t =
      mmNiceLinSol k₁ (dissociationConst k₁ km₁) (michaelisConst k₁ km₁ k₂) e₀ s₀ t := by
  have hβ : k₁ * dissociationConst k₁ km₁ = km₁ := by
    rw [dissociationConst_def]; exact mul_div_cancel₀ _ hk₁.ne'
  have hγ : k₁ * michaelisConst k₁ km₁ k₂ = km₁ + k₂ := by
    rw [michaelisConst_def]; exact mul_div_cancel₀ _ hk₁.ne'
  have hKS : 0 < dissociationConst k₁ km₁ := dissociationConst_pos hk₁ hkm₁
  have hd : 0 < (michaelisConst k₁ km₁ k₂ - e₀) ^ 2 + 4 * dissociationConst k₁ km₁ * e₀ := by
    positivity
  have hΔ : 0 < placeholderDisc (k₁ * e₀) km₁ (km₁ + k₂) :=
    placeholderDisc_pos (mul_pos hk₁ he₀) hkm₁ _
  rw [mmLinMatrix_eq_placeholderMatrix, lemma2_placeholderSol_eq_matrixMulVecSol hΔ s₀ ht]
  calc placeholderSol (k₁ * e₀) km₁ (km₁ + k₂) s₀ t
    _ = placeholderSol (k₁ * e₀) (k₁ * dissociationConst k₁ km₁)
          (k₁ * michaelisConst k₁ km₁ k₂) s₀ t := by rw [hβ, hγ]
    _ = mmNiceLinSol k₁ (dissociationConst k₁ km₁) (michaelisConst k₁ km₁ k₂) e₀ s₀ t :=
        placeholderSol_eq_mmNiceLinSol hk₁ hd s₀ t

/-- **Proposition 2(b)**: the lower comparison solution for matrix `G` with initial value
`(s₀, 0)` is obtained by replacing `K_M` with `K_M + s₀` in `\eqref{nicelinsol}`. -/
theorem prop2b_lowerSol_eq_mmNiceLinSol {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (s₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmLowerMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t =
      mmNiceLinSol k₁ (dissociationConst k₁ km₁) (michaelisConst k₁ km₁ k₂ + s₀) e₀ s₀ t := by
  have hβ : k₁ * dissociationConst k₁ km₁ = km₁ := by
    rw [dissociationConst_def]; exact mul_div_cancel₀ _ hk₁.ne'
  have hγ : k₁ * (michaelisConst k₁ km₁ k₂ + s₀) = k₁ * s₀ + km₁ + k₂ := by
    rw [michaelisConst_def, mul_add, mul_div_cancel₀ _ hk₁.ne']; ring
  have hKS : 0 < dissociationConst k₁ km₁ := dissociationConst_pos hk₁ hkm₁
  have hd :
      0 < (michaelisConst k₁ km₁ k₂ + s₀ - e₀) ^ 2 + 4 * dissociationConst k₁ km₁ * e₀ := by
    positivity
  have hΔ : 0 < placeholderDisc (k₁ * e₀) km₁ (k₁ * s₀ + km₁ + k₂) :=
    placeholderDisc_pos (mul_pos hk₁ he₀) hkm₁ _
  rw [mmLowerMatrix_eq_placeholderMatrix, lemma2_placeholderSol_eq_matrixMulVecSol hΔ s₀ ht]
  calc placeholderSol (k₁ * e₀) km₁ (k₁ * s₀ + km₁ + k₂) s₀ t
    _ = placeholderSol (k₁ * e₀) (k₁ * dissociationConst k₁ km₁)
          (k₁ * (michaelisConst k₁ km₁ k₂ + s₀)) s₀ t := by rw [hβ, hγ]
    _ = mmNiceLinSol k₁ (dissociationConst k₁ km₁)
          (michaelisConst k₁ km₁ k₂ + s₀) e₀ s₀ t :=
        placeholderSol_eq_mmNiceLinSol hk₁ hd s₀ t

/-- **Proposition 2(c)**: the upper comparison solution for matrix `H` with initial value
`(s₀, 0)` is obtained by replacing `K_S` with `K_S + s₀` in `\eqref{nicelinsol}`. -/
theorem prop2c_upperSol_eq_mmNiceLinSol {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) ![s₀, 0] t =
      mmNiceLinSol k₁ (dissociationConst k₁ km₁ + s₀) (michaelisConst k₁ km₁ k₂) e₀ s₀ t := by
  have hβ : k₁ * (dissociationConst k₁ km₁ + s₀) = k₁ * s₀ + km₁ := by
    rw [dissociationConst_def, mul_add, mul_div_cancel₀ _ hk₁.ne']; ring
  have hγ : k₁ * michaelisConst k₁ km₁ k₂ = km₁ + k₂ := by
    rw [michaelisConst_def]; exact mul_div_cancel₀ _ hk₁.ne'
  have hKS : 0 < dissociationConst k₁ km₁ := dissociationConst_pos hk₁ hkm₁
  have hd :
      0 < (michaelisConst k₁ km₁ k₂ - e₀) ^ 2 + 4 * (dissociationConst k₁ km₁ + s₀) * e₀ := by
    positivity
  have hΔ : 0 < placeholderDisc (k₁ * e₀) (k₁ * s₀ + km₁) (km₁ + k₂) :=
    placeholderDisc_pos (mul_pos hk₁ he₀) (by positivity) _
  rw [mmUpperMatrix_eq_placeholderMatrix, lemma2_placeholderSol_eq_matrixMulVecSol hΔ s₀ ht]
  calc placeholderSol (k₁ * e₀) (k₁ * s₀ + km₁) (km₁ + k₂) s₀ t
    _ = placeholderSol (k₁ * e₀) (k₁ * (dissociationConst k₁ km₁ + s₀))
          (k₁ * michaelisConst k₁ km₁ k₂) s₀ t := by rw [hβ, hγ]
    _ = mmNiceLinSol k₁ (dissociationConst k₁ km₁ + s₀)
          (michaelisConst k₁ km₁ k₂) e₀ s₀ t :=
        placeholderSol_eq_mmNiceLinSol hk₁ hd s₀ t

end NiceLinSol

/-! ### 2. Proposition 2(d): Global Bracketing Inequalities `\eqref{niceests}` -/

section GlobalBracketing

theorem mmLowerMatrix_mulVec_le_mmLinMatrix_mulVec {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hs₀ : 0 ≤ s₀) {x : Fin 2 → ℝ} (hx1 : 0 ≤ x 1) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ *ᵥ x ≤ mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ x := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLowerMatrix_apply_zero_zero, mmLowerMatrix_apply_zero_one, mmLinMatrix_apply_zero_zero,
      mmLinMatrix_apply_zero_one, le_refl]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLowerMatrix_apply_one_zero, mmLowerMatrix_apply_one_one, mmLinMatrix_apply_one_zero,
      mmLinMatrix_apply_one_one]
    have h : 0 ≤ k₁ * s₀ * x 1 := mul_nonneg (mul_nonneg hk₁ hs₀) hx1
    linarith

theorem mmLinMatrix_mulVec_le_mmUpperMatrix_mulVec {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hs₀ : 0 ≤ s₀) {x : Fin 2 → ℝ} (hx1 : 0 ≤ x 1) :
    mmLinMatrix k₁ km₁ k₂ e₀ *ᵥ x ≤ mmUpperMatrix k₁ km₁ k₂ e₀ s₀ *ᵥ x := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLinMatrix_apply_zero_zero, mmLinMatrix_apply_zero_one, mmUpperMatrix_apply_zero_zero,
      mmUpperMatrix_apply_zero_one]
    have h : 0 ≤ k₁ * s₀ * x 1 := mul_nonneg (mul_nonneg hk₁ hs₀) hx1
    linarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      mmLinMatrix_apply_one_zero, mmLinMatrix_apply_one_one, mmUpperMatrix_apply_one_zero,
      mmUpperMatrix_apply_one_one, le_refl]

/-- **Proposition 2(d) (`\eqref{niceests}`)**: when `s₀ < K`, both the nonlinear solution `(s, c)`
of `\eqref{eqmmirrev}` and the linearized solution `(s^*, c^*)` of `\eqref{eqmmlin}` satisfy the
global componentwise bracketing `s_low ≤ s, s^* ≤ s_up` and `c_low ≤ c, c^* ≤ c_up` for all
`t ≥ 0`. -/
theorem prop2d_global_estimates {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 ≤ s₀)
    (hlt : s₀ < vanSlykeCullenConst k₁ k₂) :
    let KS := dissociationConst k₁ km₁
    let KM := michaelisConst k₁ km₁ k₂
    let x₀ : Fin 2 → ℝ := ![s₀, 0]
    let sol := mmIrrevSol k₁ km₁ k₂ e₀ s₀ hk₁.le hkm₁.le hk₂.le he₀.le x₀
      (init_mem_mmDomain he₀.le hs₀)
    let lin := mmNiceLinSol k₁ KS KM e₀ s₀
    let low := mmNiceLinSol k₁ KS (KM + s₀) e₀ s₀
    let up := mmNiceLinSol k₁ (KS + s₀) KM e₀ s₀
    ∀ t : ℝ, 0 ≤ t →
      low t 0 ≤ sol t 0 ∧ sol t 0 ≤ up t 0 ∧
      low t 0 ≤ lin t 0 ∧ lin t 0 ≤ up t 0 ∧
      low t 1 ≤ sol t 1 ∧ sol t 1 ≤ up t 1 ∧
      low t 1 ≤ lin t 1 ∧ lin t 1 ≤ up t 1 := by
  intro KS KM x₀ sol lin low up t ht
  have hx₀ : x₀ ∈ mmDomain e₀ s₀ := init_mem_mmDomain he₀.le hs₀
  have hlow_eq : low t = matrixMulVecSol (mmLowerMatrix k₁ km₁ k₂ e₀ s₀) x₀ t :=
    (prop2b_lowerSol_eq_mmNiceLinSol hk₁ hkm₁ he₀ s₀ ht).symm
  have hlin_eq : lin t = matrixMulVecSol (mmLinMatrix k₁ km₁ k₂ e₀) x₀ t :=
    (prop2a_linSol_eq_mmNiceLinSol hk₁ hkm₁ he₀ s₀ ht).symm
  have hup_eq : up t = matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) x₀ t :=
    (prop2c_upperSol_eq_mmNiceLinSol hk₁ hkm₁ he₀ hs₀ ht).symm
  have h_nl_low := lemma1b_lower_estimate hk₁.le hkm₁.le hk₂.le he₀.le hx₀ ht
  have h_nl_up := lemma1c_upper_estimate hk₁.le hkm₁.le hk₂.le he₀.le hs₀ hx₀ ht
  have h_lin_low :
      matrixMulVecSol (mmLowerMatrix k₁ km₁ k₂ e₀ s₀) x₀ t ≤
        matrixMulVecSol (mmLinMatrix k₁ km₁ k₂ e₀) x₀ t :=
    kamke_le_linear_mulVec_of_le_Ici (isMetzlerMatrix_mmLowerMatrix hk₁.le hkm₁.le he₀.le)
      (fun z (hz : z ∈ mmDomain e₀ s₀) ↦
        mmLowerMatrix_mulVec_le_mmLinMatrix_mulVec hk₁.le hs₀ hz.2.1)
      (continuousOn_matrixMulVecSol _ _) (continuousOn_matrixMulVecSol _ _)
      (fun r hr ↦ mmLin_mem_mmDomain hk₁ hkm₁.le hk₂.le he₀.le hlt.le hx₀ hr)
      (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r)
      (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r)
      (by simp) t ht
  have h_lin_up :
      matrixMulVecSol (mmLinMatrix k₁ km₁ k₂ e₀) x₀ t ≤
        matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) x₀ t :=
    kamke_le_of_le_linear_mulVec_Ici (isMetzlerMatrix_mmUpperMatrix hk₁.le hkm₁.le he₀.le hs₀)
      (fun z (hz : z ∈ mmDomain e₀ s₀) ↦
        mmLinMatrix_mulVec_le_mmUpperMatrix_mulVec hk₁.le hs₀ hz.2.1)
      (continuousOn_matrixMulVecSol _ _) (continuousOn_matrixMulVecSol _ _)
      (fun r hr ↦ mmLin_mem_mmDomain hk₁ hkm₁.le hk₂.le he₀.le hlt.le hx₀ hr)
      (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r)
      (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r)
      (by simp) t ht
  rw [hlow_eq, hlin_eq, hup_eq]
  exact ⟨h_nl_low 0, h_nl_up 0, h_lin_low 0, h_lin_up 0,
    h_nl_low 1, h_nl_up 1, h_lin_low 1, h_lin_up 1⟩

end GlobalBracketing

/-! ### 3. Proposition 2(e): Uniform Global $O(s_0^2)$ Error Estimate -/

section UniformError

private lemma t_mul_exp_neg_le_inv {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    t * Real.exp (-A * t) ≤ 1 / A := by
  have hu : 0 ≤ A * t := mul_nonneg hA.le ht
  have hexp : A * t ≤ Real.exp (A * t) := by linarith [Real.add_one_le_exp (A * t)]
  have hpos : 0 < Real.exp (A * t) := Real.exp_pos _
  have h1 : A * t * Real.exp (-A * t) ≤ 1 := by
    rw [neg_mul, Real.exp_neg]
    calc A * t * (Real.exp (A * t))⁻¹ ≤ Real.exp (A * t) * (Real.exp (A * t))⁻¹ :=
          mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hpos.le)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  calc t * Real.exp (-A * t) = (A * t * Real.exp (-A * t)) / A := by field_simp [hA.ne']
    _ ≤ 1 / A := div_le_div_of_nonneg_right h1 hA.le

private lemma uniform_exp_mode_lip_of_compact {S : Set (Fin 4 → ℝ)} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) {Tmax : ℝ} (hTmax : 0 < Tmax)
    {A A' B B' : ℝ × (Fin 4 → ℝ) → ℝ}
    (hA_cont : ContinuousOn A (Icc 0 Tmax ×ˢ S))
    (hA'_cont : ContinuousOn A' (Icc 0 Tmax ×ˢ S))
    (hB_cont : ContinuousOn B (Icc 0 Tmax ×ˢ S))
    (hB'_cont : ContinuousOn B' (Icc 0 Tmax ×ˢ S))
    (hA_pos : ∀ p ∈ Icc 0 Tmax ×ˢ S, 0 < A p)
    (hA_deriv : ∀ π ∈ S, ∀ σ ∈ Icc 0 Tmax,
      HasDerivAt (fun r ↦ A (r, π)) (A' (σ, π)) σ)
    (hB_deriv : ∀ π ∈ S, ∀ σ ∈ Icc 0 Tmax,
      HasDerivAt (fun r ↦ B (r, π)) (B' (σ, π)) σ) :
    ∃ C > (0 : ℝ), ∀ π ∈ S, ∀ s₀ ∈ Icc 0 Tmax, ∀ t ≥ (0 : ℝ),
      |B (s₀, π) * Real.exp (-A (s₀, π) * t) - B (0, π) * Real.exp (-A (0, π) * t)| ≤ C * s₀ := by
  let K : Set (ℝ × (Fin 4 → ℝ)) := Icc 0 Tmax ×ˢ S
  have hK_comp : IsCompact K := isCompact_Icc.prod hS_comp
  obtain ⟨π₀, hπ₀⟩ := hS_ne
  have hK_ne : K.Nonempty := ⟨(0, π₀), ⟨le_rfl, hTmax.le⟩, hπ₀⟩
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hK_comp.exists_isMinOn hK_ne hA_cont
  let Astar : ℝ := A pmin
  have hAstar_pos : 0 < Astar := hA_pos pmin hpmin_mem
  have hAstar_le : ∀ p ∈ K, Astar ≤ A p := fun p hp ↦ hpmin hp
  obtain ⟨Adub, hAdub⟩ := hK_comp.exists_bound_of_continuousOn hA'_cont
  obtain ⟨Bstar, hBstar⟩ := hK_comp.exists_bound_of_continuousOn hB_cont
  obtain ⟨Bdub, hBdub⟩ := hK_comp.exists_bound_of_continuousOn hB'_cont
  let A'' := max Adub 0
  let Bmax := max Bstar 0
  let B'' := max Bdub 0
  let C : ℝ := max 1 (B'' + Bmax * (A'' / Astar))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun π hπ s₀ hs₀ t ht ↦ ?_⟩
  rcases hs₀.1.eq_or_lt with rfl | hs₀_pos
  · simp
  · have hB_cont_1d : ContinuousOn (fun r ↦ B (r, π)) (Icc 0 s₀) := fun r hr ↦
      (hB_deriv π hπ r ⟨hr.1, hr.2.trans hs₀.2⟩).continuousAt.continuousWithinAt
    have hB_mvt : ∃ ξ ∈ Ioo 0 s₀,
        B' (ξ, π) = (B (s₀, π) - B (0, π)) / (s₀ - 0) :=
      exists_hasDerivAt_eq_slope (fun r ↦ B (r, π)) (fun r ↦ B' (r, π)) hs₀_pos hB_cont_1d
        fun r hr ↦ hB_deriv π hπ r ⟨hr.1.le, hr.2.le.trans hs₀.2⟩
    obtain ⟨ξB, hξB_mem, hξB_eq⟩ := hB_mvt
    have hB_diff : |B (s₀, π) - B (0, π)| ≤ B'' * s₀ := by
      have hsub : B (s₀, π) - B (0, π) = B' (ξB, π) * s₀ := by
        rw [hξB_eq]; field_simp [hs₀_pos.ne']; ring
      rw [hsub, abs_mul, abs_of_pos hs₀_pos]
      refine mul_le_mul_of_nonneg_right ?_ hs₀_pos.le
      exact (hBdub (ξB, π) ⟨⟨hξB_mem.1.le, hξB_mem.2.le.trans hs₀.2⟩, hπ⟩).trans
        (le_max_left _ _)
    let E : ℝ → ℝ := fun r ↦ Real.exp (-A (r, π) * t)
    let E' : ℝ → ℝ := fun r ↦ -t * A' (r, π) * Real.exp (-A (r, π) * t)
    have hE_deriv : ∀ r ∈ Icc 0 s₀, HasDerivAt E (E' r) r := fun r hr ↦ by
      have hA_d := hA_deriv π hπ r ⟨hr.1, hr.2.trans hs₀.2⟩
      have h_lin : HasDerivAt (fun s ↦ -A (s, π) * t) (-t * A' (r, π)) r :=
        ((hA_d.neg).mul_const t).congr_deriv (by ring)
      exact (h_lin.exp).congr_deriv (by dsimp only [E']; ring)
    have hE_cont : ContinuousOn E (Icc 0 s₀) := fun r hr ↦
      (hE_deriv r hr).continuousAt.continuousWithinAt
    obtain ⟨ξE, hξE_mem, hξE_eq⟩ := exists_hasDerivAt_eq_slope E E' hs₀_pos hE_cont
      fun r hr ↦ hE_deriv r (Ioo_subset_Icc_self hr)
    have hξE_K : (ξE, π) ∈ K := ⟨⟨hξE_mem.1.le, hξE_mem.2.le.trans hs₀.2⟩, hπ⟩
    have hE_diff : |E s₀ - E 0| ≤ (A'' / Astar) * s₀ := by
      have hsub : E s₀ - E 0 = E' ξE * s₀ := by
        rw [hξE_eq]; field_simp [hs₀_pos.ne']; ring
      rw [hsub, abs_mul, abs_of_pos hs₀_pos]
      refine mul_le_mul_of_nonneg_right ?_ hs₀_pos.le
      dsimp only [E']
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
      have hA'bd : |A' (ξE, π)| ≤ A'' := (hAdub (ξE, π) hξE_K).trans (le_max_left _ _)
      have hEbd : Real.exp (-A (ξE, π) * t) ≤ Real.exp (-Astar * t) := by
        rw [Real.exp_le_exp]
        nlinarith [hAstar_le (ξE, π) hξE_K]
      calc t * |A' (ξE, π)| * Real.exp (-A (ξE, π) * t)
        _ ≤ t * A'' * Real.exp (-Astar * t) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hA'bd ht) hEbd (Real.exp_pos _).le ?_
            exact mul_nonneg ht (le_max_right _ _)
        _ = A'' * (t * Real.exp (-Astar * t)) := by ring
        _ ≤ A'' * (1 / Astar) :=
            mul_le_mul_of_nonneg_left (t_mul_exp_neg_le_inv hAstar_pos ht) (le_max_right _ _)
        _ = A'' / Astar := by ring
    have hE_s₀_le : |E s₀| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hAs₀_pos : 0 < A (s₀, π) := hA_pos (s₀, π) ⟨hs₀, hπ⟩
      nlinarith
    have hB0_le : |B (0, π)| ≤ Bmax :=
      (hBstar (0, π) ⟨⟨le_rfl, hTmax.le⟩, hπ⟩).trans (le_max_left _ _)
    calc |B (s₀, π) * E s₀ - B (0, π) * E 0|
      _ = |(B (s₀, π) - B (0, π)) * E s₀ + B (0, π) * (E s₀ - E 0)| := by ring_nf
      _ ≤ |(B (s₀, π) - B (0, π)) * E s₀| + |B (0, π) * (E s₀ - E 0)| := abs_add_le _ _
      _ = |B (s₀, π) - B (0, π)| * |E s₀| + |B (0, π)| * |E s₀ - E 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ (B'' * s₀) * 1 + Bmax * ((A'' / Astar) * s₀) := by
          refine add_le_add (mul_le_mul hB_diff hE_s₀_le (abs_nonneg _) ?_)
            (mul_le_mul hB0_le hE_diff (abs_nonneg _) (le_max_right _ _))
          exact mul_nonneg (le_max_right _ _) hs₀_pos.le
      _ = (B'' + Bmax * (A'' / Astar)) * s₀ := by ring
      _ ≤ C * s₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀_pos.le

private def pE0 (π : Fin 4 → ℝ) : ℝ := π 0
private def pK1 (π : Fin 4 → ℝ) : ℝ := π 1
private def pKS (π : Fin 4 → ℝ) : ℝ := dissociationConst (π 1) (π 2)
private def pKM (π : Fin 4 → ℝ) : ℝ := michaelisConst (π 1) (π 2) (π 3)
private def pK (π : Fin 4 → ℝ) : ℝ := vanSlykeCullenConst (π 1) (π 3)

private lemma continuousOn_pKS {S : Set (Fin 4 → ℝ)} (hpos : ∀ π ∈ S, ∀ i, 0 < π i) :
    ContinuousOn pKS S := by
  refine ContinuousOn.div ((continuous_apply 2).continuousOn) ((continuous_apply 1).continuousOn)
    fun π hπ ↦ (hpos π hπ 1).ne'

private lemma continuousOn_pKM {S : Set (Fin 4 → ℝ)} (hpos : ∀ π ∈ S, ∀ i, 0 < π i) :
    ContinuousOn pKM S := by
  refine ContinuousOn.div
    (((continuous_apply 2).continuousOn).add ((continuous_apply 3).continuousOn))
    ((continuous_apply 1).continuousOn) fun π hπ ↦ (hpos π hπ 1).ne'

private lemma niceLinSol_div_s0_zero {k₁ KS KM e₀ s₀ t : ℝ} (hs₀ : s₀ ≠ 0) :
    mmNiceLinSol k₁ KS KM e₀ s₀ t 0 / s₀ =
      let d := Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀)
      ((KM - e₀ + d) / (2 * d)) * Real.exp (-((KM + e₀ - d) * k₁ * t / 2)) +
      ((-(KM - e₀) + d) / (2 * d)) * Real.exp (-((KM + e₀ + d) * k₁ * t / 2)) := by
  simp only [mmNiceLinSol, Matrix.cons_val_zero]
  field_simp [hs₀]

private lemma niceLinSol_div_s0_one {k₁ KS KM e₀ s₀ t : ℝ} (hs₀ : s₀ ≠ 0) :
    mmNiceLinSol k₁ KS KM e₀ s₀ t 1 / s₀ =
      let d := Real.sqrt ((KM - e₀) ^ 2 + 4 * KS * e₀)
      (e₀ / d) * Real.exp (-((KM + e₀ - d) * k₁ * t / 2)) +
      (-(e₀ / d)) * Real.exp (-((KM + e₀ + d) * k₁ * t / 2)) := by
  simp only [mmNiceLinSol, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [hs₀]

private lemma upper_modes_error_bound {M : Set (Fin 4 → ℝ)} (hM_ne : M.Nonempty)
    (hM_comp : IsCompact M) (hM_pos : ∀ π ∈ M, ∀ i, 0 < π i)
    {Kstar : ℝ} (hKstar_pos : 0 < Kstar) (hKstar_le : ∀ π ∈ M, Kstar ≤ pK π) :
    ∃ C > (0 : ℝ), ∀ π ∈ M, ∀ s₀ ∈ Icc 0 (Kstar / 2), ∀ t ≥ (0 : ℝ),
      let KS := pKS π
      let KM := pKM π
      let e₀ := pE0 π
      let k₁ := pK1 π
      |(mmNiceLinSol k₁ (KS + s₀) KM e₀ s₀ t 0 - mmNiceLinSol k₁ KS KM e₀ s₀ t 0) / s₀| ≤
          C * s₀ ∧
      |(mmNiceLinSol k₁ (KS + s₀) KM e₀ s₀ t 1 - mmNiceLinSol k₁ KS KM e₀ s₀ t 1) / s₀| ≤
          C * s₀ := by
  let Tmax := Kstar / 2
  have hTmax : 0 < Tmax := half_pos hKstar_pos
  let disc : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (pKM p.2 - pE0 p.2) ^ 2 + 4 * (pKS p.2 + p.1) * pE0 p.2
  let d : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ Real.sqrt (disc p)
  let d' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (2 * pE0 p.2) / d p
  have hdisc_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < disc p := fun p hp ↦ by
    have hKS : 0 < pKS p.2 := dissociationConst_pos (hM_pos p.2 hp.2 1) (hM_pos p.2 hp.2 2)
    have he₀ : 0 < pE0 p.2 := hM_pos p.2 hp.2 0
    have hr : 0 ≤ p.1 := hp.1.1
    dsimp only [disc]; positivity
  have hd_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < d p := fun p hp ↦ Real.sqrt_pos.mpr (hdisc_pos p hp)
  have hKS_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pKS p.2) (Icc 0 Tmax ×ˢ M) :=
    (continuousOn_pKS hM_pos).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hKM_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pKM p.2) (Icc 0 Tmax ×ˢ M) :=
    (continuousOn_pKM hM_pos).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have he0_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pE0 p.2) (Icc 0 Tmax ×ˢ M) :=
    ((continuous_apply 0).comp continuous_snd).continuousOn
  have hk1_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pK1 p.2) (Icc 0 Tmax ×ˢ M) :=
    ((continuous_apply 1).comp continuous_snd).continuousOn
  have hdisc_c : ContinuousOn disc (Icc 0 Tmax ×ˢ M) :=
    ((hKM_c.sub he0_c).pow 2).add
      ((continuousOn_const.mul (hKS_c.add continuous_fst.continuousOn)).mul he0_c)
  have hd_c : ContinuousOn d (Icc 0 Tmax ×ˢ M) := hdisc_c.sqrt
  have hd'_c : ContinuousOn d' (Icc 0 Tmax ×ˢ M) :=
    (continuousOn_const.mul he0_c).div hd_c fun p hp ↦ (hd_pos p hp).ne'
  have hd_deriv : ∀ π ∈ M, ∀ σ ∈ Icc 0 Tmax,
      HasDerivAt (fun r ↦ d (r, π)) (d' (σ, π)) σ := fun π hπ σ hσ ↦ by
    have hdisc_d : HasDerivAt (fun r ↦ disc (r, π)) (4 * pE0 π) σ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (pKM π - pE0 π) ^ 2 + 4 * (pKS π + r) * pE0 π)
          (4 * pE0 π) σ := by
        simpa using ((((hasDerivAt_id' σ).const_add (pKS π)).const_mul 4).mul_const (pE0 π))
          |>.const_add ((pKM π - pE0 π) ^ 2)
      exact h1.congr_deriv (by ring)
    have hne : disc (σ, π) ≠ 0 := (hdisc_pos (σ, π) ⟨hσ, hπ⟩).ne'
    exact ((Real.hasDerivAt_sqrt hne).comp σ hdisc_d).congr_deriv
      (by dsimp only [d', d]; field_simp [(hd_pos (σ, π) ⟨hσ, hπ⟩).ne']; ring)
  let A1 : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * (pKM p.2 + pE0 p.2 - d p) / 2
  let A1' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ -(pK1 p.2 * d' p / 2)
  let A2 : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * (pKM p.2 + pE0 p.2 + d p) / 2
  let A2' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * d' p / 2
  let B1s : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (pKM p.2 - pE0 p.2 + d p) / (2 * d p)
  let B1s' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ -(pKM p.2 - pE0 p.2) * d' p / (2 * d p ^ 2)
  let B2s : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (-(pKM p.2 - pE0 p.2) + d p) / (2 * d p)
  let B2s' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (pKM p.2 - pE0 p.2) * d' p / (2 * d p ^ 2)
  let B1c : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pE0 p.2 / d p
  let B1c' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ -(pE0 p.2 * d' p / d p ^ 2)
  let B2c : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ -(pE0 p.2 / d p)
  let B2c' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pE0 p.2 * d' p / d p ^ 2
  have hA1_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < A1 p := fun p hp ↦ by
    have hk1 : 0 < pK1 p.2 := hM_pos p.2 hp.2 1
    have he0 : 0 < pE0 p.2 := hM_pos p.2 hp.2 0
    have hKM : 0 < pKM p.2 :=
      michaelisConst_pos hk1 (hM_pos p.2 hp.2 2) (hM_pos p.2 hp.2 3)
    have hK_eq : pKM p.2 - pKS p.2 = pK p.2 := (vanSlykeCullenConst_eq_sub _ _ _).symm
    have hsub : p.1 < pK p.2 := by
      have h1 : p.1 ≤ Kstar / 2 := hp.1.2
      have h2 : Kstar ≤ pK p.2 := hKstar_le p.2 hp.2
      linarith
    have hsq_lt : disc p < (pKM p.2 + pE0 p.2) ^ 2 := by
      dsimp only [disc]
      have h_id : (pKM p.2 + pE0 p.2) ^ 2 - ((pKM p.2 - pE0 p.2) ^ 2 +
          4 * (pKS p.2 + p.1) * pE0 p.2) = 4 * (pK p.2 - p.1) * pE0 p.2 := by
        rw [← hK_eq]; ring
      nlinarith
    have hsqrt_lt : d p < pKM p.2 + pE0 p.2 := by
      calc d p < Real.sqrt ((pKM p.2 + pE0 p.2) ^ 2) :=
            Real.sqrt_lt_sqrt (hdisc_pos p hp).le hsq_lt
        _ = pKM p.2 + pE0 p.2 := Real.sqrt_sq (by positivity)
    dsimp only [A1]
    exact div_pos (mul_pos hk1 (sub_pos.mpr hsqrt_lt)) two_pos
  have hA2_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < A2 p := fun p hp ↦ by
    have hk1 : 0 < pK1 p.2 := hM_pos p.2 hp.2 1
    have he0 : 0 < pE0 p.2 := hM_pos p.2 hp.2 0
    have hKM : 0 < pKM p.2 :=
      michaelisConst_pos hk1 (hM_pos p.2 hp.2 2) (hM_pos p.2 hp.2 3)
    have hd0 := hd_pos p hp
    dsimp only [A2]; positivity
  obtain ⟨C1s, hC1s_pos, hC1s⟩ := uniform_exp_mode_lip_of_compact (A := A1) (A' := A1')
    (B := B1s) (B' := B1s') hM_ne hM_comp hTmax
    ((hk1_c.mul ((hKM_c.add he0_c).sub hd_c)).div_const 2)
    ((hk1_c.mul hd'_c).div_const 2 |>.neg)
    (((hKM_c.sub he0_c).add hd_c).div (continuousOn_const.mul hd_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hd_pos p hp).ne')
    ((((hKM_c.sub he0_c).neg.mul hd'_c)).div (continuousOn_const.mul (hd_c.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hd_pos p hp).ne'))
    hA1_pos
    (fun π hπ σ hσ ↦ ((((hasDerivAt_const σ (pKM π + pE0 π)).sub
      (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hd_s := hd_deriv π hπ σ hσ
      have hdiv := (((hasDerivAt_const σ (pKM π - pE0 π)).add hd_s).div
        (hd_s.const_mul 2) (mul_ne_zero two_ne_zero hd0))
      refine hdiv.congr_deriv ?_
      dsimp only [B1s']; simp only [Pi.add_apply]; field_simp [hd0]; ring)
  obtain ⟨C2s, hC2s_pos, hC2s⟩ := uniform_exp_mode_lip_of_compact (A := A2) (A' := A2')
    (B := B2s) (B' := B2s') hM_ne hM_comp hTmax
    ((hk1_c.mul ((hKM_c.add he0_c).add hd_c)).div_const 2)
    ((hk1_c.mul hd'_c).div_const 2)
    ((((hKM_c.sub he0_c).neg.add hd_c)).div (continuousOn_const.mul hd_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hd_pos p hp).ne')
    (((hKM_c.sub he0_c).mul hd'_c).div (continuousOn_const.mul (hd_c.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hd_pos p hp).ne'))
    hA2_pos
    (fun π hπ σ hσ ↦ ((((hasDerivAt_const σ (pKM π + pE0 π)).add
      (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hd_s := hd_deriv π hπ σ hσ
      have hdiv := (((hasDerivAt_const σ (-(pKM π - pE0 π))).add hd_s).div
        (hd_s.const_mul 2) (mul_ne_zero two_ne_zero hd0))
      refine hdiv.congr_deriv ?_
      dsimp only [B2s']; simp only [Pi.add_apply]; field_simp [hd0]; ring)
  obtain ⟨C1c, hC1c_pos, hC1c⟩ := uniform_exp_mode_lip_of_compact (A := A1) (A' := A1')
    (B := B1c) (B' := B1c') hM_ne hM_comp hTmax
    ((hk1_c.mul ((hKM_c.add he0_c).sub hd_c)).div_const 2)
    ((hk1_c.mul hd'_c).div_const 2 |>.neg)
    (he0_c.div hd_c fun p hp ↦ (hd_pos p hp).ne')
    ((he0_c.mul hd'_c).div (hd_c.pow 2) (fun p hp ↦ pow_ne_zero 2 (hd_pos p hp).ne') |>.neg)
    hA1_pos
    (fun π hπ σ hσ ↦ ((((hasDerivAt_const σ (pKM π + pE0 π)).sub
      (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hdiv := (hasDerivAt_const σ (pE0 π)).div (hd_deriv π hπ σ hσ) hd0
      refine hdiv.congr_deriv ?_
      dsimp only [B1c']; field_simp [hd0]; ring)
  obtain ⟨C2c, hC2c_pos, hC2c⟩ := uniform_exp_mode_lip_of_compact (A := A2) (A' := A2')
    (B := B2c) (B' := B2c') hM_ne hM_comp hTmax
    ((hk1_c.mul ((hKM_c.add he0_c).add hd_c)).div_const 2)
    ((hk1_c.mul hd'_c).div_const 2)
    ((he0_c.div hd_c fun p hp ↦ (hd_pos p hp).ne').neg)
    ((he0_c.mul hd'_c).div (hd_c.pow 2) fun p hp ↦ pow_ne_zero 2 (hd_pos p hp).ne')
    hA2_pos
    (fun π hπ σ hσ ↦ ((((hasDerivAt_const σ (pKM π + pE0 π)).add
      (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hdiv := ((hasDerivAt_const σ (pE0 π)).div (hd_deriv π hπ σ hσ) hd0).neg
      refine hdiv.congr_deriv ?_
      dsimp only [B2c']; field_simp [hd0]; ring)
  refine ⟨max (C1s + C2s) (C1c + C2c), lt_of_lt_of_le (add_pos hC1s_pos hC2s_pos) (le_max_left _ _),
    fun π hπ s₀ hs₀ t ht ↦ ?_⟩
  rcases hs₀.1.eq_or_lt with rfl | hs₀_pos
  · simp
  · have hm1s := hC1s π hπ s₀ hs₀ t ht
    have hm2s := hC2s π hπ s₀ hs₀ t ht
    have hm1c := hC1c π hπ s₀ hs₀ t ht
    have hm2c := hC2c π hπ s₀ hs₀ t ht
    constructor
    · have h_id0 :
          (mmNiceLinSol (pK1 π) (pKS π + s₀) (pKM π) (pE0 π) s₀ t 0 -
              mmNiceLinSol (pK1 π) (pKS π) (pKM π) (pE0 π) s₀ t 0) / s₀ =
            (B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1s (0, π) * Real.exp (-A1 (0, π) * t) +
              B2s (0, π) * Real.exp (-A2 (0, π) * t)) := by
        rw [sub_div, niceLinSol_div_s0_zero hs₀_pos.ne', niceLinSol_div_s0_zero hs₀_pos.ne']
        dsimp only [B1s, B2s, A1, A2, d, disc]
        simp only [add_zero]
        have he1s : -((pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) / 2) * t := by ring
        have he2s : -((pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) / 2) * t := by ring
        have he10 : -((pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he20 : -((pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        rw [he1s, he2s, he10, he20]
      rw [h_id0]
      calc |(B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1s (0, π) * Real.exp (-A1 (0, π) * t) +
              B2s (0, π) * Real.exp (-A2 (0, π) * t))|
        _ = |(B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1s (0, π) * Real.exp (-A1 (0, π) * t)) +
              (B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2s (0, π) * Real.exp (-A2 (0, π) * t))| := by ring_nf
        _ ≤ |B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1s (0, π) * Real.exp (-A1 (0, π) * t)| +
              |B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2s (0, π) * Real.exp (-A2 (0, π) * t)| := abs_add_le _ _
        _ ≤ C1s * s₀ + C2s * s₀ := add_le_add hm1s hm2s
        _ = (C1s + C2s) * s₀ := by ring
        _ ≤ max (C1s + C2s) (C1c + C2c) * s₀ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hs₀_pos.le
    · have h_id1 :
          (mmNiceLinSol (pK1 π) (pKS π + s₀) (pKM π) (pE0 π) s₀ t 1 -
              mmNiceLinSol (pK1 π) (pKS π) (pKM π) (pE0 π) s₀ t 1) / s₀ =
            (B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1c (0, π) * Real.exp (-A1 (0, π) * t) +
              B2c (0, π) * Real.exp (-A2 (0, π) * t)) := by
        rw [sub_div, niceLinSol_div_s0_one hs₀_pos.ne', niceLinSol_div_s0_one hs₀_pos.ne']
        dsimp only [B1c, B2c, A1, A2, d, disc]
        simp only [add_zero]
        have he1s : -((pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) / 2) * t := by ring
        have he2s : -((pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * (pKS π + s₀) * pE0 π)) / 2) * t := by ring
        have he10 : -((pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he20 : -((pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        rw [he1s, he2s, he10, he20]
      rw [h_id1]
      calc |(B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1c (0, π) * Real.exp (-A1 (0, π) * t) +
              B2c (0, π) * Real.exp (-A2 (0, π) * t))|
        _ = |(B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1c (0, π) * Real.exp (-A1 (0, π) * t)) +
              (B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2c (0, π) * Real.exp (-A2 (0, π) * t))| := by ring_nf
        _ ≤ |B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1c (0, π) * Real.exp (-A1 (0, π) * t)| +
              |B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2c (0, π) * Real.exp (-A2 (0, π) * t)| := abs_add_le _ _
        _ ≤ C1c * s₀ + C2c * s₀ := add_le_add hm1c hm2c
        _ = (C1c + C2c) * s₀ := by ring
        _ ≤ max (C1s + C2s) (C1c + C2c) * s₀ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀_pos.le

private lemma lower_modes_error_bound {M : Set (Fin 4 → ℝ)} (hM_ne : M.Nonempty)
    (hM_comp : IsCompact M) (hM_pos : ∀ π ∈ M, ∀ i, 0 < π i)
    {Kstar : ℝ} (hKstar_pos : 0 < Kstar) :
    ∃ C > (0 : ℝ), ∀ π ∈ M, ∀ s₀ ∈ Icc 0 (Kstar / 2), ∀ t ≥ (0 : ℝ),
      let KS := pKS π
      let KM := pKM π
      let e₀ := pE0 π
      let k₁ := pK1 π
      |(mmNiceLinSol k₁ KS (KM + s₀) e₀ s₀ t 0 - mmNiceLinSol k₁ KS KM e₀ s₀ t 0) / s₀| ≤
          C * s₀ ∧
      |(mmNiceLinSol k₁ KS (KM + s₀) e₀ s₀ t 1 - mmNiceLinSol k₁ KS KM e₀ s₀ t 1) / s₀| ≤
          C * s₀ := by
  let Tmax := Kstar / 2
  have hTmax : 0 < Tmax := half_pos hKstar_pos
  let disc : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (pKM p.2 + p.1 - pE0 p.2) ^ 2 + 4 * pKS p.2 * pE0 p.2
  let d : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ Real.sqrt (disc p)
  let d' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (pKM p.2 + p.1 - pE0 p.2) / d p
  have hdisc_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < disc p := fun p hp ↦ by
    have hKS : 0 < pKS p.2 := dissociationConst_pos (hM_pos p.2 hp.2 1) (hM_pos p.2 hp.2 2)
    have he₀ : 0 < pE0 p.2 := hM_pos p.2 hp.2 0
    dsimp only [disc]; positivity
  have hd_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < d p := fun p hp ↦ Real.sqrt_pos.mpr (hdisc_pos p hp)
  have hKS_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pKS p.2) (Icc 0 Tmax ×ˢ M) :=
    (continuousOn_pKS hM_pos).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hKM_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pKM p.2) (Icc 0 Tmax ×ˢ M) :=
    (continuousOn_pKM hM_pos).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have he0_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pE0 p.2) (Icc 0 Tmax ×ˢ M) :=
    ((continuous_apply 0).comp continuous_snd).continuousOn
  have hk1_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pK1 p.2) (Icc 0 Tmax ×ˢ M) :=
    ((continuous_apply 1).comp continuous_snd).continuousOn
  have hdiff_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pKM p.2 + p.1 - pE0 p.2)
      (Icc 0 Tmax ×ˢ M) := (hKM_c.add continuous_fst.continuousOn).sub he0_c
  have hsum_c : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) ↦ pKM p.2 + p.1 + pE0 p.2)
      (Icc 0 Tmax ×ˢ M) := (hKM_c.add continuous_fst.continuousOn).add he0_c
  have hdisc_c : ContinuousOn disc (Icc 0 Tmax ×ˢ M) :=
    (hdiff_c.pow 2).add ((continuousOn_const.mul hKS_c).mul he0_c)
  have hd_c : ContinuousOn d (Icc 0 Tmax ×ˢ M) := hdisc_c.sqrt
  have hd'_c : ContinuousOn d' (Icc 0 Tmax ×ˢ M) :=
    hdiff_c.div hd_c fun p hp ↦ (hd_pos p hp).ne'
  have hd_deriv : ∀ π ∈ M, ∀ σ ∈ Icc 0 Tmax,
      HasDerivAt (fun r ↦ d (r, π)) (d' (σ, π)) σ := fun π hπ σ hσ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ pKM π + r - pE0 π) 1 σ := by
      simpa using ((hasDerivAt_id' σ).const_add (pKM π)).sub_const (pE0 π)
    have hsq : HasDerivAt (fun r : ℝ ↦ (pKM π + r - pE0 π) ^ 2)
        (2 * (pKM π + σ - pE0 π)) σ :=
      (hlin.pow 2).congr_deriv (by ring)
    have hdisc_d : HasDerivAt (fun r ↦ disc (r, π)) (2 * (pKM π + σ - pE0 π)) σ :=
      (hsq.add (hasDerivAt_const σ (4 * pKS π * pE0 π))).congr_deriv (by ring)
    have hne : disc (σ, π) ≠ 0 := (hdisc_pos (σ, π) ⟨hσ, hπ⟩).ne'
    exact ((Real.hasDerivAt_sqrt hne).comp σ hdisc_d).congr_deriv
      (by dsimp only [d', d]; field_simp [(hd_pos (σ, π) ⟨hσ, hπ⟩).ne'])
  let A1 : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * (pKM p.2 + p.1 + pE0 p.2 - d p) / 2
  let A1' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * (1 - d' p) / 2
  let A2 : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * (pKM p.2 + p.1 + pE0 p.2 + d p) / 2
  let A2' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pK1 p.2 * (1 + d' p) / 2
  let B1s : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (pKM p.2 + p.1 - pE0 p.2 + d p) / (2 * d p)
  let B1s' : ℝ × (Fin 4 → ℝ) → ℝ :=
    fun p ↦ (d p - (pKM p.2 + p.1 - pE0 p.2) * d' p) / (2 * d p ^ 2)
  let B2s : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ (-(pKM p.2 + p.1 - pE0 p.2) + d p) / (2 * d p)
  let B2s' : ℝ × (Fin 4 → ℝ) → ℝ :=
    fun p ↦ (-d p + (pKM p.2 + p.1 - pE0 p.2) * d' p) / (2 * d p ^ 2)
  let B1c : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pE0 p.2 / d p
  let B1c' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ -(pE0 p.2 * d' p / d p ^ 2)
  let B2c : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ -(pE0 p.2 / d p)
  let B2c' : ℝ × (Fin 4 → ℝ) → ℝ := fun p ↦ pE0 p.2 * d' p / d p ^ 2
  have hA1_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < A1 p := fun p hp ↦ by
    have hk1 : 0 < pK1 p.2 := hM_pos p.2 hp.2 1
    have he0 : 0 < pE0 p.2 := hM_pos p.2 hp.2 0
    have hK_eq : pKM p.2 - pKS p.2 = pK p.2 := (vanSlykeCullenConst_eq_sub _ _ _).symm
    have hK_pos : 0 < pK p.2 := vanSlykeCullenConst_pos hk1 (hM_pos p.2 hp.2 3)
    have hsq_lt : disc p < (pKM p.2 + p.1 + pE0 p.2) ^ 2 := by
      dsimp only [disc]
      have h_id : (pKM p.2 + p.1 + pE0 p.2) ^ 2 - ((pKM p.2 + p.1 - pE0 p.2) ^ 2 +
          4 * pKS p.2 * pE0 p.2) = 4 * (pK p.2 + p.1) * pE0 p.2 := by
        rw [← hK_eq]; ring
      nlinarith [hp.1.1]
    have hsqrt_lt : d p < pKM p.2 + p.1 + pE0 p.2 := by
      calc d p < Real.sqrt ((pKM p.2 + p.1 + pE0 p.2) ^ 2) :=
            Real.sqrt_lt_sqrt (hdisc_pos p hp).le hsq_lt
        _ = pKM p.2 + p.1 + pE0 p.2 := Real.sqrt_sq (by
            have hKM : 0 < pKM p.2 :=
              michaelisConst_pos hk1 (hM_pos p.2 hp.2 2) (hM_pos p.2 hp.2 3)
            linarith [hp.1.1])
    dsimp only [A1]
    exact div_pos (mul_pos hk1 (sub_pos.mpr hsqrt_lt)) two_pos
  have hA2_pos : ∀ p ∈ Icc 0 Tmax ×ˢ M, 0 < A2 p := fun p hp ↦ by
    have hk1 : 0 < pK1 p.2 := hM_pos p.2 hp.2 1
    have he0 : 0 < pE0 p.2 := hM_pos p.2 hp.2 0
    have hKM : 0 < pKM p.2 :=
      michaelisConst_pos hk1 (hM_pos p.2 hp.2 2) (hM_pos p.2 hp.2 3)
    have hd0 := hd_pos p hp
    have hr : 0 ≤ p.1 := hp.1.1
    dsimp only [A2]; positivity
  obtain ⟨C1s, hC1s_pos, hC1s⟩ := uniform_exp_mode_lip_of_compact (A := A1) (A' := A1')
    (B := B1s) (B' := B1s') hM_ne hM_comp hTmax
    ((hk1_c.mul (hsum_c.sub hd_c)).div_const 2)
    ((hk1_c.mul (continuousOn_const.sub hd'_c)).div_const 2)
    ((hdiff_c.add hd_c).div (continuousOn_const.mul hd_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hd_pos p hp).ne')
    ((hd_c.sub (hdiff_c.mul hd'_c)).div (continuousOn_const.mul (hd_c.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hd_pos p hp).ne'))
    hA1_pos
    (fun π hπ σ hσ ↦ by
      have h_id : HasDerivAt (fun r : ℝ ↦ pKM π + r + pE0 π) 1 σ := by
        simpa using ((hasDerivAt_id' σ).const_add (pKM π)).add_const (pE0 π)
      exact (((h_id.sub (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv
        (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hd_s := hd_deriv π hπ σ hσ
      have h_id : HasDerivAt (fun r : ℝ ↦ pKM π + r - pE0 π) 1 σ := by
        simpa using ((hasDerivAt_id' σ).const_add (pKM π)).sub_const (pE0 π)
      have hdiv := (h_id.add hd_s).div (hd_s.const_mul 2) (mul_ne_zero two_ne_zero hd0)
      refine hdiv.congr_deriv ?_
      dsimp only [B1s']; simp only [Pi.add_apply]; field_simp [hd0]; ring)
  obtain ⟨C2s, hC2s_pos, hC2s⟩ := uniform_exp_mode_lip_of_compact (A := A2) (A' := A2')
    (B := B2s) (B' := B2s') hM_ne hM_comp hTmax
    ((hk1_c.mul (hsum_c.add hd_c)).div_const 2)
    ((hk1_c.mul (continuousOn_const.add hd'_c)).div_const 2)
    ((hdiff_c.neg.add hd_c).div (continuousOn_const.mul hd_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hd_pos p hp).ne')
    ((hd_c.neg.add (hdiff_c.mul hd'_c)).div (continuousOn_const.mul (hd_c.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hd_pos p hp).ne'))
    hA2_pos
    (fun π hπ σ hσ ↦ by
      have h_id : HasDerivAt (fun r : ℝ ↦ pKM π + r + pE0 π) 1 σ := by
        simpa using ((hasDerivAt_id' σ).const_add (pKM π)).add_const (pE0 π)
      exact (((h_id.add (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv
        (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hd_s := hd_deriv π hπ σ hσ
      have h_id : HasDerivAt (fun r : ℝ ↦ -(pKM π + r - pE0 π)) (-1) σ := by
        have h1 : HasDerivAt (fun r : ℝ ↦ pKM π + r - pE0 π) 1 σ := by
          simpa using ((hasDerivAt_id' σ).const_add (pKM π)).sub_const (pE0 π)
        exact h1.neg
      have hdiv := (h_id.add hd_s).div (hd_s.const_mul 2) (mul_ne_zero two_ne_zero hd0)
      refine hdiv.congr_deriv ?_
      dsimp only [B2s']; simp only [Pi.add_apply]; field_simp [hd0]; ring)
  obtain ⟨C1c, hC1c_pos, hC1c⟩ := uniform_exp_mode_lip_of_compact (A := A1) (A' := A1')
    (B := B1c) (B' := B1c') hM_ne hM_comp hTmax
    ((hk1_c.mul (hsum_c.sub hd_c)).div_const 2)
    ((hk1_c.mul (continuousOn_const.sub hd'_c)).div_const 2)
    (he0_c.div hd_c fun p hp ↦ (hd_pos p hp).ne')
    ((he0_c.mul hd'_c).div (hd_c.pow 2) (fun p hp ↦ pow_ne_zero 2 (hd_pos p hp).ne') |>.neg)
    hA1_pos
    (fun π hπ σ hσ ↦ by
      have h_id : HasDerivAt (fun r : ℝ ↦ pKM π + r + pE0 π) 1 σ := by
        simpa using ((hasDerivAt_id' σ).const_add (pKM π)).add_const (pE0 π)
      exact (((h_id.sub (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv
        (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hdiv := (hasDerivAt_const σ (pE0 π)).div (hd_deriv π hπ σ hσ) hd0
      refine hdiv.congr_deriv ?_
      dsimp only [B1c']; field_simp [hd0]; ring)
  obtain ⟨C2c, hC2c_pos, hC2c⟩ := uniform_exp_mode_lip_of_compact (A := A2) (A' := A2')
    (B := B2c) (B' := B2c') hM_ne hM_comp hTmax
    ((hk1_c.mul (hsum_c.add hd_c)).div_const 2)
    ((hk1_c.mul (continuousOn_const.add hd'_c)).div_const 2)
    ((he0_c.div hd_c fun p hp ↦ (hd_pos p hp).ne').neg)
    ((he0_c.mul hd'_c).div (hd_c.pow 2) fun p hp ↦ pow_ne_zero 2 (hd_pos p hp).ne')
    hA2_pos
    (fun π hπ σ hσ ↦ by
      have h_id : HasDerivAt (fun r : ℝ ↦ pKM π + r + pE0 π) 1 σ := by
        simpa using ((hasDerivAt_id' σ).const_add (pKM π)).add_const (pE0 π)
      exact (((h_id.add (hd_deriv π hπ σ hσ)).const_mul (pK1 π)).div_const 2).congr_deriv
        (by ring))
    (fun π hπ σ hσ ↦ by
      have hd0 := (hd_pos (σ, π) ⟨hσ, hπ⟩).ne'
      have hdiv := ((hasDerivAt_const σ (pE0 π)).div (hd_deriv π hπ σ hσ) hd0).neg
      refine hdiv.congr_deriv ?_
      dsimp only [B2c']; field_simp [hd0]; ring)
  refine ⟨max (C1s + C2s) (C1c + C2c), lt_of_lt_of_le (add_pos hC1s_pos hC2s_pos) (le_max_left _ _),
    fun π hπ s₀ hs₀ t ht ↦ ?_⟩
  rcases hs₀.1.eq_or_lt with rfl | hs₀_pos
  · simp
  · have hm1s := hC1s π hπ s₀ hs₀ t ht
    have hm2s := hC2s π hπ s₀ hs₀ t ht
    have hm1c := hC1c π hπ s₀ hs₀ t ht
    have hm2c := hC2c π hπ s₀ hs₀ t ht
    constructor
    · have h_id0 :
          (mmNiceLinSol (pK1 π) (pKS π) (pKM π + s₀) (pE0 π) s₀ t 0 -
              mmNiceLinSol (pK1 π) (pKS π) (pKM π) (pE0 π) s₀ t 0) / s₀ =
            (B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1s (0, π) * Real.exp (-A1 (0, π) * t) +
              B2s (0, π) * Real.exp (-A2 (0, π) * t)) := by
        rw [sub_div, niceLinSol_div_s0_zero hs₀_pos.ne', niceLinSol_div_s0_zero hs₀_pos.ne']
        dsimp only [B1s, B2s, A1, A2, d, disc]
        simp only [add_zero]
        have he1s : -((pKM π + s₀ + pE0 π - √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + s₀ + pE0 π - √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he2s : -((pKM π + s₀ + pE0 π + √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + s₀ + pE0 π + √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he10 : -((pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he20 : -((pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        rw [he1s, he2s, he10, he20]
      rw [h_id0]
      calc |(B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1s (0, π) * Real.exp (-A1 (0, π) * t) +
              B2s (0, π) * Real.exp (-A2 (0, π) * t))|
        _ = |(B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1s (0, π) * Real.exp (-A1 (0, π) * t)) +
              (B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2s (0, π) * Real.exp (-A2 (0, π) * t))| := by ring_nf
        _ ≤ |B1s (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1s (0, π) * Real.exp (-A1 (0, π) * t)| +
              |B2s (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2s (0, π) * Real.exp (-A2 (0, π) * t)| := abs_add_le _ _
        _ ≤ C1s * s₀ + C2s * s₀ := add_le_add hm1s hm2s
        _ = (C1s + C2s) * s₀ := by ring
        _ ≤ max (C1s + C2s) (C1c + C2c) * s₀ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hs₀_pos.le
    · have h_id1 :
          (mmNiceLinSol (pK1 π) (pKS π) (pKM π + s₀) (pE0 π) s₀ t 1 -
              mmNiceLinSol (pK1 π) (pKS π) (pKM π) (pE0 π) s₀ t 1) / s₀ =
            (B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1c (0, π) * Real.exp (-A1 (0, π) * t) +
              B2c (0, π) * Real.exp (-A2 (0, π) * t)) := by
        rw [sub_div, niceLinSol_div_s0_one hs₀_pos.ne', niceLinSol_div_s0_one hs₀_pos.ne']
        dsimp only [B1c, B2c, A1, A2, d, disc]
        simp only [add_zero]
        have he1s : -((pKM π + s₀ + pE0 π - √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + s₀ + pE0 π - √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he2s : -((pKM π + s₀ + pE0 π + √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + s₀ + pE0 π + √((pKM π + s₀ - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he10 : -((pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π - √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        have he20 : -((pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) * pK1 π * t / 2) =
            -(pK1 π * (pKM π + pE0 π + √((pKM π - pE0 π) ^ 2 +
              4 * pKS π * pE0 π)) / 2) * t := by ring
        rw [he1s, he2s, he10, he20]
      rw [h_id1]
      calc |(B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) +
              B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t)) -
            (B1c (0, π) * Real.exp (-A1 (0, π) * t) +
              B2c (0, π) * Real.exp (-A2 (0, π) * t))|
        _ = |(B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1c (0, π) * Real.exp (-A1 (0, π) * t)) +
              (B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2c (0, π) * Real.exp (-A2 (0, π) * t))| := by ring_nf
        _ ≤ |B1c (s₀, π) * Real.exp (-A1 (s₀, π) * t) -
                B1c (0, π) * Real.exp (-A1 (0, π) * t)| +
              |B2c (s₀, π) * Real.exp (-A2 (s₀, π) * t) -
                B2c (0, π) * Real.exp (-A2 (0, π) * t)| := abs_add_le _ _
        _ ≤ C1c * s₀ + C2c * s₀ := add_le_add hm1c hm2c
        _ = (C1c + C2c) * s₀ := by ring
        _ ≤ max (C1s + C2s) (C1c + C2c) * s₀ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀_pos.le

/-- **Proposition 2(e)**: for any nonempty compact subset `M ⊆ ℝ⁴_{>0}`
(`π = (e₀, k₁, k_{-1}, k₂)`), with `K^* := min { k₂ / k₁ | π ∈ M }`, there exists `C > 0`
depending only on `M` such that for all `π ∈ M`, all `0 < s₀ ≤ K^* / 2`, and all `t ≥ 0`,
`|(s(t) - s^*(t)) / s₀| ≤ C * s₀` and `|(c(t) - c^*(t)) / s₀| ≤ C * s₀`. -/
theorem prop2e_uniform_quadratic_error {M : Set (Fin 4 → ℝ)}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M) (hM_pos : ∀ π ∈ M, ∀ i : Fin 4, 0 < π i) :
    let Kstar : ℝ := sInf ((fun π : Fin 4 → ℝ ↦ vanSlykeCullenConst (π 1) (π 3)) '' M)
    0 < Kstar ∧
      ∃ C > (0 : ℝ), ∀ (π : Fin 4 → ℝ) (hπ : π ∈ M) (s₀ : ℝ) (hs₀ : 0 < s₀),
        s₀ ≤ Kstar / 2 → ∀ t ≥ (0 : ℝ),
          let e₀ := π 0; let k₁ := π 1; let km₁ := π 2; let k₂ := π 3
          let x₀ : Fin 2 → ℝ := ![s₀, 0]
          let sol := mmIrrevSol k₁ km₁ k₂ e₀ s₀ (hM_pos π hπ 1).le (hM_pos π hπ 2).le
            (hM_pos π hπ 3).le (hM_pos π hπ 0).le x₀
            (init_mem_mmDomain (hM_pos π hπ 0).le hs₀.le)
          let lin := mmNiceLinSol k₁ (dissociationConst k₁ km₁)
            (michaelisConst k₁ km₁ k₂) e₀ s₀
          |(sol t 0 - lin t 0) / s₀| ≤ C * s₀ ∧ |(sol t 1 - lin t 1) / s₀| ≤ C * s₀ := by
  intro Kstar
  have hK_cont : ContinuousOn (fun π : Fin 4 → ℝ ↦ vanSlykeCullenConst (π 1) (π 3)) M := by
    refine ((continuous_apply 3).continuousOn).div ((continuous_apply 1).continuousOn)
      fun π hπ ↦ (hM_pos π hπ 1).ne'
  obtain ⟨πmin, hπmin_mem, hπmin⟩ := hM_comp.exists_isMinOn hM_ne hK_cont
  have hKstar_eq : Kstar = vanSlykeCullenConst (πmin 1) (πmin 3) := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (hM_comp.image_of_continuousOn hK_cont).bddBelow
        ⟨πmin, hπmin_mem, rfl⟩
    · refine le_csInf (hM_ne.image _) ?_
      rintro _ ⟨π, hπ, rfl⟩
      exact hπmin hπ
  have hKstar_pos : 0 < Kstar := by
    rw [hKstar_eq]
    exact vanSlykeCullenConst_pos (hM_pos πmin hπmin_mem 1) (hM_pos πmin hπmin_mem 3)
  have hKstar_le : ∀ π ∈ M, Kstar ≤ pK π := fun π hπ ↦ by
    rw [hKstar_eq]
    exact hπmin hπ
  obtain ⟨Cup, hCup_pos, hCup⟩ := upper_modes_error_bound hM_ne hM_comp hM_pos hKstar_pos
    hKstar_le
  obtain ⟨Clow, hClow_pos, hClow⟩ := lower_modes_error_bound hM_ne hM_comp hM_pos hKstar_pos
  refine ⟨hKstar_pos, Cup + Clow, add_pos hCup_pos hClow_pos, fun π hπ s₀ hs₀ hs₀_le t ht ↦ ?_⟩
  have he₀ : 0 < π 0 := hM_pos π hπ 0
  have hk₁ : 0 < π 1 := hM_pos π hπ 1
  have hkm₁ : 0 < π 2 := hM_pos π hπ 2
  have hk₂ : 0 < π 3 := hM_pos π hπ 3
  have hs₀_lt : s₀ < vanSlykeCullenConst (π 1) (π 3) := by
    have h1 : Kstar ≤ vanSlykeCullenConst (π 1) (π 3) := hKstar_le π hπ
    linarith
  have hbrack := prop2d_global_estimates hk₁ hkm₁ hk₂ he₀ hs₀.le hs₀_lt t ht
  obtain ⟨hub0, hub1⟩ := hCup π hπ s₀ ⟨hs₀.le, hs₀_le⟩ t ht
  obtain ⟨hlb0, hlb1⟩ := hClow π hπ s₀ ⟨hs₀.le, hs₀_le⟩ t ht
  have habs_le : ∀ a l u b : ℝ, l ≤ a → a ≤ u → l ≤ b → b ≤ u →
      |(a - b) / s₀| ≤ |(u - b) / s₀| + |(l - b) / s₀| := fun a l u b hla hau hlb hbu ↦ by
    have h1 : a - b ≤ u - b := sub_le_sub_right hau b
    have h2 : -(a - b) ≤ -(l - b) := by linarith
    have h3 : |a - b| ≤ |u - b| + |l - b| :=
      abs_le.mpr ⟨by linarith [neg_le_abs (l - b), abs_nonneg (u - b)],
        by linarith [le_abs_self (u - b), abs_nonneg (l - b)]⟩
    calc |(a - b) / s₀| = |a - b| / s₀ := by rw [abs_div, abs_of_pos hs₀]
      _ ≤ (|u - b| + |l - b|) / s₀ := div_le_div_of_nonneg_right h3 hs₀.le
      _ = |(u - b) / s₀| + |(l - b) / s₀| := by
          rw [add_div, abs_div, abs_div, abs_of_pos hs₀]
  refine ⟨?_, ?_⟩
  · have h0 := habs_le _ _ _ _ hbrack.1 hbrack.2.1 hbrack.2.2.1 hbrack.2.2.2.1
    exact h0.trans ((add_le_add hub0 hlb0).trans_eq (by ring))
  · have h1 := habs_le _ _ _ _ hbrack.2.2.2.2.1 hbrack.2.2.2.2.2.1 hbrack.2.2.2.2.2.2.1
      hbrack.2.2.2.2.2.2.2
    exact h1.trans ((add_le_add hub1 hlb1).trans_eq (by ring))

end UniformError

end Papers.arxiv_2403_05507

end
