module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.EquatorialFormulas

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equatorial Closed-Form MTS Approximation on Short and Switching Timescales

Formalization of the equatorial ($\theta_0 = \pi/2$, arbitrary $\varphi_0$) repaired
multiple-time-scale (MTS) differential-equation residual estimates and Grönwall error bounds on
`[0, T]` ($O(\mu^3)$) and `[0, T / \mu]` ($O(\mu^2)$ state error, $O(\mu)$ zero-field
free-energy error) for Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `approximation_equat_long`: $O(\mu^2)$ equatorial spherical accuracy on `[0, T / μ]` under
  `0 < μ ≤ μStar ≤ repairedMuZero ωHat EHat`.
* `approximation_equat_short`: $O(\mu^3)$ equatorial spherical accuracy on `[0, T]` under
  `0 < μ ≤ μStar ≤ repairedMuZero ωHat EHat`.
* `approximation_equat_illgSixD_short`, `approximation_equat_illgSixD_long`: pushforward error
  bounds onto global 6D iLLG solutions on `[0, ηHat ε² T]` ($O(\mu^3)$ on `m`, $O(\mu)$ on `v`)
  and `[0, ηHat ε² T / μ]` ($O(\mu^2)$ on `m` and rescaled `v`, $O(1)$ on `v`, and $O(\mu)$ on
  zero-field `freeEnergy`).

## Source correspondence

* `main.tex`, Sections 5–6 (`main.tex:618–747`, `851–939`):
  equatorial specialization ($\theta(0) = \pi/2$, arbitrary $\varphi(0)$) of
   and its $O(1/\mu)$ switching extension  required
  by .

## Formalization Notes

*  (`main.tex:623–629`) and  (`main.tex:634–636`): this
  module proves accuracy for the repaired formulas from
  `Papers.arxiv_2410_16933.EquatorialFormulas`; literal counterexamples to the printed formulas
  appear in `Papers.arxiv_2410_16933.Approximation`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Dynamics.InertialLLG

/-! ### 1. Differential Identity, Residual Bound, and Strip Confinement -/

section EquatorialErrorBounds

private lemma abs_E00_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 0| ≤ eBound EHat := by
  rw [eBound_def]; exact le_max_left _ _

private lemma abs_E01_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 1| ≤ eBound EHat := by
  rw [eBound_def]; exact (le_max_left _ _).trans (le_max_right _ _)

private lemma abs_E02_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 0 2| ≤ eBound EHat := by
  rw [eBound_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_E11_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 1 1| ≤ eBound EHat := by
  rw [eBound_def]
  exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)

private lemma abs_E12_le_eBound' (EHat : Matrix (Fin 3) (Fin 3) ℝ) : |EHat 1 2| ≤ eBound EHat := by
  rw [eBound_def]
  exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)

private lemma abs_fin4_le_norm' (v : Fin 4 → ℝ) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private noncomputable def repairedForcing₁ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let ψ := φBase + μ * ωHat * τ
  μ * slowForcing₁ EHat ψ - μ ^ 2 * ωHat * (EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ)

private noncomputable def repairedForcing₂ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ τ : ℝ) : ℝ :=
  let ψ := φBase + μ * ωHat * τ
  μ * slowForcing₂ EHat ψ +
    μ ^ 2 * ωHat * ((EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
      2 * EHat 0 1 * Real.sin (2 * ψ))

private lemma hasDerivAt_repairedSlowXi {ωHat : ℝ} (hω : ωHat ≠ 0)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    HasDerivAt (repairedSlowXi ωHat EHat φBase μ)
      (-(μ * slowForcing₂ EHat (φBase + μ * ωHat * τ))) τ := by
  let ψ : ℝ → ℝ := fun t ↦ φBase + μ * ωHat * t
  have hψ : HasDerivAt ψ (μ * ωHat) τ :=
    (((hasDerivAt_id τ).const_mul (μ * ωHat)).const_add φBase).congr_deriv (by ring)
  have hc := hψ.cos.sub_const (Real.cos φBase)
  have hs := hψ.sin.sub_const (Real.sin φBase)
  have hd := ((hc.const_mul (EHat 1 2)).sub (hs.const_mul (EHat 0 2))).const_mul ωHat⁻¹
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Pi.sub_apply, repairedSlowXi_def, ψ])).congr_deriv ?_
  rw [slowForcing₂_def]; dsimp only [ψ]; field_simp [hω]; ring

private lemma hasDerivAt_repairedSlowChi {ωHat : ℝ} (hω : ωHat ≠ 0)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    HasDerivAt (repairedSlowChi ωHat EHat φBase μ)
      (μ * slowForcing₁ EHat (φBase + μ * ωHat * τ)) τ := by
  let ψ : ℝ → ℝ := fun t ↦ φBase + μ * ωHat * t
  have hψ : HasDerivAt ψ (μ * ωHat) τ :=
    (((hasDerivAt_id τ).const_mul (μ * ωHat)).const_add φBase).congr_deriv (by ring)
  have h2ψ : HasDerivAt (fun t ↦ 2 * ψ t) (2 * (μ * ωHat)) τ := hψ.const_mul 2
  have hs2 := (hψ.sin.pow 2).sub_const (Real.sin φBase ^ 2)
  have hs2ψ := h2ψ.sin.sub_const (Real.sin (2 * φBase))
  have hd := ((hs2.const_mul (EHat 0 0 - EHat 1 1)).sub (hs2ψ.const_mul (EHat 0 1))).const_mul
    (2 * ωHat)⁻¹
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Pi.sub_apply, Pi.pow_apply, repairedSlowChi_def, ψ])).congr_deriv ?_
  rw [slowForcing₁_def, Real.cos_two_mul]; dsimp only [ψ]; field_simp [hω]; ring

private lemma hasDerivAt_repairedQApprox {ωHat : ℝ} (hω : ωHat ≠ 0)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase μ τ : ℝ) :
    HasDerivAt (repairedQApprox ωHat EHat φBase μ)
      (integrableMatrixA *ᵥ repairedQApprox ωHat EHat φBase μ τ +
        integrableForcingVec (repairedForcing₁ ωHat EHat φBase μ τ)
          (repairedForcing₂ ωHat EHat φBase μ τ)) τ := by
  let ψ : ℝ → ℝ := fun t ↦ φBase + μ * ωHat * t
  have hψ : HasDerivAt ψ (μ * ωHat) τ :=
    (((hasDerivAt_id τ).const_mul (μ * ωHat)).const_add φBase).congr_deriv (by ring)
  have h2ψ : HasDerivAt (fun t ↦ 2 * ψ t) (2 * (μ * ωHat)) τ := hψ.const_mul 2
  have h1mcos : HasDerivAt (fun t ↦ 1 - Real.cos t) (-(-Real.sin τ)) τ :=
    (Real.hasDerivAt_cos τ).const_sub 1
  let f10 := slowForcing₁ EHat φBase
  let f20 := slowForcing₂ EHat φBase
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> dsimp
  · have hd_all :=
      ((hasDerivAt_repairedSlowXi hω EHat φBase μ τ).sub
          ((Real.hasDerivAt_sin τ).const_mul ωHat)).add
        (((h1mcos.const_mul f10).add ((Real.hasDerivAt_sin τ).const_mul f20)).const_mul μ)
    have hfun : (fun t ↦ repairedQApprox ωHat EHat φBase μ t 0) = fun t ↦
        repairedSlowXi ωHat EHat φBase μ t - ωHat * Real.sin t +
          μ * (f10 * (1 - Real.cos t) + f20 * Real.sin t) := by
      ext t; simp [repairedQApprox_def, repairedXi_def, f10, f20]
    rw [hfun]
    refine hd_all.congr_deriv ?_
    simp [repairedQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, repairedXiDeriv_def, f10, f20]
    ring
  · have hd_slowf2 : HasDerivAt (fun t ↦ -(μ * slowForcing₂ EHat (ψ t)))
        (-(μ ^ 2 * ωHat * (EHat 1 2 * Real.cos (ψ τ) - EHat 0 2 * Real.sin (ψ τ)))) τ := by
      have hd := (((hψ.sin.const_mul (EHat 1 2)).add (hψ.cos.const_mul (EHat 0 2))).const_mul μ).neg
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp only [Pi.neg_apply, Pi.add_apply, slowForcing₂_def])).congr_deriv (by ring)
    have hd_all :=
      (hd_slowf2.add
          ((((Real.hasDerivAt_sin τ).const_mul f10).add
            ((Real.hasDerivAt_cos τ).const_mul f20)).const_mul μ)).sub
        ((Real.hasDerivAt_cos τ).const_mul ωHat)
    have hfun : (fun t ↦ repairedQApprox ωHat EHat φBase μ t 1) = fun t ↦
        -(μ * slowForcing₂ EHat (ψ t)) +
          μ * (f10 * Real.sin t + f20 * Real.cos t) - ωHat * Real.cos t := by
      ext t; simp [repairedQApprox_def, repairedXiDeriv_def, f10, f20, ψ]; ring
    rw [hfun]
    refine hd_all.congr_deriv ?_
    simp [repairedQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, repairedChiDeriv_def, repairedForcing₁, f10, f20, ψ]
    ring
  · have hd_all :=
      ((hasDerivAt_repairedSlowChi hω EHat φBase μ τ).sub (h1mcos.const_mul ωHat)).add
        (((h1mcos.const_mul f20).sub ((Real.hasDerivAt_sin τ).const_mul f10)).const_mul μ)
    have hfun : (fun t ↦ repairedQApprox ωHat EHat φBase μ t 2) = fun t ↦
        repairedSlowChi ωHat EHat φBase μ t - ωHat * (1 - Real.cos t) +
          μ * (f20 * (1 - Real.cos t) - f10 * Real.sin t) := by
      ext t; simp [repairedQApprox_def, repairedChi_def, f10, f20]
    rw [hfun]
    refine hd_all.congr_deriv ?_
    simp [repairedQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, repairedChiDeriv_def, f10, f20]
  · have hd_slowf1 : HasDerivAt (fun t ↦ μ * slowForcing₁ EHat (ψ t))
        (μ ^ 2 * ωHat * ((EHat 0 0 - EHat 1 1) * (Real.cos (ψ τ) ^ 2 - Real.sin (ψ τ) ^ 2) +
          2 * EHat 0 1 * Real.sin (2 * ψ τ))) τ := by
      have hd := ((((hψ.cos.mul hψ.sin).const_mul (EHat 0 0 - EHat 1 1)).sub
        (h2ψ.cos.const_mul (EHat 0 1))).const_mul μ)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, slowForcing₁_def]; ring)).congr_deriv (by ring)
    have hd_all := (hd_slowf1.sub ((Real.hasDerivAt_sin τ).const_mul ωHat)).add
      ((((Real.hasDerivAt_sin τ).const_mul f20).sub
        ((Real.hasDerivAt_cos τ).const_mul f10)).const_mul μ)
    have hfun : (fun t ↦ repairedQApprox ωHat EHat φBase μ t 3) = fun t ↦
        μ * slowForcing₁ EHat (ψ t) - ωHat * Real.sin t +
          μ * (f20 * Real.sin t - f10 * Real.cos t) := by
      ext t; simp [repairedQApprox_def, repairedChiDeriv_def, f10, f20, ψ]
    rw [hfun]
    refine hd_all.congr_deriv ?_
    simp [repairedQApprox_def, integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, repairedXiDeriv_def, repairedForcing₂, f10, f20, ψ]
    ring

private lemma continuous_repairedQApprox (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ : ℝ) : Continuous (repairedQApprox ωHat EHat φBase μ) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;>
    simp only [repairedQApprox_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, repairedXi_def, repairedXiDeriv_def, repairedChi_def,
      repairedChiDeriv_def, repairedSlowXi_def, repairedSlowChi_def, slowForcing₁_def,
      slowForcing₂_def] <;>
    fun_prop

private lemma continuous_repairedForcing (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase μ : ℝ) :
    Continuous (repairedForcing₁ ωHat EHat φBase μ) ∧
      Continuous (repairedForcing₂ ωHat EHat φBase μ) := by
  refine ⟨?_, ?_⟩
  · have hfn : repairedForcing₁ ωHat EHat φBase μ = fun τ ↦
        let ψ := φBase + μ * ωHat * τ
        μ * slowForcing₁ EHat ψ -
          μ ^ 2 * ωHat * (EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ) := rfl
    rw [hfn]; simp only [slowForcing₁_def]; fun_prop
  · have hfn : repairedForcing₂ ωHat EHat φBase μ = fun τ ↦
        let ψ := φBase + μ * ωHat * τ
        μ * slowForcing₂ EHat ψ +
          μ ^ 2 * ωHat * ((EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
            2 * EHat 0 1 * Real.sin (2 * ψ)) := rfl
    rw [hfn]; simp only [slowForcing₂_def]; fun_prop

private noncomputable def equatorialLipConst (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  exactForcingLipCoef (Real.pi / 2) (1 / 2) ωHat EHat (repairedQApproxBound ωHat EHat + 1 / 2)

private noncomputable def equatorialResConst (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let B := repairedQApproxBound ωHat EHat
  let E := eBound EHat
  max (B ^ 2 * (7 * E + ωHat + B) + (20 * E * B + ωHat + B) +
        4 * B * (ωHat + B) * B + B ^ 3 + 2 * ωHat * E)
      (B * (ωHat + B) ^ 2 + B ^ 3 / 2 + (40 * E * B + B) + 4 * ωHat * E)

private lemma equatorial_sin_ge_half {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ repairedMuZero ωHat EHat) (τ : ℝ) :
    let q := repairedQApprox ωHat EHat φBase μ τ
    let θ := Real.pi / 2 + μ * q 2
    1 / 2 ≤ Real.sin θ ∧ |1 - Real.sin θ| ≤ (μ * repairedQApproxBound ωHat EHat) ^ 2 / 2 ∧
      |1 - 1 / Real.sin θ| ≤ μ ^ 2 * repairedQApproxBound ωHat EHat ^ 2 ∧
      |Real.cos θ| ≤ μ * repairedQApproxBound ωHat EHat := by
  intro q θ
  let B := repairedQApproxBound ωHat EHat
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]; rw [repairedMuZero_def] at hμ; exact hμ.trans (min_le_left _ _)
  have hq_norm : ‖q‖ ≤ B := norm_repairedQApprox_le hω EHat φBase hμ_abs τ
  have hB : 0 ≤ B := (norm_nonneg q).trans hq_norm
  have hq2 : |q 2| ≤ B := (abs_fin4_le_norm' q 2).trans hq_norm
  have hμ_div : μ ≤ (Real.pi / 4) / (B + 1 / 2) := by
    rw [repairedMuZero_def] at hμ; exact hμ.trans (min_le_right _ _)
  have hμq2_le : |μ * q 2| ≤ 1 := by
    rw [abs_mul, abs_of_pos hμ0]
    have hmul : μ * B ≤ Real.pi / 4 := by
      calc μ * B ≤ μ * (B + 1 / 2) := by gcongr; linarith
        _ ≤ (Real.pi / 4) / (B + 1 / 2) * (B + 1 / 2) := by gcongr
        _ = Real.pi / 4 := div_mul_cancel₀ _ (show B + 1 / 2 ≠ 0 by linarith)
    have hμq2_b : μ * |q 2| ≤ μ * B := mul_le_mul_of_nonneg_left hq2 hμ0.le
    linarith [Real.pi_lt_d4]
  have hsin_ge : 1 / 2 ≤ Real.sin θ := by
    dsimp [θ]
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, add_zero, one_mul]
    exact half_le_cos_of_abs_le_one hμq2_le
  have hsin_pos : 0 < Real.sin θ := by linarith
  have hs0 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hc0 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have h1mcos : |1 - Real.sin θ| ≤ (μ * B) ^ 2 / 2 := by
    have heq : 1 - Real.sin θ = 1 - Real.cos (μ * q 2) := by
      dsimp [θ]; rw [Real.sin_add, hs0, hc0]; ring
    rw [heq]
    have hle := abs_one_sub_cos_le (μ * q 2)
    have hsq : (μ * q 2) ^ 2 ≤ (μ * B) ^ 2 := by
      rw [← sq_abs (μ * q 2), abs_mul, abs_of_pos hμ0]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hq2 hμ0.le) 2
    linarith
  have hinv_diff : |1 - 1 / Real.sin θ| ≤ μ ^ 2 * B ^ 2 := by
    rw [one_sub_div hsin_pos.ne', abs_div, abs_of_pos hsin_pos, abs_sub_comm]
    calc |1 - Real.sin θ| / Real.sin θ ≤ ((μ * B) ^ 2 / 2) / (1 / 2) :=
          div_le_div₀ (by positivity) h1mcos (by norm_num) hsin_ge
      _ = μ ^ 2 * B ^ 2 := by ring
  have hcos_θ : |Real.cos θ| ≤ μ * B := by
    have heq : Real.cos θ = -Real.sin (μ * q 2) := by
      dsimp [θ]; rw [Real.cos_add, hs0, hc0]; ring
    rw [heq, abs_neg]
    calc |Real.sin (μ * q 2)| ≤ |μ * q 2| := Real.abs_sin_le_abs
      _ = μ * |q 2| := by rw [abs_mul, abs_of_pos hμ0]
      _ ≤ μ * B := mul_le_mul_of_nonneg_left hq2 hμ0.le
  exact ⟨hsin_ge, h1mcos, hinv_diff, hcos_θ⟩

private lemma equatorial_for_res₁_le {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ repairedMuZero ωHat EHat) (τ : ℝ) :
    let q := repairedQApprox ωHat EHat φBase μ τ
    let B := repairedQApproxBound ωHat EHat
    let E := eBound EHat
    |exactChiXiForcing₁ ωHat EHat (Real.pi / 2) φBase μ τ q -
        repairedForcing₁ ωHat EHat φBase μ τ| ≤
      (B ^ 2 * (7 * E + ωHat + B) + (20 * E * B + ωHat + B) +
        4 * B * (ωHat + B) * B + B ^ 3 + 2 * ωHat * E) * μ ^ 2 := by
  intro q B E
  have hμ1 : μ ≤ 1 := by rw [repairedMuZero_def] at hμ; exact hμ.trans (min_le_left _ _)
  have hμ_abs : |μ| ≤ 1 := by rwa [abs_of_pos hμ0]
  have hq_norm : ‖q‖ ≤ B := norm_repairedQApprox_le hω EHat φBase hμ_abs τ
  have hB : 0 ≤ B := (norm_nonneg q).trans hq_norm
  have hE : 0 ≤ E := eBound_nonneg EHat
  have hq0 : |q 0| ≤ B := (abs_fin4_le_norm' q 0).trans hq_norm
  have hq1 : |q 1| ≤ B := (abs_fin4_le_norm' q 1).trans hq_norm
  have hq2 : |q 2| ≤ B := (abs_fin4_le_norm' q 2).trans hq_norm
  have hq3 : |q 3| ≤ B := (abs_fin4_le_norm' q 3).trans hq_norm
  obtain ⟨hsin_ge, _, hinv_diff, hcos_θ⟩ := equatorial_sin_ge_half hω EHat φBase hμ0 hμ τ
  let ψ := φBase + μ * ωHat * τ
  let φ := ψ + μ * q 0
  let φ' := μ * (ωHat + q 1)
  let θ := Real.pi / 2 + μ * q 2
  have hsin_pos : 0 < Real.sin θ := by dsimp [θ]; linarith
  have hs0 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hφ_sub : |φ - ψ| ≤ μ * B := by
    rw [show φ - ψ = μ * q 0 by dsimp [φ]; ring, abs_mul, abs_of_pos hμ0]
    exact mul_le_mul_of_nonneg_left hq0 hμ0.le
  have hθ_sub : |θ - Real.pi / 2| ≤ μ * B := by
    rw [show θ - Real.pi / 2 = μ * q 2 by dsimp [θ]; ring, abs_mul, abs_of_pos hμ0]
    exact mul_le_mul_of_nonneg_left hq2 hμ0.le
  have hωq1 : |ωHat + q 1| ≤ ωHat + B := (abs_add_le _ _).trans (by rw [abs_of_pos hω]; linarith)
  have hφ'_abs : |φ'| ≤ ωHat + B := by
    have h1 : |φ'| ≤ μ * (ωHat + B) := by
      dsimp [φ']; rw [abs_mul, abs_of_pos hμ0]; exact mul_le_mul_of_nonneg_left hωq1 hμ0.le
    exact h1.trans (mul_le_of_le_one_left (by positivity) hμ1)
  have hrhs1_bnd : |sphericalRHS₁ EHat φ φ' θ| ≤ 7 * E + ωHat + B :=
    (abs_sphericalRHS₁_le EHat φ φ' θ).trans (by linarith)
  have hrhs1_sub : |sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ| ≤
      (20 * E * B + ωHat + B) * μ := by
    rw [slowForcing₁_eq_sphericalRHS₁]
    have h0 := abs_sphericalRHS₁_sub_le EHat φ φ' θ ψ 0 (Real.pi / 2)
    rw [abs_zero, add_zero, sub_zero] at h0
    have h10E : 0 ≤ 10 * E := by dsimp [E]; linarith [eBound_nonneg EHat]
    have h1 : 10 * E * (|φ - ψ| + |θ - Real.pi / 2|) ≤ 10 * E * (2 * (μ * B)) :=
      mul_le_mul_of_nonneg_left ((add_le_add hφ_sub hθ_sub).trans_eq (by ring)) h10E
    have hφ'_mu : |φ'| ≤ (ωHat + B) * μ := by
      dsimp [φ']; rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left hωq1 hμ0.le).trans_eq (by ring)
    linarith
  have hsplit : exactChiXiForcing₁ ωHat EHat (Real.pi / 2) φBase μ τ q -
      repairedForcing₁ ωHat EHat φBase μ τ =
      ((1 / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ) +
        μ * (sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ)) -
      (1 / Real.sin θ) * (2 * μ * Real.cos θ * (ωHat + q 1) * q 3) +
      (1 - 1 / Real.sin θ) * q 3 +
      μ ^ 2 * ωHat * (EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ) := by
    simp only [exactChiXiForcing₁_def, repairedForcing₁, hs0, inv_one, mul_one, one_mul,
      φ, ψ, φ', θ]
    ring
  rw [hsplit]
  have ht1 : |(1 / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ)| ≤
      B ^ 2 * (7 * E + ωHat + B) * μ ^ 2 := by
    rw [abs_mul, abs_sub_comm (1 / Real.sin θ) 1, abs_mul, abs_of_pos hμ0]
    calc |1 - 1 / Real.sin θ| * (μ * |sphericalRHS₁ EHat φ φ' θ|)
        ≤ (μ ^ 2 * B ^ 2) * (μ * (7 * E + ωHat + B)) :=
          mul_le_mul hinv_diff (mul_le_mul_of_nonneg_left hrhs1_bnd hμ0.le) (by positivity)
            (by positivity)
      _ ≤ (μ ^ 2 * B ^ 2) * (1 * (7 * E + ωHat + B)) := by gcongr
      _ = B ^ 2 * (7 * E + ωHat + B) * μ ^ 2 := by ring
  have ht2 : |μ * (sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ)| ≤
      (20 * E * B + ωHat + B) * μ ^ 2 := by
    rw [abs_mul, abs_of_pos hμ0]
    exact (mul_le_mul_of_nonneg_left hrhs1_sub hμ0.le).trans_eq (by ring)
  have ht3 : |(1 / Real.sin θ) * (2 * μ * Real.cos θ * (ωHat + q 1) * q 3)| ≤
      4 * B * (ωHat + B) * B * μ ^ 2 := by
    have hinv : |1 / Real.sin θ| ≤ 2 := by
      rw [abs_of_pos (one_div_pos.mpr hsin_pos)]
      exact (one_div_le_one_div_of_le (by norm_num) hsin_ge).trans_eq (by norm_num)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hμ0]
    calc |1 / Real.sin θ| * (2 * μ * |Real.cos θ| * |ωHat + q 1| * |q 3|)
        ≤ 2 * (2 * μ * (μ * B) * (ωHat + B) * B) := by gcongr
      _ = 4 * B * (ωHat + B) * B * μ ^ 2 := by ring
  have ht4 : |(1 - 1 / Real.sin θ) * q 3| ≤ B ^ 3 * μ ^ 2 := by
    rw [abs_mul]
    calc _ ≤ (μ ^ 2 * B ^ 2) * B := mul_le_mul hinv_diff hq3 (abs_nonneg _) (by positivity)
      _ = B ^ 3 * μ ^ 2 := by ring
  have ht5 : |μ ^ 2 * ωHat * (EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ)| ≤
      2 * ωHat * E * μ ^ 2 := by
    have hed : |EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ| ≤ 2 * E := by
      have h12 := abs_E12_le_eBound' EHat
      have h02 := abs_E02_le_eBound' EHat
      have hcψ := Real.abs_cos_le_one ψ
      have hsψ := Real.abs_sin_le_one ψ
      calc _ ≤ |EHat 1 2| * |Real.cos ψ| + |EHat 0 2| * |Real.sin ψ| :=
            (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ E * 1 + E * 1 := by gcongr
        _ = 2 * E := by ring
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hμ0), abs_of_pos hω]
    calc μ ^ 2 * ωHat * |EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ|
        ≤ μ ^ 2 * ωHat * (2 * E) := mul_le_mul_of_nonneg_left hed (by positivity)
      _ = 2 * ωHat * E * μ ^ 2 := by ring
  have ha := abs_add_le (((1 / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ) +
    μ * (sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ)) -
    1 / Real.sin θ * (2 * μ * Real.cos θ * (ωHat + q 1) * q 3) + (1 - 1 / Real.sin θ) * q 3)
    (μ ^ 2 * ωHat * (EHat 1 2 * Real.cos ψ - EHat 0 2 * Real.sin ψ))
  have hb := abs_add_le (((1 / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ) +
    μ * (sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ)) -
    1 / Real.sin θ * (2 * μ * Real.cos θ * (ωHat + q 1) * q 3)) ((1 - 1 / Real.sin θ) * q 3)
  have hc := abs_sub ((1 / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ) +
    μ * (sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ))
    (1 / Real.sin θ * (2 * μ * Real.cos θ * (ωHat + q 1) * q 3))
  have hd := abs_add_le ((1 / Real.sin θ - 1) * (μ * sphericalRHS₁ EHat φ φ' θ))
    (μ * (sphericalRHS₁ EHat φ φ' θ - slowForcing₁ EHat ψ))
  linarith

private lemma equatorial_for_res₂_le {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ repairedMuZero ωHat EHat) (τ : ℝ) :
    let q := repairedQApprox ωHat EHat φBase μ τ
    let B := repairedQApproxBound ωHat EHat
    let E := eBound EHat
    |exactChiXiForcing₂ ωHat EHat (Real.pi / 2) φBase μ τ q -
        repairedForcing₂ ωHat EHat φBase μ τ| ≤
      (B * (ωHat + B) ^ 2 + B ^ 3 / 2 + (40 * E * B + B) + 4 * ωHat * E) * μ ^ 2 := by
  intro q B E
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]; rw [repairedMuZero_def] at hμ; exact hμ.trans (min_le_left _ _)
  have hq_norm : ‖q‖ ≤ B := norm_repairedQApprox_le hω EHat φBase hμ_abs τ
  have hB : 0 ≤ B := (norm_nonneg q).trans hq_norm
  have hE : 0 ≤ E := eBound_nonneg EHat
  have hq0 : |q 0| ≤ B := (abs_fin4_le_norm' q 0).trans hq_norm
  have hq1 : |q 1| ≤ B := (abs_fin4_le_norm' q 1).trans hq_norm
  have hq2 : |q 2| ≤ B := (abs_fin4_le_norm' q 2).trans hq_norm
  have hq3 : |q 3| ≤ B := (abs_fin4_le_norm' q 3).trans hq_norm
  obtain ⟨_, h1mcos, _, hcos_θ⟩ := equatorial_sin_ge_half hω EHat φBase hμ0 hμ τ
  let ψ := φBase + μ * ωHat * τ
  let φ := ψ + μ * q 0
  let θ := Real.pi / 2 + μ * q 2
  let θ' := μ * q 3
  have hs0 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hφ_sub : |φ - ψ| ≤ μ * B := by
    rw [show φ - ψ = μ * q 0 by dsimp [φ]; ring, abs_mul, abs_of_pos hμ0]
    exact mul_le_mul_of_nonneg_left hq0 hμ0.le
  have hθ_sub : |θ - Real.pi / 2| ≤ μ * B := by
    rw [show θ - Real.pi / 2 = μ * q 2 by dsimp [θ]; ring, abs_mul, abs_of_pos hμ0]
    exact mul_le_mul_of_nonneg_left hq2 hμ0.le
  have hωq1 : |ωHat + q 1| ≤ ωHat + B := (abs_add_le _ _).trans (by rw [abs_of_pos hω]; linarith)
  have hθ'_abs : |θ'| ≤ μ * B := by
    dsimp [θ']; rw [abs_mul, abs_of_pos hμ0]; exact mul_le_mul_of_nonneg_left hq3 hμ0.le
  have hrhs2_sub : |sphericalRHS₂ EHat φ θ θ' - slowForcing₂ EHat ψ| ≤ (40 * E * B + B) * μ := by
    rw [slowForcing₂_eq_sphericalRHS₂]
    have h0 := abs_sphericalRHS₂_sub_le EHat φ θ θ' ψ (Real.pi / 2) 0
    rw [sub_zero] at h0
    have h20E : 0 ≤ 20 * E := by dsimp [E]; linarith [eBound_nonneg EHat]
    have h1 : 20 * E * (|φ - ψ| + |θ - Real.pi / 2|) ≤ 20 * E * (2 * (μ * B)) :=
      mul_le_mul_of_nonneg_left ((add_le_add hφ_sub hθ_sub).trans_eq (by ring)) h20E
    linarith
  have hsplit : exactChiXiForcing₂ ωHat EHat (Real.pi / 2) φBase μ τ q -
      repairedForcing₂ ωHat EHat φBase μ τ =
      Real.cos θ * Real.sin θ * μ * (ωHat + q 1) ^ 2 + (Real.sin θ - 1) * q 1 +
      μ * (sphericalRHS₂ EHat φ θ θ' - slowForcing₂ EHat ψ) -
      μ ^ 2 * ωHat * ((EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
        2 * EHat 0 1 * Real.sin (2 * ψ)) := by
    simp only [exactChiXiForcing₂_def, repairedForcing₂, hs0, div_one, inv_one, one_mul,
      mul_one, φ, ψ, θ, θ']
    ring
  rw [hsplit]
  have ht1 : |Real.cos θ * Real.sin θ * μ * (ωHat + q 1) ^ 2| ≤ B * (ωHat + B) ^ 2 * μ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hμ0, abs_pow]
    have hw2 : |ωHat + q 1| ^ 2 ≤ (ωHat + B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hωq1 2
    have hsθ := Real.abs_sin_le_one θ
    calc |Real.cos θ| * |Real.sin θ| * μ * |ωHat + q 1| ^ 2
        ≤ (μ * B) * 1 * μ * (ωHat + B) ^ 2 := by gcongr
      _ = B * (ωHat + B) ^ 2 * μ ^ 2 := by ring
  have ht2 : |(Real.sin θ - 1) * q 1| ≤ B ^ 3 / 2 * μ ^ 2 := by
    rw [abs_mul, abs_sub_comm]
    calc |1 - Real.sin θ| * |q 1| ≤ ((μ * B) ^ 2 / 2) * B :=
          mul_le_mul h1mcos hq1 (abs_nonneg _) (by positivity)
      _ = B ^ 3 / 2 * μ ^ 2 := by ring
  have ht3 : |μ * (sphericalRHS₂ EHat φ θ θ' - slowForcing₂ EHat ψ)| ≤
      (40 * E * B + B) * μ ^ 2 := by
    rw [abs_mul, abs_of_pos hμ0]
    exact (mul_le_mul_of_nonneg_left hrhs2_sub hμ0.le).trans_eq (by ring)
  have ht4 : |μ ^ 2 * ωHat * ((EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
      2 * EHat 0 1 * Real.sin (2 * ψ))| ≤ 4 * ωHat * E * μ ^ 2 := by
    have h00 := abs_E00_le_eBound' EHat
    have h11 := abs_E11_le_eBound' EHat
    have h01 := abs_E01_le_eBound' EHat
    have hcs : |Real.cos ψ ^ 2 - Real.sin ψ ^ 2| ≤ 1 := by
      have h1 := Real.cos_sq_add_sin_sq ψ
      have hc0' : 0 ≤ Real.cos ψ ^ 2 := sq_nonneg _
      have hs0' : 0 ≤ Real.sin ψ ^ 2 := sq_nonneg _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hed : |(EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
        2 * EHat 0 1 * Real.sin (2 * ψ)| ≤ 4 * E := by
      have hdiff : |EHat 0 0 - EHat 1 1| ≤ 2 * E := by
        dsimp [E] at h00 h11 ⊢; exact (abs_sub _ _).trans (by linarith)
      have h1 : |(EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2)| ≤ 2 * E := by
        rw [abs_mul]
        calc |EHat 0 0 - EHat 1 1| * |Real.cos ψ ^ 2 - Real.sin ψ ^ 2|
            ≤ (2 * E) * 1 := mul_le_mul hdiff hcs (abs_nonneg _) (by positivity)
          _ = 2 * E := mul_one _
      have h2 : |2 * EHat 0 1 * Real.sin (2 * ψ)| ≤ 2 * E := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs2 := Real.abs_sin_le_one (2 * ψ)
        calc 2 * |EHat 0 1| * |Real.sin (2 * ψ)| ≤ 2 * E * 1 := by gcongr
          _ = 2 * E := mul_one _
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hμ0), abs_of_pos hω]
    calc μ ^ 2 * ωHat * |(EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
          2 * EHat 0 1 * Real.sin (2 * ψ)|
        ≤ μ ^ 2 * ωHat * (4 * E) := mul_le_mul_of_nonneg_left hed (by positivity)
      _ = 4 * ωHat * E * μ ^ 2 := by ring
  have ha := abs_sub (Real.cos θ * Real.sin θ * μ * (ωHat + q 1) ^ 2 +
    (Real.sin θ - 1) * q 1 + μ * (sphericalRHS₂ EHat φ θ θ' - slowForcing₂ EHat ψ))
    (μ ^ 2 * ωHat * ((EHat 0 0 - EHat 1 1) * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) +
      2 * EHat 0 1 * Real.sin (2 * ψ)))
  have hb := abs_add_le (Real.cos θ * Real.sin θ * μ * (ωHat + q 1) ^ 2 +
    (Real.sin θ - 1) * q 1) (μ * (sphericalRHS₂ EHat φ θ θ' - slowForcing₂ EHat ψ))
  have hc := abs_add_le (Real.cos θ * Real.sin θ * μ * (ωHat + q 1) ^ 2)
    ((Real.sin θ - 1) * q 1)
  linarith

private lemma equatorial_for_res_le {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ repairedMuZero ωHat EHat) (τ : ℝ) :
    let q := repairedQApprox ωHat EHat φBase μ τ
    max |exactChiXiForcing₁ ωHat EHat (Real.pi / 2) φBase μ τ q -
          repairedForcing₁ ωHat EHat φBase μ τ|
        |exactChiXiForcing₂ ωHat EHat (Real.pi / 2) φBase μ τ q -
          repairedForcing₂ ωHat EHat φBase μ τ| ≤ equatorialResConst ωHat EHat * μ ^ 2 := by
  have h1 := equatorial_for_res₁_le hω EHat φBase hμ0 hμ τ
  have h2 := equatorial_for_res₂_le hω EHat φBase hμ0 hμ τ
  dsimp only at h1 h2 ⊢
  rw [equatorialResConst]
  exact max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg μ)))
    (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg μ)))

private lemma strip_tube_aux {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ_mu0 : μ ≤ repairedMuZero ωHat EHat) (τ : ℝ)
    {q : Fin 4 → ℝ} (hq : ‖q - repairedQApprox ωHat EHat φBase μ τ‖ ≤ 1 / 2) :
    (chiXiToState (Real.pi / 2) φBase ωHat μ τ q) 2 ∈ Icc (Real.pi / 4) (Real.pi - Real.pi / 4) ∧
      1 / 2 ≤ Real.sin (Real.pi / 2 + μ * q 2) ∧
      ‖q‖ ≤ repairedQApproxBound ωHat EHat + 1 / 2 := by
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]
    rw [repairedMuZero_def] at hμ_mu0
    exact hμ_mu0.trans (min_le_left _ _)
  have hq_norm : ‖q‖ ≤ repairedQApproxBound ωHat EHat + 1 / 2 := by
    have htri : ‖q‖ ≤ ‖q - repairedQApprox ωHat EHat φBase μ τ‖ +
        ‖repairedQApprox ωHat EHat φBase μ τ‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (q - repairedQApprox ωHat EHat φBase μ τ) (repairedQApprox ωHat EHat φBase μ τ)
    linarith [norm_repairedQApprox_le hω EHat φBase hμ_abs τ]
  have hB : 0 ≤ repairedQApproxBound ωHat EHat := repairedQApproxBound_nonneg hω.le EHat
  have hq2 : |q 2| ≤ repairedQApproxBound ωHat EHat + 1 / 2 :=
    (abs_fin4_le_norm' q 2).trans hq_norm
  have hμ_div : μ ≤ (Real.pi / 4) / (repairedQApproxBound ωHat EHat + 1 / 2) := by
    rw [repairedMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_right _ _)
  have hmul : |μ * q 2| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hμ0]
    calc μ * |q 2| ≤ μ * (repairedQApproxBound ωHat EHat + 1 / 2) :=
          mul_le_mul_of_nonneg_left hq2 hμ0.le
      _ ≤ (Real.pi / 4) / (repairedQApproxBound ωHat EHat + 1 / 2) *
            (repairedQApproxBound ωHat EHat + 1 / 2) := by gcongr
      _ = Real.pi / 4 :=
          div_mul_cancel₀ _ (show repairedQApproxBound ωHat EHat + 1 / 2 ≠ 0 by linarith)
  have hab := abs_le.mp hmul
  have hθ_mem : (chiXiToState (Real.pi / 2) φBase ωHat μ τ q) 2 ∈
      Icc (Real.pi / 4) (Real.pi - Real.pi / 4) := by
    rw [chiXiToState_def]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact ⟨by linarith, by linarith⟩
  have hab1 : |μ * q 2| ≤ 1 := hmul.trans (by linarith [Real.pi_lt_d4])
  have hsin : 1 / 2 ≤ Real.sin (Real.pi / 2 + μ * q 2) := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, add_zero, one_mul]
    exact half_le_cos_of_abs_le_one hab1
  exact ⟨hθ_mem, hsin, hq_norm⟩

end EquatorialErrorBounds

/-! ### 2. Spherical Grönwall Accuracy and Global 6D iLLG Error Bounds -/

section SphericalAndSixDBounds

private lemma equatorial_gronwall_exists {ωHat : ℝ} (hω : 0 < ωHat)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase : ℝ) {μ τMax : ℝ}
    (hμ_pos : 0 < μ) (hμ_mu0 : μ ≤ repairedMuZero ωHat EHat) (hτMax : 0 ≤ τMax)
    (hsmall : 4 * (equatorialResConst ωHat EHat * μ ^ 2) * τMax *
      Real.exp (4 * (equatorialLipConst ωHat EHat * μ) * τMax) < 1 / 2) :
    ∃ u : ℝ → Fin 4 → ℝ,
      u 0 = ![φBase, 0, Real.pi / 2, 0] ∧
      ∀ τ ∈ Icc 0 τMax,
        u τ ∈ polesFreeStrip ∧
        HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
        ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
          repairedQApprox ωHat EHat φBase μ τ‖ ≤
          4 * (equatorialResConst ωHat EHat * μ ^ 2) * τ *
            Real.exp (4 * (equatorialLipConst ωHat EHat * μ) * τ) := by
  have hB : 0 ≤ repairedQApproxBound ωHat EHat := repairedQApproxBound_nonneg hω.le EHat
  have hLc : 0 ≤ equatorialLipConst ωHat EHat :=
    exactForcingLipCoef_nonneg (by rw [Real.sin_pi_div_two]; norm_num) (by norm_num) ωHat EHat
      (by linarith)
  have hCres : 0 ≤ equatorialResConst ωHat EHat := by
    rw [equatorialResConst]
    have hE := eBound_nonneg EHat
    exact le_trans (by positivity) (le_max_left _ _)
  have hμ1 : μ ≤ 1 := by rw [repairedMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_left _ _)
  have hμ_abs : |μ| ≤ 1 := by rwa [abs_of_pos hμ_pos]
  have hLip : ∀ τ ∈ Icc 0 τMax, ∀ q : Fin 4 → ℝ,
      ‖q - repairedQApprox ωHat EHat φBase μ τ‖ ≤ 1 / 2 →
      max |exactChiXiForcing₁ ωHat EHat (Real.pi / 2) φBase μ τ q -
            exactChiXiForcing₁ ωHat EHat (Real.pi / 2) φBase μ τ
              (repairedQApprox ωHat EHat φBase μ τ)|
          |exactChiXiForcing₂ ωHat EHat (Real.pi / 2) φBase μ τ q -
            exactChiXiForcing₂ ωHat EHat (Real.pi / 2) φBase μ τ
              (repairedQApprox ωHat EHat φBase μ τ)| ≤
        (equatorialLipConst ωHat EHat * μ) * ‖q - repairedQApprox ωHat EHat φBase μ τ‖ :=
    fun τ _ q hq ↦ by
      have hst := strip_tube_aux hω EHat φBase hμ_pos hμ_mu0 τ hq
      have hst0 := strip_tube_aux hω EHat φBase hμ_pos hμ_mu0 τ
        (q := repairedQApprox ωHat EHat φBase μ τ) (by simp)
      exact abs_exactChiXiForcing_sub_le (by rw [Real.sin_pi_div_two]; norm_num) (by norm_num)
        hμ_pos hμ1 τ hst.2.2 hst0.2.2 hst.2.1 hst0.2.1
  have hres : ∀ τ ∈ Icc 0 τMax,
      max |exactChiXiForcing₁ ωHat EHat (Real.pi / 2) φBase μ τ
            (repairedQApprox ωHat EHat φBase μ τ) - repairedForcing₁ ωHat EHat φBase μ τ|
          |exactChiXiForcing₂ ωHat EHat (Real.pi / 2) φBase μ τ
            (repairedQApprox ωHat EHat φBase μ τ) - repairedForcing₂ ωHat EHat φBase μ τ| ≤
        equatorialResConst ωHat EHat * μ ^ 2 :=
    fun τ _ ↦ equatorial_for_res_le hω EHat φBase hμ_pos hμ_mu0 τ
  have htheta_half : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
  exact exists_sphericalVecField_gronwall_bound htheta_half hμ_pos hτMax (by positivity)
    (by positivity) (by linarith [Real.pi_pos] : 0 < Real.pi / 4)
    (repairedQApprox_zero ωHat EHat φBase μ)
    (continuous_repairedQApprox ωHat EHat φBase μ).continuousOn
    (continuous_repairedForcing ωHat EHat φBase μ).1.continuousOn
    (continuous_repairedForcing ωHat EHat φBase μ).2.continuousOn
    (fun τ _ ↦ (hasDerivAt_repairedQApprox hω.ne' EHat φBase μ τ).hasDerivWithinAt)
    (fun τ _ ↦ norm_repairedQApprox_le hω EHat φBase hμ_abs τ)
    (fun τ _ q hq ↦ (strip_tube_aux hω EHat φBase hμ_pos hμ_mu0 τ hq).1)
    hLip hres hsmall

private lemma equatorial_coord_err_le {ωHat : ℝ} (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φBase : ℝ)
    {μ τ R : ℝ} (hμ : 0 < μ) {u : ℝ → Fin 4 → ℝ}
    (hq : ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
      repairedQApprox ωHat EHat φBase μ τ‖ ≤ R) :
    |u τ 0 - repairedPhiApprox ωHat EHat φBase μ τ| ≤ μ * R ∧
    |u τ 1 - repairedPhiDerivApprox ωHat EHat φBase μ τ| ≤ μ * R ∧
    |u τ 2 - repairedThetaApprox ωHat EHat φBase μ τ| ≤ μ * R ∧
    |u τ 3 - repairedThetaDerivApprox ωHat EHat φBase μ τ| ≤ μ * R := by
  have hc0 : u τ 0 - repairedPhiApprox ωHat EHat φBase μ τ =
      μ * (stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) 0 -
        repairedQApprox ωHat EHat φBase μ τ 0) := by
    simp [stateToChiXi_def, Real.sin_pi_div_two, repairedQApprox_def, repairedPhiApprox_def]
    field_simp [hμ.ne']
    ring
  have hc1 : u τ 1 - repairedPhiDerivApprox ωHat EHat φBase μ τ =
      μ * (stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) 1 -
        repairedQApprox ωHat EHat φBase μ τ 1) := by
    simp [stateToChiXi_def, Real.sin_pi_div_two, repairedQApprox_def, repairedPhiDerivApprox_def]
    field_simp [hμ.ne']
    ring
  have hc2 : u τ 2 - repairedThetaApprox ωHat EHat φBase μ τ =
      μ * (stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) 2 -
        repairedQApprox ωHat EHat φBase μ τ 2) := by
    simp [stateToChiXi_def, repairedQApprox_def, repairedThetaApprox_def]
    field_simp [hμ.ne']
    ring
  have hc3 : u τ 3 - repairedThetaDerivApprox ωHat EHat φBase μ τ =
      μ * (stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) 3 -
        repairedQApprox ωHat EHat φBase μ τ 3) := by
    simp [stateToChiXi_def, repairedQApprox_def, repairedThetaDerivApprox_def]
    field_simp [hμ.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc0, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left ((abs_fin4_le_norm' _ 0).trans hq) hμ.le
  · rw [hc1, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left ((abs_fin4_le_norm' _ 1).trans hq) hμ.le
  · rw [hc2, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left ((abs_fin4_le_norm' _ 2).trans hq) hμ.le
  · rw [hc3, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left ((abs_fin4_le_norm' _ 3).trans hq) hμ.le

/-- Long-time `O(μ²)` equatorial accuracy on `[0, T / μ]` in spherical coordinates
(`θ₀ = π / 2`). -/
theorem approximation_equat_long {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ μStar ∈ Ioc 0 (repairedMuZero ωHat EHat), ∃ C ≥ 0,
      ∀ μ ∈ Ioc 0 μStar,
        ∃ u : ℝ → Fin 4 → ℝ,
          u 0 = ![φBase, 0, Real.pi / 2, 0] ∧
          ∀ τ ∈ Icc 0 (T / μ),
            u τ ∈ polesFreeStrip ∧
            HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
            ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
              repairedQApprox ωHat EHat φBase μ τ‖ ≤ C * μ ∧
            |u τ 0 - repairedPhiApprox ωHat EHat φBase μ τ| ≤ C * μ ^ 2 ∧
            |u τ 2 - repairedThetaApprox ωHat EHat φBase μ τ| ≤ C * μ ^ 2 := by
  let Lc := equatorialLipConst ωHat EHat
  let Cres := equatorialResConst ωHat EHat
  let C := 4 * Cres * T * Real.exp (4 * Lc * T)
  have hB : 0 ≤ repairedQApproxBound ωHat EHat := repairedQApproxBound_nonneg hω.le EHat
  have hE : 0 ≤ eBound EHat := eBound_nonneg EHat
  have hLc : 0 ≤ Lc :=
    exactForcingLipCoef_nonneg (by rw [Real.sin_pi_div_two]; norm_num) (by norm_num) ωHat EHat
      (by linarith)
  have hCres : 0 ≤ Cres := by
    dsimp [Cres]; rw [equatorialResConst]; exact le_trans (by positivity) (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let μ0 := repairedMuZero ωHat EHat
  let μStar := min μ0 (1 / (4 * (C + 1)))
  have hμStar_pos : 0 < μStar := lt_min (repairedMuZero_pos hω EHat) (by positivity)
  refine ⟨μStar, ⟨hμStar_pos, min_le_left _ _⟩, C, hC, fun μ ⟨hμ_pos, hμ_le⟩ ↦ ?_⟩
  have hμ_mu0 : μ ≤ μ0 := hμ_le.trans (min_le_left _ _)
  have hτMax : 0 ≤ T / μ := div_nonneg hT hμ_pos.le
  have hsmall : 4 * (Cres * μ ^ 2) * (T / μ) * Real.exp (4 * (Lc * μ) * (T / μ)) < 1 / 2 := by
    have h4L : 4 * (Lc * μ) * (T / μ) = 4 * Lc * T := by field_simp [hμ_pos.ne']
    have h4r : 4 * (Cres * μ ^ 2) * (T / μ) = 4 * Cres * T * μ := by field_simp [hμ_pos.ne']
    rw [h4L, h4r, show 4 * Cres * T * μ * Real.exp (4 * Lc * T) = C * μ by dsimp [C]; ring]
    calc C * μ
        ≤ C * (1 / (4 * (C + 1))) := mul_le_mul_of_nonneg_left (hμ_le.trans (min_le_right _ _)) hC
      _ < (C + 1) * (1 / (4 * (C + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp [show C + 1 ≠ 0 by linarith]
      _ < 1 / 2 := by norm_num
  obtain ⟨u, hu0, hu_prop⟩ := equatorial_gronwall_exists hω EHat φBase hμ_pos hμ_mu0 hτMax hsmall
  refine ⟨u, hu0, fun τ hτ ↦ ?_⟩
  obtain ⟨hu_strip, hu_deriv, hq_err⟩ := hu_prop τ hτ
  have h4L : 4 * (Lc * μ) * τ ≤ 4 * Lc * T := by
    calc 4 * (Lc * μ) * τ ≤ 4 * (Lc * μ) * (T / μ) := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ = 4 * Lc * T := by field_simp [hμ_pos.ne']
  have h4r : 4 * (Cres * μ ^ 2) * τ ≤ 4 * Cres * T * μ := by
    calc 4 * (Cres * μ ^ 2) * τ ≤ 4 * (Cres * μ ^ 2) * (T / μ) :=
          mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ = 4 * Cres * T * μ := by field_simp [hμ_pos.ne']
  have hq_C : ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
      repairedQApprox ωHat EHat φBase μ τ‖ ≤ C * μ := by
    calc _ ≤ 4 * (Cres * μ ^ 2) * τ * Real.exp (4 * (Lc * μ) * τ) := hq_err
      _ ≤ (4 * Cres * T * μ) * Real.exp (4 * Lc * T) :=
          mul_le_mul h4r (Real.exp_le_exp.mpr h4L) (Real.exp_pos _).le (by positivity)
      _ = C * μ := by dsimp [C]; ring
  have hcoord := equatorial_coord_err_le EHat φBase hμ_pos hq_C
  exact ⟨hu_strip, hu_deriv, hq_C, hcoord.1.trans_eq (by ring), hcoord.2.2.1.trans_eq (by ring)⟩

/-- Short-time `O(μ³)` equatorial accuracy on `[0, T]` (`θ₀ = π / 2`). -/
theorem approximation_equat_short {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (φBase : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ μStar ∈ Ioc 0 (repairedMuZero ωHat EHat), ∃ C ≥ 0,
      ∀ μ ∈ Ioc 0 μStar,
        ∃ u : ℝ → Fin 4 → ℝ,
          u 0 = ![φBase, 0, Real.pi / 2, 0] ∧
          ∀ τ ∈ Icc 0 T,
            u τ ∈ polesFreeStrip ∧
            HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
            ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
              repairedQApprox ωHat EHat φBase μ τ‖ ≤ C * μ ^ 2 ∧
            |u τ 0 - repairedPhiApprox ωHat EHat φBase μ τ| ≤ C * μ ^ 3 ∧
            |u τ 2 - repairedThetaApprox ωHat EHat φBase μ τ| ≤ C * μ ^ 3 := by
  let Lc := equatorialLipConst ωHat EHat
  let Cres := equatorialResConst ωHat EHat
  let C := 4 * Cres * T * Real.exp (4 * Lc * T)
  have hB : 0 ≤ repairedQApproxBound ωHat EHat := repairedQApproxBound_nonneg hω.le EHat
  have hE : 0 ≤ eBound EHat := eBound_nonneg EHat
  have hLc : 0 ≤ Lc :=
    exactForcingLipCoef_nonneg (by rw [Real.sin_pi_div_two]; norm_num) (by norm_num) ωHat EHat
      (by linarith)
  have hCres : 0 ≤ Cres := by
    dsimp [Cres]; rw [equatorialResConst]; exact le_trans (by positivity) (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let μ0 := repairedMuZero ωHat EHat
  let μStar := min μ0 (1 / (4 * (C + 1)))
  have hμStar_pos : 0 < μStar := lt_min (repairedMuZero_pos hω EHat) (by positivity)
  refine ⟨μStar, ⟨hμStar_pos, min_le_left _ _⟩, C, hC, fun μ ⟨hμ_pos, hμ_le⟩ ↦ ?_⟩
  have hμ_mu0 : μ ≤ μ0 := hμ_le.trans (min_le_left _ _)
  have hμ1 : μ ≤ 1 := by
    dsimp only [μ0] at hμ_mu0
    rw [repairedMuZero_def] at hμ_mu0
    exact hμ_mu0.trans (min_le_left _ _)
  have hsmall : 4 * (Cres * μ ^ 2) * T * Real.exp (4 * (Lc * μ) * T) < 1 / 2 := by
    have h4L : 4 * (Lc * μ) * T ≤ 4 * Lc * T := by
      calc 4 * (Lc * μ) * T = (4 * Lc * T) * μ := by ring
        _ ≤ (4 * Lc * T) * 1 := mul_le_mul_of_nonneg_left hμ1 (by positivity)
        _ = 4 * Lc * T := mul_one _
    calc 4 * (Cres * μ ^ 2) * T * Real.exp (4 * (Lc * μ) * T)
        = (4 * Cres * T * Real.exp (4 * (Lc * μ) * T)) * μ ^ 2 := by ring
      _ ≤ (4 * Cres * T * Real.exp (4 * Lc * T)) * (1 * μ) := by
          gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hμ1 hμ_pos.le
      _ = C * μ := by dsimp [C]; ring
      _ ≤ C * (1 / (4 * (C + 1))) := mul_le_mul_of_nonneg_left (hμ_le.trans (min_le_right _ _)) hC
      _ < (C + 1) * (1 / (4 * (C + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp [show C + 1 ≠ 0 by linarith]
      _ < 1 / 2 := by norm_num
  obtain ⟨u, hu0, hu_prop⟩ := equatorial_gronwall_exists hω EHat φBase hμ_pos hμ_mu0 hT hsmall
  refine ⟨u, hu0, fun τ hτ ↦ ?_⟩
  obtain ⟨hu_strip, hu_deriv, hq_err⟩ := hu_prop τ hτ
  have h4L : 4 * (Lc * μ) * τ ≤ 4 * Lc * T := by
    calc 4 * (Lc * μ) * τ ≤ 4 * (Lc * μ) * T := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ ≤ 4 * (Lc * 1) * T := by gcongr
      _ = 4 * Lc * T := by ring
  have hq_C : ‖stateToChiXi (Real.pi / 2) φBase ωHat μ τ (u τ) -
      repairedQApprox ωHat EHat φBase μ τ‖ ≤ C * μ ^ 2 := by
    calc _ ≤ 4 * (Cres * μ ^ 2) * τ * Real.exp (4 * (Lc * μ) * τ) := hq_err
      _ ≤ (4 * (Cres * μ ^ 2) * T) * Real.exp (4 * Lc * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
            (Real.exp_le_exp.mpr h4L) (Real.exp_pos _).le (by positivity)
      _ = C * μ ^ 2 := by dsimp [C]; ring
  have hcoord := equatorial_coord_err_le EHat φBase hμ_pos hq_C
  exact ⟨hu_strip, hu_deriv, hq_C, hcoord.1.trans_eq (by ring), hcoord.2.2.1.trans_eq (by ring)⟩

private lemma sphericalMapDeriv_zero (θ φ : ℝ) : sphericalMapDeriv θ 0 φ 0 = 0 :=
  (hasDerivAt_sphericalMap (hasDerivAt_const (0 : ℝ) θ) (hasDerivAt_const (0 : ℝ) φ)).unique
    (hasDerivAt_const (0 : ℝ) (sphericalMap 1 θ φ))

private lemma norm_sphericalMapDeriv_le (θ θ' φ φ' : ℝ) :
    ‖sphericalMapDeriv θ θ' φ φ'‖ ≤ 2 * (|θ'| + |φ'|) := by
  simpa [sphericalMapDeriv_zero] using norm_sphericalMapDeriv_sub_le θ θ' φ φ' θ 0 φ 0

/-- Pushed-forward 6D equatorial MTS approximation `(m^{[\le 2]}(t), v^{[\le 2]}(t))`
under the physical-time rescaling `t = ηHat * ε² * τ`. -/
noncomputable def repairedSixDApprox (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε φBase t : ℝ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let ωHat := omegaHat αHat ηHat hHat
  let EHat := eHatMatrix αHat ηHat hHat D
  let μ := muParam αHat ε
  let scale := ηHat * ε ^ 2
  let τ := scale⁻¹ * t
  let φ_ap := repairedPhiApprox ωHat EHat φBase μ τ
  let θ_ap := repairedThetaApprox ωHat EHat φBase μ τ
  let φ'_ap := repairedPhiDerivApprox ωHat EHat φBase μ τ
  let θ'_ap := repairedThetaDerivApprox ωHat EHat φBase μ τ
  (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap)),
   scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
     WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap)))

/-- Definitional unfolding of `Dynamics.InertialLLG.repairedSixDApprox`. -/
lemma repairedSixDApprox_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε φBase t : ℝ) :
    repairedSixDApprox hHat D αHat ηHat ε φBase t =
      let ωHat := omegaHat αHat ηHat hHat
      let EHat := eHatMatrix αHat ηHat hHat D
      let μ := muParam αHat ε
      let scale := ηHat * ε ^ 2
      let τ := scale⁻¹ * t
      let φ_ap := repairedPhiApprox ωHat EHat φBase μ τ
      let θ_ap := repairedThetaApprox ωHat EHat φBase μ τ
      let φ'_ap := repairedPhiDerivApprox ωHat EHat φBase μ τ
      let θ'_ap := repairedThetaDerivApprox ωHat EHat φBase μ τ
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap)),
       scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
         WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap))) := rfl

private lemma equatorial_fe_err_le {hHat : EuclideanSpace ℝ (Fin 3)}
    (hh : IsHypOneNonDegenerate hHat) (D : Fin 3 → ℝ) {αHat ηHat η scale μ R B CxrR : ℝ}
    (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hμ_pos : 0 < μ) (hscale_pos : 0 < scale)
    (hscale_eq : scale = (ηHat / αHat) * μ ^ 2) (hη_scale : η = scale)
    {ωHat : ℝ} (hω_pos : 0 < ωHat) (hB : 0 ≤ B) {zm zv zap : EuclideanSpace ℝ (Fin 3)}
    {x'ex x'ap : EuclideanSpace ℝ (Fin 3)} {θap φap θ'ap φ'ap θex θ'ex φex φ'ex : ℝ}
    (hzm_unit : ‖zm‖ = 1)
    (hzap_eq : zap = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θap φap)))
    (hzm_err : ‖zm - zap‖ ≤ 4 * (μ * R)) (hμ1 : μ ≤ 1) (hR : 0 ≤ R)
    (hx'ex_eq : x'ex = sphericalMapDeriv θex θ'ex φex φ'ex)
    (hx'ap_eq : x'ap = sphericalMapDeriv θap θ'ap φap φ'ap)
    (hx'_err : ‖x'ex - x'ap‖ ≤ CxrR * (μ * R))
    (hθ'_ap : |θ'ap| ≤ μ * B) (hφ'_ap : |φ'ap| ≤ μ * (ωHat + B))
    (hθ'_ex : |θ'ex| ≤ μ * (B + 1)) (hφ'_ex : |φ'ex| ≤ μ * (ωHat + B + 1))
    (hCxrR : 0 ≤ CxrR)
    (hzv_eq : zv = scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x'ex)) :
    let zvap : EuclideanSpace ℝ (Fin 3) :=
      scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x'ap)
    let CwR := (|D 0| + |D 1| + |D 2|) * 4 +
      (αHat / (2 * ηHat)) * (4 * (ωHat + 2 * B + 1) * CxrR)
    |freeEnergy 0 D η (zm, zv) - freeEnergy 0 D η (zap, zvap)| ≤ CwR * R := by
  intro zvap CwR
  have hpot_err : |potentialEnergy 0 D zm - potentialEnergy 0 D zap| ≤
      (|D 0| + |D 1| + |D 2|) * 4 * R := by
    have hzap_unit : ‖zap‖ = 1 := by rw [hzap_eq, norm_rotC_mulVec hh, norm_sphericalMap_unit]
    calc _ ≤ (|D 0| + |D 1| + |D 2|) * ‖zm - zap‖ :=
          abs_potentialEnergy_zero_sub_le D hzm_unit hzap_unit
      _ ≤ (|D 0| + |D 1| + |D 2|) * (4 * (μ * R)) := by gcongr
      _ ≤ (|D 0| + |D 1| + |D 2|) * (4 * (1 * R)) := by gcongr
      _ = (|D 0| + |D 1| + |D 2|) * 4 * R := by ring
  have hkin_err : |(η / 2) * ‖zv‖ ^ 2 - (η / 2) * ‖zvap‖ ^ 2| ≤
      (αHat / (2 * ηHat)) * (4 * (ωHat + 2 * B + 1) * CxrR) * R := by
    have hnorm_ex : ‖zv‖ = scale⁻¹ * ‖x'ex‖ := by
      rw [hzv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos),
        norm_rotC_mulVec hh]
    have hnorm_ap : ‖zvap‖ = scale⁻¹ * ‖x'ap‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos), norm_rotC_mulVec hh]
    have hx_ex_bnd : ‖x'ex‖ ≤ 2 * (ωHat + 2 * B + 2) * μ := by
      rw [hx'ex_eq]; exact (norm_sphericalMapDeriv_le _ _ _ _).trans (by linarith)
    have hx_ap_bnd : ‖x'ap‖ ≤ 2 * (ωHat + 2 * B) * μ := by
      rw [hx'ap_eq]; exact (norm_sphericalMapDeriv_le _ _ _ _).trans (by linarith)
    have hsum_bnd : ‖x'ex‖ + ‖x'ap‖ ≤ 4 * (ωHat + 2 * B + 1) * μ := by linarith
    have hdiff_abs : |‖x'ex‖ - ‖x'ap‖| ≤ CxrR * (μ * R) :=
      (abs_norm_sub_norm_le x'ex x'ap).trans hx'_err
    have heq_kin : (η / 2) * ‖zv‖ ^ 2 - (η / 2) * ‖zvap‖ ^ 2 =
        (2 * scale)⁻¹ * ((‖x'ex‖ - ‖x'ap‖) * (‖x'ex‖ + ‖x'ap‖)) := by
      rw [hη_scale, hnorm_ex, hnorm_ap]; field_simp [hscale_pos.ne']; ring
    rw [heq_kin, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * scale)), abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (2 * scale)⁻¹ * (|‖x'ex‖ - ‖x'ap‖| * (‖x'ex‖ + ‖x'ap‖))
        ≤ (2 * scale)⁻¹ * ((CxrR * (μ * R)) * (4 * (ωHat + 2 * B + 1) * μ)) := by gcongr
      _ = (αHat / (2 * ηHat)) * (4 * (ωHat + 2 * B + 1) * CxrR) * R := by
          rw [hscale_eq]; field_simp [hαHat.ne', hηHat.ne', hμ_pos.ne']
  simp only [freeEnergy_def]
  have hsplit := (abs_add_le ((η / 2) * ‖zv‖ ^ 2 - (η / 2) * ‖zvap‖ ^ 2)
    (potentialEnergy 0 D zm - potentialEnergy 0 D zap)).trans (add_le_add hkin_err hpot_err)
  calc |(η / 2) * ‖zv‖ ^ 2 + potentialEnergy 0 D zm - ((η / 2) * ‖zvap‖ ^ 2 +
          potentialEnergy 0 D zap)|
      = |((η / 2) * ‖zv‖ ^ 2 - (η / 2) * ‖zvap‖ ^ 2) +
          (potentialEnergy 0 D zm - potentialEnergy 0 D zap)| := by ring_nf
    _ ≤ CwR * R := hsplit.trans_eq (by dsimp [CwR]; ring)

private lemma equatorial_illgSixD_lift
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    {D : Fin 3 → ℝ} {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    (φBase : ℝ) {ha : EuclideanSpace ℝ (Fin 3)} {α η ε τMax R : ℝ}
    (h1 : IsHypOne ha hHat ε) (h2 : IsHypTwo α η αHat ηHat ε)
    (hμ_mu0 : muParam αHat ε ≤
      repairedMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D))
    (hR_le : R ≤ 1)
    {u : ℝ → Fin 4 → ℝ} (hu0 : u 0 = ![φBase, 0, Real.pi / 2, 0])
    (hu_prop : ∀ τ ∈ Icc 0 τMax,
      u τ ∈ polesFreeStrip ∧
      HasDerivAt u (sphericalVecField (omegaHat αHat ηHat hHat)
        (eHatMatrix αHat ηHat hHat D) (muParam αHat ε) (u τ)) τ ∧
      ‖stateToChiXi (Real.pi / 2) φBase (omegaHat αHat ηHat hHat) (muParam αHat ε) τ (u τ) -
        repairedQApprox (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
          φBase (muParam αHat ε) τ‖ ≤ R)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ ha) D α η z)
    (hz0 : z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) φBase)),
      0)) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    let B := repairedQApproxBound ωHat EHat
    let μ := muParam αHat ε
    let scale := ηHat * ε ^ 2
    let CxrR := 4 + 4 * (ωHat + 2 * B + 2)
    let CwR := (|D 0| + |D 1| + |D 2|) * 4 +
      (αHat / (2 * ηHat)) * (4 * (ωHat + 2 * B + 1) * CxrR)
    ∀ t ∈ Icc 0 (scale * τMax),
      let z_ap := repairedSixDApprox hHat D αHat ηHat ε φBase t
      ‖(z t).1 - z_ap.1‖ ≤ 4 * (μ * R) ∧
      ‖scale • (z t).2 - scale • z_ap.2‖ ≤ CxrR * (μ * R) ∧
      ‖(z t).2 - z_ap.2‖ ≤ (αHat / ηHat) * CxrR * (R / μ) ∧
      |freeEnergy 0 D η (z t) - freeEnergy 0 D η z_ap| ≤ CwR * R := by
  intro ωHat EHat B μ scale CxrR CwR t ht z_ap
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hr := rotOmega_pos hh
    have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  have hμ_pos : 0 < μ := muParam_pos hαHat h1.1
  have hμ1 : μ ≤ 1 := by rw [repairedMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_left _ _)
  have hμ_abs : |μ| ≤ 1 := by rwa [abs_of_pos hμ_pos]
  have hB : 0 ≤ B := repairedQApproxBound_nonneg hω_pos.le EHat
  have hz0_rot : z 0 =
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (u 0 2) (u 0 0))),
      scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
        WithLp.ofLp (sphericalMapDeriv (u 0 2) (u 0 3) (u 0 0) (u 0 1)))) := by
    rw [hz0, hu0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sphericalMapDeriv_zero]
    simp [Matrix.mulVec_zero, smul_zero]
  have hz_eq := sphericalVecField_eqOn_globalForward_illgSixD h1 h2 hαHat hηHat
    (fun τ hτ ↦ (hu_prop τ hτ).2.1.continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hu_prop τ hτ).1)
    (fun τ hτ ↦ (hu_prop τ (Ico_subset_Icc_self hτ)).2.1) hz hz0_rot
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos h1.1)
  have hτ_mem : scale⁻¹ * t ∈ Icc 0 τMax := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hscale_pos.le) ht.1, ?_⟩
    calc scale⁻¹ * t ≤ scale⁻¹ * (scale * τMax) :=
          mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hscale_pos.le)
      _ = τMax := by field_simp [hscale_pos.ne']
  obtain ⟨_, _, hq_err⟩ := hu_prop (scale⁻¹ * t) hτ_mem
  have hR : 0 ≤ R := (norm_nonneg _).trans hq_err
  have hcoord := equatorial_coord_err_le EHat φBase hμ_pos hq_err
  let τ := scale⁻¹ * t
  let φ_ap := repairedPhiApprox ωHat EHat φBase μ τ
  let θ_ap := repairedThetaApprox ωHat EHat φBase μ τ
  let φ'_ap := repairedPhiDerivApprox ωHat EHat φBase μ τ
  let θ'_ap := repairedThetaDerivApprox ωHat EHat φBase μ τ
  have hz_t := hz_eq t ht
  have hm_rot : ‖sphericalMap 1 (u τ 2) (u τ 0) - sphericalMap 1 θ_ap φ_ap‖ ≤ 4 * (μ * R) := by
    calc _ ≤ 2 * (|u τ 2 - θ_ap| + |u τ 0 - φ_ap|) := norm_sphericalMap_sub_le _ _ _ _
      _ ≤ 2 * (μ * R + μ * R) := by gcongr <;> [exact hcoord.2.2.1; exact hcoord.1]
      _ = 4 * (μ * R) := by ring
  have hm_diff : (z t).1 - z_ap.1 = WithLp.toLp 2 (rotC hHat *ᵥ
      WithLp.ofLp (sphericalMap 1 (u τ 2) (u τ 0) - sphericalMap 1 θ_ap φ_ap)) := by
    rw [hz_t]; dsimp only [z_ap, repairedSixDApprox]; ext i
    simp only [PiLp.sub_apply, Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
  have hm_err : ‖(z t).1 - z_ap.1‖ ≤ 4 * (μ * R) := by
    rw [hm_diff, norm_rotC_mulVec hh]; exact hm_rot
  have hqap_norm := norm_repairedQApprox_le hω_pos EHat φBase hμ_abs τ
  have hθ'_ap : |θ'_ap| ≤ μ * B := by
    dsimp [θ'_ap]; rw [repairedThetaDerivApprox_def, abs_mul, abs_of_pos hμ_pos]
    exact mul_le_mul_of_nonneg_left ((abs_fin4_le_norm' _ 3).trans hqap_norm) hμ_pos.le
  have hφ'_ap : |φ'_ap| ≤ μ * (ωHat + B) := by
    dsimp [φ'_ap]; rw [repairedPhiDerivApprox_def, abs_mul, abs_of_pos hμ_pos]
    have hq1_ap : |repairedQApprox ωHat EHat φBase μ τ 1| ≤ B :=
      (abs_fin4_le_norm' _ 1).trans hqap_norm
    have hsum : |ωHat + repairedXiDeriv ωHat EHat φBase μ τ| ≤ ωHat + B :=
      (abs_add_le _ _).trans (by rw [abs_of_pos hω_pos]; exact add_le_add le_rfl hq1_ap)
    exact mul_le_mul_of_nonneg_left hsum hμ_pos.le
  have hu3_bnd : |u τ 3| ≤ μ * (B + 1) := by
    have htri := abs_sub_abs_le_abs_sub (u τ 3) θ'_ap
    have hle : μ * R ≤ μ * 1 := mul_le_mul_of_nonneg_left hR_le hμ_pos.le
    linarith [hcoord.2.2.2]
  have hu1_bnd : |u τ 1| ≤ μ * (ωHat + B + 1) := by
    have htri := abs_sub_abs_le_abs_sub (u τ 1) φ'_ap
    have hle : μ * R ≤ μ * 1 := mul_le_mul_of_nonneg_left hR_le hμ_pos.le
    linarith [hcoord.2.1]
  let x'_ex := sphericalMapDeriv (u τ 2) (u τ 3) (u τ 0) (u τ 1)
  let x'_ap := sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap
  have hv_rot : ‖x'_ex - x'_ap‖ ≤ CxrR * (μ * R) := by
    have h0 := norm_sphericalMapDeriv_sub_le (u τ 2) (u τ 3) (u τ 0) (u τ 1) θ_ap θ'_ap φ_ap φ'_ap
    have hsum_d : |u τ 3 - θ'_ap| + |u τ 1 - φ'_ap| ≤ 2 * (μ * R) := by
      linarith [hcoord.2.2.2, hcoord.2.1]
    have hsum_a : |u τ 2 - θ_ap| + |u τ 0 - φ_ap| ≤ 2 * (μ * R) := by
      linarith [hcoord.2.2.1, hcoord.1]
    have hsum_u : |u τ 3| + |u τ 1| ≤ μ * (ωHat + 2 * B + 2) := by linarith
    have hμB2 : μ * (ωHat + 2 * B + 2) ≤ 1 * (ωHat + 2 * B + 2) :=
      mul_le_mul_of_nonneg_right hμ1 (by positivity)
    calc ‖x'_ex - x'_ap‖
        ≤ 2 * (|u τ 3 - θ'_ap| + |u τ 1 - φ'_ap| +
            (|u τ 3| + |u τ 1|) * (|u τ 2 - θ_ap| + |u τ 0 - φ_ap|)) := h0
      _ ≤ 2 * (2 * (μ * R) + (μ * (ωHat + 2 * B + 2)) * (2 * (μ * R))) := by gcongr
      _ ≤ 2 * (2 * (μ * R) + (1 * (ωHat + 2 * B + 2)) * (2 * (μ * R))) := by gcongr
      _ = CxrR * (μ * R) := by dsimp [CxrR]; ring
  have hdiff_v : (z t).2 - z_ap.2 =
      scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x'_ex - x'_ap)) := by
    rw [hz_t]; dsimp only [z_ap, repairedSixDApprox]; rw [← smul_sub]; congr 1
    ext i; simp only [PiLp.sub_apply, Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
  have hdiff_sc : scale • (z t).2 - scale • z_ap.2 =
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x'_ex - x'_ap)) := by
    rw [hz_t]; dsimp only [z_ap, repairedSixDApprox]
    rw [smul_inv_smul₀ hscale_pos.ne', smul_inv_smul₀ hscale_pos.ne']
    ext i; simp only [PiLp.sub_apply, Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
  have hsc_err : ‖scale • (z t).2 - scale • z_ap.2‖ ≤ CxrR * (μ * R) := by
    rw [hdiff_sc, norm_rotC_mulVec hh]; exact hv_rot
  have hscale_eq : scale = (ηHat / αHat) * μ ^ 2 := by
    dsimp only [scale, μ]; rw [muParam_sq hαHat.le]; field_simp [hαHat.ne']
  have hv_err : ‖(z t).2 - z_ap.2‖ ≤ (αHat / ηHat) * CxrR * (R / μ) := by
    rw [hdiff_v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos),
      norm_rotC_mulVec hh]
    calc scale⁻¹ * ‖x'_ex - x'_ap‖ ≤ scale⁻¹ * (CxrR * (μ * R)) :=
          mul_le_mul_of_nonneg_left hv_rot (inv_pos.mpr hscale_pos).le
      _ = (αHat / ηHat) * CxrR * (R / μ) := by
          rw [hscale_eq]; field_simp [hαHat.ne', hηHat.ne', hμ_pos.ne']
  have hm1 : ‖(z t).1‖ = 1 := by rw [hz_t, norm_rotC_mulVec hh, norm_sphericalMap_unit]
  have hzap_eq : z_ap.1 = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap)) :=
    rfl
  have hzv_eq : (z t).2 = scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x'_ex) := by
    rw [hz_t]
  have hx'ex_eq : x'_ex = sphericalMapDeriv (u τ 2) (u τ 3) (u τ 0) (u τ 1) := rfl
  have hx'ap_eq : x'_ap = sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap := rfl
  have hfe := equatorial_fe_err_le hh D hαHat hηHat hμ_pos hscale_pos hscale_eq
    (h2.2.trans (mul_comm _ _)) hω_pos hB hm1 hzap_eq hm_err hμ1 hR hx'ex_eq hx'ap_eq hv_rot
    hθ'_ap hφ'_ap hu3_bnd hu1_bnd (by dsimp [CxrR]; positivity) hzv_eq
  exact ⟨hm_err, hsc_err, hv_err, hfe⟩

/-- Pushing `approximation_equat_short` forward onto `[0, ηHat * ε² * T]` for any 6D iLLG
solution starting at `(rotC *ᵥ sphericalMap 1 (π / 2) φBase, 0)`: gives `O(μ³)` on `m` and
`O(μ)` on `v`. -/
theorem approximation_equat_illgSixD_short
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    {D : Fin 3 → ℝ} {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    (φBase : ℝ) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (repairedMuZero ωHat EHat), ∃ C ≥ 0,
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε →
        muParam αHat ε ∈ Ioc 0 μStar →
        ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          IsILLGSixDSol (fun _ ↦ ha) D α η z →
          z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) φBase)),
            0) →
          let μ := muParam αHat ε
          let scale := ηHat * ε ^ 2
          ∀ t ∈ Icc 0 (scale * T),
            let z_ap := repairedSixDApprox hHat D αHat ηHat ε φBase t
            ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧ ‖(z t).2 - z_ap.2‖ ≤ C * μ := by
  intro ωHat EHat
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hr := rotOmega_pos hh
    have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  obtain ⟨μStar₀, ⟨hμStar₀_pos, hμStar₀_le⟩, Cq, hCq, happrox⟩ :=
    approximation_equat_short hω_pos EHat φBase hT
  let B := repairedQApproxBound ωHat EHat
  have hB : 0 ≤ B := repairedQApproxBound_nonneg hω_pos.le EHat
  let Cm : ℝ := 4 * Cq
  let Cv : ℝ := (αHat / ηHat) * (4 + 4 * (ωHat + 2 * B + 2)) * Cq
  let C : ℝ := max Cm Cv
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let μStar : ℝ := min μStar₀ (1 / (Cq + 1))
  have hμStar_pos : 0 < μStar := lt_min hμStar₀_pos (by positivity)
  refine ⟨μStar, ⟨hμStar_pos, (min_le_left _ _).trans hμStar₀_le⟩, C, hC, ?_⟩
  intro ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ z hz hz0 μ scale t ht z_ap
  have hμ_star0 : muParam αHat ε ≤ μStar₀ := hμ_le.trans (min_le_left _ _)
  have hμ_mu0 : muParam αHat ε ≤ repairedMuZero ωHat EHat := hμ_star0.trans hμStar₀_le
  have hμ1 : muParam αHat ε ≤ 1 := by
    rw [repairedMuZero_def] at hμ_mu0; exact hμ_mu0.trans (min_le_left _ _)
  have hCq_μ : Cq * muParam αHat ε ≤ 1 := by
    calc Cq * muParam αHat ε ≤ Cq * (1 / (Cq + 1)) :=
          mul_le_mul_of_nonneg_left (hμ_le.trans (min_le_right _ _)) hCq
      _ ≤ (Cq + 1) * (1 / (Cq + 1)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (show Cq + 1 ≠ 0 by linarith)
  have hR_le : Cq * muParam αHat ε ^ 2 ≤ 1 := by
    calc Cq * muParam αHat ε ^ 2 = (Cq * muParam αHat ε) * muParam αHat ε := by ring
      _ ≤ 1 * 1 := mul_le_mul hCq_μ hμ1 hμ_pos.le zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨u, hu0, hu_prop⟩ := happrox (muParam αHat ε) ⟨hμ_pos, hμ_star0⟩
  have hlift := equatorial_illgSixD_lift hh hαHat hηHat φBase h1 h2 hμ_mu0 hR_le hu0
    (fun τ hτ ↦ ⟨(hu_prop τ hτ).1, (hu_prop τ hτ).2.1, (hu_prop τ hτ).2.2.1⟩) hz hz0 t ht
  refine ⟨?_, ?_⟩
  · calc _ ≤ 4 * (muParam αHat ε * (Cq * muParam αHat ε ^ 2)) := hlift.1
      _ = Cm * muParam αHat ε ^ 3 := by dsimp [Cm]; ring
      _ ≤ C * muParam αHat ε ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left Cm Cv) (pow_nonneg hμ_pos.le 3)
  · calc _ ≤ (αHat / ηHat) * (4 + 4 * (ωHat + 2 * B + 2)) *
          ((Cq * muParam αHat ε ^ 2) / muParam αHat ε) := hlift.2.2.1
      _ = Cv * muParam αHat ε := by dsimp [Cv]; field_simp [hμ_pos.ne']
      _ ≤ C * muParam αHat ε := mul_le_mul_of_nonneg_right (le_max_right Cm Cv) hμ_pos.le

/-- Pushing `approximation_equat_long` forward onto `[0, ηHat * ε² * (T / μ)]` for any 6D iLLG
solution starting at `(rotC *ᵥ sphericalMap 1 (π / 2) φBase, 0)`: gives `O(μ²)` accuracy on `m`
and on the rescaled velocity `scale • v`, `O(1)` on `v`, and **`O(μ)` on the zero-field free energy
`freeEnergy 0 D η (z t)`**. -/
theorem approximation_equat_illgSixD_long
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    {D : Fin 3 → ℝ} {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    (φBase : ℝ) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (repairedMuZero ωHat EHat), ∃ C ≥ 0,
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε →
        muParam αHat ε ∈ Ioc 0 μStar →
        ∀ z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          IsILLGSixDSol (fun _ ↦ ha) D α η z →
          z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) φBase)),
            0) →
          let μ := muParam αHat ε
          let scale := ηHat * ε ^ 2
          ∀ t ∈ Icc 0 (scale * (T / μ)),
            let z_ap := repairedSixDApprox hHat D αHat ηHat ε φBase t
            ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 2 ∧
            ‖scale • (z t).2 - scale • z_ap.2‖ ≤ C * μ ^ 2 ∧
            ‖(z t).2 - z_ap.2‖ ≤ C ∧
            |freeEnergy 0 D η (z t) - freeEnergy 0 D η z_ap| ≤ C * μ := by
  intro ωHat EHat
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hr := rotOmega_pos hh
    have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  obtain ⟨μStar₀, ⟨hμStar₀_pos, hμStar₀_le⟩, Cq, hCq, happrox⟩ :=
    approximation_equat_long hω_pos EHat φBase hT
  let B := repairedQApproxBound ωHat EHat
  have hB : 0 ≤ B := repairedQApproxBound_nonneg hω_pos.le EHat
  let CxrR : ℝ := 4 + 4 * (ωHat + 2 * B + 2)
  let Cm : ℝ := 4 * Cq
  let Cxr : ℝ := CxrR * Cq
  let Cv : ℝ := (αHat / ηHat) * Cxr
  let Cw : ℝ := ((|D 0| + |D 1| + |D 2|) * 4 +
    (αHat / (2 * ηHat)) * (4 * (ωHat + 2 * B + 1) * CxrR)) * Cq
  let C : ℝ := max (max Cm Cxr) (max Cv Cw)
  have hC : 0 ≤ C := le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  let μStar : ℝ := min μStar₀ (1 / (Cq + 1))
  have hμStar_pos : 0 < μStar := lt_min hμStar₀_pos (by positivity)
  refine ⟨μStar, ⟨hμStar_pos, (min_le_left _ _).trans hμStar₀_le⟩, C, hC, ?_⟩
  intro ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ z hz hz0 μ scale t ht z_ap
  have hμ_star0 : muParam αHat ε ≤ μStar₀ := hμ_le.trans (min_le_left _ _)
  have hμ_mu0 : muParam αHat ε ≤ repairedMuZero ωHat EHat := hμ_star0.trans hμStar₀_le
  have hR_le : Cq * muParam αHat ε ≤ 1 := by
    calc Cq * muParam αHat ε ≤ Cq * (1 / (Cq + 1)) :=
          mul_le_mul_of_nonneg_left (hμ_le.trans (min_le_right _ _)) hCq
      _ ≤ (Cq + 1) * (1 / (Cq + 1)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (show Cq + 1 ≠ 0 by linarith)
  obtain ⟨u, hu0, hu_prop⟩ := happrox (muParam αHat ε) ⟨hμ_pos, hμ_star0⟩
  have hlift := equatorial_illgSixD_lift hh hαHat hηHat φBase h1 h2 hμ_mu0 hR_le hu0
    (fun τ hτ ↦ ⟨(hu_prop τ hτ).1, (hu_prop τ hτ).2.1, (hu_prop τ hτ).2.2.1⟩) hz hz0 t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ ≤ 4 * (muParam αHat ε * (Cq * muParam αHat ε)) := hlift.1
      _ = Cm * muParam αHat ε ^ 2 := by dsimp [Cm]; ring
      _ ≤ C * muParam αHat ε ^ 2 := mul_le_mul_of_nonneg_right
          ((le_max_left Cm Cxr).trans (le_max_left _ _)) (sq_nonneg _)
  · calc _ ≤ CxrR * (muParam αHat ε * (Cq * muParam αHat ε)) := hlift.2.1
      _ = Cxr * muParam αHat ε ^ 2 := by dsimp [Cxr]; ring
      _ ≤ C * muParam αHat ε ^ 2 := mul_le_mul_of_nonneg_right
          ((le_max_right Cm Cxr).trans (le_max_left _ _)) (sq_nonneg _)
  · calc _ ≤ (αHat / ηHat) * CxrR * ((Cq * muParam αHat ε) / muParam αHat ε) := hlift.2.2.1
      _ = Cv := by dsimp [Cv, Cxr]; field_simp [hμ_pos.ne']
      _ ≤ C := (le_max_left Cv Cw).trans (le_max_right _ _)
  · calc _ ≤ ((|D 0| + |D 1| + |D 2|) * 4 +
          (αHat / (2 * ηHat)) * (4 * (ωHat + 2 * B + 1) * CxrR)) * (Cq * muParam αHat ε) :=
          hlift.2.2.2
      _ = Cw * muParam αHat ε := by dsimp [Cw]; ring
      _ ≤ C * muParam αHat ε :=
          mul_le_mul_of_nonneg_right ((le_max_right Cv Cw).trans (le_max_right _ _)) hμ_pos.le

end SphericalAndSixDBounds

end Dynamics.InertialLLG
