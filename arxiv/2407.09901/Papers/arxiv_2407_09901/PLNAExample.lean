module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09901.Defs
public import Papers.arxiv_2407_09901.LogisticOU
public import Papers.arxiv_2407_09901.PLNA

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Non-Degenerate Two-Dimensional Coupled PLNA Example (`n = 2, N = 1`)

Constructs an explicit, non-degenerate two-dimensional coupled Kolmogorov system driven by a
single Brownian motion (`N = 1 < n = 2`, degenerate diffusion) and certifies every hypothesis and
conclusion of Section 4 (`PLNAAssumption`, `PLNASpectralData`, `thm4_1_exists_logNormal_sps`,
`cor4_1`, and `cor4_1_logNormal_hasPDF`):

- Deterministic Kolmogorov drift `f(t, x) = (x₀ (1 + x₁ - x₀), x₁ (2 - x₁))^\top`
  (`plnaExDrift`) and rank-1 relative noise `g(t, x) = (1, 1)^\top` (`plnaExNoise`), with
  period `θ = 1` and `ε₀ = ε₁ = 3`.
- Unique positive periodic log-equilibrium `ΨStar ε = (ln(3 - ε), ln(2 - ε / 2))^\top` for
  `0 ≤ ε < 3` (`plnaEx_logOrbit_sol`, `plnaEx_logOrbit_unique`).
- Explicit global positive SDE solution `(X₀, X₁)` on `MultiWienerSpace (Fin 1)` and pathwise
  uniqueness up to indistinguishability via Itô's formula (`plnaEx_global_pos_sde_sol`).
- Upper-triangular contracting monodromy (`plnaEx_monodromy_contracting`), full-rank `PLNA`
  period Gramian at `ε = 1` despite singular `det = 0` diffusion (`plnaEx_gramian_posDef`,
  `plnaEx_degenerate_noise`), and concrete positive-definite log-normal density conclusions
  (`plnaEx_cor4_1_logNormal_hasPDF`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2407_09901

/-! ### 1. Coupled 2D System Coefficients and Linearized Log-Jacobian -/

section SystemDefinitions

/-- Two-dimensional coupled Kolmogorov drift `f(t, x) = (x₀ (1 + x₁ - x₀), x₁ (2 - x₁))^\top`. -/
def plnaExDrift (_t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then x 0 * (1 + x 1 - x 0) else x 1 * (2 - x 1)

theorem plnaExDrift_def :
    plnaExDrift = fun (_ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) ↦
      if i = 0 then x 0 * (1 + x 1 - x 0) else x 1 * (2 - x 1) := by rfl

@[simp, grind =]
theorem plnaExDrift_apply (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    plnaExDrift t x i = if i = 0 then x 0 * (1 + x 1 - x 0) else x 1 * (2 - x 1) := by rfl

/-- Constant rank-1 relative noise matrix `g(t, x) = (1, 1)^\top : Matrix (Fin 2) (Fin 1) ℝ`. -/
def plnaExNoise (_t : ℝ) (_x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem plnaExNoise_def :
    plnaExNoise = fun (_ : ℝ) (_ : Fin 2 → ℝ) ↦ Matrix.of fun _ _ : Fin _ ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem plnaExNoise_apply (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) (j : Fin 1) :
    plnaExNoise t x i j = 1 := by rfl

/-- Constant periodic log-equilibrium `ΨStar ε _ = (ln(3 - ε), ln(2 - ε / 2))^\top` for `ε < 3`.
-/
def plnaExPsiStar (ε _t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.log (3 - ε) else Real.log (2 - ε / 2)

theorem plnaExPsiStar_def (ε : ℝ) :
    plnaExPsiStar ε = fun (_ : ℝ) (i : Fin 2) ↦
      if i = 0 then Real.log (3 - ε) else Real.log (2 - ε / 2) := by rfl

@[simp, grind =]
theorem plnaExPsiStar_apply (ε t : ℝ) (i : Fin 2) :
    plnaExPsiStar ε t i = if i = 0 then Real.log (3 - ε) else Real.log (2 - ε / 2) := by rfl

/-- Explicit constant PLNA log-Jacobian `D^\star = [-(3 - ε), 2 - ε / 2; 0, -(2 - ε / 2)]`. -/
def plnaExLogJac (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -(3 - ε) else 2 - ε / 2)
    else (if j = 0 then 0 else -(2 - ε / 2))

theorem plnaExLogJac_def (ε : ℝ) :
    plnaExLogJac ε = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -(3 - ε) else 2 - ε / 2)
      else (if j = 0 then 0 else -(2 - ε / 2)) := by rfl

@[simp, grind =]
theorem plnaExLogJac_apply (ε : ℝ) (i j : Fin 2) :
    plnaExLogJac ε i j =
      if i = 0 then (if j = 0 then -(3 - ε) else 2 - ε / 2)
      else (if j = 0 then 0 else -(2 - ε / 2)) := by rfl

private lemma lt_three_of_ofReal_lt_three {ε : ℝ} (h : ENNReal.ofReal ε < (3 : ℝ≥0∞)) :
    ε < 3 := by
  by_contra hle
  push Not at hle
  have hle' : (3 : ℝ≥0∞) ≤ ENNReal.ofReal ε := by simpa using ENNReal.ofReal_le_ofReal hle
  exact absurd (lt_of_lt_of_le h hle') (lt_irrefl _)

theorem plnaEx_logJacobian_eq {ε : ℝ} (hε : ε < 3) (t : ℝ) :
    plnaLogJacobian plnaExDrift plnaExNoise ε (plnaExPsiStar ε) t = plnaExLogJac ε := by
  have h3 : 0 < 3 - ε := by linarith
  have h2 : 0 < 2 - ε / 2 := by linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  rw [plnaLogJacobian_apply, spatialJacobian_apply, plnaExLogJac_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceEq, ↓reduceIte, plnaExPsiStar_apply]
  · have hfn : (fun s : ℝ ↦ logMeanODEField plnaExDrift plnaExNoise ε t
        (Function.update (plnaExPsiStar ε t) 0 s) 0) =
        fun s : ℝ ↦ (3 - ε) - Real.exp s := by
      ext s
      simp only [logMeanODEField_apply, Function.update_self, plnaExDrift_apply,
        ↓reduceIte, vecExp_apply, Function.update_of_ne h10, plnaExPsiStar_apply, h10,
        Real.exp_log h2, plnaExNoise_apply, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one, Real.exp_neg]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos s).ne', one_mul]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ (3 - ε) - Real.exp s) (-(3 - ε)) (Real.log (3 - ε)) := by
      simpa [Real.exp_log h3] using (Real.hasDerivAt_exp (Real.log (3 - ε))).const_sub (3 - ε)
    rw [hfn, hd.deriv]
  · have hfn : (fun s : ℝ ↦ logMeanODEField plnaExDrift plnaExNoise ε t
        (Function.update (plnaExPsiStar ε t) 1 s) 0) =
        fun s : ℝ ↦ 1 + Real.exp s - (3 - ε) - ε / 2 := by
      ext s
      simp only [logMeanODEField_apply, Function.update_of_ne h10.symm, plnaExPsiStar_apply,
        ↓reduceIte, plnaExDrift_apply, vecExp_apply, Function.update_self, Real.exp_neg,
        Real.exp_log h3, plnaExNoise_apply, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s - (3 - ε) - ε / 2)
        (2 - ε / 2) (Real.log (2 - ε / 2)) := by
      have hraw :=
        ((((Real.hasDerivAt_exp (Real.log (2 - ε / 2))).const_add 1).sub_const
          (3 - ε)).sub_const (ε / 2))
      simpa [Real.exp_log h2] using hraw
    rw [hfn, hd.deriv]
  · have hfn : (fun s : ℝ ↦ logMeanODEField plnaExDrift plnaExNoise ε t
        (Function.update (plnaExPsiStar ε t) 0 s) 1) =
        fun _ : ℝ ↦ (2 - ε / 2) - (2 - ε / 2) := by
      ext s
      simp only [logMeanODEField_apply, Function.update_of_ne h10, plnaExPsiStar_apply, h10,
        ↓reduceIte, plnaExDrift_apply, vecExp_apply, Real.exp_neg, Real.exp_log h2,
        plnaExNoise_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_one, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
      ring
    rw [hfn, deriv_const]
  · have hfn : (fun s : ℝ ↦ logMeanODEField plnaExDrift plnaExNoise ε t
        (Function.update (plnaExPsiStar ε t) 1 s) 1) =
        fun s : ℝ ↦ (2 - ε / 2) - Real.exp s := by
      ext s
      simp only [logMeanODEField_apply, Function.update_self, plnaExDrift_apply, h10, ↓reduceIte,
        vecExp_apply, plnaExNoise_apply, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one, Real.exp_neg]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos s).ne', one_mul]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ (2 - ε / 2) - Real.exp s)
        (-(2 - ε / 2)) (Real.log (2 - ε / 2)) := by
      simpa [Real.exp_log h2] using
        (Real.hasDerivAt_exp (Real.log (2 - ε / 2))).const_sub (2 - ε / 2)
    rw [hfn, hd.deriv]

theorem plnaEx_logJac_eq_logisticOUJac (ε : ℝ) (hε : ε < 3) :
    plnaExLogJac ε = logisticOUJac (3 - ε) (2 - ε / 2) ((3 - ε) / (2 - ε / 2)) := by
  have h3 : 3 - ε ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, plnaExLogJac_apply, ↓reduceIte,
      one_ne_zero, logisticOUJac_apply]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h3]
  · simp
  · simp

theorem plnaEx_monodromy_contracting {ε : ℝ} (hε : ε < 3) :
    IsContractingInvertible
      (fundamentalMatrix (plnaLogJacobian plnaExDrift plnaExNoise ε (plnaExPsiStar ε)) 1) := by
  have h3 : 0 < 3 - ε := by linarith
  have h2 : 0 < 2 - ε / 2 := by linarith
  have hJ : plnaLogJacobian plnaExDrift plnaExNoise ε (plnaExPsiStar ε) =
      fun _ ↦ logisticOUJac (3 - ε) (2 - ε / 2) ((3 - ε) / (2 - ε / 2)) :=
    funext fun t ↦ (plnaEx_logJacobian_eq hε t).trans (plnaEx_logJac_eq_logisticOUJac ε hε)
  rw [hJ]
  exact isContractingInvertible_logisticOUJac h3 h2 ((3 - ε) / (2 - ε / 2)) one_pos

end SystemDefinitions

/-! ### 2. Periodic Log-ODE Existence and Uniqueness (`Assumption 2.2(1)`) -/

section PeriodicLogOrbit

private lemma eq_zero_of_exp_neg_one_mul_eq {c x : ℝ} (hc : 0 < c)
    (h : Real.exp (-c * 1) * x = x) : x = 0 := by
  by_contra hne
  have hlt : Real.exp (-c * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact hlt.ne (mul_right_cancel₀ hne (by simpa only [one_mul] using h))

theorem plnaEx_logOrbit_sol {ε : ℝ} (hε : ε < 3) :
    IsPeriodicODESolOn (logMeanODEField plnaExDrift plnaExNoise ε) Set.univ 1
      (plnaExPsiStar ε) := by
  have h3 : 0 < 3 - ε := by linarith
  have h2 : 0 < 2 - ε / 2 := by linarith
  refine ⟨fun _ ↦ trivial, fun _ ↦ rfl, fun t _ ↦ ?_⟩
  have h0 : logMeanODEField plnaExDrift plnaExNoise ε t (plnaExPsiStar ε t) = 0 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [logMeanODEField_apply, plnaExPsiStar_apply, ↓reduceIte, plnaExDrift_apply,
        vecExp_apply, h10, Real.exp_neg, Real.exp_log h3, Real.exp_log h2, plnaExNoise_apply,
        one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
        mul_one, Pi.zero_apply]
      field_simp [h3.ne']
      ring
    · simp only [logMeanODEField_apply, plnaExPsiStar_apply, h10, ↓reduceIte, plnaExDrift_apply,
        vecExp_apply, Real.exp_neg, Real.exp_log h2, plnaExNoise_apply, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one, Pi.zero_apply]
      rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
      ring
  rw [h0, show plnaExPsiStar ε = fun _ i ↦
      if i = 0 then Real.log (3 - ε) else Real.log (2 - ε / 2) from rfl]
  exact hasDerivWithinAt_const t (Set.Ici 0) _

theorem plnaEx_logOrbit_unique {ε : ℝ} (hε : ε < 3)
    {Y : ℝ → Fin 2 → ℝ}
    (hY : IsPeriodicODESolOn (logMeanODEField plnaExDrift plnaExNoise ε) Set.univ 1 Y)
    {t : ℝ} (ht : 0 ≤ t) : Y t = plnaExPsiStar ε t := by
  have h3 : 0 < 3 - ε := by linarith
  have h2 : 0 < 2 - ε / 2 := by linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let w₁ : ℝ → ℝ := fun u ↦ Real.exp (-Y u 1) - (2 - ε / 2)⁻¹
  have hw₁_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w₁ (-(2 - ε / 2) * w₁ u) (Set.Ici 0) u :=
    fun u hu ↦ by
      have h1 : HasDerivWithinAt (fun s ↦ Y s 1) ((2 - ε / 2) - Real.exp (Y u 1))
          (Set.Ici 0) u := by
        let proj1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
        have hraw := proj1.hasFDerivAt.comp_hasDerivWithinAt u (hY.hasDerivWithinAt u hu)
        refine hraw.congr_deriv ?_
        simp only [proj1, ContinuousLinearMap.proj_apply, logMeanODEField_apply,
          plnaExDrift_apply, h10, ↓reduceIte, vecExp_apply, plnaExNoise_apply, one_pow,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
          mul_one, Real.exp_neg]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
        ring
      refine ((h1.neg.exp).sub_const (2 - ε / 2)⁻¹).congr_deriv ?_
      dsimp only [w₁, Pi.neg_apply]
      have hexp : Real.exp (-Y u 1) * Real.exp (Y u 1) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hinv : -(2 - ε / 2) * (2 - ε / 2)⁻¹ = -1 := by
        rw [neg_mul, mul_inv_cancel₀ h2.ne']
      calc Real.exp (-Y u 1) * -(2 - ε / 2 - Real.exp (Y u 1))
          = -(2 - ε / 2) * Real.exp (-Y u 1) + Real.exp (-Y u 1) * Real.exp (Y u 1) := by ring
        _ = -(2 - ε / 2) * (Real.exp (-Y u 1) - (2 - ε / 2)⁻¹) := by
          rw [hexp, mul_sub, hinv]; ring
  have hw₁_eq : ∀ u ∈ Set.Ici (0 : ℝ), w₁ u = Real.exp (-(2 - ε / 2) * u) * w₁ 0 := fun u hu ↦ by
    have hs := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      continuousOn_const hw₁_d (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu
    rw [hs, smul_eq_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    congr 1; congr 1; ring
  have hw₁0 : w₁ 0 = 0 := eq_zero_of_exp_neg_one_mul_eq h2 <| by
    have hp := hY.periodic 0
    simp only [zero_add] at hp
    exact (hw₁_eq 1 zero_le_one).symm.trans (by dsimp [w₁]; rw [hp])
  have hy₁_eq : ∀ u ∈ Set.Ici (0 : ℝ), Y u 1 = Real.log (2 - ε / 2) := fun u hu ↦ by
    have hinv : Real.exp (-Y u 1) = (2 - ε / 2)⁻¹ :=
      sub_eq_zero.mp ((hw₁_eq u hu).trans (by rw [hw₁0, mul_zero]))
    have hexp : Real.exp (Y u 1) = 2 - ε / 2 := by
      have := congrArg Inv.inv hinv
      simpa [Real.exp_neg] using this
    rw [← Real.log_exp (Y u 1), hexp]
  let w₀ : ℝ → ℝ := fun u ↦ Real.exp (-Y u 0) - (3 - ε)⁻¹
  have hw₀_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w₀ (-(3 - ε) * w₀ u) (Set.Ici 0) u :=
    fun u hu ↦ by
      have h0 : HasDerivWithinAt (fun s ↦ Y s 0) ((3 - ε) - Real.exp (Y u 0))
          (Set.Ici 0) u := by
        let proj0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
        have hraw := proj0.hasFDerivAt.comp_hasDerivWithinAt u (hY.hasDerivWithinAt u hu)
        refine hraw.congr_deriv ?_
        simp only [proj0, ContinuousLinearMap.proj_apply, logMeanODEField_apply,
          plnaExDrift_apply, ↓reduceIte, vecExp_apply, hy₁_eq u hu, Real.exp_log h2,
          plnaExNoise_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_one, mul_one, Real.exp_neg]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
        ring
      refine ((h0.neg.exp).sub_const (3 - ε)⁻¹).congr_deriv ?_
      dsimp only [w₀, Pi.neg_apply]
      have hexp : Real.exp (-Y u 0) * Real.exp (Y u 0) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hinv : -(3 - ε) * (3 - ε)⁻¹ = -1 := by
        rw [neg_mul, mul_inv_cancel₀ h3.ne']
      calc Real.exp (-Y u 0) * -(3 - ε - Real.exp (Y u 0))
          = -(3 - ε) * Real.exp (-Y u 0) + Real.exp (-Y u 0) * Real.exp (Y u 0) := by ring
        _ = -(3 - ε) * (Real.exp (-Y u 0) - (3 - ε)⁻¹) := by
          rw [hexp, mul_sub, hinv]; ring
  have hw₀_eq : ∀ u ∈ Set.Ici (0 : ℝ), w₀ u = Real.exp (-(3 - ε) * u) * w₀ 0 := fun u hu ↦ by
    have hs := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      continuousOn_const hw₀_d (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu
    rw [hs, smul_eq_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    congr 1; congr 1; ring
  have hw₀0 : w₀ 0 = 0 := eq_zero_of_exp_neg_one_mul_eq h3 <| by
    have hp := hY.periodic 0
    simp only [zero_add] at hp
    exact (hw₀_eq 1 zero_le_one).symm.trans (by dsimp [w₀]; rw [hp])
  have hy₀_eq : Y t 0 = Real.log (3 - ε) := by
    have hinv : Real.exp (-Y t 0) = (3 - ε)⁻¹ :=
      sub_eq_zero.mp ((hw₀_eq t ht).trans (by rw [hw₀0, mul_zero]))
    have hexp : Real.exp (Y t 0) = 3 - ε := by
      have := congrArg Inv.inv hinv
      simpa [Real.exp_neg] using this
    rw [← Real.log_exp (Y t 0), hexp]
  ext i
  fin_cases i <;> simp [hy₀_eq, hy₁_eq t ht]

end PeriodicLogOrbit

/-! ### 3. Global Positive SDE Existence and Uniqueness (`Assumption 2.2(2)`) -/

section GlobalPositiveSDE

private lemma multiWienerLocalItoIntegral_fin1_zero :
    ∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0,
      multiWienerLocalItoIntegral (fun (_ : Fin 1) _ _ ↦ (0 : ℝ)) t ω = 0 := by
  have h0 :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0).localItoIntegral_zero_indist
      (.of_forall (continuous_multiWienerCoord 0))
  filter_upwards [h0] with ω hω t
  exact Finset.sum_eq_zero fun k _ ↦ by rw [Fin.eq_zero k]; exact hω t

private lemma isMultiLocalItoProcess_integral_Ioc {κ : Type*} [Fintype κ]
    {f : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hf_pred : IsStronglyPredictable (multiWienerFiltration κ) f)
    (hf_cont : ∀ᵐ ω ∂multiWienerMeasure κ, Continuous (fun t ↦ f t ω)) :
    IsMultiLocalItoProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t, f s ω ∂nnvolume)
      (fun _ ↦ 0) f (fun _ _ _ ↦ 0) := by
  let P := multiWienerMeasure κ
  have hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiWienerLocalItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun k : κ ↦
      (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).localItoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord k))] with ω hω t
    exact Finset.sum_eq_zero fun k _ ↦ hω k t
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ f s ω) (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hf_cont] with ω hc T
    exact (hc.continuousOn (s := Set.Icc 0 T)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine ⟨isStronglyPredictable_integral_Ioc hf_pred, ?_, hf_pred, hdrift_int,
    fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  · filter_upwards [hdrift_int] with ω hi
    exact continuous_integral_Ioc_of_forall_integrable hi
  · filter_upwards [hzero] with ω hω t
    rw [hω t, zero_add, add_zero]

private lemma isMultiLocalItoProcess_linear_drift {κ : Type*} [Fintype κ] (c : ℝ) :
    IsMultiLocalItoProcess (κ := κ) (fun t _ ↦ c * (t : ℝ)) (fun _ ↦ 0) (fun _ _ ↦ c)
      (fun _ _ _ ↦ 0) := by
  let hbase := isMultiLocalItoProcess_integral_Ioc (κ := κ) (f := fun _ _ ↦ c)
    stronglyMeasurable_const (.of_forall fun _ ↦ continuous_const)
  refine hbase.congr_ae
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const.mul NNReal.continuous_coe)
    stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun ω t ↦ by
      dsimp only
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm])
    (.of_forall fun _ ↦ rfl) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)

private lemma isMultiLocalItoProcess_sq {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]; ext x; simp
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

private lemma isMultiLocalItoProcess_mul_zeroDiff
    {X Y : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ} {X₀ Y₀ : MultiWienerSpace (Fin 1) → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ} {b : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    (hY : IsMultiLocalItoProcess Y Y₀ c (fun _ _ _ ↦ 0)) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω) (fun j t ω ↦ Y t ω * b j t ω) := by
  have hpol := (((isMultiLocalItoProcess_sq (hX.add hY)).sub
    (isMultiLocalItoProcess_sq hX)).sub (isMultiLocalItoProcess_sq hY)).smul (1 / 2)
  refine hpol.congr_ae (hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X)
    ((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hY.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift))
    (fun j ↦ hY.isStronglyPredictable_X.mul
      (hX.locallyBrownianIntegrable_diff j).isStronglyPredictable)
    (.of_forall fun _ _ ↦ by dsimp [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ ↦ by dsimp [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, Fin.sum_univ_one, Fin.isValue, add_zero, zero_pow
        two_ne_zero]
      ring)
    (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply, add_zero, mul_zero]; ring)

private def plnaExZ1 (ε : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  Real.exp ((2 - ε / 2) * (t : ℝ) + Real.sqrt ε * multiWienerCoord (κ := Fin 1) 0 t ω)

private def plnaExU1 (ε x₁ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  1 + x₁ * ∫ s in Set.Ioc 0 t, plnaExZ1 ε s ω ∂nnvolume

private def plnaExX1 (ε x₁ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  x₁ * plnaExZ1 ε t ω * (plnaExU1 ε x₁ t ω)⁻¹

private def plnaExZ0 (ε x₁ : ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  Real.exp ((1 - ε / 2) * (t : ℝ) + (∫ s in Set.Ioc 0 t, plnaExX1 ε x₁ s ω ∂nnvolume) +
    Real.sqrt ε * multiWienerCoord (κ := Fin 1) 0 t ω)

private def plnaExU0 (ε : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  1 + x₀ 0 * ∫ s in Set.Ioc 0 t, plnaExZ0 ε (x₀ 1) s ω ∂nnvolume

private def plnaExX0 (ε : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  x₀ 0 * plnaExZ0 ε (x₀ 1) t ω * (plnaExU0 ε x₀ t ω)⁻¹

private lemma plnaExZ1_isMultiLocalItoProcess {ε : ℝ} (hε : 0 ≤ ε) :
    IsMultiLocalItoProcess (plnaExZ1 ε) (fun _ ↦ 1) (fun t ω ↦ 2 * plnaExZ1 ε t ω)
      (fun _ t ω ↦ Real.sqrt ε * plnaExZ1 ε t ω) := by
  let hL := (isMultiLocalItoProcess_linear_drift (κ := Fin 1) (2 - ε / 2)).add
    ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 1) 0).smul (Real.sqrt ε))
  have hcomp := hL.comp_contDiff (Real.contDiff_exp (n := 2))
  have hd1 : deriv Real.exp = Real.exp := Real.deriv_exp
  have hd2 : deriv (deriv Real.exp) = Real.exp := by rw [hd1]; exact Real.deriv_exp
  have hZ_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1)) (plnaExZ1 ε) :=
    (Real.continuous_exp.measurable.comp hL.isStronglyPredictable_X.measurable).stronglyMeasurable
  refine hcomp.congr_ae hZ_pred (hZ_pred.const_mul 2) (fun _ ↦ hZ_pred.const_mul (Real.sqrt ε))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      rw [hd2, hd1]
      simp only [Fin.sum_univ_one, Fin.isValue, Pi.add_apply, mul_one, ↓reduceIte]
      dsimp only [plnaExZ1, Pi.add_apply]
      rw [zero_add, Real.sq_sqrt hε]
      ring)
    (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      rw [Fin.eq_zero j]
      simp only [hd1, Pi.add_apply, ↓reduceIte]
      dsimp only [plnaExZ1, Pi.add_apply]
      ring)

private lemma plnaExX1_pos {ε x₁ : ℝ} (hx₁ : 0 < x₁) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
    0 < plnaExX1 ε x₁ t ω := by
  have hJ : 0 ≤ ∫ s in Set.Ioc 0 t, plnaExZ1 ε s ω ∂nnvolume :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hU : 0 < plnaExU1 ε x₁ t ω := by dsimp [plnaExU1]; positivity
  exact mul_pos (mul_pos hx₁ (Real.exp_pos _)) (inv_pos.mpr hU)

private lemma plnaExX1_isMultiLocalItoProcess {ε x₁ : ℝ} (hε : 0 ≤ ε) (hx₁ : 0 < x₁) :
    IsMultiLocalItoProcess (plnaExX1 ε x₁) (fun _ ↦ x₁)
      (fun t ω ↦ plnaExX1 ε x₁ t ω * (2 - plnaExX1 ε x₁ t ω))
      (fun _ t ω ↦ Real.sqrt ε * plnaExX1 ε x₁ t ω) := by
  have hZ := plnaExZ1_isMultiLocalItoProcess hε
  have hJ := isMultiLocalItoProcess_integral_Ioc hZ.isStronglyPredictable_X hZ.ae_continuous_X
  have hone : StronglyMeasurable[multiWienerFiltration (Fin 1) 0]
      (fun _ : MultiWienerSpace (Fin 1) ↦ (1 : ℝ)) := stronglyMeasurable_const
  have hU := (IsMultiLocalItoProcess.const (κ := Fin 1) hone).add (hJ.smul x₁)
  have hU_pos : ∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, plnaExU1 ε x₁ t ω ∈ Set.Ioi (0 : ℝ) :=
    .of_forall fun ω t ↦ by
      have hnn : 0 ≤ ∫ s in Set.Ioc 0 t, plnaExZ1 ε s ω ∂nnvolume :=
        integral_nonneg fun _ ↦ (Real.exp_pos _).le
      change (0 : ℝ) < 1 + x₁ * ∫ s in Set.Ioc 0 t, plnaExZ1 ε s ω ∂nnvolume
      positivity
  have hUinv := hU.comp_contDiffOn isOpen_Ioi
    ((contDiffOn_inv (𝕜 := ℝ) (n := 2)).mono fun _ (hx : 0 < _) ↦ hx.ne') measurable_inv hU_pos
  have hUinv_clean : IsMultiLocalItoProcess (fun t ω ↦ (plnaExU1 ε x₁ t ω)⁻¹) (fun _ ↦ 1)
      (fun t ω ↦ -((plnaExU1 ε x₁ t ω) ^ 2)⁻¹ * (x₁ * plnaExZ1 ε t ω)) (fun _ _ _ ↦ 0) := by
    have hinv_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
        (fun t ω ↦ (plnaExU1 ε x₁ t ω)⁻¹) :=
      (measurable_inv.comp hU.isStronglyPredictable_X.measurable).stronglyMeasurable
    have ha_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
        (fun t ω ↦ -((plnaExU1 ε x₁ t ω) ^ 2)⁻¹ * (x₁ * plnaExZ1 ε t ω)) :=
      (((hU.isStronglyPredictable_X.measurable.pow_const 2).inv.neg).mul
        (hZ.isStronglyPredictable_X.measurable.const_mul x₁)).stronglyMeasurable
    refine hUinv.congr_ae hinv_pred ha_pred
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simp) (fun _ ↦ ?_)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
    filter_upwards [hU_pos] with ω hω
    refine .of_forall fun s ↦ ?_
    have hs : plnaExU1 ε x₁ s ω ≠ 0 := (hω s).ne'
    have hUeq : ((fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 1)) ↦ (1 : ℝ)) +
        fun t ω ↦ x₁ * ∫ r in Set.Ioc 0 t, plnaExZ1 ε r ω ∂nnvolume) s ω =
        plnaExU1 ε x₁ s ω := rfl
    have hd1 : deriv Inv.inv (plnaExU1 ε x₁ s ω) = -((plnaExU1 ε x₁ s ω) ^ 2)⁻¹ :=
      (hasDerivAt_inv hs).deriv
    rw [hUeq, hd1]
    simp only [Pi.add_apply, zero_add, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero,
      add_zero]
  have hprod := isMultiLocalItoProcess_mul_zeroDiff (hZ.smul x₁) hUinv_clean
  refine hprod.congr_ae hprod.isStronglyPredictable_X
    (hprod.isStronglyPredictable_X.mul (stronglyMeasurable_const.sub hprod.isStronglyPredictable_X))
    (fun _ ↦ hprod.isStronglyPredictable_X.const_mul (Real.sqrt ε))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ ?_) (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      dsimp only [plnaExX1]; ring)
  filter_upwards [hU_pos] with ω hω
  refine .of_forall fun s ↦ ?_
  have hs : plnaExU1 ε x₁ s ω ≠ 0 := (hω s).ne'
  dsimp only [plnaExX1]
  field_simp [hs]
  ring

private lemma plnaExZ0_isMultiLocalItoProcess {ε x₁ : ℝ} (hε : 0 ≤ ε) (hx₁ : 0 < x₁) :
    IsMultiLocalItoProcess (plnaExZ0 ε x₁) (fun _ ↦ 1)
      (fun t ω ↦ (1 + plnaExX1 ε x₁ t ω) * plnaExZ0 ε x₁ t ω)
      (fun _ t ω ↦ Real.sqrt ε * plnaExZ0 ε x₁ t ω) := by
  have hX1 := plnaExX1_isMultiLocalItoProcess hε hx₁
  have hI1 := isMultiLocalItoProcess_integral_Ioc hX1.isStronglyPredictable_X hX1.ae_continuous_X
  let hL := ((isMultiLocalItoProcess_linear_drift (κ := Fin 1) (1 - ε / 2)).add hI1).add
    ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 1) 0).smul (Real.sqrt ε))
  have hcomp := hL.comp_contDiff (Real.contDiff_exp (n := 2))
  have hd1 : deriv Real.exp = Real.exp := Real.deriv_exp
  have hd2 : deriv (deriv Real.exp) = Real.exp := by rw [hd1]; exact Real.deriv_exp
  have hZ_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1)) (plnaExZ0 ε x₁) :=
    (Real.continuous_exp.measurable.comp hL.isStronglyPredictable_X.measurable).stronglyMeasurable
  refine hcomp.congr_ae hZ_pred
    ((stronglyMeasurable_const.add hX1.isStronglyPredictable_X).mul hZ_pred)
    (fun _ ↦ hZ_pred.const_mul (Real.sqrt ε))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      rw [hd2, hd1]
      simp only [Fin.sum_univ_one, Fin.isValue, Pi.add_apply, add_zero, zero_add, ↓reduceIte,
        mul_one]
      dsimp only [plnaExZ0, Pi.add_apply]
      rw [Real.sq_sqrt hε]
      ring)
    (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      rw [Fin.eq_zero j]
      simp only [hd1, Pi.add_apply, zero_add, ↓reduceIte]
      dsimp only [plnaExZ0, Pi.add_apply]
      ring)

private lemma plnaExX0_pos {ε : ℝ} {x₀ : Fin 2 → ℝ} (hx₀ : 0 < x₀ 0) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 1)) : 0 < plnaExX0 ε x₀ t ω := by
  have hJ : 0 ≤ ∫ s in Set.Ioc 0 t, plnaExZ0 ε (x₀ 1) s ω ∂nnvolume :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hU : 0 < plnaExU0 ε x₀ t ω := by dsimp [plnaExU0]; positivity
  exact mul_pos (mul_pos hx₀ (Real.exp_pos _)) (inv_pos.mpr hU)

private lemma plnaExX0_isMultiLocalItoProcess {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin 2 → ℝ}
    (hx₀0 : 0 < x₀ 0) (hx₀1 : 0 < x₀ 1) :
    IsMultiLocalItoProcess (plnaExX0 ε x₀) (fun _ ↦ x₀ 0)
      (fun t ω ↦ plnaExX0 ε x₀ t ω * (1 + plnaExX1 ε (x₀ 1) t ω - plnaExX0 ε x₀ t ω))
      (fun _ t ω ↦ Real.sqrt ε * plnaExX0 ε x₀ t ω) := by
  have hX1 := plnaExX1_isMultiLocalItoProcess hε hx₀1
  have hZ := plnaExZ0_isMultiLocalItoProcess hε hx₀1
  have hJ := isMultiLocalItoProcess_integral_Ioc hZ.isStronglyPredictable_X hZ.ae_continuous_X
  have hone : StronglyMeasurable[multiWienerFiltration (Fin 1) 0]
      (fun _ : MultiWienerSpace (Fin 1) ↦ (1 : ℝ)) := stronglyMeasurable_const
  have hU := (IsMultiLocalItoProcess.const (κ := Fin 1) hone).add (hJ.smul (x₀ 0))
  have hU_pos : ∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, plnaExU0 ε x₀ t ω ∈ Set.Ioi (0 : ℝ) :=
    .of_forall fun ω t ↦ by
      have hnn : 0 ≤ ∫ s in Set.Ioc 0 t, plnaExZ0 ε (x₀ 1) s ω ∂nnvolume :=
        integral_nonneg fun _ ↦ (Real.exp_pos _).le
      change (0 : ℝ) < 1 + x₀ 0 * ∫ s in Set.Ioc 0 t, plnaExZ0 ε (x₀ 1) s ω ∂nnvolume
      positivity
  have hUinv := hU.comp_contDiffOn isOpen_Ioi
    ((contDiffOn_inv (𝕜 := ℝ) (n := 2)).mono fun _ (hx : 0 < _) ↦ hx.ne') measurable_inv hU_pos
  have hUinv_clean : IsMultiLocalItoProcess (fun t ω ↦ (plnaExU0 ε x₀ t ω)⁻¹) (fun _ ↦ 1)
      (fun t ω ↦ -((plnaExU0 ε x₀ t ω) ^ 2)⁻¹ * (x₀ 0 * plnaExZ0 ε (x₀ 1) t ω))
      (fun _ _ _ ↦ 0) := by
    have hinv_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
        (fun t ω ↦ (plnaExU0 ε x₀ t ω)⁻¹) :=
      (measurable_inv.comp hU.isStronglyPredictable_X.measurable).stronglyMeasurable
    have ha_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
        (fun t ω ↦ -((plnaExU0 ε x₀ t ω) ^ 2)⁻¹ * (x₀ 0 * plnaExZ0 ε (x₀ 1) t ω)) :=
      (((hU.isStronglyPredictable_X.measurable.pow_const 2).inv.neg).mul
        (hZ.isStronglyPredictable_X.measurable.const_mul (x₀ 0))).stronglyMeasurable
    refine hUinv.congr_ae hinv_pred ha_pred
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simp) (fun _ ↦ ?_)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
    filter_upwards [hU_pos] with ω hω
    refine .of_forall fun s ↦ ?_
    have hs : plnaExU0 ε x₀ s ω ≠ 0 := (hω s).ne'
    have hUeq : ((fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 1)) ↦ (1 : ℝ)) +
        fun t ω ↦ x₀ 0 * ∫ r in Set.Ioc 0 t, plnaExZ0 ε (x₀ 1) r ω ∂nnvolume) s ω =
        plnaExU0 ε x₀ s ω := rfl
    have hd1 : deriv Inv.inv (plnaExU0 ε x₀ s ω) = -((plnaExU0 ε x₀ s ω) ^ 2)⁻¹ :=
      (hasDerivAt_inv hs).deriv
    rw [hUeq, hd1]
    simp only [Pi.add_apply, zero_add, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero,
      add_zero]
  have hprod := isMultiLocalItoProcess_mul_zeroDiff (hZ.smul (x₀ 0)) hUinv_clean
  refine hprod.congr_ae hprod.isStronglyPredictable_X
    (hprod.isStronglyPredictable_X.mul
      ((stronglyMeasurable_const.add hX1.isStronglyPredictable_X).sub
        hprod.isStronglyPredictable_X))
    (fun _ ↦ hprod.isStronglyPredictable_X.const_mul (Real.sqrt ε))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ ?_) (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      dsimp only [plnaExX0]; ring)
  filter_upwards [hU_pos] with ω hω
  refine .of_forall fun s ↦ ?_
  have hs : plnaExU0 ε x₀ s ω ≠ 0 := (hω s).ne'
  dsimp only [plnaExX0]
  field_simp [hs]
  ring

private lemma integral_Ioc_nnvolume_eq_interval_fin1 {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext s; simp [Set.mem_Ioc]
  have hinter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Ioc 0 (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ le_of_lt hx.1
  have haes : AEStronglyMeasurable g (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [TauCeti.map_coe_nnvolume]; exact hg.aestronglyMeasurable
  have hmap : ∫ s in Set.Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂nnvolume =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), g r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [← hpre, setIntegral_map measurableSet_Ioc haes
      NNReal.continuous_coe.measurable.aemeasurable]
  rw [hmap, TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

private lemma integral_Ioc_toNNReal_eq_fin1 {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ} (hu : 0 ≤ u) :
    ∫ s in Set.Ioc (0 : ℝ≥0) u.toNNReal, g (s : ℝ) ∂nnvolume = ∫ s in (0 : ℝ)..u, g s := by
  rw [integral_Ioc_nnvolume_eq_interval_fin1 hg u.toNNReal, Real.coe_toNNReal u hu]

private lemma ae_eq_of_log_sub_eq_neg_integral {y x : ℝ≥0 → ℝ}
    (hy_cont : Continuous y) (hx_cont : Continuous x)
    (hy_pos : ∀ t : ℝ≥0, 0 < y t) (hx_pos : ∀ t : ℝ≥0, 0 < x t)
    (hint : ∀ t : ℝ≥0,
      Real.log (y t) - Real.log (x t) = ∫ s in Set.Ioc 0 t, -(y s - x s) ∂nnvolume) :
    ∀ t : ℝ≥0, y t = x t := by
  let yr : ℝ → ℝ := fun u ↦ y u.toNNReal
  let xr : ℝ → ℝ := fun u ↦ x u.toNNReal
  let v : ℝ → ℝ := fun u ↦ Real.log (yr u) - Real.log (xr u)
  let w : ℝ → ℝ := fun u ↦ (v u) ^ 2
  have hyr_cont : Continuous yr := hy_cont.comp continuous_real_toNNReal
  have hxr_cont : Continuous xr := hx_cont.comp continuous_real_toNNReal
  have hv_int : ∀ u ∈ Set.Ici (0 : ℝ), v u = ∫ s in (0 : ℝ)..u, -(yr s - xr s) := fun u hu ↦ by
    have hs := hint u.toNNReal
    have hcongr : (fun s : ℝ≥0 ↦ -(y s - x s)) = fun s : ℝ≥0 ↦ -(yr (s : ℝ) - xr (s : ℝ)) := by
      ext s; simp [yr, xr]
    rw [hcongr, integral_Ioc_toNNReal_eq_fin1 (g := fun s : ℝ ↦ -(yr s - xr s))
      (hyr_cont.sub hxr_cont).neg hu] at hs
    simpa [v, yr, xr, Real.coe_toNNReal u hu] using hs
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    ((Real.continuousOn_log.comp hyr_cont.continuousOn fun u _ ↦ (hy_pos u.toNNReal).ne').sub
      (Real.continuousOn_log.comp hxr_cont.continuousOn fun u _ ↦
        (hx_pos u.toNNReal).ne')).pow 2
  have hw_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt w (2 * v u * -(yr u - xr u)) (Set.Ici 0) u := fun u hu ↦ by
    have hv_d : HasDerivWithinAt v (-(yr u - xr u)) (Set.Ici 0) u :=
      (((hyr_cont.sub hxr_cont).neg.integral_hasStrictDerivAt 0
        u).hasDerivAt.hasDerivWithinAt).congr hv_int (hv_int u hu)
    refine (hv_d.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hw_nonpos : ∀ u ∈ Set.Ioi (0 : ℝ), 2 * v u * -(yr u - xr u) ≤ 0 := fun u _ ↦ by
    have hmul_nn : 0 ≤ v u * (yr u - xr u) := by
      rcases le_total (yr u) (xr u) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.log_le_log (hy_pos u.toNNReal) hle)) (sub_nonpos.mpr hle)
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.log_le_log (hx_pos u.toNNReal) hle)) (sub_nonneg.mpr hle)
    linarith
  have hw_anti : AntitoneOn w (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hw_cont
      (f' := fun u ↦ 2 * v u * -(yr u - xr u)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ici] at hu
      exact (hw_deriv u hu.le).mono interior_subset
    · rw [interior_Ici] at hu
      exact hw_nonpos u hu
  have hv0 : v 0 = 0 :=
    (hv_int 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).trans intervalIntegral.integral_same
  intro t
  have hw_le : w (t : ℝ) ≤ w 0 := hw_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) t.2 t.2
  have hw0 : w 0 = 0 := by simp [w, hv0]
  have hw_eq0 : w (t : ℝ) = 0 := le_antisymm (hw_le.trans_eq hw0) (sq_nonneg _)
  have hv_eq0 : Real.log (y t) = Real.log (x t) :=
    sub_eq_zero.mp (by simpa [w, v, yr, xr] using (sq_eq_zero_iff.mp hw_eq0))
  exact Real.log_injOn_pos (hy_pos t) (hx_pos t) hv_eq0

private lemma isMultiLocalItoProcess_log_comp {a : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ}
    {Y : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ} {y₀ : ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hY : IsMultiLocalItoProcess Y (fun _ ↦ y₀) a (fun _ t ω ↦ Real.sqrt ε * Y t ω))
    (hY_pos : ∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, Y t ω ∈ Set.Ioi (0 : ℝ)) :
    IsMultiLocalItoProcess (fun t ω ↦ Real.log (Y t ω)) (fun _ ↦ Real.log y₀)
      (fun t ω ↦ a t ω / Y t ω - ε / 2) (fun _ _ _ ↦ Real.sqrt ε) := by
  have hlog := hY.comp_contDiffOn isOpen_Ioi
    ((Real.contDiffOn_log (n := 2)).mono fun _ (hx : 0 < _) ↦ hx.ne') Real.measurable_log hY_pos
  have hd1 : deriv Real.log = Inv.inv := funext Real.deriv_log
  have hd2 : ∀ x : ℝ, 0 < x → deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := fun x hx ↦ by
    rw [hd1]; exact (hasDerivAt_inv hx.ne').deriv
  have hlog_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
      (fun t ω ↦ Real.log (Y t ω)) :=
    (Real.measurable_log.comp hY.isStronglyPredictable_X.measurable).stronglyMeasurable
  have ha_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
      (fun t ω ↦ a t ω / Y t ω - ε / 2) :=
    ((hY.isStronglyPredictable_drift.measurable.div
      hY.isStronglyPredictable_X.measurable).stronglyMeasurable).sub stronglyMeasurable_const
  refine hlog.congr_ae hlog_pred ha_pred (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ hY_pos.mono fun ω hω ↦ .of_forall fun s ↦ ?_)
    (fun _ _ ↦ hY_pos.mono fun ω hω ↦ .of_forall fun s ↦ ?_)
  · have hs : Y s ω ≠ 0 := (hω s).ne'
    rw [hd2 _ (hω s), hd1]
    simp only [Fin.sum_univ_one, mul_pow, Real.sq_sqrt hε]
    field_simp [hs]
    ring
  · have hs : Y s ω ≠ 0 := (hω s).ne'
    rw [hd1]
    field_simp [hs]

theorem plnaEx_global_pos_sde_sol (ε : ℝ) (hε : 0 < ε) (x₀ : Fin 2 → ℝ) (hx₀ : x₀ ∈ posOrthant 2) :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → (Fin 2 → ℝ),
      IsWienerSDESol plnaExDrift (kolmogorovNoiseMatrix plnaExNoise) ε x₀ X ∧
        (∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, X t ω ∈ posOrthant 2) ∧
        ∀ Y : ℝ≥0 → MultiWienerSpace (Fin 1) → (Fin 2 → ℝ),
          IsWienerSDESol plnaExDrift (kolmogorovNoiseMatrix plnaExNoise) ε x₀ Y →
          (∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, Y t ω ∈ posOrthant 2) →
          ∀ i : Fin 2, (fun t ω ↦ Y t ω i) ≡ᵐ[multiWienerMeasure (Fin 1)] (fun t ω ↦ X t ω i) := by
  let P := multiWienerMeasure (Fin 1)
  have hx₀0 : 0 < x₀ 0 := mem_posOrthant_iff.mp hx₀ 0
  have hx₀1 : 0 < x₀ 1 := mem_posOrthant_iff.mp hx₀ 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let x₁Sol := plnaExX1 ε (x₀ 1)
  let x₀Sol := plnaExX0 ε x₀
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → Fin 2 → ℝ :=
    fun t ω i ↦ if i = 0 then x₀Sol t ω else x₁Sol t ω
  have hx₁Ito := plnaExX1_isMultiLocalItoProcess hε.le hx₀1
  have hx₀Ito := plnaExX0_isMultiLocalItoProcess hε.le hx₀0 hx₀1
  have hX_sde : IsWienerSDESol plnaExDrift (kolmogorovNoiseMatrix plnaExNoise) ε x₀ X := by
    rw [isWienerSDESol_iff]
    intro i
    fin_cases i
    · have hdrift_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
          (fun t ω ↦ plnaExDrift (t : ℝ) (X t ω) 0) := by
        have heq : (fun (t : ℝ≥0) ω ↦ plnaExDrift (t : ℝ) (X t ω) 0) =
            fun (t : ℝ≥0) ω ↦ x₀Sol t ω * (1 + x₁Sol t ω - x₀Sol t ω) := by
          ext t ω; simp [X, x₀Sol, x₁Sol]
        rw [heq]
        exact hx₀Ito.isStronglyPredictable_X.mul
          ((stronglyMeasurable_const.add hx₁Ito.isStronglyPredictable_X).sub
            hx₀Ito.isStronglyPredictable_X)
      have hdiff_pred : ∀ j : Fin 1, IsStronglyPredictable (multiWienerFiltration (Fin 1))
          (fun t ω ↦ Real.sqrt ε * kolmogorovNoiseMatrix plnaExNoise (t : ℝ) (X t ω) 0 j) := by
        intro j
        have heq : (fun (t : ℝ≥0) ω ↦
            Real.sqrt ε * kolmogorovNoiseMatrix plnaExNoise (t : ℝ) (X t ω) 0 j) =
            fun (t : ℝ≥0) ω ↦ Real.sqrt ε * x₀Sol t ω := by
          ext t ω; simp [X, x₀Sol]
        rw [heq]
        exact hx₀Ito.isStronglyPredictable_X.const_mul (Real.sqrt ε)
      exact hx₀Ito.congr_ae hx₀Ito.isStronglyPredictable_X hdrift_pred hdiff_pred
        (.of_forall fun _ _ ↦ by simp [X, x₀Sol]) (.of_forall fun _ ↦ rfl)
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [X, x₀Sol, x₁Sol])
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [X, x₀Sol])
    · have hdrift_pred : IsStronglyPredictable (multiWienerFiltration (Fin 1))
          (fun t ω ↦ plnaExDrift (t : ℝ) (X t ω) 1) := by
        have heq : (fun (t : ℝ≥0) ω ↦ plnaExDrift (t : ℝ) (X t ω) 1) =
            fun (t : ℝ≥0) ω ↦ x₁Sol t ω * (2 - x₁Sol t ω) := by
          ext t ω; simp [X, x₁Sol, h10]
        rw [heq]
        exact hx₁Ito.isStronglyPredictable_X.mul
          (stronglyMeasurable_const.sub hx₁Ito.isStronglyPredictable_X)
      have hdiff_pred : ∀ j : Fin 1, IsStronglyPredictable (multiWienerFiltration (Fin 1))
          (fun t ω ↦ Real.sqrt ε * kolmogorovNoiseMatrix plnaExNoise (t : ℝ) (X t ω) 1 j) := by
        intro j
        have heq : (fun (t : ℝ≥0) ω ↦
            Real.sqrt ε * kolmogorovNoiseMatrix plnaExNoise (t : ℝ) (X t ω) 1 j) =
            fun (t : ℝ≥0) ω ↦ Real.sqrt ε * x₁Sol t ω := by
          ext t ω; simp [X, x₁Sol, h10]
        rw [heq]
        exact hx₁Ito.isStronglyPredictable_X.const_mul (Real.sqrt ε)
      exact hx₁Ito.congr_ae hx₁Ito.isStronglyPredictable_X hdrift_pred hdiff_pred
        (.of_forall fun _ _ ↦ by simp [X, x₁Sol, h10]) (.of_forall fun _ ↦ rfl)
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [X, x₁Sol, h10])
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [X, x₁Sol, h10])
  have hX_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ posOrthant 2 :=
    .of_forall fun ω t ↦ mem_posOrthant_iff.mpr <| Fin.forall_fin_two.mpr
      ⟨by simp only [X, ↓reduceIte]; exact plnaExX0_pos hx₀0 t ω,
       by simp only [X, h10, ↓reduceIte]; exact plnaExX1_pos hx₀1 t ω⟩
  refine ⟨X, hX_sde, hX_pos, fun Y hY hY_pos ↦ ?_⟩
  have hY0 := (isWienerSDESol_iff.mp hY) 0
  have hY1 := (isWienerSDESol_iff.mp hY) 1
  have hY0_clean : IsMultiLocalItoProcess (fun t ω ↦ Y t ω 0) (fun _ ↦ x₀ 0)
      (fun t ω ↦ Y t ω 0 * (1 + Y t ω 1 - Y t ω 0))
      (fun _ t ω ↦ Real.sqrt ε * Y t ω 0) := by
    refine hY0.congr_ae hY0.isStronglyPredictable_X hY0.isStronglyPredictable_drift
      (fun _ ↦ hY0.isStronglyPredictable_X.const_mul (Real.sqrt ε))
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  have hY1_clean : IsMultiLocalItoProcess (fun t ω ↦ Y t ω 1) (fun _ ↦ x₀ 1)
      (fun t ω ↦ Y t ω 1 * (2 - Y t ω 1))
      (fun _ t ω ↦ Real.sqrt ε * Y t ω 1) := by
    refine hY1.congr_ae hY1.isStronglyPredictable_X hY1.isStronglyPredictable_drift
      (fun _ ↦ hY1.isStronglyPredictable_X.const_mul (Real.sqrt ε))
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [h10])
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  have hY0_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω 0 ∈ Set.Ioi (0 : ℝ) :=
    hY_pos.mono fun ω hω t ↦ mem_posOrthant_iff.mp (hω t) 0
  have hY1_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω 1 ∈ Set.Ioi (0 : ℝ) :=
    hY_pos.mono fun ω hω t ↦ mem_posOrthant_iff.mp (hω t) 1
  have hx₀_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x₀Sol t ω ∈ Set.Ioi (0 : ℝ) :=
    .of_forall fun ω t ↦ plnaExX0_pos hx₀0 t ω
  have hx₁_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x₁Sol t ω ∈ Set.Ioi (0 : ℝ) :=
    .of_forall fun ω t ↦ plnaExX1_pos hx₀1 t ω
  have hlogY1 := isMultiLocalItoProcess_log_comp hε.le hY1_clean hY1_pos
  have hlogX1 := isMultiLocalItoProcess_log_comp hε.le hx₁Ito hx₁_pos
  have hsub1 := hlogY1.sub hlogX1
  have h1_indist : (fun t ω ↦ Y t ω 1) ≡ᵐ[P] x₁Sol := by
    have hdiff0 : (fun (_ : Fin 1) _ _ ↦ Real.sqrt ε - Real.sqrt ε) =
        fun (_ : Fin 1) (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 1)) ↦ (0 : ℝ) := by
      ext j t ω; ring
    filter_upwards [hsub1.eq_indist, hY1.ae_continuous_X, hx₁Ito.ae_continuous_X, hY1_pos,
      multiWienerLocalItoIntegral_fin1_zero] with ω hsub hcY hcx hypos h0 t
    rw [hdiff0] at hsub
    refine ae_eq_of_log_sub_eq_neg_integral hcY hcx (fun s ↦ hypos s)
      (fun s ↦ plnaExX1_pos hx₀1 s ω) (fun s ↦ ?_) t
    have hs := hsub s
    rw [h0 s, add_zero] at hs
    simp only [Pi.sub_apply, sub_self, zero_add] at hs
    have hcongr : (fun r : ℝ≥0 ↦ (Y r ω 1 * (2 - Y r ω 1) / Y r ω 1 - ε / 2) -
        (x₁Sol r ω * (2 - x₁Sol r ω) / x₁Sol r ω - ε / 2)) =
        fun r : ℝ≥0 ↦ -(Y r ω 1 - x₁Sol r ω) := by
      ext r
      have hyr : Y r ω 1 ≠ 0 := (hypos r).ne'
      have hxr : x₁Sol r ω ≠ 0 := (plnaExX1_pos hx₀1 r ω).ne'
      field_simp [hyr, hxr]
      ring
    rw [hcongr] at hs
    exact hs
  have hlogY0 := isMultiLocalItoProcess_log_comp hε.le hY0_clean hY0_pos
  have hlogX0 := isMultiLocalItoProcess_log_comp hε.le hx₀Ito hx₀_pos
  have hsub0 := hlogY0.sub hlogX0
  have h0_indist : (fun t ω ↦ Y t ω 0) ≡ᵐ[P] x₀Sol := by
    have hdiff0 : (fun (_ : Fin 1) _ _ ↦ Real.sqrt ε - Real.sqrt ε) =
        fun (_ : Fin 1) (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 1)) ↦ (0 : ℝ) := by
      ext j t ω; ring
    filter_upwards [hsub0.eq_indist, hY0.ae_continuous_X, hx₀Ito.ae_continuous_X, hY0_pos,
      h1_indist, multiWienerLocalItoIntegral_fin1_zero] with ω hsub hcY hcx hypos h1eq h0 t
    rw [hdiff0] at hsub
    refine ae_eq_of_log_sub_eq_neg_integral hcY hcx (fun s ↦ hypos s)
      (fun s ↦ plnaExX0_pos hx₀0 s ω) (fun s ↦ ?_) t
    have hs := hsub s
    rw [h0 s, add_zero] at hs
    simp only [Pi.sub_apply, sub_self, zero_add] at hs
    have hcongr : (fun r : ℝ≥0 ↦ (Y r ω 0 * (1 + Y r ω 1 - Y r ω 0) / Y r ω 0 - ε / 2) -
        (x₀Sol r ω * (1 + x₁Sol r ω - x₀Sol r ω) / x₀Sol r ω - ε / 2)) =
        fun r : ℝ≥0 ↦ -(Y r ω 0 - x₀Sol r ω) := by
      ext r
      have hyr : Y r ω 0 ≠ 0 := (hypos r).ne'
      have hxr : x₀Sol r ω ≠ 0 := (plnaExX0_pos hx₀0 r ω).ne'
      rw [h1eq r]
      field_simp [hyr, hxr]
      ring
    rw [hcongr] at hs
    exact hs
  intro i
  fin_cases i
  · exact h0_indist.trans (.of_forall fun ω t ↦ by simp [X, x₀Sol])
  · exact h1_indist.trans (.of_forall fun ω t ↦ by simp [X, x₁Sol])

end GlobalPositiveSDE

/-! ### 4. Complete `PLNAAssumption`, Full-Rank Degenerate Gramian, and `cor4_1` Witness -/

section PLNAInstantiation

/-- Concrete non-degenerate (`n = 2, N = 1`) inhabitant of `PLNAAssumption` (`Assumption 2.2`)
with coupled upper-triangular Kolmogorov drift `plnaExDrift`, degenerate rank-1 unit relative
noise `plnaExNoise`, period `θ = 1`, and threshold `ε₀ = ε₁ = 3`. -/
theorem plnaEx_plnaAssumption :
    PLNAAssumption plnaExDrift plnaExNoise 1 (3 : ℝ≥0∞) 3 plnaExPsiStar where
  period_pos := one_pos
  eps0_pos := by norm_num
  eps1_pos := by norm_num
  drift_periodic _ _ := rfl
  noise_periodic _ _ := rfl
  log_orbit_sol _ _ hε := plnaEx_logOrbit_sol (lt_three_of_ofReal_lt_three hε)
  log_orbit_unique _ _ hε _ hY _ ht :=
    plnaEx_logOrbit_unique (lt_three_of_ofReal_lt_three hε) hY ht
  global_pos_sde_sol ε hε x₀ hx₀ := plnaEx_global_pos_sde_sol ε hε x₀ hx₀
  continuous_logJacobian ε _ hε _ := by
    rw [show plnaLogJacobian plnaExDrift plnaExNoise ε (plnaExPsiStar ε) =
        fun _ ↦ plnaExLogJac ε from funext (plnaEx_logJacobian_eq hε)]
    exact continuous_const
  continuous_logNoise ε _ _ _ := by
    rw [show plnaLogNoiseMatrix plnaExNoise (plnaExPsiStar ε) =
        fun _ ↦ Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) by
      ext t i j; simp [plnaLogNoiseMatrix_apply]]
    exact continuous_const
  monodromy_contracting ε _ hε _ := plnaEx_monodromy_contracting hε

/-- Both the state-space diffusion matrix `G_c G_c^\top` and the linearized log-diffusion matrix
`\Lambda^\star (\Lambda^\star)^\top` of `plnaExNoise` are strictly singular (`det = 0`, rank 1).
-/
theorem plnaEx_degenerate_noise (ε t : ℝ) (x : Fin 2 → ℝ) :
    (kolmogorovNoiseMatrix plnaExNoise t x *
      (kolmogorovNoiseMatrix plnaExNoise t x)ᵀ).det = 0 ∧
    (plnaLogNoiseMatrix plnaExNoise (plnaExPsiStar ε) t *
      (plnaLogNoiseMatrix plnaExNoise (plnaExPsiStar ε) t)ᵀ).det = 0 := by
  constructor
  · simp only [Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
      kolmogorovNoiseMatrix_apply, plnaExNoise_apply, Fin.sum_univ_one, Fin.isValue, mul_one]
    ring
  · simp [Matrix.det_fin_two, Matrix.mul_apply]

/-- Despite rank-1 degenerate diffusion (`N = 1 < n = 2`), the coupled drift produces a strictly
positive-definite `PLNA` period Gramian `\Upsilon(1)` at `ε = 1`. -/
theorem plnaEx_gramian_posDef :
    (plnaGramianAtPeriod plnaEx_plnaAssumption 1).PosDef := by
  let DStar := plnaLogJacobian plnaExDrift plnaExNoise 1 (plnaExPsiStar 1)
  let ΛStar := plnaLogNoiseMatrix plnaExNoise (plnaExPsiStar 1)
  have hD_eq : DStar = fun _ ↦ logisticOUJac 2 (3 / 2) (4 / 3) := funext fun t ↦ by
    rw [show DStar t = plnaLogJacobian plnaExDrift plnaExNoise 1 (plnaExPsiStar 1) t from rfl,
      plnaEx_logJacobian_eq (by norm_num : (1 : ℝ) < 3) t,
      plnaEx_logJac_eq_logisticOUJac 1 (by norm_num)]
    congr 1 <;> norm_num
  have hΛ_eq : ΛStar = fun _ ↦ Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) := by
    ext t i j; simp [ΛStar, plnaLogNoiseMatrix_apply]
  have hC : Continuous DStar := plnaEx_plnaAssumption.continuous_logJacobian 1 one_pos
    (by norm_num) (by norm_num)
  have hΓ : Continuous ΛStar := plnaEx_plnaAssumption.continuous_logNoise 1 one_pos
    (by norm_num) (by norm_num)
  have hG_pd : (diffusionGramian DStar ΛStar 1).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans (isSymm_diffusionGramian hC hΓ 1))
      fun v hv ↦ ?_
    rw [star_trivial, dotProduct_diffusionGramian_mulVec hC hΓ v 1]
    let g : ℝ → ℝ := fun s ↦
      v ⬝ᵥ (((fundamentalMatrixInv DStar s * ΛStar s) *
        (fundamentalMatrixInv DStar s * ΛStar s)ᵀ) *ᵥ v)
    have hg_cont : Continuous g := Continuous.dotProduct continuous_const
      ((continuous_diffusionIntegrand hC hΓ).matrix_mulVec continuous_const)
    have hg_sq : ∀ s : ℝ,
        g s = (((fundamentalMatrixInv DStar s * ΛStar s)ᵀ *ᵥ v) 0) ^ 2 := fun s ↦ by
      dsimp only [g]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by rw [hg_sq s]; exact sq_nonneg _
    have hpos_pt : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < g c := by
      by_contra hnot
      push Not at hnot
      have hg0 : g 0 = 0 := le_antisymm (hnot 0 ⟨le_rfl, zero_le_one⟩) (hg_nn 0)
      have hg1 : g 1 = 0 := le_antisymm (hnot 1 ⟨zero_le_one, le_rfl⟩) (hg_nn 1)
      have hrow0 : (((fundamentalMatrixInv DStar 0 * ΛStar 0)ᵀ *ᵥ v) 0) = 0 :=
        sq_eq_zero_iff.mp (by rw [← hg_sq 0, hg0])
      have hrow1 : (((fundamentalMatrixInv DStar 1 * ΛStar 1)ᵀ *ᵥ v) 0) = 0 :=
        sq_eq_zero_iff.mp (by rw [← hg_sq 1, hg1])
      have h0_sum : v 0 + v 1 = 0 := by
        simpa [fundamentalMatrixInv_zero, Matrix.one_mul, hΛ_eq, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using hrow0
      have hΦ1 : fundamentalMatrixInv DStar 1 = logisticOUFundMat 2 (3 / 2) (4 / 3) (-1) := by
        rw [hD_eq]
        exact (logisticOUFundMat_eq 2 (3 / 2) (by norm_num) (by norm_num) 1).2
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h1_sum : v 0 * (3 * Real.exp (3 / 2) - 2 * Real.exp 2) +
          v 1 * Real.exp (3 / 2) = 0 := by
        rw [hΦ1, hΛ_eq] at hrow1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, mul_one, logisticOUFundMat_apply,
          ↓reduceIte, h10] at hrow1
        ring_nf at hrow1 ⊢
        linarith
      have hv0_eq : v 0 * (2 * (Real.exp (3 / 2) - Real.exp 2)) = 0 := by
        have hv1 : v 1 = -v 0 := by linarith
        rw [hv1] at h1_sum
        linarith
      have hexp_ne : Real.exp (3 / 2) - Real.exp 2 ≠ 0 :=
        sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne
      have hv0 : v 0 = 0 := by
        rcases mul_eq_zero.mp hv0_eq with h0 | h1
        · exact h0
        · exact absurd h1 (mul_ne_zero two_ne_zero hexp_ne)
      have hv1 : v 1 = 0 := by linarith
      exact hv (by ext i; fin_cases i <;> simp [hv0, hv1])
    exact intervalIntegral.integral_pos one_pos hg_cont.continuousOn (fun s _ ↦ hg_nn s) hpos_pt
  rw [plnaGramianAtPeriod_def, plnaGramianAt_def]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_fundamentalMatrix hC 1)
      (x := diffusionGramian DStar ΛStar 1)).mpr hG_pd

/-- Complete non-vacuity certification of Section 4 (`PLNAAssumption`, `PLNASpectralData`,
`cor4_1`, and `cor4_1_logNormal_hasPDF`) on the coupled 2D degenerate-diffusion system at `ε = 1`.
-/
theorem plnaEx_cor4_1_logNormal_hasPDF :
    let hε_pos : (0 : ℝ) < 1 := one_pos
    let hε₁ : (1 : ℝ) < 3 := by norm_num
    let hε_lt : ENNReal.ofReal 1 < (3 : ℝ≥0∞) := by norm_num
    Nonempty (PLNASpectralData plnaEx_plnaAssumption hε_pos hε₁ hε_lt) ∧
    ∀ sd : PLNASpectralData plnaEx_plnaAssumption hε_pos hε₁ hε_lt,
      sd.ω = 2 ∧
      (plnaInitCov sd).PosDef ∧
      (∀ t : ℝ, 0 ≤ t → (plnaCov sd t).PosDef) ∧
      let Ω := EuclideanSpace ℝ (Fin 2) × MultiWienerSpace (Fin 1)
      let P : Measure Ω :=
        (multivariateGaussian 0 (plnaInitCov sd)).prod (multiWienerMeasure (Fin 1))
      ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
        (W : Fin 1 → ℝ≥0 → Ω → ℝ) (Y₀ : Ω → Fin 2 → ℝ)
        (hW : IsFilteredIndepPreBrownian ℱ W P),
        let Xtilde : ℝ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
          WithLp.toLp 2 (vecExp (plnaExPsiStar 1 t + linearPeriodicSDESol hW
            (plnaLogJacobian plnaExDrift plnaExNoise 1 (plnaExPsiStar 1))
            (plnaLogNoiseMatrix plnaExNoise (plnaExPsiStar 1)) Y₀ 1 t ω))
        IsPeriodicInDist P Xtilde 1 ∧
        (∀ (t : ℝ) (ω : Ω), (Xtilde t ω).ofLp ∈ posOrthant 2) ∧
        (∀ t : ℝ, 0 ≤ t →
          HasLaw (Xtilde t)
            (multivariateLogNormalMeasure (WithLp.toLp 2 (plnaExPsiStar 1 t)) (plnaCov sd t)) P ∧
          HasPDF (Xtilde t) P ∧ pdf (Xtilde t) P =ᵐ[volume]
            multivariateLogNormalPDF (WithLp.toLp 2 (plnaExPsiStar 1 t)) (plnaCov sd t) ∧
          ∀ x : EuclideanSpace ℝ (Fin 2), 0 < multivariateLogNormalPDF
            (WithLp.toLp 2 (plnaExPsiStar 1 t)) (plnaCov sd t) x ↔ x.ofLp ∈ posOrthant 2) := by
  have hε_pos : (0 : ℝ) < 1 := one_pos
  have hε₁ : (1 : ℝ) < 3 := by norm_num
  have hε_lt : ENNReal.ofReal 1 < (3 : ℝ≥0∞) := by norm_num
  refine ⟨exists_plnaSpectralData plnaEx_plnaAssumption hε_pos hε₁ hε_lt, fun sd ↦ ?_⟩
  have hH_unit : IsUnit sd.ℋ := ⟨⟨sd.ℋ, sd.ℋᵀ, sd.orth_right, sd.orth_left⟩, rfl⟩
  have hD_pd : (∑ k : Fin sd.ω, sd.lam k • diagUnit 2 (sd.μ k)).PosDef := by
    rw [← sd.spec_eq]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hH_unit
        (x := plnaGramianAtPeriod plnaEx_plnaAssumption 1)).mpr plnaEx_gramian_posDef
  have hsurj : Function.Surjective sd.μ := fun i ↦ by
    by_contra hnot
    let ei : Fin 2 → ℝ := Pi.single i 1
    have hei_ne : ei ≠ 0 := fun h0 ↦ by simpa [ei] using congrFun h0 i
    have hpos := hD_pd.dotProduct_mulVec_pos hei_ne
    have hzero : ei ⬝ᵥ ((∑ k : Fin sd.ω, sd.lam k • diagUnit 2 (sd.μ k)) *ᵥ ei) = 0 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : sd.μ k ≠ i := fun hk ↦ hnot ⟨k, hk⟩
      have hcol : diagUnit 2 (sd.μ k) *ᵥ ei = 0 := by
        ext r; simp [ei, Matrix.mulVec, dotProduct, Pi.single_apply, hne.symm]
      rw [Matrix.smul_mulVec, hcol, smul_zero, dotProduct_zero]
    rw [star_trivial, hzero] at hpos
    exact lt_irrefl 0 hpos
  have hω : sd.ω = 2 := by
    simpa using Fintype.card_of_bijective ⟨sd.strictMono_μ.injective, hsurj⟩
  obtain ⟨hS0, hSt⟩ := cor4_1 sd (Or.inl hω)
  exact ⟨hω, hS0, hSt, cor4_1_logNormal_hasPDF sd (Or.inl hω)⟩

end PLNAInstantiation

end Papers.arxiv_2407_09901
