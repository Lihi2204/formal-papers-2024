module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14617.DataAssimilation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Section 5 Constant Discrepancies

This module constructs explicit compiling counterexamples on genuine `smoothExactLinSol`
trajectories refuting the printed numerical constants in Section 5 of `arXiv:2411.14617`.

## Main declarations

* `Papers.arxiv_2411_14617.erratum_truncError_one_sixth_false`: counterexample to the printed
  $1/6$ truncation factor in Eq. (25) and Eq. (43).
* `Papers.arxiv_2411_14617.erratum_lemma2_unsquared_B_false`: counterexample to the unsquared
  norm ratio inside $B$ in Eq. (45).
* `Papers.arxiv_2411_14617.erratum_thm1_twentyFourth_false`: counterexample to the printed
  $(24\lambda_J)^{-1}$ truncation coefficient in Eq. (46) and Eq. (53).
* `Papers.arxiv_2411_14617.erratum_thm2_twentyFourth_false`: companion backward-time
  counterexample to the printed $(24\lambda_J)^{-1}$ truncation coefficient in Eq. (51).

## Source correspondence

* Eq. (25) `\label{eq:3.0013}`, Eq. (43) `\label{eq:12.006}`, Eq. (45) `\label{eq:12.0062}`,
  Eq. (46) `\label{eq:2.007}`, Eq. (51) `\label{eq:2.0087}`, Eq. (53) `\label{eq:3.055}`.

## Formalization Notes

* Eq. (25), Eq. (43):
  `erratum_truncError_one_sixth_false`.
* Eq. (45): `erratum_lemma2_unsquared_B_false`.
* Eq. (46), Eq. (53): `erratum_thm1_twentyFourth_false`.
* Eq. (51): `erratum_thm2_twentyFourth_false`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2411_14617

section LinearErrata

private def lpCastVolErr {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastVolErr {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastVolErr h f) n = mFourierCoeff f n := by subst h; rfl

private def torusFourierReprErr : TorusL2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastVolErr (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2))).trans
    mFourierBasis.repr

private theorem torusFourierReprErr_apply (f : TorusL2) (k : Fin 2 → ℤ) :
    torusFourierReprErr f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVolErr _ f k)

private lemma hasSum_sq_mFourierCoeff_err (f : TorusL2) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (torusFourierReprErr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  exact h.congr_fun fun k ↦ by rw [torusFourierReprErr_apply]

private lemma norm_mFourierCoeff_le_norm_err (f : TorusL2) (k : Fin 2 → ℤ) :
    ‖mFourierCoeff f k‖ ≤ ‖f‖ := by
  have hs := hasSum_sq_mFourierCoeff_err f
  have hle : ‖mFourierCoeff f k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum k fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (mFourierCoeff f k), norm_nonneg f]

private lemma norm_eq_single_mode_err {f : TorusL2} {k₀ : Fin 2 → ℤ}
    (hzero : ∀ k : Fin 2 → ℤ, k ≠ k₀ → mFourierCoeff f k = 0) :
    ‖f‖ = ‖mFourierCoeff f k₀‖ := by
  have hs := hasSum_sq_mFourierCoeff_err f
  have hite : (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) =
      fun k ↦ if k = k₀ then ‖mFourierCoeff f k₀‖ ^ 2 else 0 := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk, hzero k hk]
  rw [hite] at hs
  have hsq : ‖f‖ ^ 2 = ‖mFourierCoeff f k₀‖ ^ 2 :=
    hs.unique (hasSum_ite_eq k₀ (‖mFourierCoeff f k₀‖ ^ 2))
  nlinarith [norm_nonneg f, norm_nonneg (mFourierCoeff f k₀)]

private def modalEvalCLMErr (k : Fin 2 → ℤ) : TorusL2 →L[ℝ] ℂ :=
  ((lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 2 k).comp
    torusFourierReprErr.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ

private lemma modalEvalCLMErr_apply (k : Fin 2 → ℤ) (f : TorusL2) :
    modalEvalCLMErr k f = mFourierCoeff f k :=
  torusFourierReprErr_apply f k

private lemma iteratedDerivWithin_linOp_cexp_err {ν a b T : ℝ} (hT : 0 < T)
    (k : Fin 2 → ℤ) (c₀ : ℂ) :
    ∀ (m : ℕ) (r : ℝ), r ∈ Set.Icc 0 T →
      iteratedDerivWithin m (fun s : ℝ ↦
          Complex.exp (linOpSymbol ν a b k * (s : ℂ)) * c₀) (Set.Icc 0 T) r =
        linOpSymbol ν a b k ^ m * Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * c₀
  | 0, _, _ => by simp [iteratedDerivWithin_zero]
  | m + 1, r, hr => by
      have hcexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (linOpSymbol ν a b k * (s : ℂ)))
          (linOpSymbol ν a b k * Complex.exp (linOpSymbol ν a b k * (r : ℂ))) r := by
        have h1 : HasDerivAt (fun s : ℝ ↦ linOpSymbol ν a b k * (s : ℂ))
            (linOpSymbol ν a b k * 1) r :=
          (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (linOpSymbol ν a b k)
        rw [mul_one] at h1
        simpa only [mul_comm (Complex.exp _)] using h1.cexp
      have hd : HasDerivAt (fun s : ℝ ↦ linOpSymbol ν a b k ^ m *
            Complex.exp (linOpSymbol ν a b k * (s : ℂ)) * c₀)
          (linOpSymbol ν a b k ^ (m + 1) *
            Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * c₀) r := by
        have h2 := (hcexp.const_mul (linOpSymbol ν a b k ^ m)).mul_const c₀
        rw [show linOpSymbol ν a b k ^ m *
            (linOpSymbol ν a b k * Complex.exp (linOpSymbol ν a b k * (r : ℂ))) * c₀ =
            linOpSymbol ν a b k ^ (m + 1) *
              Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * c₀ by rw [pow_succ']; ring] at h2
        exact h2
      rw [iteratedDerivWithin_succ]
      exact (hd.hasDerivWithinAt.congr
        (fun s hs ↦ iteratedDerivWithin_linOp_cexp_err hT k c₀ m s hs)
        (iteratedDerivWithin_linOp_cexp_err hT k c₀ m r hr)).derivWithin (uniqueDiffOn_Icc hT r hr)

private lemma mFourierCoeff_thirdDeriv_single_mode_err {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin 2 → ℤ) :
    let S := smoothExactLinSol a b p hν hT (mFourier k₀)
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
    mFourierCoeff (S.thirdDeriv t) k =
      linOpSymbol ν a b k ^ 3 * Complex.exp (linOpSymbol ν a b k * (t : ℂ)) *
        mFourierCoeff S.initVal k := by
  intro S
  have hcomp : modalEvalCLMErr k (S.thirdDeriv t) =
      iteratedDerivWithin 3 (modalEvalCLMErr k ∘ S.traj) (Set.Icc 0 T) t := by
    rw [ExactLinSol.thirdDeriv_def, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin,
      (modalEvalCLMErr k).iteratedFDerivWithin_comp_left (S.contDiffOn_traj t ht)
        (uniqueDiffOn_Icc hT) ht (by simp)]
    rfl
  rw [← modalEvalCLMErr_apply k (S.thirdDeriv t), hcomp]
  have hfun : Set.EqOn (modalEvalCLMErr k ∘ S.traj)
      (fun r : ℝ ↦ Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * mFourierCoeff S.initVal k)
      (Set.Icc 0 T) := fun r hr ↦ by
    dsimp [Function.comp_def]
    rw [modalEvalCLMErr_apply, S.modal_eq r hr k]
  rw [iteratedDerivWithin_congr hfun ht]
  exact iteratedDerivWithin_linOp_cexp_err hT k (mFourierCoeff S.initVal k) 3 t ht

private lemma mFourierCoeff_smoothExactLinSol_single_mode_err {ν a b p T : ℝ} (hν : 0 ≤ ν)
    (hT : 0 < T) (k₀ : Fin 2 → ℤ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin 2 → ℤ) :
    mFourierCoeff
        ((smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).traj t) k =
      if k = k₀ then Complex.exp (linOpSymbol ν a b k₀ * (t : ℂ)) else 0 := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  rw [S.modal_eq t ht k, smoothExactLinSol_initVal, mFourierCoeff_smoothToL2,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hk : k = k₀
  · subst hk; simp
  · simp [hk]

private lemma norm_cexp_linOpSymbol_eq_err {ν a b : ℝ} (k : Fin 2 → ℤ) (t : ℝ) :
    ‖Complex.exp (linOpSymbol ν a b k * (t : ℂ))‖ = Real.exp (-eigenval ν k * t) := by
  rw [Complex.norm_exp, Complex.mul_re, ofReal_re, ofReal_im, re_linOpSymbol, mul_zero, sub_zero]

private lemma supL2Norm_single_mode_decay_err {ν a b T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) (c : ℂ) {F : ℝ → TorusL2}
    (hbdd : BddAbove ((fun t ↦ ‖F t‖) '' Set.Icc 0 T))
    (hF : ∀ s ∈ Set.Icc 0 T, ∀ k : Fin 2 → ℤ,
      mFourierCoeff (F s) k =
        if k = k₀ then c * Complex.exp (linOpSymbol ν a b k₀ * (s : ℂ)) else 0) :
    supL2Norm T F = ‖c‖ := by
  have hnorm_s : ∀ s ∈ Set.Icc 0 T, ‖F s‖ = ‖c‖ * Real.exp (-eigenval ν k₀ * s) :=
    fun s hs ↦ by
      have hz : ∀ k : Fin 2 → ℤ, k ≠ k₀ → mFourierCoeff (F s) k = 0 := fun k hk ↦ by
        simp [hF s hs k, hk]
      rw [norm_eq_single_mode_err hz, hF s hs k₀]
      simp only [↓reduceIte, norm_mul, norm_cexp_linOpSymbol_eq_err]
  rw [supL2Norm_def]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le (fun y hy ↦ ?_) (norm_nonneg c)
    obtain ⟨s, hs, rfl⟩ := hy
    dsimp only
    rw [hnorm_s s hs]
    have hexp : Real.exp (-eigenval ν k₀ * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [eigenval_nonneg hν k₀, hs.1]
    exact mul_le_of_le_one_right (norm_nonneg c) hexp
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hle := norm_le_supL2Norm hbdd h0
    rw [supL2Norm_def] at hle
    simpa [hnorm_s 0 h0] using hle

private lemma supL2Norm_powerOp_single_mode_err {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) :
    supL2Norm T (fun s ↦ powerOp ν p
        ((smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).traj s)) =
      powerSymbol ν p k₀ := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have heq := supL2Norm_single_mode_decay_err (a := a) (b := b) hν hT k₀ (powerSymbol ν p k₀ : ℂ)
    S.bdd_powerOp fun s hs k ↦ by
      rw [mFourierCoeff_powerOp (S.in_powerOp s hs) k,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν hT k₀ hs k]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (powerSymbol_nonneg p hν k₀)] using heq

private lemma supL2Norm_powerLinOp_single_mode_err {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) :
    supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b
        ((smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).traj s))) =
      powerSymbol ν p k₀ * ‖linOpSymbol ν a b k₀‖ := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have heq := supL2Norm_single_mode_decay_err (a := a) (b := b) hν hT k₀
    ((powerSymbol ν p k₀ : ℂ) * linOpSymbol ν a b k₀) S.bdd_powerLinOp fun s hs k ↦ by
      rw [mFourierCoeff_powerOp (S.in_powerLinOp s hs) k, mFourierCoeff_linOp (S.in_linOp s hs) k,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν hT k₀ hs k]
      by_cases hk : k = k₀
      · subst hk; simp [mul_assoc]
      · simp [hk]
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (powerSymbol_nonneg p hν k₀)] using heq

private lemma supL2Norm_thirdDeriv_single_mode_err {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) :
    supL2Norm T
        (smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).thirdDeriv =
      ‖linOpSymbol ν a b k₀‖ ^ 3 := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have hbdd : BddAbove ((fun t ↦ ‖S.thirdDeriv t‖) '' Set.Icc 0 T) := by
    simpa only [ExactLinSol.thirdDeriv_def] using S.bdd_thirdDeriv
  have heq := supL2Norm_single_mode_decay_err (a := a) (b := b) hν hT k₀ (linOpSymbol ν a b k₀ ^ 3)
    (F := S.thirdDeriv) hbdd fun s hs k ↦ by
      rw [mFourierCoeff_thirdDeriv_single_mode_err hν hT k₀ hs k, smoothExactLinSol_initVal,
        mFourierCoeff_smoothToL2, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
  simpa [norm_pow] using heq

private lemma two_mul_norm_vec2_fst_snd_le (W : Vec2L2) (k : Fin 2 → ℤ) :
    Real.sqrt (‖mFourierCoeff W.fst k‖ ^ 2 + ‖mFourierCoeff W.snd k‖ ^ 2) ≤ ‖W‖ := by
  have h1 := norm_mFourierCoeff_le_norm_err W.fst k
  have h2 := norm_mFourierCoeff_le_norm_err W.snd k
  have hsq : ‖mFourierCoeff W.fst k‖ ^ 2 + ‖mFourierCoeff W.snd k‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [vec2L2_norm_sq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg W, hsq⟩

private lemma norm_mFourierCoeff_sub_of_real {f g : TorusL2} {k : Fin 2 → ℤ} {a b : ℝ}
    (hf : mFourierCoeff f k = (a : ℂ)) (hg : mFourierCoeff g k = (b : ℂ)) (hab : 0 < b - a) :
    ‖mFourierCoeff (f - g) k‖ = b - a := by
  rw [← torusFourierReprErr_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, torusFourierReprErr_apply,
    torusFourierReprErr_apply, hf, hg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_pos hab]

private lemma erratum1_real_ineq {y : ℝ} (hy_lo : 0.39476 < y) (hy_hi : y < 0.39479) :
    0.012 < 1 - Real.exp (-2 * y) - 2 * y * Real.exp (-y) := by
  have hy_pos : 0 < y := by linarith only [hy_lo]
  have h_abs1 : |(-y)| = y := (abs_neg y).trans (abs_of_pos hy_pos)
  have h_abs2 : |-(2 * y)| = 2 * y :=
    (abs_neg (2 * y)).trans (abs_of_pos (by linarith only [hy_pos]))
  have hexp1 :=
    Real.exp_bound (x := -y) (by rw [h_abs1]; linarith only [hy_hi]) (n := 6) (by norm_num)
  have hexp2 :=
    Real.exp_bound (x := -(2 * y)) (by rw [h_abs2]; linarith only [hy_hi]) (n := 6) (by norm_num)
  have hsum1 : ∑ m ∈ Finset.range 6, (-y) ^ m / (m.factorial : ℝ) =
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  have hsum2 : ∑ m ∈ Finset.range 6, (-(2 * y)) ^ m / (m.factorial : ℝ) =
      1 - 2 * y + 2 * y ^ 2 - 4 * y ^ 3 / 3 + 2 * y ^ 4 / 3 - 4 * y ^ 5 / 15 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum1, h_abs1] at hexp1
  rw [hsum2, h_abs2] at hexp2
  norm_num [Nat.factorial] at hexp1 hexp2
  have he1 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 +
      y ^ 6 * (7 / 4320) := by
    have h := (abs_le.mp hexp1).2; linarith only [h]
  have he2 : Real.exp (-2 * y) ≤ 1 - 2 * y + 2 * y ^ 2 - 4 * y ^ 3 / 3 + 2 * y ^ 4 / 3 -
      4 * y ^ 5 / 15 + (2 * y) ^ 6 * (7 / 4320) := by
    have h := (abs_le.mp hexp2).2
    rw [show (-2 : ℝ) * y = -(2 * y) by ring]
    linarith only [h]
  have hp2 : y ^ 2 ≤ 0.39479 ^ 2 := pow_le_pow_left₀ hy_pos.le hy_hi.le 2
  have hp3 : 0.39476 ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy_lo.le 3
  have hp4 : y ^ 4 ≤ 0.39479 ^ 4 := pow_le_pow_left₀ hy_pos.le hy_hi.le 4
  have hp5 : 0.39476 ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy_lo.le 5
  have hp6 : y ^ 6 ≤ 0.39479 ^ 6 := pow_le_pow_left₀ hy_pos.le hy_hi.le 6
  have h1_le : Real.exp (-y) ≤ 0.674 := by linarith only [he1, hy_lo, hp2, hp3, hp4, hp5, hp6]
  have h2_le : Real.exp (-2 * y) ≤ 0.4544 := by linarith only [he2, hy_lo, hp2, hp3, hp4, hp5, hp6]
  have hmul : 2 * y * Real.exp (-y) ≤ 2 * 0.39479 * 0.674 :=
    by nlinarith only [hy_pos, hy_hi, h1_le, Real.exp_pos (-y)]
  linarith only [h2_le, hmul]

/-- Counterexample to the printed $1/6$ truncation factor in Eq. (25) and
Eq. (43) of `arXiv:2411.14617`, which state $\|\tau^n\|_2 \le
(1/6)|\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}$. On the genuine single-mode exact linear solution
with $\nu = 1$, $a = 1$, $b = 1$, $p = 2$, $J = 1$, $T = 1$, $\Delta t = 1/200$, $N = 199$,
$n = 1$, and $\omega_0 = e^{2\pi i (x - y)}$, all hypotheses hold and
$\|\tau^1\|_2 > \frac{1}{6}|\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}$. -/
theorem erratum_truncError_one_sixth_false :
    ∃ (ν a b p T dt : ℝ) (J N n : ℕ) (S : ExactLinSol ν a b p T),
      0 < ν ∧ 0 < T ∧ 0 < a ∧ 0 < b ∧ 1 < p ∧ 0 < J ∧
        (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
        (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k) ∧
        1 ≤ n ∧ n ≤ N ∧ T = ((N : ℝ) + 1) * |dt| ∧
        leapfrogTime T dt (n - 1) ∈ Set.Icc 0 T ∧ leapfrogTime T dt (n + 1) ∈ Set.Icc 0 T ∧
        (1 / 6 : ℝ) * |dt| ^ 3 * supL2Norm T S.thirdDeriv < ‖truncError S dt n‖ := by
  let k₁ : Fin 2 → ℤ := ![1, -1]
  have hν : (0 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 1 := by norm_num
  have hJ_pos : (0 : ℕ) < 1 := by norm_num
  have hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ ((1 : ℕ) : ℝ) →
        ‖linOpSymbol 1 1 1 k‖ ≤ 2 * lambdaJ 1 1) ∧
      (∀ k : Fin 2 → ℤ, ((1 : ℕ) : ℝ) < freqNormSq k →
        ‖linOpSymbol 1 1 1 k‖ ≤ 2 * eigenval 1 k) := by
    refine linOpSymbol_le_of_advection_bound hν hJ_pos ?_
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    norm_num; nlinarith
  let S := smoothExactLinSol (ν := 1) 1 1 2 hν.le hT (mFourier k₁)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₁)
  refine ⟨1, 1, 1, 2, 1, 1 / 200, 1, 199, 1, S, hν, hT, by norm_num, by norm_num,
    by norm_num, hJ_pos, hJ.1, hJ.2, le_rfl, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [leapfrogTime_of_nonneg 1 (by norm_num)]; norm_num
  · rw [leapfrogTime_of_nonneg 1 (by norm_num)]; norm_num
  · have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have heig : eigenval 1 k₁ = 8 * Real.pi ^ 2 := by
      rw [eigenval_def, freqNormSq_def]; simp [k₁]; ring
    have hg : linOpSymbol 1 1 1 k₁ = ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [re_linOpSymbol, heig, ofReal_re]
      · rw [im_linOpSymbol, ofReal_im]; simp [k₁]
    have hnorm_g : ‖linOpSymbol 1 1 1 k₁‖ = 8 * Real.pi ^ 2 := by
      rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hsup3 : supL2Norm 1 S.thirdDeriv = (8 * Real.pi ^ 2) ^ 3 := by
      rw [supL2Norm_thirdDeriv_single_mode_err hν.le hT k₁, hnorm_g]
    have ht0 : leapfrogTime 1 (1 / 200) 0 ∈ Set.Icc 0 (1 : ℝ) := by
      rw [leapfrogTime_of_nonneg 1 (by norm_num)]; norm_num
    have ht1 : leapfrogTime 1 (1 / 200) 1 ∈ Set.Icc 0 (1 : ℝ) := by
      rw [leapfrogTime_of_nonneg 1 (by norm_num)]; norm_num
    have ht2 : leapfrogTime 1 (1 / 200) 2 ∈ Set.Icc 0 (1 : ℝ) := by
      rw [leapfrogTime_of_nonneg 1 (by norm_num)]; norm_num
    have hsub : mFourierCoeff (truncError S (1 / 200) 1) k₁ =
        mFourierCoeff (S.traj (leapfrogTime 1 (1 / 200) 2)) k₁ -
          (mFourierCoeff (S.traj (leapfrogTime 1 (1 / 200) 0)) k₁ +
            2 * ((1 / 200 : ℝ) : ℂ) *
              mFourierCoeff (linOp 1 1 1 (S.traj (leapfrogTime 1 (1 / 200) 1))) k₁) := by
      rw [truncError_def, ← torusFourierReprErr_apply, map_sub, map_add, map_smul, lp.coeFn_sub,
        lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        torusFourierReprErr_apply, torusFourierReprErr_apply, torusFourierReprErr_apply]
    rw [mFourierCoeff_linOp (S.in_linOp _ ht1) k₁,
      mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ ht0 k₁,
      mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ ht1 k₁,
      mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ ht2 k₁, hg,
      leapfrogTime_of_nonneg 1 (by norm_num), leapfrogTime_of_nonneg 1 (by norm_num),
      leapfrogTime_of_nonneg 1 (by norm_num)] at hsub
    simp only [↓reduceIte] at hsub
    set y : ℝ := Real.pi ^ 2 / 25
    have hy_lo : 0.39476 < y := by dsimp [y]; nlinarith only [hpi_lo, Real.pi_pos]
    have hy_hi : y < 0.39479 := by dsimp [y]; nlinarith only [hpi_hi, Real.pi_pos]
    have htau_real : mFourierCoeff (truncError S (1 / 200) 1) k₁ =
        ((Real.exp (-2 * y) - 1 + 2 * y * Real.exp (-y) : ℝ) : ℂ) := by
      rw [hsub]
      simp only [Nat.cast_zero, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero,
        Nat.cast_one, one_mul, Nat.cast_ofNat]
      have harg1 : ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) * (((1 / 200 : ℝ)) : ℂ) = ((-y : ℝ) : ℂ) := by
        dsimp [y]; push_cast; ring
      have harg2 : ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) *
          (((2 * (1 / 200) : ℝ)) : ℂ) = ((-2 * y : ℝ) : ℂ) := by
        dsimp [y]; push_cast; ring
      rw [show ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) * ((2 * (1 / 200) : ℝ) : ℂ) =
          ((-2 * y : ℝ) : ℂ) from harg2,
        harg1, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      dsimp [y]; push_cast; ring
    have hy_neg_val := erratum1_real_ineq hy_lo hy_hi
    have hnorm_tau : 0.012 < ‖truncError S (1 / 200) 1‖ := by
      have h1 := norm_mFourierCoeff_le_norm_err (truncError S (1 / 200) 1) k₁
      rw [htau_real, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith only [hy_neg_val])] at h1
      linarith only [h1, hy_neg_val]
    have hrhs_lt : (1 / 6 : ℝ) * |(1 / 200 : ℝ)| ^ 3 * supL2Norm 1 S.thirdDeriv < 0.011 := by
      rw [hsup3, abs_of_pos (by norm_num)]
      have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith only [hpi_lo, hpi_hi]
      have h3 : (8 * Real.pi ^ 2) ^ 3 < (8 * 3.1416 ^ 2) ^ 3 :=
        pow_lt_pow_left₀ (by linarith only [hpi2]) (by positivity) (by norm_num)
      linarith only [h3]
    linarith only [hnorm_tau, hrhs_lt]

/-- Counterexample to the unsquared norm ratio inside $B$ in Eq. (45) of
`arXiv:2411.14617`. On the genuine advection-dominated single-mode exact linear solution with
$\nu = 1$, $a = 100$, $b = 1$, $p = 2$, $J = 1000$, $\gamma = 4 \lambda_J^{1-p}$, $T = 1/100$,
$\Delta t = 1/200$, $N = 1$, $n = 1$, and $\omega_0 = e^{2\pi i x}$, all hypotheses of Lemmas 1–2
hold, $|||P\omega|||_{2,\infty} > 0$, and
$\|G V^1 - \Lambda G V^1\|_2 > \gamma B_{\mathrm{paper}} \sqrt{3} |\Delta t|
|||P\omega|||_{2,\infty}$. -/
theorem erratum_lemma2_unsquared_B_false :
    ∃ (ν a b p T dt γ : ℝ) (J N n : ℕ) (hν : 0 < ν)
      (hγ_pos : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (S : ExactLinSol ν a b p T),
      0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < J ∧ γ = 4 * (lambdaJ ν J) ^ (1 - p) ∧
        (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
        (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k) ∧
        1 ≤ n ∧ n ≤ N ∧ T = ((N : ℝ) + 1) * |dt| ∧
        leapfrogTime T dt (n - 1) ∈ Set.Icc 0 T ∧ leapfrogTime T dt n ∈ Set.Icc 0 T ∧
        0 < supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) ∧
        γ * paperB ν a b p T dt S * Real.sqrt 3 * |dt| *
            supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) <
          ‖gVecApply ν dt a b (exactLeapfrogVec S dt n) -
            lambdaGOp ν γ dt p a b hν hγ_pos hdt hp (exactLeapfrogVec S dt n)‖ := by
  let k₀ : Fin 2 → ℤ := ![1, 0]
  have hν : (0 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 1 / 100 := by norm_num
  have hp : (1 : ℝ) < 2 := by norm_num
  have hJ_pos : (0 : ℕ) < 1000 := by norm_num
  have hdt : (1 / 200 : ℝ) ≠ 0 := by norm_num
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  let γ : ℝ := 4 * (lambdaJ 1 1000) ^ (1 - (2 : ℝ))
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamJ_pos _)
  have hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ ((1000 : ℕ) : ℝ) →
        ‖linOpSymbol 1 100 1 k‖ ≤ 2 * lambdaJ 1 1000) ∧
      (∀ k : Fin 2 → ℤ, ((1000 : ℕ) : ℝ) < freqNormSq k →
        ‖linOpSymbol 1 100 1 k‖ ≤ 2 * eigenval 1 k) := by
    refine linOpSymbol_le_of_advection_bound hν hJ_pos ?_
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    norm_num; nlinarith
  let S := smoothExactLinSol (ν := 1) 100 1 2 hν.le hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have heig0 : eigenval 1 k₀ = 4 * Real.pi ^ 2 := by
    rw [eigenval_def, freqNormSq_def]; simp [k₀]
  have hpow0 : powerSymbol 1 2 k₀ = 16 * Real.pi ^ 4 := by
    rw [powerSymbol_def, heig0]; norm_num; ring
  have hsupPw : supL2Norm (1 / 100) (fun s ↦ powerOp 1 2 (S.traj s)) = 16 * Real.pi ^ 4 := by
    rw [supL2Norm_powerOp_single_mode_err hν.le hT k₀, hpow0]
  have hg0 : linOpSymbol 1 100 1 k₀ = -(4 * Real.pi ^ 2 : ℂ) - 200 * Real.pi * Complex.I := by
    rw [linOpSymbol_def, heig0]
    simp only [k₀, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
      mul_one, mul_zero, add_zero, ofReal_mul, ofReal_ofNat, ofReal_pow]
    ring
  have hnorm_g0_sq : ‖linOpSymbol 1 100 1 k₀‖ ^ 2 = 16 * Real.pi ^ 4 + 40000 * Real.pi ^ 2 := by
    rw [norm_sq_linOpSymbol, heig0]
    simp only [k₀, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
      mul_one, mul_zero, add_zero]
    ring
  have hsupPLw : supL2Norm (1 / 100) (fun s ↦ powerOp 1 2 (linOp 1 100 1 (S.traj s))) =
      16 * Real.pi ^ 4 * ‖linOpSymbol 1 100 1 k₀‖ := by
    rw [supL2Norm_powerLinOp_single_mode_err hν.le hT k₀, hpow0]
  refine ⟨1, 100, 1, 2, 1 / 100, 1 / 200, γ, 1000, 1, 1, hν, hγ_pos, hdt, hp, S, hT,
    by norm_num, by norm_num, hJ_pos, rfl, hJ.1, hJ.2, le_rfl, le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [leapfrogTime_of_nonneg _ (by norm_num)]; norm_num
  · rw [leapfrogTime_of_nonneg _ (by norm_num)]; norm_num
  · rw [hsupPw]; positivity
  · have ht1 : leapfrogTime (1 / 100) (1 / 200) 1 ∈ Set.Icc 0 (1 / 100 : ℝ) := by
      rw [leapfrogTime_of_nonneg _ (by norm_num)]; norm_num
    have ht0 : leapfrogTime (1 / 100) (1 / 200) 0 ∈ Set.Icc 0 (1 / 100 : ℝ) := by
      rw [leapfrogTime_of_nonneg _ (by norm_num)]; norm_num
    set V1 := exactLeapfrogVec S (1 / 200) 1
    set GV := gVecApply 1 (1 / 200) 100 1 V1
    set LGV := lambdaGOp 1 γ (1 / 200) 2 100 1 hν hγ_pos hdt hp V1
    have hGV_eq : LGV = lambdaOp 1 γ (1 / 200) 2 hν.le hγ_pos.le GV :=
      (lambdaOp_gVecApply_eq_lambdaGOp 1 γ (1 / 200) 2 100 1 hν hγ_pos hdt hp V1
        ((exactLeapfrogVec_snd S (1 / 200) 1).symm ▸ S.in_linOp _ ht1)).symm
    set σ := smoothSymbol 1 γ (1 / 200) 2 k₀
    have hcoeff_snd : mFourierCoeff (GV - LGV).snd k₀ =
        ((1 - σ : ℝ) : ℂ) * mFourierCoeff GV.snd k₀ := by
      rw [WithLp.sub_snd, ← torusFourierReprErr_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
        torusFourierReprErr_apply, torusFourierReprErr_apply, hGV_eq, lambdaOp_snd,
        mFourierCoeff_smoothOp]
      push_cast; ring
    have hGV_snd : mFourierCoeff GV.snd k₀ =
        1 + 2 * ((1 / 200 : ℝ) : ℂ) * linOpSymbol 1 100 1 k₀ *
          Complex.exp (linOpSymbol 1 100 1 k₀ * ((1 / 200 : ℝ) : ℂ)) := by
      rw [gVecApply_snd, ← torusFourierReprErr_apply, map_add, map_smul, lp.coeFn_add,
        lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, torusFourierReprErr_apply,
        torusFourierReprErr_apply, exactLeapfrogVec_fst, exactLeapfrogVec_snd,
        mFourierCoeff_linOp (S.in_linOp _ ht1) k₀, Nat.sub_self,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₀ ht0 k₀,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₀ ht1 k₀,
        leapfrogTime_of_nonneg _ (by norm_num), leapfrogTime_of_nonneg _ (by norm_num)]
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero,
        Nat.cast_one, one_mul]
      push_cast; ring
    have hexp_val : Complex.exp (linOpSymbol 1 100 1 k₀ * ((1 / 200 : ℝ) : ℂ)) =
        ((-Real.exp (-(Real.pi ^ 2 / 50)) : ℝ) : ℂ) := by
      have harg : linOpSymbol 1 100 1 k₀ * ((1 / 200 : ℝ) : ℂ) =
          ((-(Real.pi ^ 2 / 50) : ℝ) : ℂ) + (-((Real.pi : ℂ) * Complex.I)) := by
        rw [hg0]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        mul_neg_one, ← Complex.ofReal_exp]
      push_cast; rfl
    have him_GV_snd : (mFourierCoeff GV.snd k₀).im =
        2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50)) := by
      rw [hGV_snd, hexp_val, hg0]
      simp only [add_im, one_im, zero_add]
      have hprod :
          2 * ((1 / 200 : ℝ) : ℂ) * (-(4 * (Real.pi : ℂ) ^ 2) - 200 * Real.pi * Complex.I) *
            ((-Real.exp (-(Real.pi ^ 2 / 50)) : ℝ) : ℂ) =
          (((Real.pi ^ 2 / 25) * Real.exp (-(Real.pi ^ 2 / 50)) : ℝ) : ℂ) +
            (((2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hprod, add_im, ofReal_im, Complex.mul_im, ofReal_re, ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have him_diff : (mFourierCoeff (GV - LGV).snd k₀).im =
        (1 - σ) * (2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50))) := by
      rw [hcoeff_snd, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, him_GV_snd]
    have hnorm_lhs : (1 - σ) * (2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50))) ≤ ‖GV - LGV‖ := by
      have h1 : |(mFourierCoeff (GV - LGV).snd k₀).im| ≤ ‖mFourierCoeff (GV - LGV).snd k₀‖ :=
        Complex.abs_im_le_norm _
      have h2 := norm_mFourierCoeff_le_norm_err (GV - LGV).snd k₀
      have h3 : ‖(GV - LGV).snd‖ ≤ ‖GV - LGV‖ := by
        have hsq : ‖(GV - LGV).snd‖ ^ 2 ≤ ‖GV - LGV‖ ^ 2 := by
          rw [vec2L2_norm_sq]; linarith [sq_nonneg ‖(GV - LGV).fst‖]
        nlinarith [norm_nonneg (GV - LGV).snd, norm_nonneg (GV - LGV)]
      have him_nonneg : 0 ≤ (1 - σ) * (2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50))) :=
        mul_nonneg (sub_nonneg.mpr (smoothSymbol_le_one _ _ hν.le hγ_pos.le k₀)) (by positivity)
      rw [him_diff, abs_of_nonneg him_nonneg] at h1
      exact h1.trans (h2.trans h3)
    set u : ℝ := γ * (1 / 200) * powerSymbol 1 2 k₀
    have hu_pos : 0 < u := by dsimp [u]; rw [hpow0]; positivity
    have hu_eq : u = Real.pi ^ 2 / 12500 := by
      dsimp [u, γ]
      rw [hpow0, lambdaJ_def, Real.rpow_sub (by positivity), Real.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [Real.pi_pos.ne']; ring
    have hu_lt : u < 0.001 := by rw [hu_eq]; nlinarith
    have h1_sub_σ : u / (1 + u) ≤ 1 - σ := by
      have hσ : σ = Real.exp (-u) := by
        dsimp [σ, u]; rw [smoothSymbol_def, powerSymbol_def, abs_of_pos (by norm_num)]; ring_nf
      have hexp_le : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u])
      have hid : 1 - 1 / (1 + u) = u / (1 + u) := by
        field_simp [show 1 + u ≠ 0 by positivity]; ring
      rw [hσ]; linarith
    have hpi2_lt : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    have hexp_lo : 0.802 < Real.exp (-(Real.pi ^ 2 / 50)) := by
      linarith [Real.add_one_le_exp (-(Real.pi ^ 2 / 50))]
    have hσ_term : u * 5.03 < (1 - σ) * (2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50))) := by
      have hdiv : u / 1.001 ≤ 1 - σ :=
        (div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)).trans h1_sub_σ
      have hprod : 2 * Real.pi * Real.exp (-(Real.pi ^ 2 / 50)) > 5.036 :=
        (by norm_num : (5.036 : ℝ) < 6.283 * 0.802).trans
          (mul_lt_mul'' (by linarith) hexp_lo (by norm_num) (by norm_num))
      have hmul := mul_le_mul hdiv hprod.le (by positivity) (sub_nonneg.mpr
        (smoothSymbol_le_one _ _ hν.le hγ_pos.le k₀))
      have hstep5 : u * 5.03 < u / 1.001 * 5.036 := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]; linarith
      linarith
    have hpaperB_lt : paperB 1 100 1 2 (1 / 100) (1 / 200) S < 1.021 := by
      rw [paperB_def, hsupPw, hsupPLw]
      have hnorm_g0 : ‖linOpSymbol 1 100 1 k₀‖ < 632 := by
        have hsq : ‖linOpSymbol 1 100 1 k₀‖ ^ 2 < 632 ^ 2 := by rw [hnorm_g0_sq]; nlinarith
        nlinarith [norm_nonneg (linOpSymbol 1 100 1 k₀)]
      have hratio : (16 * Real.pi ^ 4 * ‖linOpSymbol 1 100 1 k₀‖) / (16 * Real.pi ^ 4) < 632 := by
        rwa [mul_div_cancel_left₀ _ (by positivity)]
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    have hpaperB_nonneg : 0 ≤ paperB 1 100 1 2 (1 / 100) (1 / 200) S := by
      rw [paperB_def]; exact Real.sqrt_nonneg _
    have hsqrt3 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrhs_lt : γ * paperB 1 100 1 2 (1 / 100) (1 / 200) S * Real.sqrt 3 * |(1 / 200 : ℝ)| *
        supL2Norm (1 / 100) (fun s ↦ powerOp 1 2 (S.traj s)) < u * 1.77 := by
      rw [hsupPw, abs_of_pos (by norm_num), ← hpow0]
      have h1 : paperB 1 100 1 2 (1 / 100) (1 / 200) S * Real.sqrt 3 < 1.77 :=
        (mul_lt_mul'' hpaperB_lt hsqrt3 hpaperB_nonneg (Real.sqrt_nonneg _)).trans
          (by norm_num)
      have h2 : γ * paperB 1 100 1 2 (1 / 100) (1 / 200) S * Real.sqrt 3 * (1 / 200) *
          powerSymbol 1 2 k₀ = u * (paperB 1 100 1 2 (1 / 100) (1 / 200) S * Real.sqrt 3) := by
        dsimp [u]; ring
      rw [h2]; exact mul_lt_mul_of_pos_left h1 hu_pos
    nlinarith

private lemma erratum3_rhs_bound {dt lamJ B : ℝ} (hdt : dt = 1e-7) (hB : 0 ≤ B) (hB_lt : B < 1.001)
    (hlam_eq : lamJ = 400 * Real.pi ^ 2) (hpi_lo : 3.1415 < Real.pi) (hpi_hi : Real.pi < 3.1416) :
    Real.sqrt 3 * B * lamJ ^ (-(12 : ℝ)) * (Real.exp (4 * lamJ * (4 * dt)) - 1) *
        (8 * Real.pi ^ 2) ^ (12 : ℕ) +
      (24 * lamJ)⁻¹ * dt ^ 2 * (Real.exp (4 * lamJ * (4 * dt)) - 1) * (8 * Real.pi ^ 2) ^ (3 : ℕ) <
      3.32e-16 := by
  subst dt
  have hpi_pos := Real.pi_pos
  have hlamJ_pos : 0 < lamJ := by rw [hlam_eq]; positivity
  have hlamJ_lo : 3947 < lamJ := by rw [hlam_eq]; nlinarith
  have hz_pos : 0 < 4 * lamJ * (4 * (1e-7 : ℝ)) := by positivity
  have hz_lt : 4 * lamJ * (4 * (1e-7 : ℝ)) < 0.006317 := by rw [hlam_eq]; nlinarith
  have hexp_z := Real.exp_bound (x := 4 * lamJ * (4 * (1e-7 : ℝ)))
    (by rw [abs_of_pos hz_pos]; linarith) (n := 2) (by norm_num)
  have hexp_z_ub : Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1 < 0.00635 := by
    have hsum : ∑ m ∈ Finset.range 2, (4 * lamJ * (4 * (1e-7 : ℝ))) ^ m / (m.factorial : ℝ) =
        1 + 4 * lamJ * (4 * (1e-7 : ℝ)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hsum, abs_of_pos hz_pos] at hexp_z
    have h2 := (abs_le.mp hexp_z).2
    norm_num [Nat.factorial] at h2
    nlinarith
  have hratio_pow :
      lamJ ^ (-(12 : ℝ)) * (8 * Real.pi ^ 2) ^ (12 : ℕ) = (1 / 50 : ℝ) ^ (12 : ℕ) := by
    rw [Real.rpow_neg hlamJ_pos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hlam_eq, ← div_eq_inv_mul, ← div_pow]
    congr 1; field_simp [hpi_pos.ne']; norm_num
  have hsqrt3 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he0 : 0 ≤ Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp hz_pos.le)
  have hterm1 : Real.sqrt 3 * B * lamJ ^ (-(12 : ℝ)) *
      (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (8 * Real.pi ^ 2) ^ (12 : ℕ) < 1e-20 := by
    have hfac : lamJ ^ (-(12 : ℝ)) * (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) *
        (8 * Real.pi ^ 2) ^ (12 : ℕ) =
        (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (1 / 50 : ℝ) ^ (12 : ℕ) := by
      rw [← hratio_pow]; ring
    have hss : Real.sqrt 3 * B < 2 :=
      (mul_lt_mul'' hsqrt3 hB_lt (Real.sqrt_nonneg _) hB).trans (by norm_num)
    rw [show Real.sqrt 3 * B * lamJ ^ (-(12 : ℝ)) *
        (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (8 * Real.pi ^ 2) ^ (12 : ℕ) =
        (Real.sqrt 3 * B) *
          ((Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (1 / 50 : ℝ) ^ (12 : ℕ)) by
      rw [← hfac]; ring]
    have hb1 : (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (1 / 50 : ℝ) ^ (12 : ℕ) <
        0.00635 * (1 / 50 : ℝ) ^ (12 : ℕ) := by gcongr
    have hnon : 0 ≤ Real.sqrt 3 * B := mul_nonneg (Real.sqrt_nonneg _) hB
    nlinarith [(by norm_num : (2 : ℝ) * (0.00635 * (1 / 50 : ℝ) ^ (12 : ℕ)) < 1e-20)]
  have hterm2 : (24 * lamJ)⁻¹ * (1e-7 : ℝ) ^ 2 *
      (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (8 * Real.pi ^ 2) ^ (3 : ℕ) < 3.315e-16 := by
    have hinv : (24 * lamJ)⁻¹ < (24 * (3947 : ℝ))⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith)
    have hpi_ub : (8 * Real.pi ^ 2) ^ (3 : ℕ) < (8 * 3.1416 ^ 2) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
    have h1 : (24 * lamJ)⁻¹ * (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) <
        (24 * (3947 : ℝ))⁻¹ * 0.00635 :=
      mul_lt_mul'' hinv hexp_z_ub (by positivity) he0
    have h2 : (1e-7 : ℝ) ^ 2 * ((24 * lamJ)⁻¹ * (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1)) <
        (1e-7 : ℝ) ^ 2 * ((24 * (3947 : ℝ))⁻¹ * 0.00635) := by gcongr
    have h3 := mul_lt_mul'' h2 hpi_ub (by positivity) (by positivity)
    have hnum : (1e-7 : ℝ) ^ 2 * ((24 * (3947 : ℝ))⁻¹ * 0.00635) * (8 * 3.1416 ^ 2) ^ (3 : ℕ) <
        3.315e-16 := by norm_num
    rw [show (24 * lamJ)⁻¹ * (1e-7 : ℝ) ^ 2 * (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) *
        (8 * Real.pi ^ 2) ^ (3 : ℕ) =
        (1e-7 : ℝ) ^ 2 * ((24 * lamJ)⁻¹ * (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1)) *
          (8 * Real.pi ^ 2) ^ (3 : ℕ) by ring]
    exact h3.trans hnum
  linarith

private lemma erratum3_lhs_lower {x σ : ℝ} (hx_lo : 7.895e-6 < x) (hx_hi : x < 7.896e-6)
    (h1_sub_σ3 : 1 - σ ^ 3 ≤ 3e-22) :
    1.63e-16 < σ ^ 3 * (Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x)) - Real.exp (-3 * x) ∧
      3.27e-16 < σ ^ 3 * (1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x)) -
        Real.exp (-4 * x) := by
  have hx_pos : 0 < x := by linarith only [hx_lo]
  have hax1 : |(-x)| = x := (abs_neg x).trans (abs_of_pos hx_pos)
  have hax3 : |-3 * x| = 3 * x := by
    rw [show (-3 : ℝ) * x = -(3 * x) by ring, abs_neg, abs_of_pos (by positivity)]
  have hax4 : |-4 * x| = 4 * x := by
    rw [show (-4 : ℝ) * x = -(4 * x) by ring, abs_neg, abs_of_pos (by positivity)]
  have hexp_1 := Real.exp_bound (x := -x) (by rw [hax1]; linarith only [hx_hi]) (n := 4)
    (by norm_num)
  have hexp_3 := Real.exp_bound (x := -3 * x) (by rw [hax3]; linarith only [hx_hi]) (n := 4)
    (by norm_num)
  have hexp_4 := Real.exp_bound (x := -4 * x) (by rw [hax4]; linarith only [hx_hi]) (n := 4)
    (by norm_num)
  have hsum_t (t : ℝ) : ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum_t, hax1] at hexp_1
  rw [hsum_t, hax3] at hexp_3
  rw [hsum_t, hax4] at hexp_4
  norm_num [Nat.factorial] at hexp_1 hexp_3 hexp_4
  have he1_lo : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ Real.exp (-x) := by
    have h := (abs_le.mp hexp_1).1; linarith only [h]
  have he1_hi : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
    have h := (abs_le.mp hexp_1).2; linarith only [h]
  have he3_hi : Real.exp (-3 * x) ≤
      1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96) := by
    have h := (abs_le.mp hexp_3).2
    rw [show (-3 : ℝ) * x = -(3 * x) by ring]
    linarith only [show 1 + -(3 * x) + (-(3 * x)) ^ 2 / 2 + (-(3 * x)) ^ 3 / 6 =
      1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 by ring, h]
  have he4_hi : Real.exp (-4 * x) ≤
      1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96) := by
    have h := (abs_le.mp hexp_4).2
    rw [show (-4 : ℝ) * x = -(4 * x) by ring]
    linarith only [show 1 + -(4 * x) + (-(4 * x)) ^ 2 / 2 + (-(4 * x)) ^ 3 / 6 =
      1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 by ring, h]
  have he1_lt1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx_pos])
  have hx_p3_lo : (7.895e-6 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_lo.le 3
  have hx_p4_ub : x ^ 4 ≤ (7.896e-6 : ℝ) ^ 4 := pow_le_pow_left₀ hx_pos.le hx_hi.le 4
  have hx_p5_ub : x ^ 5 ≤ (7.896e-6 : ℝ) ^ 5 := pow_le_pow_left₀ hx_pos.le hx_hi.le 5
  have hx_p6_ub : x ^ 6 ≤ (7.896e-6 : ℝ) ^ 6 := pow_le_pow_left₀ hx_pos.le hx_hi.le 6
  have he1_ge_1mx : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
  constructor
  · have hx4_le : x ^ 4 * (5 / 96) ≤ x ^ 3 / 6 := by
      calc x ^ 4 * (5 / 96) = x ^ 3 * (x * (5 / 96)) := by ring
        _ ≤ x ^ 3 * (1 / 6) := mul_le_mul_of_nonneg_left (by linarith only [hx_hi]) (by positivity)
        _ = x ^ 3 / 6 := by ring
    have h4x2_le : 4 * x ^ 2 * Real.exp (-x) ≤ 4 * x ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left he1_lt1 (by positivity : 0 ≤ 4 * x ^ 2)
    have hmax_ub : Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x) ≤ 1 := by
      have hquad : 1 - 3 * x + (9 / 2 : ℝ) * x ^ 2 ≤ 1 := by nlinarith only [hx_pos, hx_hi]
      linarith only [he1_hi, hx4_le, h4x2_le, hquad]
    have hmax_lb : 0 ≤ Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x) := by
      have h4pos : 0 ≤ 4 * x ^ 2 * Real.exp (-x) :=
        mul_nonneg (by positivity) (Real.exp_pos (-x)).le
      linarith only [he1_ge_1mx, h4pos, hx_hi]
    have hdrop : (Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x)) -
        σ ^ 3 * (Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x)) ≤ 3e-22 := by
      have hmul := mul_le_mul h1_sub_σ3 hmax_ub hmax_lb (by norm_num)
      linarith only [hmul]
    have h4mul : 4 * x ^ 2 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) ≤
        4 * x ^ 2 * Real.exp (-x) := mul_le_mul_of_nonneg_left he1_lo (by positivity)
    have hpoly : 1.635e-16 <
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) - 2 * x +
          4 * x ^ 2 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) -
          (1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96)) := by
      rw [show (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) - 2 * x +
          4 * x ^ 2 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) -
          (1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96)) =
          (1 / 3 : ℝ) * x ^ 3 + (2 - 82 * (5 / 96) : ℝ) * x ^ 4 - (2 / 3 : ℝ) * x ^ 5 -
            (5 / 24 : ℝ) * x ^ 6 by ring]
      linarith only [hx_p3_lo, hx_p4_ub, hx_p5_ub, hx_p6_ub]
    linarith only [hdrop, he1_lo, h4mul, he3_hi, hpoly]
  · have hmax_ub : 1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x) ≤ 1 := by
      have h4 : 4 * x * (1 - x) ≤ 4 * x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left he1_ge_1mx (by positivity)
      have h8 : 0 ≤ 8 * x ^ 3 * Real.exp (-x) := mul_nonneg (by positivity) (Real.exp_pos _).le
      have hq : 8 * x ^ 2 ≤ 4 * x := by nlinarith only [hx_pos, hx_hi]
      linarith only [show 4 * x * (1 - x) = 4 * x - 4 * x ^ 2 by ring, h4, h8, hq]
    have hmax_lb : 0 ≤ 1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x) := by
      have h4 : 4 * x * Real.exp (-x) ≤ 4 * x := by
        simpa using mul_le_mul_of_nonneg_left he1_lt1 (by positivity : 0 ≤ 4 * x)
      have h8 : 8 * x ^ 3 * Real.exp (-x) ≤ 8 * x ^ 3 := by
        simpa using mul_le_mul_of_nonneg_left he1_lt1 (by positivity : 0 ≤ 8 * x ^ 3)
      nlinarith only [h4, h8, hx_pos, hx_hi]
    have hdrop : (1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x)) -
        σ ^ 3 * (1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x)) ≤ 3e-22 := by
      have hmul := mul_le_mul h1_sub_σ3 hmax_ub hmax_lb (by norm_num)
      linarith only [hmul]
    have h4m : 4 * x * Real.exp (-x) ≤
        4 * x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * (5 / 96)) :=
      mul_le_mul_of_nonneg_left he1_hi (by positivity)
    have h8m : 8 * x ^ 3 * Real.exp (-x) ≤ 8 * x ^ 3 := by
      simpa using mul_le_mul_of_nonneg_left he1_lt1 (by positivity : 0 ≤ 8 * x ^ 3)
    have hpoly : 3.275e-16 <
        1 - 4 * x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * (5 / 96)) + 4 * x ^ 2 - 8 * x ^ 3 -
          (1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96)) := by
      rw [show 1 - 4 * x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * (5 / 96)) + 4 * x ^ 2 -
          8 * x ^ 3 - (1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96)) =
          (2 / 3 : ℝ) * x ^ 3 + (2 / 3 - 256 * (5 / 96) : ℝ) * x ^ 4 -
            (5 / 24 : ℝ) * x ^ 5 by ring]
      linarith only [hx_p3_lo, hx_p4_ub, hx_p5_ub]
    linarith only [hdrop, h4m, h8m, he4_hi, hpoly]

private lemma erratum3_iter3_coeffs {γ dt : ℝ} (hγ_pos : 0 < γ) (hdt : 0 < dt)
    (k₁ : Fin 2 → ℤ) (hg1 : linOpSymbol 1 1 1 k₁ = ((-(8 * Real.pi ^ 2) : ℝ) : ℂ))
    {x σ : ℝ} (hx : x = 8 * Real.pi ^ 2 * dt) (hσ : σ = smoothSymbol 1 γ dt 12 k₁)
    {V1 : Vec2L2}
    (hV1_1 : mFourierCoeff V1.fst k₁ = 1)
    (hV1_2 : mFourierCoeff V1.snd k₁ = (Real.exp (-x) : ℂ)) :
    let G := lambdaGOp 1 γ dt 12 1 1 zero_lt_one hγ_pos hdt.ne' (by norm_num : (1 : ℝ) < 12)
    mFourierCoeff ((G^[3] V1).fst) k₁ =
      ((σ ^ 3 * (Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x)) : ℝ) : ℂ) ∧
    mFourierCoeff ((G^[3] V1).snd) k₁ =
      ((σ ^ 3 * (1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 -
          8 * x ^ 3 * Real.exp (-x)) : ℝ) : ℂ) := by
  intro G
  have hstep : ∀ V : Vec2L2,
      mFourierCoeff (G V).fst k₁ = (σ : ℂ) * mFourierCoeff V.snd k₁ ∧
      mFourierCoeff (G V).snd k₁ =
        (σ : ℂ) *
          (mFourierCoeff V.fst k₁ - ((2 * x : ℝ) : ℂ) * mFourierCoeff V.snd k₁) := fun V ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [G]; rw [mFourierCoeff_lambdaGOp_fst, hσ]
    · dsimp [G]; rw [mFourierCoeff_lambdaGOp_snd, hg1, hσ, hx]; push_cast; ring
  have hG1 := hstep V1; have hG2 := hstep (G V1); have hG3 := hstep (G (G V1))
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  constructor
  · rw [hG3.1, hG2.2, hG1.1, hG1.2, hV1_1, hV1_2]; push_cast; ring
  · rw [hG3.2, hG2.1, hG2.2, hG1.1, hG1.2, hV1_1, hV1_2]; push_cast; ring

/-- Counterexample to the printed $(24 \lambda_J)^{-1}$ truncation coefficient in Theorem 1,
Eq. (46) and Eq. (53) of `arXiv:2411.14617`. On the
genuine single-mode exact linear solution with $\nu = 1$, $a = 1$, $b = 1$, $p = 12$, $J = 100$,
$\gamma = 4 \lambda_J^{1-p}$, $T = 4 \times 10^{-7}$, $\Delta t = 10^{-7}$, $n = 4$,
$V^1 = V^1_{\mathrm{exact}}$, and $\omega_0 = e^{2\pi i (x - y)}$, all hypotheses of Theorem 1
hold, $E^1 = 0$, and $\|E^4\|_2$ strictly exceeds the printed $(24 \lambda_J)^{-1}$ right-hand
side. -/
theorem erratum_thm1_twentyFourth_false :
    ∃ (ν a b p T dt γ : ℝ) (J n : ℕ) (hν : 0 < ν)
      (hγ_pos : 0 < γ) (hdt : 0 < dt) (hp : 1 < p) (S : ExactLinSol ν a b p T),
      0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < J ∧ γ = 4 * (lambdaJ ν J) ^ (1 - p) ∧
        (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
        (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k) ∧
        1 ≤ n ∧ (n : ℝ) * dt ≤ T ∧
        let V1 := exactLeapfrogVec S dt 1
        Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) * ‖exactLeapfrogVec S dt 1 - V1‖ +
            Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
              (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) *
              supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
            (24 * lambdaJ ν J)⁻¹ * dt ^ 2 *
              (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) * supL2Norm T S.thirdDeriv <
          ‖exactLeapfrogVec S dt n -
            stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne' hp V1 n‖ := by
  let k₁ : Fin 2 → ℤ := ![1, -1]
  have hν : (0 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 4e-7 := by norm_num
  have hp : (1 : ℝ) < 12 := by norm_num
  have hJ_pos : (0 : ℕ) < 100 := by norm_num
  have hdt : (0 : ℝ) < 1e-7 := by norm_num
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  let γ : ℝ := 4 * (lambdaJ 1 100) ^ (1 - (12 : ℝ))
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamJ_pos _)
  have hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ ((100 : ℕ) : ℝ) →
        ‖linOpSymbol 1 1 1 k‖ ≤ 2 * lambdaJ 1 100) ∧
      (∀ k : Fin 2 → ℤ, ((100 : ℕ) : ℝ) < freqNormSq k →
        ‖linOpSymbol 1 1 1 k‖ ≤ 2 * eigenval 1 k) := by
    refine linOpSymbol_le_of_advection_bound hν hJ_pos ?_
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    norm_num; nlinarith
  let S := smoothExactLinSol (ν := 1) 1 1 12 hν.le hT (mFourier k₁)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₁)
  refine ⟨1, 1, 1, 12, 4e-7, 1e-7, γ, 100, 4, hν, hγ_pos, hdt, hp, S,
    hT, by norm_num, by norm_num, hJ_pos, rfl, hJ.1, hJ.2, by norm_num, by norm_num, ?_⟩
  dsimp only
  set dt : ℝ := 1e-7
  set lamJ : ℝ := lambdaJ 1 100
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have heig1 : eigenval 1 k₁ = 8 * Real.pi ^ 2 := by
    rw [eigenval_def, freqNormSq_def]; simp [k₁]; ring
  have hg1 : linOpSymbol 1 1 1 k₁ = ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [re_linOpSymbol, heig1, ofReal_re]
    · rw [im_linOpSymbol, ofReal_im]; simp [k₁]
  have hnorm_g1 : ‖linOpSymbol 1 1 1 k₁‖ = 8 * Real.pi ^ 2 := by
    rw [hg1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hpow1 : powerSymbol 1 12 k₁ = (8 * Real.pi ^ 2) ^ (12 : ℕ) := by
    rw [powerSymbol_def, heig1, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsupPw :
      supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (S.traj s)) = (8 * Real.pi ^ 2) ^ (12 : ℕ) := by
    rw [supL2Norm_powerOp_single_mode_err hν.le hT k₁, hpow1]
  have hsupPLw : supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (linOp 1 1 1 (S.traj s))) =
      (8 * Real.pi ^ 2) ^ (13 : ℕ) := by
    rw [supL2Norm_powerLinOp_single_mode_err hν.le hT k₁, hpow1, hnorm_g1, ← pow_succ]
  have hsupThird : supL2Norm 4e-7 S.thirdDeriv = (8 * Real.pi ^ 2) ^ (3 : ℕ) := by
    rw [supL2Norm_thirdDeriv_single_mode_err hν.le hT k₁, hnorm_g1]
  have hsharpB_lt : sharpB 1 1 1 12 4e-7 dt S < 1.001 := by
    rw [sharpB_def, hsupPw, hsupPLw, Real.sqrt_lt' (by norm_num)]
    have hrat : (8 * Real.pi ^ 2) ^ (13 : ℕ) / (8 * Real.pi ^ 2) ^ (12 : ℕ) = 8 * Real.pi ^ 2 := by
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    rw [hrat]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    nlinarith
  have hlamJ_eq : lamJ = 400 * Real.pi ^ 2 := by dsimp [lamJ]; rw [lambdaJ_def]; ring
  have hrhs_lt : Real.exp (4 * lamJ * (((4 : ℕ) : ℝ) * dt)) *
        ‖exactLeapfrogVec S dt 1 - exactLeapfrogVec S dt 1‖ +
      Real.sqrt 3 * sharpB 1 1 1 12 4e-7 dt S * lamJ ^ (-(12 : ℝ)) *
        (Real.exp (4 * lamJ * (((4 : ℕ) : ℝ) * dt)) - 1) *
        supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (S.traj s)) +
      (24 * lamJ)⁻¹ * dt ^ 2 *
        (Real.exp (4 * lamJ * (((4 : ℕ) : ℝ) * dt)) - 1) * supL2Norm 4e-7 S.thirdDeriv <
      3.32e-16 := by
    rw [sub_self, norm_zero, mul_zero, zero_add, show (((4 : ℕ) : ℝ)) = 4 by norm_num, hsupPw,
      hsupThird]
    exact erratum3_rhs_bound rfl (sharpB_nonneg _ _ _ _ _ _ _) hsharpB_lt hlamJ_eq hpi_lo hpi_hi
  set V1 := exactLeapfrogVec S dt 1
  set V4 := exactLeapfrogVec S dt 4
  set Vt4 := stabilizedLeapfrogVec 1 γ dt 12 1 1 hν hγ_pos hdt.ne' hp V1 4
  have ht_mem : ∀ j : ℕ, j ≤ 4 → leapfrogTime 4e-7 dt j ∈ Set.Icc 0 (4e-7 : ℝ) := fun j hj ↦ by
    rw [leapfrogTime_of_nonneg _ hdt.le]
    have hmul : (j : ℝ) * dt ≤ 4 * dt := by gcongr; exact_mod_cast hj
    exact ⟨by positivity, by nlinarith⟩
  set x : ℝ := 8 * Real.pi ^ 2 * dt
  have hx_lo : 7.895e-6 < x := by
    dsimp [x, dt]
    have hpi2 : 3.1415 ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  have hx_hi : x < 7.896e-6 := by
    dsimp [x, dt]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    nlinarith
  have hV4_coeffs :
      mFourierCoeff V4.fst k₁ = (Real.exp (-3 * x) : ℂ) ∧
      mFourierCoeff V4.snd k₁ = (Real.exp (-4 * x) : ℂ) := by
    have harg (j : ℕ) : linOpSymbol 1 1 1 k₁ * (((j : ℝ) * dt : ℝ) : ℂ) =
        ((-(j : ℝ) * x : ℝ) : ℂ) := by
      rw [hg1]; dsimp [x]; push_cast; ring
    constructor
    · rw [exactLeapfrogVec_fst,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 3 (by norm_num)) k₁,
        leapfrogTime_of_nonneg _ hdt.le]
      simp only [↓reduceIte]
      rw [show (((4 - 1 : ℕ) : ℝ) * dt) = ((3 : ℕ) : ℝ) * dt by norm_num, harg 3,
        ← Complex.ofReal_exp]
      push_cast; ring_nf
    · rw [exactLeapfrogVec_snd,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 4 le_rfl) k₁,
        leapfrogTime_of_nonneg _ hdt.le]
      simp only [↓reduceIte, harg 4, ← Complex.ofReal_exp]
      push_cast; ring_nf
  set σ : ℝ := smoothSymbol 1 γ dt 12 k₁
  have hσ_pos : 0 < σ := smoothSymbol_pos _ _ _ _ _
  have hσ_le1 : σ ≤ 1 := smoothSymbol_le_one _ _ hν.le hγ_pos.le _
  have h1_sub_σ : 1 - σ ≤ 1e-22 := by
    have hu_le : γ * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ) < 1e-22 := by
      dsimp [γ]
      have hfac : lamJ ^ (1 - (12 : ℝ)) * (8 * Real.pi ^ 2) ^ (12 : ℕ) =
          8 * Real.pi ^ 2 * (1 / 50 : ℝ) ^ (11 : ℕ) := by
        rw [show (1 - (12 : ℝ)) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlamJ_pos.le,
          Real.rpow_natCast, hlamJ_eq, ← div_eq_inv_mul,
          show (8 * Real.pi ^ 2) ^ (12 : ℕ) = 8 * Real.pi ^ 2 * (8 * Real.pi ^ 2) ^ (11 : ℕ) by
            rw [pow_succ]; ring,
          mul_div_assoc, ← div_pow]
        congr 2; field_simp [Real.pi_pos.ne']; norm_num
      have hre : 4 * lamJ ^ (1 - (12 : ℝ)) * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ) =
          4 * dt * (lamJ ^ (1 - (12 : ℝ)) * (8 * Real.pi ^ 2) ^ (12 : ℕ)) := by ring
      rw [show 4 * (lambdaJ 1 100) ^ (1 - (12 : ℝ)) * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ) =
          4 * lamJ ^ (1 - (12 : ℝ)) * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ) from rfl, hre, hfac]
      have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
      nlinarith
    have hr12 : (8 * Real.pi ^ 2) ^ (12 : ℝ) = (8 * Real.pi ^ 2) ^ (12 : ℕ) := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hσ_eq : σ = Real.exp (-(γ * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ))) := by
      dsimp [σ]
      rw [smoothSymbol_def, abs_of_pos hdt, heig1, hr12]; ring_nf
    have h_add := Real.add_one_le_exp (-(γ * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ)))
    rw [← hσ_eq] at h_add
    have h1m : 1 - σ ≤ γ * dt * (8 * Real.pi ^ 2) ^ (12 : ℕ) :=
      sub_le_iff_le_add'.mpr (by simpa [sub_eq_add_neg, add_comm] using h_add)
    exact h1m.trans hu_le.le
  have h1_sub_σ3 : 1 - σ ^ 3 ≤ 3e-22 := by
    have halg : 1 - σ ^ 3 = (1 - σ) * (1 + σ + σ ^ 2) := by ring
    have hsum3 : 1 + σ + σ ^ 2 ≤ 3 := by nlinarith
    rw [halg]; nlinarith [sub_nonneg.mpr hσ_le1]
  have hV1_coeffs :
      mFourierCoeff V1.fst k₁ = 1 ∧ mFourierCoeff V1.snd k₁ = (Real.exp (-x) : ℂ) := by
    constructor
    · rw [exactLeapfrogVec_fst, Nat.sub_self,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 0 (by norm_num)) k₁,
        leapfrogTime_of_nonneg _ hdt.le]
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero]
    · rw [exactLeapfrogVec_snd,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 1 (by norm_num)) k₁,
        leapfrogTime_of_nonneg _ hdt.le]
      simp only [↓reduceIte, Nat.cast_one, one_mul, hg1, ← Complex.ofReal_exp,
        show (-(8 * Real.pi ^ 2) : ℝ) * (dt : ℂ) = ((-x : ℝ) : ℂ) by dsimp [x]; push_cast; ring]
  have hVt4_eq : Vt4 = (lambdaGOp 1 γ dt 12 1 1 hν hγ_pos hdt.ne' hp)^[3] V1 := by
    simpa [Vt4] using
      stabilizedLeapfrogVec_succ_eq_iterate 1 γ dt 12 1 1 hν hγ_pos hdt.ne' hp V1 3
  obtain ⟨hVt4_1, hVt4_2⟩ :=
    erratum3_iter3_coeffs hγ_pos hdt k₁ hg1 rfl rfl hV1_coeffs.1 hV1_coeffs.2
  rw [← hVt4_eq] at hVt4_1 hVt4_2
  obtain ⟨ha3_diff, hb3_diff⟩ := erratum3_lhs_lower hx_lo hx_hi h1_sub_σ3
  have hcf : ‖mFourierCoeff (V4 - Vt4).fst k₁‖ =
      σ ^ 3 * (Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x)) - Real.exp (-3 * x) :=
    WithLp.sub_fst V4 Vt4 ▸
      norm_mFourierCoeff_sub_of_real hV4_coeffs.1 hVt4_1 (by linarith [ha3_diff])
  have hcs : ‖mFourierCoeff (V4 - Vt4).snd k₁‖ =
      σ ^ 3 * (1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x)) -
        Real.exp (-4 * x) :=
    WithLp.sub_snd V4 Vt4 ▸
      norm_mFourierCoeff_sub_of_real hV4_coeffs.2 hVt4_2 (by linarith [hb3_diff])
  have hmode := two_mul_norm_vec2_fst_snd_le (V4 - Vt4) k₁
  rw [hcf, hcs] at hmode
  have hsqrt_gt : 3.6e-16 < Real.sqrt (1.63e-16 ^ 2 + 3.27e-16 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hmono : Real.sqrt (1.63e-16 ^ 2 + 3.27e-16 ^ 2) ≤
      Real.sqrt
        ((σ ^ 3 * (Real.exp (-x) - 2 * x + 4 * x ^ 2 * Real.exp (-x)) - Real.exp (-3 * x)) ^ 2 +
        (σ ^ 3 * (1 - 4 * x * Real.exp (-x) + 4 * x ^ 2 - 8 * x ^ 3 * Real.exp (-x)) -
          Real.exp (-4 * x)) ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (by positivity) ha3_diff.le 2)
      (pow_le_pow_left₀ (by positivity) hb3_diff.le 2))
  linarith

private lemma erratum4_lhs_lower {x σ : ℝ} (hx_lo : 7.895e-6 < x) (hx_hi : x < 7.896e-6)
    (hσ_pos : 0 < σ) (hσ_le1 : σ ≤ 1) :
    1.63e-16 < Real.exp (-x) -
        σ ^ 3 * (2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x)) ∧
      3.27e-16 < 1 -
        σ ^ 3 * ((1 + 4 * x ^ 2) * Real.exp (-4 * x) +
          (4 * x + 8 * x ^ 3) * Real.exp (-3 * x)) := by
  have hx_pos : 0 < x := by linarith only [hx_lo]
  have hσ3_le1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ_pos.le hσ_le1
  have hax1 : |(-x)| = x := (abs_neg x).trans (abs_of_pos hx_pos)
  have hax3 : |-3 * x| = 3 * x := by
    rw [show (-3 : ℝ) * x = -(3 * x) by ring, abs_neg, abs_of_pos (by positivity)]
  have hax4 : |-4 * x| = 4 * x := by
    rw [show (-4 : ℝ) * x = -(4 * x) by ring, abs_neg, abs_of_pos (by positivity)]
  have hexp_1 := Real.exp_bound (x := -x) (by rw [hax1]; linarith only [hx_hi]) (n := 4)
    (by norm_num)
  have hexp_3 := Real.exp_bound (x := -3 * x) (by rw [hax3]; linarith only [hx_hi]) (n := 4)
    (by norm_num)
  have hexp_4 := Real.exp_bound (x := -4 * x) (by rw [hax4]; linarith only [hx_hi]) (n := 4)
    (by norm_num)
  have hsum_t (t : ℝ) : ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum_t, hax1] at hexp_1
  rw [hsum_t, hax3] at hexp_3
  rw [hsum_t, hax4] at hexp_4
  norm_num [Nat.factorial] at hexp_1 hexp_3 hexp_4
  have he1_lo : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ Real.exp (-x) := by
    have h := (abs_le.mp hexp_1).1; linarith only [h]
  have he3_hi : Real.exp (-3 * x) ≤
      1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96) := by
    have h := (abs_le.mp hexp_3).2
    rw [show (-3 : ℝ) * x = -(3 * x) by ring]
    linarith only [show 1 + -(3 * x) + (-(3 * x)) ^ 2 / 2 + (-(3 * x)) ^ 3 / 6 =
      1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 by ring, h]
  have he4_hi : Real.exp (-4 * x) ≤
      1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96) := by
    have h := (abs_le.mp hexp_4).2
    rw [show (-4 : ℝ) * x = -(4 * x) by ring]
    linarith only [show 1 + -(4 * x) + (-(4 * x)) ^ 2 / 2 + (-(4 * x)) ^ 3 / 6 =
      1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 by ring, h]
  have hx_p3_lo : (7.895e-6 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_lo.le 3
  have hx_p4_ub : x ^ 4 ≤ (7.896e-6 : ℝ) ^ 4 := pow_le_pow_left₀ hx_pos.le hx_hi.le 4
  have hx_p5_ub : x ^ 5 ≤ (7.896e-6 : ℝ) ^ 5 := pow_le_pow_left₀ hx_pos.le hx_hi.le 5
  have hx_p6_ub : x ^ 6 ≤ (7.896e-6 : ℝ) ^ 6 := pow_le_pow_left₀ hx_pos.le hx_hi.le 6
  have hx_p7_ub : x ^ 7 ≤ (7.896e-6 : ℝ) ^ 7 := pow_le_pow_left₀ hx_pos.le hx_hi.le 7
  constructor
  · have hpos_u : 0 ≤ 2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x) := by
      positivity
    have hσu : σ ^ 3 * (2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x)) ≤
        2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x) :=
      mul_le_of_le_one_left hpos_u hσ3_le1
    have h2x := mul_le_mul_of_nonneg_left he4_hi (by positivity : 0 ≤ 2 * x)
    have h14 := mul_le_mul_of_nonneg_left he3_hi (by positivity : 0 ≤ 1 + 4 * x ^ 2)
    have hpoly : 1.63e-16 <
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) -
          (2 * x * (1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96)) +
            (1 + 4 * x ^ 2) *
              (1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96))) := by
      rw [show (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96)) -
          (2 * x * (1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96)) +
            (1 + 4 * x ^ 2) *
              (1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96))) =
          (1 / 3 : ℝ) * x ^ 3 - (15 / 16 : ℝ) * x ^ 4 - (26 / 3 : ℝ) * x ^ 5 -
            (135 / 8 : ℝ) * x ^ 6 by ring]
      linarith only [hx_p3_lo, hx_p4_ub, hx_p5_ub, hx_p6_ub]
    linarith only [hσu, he1_lo, h2x, h14, hpoly]
  · have hpos_v : 0 ≤ (1 + 4 * x ^ 2) * Real.exp (-4 * x) +
        (4 * x + 8 * x ^ 3) * Real.exp (-3 * x) := by positivity
    have hσv : σ ^ 3 * ((1 + 4 * x ^ 2) * Real.exp (-4 * x) +
          (4 * x + 8 * x ^ 3) * Real.exp (-3 * x)) ≤
        (1 + 4 * x ^ 2) * Real.exp (-4 * x) + (4 * x + 8 * x ^ 3) * Real.exp (-3 * x) :=
      mul_le_of_le_one_left hpos_v hσ3_le1
    have h14 := mul_le_mul_of_nonneg_left he4_hi (by positivity : 0 ≤ 1 + 4 * x ^ 2)
    have h48 := mul_le_mul_of_nonneg_left he3_hi (by positivity : 0 ≤ 4 * x + 8 * x ^ 3)
    have hpoly : 3.27e-16 <
        1 - ((1 + 4 * x ^ 2) *
              (1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96)) +
            (4 * x + 8 * x ^ 3) *
              (1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96))) := by
      rw [show 1 - ((1 + 4 * x ^ 2) *
              (1 - 4 * x + 8 * x ^ 2 - 32 * x ^ 3 / 3 + (4 * x) ^ 4 * (5 / 96)) +
            (4 * x + 8 * x ^ 3) *
              (1 - 3 * x + 9 * x ^ 2 / 2 - 27 * x ^ 3 / 6 + (3 * x) ^ 4 * (5 / 96))) =
          (2 / 3 : ℝ) * x ^ 3 - (10 / 3 : ℝ) * x ^ 4 - (245 / 24 : ℝ) * x ^ 5 -
            (52 / 3 : ℝ) * x ^ 6 - (135 / 4 : ℝ) * x ^ 7 by ring]
      linarith only [hx_p3_lo, hx_p4_ub, hx_p5_ub, hx_p6_ub, hx_p7_ub]
    linarith only [hσv, h14, h48, hpoly]

private lemma erratum4_iter3_coeffs {γ dt : ℝ} (hγ_pos : 0 < γ) (hdt : dt < 0)
    (k₁ : Fin 2 → ℤ) (hg1 : linOpSymbol 1 1 1 k₁ = ((-(8 * Real.pi ^ 2) : ℝ) : ℂ))
    {x σ : ℝ} (hx : x = 8 * Real.pi ^ 2 * (-dt)) (hσ : σ = smoothSymbol 1 γ dt 12 k₁)
    {V1 : Vec2L2}
    (hV1_1 : mFourierCoeff V1.fst k₁ = (Real.exp (-4 * x) : ℂ))
    (hV1_2 : mFourierCoeff V1.snd k₁ = (Real.exp (-3 * x) : ℂ)) :
    let G := lambdaGOp 1 γ dt 12 1 1 zero_lt_one hγ_pos hdt.ne (by norm_num : (1 : ℝ) < 12)
    mFourierCoeff ((G^[3] V1).fst) k₁ =
      ((σ ^ 3 * (2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x)) : ℝ) : ℂ) ∧
    mFourierCoeff ((G^[3] V1).snd) k₁ =
      ((σ ^ 3 * ((1 + 4 * x ^ 2) * Real.exp (-4 * x) +
          (4 * x + 8 * x ^ 3) * Real.exp (-3 * x)) : ℝ) : ℂ) := by
  intro G
  have hstep : ∀ V : Vec2L2,
      mFourierCoeff (G V).fst k₁ = (σ : ℂ) * mFourierCoeff V.snd k₁ ∧
      mFourierCoeff (G V).snd k₁ =
        (σ : ℂ) *
          (mFourierCoeff V.fst k₁ + ((2 * x : ℝ) : ℂ) * mFourierCoeff V.snd k₁) := fun V ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [G]; rw [mFourierCoeff_lambdaGOp_fst, hσ]
    · dsimp [G]; rw [mFourierCoeff_lambdaGOp_snd, hg1, hσ, hx]; push_cast; ring
  have hG1 := hstep V1; have hG2 := hstep (G V1); have hG3 := hstep (G (G V1))
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  constructor
  · rw [hG3.1, hG2.2, hG1.1, hG1.2, hV1_1, hV1_2]; push_cast; ring
  · rw [hG3.2, hG2.1, hG2.2, hG1.1, hG1.2, hV1_1, hV1_2]; push_cast; ring

/-- Companion backward-time counterexample to the printed $(24 \lambda_J)^{-1}$ truncation
coefficient in Theorem 2, Eqs. (50)–(51) of
`arXiv:2411.14617`. On the genuine single-mode exact linear solution with $\nu = 1$, $a = 1$,
$b = 1$, $p = 12$, $J = 100$, $\gamma = 4 \lambda_J^{1-p}$, $T = 4 \times 10^{-7}$,
$\Delta t = -10^{-7}$, $N = 3$, $n = 3$, $\delta = 10^{-18} \ll M = 10$, and
$\omega_0 = e^{2\pi i (x - y)}$, all hypotheses of Theorem 2 hold, including
$\|V^{N+1}\|_2 \le M$ and $\|V^1 - \tilde{V}^1\|_2 \le \delta$ at
$\tilde{V}^1 = V^1_{\mathrm{exact}}$, and $\|E^{n+1}\|_2$ strictly exceeds the printed
$(24 \lambda_J)^{-1}$ right-hand side, refuting the Eq. (50)/(51) backward error bound for
general initial vectors satisfying $\|V^1 - \tilde{V}^1\|_2 \le \delta$. -/
theorem erratum_thm2_twentyFourth_false :
    ∃ (ν a b p T dt γ δ M : ℝ) (J N n : ℕ) (hν : 0 < ν)
      (hγ_pos : 0 < γ) (hdt : dt < 0) (hp : 1 < p) (S : ExactLinSol ν a b p T),
      0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < J ∧ γ = 4 * (lambdaJ ν J) ^ (1 - p) ∧
        (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
        (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k) ∧
        1 ≤ n ∧ n ≤ N ∧ T = ((N : ℝ) + 1) * |dt| ∧
        let V1 := exactLeapfrogVec S dt 1
        0 < δ ∧ δ < M ∧ ‖exactLeapfrogVec S dt (N + 1)‖ ≤ M ∧
        ‖exactLeapfrogVec S dt 1 - V1‖ ≤ δ ∧
        Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
            (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) *
            supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
          (24 * lambdaJ ν J)⁻¹ * dt ^ 2 *
            (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) * supL2Norm T S.thirdDeriv +
          δ * Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) <
        ‖exactLeapfrogVec S dt (n + 1) -
          stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne hp V1 (n + 1)‖ := by
  let k₁ : Fin 2 → ℤ := ![1, -1]
  have hν : (0 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 4e-7 := by norm_num
  have hp : (1 : ℝ) < 12 := by norm_num
  have hJ_pos : (0 : ℕ) < 100 := by norm_num
  have hdt : (-(1e-7 : ℝ)) < 0 := by norm_num
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  let γ : ℝ := 4 * (lambdaJ 1 100) ^ (1 - (12 : ℝ))
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamJ_pos _)
  have hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ ((100 : ℕ) : ℝ) →
        ‖linOpSymbol 1 1 1 k‖ ≤ 2 * lambdaJ 1 100) ∧
      (∀ k : Fin 2 → ℤ, ((100 : ℕ) : ℝ) < freqNormSq k →
        ‖linOpSymbol 1 1 1 k‖ ≤ 2 * eigenval 1 k) := by
    refine linOpSymbol_le_of_advection_bound hν hJ_pos ?_
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    norm_num; nlinarith
  let S := smoothExactLinSol (ν := 1) 1 1 12 hν.le hT (mFourier k₁)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₁)
  have ht_mem : ∀ j : ℕ, j ≤ 4 →
      leapfrogTime 4e-7 (-(1e-7 : ℝ)) j ∈ Set.Icc 0 (4e-7 : ℝ) := fun j hj ↦ by
    rw [leapfrogTime_of_neg _ hdt]
    have hmul : (j : ℝ) * |-(1e-7 : ℝ)| ≤ 4 * |-(1e-7 : ℝ)| := by gcongr; exact_mod_cast hj
    have habs : |-(1e-7 : ℝ)| = 1e-7 := by norm_num
    rw [habs] at hmul ⊢
    exact ⟨by linarith, by nlinarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hV4_norm : ‖exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1)‖ ≤ 10 := by
    have htraj_le : ∀ t ∈ Set.Icc 0 (4e-7 : ℝ), ‖S.traj t‖ ≤ 1 := fun t ht ↦ by
      rw [norm_eq_single_mode_err (k₀ := k₁) fun k hk ↦ by
        rw [mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ ht k]; simp [hk]]
      rw [mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ ht k₁]
      simp only [↓reduceIte, norm_cexp_linOpSymbol_eq_err]
      exact Real.exp_le_one_iff.mpr (by nlinarith [eigenval_nonneg hν.le k₁, ht.1])
    have hfst : ‖(exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1)).fst‖ ≤ 1 := by
      rw [exactLeapfrogVec_fst]
      exact htraj_le _ (ht_mem 3 (by norm_num))
    have hsnd : ‖(exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1)).snd‖ ≤ 1 := by
      rw [exactLeapfrogVec_snd]
      exact htraj_le _ (ht_mem 4 le_rfl)
    have hsq : ‖exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1)‖ ^ 2 ≤ 10 ^ 2 := by
      rw [vec2L2_norm_sq]
      nlinarith [norm_nonneg (exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1)).fst,
        norm_nonneg (exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1)).snd]
    nlinarith [norm_nonneg (exactLeapfrogVec S (-(1e-7 : ℝ)) (3 + 1))]
  refine ⟨1, 1, 1, 12, 4e-7, -(1e-7 : ℝ), γ, 1e-18, 10, 100, 3, 3, hν, hγ_pos, hdt, hp, S,
    hT, by norm_num, by norm_num, hJ_pos, rfl, hJ.1, hJ.2, by norm_num, le_rfl, by norm_num,
    by norm_num, by norm_num, hV4_norm, by rw [sub_self, norm_zero]; norm_num, ?_⟩
  set dt : ℝ := -(1e-7 : ℝ)
  set lamJ : ℝ := lambdaJ 1 100
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have heig1 : eigenval 1 k₁ = 8 * Real.pi ^ 2 := by
    rw [eigenval_def, freqNormSq_def]; simp [k₁]; ring
  have hg1 : linOpSymbol 1 1 1 k₁ = ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [re_linOpSymbol, heig1, ofReal_re]
    · rw [im_linOpSymbol, ofReal_im]; simp [k₁]
  have hnorm_g1 : ‖linOpSymbol 1 1 1 k₁‖ = 8 * Real.pi ^ 2 := by
    rw [hg1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hpow1 : powerSymbol 1 12 k₁ = (8 * Real.pi ^ 2) ^ (12 : ℕ) := by
    rw [powerSymbol_def, heig1, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsupPw :
      supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (S.traj s)) = (8 * Real.pi ^ 2) ^ (12 : ℕ) := by
    rw [supL2Norm_powerOp_single_mode_err hν.le hT k₁, hpow1]
  have hsupPLw : supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (linOp 1 1 1 (S.traj s))) =
      (8 * Real.pi ^ 2) ^ (13 : ℕ) := by
    rw [supL2Norm_powerLinOp_single_mode_err hν.le hT k₁, hpow1, hnorm_g1, ← pow_succ]
  have hsupThird : supL2Norm 4e-7 S.thirdDeriv = (8 * Real.pi ^ 2) ^ (3 : ℕ) := by
    rw [supL2Norm_thirdDeriv_single_mode_err hν.le hT k₁, hnorm_g1]
  have hsharpB_lt : sharpB 1 1 1 12 4e-7 dt S < 1.001 := by
    rw [sharpB_def, hsupPw, hsupPLw, Real.sqrt_lt' (by norm_num)]
    have hrat : (8 * Real.pi ^ 2) ^ (13 : ℕ) / (8 * Real.pi ^ 2) ^ (12 : ℕ) = 8 * Real.pi ^ 2 := by
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    rw [hrat]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    nlinarith
  have hlamJ_eq : lamJ = 400 * Real.pi ^ 2 := by dsimp [lamJ]; rw [lambdaJ_def]; ring
  have hrhs_lt : Real.sqrt 3 * sharpB 1 1 1 12 4e-7 dt S * lamJ ^ (-(12 : ℝ)) *
        (Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1) *
        supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (S.traj s)) +
      (24 * lamJ)⁻¹ * dt ^ 2 *
        (Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1) * supL2Norm 4e-7 S.thirdDeriv +
      (1e-18 : ℝ) * Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) < 3.42e-16 := by
    have hmain_lt : Real.sqrt 3 * sharpB 1 1 1 12 4e-7 dt S * lamJ ^ (-(12 : ℝ)) *
          (Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1) *
          supL2Norm 4e-7 (fun s ↦ powerOp 1 12 (S.traj s)) +
        (24 * lamJ)⁻¹ * dt ^ 2 *
          (Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1) * supL2Norm 4e-7 S.thirdDeriv <
        3.32e-16 := by
      rw [hsupPw, hsupThird]
      have hexp_le : Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1 ≤
          Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1 := by
        refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
        dsimp [dt]; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1e-7)]
        have hlam0 : 0 ≤ lamJ := hlamJ_pos.le
        norm_num; linarith
      have hdt_sq : dt ^ 2 = (1e-7 : ℝ) ^ 2 := by dsimp [dt]; ring
      have hB0 := sharpB_nonneg 1 1 1 12 4e-7 dt S
      have hmono : Real.sqrt 3 * sharpB 1 1 1 12 4e-7 dt S * lamJ ^ (-(12 : ℝ)) *
            (Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1) * (8 * Real.pi ^ 2) ^ (12 : ℕ) +
          (24 * lamJ)⁻¹ * dt ^ 2 * (Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) - 1) *
            (8 * Real.pi ^ 2) ^ (3 : ℕ) ≤
          Real.sqrt 3 * sharpB 1 1 1 12 4e-7 dt S * lamJ ^ (-(12 : ℝ)) *
            (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) * (8 * Real.pi ^ 2) ^ (12 : ℕ) +
          (24 * lamJ)⁻¹ * (1e-7 : ℝ) ^ 2 * (Real.exp (4 * lamJ * (4 * (1e-7 : ℝ))) - 1) *
            (8 * Real.pi ^ 2) ^ (3 : ℕ) := by
        rw [hdt_sq]
        have hrp : 0 ≤ lamJ ^ (-(12 : ℝ)) := Real.rpow_nonneg hlamJ_pos.le _
        gcongr
      exact hmono.trans_lt
        (erratum3_rhs_bound rfl hB0 hsharpB_lt hlamJ_eq hpi_lo hpi_hi)
    have hδ_lt : (1e-18 : ℝ) * Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) < 1e-17 := by
      have harg_le : 4 * ((3 : ℕ) : ℝ) * |dt| * lamJ ≤ 1 := by
        rw [hlamJ_eq]
        dsimp [dt]; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1e-7)]
        have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
        norm_num; nlinarith
      have hexp_lt : Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ) < 3 :=
        (Real.exp_le_exp.mpr harg_le).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
      calc (1e-18 : ℝ) * Real.exp (4 * ((3 : ℕ) : ℝ) * |dt| * lamJ)
          < 1e-18 * 3 := mul_lt_mul_of_pos_left hexp_lt (by norm_num)
        _ < 1e-17 := by norm_num
    linarith
  set V1 := exactLeapfrogVec S dt 1
  set V4 := exactLeapfrogVec S dt 4
  set Vt4 := stabilizedLeapfrogVec 1 γ dt 12 1 1 hν hγ_pos hdt.ne hp V1 4
  set x : ℝ := 8 * Real.pi ^ 2 * (-dt)
  have hx_lo : 7.895e-6 < x := by
    dsimp [x, dt]
    have hpi2 : 3.1415 ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  have hx_hi : x < 7.896e-6 := by
    dsimp [x, dt]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    nlinarith
  have harg (j : ℕ) : linOpSymbol 1 1 1 k₁ * ((4e-7 - (j : ℝ) * |dt| : ℝ) : ℂ) =
      ((-((4 - (j : ℝ)) * x) : ℝ) : ℂ) := by
    rw [hg1]; dsimp [x, dt]; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1e-7)]
    push_cast; ring
  have hV1_coeffs : mFourierCoeff V1.fst k₁ = (Real.exp (-4 * x) : ℂ) ∧
      mFourierCoeff V1.snd k₁ = (Real.exp (-3 * x) : ℂ) := by
    constructor
    · rw [exactLeapfrogVec_fst, Nat.sub_self,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 0 (by norm_num)) k₁,
        leapfrogTime_of_neg _ hdt]
      simp only [↓reduceIte, harg 0, ← Complex.ofReal_exp]
      push_cast; ring_nf
    · rw [exactLeapfrogVec_snd,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 1 (by norm_num)) k₁,
        leapfrogTime_of_neg _ hdt]
      simp only [↓reduceIte, harg 1, ← Complex.ofReal_exp]
      push_cast; ring_nf
  have hV4_coeffs : mFourierCoeff V4.fst k₁ = (Real.exp (-x) : ℂ) ∧
      mFourierCoeff V4.snd k₁ = ((1 : ℝ) : ℂ) := by
    constructor
    · rw [exactLeapfrogVec_fst,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 3 (by norm_num)) k₁,
        leapfrogTime_of_neg _ hdt]
      simp only [↓reduceIte]
      rw [show (4e-7 - ((4 - 1 : ℕ) : ℝ) * |dt|) = (4e-7 - ((3 : ℕ) : ℝ) * |dt|) by norm_num,
        harg 3, ← Complex.ofReal_exp]
      push_cast; ring_nf
    · rw [exactLeapfrogVec_snd,
        mFourierCoeff_smoothExactLinSol_single_mode_err hν.le hT k₁ (ht_mem 4 le_rfl) k₁,
        leapfrogTime_of_neg _ hdt]
      simp only [↓reduceIte, harg 4, ← Complex.ofReal_exp]
      push_cast; norm_num
  set σ : ℝ := smoothSymbol 1 γ dt 12 k₁
  have hσ_pos : 0 < σ := smoothSymbol_pos _ _ _ _ _
  have hσ_le1 : σ ≤ 1 := smoothSymbol_le_one _ _ hν.le hγ_pos.le _
  have hVt4_eq : Vt4 = (lambdaGOp 1 γ dt 12 1 1 hν hγ_pos hdt.ne hp)^[3] V1 := by
    simpa [Vt4] using
      stabilizedLeapfrogVec_succ_eq_iterate 1 γ dt 12 1 1 hν hγ_pos hdt.ne hp V1 3
  obtain ⟨hVt4_1, hVt4_2⟩ :=
    erratum4_iter3_coeffs hγ_pos hdt k₁ hg1 rfl rfl hV1_coeffs.1 hV1_coeffs.2
  rw [← hVt4_eq] at hVt4_1 hVt4_2
  obtain ⟨ha3_diff, hb3_diff⟩ := erratum4_lhs_lower hx_lo hx_hi hσ_pos hσ_le1
  have hcf : ‖mFourierCoeff (Vt4 - V4).fst k₁‖ =
      Real.exp (-x) -
        σ ^ 3 * (2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x)) :=
    WithLp.sub_fst Vt4 V4 ▸
      norm_mFourierCoeff_sub_of_real hVt4_1 hV4_coeffs.1 (by linarith [ha3_diff])
  have hcs : ‖mFourierCoeff (Vt4 - V4).snd k₁‖ =
      1 - σ ^ 3 * ((1 + 4 * x ^ 2) * Real.exp (-4 * x) +
        (4 * x + 8 * x ^ 3) * Real.exp (-3 * x)) :=
    WithLp.sub_snd Vt4 V4 ▸
      norm_mFourierCoeff_sub_of_real hVt4_2 hV4_coeffs.2 (by linarith [hb3_diff])
  have hmode := two_mul_norm_vec2_fst_snd_le (Vt4 - V4) k₁
  rw [hcf, hcs, norm_sub_rev] at hmode
  have hsqrt_gt : 3.6e-16 < Real.sqrt (1.63e-16 ^ 2 + 3.27e-16 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hmono : Real.sqrt (1.63e-16 ^ 2 + 3.27e-16 ^ 2) ≤
      Real.sqrt
        ((Real.exp (-x) -
          σ ^ 3 * (2 * x * Real.exp (-4 * x) + (1 + 4 * x ^ 2) * Real.exp (-3 * x))) ^ 2 +
        (1 - σ ^ 3 * ((1 + 4 * x ^ 2) * Real.exp (-4 * x) +
          (4 * x + 8 * x ^ 3) * Real.exp (-3 * x))) ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (by positivity) ha3_diff.le 2)
      (pow_le_pow_left₀ (by positivity) hb3_diff.le 2))
  linarith

end LinearErrata

end Papers.arxiv_2411_14617

end
