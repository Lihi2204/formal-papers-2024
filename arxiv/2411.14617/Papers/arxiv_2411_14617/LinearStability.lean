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

public import Papers.arxiv_2411_14617.FourierOperators

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Stability and $L^2$ Error Bounds for Stabilized Leapfrog

This module formalizes Section 5 (Lemmas 1–2, Theorems 1–2, and Remark 1) of `arXiv:2411.14617`,
establishing unconditional linear stability of the stabilized leapfrog scheme, sharp truncation
and stabilization splitting bounds, and forward and backward $L^2$ error estimates.

## Main declarations

* `Papers.arxiv_2411_14617.lambdaJ`, `Papers.arxiv_2411_14617.lemma1_symbol_bound`,
  `Papers.arxiv_2411_14617.norm_lambdaGOp_lt`,
  `Papers.arxiv_2411_14617.norm_stabilizedLeapfrogVec_le`,
  `Papers.arxiv_2411_14617.norm_stabilizedLeapfrogVec_lt`: spectral cutoff $\lambda_J$,
  symbol bound, amplification operator-norm bound, and unconditional leapfrog stability.
* `Papers.arxiv_2411_14617.sharpB`, `Papers.arxiv_2411_14617.sharpBMul`,
  `Papers.arxiv_2411_14617.paperB`, `Papers.arxiv_2411_14617.norm_truncErrorZero_le`,
  `Papers.arxiv_2411_14617.norm_exactLeapfrogVec_one_sub_init_le`,
  `Papers.arxiv_2411_14617.norm_truncError_le`,
  `Papers.arxiv_2411_14617.norm_sub_smoothOp_le`,
  `Papers.arxiv_2411_14617.abs_dt_mul_norm_linOp_sub_smoothOp_le`,
  `Papers.arxiv_2411_14617.norm_gVecApply_sub_lambdaGOp_le_mul`,
  `Papers.arxiv_2411_14617.norm_gVecApply_sub_lambdaGOp_le`: sharp truncation-error and
  smoothing-splitting estimates.
* `Papers.arxiv_2411_14617.forward_error_bound`,
  `Papers.arxiv_2411_14617.forward_error_bound_asymptotic`,
  `Papers.arxiv_2411_14617.remark1_numerical_bound`,
  `Papers.arxiv_2411_14617.backward_error_bound`,
  `Papers.arxiv_2411_14617.backward_error_bound_asymptotic`: forward and backward error
  estimates and numerical decay verification.

## Source correspondence

* Eq. (32) `\label{eq:3.0018}`, Eq. (36) `\label{eq:3.00191}`: `norm_truncErrorZero_le`,
  `norm_exactLeapfrogVec_one_sub_init_le`.
* `\label{eq:3.005}`–`\label{eq:1.0052}`: `lambdaJ`, `lemma1_symbol_bound`, `norm_lambdaGOp_lt`,
  `norm_stabilizedLeapfrogVec_le`, `norm_stabilizedLeapfrogVec_lt`.
* `\label{eq:12.006}`–`\label{eq:12.0062}`: `sharpB`, `norm_truncError_le`,
  `norm_sub_smoothOp_le`, `abs_dt_mul_norm_linOp_sub_smoothOp_le`,
  `norm_gVecApply_sub_lambdaGOp_le`.
* `\label{eq:2.007}`–`\label{eq:2.00871}`, Remark 1: `forward_error_bound`,
  `forward_error_bound_asymptotic`, `remark1_numerical_bound`, `backward_error_bound`,
  `backward_error_bound_asymptotic`.

## Formalization Notes

* Eq. (25) and Eq. (43): state `1/6` instead of the
  sharp `1/3` established in `norm_truncError_le`.
* Eq. (45): omits the square inside `B` (`paperB` vs `sharpB`).
* Eq. (46), Eq. (51), and Eq. (53):
  state `(24 λ_J)⁻¹` instead of `(12 λ_J)⁻¹`. See `Papers/arxiv_2411_14617/LinearErrata.lean` and
  `Papers/arxiv_2411_14617/README.md` (`## Formalization Notes`) for explicit counterexamples.
-/

public section

noncomputable section

open MeasureTheory Complex Filter UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace ContDiff Interval

namespace Papers.arxiv_2411_14617

/-! ### 1. Private Fourier Helpers -/

private def lpCastVol {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)
private theorem mFourierCoeff_lpCastVol {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastVol h f) n = mFourierCoeff f n := by subst h; rfl
private def torusFourierRepr : TorusL2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2))).trans
    mFourierBasis.repr
private theorem torusFourierRepr_apply (f : TorusL2) (k : Fin 2 → ℤ) :
    torusFourierRepr f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVol _ f k)
private theorem hasSum_sq_mFourierCoeff_torusL2 (f : TorusL2) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (torusFourierRepr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  exact h.congr_fun fun k ↦ by rw [torusFourierRepr_apply]
private theorem mFourierCoeff_zero_torusL2 (k : Fin 2 → ℤ) : mFourierCoeff (0 : TorusL2) k = 0 := by
  rw [← torusFourierRepr_apply, map_zero]; rfl
private theorem mFourierCoeff_sub_torusL2 (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  rw [← torusFourierRepr_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, torusFourierRepr_apply,
    torusFourierRepr_apply]
private theorem hasSum_sq_vec2L2 (W : Vec2L2) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff W.fst k‖ ^ 2 + ‖mFourierCoeff W.snd k‖ ^ 2)
      (‖W‖ ^ 2) :=
  vec2L2_norm_sq W ▸
    (hasSum_sq_mFourierCoeff_torusL2 W.fst).add (hasSum_sq_mFourierCoeff_torusL2 W.snd)

/-! ### 2. Spectral Cutoff $\lambda_J$ and Unconditional Stability -/

/-- Spectral cutoff eigenvalue $\lambda_J = 4 \pi^2 \nu J$ for a positive integer $J$. -/
def lambdaJ (ν : ℝ) (J : ℕ) : ℝ := 4 * Real.pi ^ 2 * ν * (J : ℝ)
theorem lambdaJ_def (ν : ℝ) (J : ℕ) : lambdaJ ν J = 4 * Real.pi ^ 2 * ν * (J : ℝ) := by rfl
theorem lambdaJ_pos {ν : ℝ} (hν : 0 < ν) {J : ℕ} (hJ : 0 < J) : 0 < lambdaJ ν J := by
  rw [lambdaJ_def]; have := Real.pi_pos; have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  positivity

private lemma smoothSymbol_mul_tail_le_one {ν γ dt p a b : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ2 : ∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k)
    (hγ : 4 * (lambdaJ ν J) ^ (1 - p) ≤ γ) {k : Fin 2 → ℤ} (hk : (J : ℝ) < freqNormSq k) :
    smoothSymbol ν γ dt p k * (1 + 2 * |dt| * ‖linOpSymbol ν a b k‖) ≤ 1 := by
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  have hlam_gt : lambdaJ ν J < eigenval ν k := by
    rw [eigenval_def, lambdaJ_def]
    exact mul_lt_mul_of_pos_left hk (by have := Real.pi_pos; positivity)
  have hlam_pos : 0 < eigenval ν k := hlamJ_pos.trans hlam_gt
  have hrpow := Real.rpow_le_rpow hlamJ_pos.le hlam_gt.le (by linarith : 0 ≤ p - 1)
  have hsplit : (eigenval ν k) ^ p = eigenval ν k * (eigenval ν k) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hlam_pos, Real.rpow_one]
  have hinv : (lambdaJ ν J) ^ (1 - p) * (lambdaJ ν J) ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hlamJ_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
  have h1p : 0 ≤ (lambdaJ ν J) ^ (1 - p) := Real.rpow_nonneg hlamJ_pos.le _
  have hrpow_mul : eigenval ν k ≤ (lambdaJ ν J) ^ (1 - p) * (eigenval ν k) ^ p :=
    calc _ = ((lambdaJ ν J) ^ (1 - p) * (lambdaJ ν J) ^ (p - 1)) * eigenval ν k := by
            rw [hinv, one_mul]
      _ ≤ ((lambdaJ ν J) ^ (1 - p) * (eigenval ν k) ^ (p - 1)) * eigenval ν k := by gcongr
      _ = _ := by rw [hsplit]; ring
  have hexp_arg : 4 * |dt| * eigenval ν k ≤ γ * |dt| * (eigenval ν k) ^ p := by
    have : 0 ≤ (eigenval ν k) ^ p := Real.rpow_nonneg hlam_pos.le p
    calc _ ≤ 4 * |dt| * ((lambdaJ ν J) ^ (1 - p) * (eigenval ν k) ^ p) := by gcongr
      _ = (4 * (lambdaJ ν J) ^ (1 - p)) * |dt| * (eigenval ν k) ^ p := by ring
      _ ≤ _ := by gcongr
  have hsym_le : smoothSymbol ν γ dt p k ≤ Real.exp (-(4 * |dt| * eigenval ν k)) := by
    rw [smoothSymbol_def]; exact Real.exp_le_exp.mpr (by linarith)
  have hlin : 1 + 2 * |dt| * ‖linOpSymbol ν a b k‖ ≤ 1 + 4 * |dt| * eigenval ν k := by
    nlinarith [hJ2 k hk, abs_nonneg dt]
  have hexp1 : 1 + 4 * |dt| * eigenval ν k ≤ Real.exp (4 * |dt| * eigenval ν k) := by
    linarith [Real.add_one_le_exp (4 * |dt| * eigenval ν k)]
  calc smoothSymbol ν γ dt p k * (1 + 2 * |dt| * ‖linOpSymbol ν a b k‖)
      ≤ Real.exp (-(4 * |dt| * eigenval ν k)) * (1 + 4 * |dt| * eigenval ν k) := by gcongr
    _ ≤ Real.exp (-(4 * |dt| * eigenval ν k)) * Real.exp (4 * |dt| * eigenval ν k) := by gcongr
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Modewise symbol stabilization inequality $\sigma_{j,k} (1 + 2 |\Delta t| |g_{j,k}|) \le
1 + 4 |\Delta t| \lambda_J$ for all $k \in \mathbb{Z}^2$ when $\nu > 0$, $p > 1$, $J > 0$,
and $\gamma \ge 4 \lambda_J^{1 - p}$. -/
theorem lemma1_symbol_bound {ν γ dt p a b : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ : 4 * (lambdaJ ν J) ^ (1 - p) ≤ γ) (k : Fin 2 → ℤ) :
    smoothSymbol ν γ dt p k * (1 + 2 * |dt| * ‖linOpSymbol ν a b k‖) ≤
      1 + 4 * |dt| * lambdaJ ν J := by
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamJ_pos _)) hγ
  by_cases hk : freqNormSq k ≤ (J : ℝ)
  · have hsym := smoothSymbol_le_one dt p hν.le hγ_pos.le k
    have hlin : 1 + 2 * |dt| * ‖linOpSymbol ν a b k‖ ≤ 1 + 4 * |dt| * lambdaJ ν J := by
      nlinarith [hJ.1 k hk, abs_nonneg dt]
    exact (mul_le_mul hsym hlin (by positivity) zero_le_one).trans_eq (one_mul _)
  · exact (smoothSymbol_mul_tail_le_one hν hp hJ_pos hJ.2 hγ (lt_of_not_ge hk)).trans
      (by linarith [mul_nonneg (abs_nonneg dt) hlamJ_pos.le])

private lemma two_by_two_leapfrog_mode_norm_sq (w u v : ℂ) :
    ‖v‖ ^ 2 + ‖u + 2 * w * v‖ ^ 2 ≤
      (‖w‖ + Real.sqrt (1 + ‖w‖ ^ 2)) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  set r := ‖w‖; set q := Real.sqrt (1 + r ^ 2); set R := r + q; set s := q - r
  have hr : 0 ≤ r := norm_nonneg w
  have hq_sq : q ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hq1 : 1 ≤ q := by nlinarith [Real.sqrt_nonneg (1 + r ^ 2), sq_nonneg r]
  have hR_pos : 0 < R := by linarith
  have hRs : R * s = 1 := by dsimp [R, s]; linarith [hq_sq]
  have hR2_1 : R ^ 2 - 1 = 2 * r * R := by rw [← hRs]; dsimp [R, s]; ring
  have hR2_4 : R ^ 2 - 1 - 4 * r ^ 2 = 2 * r * s := by rw [hR2_1]; dsimp [R, s]; ring
  have hquad : 0 ≤ R * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + s * ‖v‖ ^ 2 := by
    have hmul : R * (R * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + s * ‖v‖ ^ 2) = (R * ‖u‖ - ‖v‖) ^ 2 := by
      calc _ = R ^ 2 * ‖u‖ ^ 2 - 2 * R * ‖u‖ * ‖v‖ + (R * s) * ‖v‖ ^ 2 := by ring
        _ = _ := by rw [hRs]; ring
    nlinarith [sq_nonneg (R * ‖u‖ - ‖v‖)]
  have hdiff : R ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) - (‖v‖ ^ 2 + (‖u‖ + 2 * r * ‖v‖) ^ 2) =
      2 * r * (R * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + s * ‖v‖ ^ 2) := by
    calc _ = (R ^ 2 - 1) * ‖u‖ ^ 2 - 4 * r * ‖u‖ * ‖v‖ +
            (R ^ 2 - 1 - 4 * r ^ 2) * ‖v‖ ^ 2 := by ring
      _ = (2 * r * R) * ‖u‖ ^ 2 - 4 * r * ‖u‖ * ‖v‖ + (2 * r * s) * ‖v‖ ^ 2 := by rw [hR2_4, hR2_1]
      _ = _ := by ring
  have htri : ‖u + 2 * w * v‖ ≤ ‖u‖ + 2 * r * ‖v‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, Complex.norm_ofNat])
  linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, mul_nonneg (by positivity : 0 ≤ 2 * r) hquad]

/-- Strict operator-norm bound $\|\Lambda G\|_2 < 1 + 4 |\Delta t| \lambda_J <
\exp(4 |\Delta t| \lambda_J)$ for the stabilized amplification operator $\Lambda G$. -/
theorem norm_lambdaGOp_lt {ν γ dt p a b : ℝ} {J : ℕ}
    (hν : 0 < ν) (hγ_pos : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ : 4 * (lambdaJ ν J) ^ (1 - p) ≤ γ) :
    ‖lambdaGOp ν γ dt p a b hν hγ_pos hdt hp‖ < 1 + 4 * |dt| * lambdaJ ν J ∧
      ‖lambdaGOp ν γ dt p a b hν hγ_pos hdt hp‖ < Real.exp (4 * |dt| * lambdaJ ν J) := by
  have hdt_pos : 0 < |dt| := abs_pos.mpr hdt
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  let S_J : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(J : ℤ)) (J : ℤ)).filter
      (fun k ↦ freqNormSq k ≤ (J : ℝ))
  have h0_mem : (0 : Fin 2 → ℤ) ∈ S_J := by
    simp only [S_J, Finset.mem_filter, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc,
      Left.neg_nonpos_iff, Nat.cast_nonneg, and_self, implies_true, freqNormSq_zero]
  let modeGain : (Fin 2 → ℤ) → ℝ := fun k ↦ smoothSymbol ν γ dt p k *
    (|dt| * ‖linOpSymbol ν a b k‖ + Real.sqrt (1 + (|dt| * ‖linOpSymbol ν a b k‖) ^ 2))
  have hball_lt : ∀ k ∈ S_J, modeGain k < 1 + 4 * |dt| * lambdaJ ν J := fun k _ ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [modeGain, smoothSymbol_zero_of_pos ν γ dt (zero_lt_one.trans hp),
        linOpSymbol_zero, norm_zero, mul_zero, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.sqrt_one, mul_one]
      linarith [mul_pos hdt_pos hlamJ_pos]
    · have heig_pos := eigenval_pos_of_ne_zero hν hk0
      have hre : eigenval ν k ≤ ‖linOpSymbol ν a b k‖ := by
        simpa [re_linOpSymbol, abs_neg, abs_of_pos heig_pos] using
          Complex.abs_re_le_norm (linOpSymbol ν a b k)
      have hr_pos : 0 < |dt| * ‖linOpSymbol ν a b k‖ := mul_pos hdt_pos (heig_pos.trans_le hre)
      have hsqrt_lt : Real.sqrt (1 + (|dt| * ‖linOpSymbol ν a b k‖) ^ 2) <
          1 + |dt| * ‖linOpSymbol ν a b k‖ := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
      exact (mul_lt_mul_of_pos_left (by linarith) (smoothSymbol_pos ν γ dt p k)).trans_le
        (lemma1_symbol_bound hν hp hJ_pos hJ hγ k)
  let M : ℝ := S_J.sup' ⟨0, h0_mem⟩ modeGain
  have hM_ge1 : 1 ≤ M :=
    (by simp [modeGain, smoothSymbol_zero_of_pos ν γ dt (zero_lt_one.trans hp)] :
      modeGain 0 = 1) ▸ Finset.le_sup' modeGain h0_mem
  have hM_all : ∀ k : Fin 2 → ℤ, modeGain k ≤ M := fun k ↦ by
    by_cases hk : freqNormSq k ≤ (J : ℝ)
    · refine Finset.le_sup' modeGain (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Icc.mpr ?_, hk⟩)
      have hisq : (k i : ℝ) ^ 2 ≤ (J : ℝ) := by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          nlinarith [freqNormSq_def k, sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
      have h_abs : |(k i : ℝ)| ≤ (J : ℝ) := by
        by_contra hgt; push Not at hgt; have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        rw [← sq_abs (k i : ℝ)] at hisq; nlinarith [abs_nonneg (k i : ℝ)]
      exact abs_le.mp (by exact_mod_cast h_abs)
    · have hsqrt_le : Real.sqrt (1 + (|dt| * ‖linOpSymbol ν a b k‖) ^ 2) ≤
          1 + |dt| * ‖linOpSymbol ν a b k‖ := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg (linOpSymbol ν a b k)]
      exact ((mul_le_mul_of_nonneg_left (by linarith) (smoothSymbol_nonneg ν γ dt p k)).trans
        (smoothSymbol_mul_tail_le_one hν hp hJ_pos hJ.2 hγ (lt_of_not_ge hk))).trans hM_ge1
  have hop_le : ‖lambdaGOp ν γ dt p a b hν hγ_pos hdt hp‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hM_ge1) fun V ↦ ?_
    have hsq : ‖lambdaGOp ν γ dt p a b hν hγ_pos hdt hp V‖ ^ 2 ≤ (M * ‖V‖) ^ 2 := by
      rw [mul_pow]
      refine hasSum_le (fun k ↦ ?_) (hasSum_sq_vec2L2 _) ((hasSum_sq_vec2L2 V).mul_left (M ^ 2))
      rw [mFourierCoeff_lambdaGOp_fst, mFourierCoeff_lambdaGOp_snd]
      set u := mFourierCoeff V.fst k; set v := mFourierCoeff V.snd k
      set σ := smoothSymbol ν γ dt p k; set w := (dt : ℂ) * linOpSymbol ν a b k
      have hw_norm : ‖w‖ = |dt| * ‖linOpSymbol ν a b k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnorm_σ : ‖(σ : ℂ)‖ = σ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothSymbol_nonneg ν γ dt p k)]
      have hmg : σ * (‖w‖ + Real.sqrt (1 + ‖w‖ ^ 2)) ≤ M := by
        simpa only [modeGain, σ, hw_norm] using hM_all k
      have hmg0 : 0 ≤ σ * (‖w‖ + Real.sqrt (1 + ‖w‖ ^ 2)) :=
        mul_nonneg (smoothSymbol_nonneg ν γ dt p k) (by positivity)
      rw [show ‖(σ : ℂ) * v‖ ^ 2 + ‖(σ : ℂ) * (u + 2 * (dt : ℂ) * linOpSymbol ν a b k * v)‖ ^ 2 =
          σ ^ 2 * (‖v‖ ^ 2 + ‖u + 2 * w * v‖ ^ 2) by
        rw [norm_mul, norm_mul, hnorm_σ, mul_pow, mul_pow,
          show u + 2 * (dt : ℂ) * linOpSymbol ν a b k * v = u + 2 * w * v by dsimp [w]; ring]; ring]
      calc σ ^ 2 * (‖v‖ ^ 2 + ‖u + 2 * w * v‖ ^ 2)
          ≤ σ ^ 2 * ((‖w‖ + Real.sqrt (1 + ‖w‖ ^ 2)) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (two_by_two_leapfrog_mode_norm_sq w u v) (sq_nonneg σ)
        _ = (σ * (‖w‖ + Real.sqrt (1 + ‖w‖ ^ 2))) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
        _ ≤ M ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by gcongr
    nlinarith [norm_nonneg (lambdaGOp ν γ dt p a b hν hγ_pos hdt hp V),
      mul_nonneg (zero_le_one.trans hM_ge1) (norm_nonneg V)]
  have hlin_lt := hop_le.trans_lt ((Finset.sup'_lt_iff ⟨0, h0_mem⟩).mpr hball_lt)
  exact ⟨hlin_lt, hlin_lt.trans (by linarith [Real.add_one_lt_exp (by positivity :
    4 * |dt| * lambdaJ ν J ≠ 0)])⟩

private lemma norm_clm_iterate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (n : ℕ) (x : E) : ‖T^[n] x‖ ≤ ‖T‖ ^ n * ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (T.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (ih x) (norm_nonneg T)).trans_eq (by rw [pow_succ']; ring))

/-- Unconditional stability bound $\|\tilde{V}^{n+1}\|_2 \le \exp(4 n |\Delta t| \lambda_J)
\|\tilde{V}^1\|_2$ for all $n \in \mathbb{N}$. -/
theorem norm_stabilizedLeapfrogVec_le {ν γ dt p a b : ℝ} {J : ℕ}
    (hν : 0 < ν) (hγ_pos : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ : 4 * (lambdaJ ν J) ^ (1 - p) ≤ γ) (V1 : Vec2L2) (n : ℕ) :
    ‖stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt hp V1 (n + 1)‖ ≤
      Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) * ‖V1‖ := by
  rw [stabilizedLeapfrogVec_succ_eq_iterate]
  have hpow := pow_le_pow_left₀ (norm_nonneg _)
    (norm_lambdaGOp_lt hν hγ_pos hdt hp hJ_pos hJ hγ).2.le n
  rw [← Real.exp_nat_mul, show (n : ℝ) * (4 * |dt| * lambdaJ ν J) =
    4 * (n : ℝ) * |dt| * lambdaJ ν J by ring] at hpow
  exact (norm_clm_iterate_le _ n V1).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg V1))

/-- Strict unconditional stability bound $\|\tilde{V}^{n+1}\|_2 < \exp(4 n |\Delta t| \lambda_J)
\|\tilde{V}^1\|_2$ for $n \ge 1$ and $\tilde{V}^1 \ne 0$. -/
theorem norm_stabilizedLeapfrogVec_lt {ν γ dt p a b : ℝ} {J : ℕ}
    (hν : 0 < ν) (hγ_pos : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ : 4 * (lambdaJ ν J) ^ (1 - p) ≤ γ) {V1 : Vec2L2} (hV1 : V1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt hp V1 (n + 1)‖ <
      Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) * ‖V1‖ := by
  rw [stabilizedLeapfrogVec_succ_eq_iterate]
  have hpow := pow_lt_pow_left₀ (norm_lambdaGOp_lt hν hγ_pos hdt hp hJ_pos hJ hγ).2
    (norm_nonneg _) (Nat.ne_of_gt hn)
  rw [← Real.exp_nat_mul, show (n : ℝ) * (4 * |dt| * lambdaJ ν J) =
    4 * (n : ℝ) * |dt| * lambdaJ ν J by ring] at hpow
  exact (norm_clm_iterate_le _ n V1).trans_lt (mul_lt_mul_of_pos_right hpow (norm_pos_iff.mpr hV1))

/-! ### 3. Truncation, Smoothing, and Splitting Estimates -/

/-- Corrected splitting constant $B = (1 + \frac{8}{3} (\Delta t)^2 (|||PL\omega|||_{2,\infty} /
|||P\omega|||_{2,\infty})^2)^{1/2}$. -/
def sharpB (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) : ℝ :=
  Real.sqrt (1 + (8 / 3 : ℝ) * dt ^ 2 *
    (supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) /
      supL2Norm T (fun s ↦ powerOp ν p (S.traj s))) ^ 2)

theorem sharpB_def (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    sharpB ν a b p T dt S = Real.sqrt (1 + (8 / 3 : ℝ) * dt ^ 2 *
      (supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) /
        supL2Norm T (fun s ↦ powerOp ν p (S.traj s))) ^ 2) := by rfl

/-- Division-free splitting factor $(|||P\omega|||_{2,\infty}^2 + \frac{8}{3} (\Delta t)^2
|||PL\omega|||_{2,\infty}^2)^{1/2}$. -/
def sharpBMul (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) : ℝ :=
  Real.sqrt (supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) ^ 2 +
    (8 / 3 : ℝ) * dt ^ 2 * supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) ^ 2)

theorem sharpBMul_def (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    sharpBMul ν a b p T dt S = Real.sqrt (supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) ^ 2 +
      (8 / 3 : ℝ) * dt ^ 2 *
        supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) ^ 2) := by rfl

/-- Unsquared splitting ratio formula from the source text, kept for counterexample comparison. -/
def paperB (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) : ℝ :=
  Real.sqrt (1 + (8 / 3 : ℝ) * dt ^ 2 *
    (supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) /
      supL2Norm T (fun s ↦ powerOp ν p (S.traj s))))

theorem paperB_def (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    paperB ν a b p T dt S = Real.sqrt (1 + (8 / 3 : ℝ) * dt ^ 2 *
      (supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) /
        supL2Norm T (fun s ↦ powerOp ν p (S.traj s)))) := by rfl

theorem sharpB_nonneg (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    0 ≤ sharpB ν a b p T dt S := Real.sqrt_nonneg _
theorem sharpBMul_nonneg (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    0 ≤ sharpBMul ν a b p T dt S := Real.sqrt_nonneg _
@[simp] theorem sharpB_neg (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    sharpB ν a b p T (-dt) S = sharpB ν a b p T dt S := by simp [sharpB_def]
@[simp] theorem sharpBMul_neg (ν a b p T dt : ℝ) (S : ExactLinSol ν a b p T) :
    sharpBMul ν a b p T (-dt) S = sharpBMul ν a b p T dt S := by simp [sharpBMul_def]

theorem sharpB_mul_supL2Norm {ν a b p T dt : ℝ} (S : ExactLinSol ν a b p T)
    (hpos : 0 < supL2Norm T (fun s ↦ powerOp ν p (S.traj s))) :
    sharpB ν a b p T dt S * supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) =
      sharpBMul ν a b p T dt S := by
  rw [sharpB_def, sharpBMul_def, ← Real.sqrt_sq hpos.le, ← Real.sqrt_mul (by positivity)]
  congr 1; rw [div_pow, Real.sq_sqrt (sq_nonneg _), add_mul, one_mul, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')]

private lemma supL2Norm_powerLinOp_eq_zero_of_supL2Norm_powerOp_eq_zero {ν a b p T : ℝ}
    (hν : 0 < ν) (S : ExactLinSol ν a b p T)
    (h0 : supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) = 0) :
    supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) = 0 := by
  have hzero : ∀ s ∈ Set.Icc 0 T, powerOp ν p (linOp ν a b (S.traj s)) = 0 := fun s hs ↦ by
    have hP0 : powerOp ν p (S.traj s) = 0 :=
      norm_eq_zero.mp (le_antisymm (h0 ▸ S.norm_powerOp_le_supL2Norm hs) (norm_nonneg _))
    have hL0 : linOp ν a b (S.traj s) = 0 := by
      refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
      rw [mFourierCoeff_linOp (S.in_linOp s hs) k, mFourierCoeff_zero_torusL2]
      by_cases hk : k = 0
      · subst hk; simp [linOpSymbol_zero]
      · have hpk : (powerSymbol ν p k : ℂ) ≠ 0 := by
          rw [powerSymbol_def]
          exact Complex.ofReal_ne_zero.mpr
            (Real.rpow_pos_of_pos (eigenval_pos_of_ne_zero hν hk) p).ne'
        have hPc : mFourierCoeff (powerOp ν p (S.traj s)) k = 0 := by
          rw [hP0, mFourierCoeff_zero_torusL2]
        rw [mFourierCoeff_powerOp (S.in_powerOp s hs) k] at hPc
        rw [(mul_eq_zero.mp hPc).resolve_left hpk, mul_zero]
    rw [hL0]; exact UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
      rw [mFourierCoeff_powerOp (inSymbolDomain_zero _) k, mFourierCoeff_zero_torusL2, mul_zero]
  rw [supL2Norm_def]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨s, hs, rfl⟩; dsimp; rw [hzero s hs, norm_zero])
    le_rfl) (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))

theorem sharpB_mul_supL2Norm_of_pos {ν a b p T dt : ℝ} (hν : 0 < ν)
    (S : ExactLinSol ν a b p T) :
    sharpB ν a b p T dt S * supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) =
      sharpBMul ν a b p T dt S := by
  rcases (supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))).eq_or_lt with h0 | hpos
  · have hPL0 := supL2Norm_powerLinOp_eq_zero_of_supL2Norm_powerOp_eq_zero hν S h0.symm
    rw [← h0, mul_zero, sharpBMul_def, ← h0, hPL0]; simp
  · exact sharpB_mul_supL2Norm S hpos

private lemma iteratedDerivWithin_uIcc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T a b y : ℝ} {k : ℕ} (hab : a ≠ b) (hsub : [[a, b]] ⊆ Set.Icc 0 T)
    (hT : 0 < T) (hf : ContDiffOn ℝ k f (Set.Icc 0 T)) (hy : y ∈ [[a, b]]) :
    iteratedDerivWithin k f [[a, b]] y = iteratedDerivWithin k f (Set.Icc 0 T) y := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  exact congrArg (fun L ↦ L (fun _ ↦ 1)) (iteratedFDerivWithin_subset (𝕜 := ℝ) (n := k) hsub
    (uniqueDiffOn_uIcc hab) (uniqueDiffOn_Icc hT) hf hy)

private lemma norm_integral_sub_sq_smul_le {x₀ x : ℝ} (h : ℝ → TorusL2) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ [[x₀, x]], ‖h t‖ ≤ M) :
    ‖∫ t in x₀..x, ((x - t) ^ 2 / 2) • h t‖ ≤ |x - x₀| ^ 3 / 6 * M := by
  have hnorm : ∀ᵐ t ∂volume.restrict (Ι x₀ x), ‖((x - t) ^ 2 / 2) • h t‖ ≤ ((x - t) ^ 2 / 2) * M :=
    ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hbound t (Set.uIoc_subset_uIcc ht)) (by positivity)
  have hint_maj : IntervalIntegrable (fun t ↦ ((x - t) ^ 2 / 2) * M) volume x₀ x :=
    Continuous.intervalIntegrable (by fun_prop) x₀ x
  have hle := intervalIntegral.norm_integral_le_abs_of_norm_le hnorm hint_maj
  have hderiv : ∀ t ∈ [[x₀, x]],
      HasDerivAt (fun s ↦ (-(x - s) ^ 3 / 6) * M) (((x - t) ^ 2 / 2) * M) t := fun t _ ↦
    (((((hasDerivAt_id t).const_sub x).pow 3).neg).div_const 6).mul_const M |>.congr_deriv
      (by dsimp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_maj,
    show ((-(x - x) ^ 3 / 6) * M) - ((-(x - x₀) ^ 3 / 6) * M) = (x - x₀) ^ 3 / 6 * M by ring,
    abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hM] at hle
  exact hle

private lemma taylorWithinEval_second_eq {ν a b p T : ℝ} (S : ExactLinSol ν a b p T)
    {t_n t_end : ℝ} (ht_n : t_n ∈ Set.Icc 0 T) (ht_end : t_end ∈ Set.Icc 0 T)
    (hne : t_n ≠ t_end) (hT : 0 < T) :
    taylorWithinEval S.traj 2 [[t_n, t_end]] t_n t_end =
      S.traj t_n + (t_end - t_n) • linOp ν a b (S.traj t_n) +
        ((2 : ℝ)⁻¹ * (t_end - t_n) ^ 2) • iteratedDerivWithin 2 S.traj (Set.Icc 0 T) t_n := by
  have hsub := Set.uIcc_subset_Icc ht_n ht_end
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDerivWithin_zero, one_smul, Nat.factorial_one, pow_one, one_mul,
    Nat.factorial_two, Nat.cast_ofNat]
  rw [iteratedDerivWithin_uIcc_eq hne hsub hT (S.contDiffOn_traj.of_le (by simp))
      Set.left_mem_uIcc,
    iteratedDerivWithin_uIcc_eq hne hsub hT (S.contDiffOn_traj.of_le (by simp))
      Set.left_mem_uIcc,
    iteratedDerivWithin_one, S.deriv_eq_linOp t_n ht_n]

/-- Sharp centered leapfrog truncation error bound $\|\tau^n\|_2 \le \frac{1}{3} |\Delta t|^3
|||\omega_{ttt}|||_{2,\infty}$ for $n \ge 1$ when $[t_{n-1}, t_{n+1}]$ lies inside $[0, T]$. -/
theorem norm_truncError_le {ν a b p T dt : ℝ} (S : ExactLinSol ν a b p T) {n : ℕ}
    (hn : 1 ≤ n) (ht_prev : leapfrogTime T dt (n - 1) ∈ Set.Icc 0 T)
    (ht_next : leapfrogTime T dt (n + 1) ∈ Set.Icc 0 T) :
    ‖truncError S dt n‖ ≤ (1 / 3 : ℝ) * |dt| ^ 3 * supL2Norm T S.thirdDeriv := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases hdt : dt = 0
  · subst hdt; rw [truncError_def, leapfrogTime_succ, add_zero]; simp [leapfrogTime_succ]
  · set t_prev := leapfrogTime T dt m; set t_n := leapfrogTime T dt (m + 1)
    set t_next := leapfrogTime T dt (m + 2)
    have ht_prev' : t_prev ∈ Set.Icc 0 T := by simpa [t_prev] using ht_prev
    have htn : t_n = t_prev + dt := leapfrogTime_succ T dt m
    have htnext : t_next = t_n + dt := leapfrogTime_succ T dt (m + 1)
    have ht_n_mem : t_n ∈ Set.Icc 0 T := by
      rw [show t_n = (t_prev + t_next) / 2 by linarith]
      exact ⟨by linarith [ht_prev'.1, ht_next.1], by linarith [ht_prev'.2, ht_next.2]⟩
    have hT_pos : 0 < T := by
      rcases lt_or_gt_of_ne (fun h ↦ hdt (by linarith) : t_prev ≠ t_next) with h | h <;>
        linarith [ht_prev'.1, ht_prev'.2, ht_next.1, ht_next.2]
    have hsub_plus := Set.uIcc_subset_Icc ht_n_mem ht_next
    have hsub_minus := Set.uIcc_subset_Icc ht_n_mem ht_prev'
    have hne_plus : t_n ≠ t_next := fun h ↦ hdt (by linarith)
    have hne_minus : t_n ≠ t_prev := fun h ↦ hdt (by linarith)
    have hsub_eq : truncError S dt (m + 1) =
        (S.traj t_next - taylorWithinEval S.traj 2 [[t_n, t_next]] t_n t_next) -
          (S.traj t_prev - taylorWithinEval S.traj 2 [[t_n, t_prev]] t_n t_prev) := by
      rw [truncError_def, taylorWithinEval_second_eq S ht_n_mem ht_next hne_plus hT_pos,
        taylorWithinEval_second_eq S ht_n_mem ht_prev' hne_minus hT_pos,
        show t_next - t_n = dt by linarith, show t_prev - t_n = -dt by linarith, neg_sq]
      have hsmul : (2 * (dt : ℂ)) • linOp ν a b (S.traj t_n) =
          dt • linOp ν a b (S.traj t_n) - (-dt) • linOp ν a b (S.traj t_n) := by
        rw [show (2 * (dt : ℂ)) = ((2 * dt : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul,
          neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul]; rfl
      change S.traj t_next - (S.traj t_prev + (2 * (dt : ℂ)) • linOp ν a b (S.traj t_n)) = _
      rw [hsmul]; abel
    have hcongr (t_e : ℝ) (hne : t_n ≠ t_e) (hsub : [[t_n, t_e]] ⊆ Set.Icc 0 T) :
        ∫ t in t_n..t_e, ((t_e - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
            iteratedDerivWithin 3 S.traj [[t_n, t_e]] t =
          ∫ t in t_n..t_e, ((t_e - t) ^ 2 / 2) • S.thirdDeriv t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [iteratedDerivWithin_uIcc_eq hne hsub hT_pos (S.contDiffOn_traj.of_le (by simp)) ht,
          ExactLinSol.thirdDeriv_def]; simp [Nat.factorial_two]
    rw [hsub_eq, taylor_integral_remainder (F := TorusL2) (n := 2) ((S.contDiffOn_traj.mono
        hsub_plus).of_le (by simp)), taylor_integral_remainder (F := TorusL2) (n := 2)
        ((S.contDiffOn_traj.mono hsub_minus).of_le (by simp)),
      hcongr t_next hne_plus hsub_plus, hcongr t_prev hne_minus hsub_minus]
    have hM := supL2Norm_nonneg T S.thirdDeriv
    have hbp := norm_integral_sub_sq_smul_le S.thirdDeriv (supL2Norm T S.thirdDeriv) hM
      fun t ht ↦ S.norm_thirdDeriv_le_supL2Norm (hsub_plus ht)
    have hbm := norm_integral_sub_sq_smul_le S.thirdDeriv (supL2Norm T S.thirdDeriv) hM
      fun t ht ↦ S.norm_thirdDeriv_le_supL2Norm (hsub_minus ht)
    rw [show t_next - t_n = dt by linarith] at hbp
    rw [show t_prev - t_n = -dt by linarith, abs_neg] at hbm
    exact (norm_sub_le _ _).trans ((add_le_add hbp hbm).trans_eq (by ring))

private lemma norm_integral_sub_smul_le {x₀ x : ℝ} (h : ℝ → TorusL2) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ [[x₀, x]], ‖h t‖ ≤ M) :
    ‖∫ t in x₀..x, (x - t) • h t‖ ≤ (1 / 2 : ℝ) * |x - x₀| ^ 2 * M := by
  have hnorm : ∀ᵐ t ∂volume.restrict (Ι x₀ x), ‖(x - t) • h t‖ ≤ |x - t| * M :=
    ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound t (Set.uIoc_subset_uIcc ht)) (abs_nonneg _)
  have hint_maj : IntervalIntegrable (fun t ↦ |x - t| * M) volume x₀ x :=
    ((continuous_const.sub continuous_id).abs.mul continuous_const).intervalIntegrable x₀ x
  have hle := intervalIntegral.norm_integral_le_abs_of_norm_le hnorm hint_maj
  have hint_eq : |∫ t in x₀..x, |x - t| * M| = (1 / 2 : ℝ) * |x - x₀| ^ 2 * M := by
    rcases le_total x₀ x with hxx | hxx
    · have hc : ∫ t in x₀..x, |x - t| * M = ∫ t in x₀..x, (x - t) * M :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hxx] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hd : ∀ t ∈ [[x₀, x]],
          HasDerivAt (fun s ↦ (-(x - s) ^ 2 / 2) * M) ((x - t) * M) t := fun t _ ↦
        (((((hasDerivAt_id t).const_sub x).pow 2).neg).div_const 2).mul_const M |>.congr_deriv
          (by dsimp only [id_eq]; ring)
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) x₀ x),
        show ((-(x - x) ^ 2 / 2) * M) - ((-(x - x₀) ^ 2 / 2) * M) =
          (1 / 2 : ℝ) * (x - x₀) ^ 2 * M by ring,
        abs_of_nonneg (by positivity), sq_abs]
    · have hc : ∫ t in x₀..x, |x - t| * M = ∫ t in x₀..x, (t - x) * M :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_ge hxx] at ht
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hd : ∀ t ∈ [[x₀, x]],
          HasDerivAt (fun s ↦ ((x - s) ^ 2 / 2) * M) ((t - x) * M) t := fun t _ ↦
        ((((hasDerivAt_id t).const_sub x).pow 2).div_const 2).mul_const M |>.congr_deriv
          (by dsimp only [id_eq]; ring)
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) x₀ x),
        show (((x - x) ^ 2 / 2) * M) - (((x - x₀) ^ 2 / 2) * M) =
          -((1 / 2 : ℝ) * (x - x₀) ^ 2 * M) by ring,
        abs_neg, abs_of_nonneg (by positivity), sq_abs]
  exact hle.trans_eq hint_eq

/-- Initial-step Taylor truncation error bound $\|\tau^0\|_2 \le \frac{1}{2} |\Delta t|^2
|||\omega_{tt}|||_{2,\infty}$ when $t_0, t_1 \in [0, T]$. -/
theorem norm_truncErrorZero_le {ν a b p T dt : ℝ} (S : ExactLinSol ν a b p T) (hT : 0 < T)
    (ht0 : leapfrogTime T dt 0 ∈ Set.Icc 0 T) (ht1 : leapfrogTime T dt 1 ∈ Set.Icc 0 T) :
    ‖truncErrorZero S dt‖ ≤ (1 / 2 : ℝ) * |dt| ^ 2 * supL2Norm T S.secondDeriv := by
  by_cases hdt : dt = 0
  · subst hdt
    rw [truncErrorZero_def, leapfrogTime_of_nonneg T le_rfl 1, leapfrogTime_of_nonneg T le_rfl 0]
    simp
  · set t0 := leapfrogTime T dt 0
    set t1 := leapfrogTime T dt 1
    have ht1_eq : t1 = t0 + dt := leapfrogTime_succ T dt 0
    have hne : t0 ≠ t1 := fun h ↦ hdt (by linarith)
    have hsub : [[t0, t1]] ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ht0 ht1
    have htay : taylorWithinEval S.traj 1 [[t0, t1]] t0 t1 =
        S.traj t0 + (dt : ℂ) • linOp ν a b (S.traj t0) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, one_smul, Nat.factorial_one, pow_one, one_mul]
      rw [iteratedDerivWithin_uIcc_eq hne hsub hT (S.contDiffOn_traj.of_le (by simp))
          Set.left_mem_uIcc,
        iteratedDerivWithin_one, S.deriv_eq_linOp t0 ht0, show t1 - t0 = dt by linarith,
        Complex.coe_smul]
      rfl
    have hsub_eq : truncErrorZero S dt =
        S.traj t1 - taylorWithinEval S.traj 1 [[t0, t1]] t0 t1 := by
      rw [truncErrorZero_def, htay]
    have hcongr :
        ∫ t in t0..t1, ((t1 - t) ^ 1 / (Nat.factorial 1 : ℝ)) •
            iteratedDerivWithin 2 S.traj [[t0, t1]] t =
          ∫ t in t0..t1, (t1 - t) • S.secondDeriv t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [iteratedDerivWithin_uIcc_eq hne hsub hT (S.contDiffOn_traj.of_le (by simp)) ht,
          ExactLinSol.secondDeriv_def]
        simp
    have hcont2 : ContinuousOn S.secondDeriv (Set.Icc 0 T) :=
      (S.contDiffOn_traj.continuousOn_iteratedDerivWithin (m := 2) (by simp)
        (uniqueDiffOn_Icc hT)).congr fun t _ ↦ ExactLinSol.secondDeriv_def S t
    rw [hsub_eq,
      taylor_integral_remainder (F := TorusL2) (n := 1)
        ((S.contDiffOn_traj.mono hsub).of_le (by simp)),
      hcongr]
    have hb := norm_integral_sub_smul_le S.secondDeriv (supL2Norm T S.secondDeriv)
      (supL2Norm_nonneg T S.secondDeriv) fun t ht ↦
        norm_le_supL2Norm_of_continuousOn hcont2 (hsub ht)
    rwa [show t1 - t0 = dt by linarith] at hb

/-- Initial-step $L^2$ discrepancy bound $\|V^1 - \tilde{V}^1\|_2 \le \frac{1}{2} |\Delta t|^2
|||\omega_{tt}|||_{2,\infty}$ when $\tilde{V}^1 = [\omega(t_0), \omega(t_0) + \Delta t \, L
\omega(t_0)]^T$ and $t_0, t_1 \in [0, T]$. -/
theorem norm_exactLeapfrogVec_one_sub_init_le {ν a b p T dt : ℝ} (S : ExactLinSol ν a b p T)
    (hT : 0 < T) (ht0 : leapfrogTime T dt 0 ∈ Set.Icc 0 T)
    (ht1 : leapfrogTime T dt 1 ∈ Set.Icc 0 T) :
    ‖exactLeapfrogVec S dt 1 -
      WithLp.toLp 2 (S.traj (leapfrogTime T dt 0),
        S.traj (leapfrogTime T dt 0) + (dt : ℂ) • linOp ν a b (S.traj (leapfrogTime T dt 0)))‖ ≤
      (1 / 2 : ℝ) * |dt| ^ 2 * supL2Norm T S.secondDeriv := by
  rw [norm_exactLeapfrogVec_one_sub_init]
  exact norm_truncErrorZero_le S hT ht0 ht1

private lemma norm_sub_smoothOp_apply_le {ν γ dt p : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {f : TorusL2} (hf : InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) f) :
    ‖f - smoothOp ν γ dt p hν hγ f‖ ≤ γ * |dt| * ‖powerOp ν p f‖ := by
  have hsq : ‖f - smoothOp ν γ dt p hν hγ f‖ ^ 2 ≤ (γ * |dt| * ‖powerOp ν p f‖) ^ 2 := by
    rw [mul_pow, powerOp_def]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_mFourierCoeff_torusL2 _)
      ((hasSum_sq_fourierMul hf).mul_left ((γ * |dt|) ^ 2))
    rw [mFourierCoeff_sub_torusL2, mFourierCoeff_smoothOp,
      show mFourierCoeff f k - (smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff f k =
        ((1 - smoothSymbol ν γ dt p k : ℝ) : ℂ) * mFourierCoeff f k by push_cast; ring,
      norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1_sub : 0 ≤ 1 - smoothSymbol ν γ dt p k := by linarith [smoothSymbol_le_one dt p hν hγ k]
    have h_exp : 1 - smoothSymbol ν γ dt p k ≤ γ * |dt| * powerSymbol ν p k := by
      rw [smoothSymbol_def, ← powerSymbol_def,
        show -γ * |dt| * powerSymbol ν p k = -(γ * |dt| * powerSymbol ν p k) by ring]
      linarith [Real.add_one_le_exp (-(γ * |dt| * powerSymbol ν p k))]
    have h_abs : |1 - smoothSymbol ν γ dt p k| ^ 2 ≤ (γ * |dt|) ^ 2 * |powerSymbol ν p k| ^ 2 := by
      rw [abs_of_nonneg h1_sub, abs_of_nonneg (powerSymbol_nonneg p hν k)]
      exact (pow_le_pow_left₀ h1_sub h_exp 2).trans_eq (by ring)
    nlinarith [sq_nonneg ‖mFourierCoeff f k‖]
  nlinarith [norm_nonneg (f - smoothOp ν γ dt p hν hγ f),
    mul_nonneg (mul_nonneg hγ (abs_nonneg dt)) (norm_nonneg (powerOp ν p f))]

/-- Smoothing residual estimate $\|\omega(t) - S \omega(t)\|_2 \le \gamma |\Delta t|
|||P\omega|||_{2,\infty}$ for $t \in [0, T]$. -/
theorem norm_sub_smoothOp_le {ν γ dt p a b T : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (S : ExactLinSol ν a b p T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖S.traj t - smoothOp ν γ dt p hν hγ (S.traj t)‖ ≤
      γ * |dt| * supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) :=
  (norm_sub_smoothOp_apply_le (dt := dt) hν hγ (S.in_powerOp t ht)).trans
    (mul_le_mul_of_nonneg_left (S.norm_powerOp_le_supL2Norm ht) (by positivity))

/-- Weighted smoothing residual estimate $|\Delta t| \|L \omega(t) - S L \omega(t)\|_2 \le
\gamma (\Delta t)^2 |||P L \omega|||_{2,\infty}$ for $t \in [0, T]$. -/
theorem abs_dt_mul_norm_linOp_sub_smoothOp_le {ν γ dt p a b T : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (S : ExactLinSol ν a b p T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |dt| * ‖linOp ν a b (S.traj t) - smoothOp ν γ dt p hν hγ (linOp ν a b (S.traj t))‖ ≤
      γ * dt ^ 2 * supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) := by
  have h1 := (norm_sub_smoothOp_apply_le (dt := dt) hν hγ (S.in_powerLinOp t ht)).trans
    (mul_le_mul_of_nonneg_left (S.norm_powerLinOp_le_supL2Norm ht) (by positivity))
  calc |dt| * ‖linOp ν a b (S.traj t) - smoothOp ν γ dt p hν hγ (linOp ν a b (S.traj t))‖
      ≤ |dt| * (γ * |dt| * supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))) := by gcongr
    _ = γ * dt ^ 2 * supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) := by
          rw [← mul_assoc, mul_left_comm |dt| γ |dt|, ← sq, sq_abs]

/-- Division-free splitting estimate $\|G V^n - \Lambda G V^n\|_2 \le \gamma \sqrt{3} |\Delta t|
\bigl(|||P\omega|||_{2,\infty}^2 + \tfrac{8}{3} (\Delta t)^2
|||P L \omega|||_{2,\infty}^2\bigr)^{1/2}$. -/
theorem norm_gVecApply_sub_lambdaGOp_le_mul {ν γ dt p a b T : ℝ}
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p)
    (S : ExactLinSol ν a b p T) {n : ℕ}
    (ht_prev : leapfrogTime T dt (n - 1) ∈ Set.Icc 0 T)
    (ht_curr : leapfrogTime T dt n ∈ Set.Icc 0 T) :
    ‖gVecApply ν dt a b (exactLeapfrogVec S dt n) -
        lambdaGOp ν γ dt p a b hν hγ hdt hp (exactLeapfrogVec S dt n)‖ ≤
      γ * Real.sqrt 3 * |dt| * sharpBMul ν a b p T dt S := by
  set Vn := exactLeapfrogVec S dt n
  have hVn_fst : Vn.fst = S.traj (leapfrogTime T dt (n - 1)) := exactLeapfrogVec_fst S dt n
  have hVn_snd : Vn.snd = S.traj (leapfrogTime T dt n) := exactLeapfrogVec_snd S dt n
  set supPw := supL2Norm T (fun s ↦ powerOp ν p (S.traj s))
  set supPLw := supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))
  have hsupPw := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have hsupPLw := supL2Norm_nonneg T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))
  have hGV_eq : lambdaGOp ν γ dt p a b hν hγ hdt hp Vn =
      lambdaOp ν γ dt p hν.le hγ.le (gVecApply ν dt a b Vn) :=
    (lambdaOp_gVecApply_eq_lambdaGOp ν γ dt p a b hν hγ hdt hp Vn
      (hVn_snd ▸ S.in_linOp _ ht_curr)).symm
  have hfst : ‖(gVecApply ν dt a b Vn - lambdaGOp ν γ dt p a b hν hγ hdt hp Vn).fst‖ ≤
      γ * |dt| * supPw := by
    rw [WithLp.sub_fst, hGV_eq, lambdaOp_fst, gVecApply_fst, hVn_snd]
    exact norm_sub_smoothOp_le hν.le hγ.le S ht_curr
  have hsnd_tri : ‖(gVecApply ν dt a b Vn - lambdaGOp ν γ dt p a b hν hγ hdt hp Vn).snd‖ ≤
      γ * |dt| * supPw + 2 * (γ * dt ^ 2 * supPLw) := by
    rw [WithLp.sub_snd, hGV_eq, lambdaOp_snd, gVecApply_snd, map_add, map_smul, add_sub_add_comm,
      ← smul_sub, hVn_fst, hVn_snd]
    have h2 : ‖(2 * (dt : ℂ)) • (linOp ν a b (S.traj (leapfrogTime T dt n)) -
          smoothOp ν γ dt p hν.le hγ.le (linOp ν a b (S.traj (leapfrogTime T dt n))))‖ ≤
        2 * (γ * dt ^ 2 * supPLw) := by
      rw [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_dt_mul_norm_linOp_sub_smoothOp_le hν.le hγ.le S ht_curr)
        zero_le_two
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_smoothOp_le hν.le hγ.le S ht_prev) h2)
  have hsq_snd : ‖(gVecApply ν dt a b Vn - lambdaGOp ν γ dt p a b hν hγ hdt hp Vn).snd‖ ^ 2 ≤
      2 * (γ * |dt| * supPw) ^ 2 + 8 * (γ * dt ^ 2 * supPLw) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hsnd_tri 2).trans
      (by nlinarith [sq_nonneg (γ * |dt| * supPw - 2 * (γ * dt ^ 2 * supPLw))])
  have hsq_tot : ‖gVecApply ν dt a b Vn - lambdaGOp ν γ dt p a b hν hγ hdt hp Vn‖ ^ 2 ≤
      (γ * Real.sqrt 3 * |dt| * sharpBMul ν a b p T dt S) ^ 2 := by
    rw [vec2L2_norm_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3),
      sharpBMul_def, Real.sq_sqrt (by positivity), sq_abs]
    have hsum := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hfst 2) hsq_snd
    have halg : (γ * |dt| * supPw) ^ 2 + (2 * (γ * |dt| * supPw) ^ 2 +
        8 * (γ * dt ^ 2 * supPLw) ^ 2) =
        γ ^ 2 * 3 * dt ^ 2 * (supPw ^ 2 + 8 / 3 * dt ^ 2 * supPLw ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    dsimp only [supPw, supPLw] at hsum halg; linarith
  nlinarith [norm_nonneg (gVecApply ν dt a b Vn - lambdaGOp ν γ dt p a b hν hγ hdt hp Vn),
    mul_nonneg (mul_nonneg (mul_nonneg hγ.le (Real.sqrt_nonneg 3)) (abs_nonneg dt))
      (sharpBMul_nonneg ν a b p T dt S)]

/-- Sharp splitting estimate $\|G V^n - \Lambda G V^n\|_2 \le \gamma B \sqrt{3} |\Delta t|
|||P\omega|||_{2,\infty}$ using the corrected constant `sharpB`. -/
theorem norm_gVecApply_sub_lambdaGOp_le {ν γ dt p a b T : ℝ}
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p)
    (S : ExactLinSol ν a b p T) {n : ℕ}
    (ht_prev : leapfrogTime T dt (n - 1) ∈ Set.Icc 0 T)
    (ht_curr : leapfrogTime T dt n ∈ Set.Icc 0 T) :
    ‖gVecApply ν dt a b (exactLeapfrogVec S dt n) -
        lambdaGOp ν γ dt p a b hν hγ hdt hp (exactLeapfrogVec S dt n)‖ ≤
      γ * sharpB ν a b p T dt S * Real.sqrt 3 * |dt| *
        supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) :=
  (norm_gVecApply_sub_lambdaGOp_le_mul hν hγ hdt hp S ht_prev ht_curr).trans_eq
    (by rw [← sharpB_mul_supL2Norm_of_pos hν S]; ring)

/-! ### 4. Forward and Backward $L^2$ Error Estimates -/

private lemma geom_recurrence_le {e : ℕ → ℝ} {q c : ℝ} (hq : 1 < q) (k : ℕ)
    (hrec : ∀ m : ℕ, 1 ≤ m → m ≤ k → e (m + 1) ≤ q * e m + c) :
    e (k + 1) ≤ q ^ k * e 1 + ((q ^ k - 1) / (q - 1)) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
      have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
      calc e (k + 1 + 1) ≤ q * e (k + 1) + c := hrec (k + 1) (Nat.le_add_left 1 k) le_rfl
        _ ≤ q * (q ^ k * e 1 + ((q ^ k - 1) / (q - 1)) * c) + c :=
            by gcongr; exact ih fun m hm1 hmk ↦ hrec m hm1 (hmk.trans (Nat.le_succ k))
        _ = q ^ (k + 1) * e 1 + ((q ^ (k + 1) - 1) / (q - 1)) * c := by field_simp [hq1]; ring

private lemma general_error_bound_succ {ν γ dt p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hγ_pos : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p)) (S : ExactLinSol ν a b p T) (V1 : Vec2L2) (k : ℕ)
    (ht_all : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      leapfrogTime T dt (m - 1) ∈ Set.Icc 0 T ∧ leapfrogTime T dt m ∈ Set.Icc 0 T ∧
        leapfrogTime T dt (m + 1) ∈ Set.Icc 0 T) :
    ‖exactLeapfrogVec S dt (k + 1) -
        stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt hp V1 (k + 1)‖ ≤
      Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) * ‖exactLeapfrogVec S dt 1 - V1‖ +
        Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
          (Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) - 1) *
          supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
        (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
          (Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) - 1) * supL2Norm T S.thirdDeriv := by
  have hdt_pos := abs_pos.mpr hdt
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  set q := 1 + 4 * |dt| * lambdaJ ν J
  have hq : 1 < q := by dsimp [q]; linarith [mul_pos hdt_pos hlamJ_pos]
  have hnorm_op := (norm_lambdaGOp_lt hν hγ_pos hdt hp hJ_pos hJ (le_of_eq hγ_eq.symm)).1.le
  set supPw := supL2Norm T (fun s ↦ powerOp ν p (S.traj s))
  set supThird := supL2Norm T S.thirdDeriv; set B := sharpB ν a b p T dt S
  set c := γ * B * Real.sqrt 3 * |dt| * supPw + (1 / 3 : ℝ) * |dt| ^ 3 * supThird
  set e : ℕ → ℝ := fun m ↦
    ‖exactLeapfrogVec S dt m - stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt hp V1 m‖
  have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ k → e (m + 1) ≤ q * e m + c := fun m hm1 hmk ↦ by
    obtain ⟨ht_prev, ht_curr, ht_next⟩ := ht_all m hm1 hmk
    set Vm := exactLeapfrogVec S dt m
    set Vtm := stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt hp V1 m
    have hsplit : exactLeapfrogVec S dt (m + 1) -
          stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt hp V1 (m + 1) =
        lambdaGOp ν γ dt p a b hν hγ_pos hdt hp (Vm - Vtm) +
          (gVecApply ν dt a b Vm - lambdaGOp ν γ dt p a b hν hγ_pos hdt hp Vm) +
          truncErrorVec S dt m := by
      rw [exactLeapfrogVec_succ S dt hm1,
        stabilizedLeapfrogVec_step ν γ dt p a b hν hγ_pos hdt hp V1 hm1, map_sub]; abel
    have hs1 := ((lambdaGOp ν γ dt p a b hν hγ_pos hdt hp).le_opNorm (Vm - Vtm)).trans
      (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _))
    have hs2 := norm_gVecApply_sub_lambdaGOp_le hν hγ_pos hdt hp S ht_prev ht_curr
    have hs3 : ‖truncErrorVec S dt m‖ ≤ (1 / 3 : ℝ) * |dt| ^ 3 * supThird :=
      (norm_truncErrorVec S dt m).symm ▸ norm_truncError_le S hm1 ht_prev ht_next
    have htri : e (m + 1) ≤ ‖lambdaGOp ν γ dt p a b hν hγ_pos hdt hp (Vm - Vtm)‖ +
        ‖gVecApply ν dt a b Vm - lambdaGOp ν γ dt p a b hν hγ_pos hdt hp Vm‖ +
        ‖truncErrorVec S dt m‖ := by
      dsimp only [e]; rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact htri.trans ((add_le_add (add_le_add hs1 hs2) hs3).trans_eq (by ring))
  have hgeom := geom_recurrence_le hq k hrec; dsimp only [e] at hgeom
  rw [stabilizedLeapfrogVec_one] at hgeom
  have hq_exp : q ≤ Real.exp (4 * |dt| * lambdaJ ν J) := by
    dsimp [q]; linarith [Real.add_one_le_exp (4 * |dt| * lambdaJ ν J)]
  have hqk_exp : q ^ k ≤ Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) := by
    have hp1 := pow_le_pow_left₀ (by dsimp [q]; positivity : 0 ≤ q) hq_exp k
    rw [← Real.exp_nat_mul] at hp1
    simpa only [show (k : ℝ) * (4 * |dt| * lambdaJ ν J) =
      4 * (k : ℝ) * |dt| * lambdaJ ν J by ring] using hp1
  have hterm1 := mul_le_mul_of_nonneg_right hqk_exp (norm_nonneg (exactLeapfrogVec S dt 1 - V1))
  have hgeom_alg : ((q ^ k - 1) / (q - 1)) * c =
      Real.sqrt 3 * B * (lambdaJ ν J) ^ (-p) * (q ^ k - 1) * supPw +
        (12 * lambdaJ ν J)⁻¹ * dt ^ 2 * (q ^ k - 1) * supThird := by
    have hpow : (lambdaJ ν J) ^ (1 - p) / lambdaJ ν J = (lambdaJ ν J) ^ (-p) := by
      rw [show (1 - p : ℝ) = 1 + (-p) by ring, Real.rpow_add hlamJ_pos, Real.rpow_one,
        mul_div_cancel_left₀ _ hlamJ_pos.ne']
    dsimp [c]; rw [show q - 1 = 4 * |dt| * lambdaJ ν J by dsimp [q]; ring, hγ_eq, mul_add]
    rw [show (q ^ k - 1) / (4 * |dt| * lambdaJ ν J) *
        (4 * (lambdaJ ν J) ^ (1 - p) * B * Real.sqrt 3 * |dt| * supPw) =
        Real.sqrt 3 * B * ((lambdaJ ν J) ^ (1 - p) / lambdaJ ν J) * (q ^ k - 1) * supPw by
      field_simp [hdt_pos.ne', hlamJ_pos.ne'], hpow,
      show (q ^ k - 1) / (4 * |dt| * lambdaJ ν J) * ((1 / 3 : ℝ) * |dt| ^ 3 * supThird) =
        (12 * lambdaJ ν J)⁻¹ * dt ^ 2 * (q ^ k - 1) * supThird by
      field_simp [hdt_pos.ne', hlamJ_pos.ne']; rw [← sq_abs dt]; ring]
  have hB := sharpB_nonneg ν a b p T dt S
  have hsup1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have hsup2 := supL2Norm_nonneg T S.thirdDeriv
  have hdiff : q ^ k - 1 ≤ Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) - 1 := by linarith
  have hterm2 : ((q ^ k - 1) / (q - 1)) * c ≤
      Real.sqrt 3 * B * (lambdaJ ν J) ^ (-p) *
        (Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) - 1) * supPw +
        (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
        (Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) - 1) * supThird := by
    rw [hgeom_alg]; gcongr
  dsimp only [e, B, supPw, supThird] at hgeom hterm1 hterm2; linarith

/-- Forward stabilized leapfrog $L^2$ error bound with sharp truncation constant
$(12\lambda_J)^{-1}$ and corrected splitting factor `sharpB`. -/
theorem forward_error_bound {ν γ dt p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt : 0 < dt) (S : ExactLinSol ν a b p T) (V1 : Vec2L2) {n : ℕ}
    (hn : 1 ≤ n) (hnT : (n : ℝ) * dt ≤ T) :
    ‖exactLeapfrogVec S dt n -
        stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne' hp V1 n‖ ≤
      Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) * ‖exactLeapfrogVec S dt 1 - V1‖ +
        Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
          (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) *
          supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
        (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
          (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) * supL2Norm T S.thirdDeriv := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmem : ∀ j : ℕ, j ≤ k + 1 → leapfrogTime T dt j ∈ Set.Icc 0 T := fun j hj ↦ by
    rw [leapfrogTime_of_nonneg T hdt.le j]
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hdt.le).trans hnT⟩
  have hbase := general_error_bound_succ hν hγ_pos hdt.ne' hp hJ_pos hJ hγ_eq S V1 k
    fun m _ hmk ↦ ⟨hmem (m - 1) (by omega), hmem m (by omega), hmem (m + 1) (by omega)⟩
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  have hexp_le : Real.exp (4 * (k : ℝ) * |dt| * lambdaJ ν J) ≤
      Real.exp (4 * lambdaJ ν J * (((k + 1 : ℕ) : ℝ) * dt)) := by
    rw [abs_of_pos hdt]; refine Real.exp_le_exp.mpr ?_
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    nlinarith [mul_le_mul_of_nonneg_right hk_le hdt.le]
  have hB := sharpB_nonneg ν a b p T dt S
  have hsup1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have hsup2 := supL2Norm_nonneg T S.thirdDeriv
  refine hbase.trans ?_; gcongr

private def asymQuadConst {ν a b : ℝ} (p T lamJ : ℝ) (S : ExactLinSol ν a b p T) : ℝ :=
  Real.sqrt 3 * lamJ ^ (-p) * (Real.exp (4 * lamJ * T) - 1) *
      ((4 / 3 : ℝ) * supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) ^ 2 /
        supL2Norm T (fun s ↦ powerOp ν p (S.traj s))) +
    (12 * lamJ)⁻¹ * (Real.exp (4 * lamJ * T) - 1) * supL2Norm T S.thirdDeriv

private lemma asymQuadConst_nonneg {ν a b p T lamJ : ℝ} (hlamJ : 0 < lamJ) (hT : 0 < T)
    (S : ExactLinSol ν a b p T) : 0 ≤ asymQuadConst p T lamJ S := by
  have h1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have h2 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))
  have h3 := supL2Norm_nonneg T S.thirdDeriv
  have hK : 0 ≤ Real.exp (4 * lamJ * T) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  dsimp [asymQuadConst]; positivity

private lemma sharpBMul_le_quad {ν a b p T dt : ℝ} (hν : 0 < ν) (S : ExactLinSol ν a b p T) :
    sharpBMul ν a b p T dt S ≤
      supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
        ((4 / 3 : ℝ) * supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) ^ 2 /
          supL2Norm T (fun s ↦ powerOp ν p (S.traj s))) * dt ^ 2 := by
  set supPw := supL2Norm T (fun s ↦ powerOp ν p (S.traj s))
  set supPLw := supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))
  rcases (supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))).eq_or_lt with h0 | hpos
  · have hPL0 := supL2Norm_powerLinOp_eq_zero_of_supL2Norm_powerOp_eq_zero hν S h0.symm
    rw [sharpBMul_def]; dsimp [supPw, supPLw]; rw [← h0, hPL0]; simp
  · rw [sharpBMul_def, Real.sqrt_le_left (by positivity)]
    have hcross : 2 * supPw * (((4 / 3 : ℝ) * supPLw ^ 2 / supPw) * dt ^ 2) =
        (8 / 3 : ℝ) * dt ^ 2 * supPLw ^ 2 := by
      rw [show 2 * supPw * (((4 / 3 : ℝ) * supPLw ^ 2 / supPw) * dt ^ 2) =
        2 * (supPw / supPw) * (4 / 3 : ℝ) * dt ^ 2 * supPLw ^ 2 by ring, div_self hpos.ne']; ring
    nlinarith [sq_nonneg (((4 / 3 : ℝ) * supPLw ^ 2 / supPw) * dt ^ 2)]

private lemma asymptotic_quad_step {ν p a b T lamJ dt t : ℝ} (hν : 0 < ν) (hlamJ : 0 < lamJ)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (S : ExactLinSol ν a b p T) :
    Real.sqrt 3 * sharpB ν a b p T dt S * lamJ ^ (-p) * (Real.exp (4 * lamJ * t) - 1) *
        supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
      (12 * lamJ)⁻¹ * dt ^ 2 * (Real.exp (4 * lamJ * t) - 1) * supL2Norm T S.thirdDeriv ≤
      Real.sqrt 3 * lamJ ^ (-p) * (Real.exp (4 * lamJ * t) - 1) *
          supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
        asymQuadConst p T lamJ S * dt ^ 2 := by
  set supPw := supL2Norm T (fun s ↦ powerOp ν p (S.traj s))
  set supPLw := supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))
  set supThird := supL2Norm T S.thirdDeriv
  have hsup1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have hsup2 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s)))
  have hsup3 := supL2Norm_nonneg T S.thirdDeriv
  have hexp0 : 0 ≤ Real.exp (4 * lamJ * t) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hexp_sub : Real.exp (4 * lamJ * t) - 1 ≤ Real.exp (4 * lamJ * T) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (by positivity))) 1
  rw [show Real.sqrt 3 * sharpB ν a b p T dt S * lamJ ^ (-p) * (Real.exp (4 * lamJ * t) - 1) *
      supPw = Real.sqrt 3 * lamJ ^ (-p) * (Real.exp (4 * lamJ * t) - 1) *
        (sharpB ν a b p T dt S * supPw) by ring, sharpB_mul_supL2Norm_of_pos (dt := dt) hν S]
  have h1 := mul_le_mul_of_nonneg_left (sharpBMul_le_quad (dt := dt) hν S)
    (by positivity : 0 ≤ Real.sqrt 3 * lamJ ^ (-p) * (Real.exp (4 * lamJ * t) - 1))
  have hq1 : Real.sqrt 3 * lamJ ^ (-p) * (Real.exp (4 * lamJ * t) - 1) *
      ((4 / 3 : ℝ) * supPLw ^ 2 / supPw) * dt ^ 2 ≤
      Real.sqrt 3 * lamJ ^ (-p) * (Real.exp (4 * lamJ * T) - 1) *
        ((4 / 3 : ℝ) * supPLw ^ 2 / supPw) * dt ^ 2 := by gcongr
  have hq2 : (12 * lamJ)⁻¹ * (Real.exp (4 * lamJ * t) - 1) * supThird * dt ^ 2 ≤
      (12 * lamJ)⁻¹ * (Real.exp (4 * lamJ * T) - 1) * supThird * dt ^ 2 := by gcongr
  dsimp only [asymQuadConst]; linarith

/-- Uniform $O(\Delta t)^2$ forward error estimate for fixed PDE solution and cutoff $J$. -/
theorem forward_error_bound_asymptotic {ν γ p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hT : 0 < T) (S : ExactLinSol ν a b p T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {dt : ℝ} (hdt : 0 < dt) {n : ℕ}, 1 ≤ n → (n : ℝ) * dt ≤ T → ∀ V1 : Vec2L2,
        ‖exactLeapfrogVec S dt n -
            stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne' hp V1 n‖ ≤
          Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) * ‖exactLeapfrogVec S dt 1 - V1‖ +
            Real.sqrt 3 * (lambdaJ ν J) ^ (-p) *
              (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) *
              supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) + C * dt ^ 2 := by
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  refine ⟨asymQuadConst p T (lambdaJ ν J) S, asymQuadConst_nonneg hlamJ_pos hT S,
    fun {dt} hdt {n} hn hnT V1 ↦ ?_⟩
  have hbase := forward_error_bound hν hp hJ_pos hJ hγ_pos hγ_eq hdt S V1 hn hnT
  have hstep := asymptotic_quad_step (p := p) (dt := dt) (t := (n : ℝ) * dt) hν hlamJ_pos
    (by positivity) hnT S
  linarith

/-- Numerical smoothing-error decay verification for $T = 10^{-3}$, $\lambda_J = 2000$, and
$p = 3.25$: $\lambda_J^{-p} \exp(4 \lambda_J T) < 5.572 \times 10^{-8}$. -/
theorem remark1_numerical_bound :
    let T : ℝ := 1e-3; let lamJ : ℝ := 2000; let p : ℝ := 3.25
    lamJ ^ (-p) * Real.exp (4 * lamJ * T) < 5.572e-8 := by
  dsimp only
  have hexp_lt : Real.exp (4 * (2000 : ℝ) * 1e-3) < (2.7182818286 : ℝ) ^ 8 := by
    rw [show 4 * (2000 : ℝ) * 1e-3 = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h125_gt : (3.3437 : ℝ) < (125 : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) (by norm_num : (3.3437 : ℝ) ^ (4 : ℕ) < 125)
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; linarith
  have h2000 : (2000 : ℝ) ^ (3.25 : ℝ) > 8192 * 125 ^ 3 * 3.3437 := by
    rw [show (3.25 : ℝ) = 13 / 4 by norm_num, show (2000 : ℝ) = 2 ^ 4 * 125 by norm_num,
      Real.mul_rpow (by positivity) (by positivity)]
    have h16 : ((2 : ℝ) ^ 4 : ℝ) ^ (13 / 4 : ℝ) = 8192 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h125 : (125 : ℝ) ^ (13 / 4 : ℝ) = 125 ^ 3 * (125 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (13 / 4 : ℝ) = 3 + 1 / 4 by norm_num, Real.rpow_add (by positivity),
        show (125 : ℝ) ^ (3 : ℝ) = 125 ^ 3 by norm_cast]
    rw [h16, h125]; nlinarith
  rw [Real.rpow_neg (by norm_num), inv_mul_eq_div,
    div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  nlinarith [(by norm_num : (2.7182818286 : ℝ) ^ 8 < 5.572e-8 * (8192 * 125 ^ 3 * 3.3437))]

/-- Time-reversed stabilized leapfrog $L^2$ error bound with sharp truncation constant
$(12\lambda_J)^{-1}$ and corrected splitting factor `sharpB` (valid for all $n \ge 0$ with
$(n + 1)|\Delta t| \le T$, in particular $n = 1, \dots, N$). -/
theorem backward_error_bound {ν γ dt p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt : dt < 0) (S : ExactLinSol ν a b p T) {n : ℕ}
    (hnT : ((n : ℝ) + 1) * |dt| ≤ T) {V1 : Vec2L2} {δ : ℝ}
    (hδ : ‖exactLeapfrogVec S dt 1 - V1‖ ≤ δ) :
    ‖exactLeapfrogVec S dt (n + 1) -
        stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne hp V1 (n + 1)‖ ≤
      Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
          (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) *
          supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
        (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
          (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) * supL2Norm T S.thirdDeriv +
        δ * Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) := by
  have hmem : ∀ j : ℕ, j ≤ n + 1 → leapfrogTime T dt j ∈ Set.Icc 0 T := fun j hj ↦ by
    rw [leapfrogTime_of_neg T hdt j]
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ≤ (n : ℝ) + 1)
      (abs_nonneg dt)
    exact ⟨by linarith, by linarith [mul_nonneg (Nat.cast_nonneg j) (abs_nonneg dt)]⟩
  have hbase := general_error_bound_succ hν hγ_pos hdt.ne hp hJ_pos hJ hγ_eq S V1 n
    fun m _ hmn ↦ ⟨hmem (m - 1) (by omega), hmem m (by omega), hmem (m + 1) (by omega)⟩
  have h1 : Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) * ‖exactLeapfrogVec S dt 1 - V1‖ ≤
      δ * Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le
  linarith

/-- Uniform $O(\Delta t)^2$ backward error estimate for $\Delta t < 0$ and
$(n + 1)|\Delta t| \le T$. -/
theorem backward_error_bound_asymptotic {ν γ p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hT : 0 < T) (S : ExactLinSol ν a b p T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {dt : ℝ} (hdt : dt < 0) {n : ℕ}, ((n : ℝ) + 1) * |dt| ≤ T →
        ∀ (V1 : Vec2L2) {δ : ℝ}, ‖exactLeapfrogVec S dt 1 - V1‖ ≤ δ →
        ‖exactLeapfrogVec S dt (n + 1) -
            stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne hp V1 (n + 1)‖ ≤
          Real.sqrt 3 * (lambdaJ ν J) ^ (-p) *
              (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) *
              supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
            δ * Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) + C * dt ^ 2 := by
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  refine ⟨asymQuadConst p T (lambdaJ ν J) S, asymQuadConst_nonneg hlamJ_pos hT S,
    fun {dt} hdt {n} hnT V1 {δ} hδ ↦ ?_⟩
  have hbase := backward_error_bound hν hp hJ_pos hJ hγ_pos hγ_eq hdt S hnT hδ
  have hnT' : (n : ℝ) * |dt| ≤ T := (by nlinarith [abs_nonneg dt] :
    (n : ℝ) * |dt| ≤ ((n : ℝ) + 1) * |dt|).trans hnT
  have hstep := asymptotic_quad_step (p := p) (dt := dt) (t := (n : ℝ) * |dt|) hν hlamJ_pos
    (by positivity) hnT' S
  rw [show 4 * (n : ℝ) * |dt| * lambdaJ ν J = 4 * lambdaJ ν J * ((n : ℝ) * |dt|) by ring] at *
  linarith

end Papers.arxiv_2411_14617
