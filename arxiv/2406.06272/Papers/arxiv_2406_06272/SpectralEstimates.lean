module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.SpectralOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Coercivity, Two-State Dissipation, and Discrete Sobolev Estimates

Formalizes the stabilized linear operator $L_\kappa = -\Delta_h((I + \Delta_h)^2 + \kappa I)$,
Proposition 2.4 (Appendix A), Proposition 2.5 and Remark 2.1 (Appendix B), and Lemma 2.6
(discrete $H_h^2 \hookrightarrow \ell^\infty$ Sobolev embedding, cubic gradient bound, and
discrete Poincaré inequality) from Section 2.4 of Xiao Li, Zhonghua Qiao, Cheng Wang, and Nan
Zheng, *Global-in-time energy stability analysis for the exponential time differencing
Runge--Kutta scheme for the phase field crystal equation* (`arXiv:2406.06272`).

## Main declarations

* `Papers.arxiv_2406_06272.opLKappa`,
  `Papers.arxiv_2406_06272.opLKappa_eq_spectralOp3D`: the stabilized linear operator $L_\kappa$
  and its Fourier symbol $\Lambda_{\ell,m,n}$.
* `Papers.arxiv_2406_06272.prop1_interp`, `Papers.arxiv_2406_06272.prop1_lap_ge_tau_gh5`,
  `Papers.arxiv_2406_06272.prop1_coercivity`,
  `Papers.arxiv_2406_06272.prop1_exp_coercivity`,
  `Papers.arxiv_2406_06272.prop1_gh0_contraction`,
  `Papers.arxiv_2406_06272.prop1_gh3_le_gh0`,
  `Papers.arxiv_2406_06272.prop1_gh3_contraction`,
  `Papers.arxiv_2406_06272.prop1_gh4_contraction`: Proposition 2.4.
* `Papers.arxiv_2406_06272.prop2_two_state_bound`,
  `Papers.arxiv_2406_06272.remark2_1_weaker_bound`: Proposition 2.5 and
  Remark 2.1.
* `Papers.arxiv_2406_06272.poincareConstC3`, `Papers.arxiv_2406_06272.sobolevConstC2`,
  `Papers.arxiv_2406_06272.lem2_linf_bound`,
  `Papers.arxiv_2406_06272.lem2_cubic_grad_bound`,
  `Papers.arxiv_2406_06272.lem2_grad_lap_bound`: Lemma 2.6.

## Source correspondence

* `draft1.tex` (Section 2.2, Section 2.4, Appendix A, Appendix B):
  * `\eqref{space-discrete-2}`: `opLKappa`, `opLKappa_eq_spectralOp3D`.
  * Proposition 2.4, `\eqref{prop-1-0-5}`–`\eqref{prop-1-0-6}`:
    `prop1_interp`, `prop1_lap_ge_tau_gh5`, `prop1_coercivity`, `prop1_exp_coercivity`,
    `prop1_gh0_contraction`, `prop1_gh3_le_gh0`, `prop1_gh3_contraction`, `prop1_gh4_contraction`.
  * Proposition 2.5, `\eqref{prop-2-0}` & Remark 2.1:
    `prop2_two_state_bound`, `remark2_1_weaker_bound`.
  * Lemma 2.6, `\eqref{lem 2-0-1}`–`\eqref{lem 2-0-2}`:
    `lem2_linf_bound`, `lem2_cubic_grad_bound`, `lem2_grad_lap_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

section StabilizedOperator

variable {N : ℕ} [NeZero N]

/-- Stabilized linear sixth-order operator $L_\kappa u = -\Delta_h((I + \Delta_h)^2 + \kappa I) u
= -((1 + \kappa)\Delta_h u + 2\Delta_h^2 u + \Delta_h^3 u)$ from Equation (2.7). -/
noncomputable def opLKappa (h κ : ℝ) (f : GridFun N) : GridFun N :=
  fun p ↦ -((1 + κ) * lapH h f p + 2 * lapH2 h f p + lapH3 h f p)

/-- Fourier diagonalization of $L_\kappa$:
$L_\kappa f = \mathcal{F}^{-1}(\Lambda_{\ell,m,n} \hat{f}_{\ell,m,n})$. -/
theorem opLKappa_eq_spectralOp3D {L : ℝ} (hL : 0 < L) (κ : ℝ) (f : GridFun N) :
    opLKappa (meshSize L N) κ f = spectralOp3D N (stabEig3D L κ N) f := by
  have hinj : Function.Injective (fun g : GridFun N ↦ dft3D N (fun p ↦ (g p : ℂ))) := by
    intro a b h
    ext p
    have h1 := congrFun (congrArg (idft3D N) h) p
    rw [idft3D_dft3D, idft3D_dft3D] at h1
    exact Complex.ofReal_injective h1
  apply hinj
  ext k
  have hdecomp : (fun p : GridIdx N ↦ (opLKappa (meshSize L N) κ f p : ℂ)) =
      (-(1 + (κ : ℂ))) • (fun p ↦ (lapH (meshSize L N) f p : ℂ)) +
        ((-2 : ℂ) • (fun p ↦ (lapH2 (meshSize L N) f p : ℂ)) +
          (-1 : ℂ) • (fun p ↦ (lapH3 (meshSize L N) f p : ℂ))) := by
    ext p
    simp only [opLKappa, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hdft3 : dft3D N (fun p ↦ (lapH3 (meshSize L N) f p : ℂ)) k =
      (-(lapEig3D L N k : ℂ) ^ 3) * dft3D N (fun p ↦ (f p : ℂ)) k := by
    rw [lapH3_def, dft3D_lapH hL, dft3D_lapH2 hL]
    ring
  dsimp only
  rw [hdecomp, dft3D_add, dft3D_add, dft3D_smul, dft3D_smul, dft3D_smul, dft3D_lapH hL,
    dft3D_lapH2 hL, hdft3, dft3D_spectralOp3D (stabEig3D_neg hL)]
  simp only [stabEig3D_def, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

end StabilizedOperator

/-! ### 1. Proposition 2.4 (Appendix A) -/

section Proposition24

variable {N : ℕ} [NeZero N]

private lemma symm_exp_sym {L : ℝ} (hL : 0 < L) (κ τ : ℝ) (k : GridIdx N) :
    phi0 (τ * stabEig3D L κ N (-k)) = phi0 (τ * stabEig3D L κ N k) := by
  rw [stabEig3D_neg hL]

private lemma symm_opGh0_sym {L : ℝ} (hL : 0 < L) (κ τ : ℝ) (k : GridIdx N) :
    Real.sqrt (phi1 (τ * stabEig3D L κ N (-k))) = Real.sqrt (phi1 (τ * stabEig3D L κ N k)) := by
  rw [stabEig3D_neg hL]

private lemma symm_opGh3_sym {L : ℝ} (hL : 0 < L) (κ τ : ℝ) (k : GridIdx N) :
    Real.sqrt (phi2 (τ * stabEig3D L κ N (-k))) = Real.sqrt (phi2 (τ * stabEig3D L κ N k)) := by
  rw [stabEig3D_neg hL]

private lemma symm_opGh4_sym {L : ℝ} (hL : 0 < L) (κ τ : ℝ) (k : GridIdx N) :
    Real.sqrt (phiRatio21 (τ * stabEig3D L κ N (-k))) =
      Real.sqrt (phiRatio21 (τ * stabEig3D L κ N k)) := by
  rw [stabEig3D_neg hL]

private lemma symm_opGh5_sym {L : ℝ} (hL : 0 < L) (κ τ : ℝ) (k : GridIdx N) :
    Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N (-k)))) / τ) * lapEig3D L N (-k) =
      Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k := by
  rw [stabEig3D_neg hL, lapEig3D_neg hL]

/-- Cubed form of **Equation (2.20)** (`\eqref{prop-1-0-5}`):
$\|G^{(0)}_h \nabla_h \Delta_h f\|_2^3 \le \|G^{(0)}_h \Delta_h f\|_2^2 \cdot
\|G^{(0)}_h \nabla_h \Delta_h^2 f\|_2$. -/
theorem prop1_interp_cubed {L κ τ : ℝ} (hL : 0 < L) (f : GridFun N) :
    gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)) ^ 3 ≤
      norm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)) ^ 2 *
        gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) f)) := by
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  let g := opGh0 L κ τ N f
  have hg1 : opGh0 L κ τ N (lapH (meshSize L N) f) = lapH (meshSize L N) g := by
    dsimp [g]
    rw [opGh0_def]
    exact (lapH_spectralOp3D hL (symm_opGh0_sym hL κ τ) f).symm
  have hg2 : opGh0 L κ τ N (lapH2 (meshSize L N) f) = lapH2 (meshSize L N) g := by
    rw [lapH2_def, lapH2_def]
    dsimp [g]
    rw [opGh0_def, ← lapH_spectralOp3D hL (symm_opGh0_sym hL κ τ) (lapH (meshSize L N) f),
      ← lapH_spectralOp3D hL (symm_opGh0_sym hL κ τ) f]
  rw [hg1, hg2]
  set A := gradNorm2H (meshSize L N) (lapH (meshSize L N) g)
  set B := norm2H (meshSize L N) (lapH (meshSize L N) g)
  set C := norm2H (meshSize L N) (lapH2 (meshSize L N) g)
  set D := gradNorm2H (meshSize L N) (lapH2 (meshSize L N) g)
  have hA_nonneg : 0 ≤ A := gradNorm2H_nonneg (meshSize L N) _
  have hB_nonneg : 0 ≤ B := norm2H_nonneg (meshSize L N) _
  have hC_nonneg : 0 ≤ C := norm2H_nonneg (meshSize L N) _
  have hD_nonneg : 0 ≤ D := gradNorm2H_nonneg (meshSize L N) _
  have hA2 : A ^ 2 ≤ B * C := by
    have h1 : A ^ 2 = -innerH (meshSize L N) (lapH (meshSize L N) g) (lapH2 (meshSize L N) g) := by
      rw [lapH2_def, innerH_lapH_self hh, neg_neg]
    rw [h1]
    exact (neg_le_abs _).trans (abs_innerH_le_norm2H_mul_norm2H hh _ _)
  have hC2 : C ^ 2 ≤ A * D := by
    have h1 : C ^ 2 = innerH (meshSize L N) (lapH (meshSize L N) g) (lapH3 (meshSize L N) g) := by
      calc C ^ 2 = norm2H (meshSize L N) (lapH2 (meshSize L N) g) ^ 2 := rfl
        _ = innerH (meshSize L N) (lapH2 (meshSize L N) g) (lapH2 (meshSize L N) g) :=
            norm2H_sq hh _
        _ = innerH (meshSize L N) (lapH (meshSize L N) g) (lapH3 (meshSize L N) g) := by
            conv_lhs => rw [lapH2_def]
            rw [← innerH_lapH_symm (meshSize L N) (lapH (meshSize L N) g), lapH3_def, lapH2_def]
    have h2 : innerH (meshSize L N) (lapH (meshSize L N) g) (lapH3 (meshSize L N) g) =
        -vecInnerH (meshSize L N) (gradH (meshSize L N) (lapH (meshSize L N) g))
          (gradH (meshSize L N) (lapH2 (meshSize L N) g)) := by
      rw [lapH3_def, innerH_lapH (meshSize L N)]
    rw [h1, h2]
    have hcs_grad :
        |vecInnerH (meshSize L N) (gradH (meshSize L N) (lapH (meshSize L N) g))
          (gradH (meshSize L N) (lapH2 (meshSize L N) g))| ≤ A * D := by
      rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA_nonneg hD_nonneg), sq_abs, mul_pow]
      dsimp [A, D]
      rw [gradNorm2H_sq hh, gradNorm2H_sq hh, vecInnerH_eq_sum_innerH, gradH_def, gradH_def]
      have hx := abs_innerH_le_norm2H_mul_norm2H hh
        (diffX (meshSize L N) (lapH (meshSize L N) g))
        (diffX (meshSize L N) (lapH2 (meshSize L N) g))
      have hy := abs_innerH_le_norm2H_mul_norm2H hh
        (diffY (meshSize L N) (lapH (meshSize L N) g))
        (diffY (meshSize L N) (lapH2 (meshSize L N) g))
      have hz := abs_innerH_le_norm2H_mul_norm2H hh
        (diffZ (meshSize L N) (lapH (meshSize L N) g))
        (diffZ (meshSize L N) (lapH2 (meshSize L N) g))
      have htri : |innerH (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g))
            (diffX (meshSize L N) (lapH2 (meshSize L N) g)) +
          innerH (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g))
            (diffY (meshSize L N) (lapH2 (meshSize L N) g)) +
          innerH (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g))
            (diffZ (meshSize L N) (lapH2 (meshSize L N) g))| ≤
          norm2H (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffX (meshSize L N) (lapH2 (meshSize L N) g)) +
          norm2H (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffY (meshSize L N) (lapH2 (meshSize L N) g)) +
          norm2H (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffZ (meshSize L N) (lapH2 (meshSize L N) g)) := by
        have h12 := abs_add_le
          (innerH (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g))
            (diffX (meshSize L N) (lapH2 (meshSize L N) g)) +
           innerH (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g))
            (diffY (meshSize L N) (lapH2 (meshSize L N) g)))
          (innerH (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g))
            (diffZ (meshSize L N) (lapH2 (meshSize L N) g)))
        have h1' := abs_add_le
          (innerH (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g))
            (diffX (meshSize L N) (lapH2 (meshSize L N) g)))
          (innerH (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g))
            (diffY (meshSize L N) (lapH2 (meshSize L N) g)))
        linarith
      have hsq1 : (innerH (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g))
            (diffX (meshSize L N) (lapH2 (meshSize L N) g)) +
          innerH (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g))
            (diffY (meshSize L N) (lapH2 (meshSize L N) g)) +
          innerH (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g))
            (diffZ (meshSize L N) (lapH2 (meshSize L N) g))) ^ 2 ≤
          (norm2H (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffX (meshSize L N) (lapH2 (meshSize L N) g)) +
          norm2H (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffY (meshSize L N) (lapH2 (meshSize L N) g)) +
          norm2H (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffZ (meshSize L N) (lapH2 (meshSize L N) g))) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) htri 2
        rwa [sq_abs] at this
      nlinarith [
        sq_nonneg (norm2H (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffY (meshSize L N) (lapH2 (meshSize L N) g)) -
          norm2H (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffX (meshSize L N) (lapH2 (meshSize L N) g))),
        sq_nonneg (norm2H (meshSize L N) (diffX (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffZ (meshSize L N) (lapH2 (meshSize L N) g)) -
          norm2H (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffX (meshSize L N) (lapH2 (meshSize L N) g))),
        sq_nonneg (norm2H (meshSize L N) (diffY (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffZ (meshSize L N) (lapH2 (meshSize L N) g)) -
          norm2H (meshSize L N) (diffZ (meshSize L N) (lapH (meshSize L N) g)) *
            norm2H (meshSize L N) (diffY (meshSize L N) (lapH2 (meshSize L N) g)))]
    exact (neg_le_abs _).trans hcs_grad
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · rw [← hA0, zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg B) hD_nonneg
  · have hA4 : A ^ 4 ≤ A * (B ^ 2 * D) := by
      calc A ^ 4 = (A ^ 2) ^ 2 := by ring
        _ ≤ (B * C) ^ 2 := pow_le_pow_left₀ (sq_nonneg A) hA2 2
        _ = B ^ 2 * C ^ 2 := by ring
        _ ≤ B ^ 2 * (A * D) := mul_le_mul_of_nonneg_left hC2 (sq_nonneg B)
        _ = A * (B ^ 2 * D) := by ring
    nlinarith [sq_nonneg A]

/-- **Equation (2.20)** (`\eqref{prop-1-0-5}`):
$\|G^{(0)}_h \nabla_h \Delta_h f\|_2 \le \|G^{(0)}_h \Delta_h f\|_2^{2/3} \cdot
\|G^{(0)}_h \nabla_h \Delta_h^2 f\|_2^{1/3}$. -/
theorem prop1_interp {L κ τ : ℝ} (hL : 0 < L) (f : GridFun N) :
    gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)) ≤
      norm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)) ^ ((2 : ℝ) / 3) *
        gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) f)) ^ ((1 : ℝ) / 3) := by
  set A := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f))
  set B := norm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f))
  set D := gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) f))
  have hA : 0 ≤ A := gradNorm2H_nonneg (meshSize L N) _
  have hB : 0 ≤ B := norm2H_nonneg (meshSize L N) _
  have hD : 0 ≤ D := gradNorm2H_nonneg (meshSize L N) _
  have hcub := prop1_interp_cubed (κ := κ) (τ := τ) hL f
  have hrpow := Real.rpow_le_rpow (by positivity) hcub (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rw [← Real.rpow_natCast A 3, ← Real.rpow_mul hA,
    show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (sq_nonneg B) hD, ← Real.rpow_natCast B 2, ← Real.rpow_mul hB,
    show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at hrpow
  exact hrpow

/-- **Equation (2.21)** (`\eqref{prop-1-0-3}`):
$\|\Delta_h f\|_2^2 \ge \tau \|G^{(5)}_h f\|_2^2$. -/
theorem prop1_lap_ge_tau_gh5 {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (f : GridFun N) :
    τ * norm2H (meshSize L N) (opGh5 L κ τ N f) ^ 2 ≤
      norm2H (meshSize L N) (lapH (meshSize L N) f) ^ 2 := by
  rw [opGh5_def, norm2H_sq_spectralOp3D hL (symm_opGh5_sym hL κ τ),
    lapH_norm2H_sq_eq_sum_dft3D hL, ← mul_assoc, mul_comm τ (L ^ 3), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ.le (stabEig3D_nonneg hκ k)
  have hnum : 0 ≤ 1 - Real.exp (-(τ * stabEig3D L κ N k)) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  have hsq : (Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k) ^ 2 =
      ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnum hτ.le)]
  rw [hsq]
  have hcancel : τ * (((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k ^ 2 *
      ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) =
      (1 - Real.exp (-(τ * stabEig3D L κ N k))) *
        (lapEig3D L N k ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) := by
    field_simp [hτ.ne']
  rw [hcancel]
  have hle1 : 1 - Real.exp (-(τ * stabEig3D L κ N k)) ≤ 1 := by
    linarith [Real.exp_pos (-(τ * stabEig3D L κ N k))]
  exact mul_le_of_le_one_left (by positivity) hle1

/-- First part of **Equation (2.22)** (`\eqref{prop-1-0-1}`):
$\langle G_h L_\kappa f, \Delta_h^2 f \rangle = \|G^{(5)}_h f\|_2^2$. -/
theorem prop1_gh_lkappa_lapH2_eq {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (f : GridFun N) :
    innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ f)) (lapH2 (meshSize L N) f) =
      norm2H (meshSize L N) (opGh5 L κ τ N f) ^ 2 := by
  rw [innerH_eq_sum_dft3D L, opGh5_def, norm2H_sq_spectralOp3D hL (symm_opGh5_sym hL κ τ)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [opGh_def, opLKappa_eq_spectralOp3D hL, dft3D_spectralOp3D (fun k' ↦ by rw [stabEig3D_neg hL]),
    dft3D_spectralOp3D (stabEig3D_neg hL), dft3D_lapH2 hL]
  have hstar : star (((lapEig3D L N k : ℂ) ^ 2) * dft3D N (fun p ↦ (f p : ℂ)) k) =
      ((lapEig3D L N k : ℂ) ^ 2) * star (dft3D N (fun p ↦ (f p : ℂ)) k) := by
    simp
  rw [hstar]
  have hprod : ((phi1 (τ * stabEig3D L κ N k) : ℂ) *
      ((stabEig3D L κ N k : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k)) *
      (((lapEig3D L N k : ℂ) ^ 2) * star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
      ((phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 : ℝ) : ℂ) *
        (dft3D N (fun p ↦ (f p : ℂ)) k * star (dft3D N (fun p ↦ (f p : ℂ)) k)) := by
    push_cast
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ.le (stabEig3D_nonneg hκ k)
  have hnum : 0 ≤ 1 - Real.exp (-(τ * stabEig3D L κ N k)) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  have hsq : (Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k) ^ 2 =
      ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnum hτ.le)]
  rw [hsq]
  have hmul : (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) =
      1 - Real.exp (-(τ * stabEig3D L κ N k)) := mul_phi1 _
  have hcoeff : phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k =
      (1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ := by
    rw [eq_div_iff hτ.ne']
    linarith
  rw [hcoeff]

omit [NeZero N] in
private lemma gh5_symbol_sq {L κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (k : GridIdx N) :
    (Real.sqrt ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k) ^ 2 =
      ((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k ^ 2 := by
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  have hnum : 0 ≤ 1 - Real.exp (-(τ * stabEig3D L κ N k)) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  rw [mul_pow, Real.sq_sqrt (div_nonneg hnum hτ)]

/-- Second part of **Equation (2.22)** (`\eqref{prop-1-0-1}`):
for $\kappa \ge 1$,
$\langle G_h L_\kappa f, \Delta_h^2 f \rangle = \|G^{(5)}_h f\|_2^2 \ge
\frac{1}{2} \|G^{(0)}_h \nabla_h \Delta_h^2 f\|_2^2 +
(\kappa - 1) \|G^{(0)}_h \nabla_h \Delta_h f\|_2^2$. -/
theorem prop1_coercivity {L κ τ : ℝ} (hL : 0 < L) (hκ : 1 ≤ κ) (hτ : 0 < τ) (f : GridFun N) :
    (1 / 2) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH2 (meshSize L N) f)) ^ 2 +
      (κ - 1) * gradNorm2H (meshSize L N) (opGh0 L κ τ N (lapH (meshSize L N) f)) ^ 2 ≤
      innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ f))
        (lapH2 (meshSize L N) f) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hg1 : opGh0 L κ τ N (lapH (meshSize L N) f) = lapH (meshSize L N) (opGh0 L κ τ N f) := by
    rw [opGh0_def]; exact (lapH_spectralOp3D hL (symm_opGh0_sym hL κ τ) f).symm
  have hg2 : opGh0 L κ τ N (lapH2 (meshSize L N) f) = lapH2 (meshSize L N) (opGh0 L κ τ N f) := by
    rw [lapH2_def, lapH2_def, opGh0_def,
      ← lapH_spectralOp3D hL (symm_opGh0_sym hL κ τ) (lapH (meshSize L N) f),
      ← lapH_spectralOp3D hL (symm_opGh0_sym hL κ τ) f]
  rw [prop1_gh_lkappa_lapH2_eq hL hκ0 hτ, hg1, hg2, opGh5_def,
    norm2H_sq_spectralOp3D hL (symm_opGh5_sym hL κ τ), gradNorm2H_lapH2_sq_eq_sum_dft3D hL,
    gradNorm2H_lapH_sq_eq_sum_dft3D hL, opGh0_def,
    mul_left_comm (1 / 2 : ℝ) (L ^ 3), mul_left_comm (κ - 1) (L ^ 3), ← mul_add,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  rw [dft3D_spectralOp3D (symm_opGh0_sym hL κ τ)]
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ.le (stabEig3D_nonneg hκ0 k)
  have hnorm0 : ‖(Real.sqrt (phi1 (τ * stabEig3D L κ N k)) : ℂ) *
      dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 =
      phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (phi1_pos hx).le]
  rw [gh5_symbol_sq hκ0 hτ.le, hnorm0]
  have hmul : (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) =
      1 - Real.exp (-(τ * stabEig3D L κ N k)) := mul_phi1 _
  have hcoeff : (1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ =
      phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k := by
    rw [div_eq_iff hτ.ne']
    linarith
  rw [hcoeff]
  have heig : (1 / 2) * lapEig3D L N k ^ 3 + (κ - 1) * lapEig3D L N k ≤ stabEig3D L κ N k :=
    stabEig_lower_bound (lapEig3D_nonneg L k)
  have heig2 : ((1 / 2) * lapEig3D L N k ^ 3 + (κ - 1) * lapEig3D L N k) * lapEig3D L N k ^ 2 ≤
      stabEig3D L κ N k * lapEig3D L N k ^ 2 :=
    mul_le_mul_of_nonneg_right heig (sq_nonneg _)
  have hphi_nonneg : 0 ≤ phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 :=
    mul_nonneg (phi1_pos hx).le (sq_nonneg _)
  calc (1 / 2) * (lapEig3D L N k ^ 5 *
          (phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2)) +
        (κ - 1) * (lapEig3D L N k ^ 3 *
          (phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2))
      = (((1 / 2) * lapEig3D L N k ^ 3 + (κ - 1) * lapEig3D L N k) * lapEig3D L N k ^ 2) *
          (phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) := by ring
    _ ≤ (stabEig3D L κ N k * lapEig3D L N k ^ 2) *
          (phi1 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right heig2 hphi_nonneg
    _ = phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
          ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by ring

/-- **Equation (2.23)** (`\eqref{prop-1-0-2}`):
$\langle G_h L_\kappa f, \Delta_h^2 e^{-\tau L_\kappa} f \rangle \ge
\|G^{(5)}_h (e^{-\tau L_\kappa} f)\|_2^2$. -/
theorem prop1_exp_coercivity {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (f : GridFun N) :
    norm2H (meshSize L N) (opGh5 L κ τ N (expNegTauLKappa L κ τ N f)) ^ 2 ≤
      innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ f))
        (lapH2 (meshSize L N) (expNegTauLKappa L κ τ N f)) := by
  rw [innerH_eq_sum_dft3D L, opGh5_def, norm2H_sq_spectralOp3D hL (symm_opGh5_sym hL κ τ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  rw [opGh_def, opLKappa_eq_spectralOp3D hL, dft3D_spectralOp3D (fun k' ↦ by rw [stabEig3D_neg hL]),
    dft3D_spectralOp3D (stabEig3D_neg hL), dft3D_lapH2 hL, expNegTauLKappa_def,
    dft3D_spectralOp3D (symm_exp_sym hL κ τ)]
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ.le (stabEig3D_nonneg hκ k)
  have hnorm0 : ‖(phi0 (τ * stabEig3D L κ N k) : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 =
      phi0 (τ * stabEig3D L κ N k) ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [gh5_symbol_sq hκ hτ.le, hnorm0]
  have hstar : star (((lapEig3D L N k : ℂ) ^ 2) *
      ((phi0 (τ * stabEig3D L κ N k) : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k)) =
      ((lapEig3D L N k : ℂ) ^ 2 * (phi0 (τ * stabEig3D L κ N k) : ℂ)) *
        star (dft3D N (fun p ↦ (f p : ℂ)) k) := by
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hstar]
  have hprod : ((phi1 (τ * stabEig3D L κ N k) : ℂ) *
      ((stabEig3D L κ N k : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k)) *
      (((lapEig3D L N k : ℂ) ^ 2 * (phi0 (τ * stabEig3D L κ N k) : ℂ)) *
        star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
      ((phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
        phi0 (τ * stabEig3D L κ N k) : ℝ) : ℂ) *
        (dft3D N (fun p ↦ (f p : ℂ)) k * star (dft3D N (fun p ↦ (f p : ℂ)) k)) := by
    push_cast
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hmul : (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) =
      1 - Real.exp (-(τ * stabEig3D L κ N k)) := mul_phi1 _
  have hcoeff : (1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ =
      phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k := by
    rw [div_eq_iff hτ.ne']
    linarith
  rw [hcoeff]
  have hphi0_le : phi0 (τ * stabEig3D L κ N k) ^ 2 ≤ phi0 (τ * stabEig3D L κ N k) := by
    nlinarith [phi0_pos (τ * stabEig3D L κ N k), phi0_le_one hx]
  have hnonneg : 0 ≤ phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
      ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
    have h1 := (phi1_pos hx).le
    have h2 := stabEig3D_nonneg (L := L) hκ k
    positivity
  calc ((phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k) * lapEig3D L N k ^ 2) *
          (phi0 (τ * stabEig3D L κ N k) ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2)
      = (phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
          ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) * phi0 (τ * stabEig3D L κ N k) ^ 2 := by ring
    _ ≤ (phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
          ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) * phi0 (τ * stabEig3D L κ N k) :=
        mul_le_mul_of_nonneg_left hphi0_le hnonneg
    _ = phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
          phi0 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by ring

/-- First part of **Equation (2.24)** (`\eqref{prop-1-0-4}`):
$\|G^{(0)}_h f\|_2 \le \|f\|_2$. -/
theorem prop1_gh0_contraction {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f : GridFun N) :
    norm2H (meshSize L N) (opGh0 L κ τ N f) ≤ norm2H (meshSize L N) f := by
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (norm2H_nonneg _ _),
    opGh0_def, norm2H_sq_spectralOp3D hL (symm_opGh0_sym hL κ τ), norm2H_sq_eq_sum_dft3D hL]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  rw [Real.sq_sqrt (phi1_pos hx).le]
  exact mul_le_of_le_one_left (sq_nonneg _) (phi1_le_one hx)

/-- Second part of **Equation (2.24)** (`\eqref{prop-1-0-4}`):
$\|G^{(3)}_h f\|_2 \le \|G^{(0)}_h f\|_2$. -/
theorem prop1_gh3_le_gh0 {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f : GridFun N) :
    norm2H (meshSize L N) (opGh3 L κ τ N f) ≤ norm2H (meshSize L N) (opGh0 L κ τ N f) := by
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (norm2H_nonneg _ _),
    opGh3_def, opGh0_def, norm2H_sq_spectralOp3D hL (symm_opGh3_sym hL κ τ),
    norm2H_sq_spectralOp3D hL (symm_opGh0_sym hL κ τ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  rw [Real.sq_sqrt (phi2_pos hx).le, Real.sq_sqrt (phi1_pos hx).le]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hrat := phiRatio21_le_one hx
  have h1 := phi1_pos hx
  by_cases hx0 : τ * stabEig3D L κ N k = 0
  · rw [hx0]; norm_num
  · rw [phiRatio21_of_ne_zero hx0, div_le_one h1] at hrat
    exact hrat

/-- First part of **Equation (2.25)** (`\eqref{prop-1-0-6}`):
$\|G^{(3)}_h f\|_2 \le \frac{1}{\sqrt{2}} \|f\|_2$. -/
theorem prop1_gh3_contraction {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f : GridFun N) :
    norm2H (meshSize L N) (opGh3 L κ τ N f) ≤ (1 / Real.sqrt 2) * norm2H (meshSize L N) f := by
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (mul_nonneg (by positivity) (norm2H_nonneg _ _)),
    mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    opGh3_def, norm2H_sq_spectralOp3D hL (symm_opGh3_sym hL κ τ), norm2H_sq_eq_sum_dft3D hL,
    mul_left_comm (1 / 2 : ℝ) (L ^ 3)]
  conv_rhs => rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  rw [Real.sq_sqrt (phi2_pos hx).le]
  calc phi2 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2
      ≤ (1 / 2) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (phi2_le_half hx) (sq_nonneg _)
    _ = 1 / 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by ring

/-- Second part of **Equation (2.25)** (`\eqref{prop-1-0-6}`):
$\|G^{(4)}_h f\|_2 \le \|f\|_2$. -/
theorem prop1_gh4_contraction {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (f : GridFun N) :
    norm2H (meshSize L N) (opGh4 L κ τ N f) ≤ norm2H (meshSize L N) f := by
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (norm2H_nonneg _ _),
    opGh4_def, norm2H_sq_spectralOp3D hL (symm_opGh4_sym hL κ τ), norm2H_sq_eq_sum_dft3D hL]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  have hx : 0 ≤ τ * stabEig3D L κ N k := mul_nonneg hτ (stabEig3D_nonneg hκ k)
  rw [Real.sq_sqrt (phiRatio21_pos hx).le]
  exact mul_le_of_le_one_left (sq_nonneg _) (phiRatio21_le_one hx)

end Proposition24

/-! ### 2. Proposition 2.5 and Remark 2.1 (Appendix B) -/

section Proposition25

variable {N : ℕ} [NeZero N]

/-- **Proposition 2.5** (`\label{prop:prop 2}`, `\eqref{prop-2-0}`):
for any $f, g \in \mathcal{C}_{\mathrm{per}}$ and $\kappa > 0, \tau > 0$,
$\tau \langle G_h L_\kappa f, \Delta_h^2 e^{-\tau L_\kappa} f \rangle +
\|\Delta_h (g - e^{-\tau L_\kappa} f)\|_2^2 \ge \tau \|G^{(5)}_h g\|_2^2$. -/
theorem prop2_two_state_bound {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hτ : 0 < τ)
    (f g : GridFun N) :
    τ * norm2H (meshSize L N) (opGh5 L κ τ N g) ^ 2 ≤
      τ * innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ f))
        (lapH2 (meshSize L N) (expNegTauLKappa L κ τ N f)) +
        norm2H (meshSize L N) (lapH (meshSize L N) (g - expNegTauLKappa L κ τ N f)) ^ 2 := by
  rw [opGh5_def, norm2H_sq_spectralOp3D hL (symm_opGh5_sym hL κ τ), innerH_eq_sum_dft3D L,
    lapH_norm2H_sq_eq_sum_dft3D hL, mul_left_comm τ (L ^ 3), mul_left_comm τ (L ^ 3), ← mul_add]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
  rw [opGh_def, opLKappa_eq_spectralOp3D hL, dft3D_spectralOp3D (fun k' ↦ by rw [stabEig3D_neg hL]),
    dft3D_spectralOp3D (stabEig3D_neg hL), dft3D_lapH2 hL, expNegTauLKappa_def,
    dft3D_spectralOp3D (symm_exp_sym hL κ τ)]
  rw [gh5_symbol_sq hκ.le hτ.le]
  have hstar : star (((lapEig3D L N k : ℂ) ^ 2) *
      ((phi0 (τ * stabEig3D L κ N k) : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k)) =
      ((lapEig3D L N k : ℂ) ^ 2 * (phi0 (τ * stabEig3D L κ N k) : ℂ)) *
        star (dft3D N (fun p ↦ (f p : ℂ)) k) := by
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hstar]
  have hprod : ((phi1 (τ * stabEig3D L κ N k) : ℂ) *
      ((stabEig3D L κ N k : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k)) *
      (((lapEig3D L N k : ℂ) ^ 2 * (phi0 (τ * stabEig3D L κ N k) : ℂ)) *
        star (dft3D N (fun p ↦ (f p : ℂ)) k)) =
      ((phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
        phi0 (τ * stabEig3D L κ N k) : ℝ) : ℂ) *
        (dft3D N (fun p ↦ (f p : ℂ)) k * star (dft3D N (fun p ↦ (f p : ℂ)) k)) := by
    push_cast
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdiff_dft : dft3D N (fun p ↦ ((g - spectralOp3D N
      (fun k' ↦ phi0 (τ * stabEig3D L κ N k')) f) p : ℂ)) k =
      dft3D N (fun p ↦ (g p : ℂ)) k -
        (phi0 (τ * stabEig3D L κ N k) : ℂ) * dft3D N (fun p ↦ (f p : ℂ)) k := by
    have hfun : (fun p ↦ ((g - spectralOp3D N
        (fun k' ↦ phi0 (τ * stabEig3D L κ N k')) f) p : ℂ)) =
        (fun p ↦ (g p : ℂ)) + (-1 : ℂ) •
          fun p ↦ (spectralOp3D N (fun k' ↦ phi0 (τ * stabEig3D L κ N k')) f p : ℂ) := by
      ext p; simp [sub_eq_add_neg]
    rw [hfun, dft3D_add, dft3D_smul, dft3D_spectralOp3D (symm_exp_sym hL κ τ)]
    ring
  rw [hdiff_dft]
  by_cases hk : k = 0
  · subst hk
    simp only [lapEig3D_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero, le_refl]
  · have hxpos : 0 < τ * stabEig3D L κ N k := mul_pos hτ (stabEig3D_pos hL hκ hk)
    have hmul : (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) =
        1 - Real.exp (-(τ * stabEig3D L κ N k)) := mul_phi1 _
    have hcancel1 : τ * (((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k ^ 2 *
        ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) =
        (1 - Real.exp (-(τ * stabEig3D L κ N k))) * lapEig3D L N k ^ 2 *
          ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
      field_simp [hτ.ne']
    have hcancel2 : τ * (phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
        phi0 (τ * stabEig3D L κ N k) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2) =
        (1 - Real.exp (-(τ * stabEig3D L κ N k))) * Real.exp (-(τ * stabEig3D L κ N k)) *
          lapEig3D L N k ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by
      rw [phi0_def]
      calc τ * (phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k * lapEig3D L N k ^ 2 *
              Real.exp (-(τ * stabEig3D L κ N k)) * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2)
          = ((τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k)) *
              Real.exp (-(τ * stabEig3D L κ N k)) * lapEig3D L N k ^ 2 *
              ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by ring
        _ = (1 - Real.exp (-(τ * stabEig3D L κ N k))) * Real.exp (-(τ * stabEig3D L κ N k)) *
              lapEig3D L N k ^ 2 * ‖dft3D N (fun p ↦ (f p : ℂ)) k‖ ^ 2 := by rw [hmul]
    have hlhs_eq : τ * (((1 - Real.exp (-(τ * stabEig3D L κ N k))) / τ) * lapEig3D L N k ^ 2 *
        ‖dft3D N (fun p ↦ (g p : ℂ)) k‖ ^ 2) =
        (1 - Real.exp (-(τ * stabEig3D L κ N k))) * lapEig3D L N k ^ 2 *
          ‖dft3D N (fun p ↦ (g p : ℂ)) k‖ ^ 2 := by
      field_simp [hτ.ne']
    rw [hlhs_eq, hcancel2]
    set x := τ * stabEig3D L κ N k
    set fhat := dft3D N (fun p ↦ (f p : ℂ)) k
    set ghat := dft3D N (fun p ↦ (g p : ℂ)) k
    have hexp_neg_lt : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have h1sub_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hexp_neg_lt
    have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmode := prop2_mode_ineq hxpos ‖(phi0 x : ℂ) * fhat‖ ‖ghat - (phi0 x : ℂ) * fhat‖
    simp only [abs_of_nonneg (norm_nonneg _)] at hmode
    have hnorm_prod : ‖(phi0 x : ℂ) * fhat‖ = Real.exp (-x) * ‖fhat‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, phi0_def, abs_of_pos (Real.exp_pos (-x))]
    have htri : ‖ghat‖ ≤ ‖(phi0 x : ℂ) * fhat‖ + ‖ghat - (phi0 x : ℂ) * fhat‖ := by
      simpa using norm_add_le ((phi0 x : ℂ) * fhat) (ghat - (phi0 x : ℂ) * fhat)
    have hsq_tri : ‖ghat‖ ^ 2 ≤
        (‖(phi0 x : ℂ) * fhat‖ + ‖ghat - (phi0 x : ℂ) * fhat‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hscale : (1 - Real.exp (-x)) * ‖ghat‖ ^ 2 ≤
        (1 - Real.exp (-x)) * Real.exp (-x) * ‖fhat‖ ^ 2 +
          ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2 := by
      have h1 : (1 - Real.exp (-x)) * ‖ghat‖ ^ 2 ≤
          (1 - Real.exp (-x)) * (Real.exp x * ‖(phi0 x : ℂ) * fhat‖ ^ 2 +
            (1 / (1 - Real.exp (-x))) * ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq_tri.trans hmode) h1sub_pos.le
      have h2 : (1 - Real.exp (-x)) * (Real.exp x * ‖(phi0 x : ℂ) * fhat‖ ^ 2 +
            (1 / (1 - Real.exp (-x))) * ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2) =
          (1 - Real.exp (-x)) * Real.exp (-x) * ‖fhat‖ ^ 2 +
            ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2 := by
        rw [hnorm_prod, mul_pow]
        have h3 : Real.exp x * (Real.exp (-x) ^ 2 * ‖fhat‖ ^ 2) =
            Real.exp (-x) * ‖fhat‖ ^ 2 := by
          calc Real.exp x * (Real.exp (-x) ^ 2 * ‖fhat‖ ^ 2)
              = (Real.exp x * Real.exp (-x)) * Real.exp (-x) * ‖fhat‖ ^ 2 := by ring
            _ = Real.exp (-x) * ‖fhat‖ ^ 2 := by rw [hexp_inv, one_mul]
        rw [h3, mul_add]
        have h4 : (1 - Real.exp (-x)) *
            ((1 / (1 - Real.exp (-x))) * ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2) =
            ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2 := by
          field_simp [h1sub_pos.ne']
        rw [h4]
        ring
      exact h1.trans_eq h2
    calc (1 - Real.exp (-x)) * lapEig3D L N k ^ 2 * ‖ghat‖ ^ 2
        = lapEig3D L N k ^ 2 * ((1 - Real.exp (-x)) * ‖ghat‖ ^ 2) := by ring
      _ ≤ lapEig3D L N k ^ 2 * ((1 - Real.exp (-x)) * Real.exp (-x) * ‖fhat‖ ^ 2 +
            ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
      _ = (1 - Real.exp (-x)) * Real.exp (-x) * lapEig3D L N k ^ 2 * ‖fhat‖ ^ 2 +
            lapEig3D L N k ^ 2 * ‖ghat - (phi0 x : ℂ) * fhat‖ ^ 2 := by ring

/-- **Remark 2.1**: combining `prop1_lap_ge_tau_gh5` and `prop1_exp_coercivity` yields the
weaker lower bound with constant $\frac{1}{2}$ in place of $1$. -/
theorem remark2_1_weaker_bound {L κ τ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (f g : GridFun N) :
    (1 / 2) * τ * norm2H (meshSize L N) (opGh5 L κ τ N g) ^ 2 ≤
      τ * innerH (meshSize L N) (opGh L κ τ N (opLKappa (meshSize L N) κ f))
        (lapH2 (meshSize L N) (expNegTauLKappa L κ τ N f)) +
        norm2H (meshSize L N) (lapH (meshSize L N) (g - expNegTauLKappa L κ τ N f)) ^ 2 := by
  have hlin : opGh5 L κ τ N g =
      opGh5 L κ τ N (expNegTauLKappa L κ τ N f) +
        opGh5 L κ τ N (g - expNegTauLKappa L κ τ N f) := by
    rw [opGh5_def, spectralOp3D_sub, add_sub_cancel]
  have htri := norm2H_add_le (meshSize_nonneg N hL.le)
    (opGh5 L κ τ N (expNegTauLKappa L κ τ N f))
    (opGh5 L κ τ N (g - expNegTauLKappa L κ τ N f))
  rw [← hlin] at htri
  have hsq : norm2H (meshSize L N) (opGh5 L κ τ N g) ^ 2 ≤
      2 * (norm2H (meshSize L N) (opGh5 L κ τ N (expNegTauLKappa L κ τ N f)) ^ 2 +
        norm2H (meshSize L N) (opGh5 L κ τ N (g - expNegTauLKappa L κ τ N f)) ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm2H_nonneg _ _) htri 2,
      sq_nonneg (norm2H (meshSize L N) (opGh5 L κ τ N (expNegTauLKappa L κ τ N f)) -
        norm2H (meshSize L N) (opGh5 L κ τ N (g - expNegTauLKappa L κ τ N f)))]
  have h1 := prop1_exp_coercivity hL hκ hτ f
  have h2 := prop1_lap_ge_tau_gh5 hL hκ hτ (g - expNegTauLKappa L κ τ N f)
  nlinarith

end Proposition25

end Papers.arxiv_2406_06272
