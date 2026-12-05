module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.DressedOscillon
public import Papers.arxiv_2410_24109.EulerLagrange
public import Papers.arxiv_2410_24109.TwoQBall

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Single $Q$-Ball Solution, Exact PDEs, and Dressed Single-Oscillon Benchmarks

Exact algebraic, differential, variational, and asymptotic properties of the single-$Q$-ball
profile $\Psi(t, x) = (\lambda / \cosh(\lambda x))\,\mathrm{e}^{\mathrm{i}\omega t}$
($\omega = \sqrt{1 - \lambda^2}$) and the resulting dressed unmodulated oscillons from F.
Blaschke, T. Romańczukiewicz, K. Sławińska, and A. Wereszczyński, *Oscillons from $Q$-balls
through renormalization* (`arXiv:2410.24109v1`), under standard Lean axioms.

## Main declarations

* `singleQBall`, `norm_singleQBall`, `norm_singleQBall_lt_one`, `contDiff_singleQBall`:
  the single-$Q$-ball profile Eq. (17), its exact norm, open unit-disc bound for $|\lambda| < 1$,
  and global analyticity (`ContDiff ℝ ⊤`).
* `twoQBall_zero_right`, `twoQBall_zero_left`: specialization of `twoQBall` at $\lambda_2 = 0$
  and $\lambda_1 = 0$ to $-\mathrm{i}\,\Psi$ for nonzero $\lambda$.
* `partialFst_singleQBall`, `partialSnd_singleQBall`, `waveOp_singleQBall`,
  `kleinGordonOp_singleQBall`, `minkowskiGradSq_singleQBall`, `minkowskiNormGradSq_singleQBall`:
  exact first-order, d'Alembertian, Klein–Gordon, and Lorentzian gradient identities.
* `rgResidual_singleQBall`, `csgResidual_singleQBall`,
  `isStationaryRect_rgLagrangian_singleQBall`, `isStationaryRect_csgLagrangian_singleQBall`:
  exact vanishing of both the universal RG $Q$-ball PDE Eq. (15) ($|\lambda| \le 1$) and the
  integrable $\mathbb{C}\mathrm{sG}$ PDE Eq. (19) ($|\lambda| < 1$), together with rectangular
  action stationarity.
* `singleQBall_isBigO`, `minkowskiGradSq_add_sq_singleQBall_isBigO`,
  `minkowskiNormGradSq_sub_normSq_singleQBall_isBigO`, `rgResidual_singleQBall_isBigO`,
  `dressedOscillon_singleQBall_pde_residual_isBigO`,
  `dressedOscillon_singleQBall_general_potential_residual_isBigO`: $\mathcal{O}(\varepsilon^4)$
  asymptotic oscillon theorems for `singleQBall`.
* `singleQBall_phi3_residual_zero`, `singleQBall_doubleWellPhi4_residual_zero`,
  `singleOscillon_phi3_isBigO`, `singleOscillon_doubleWellPhi4_isBigO`: Fig. 1 (`compar0a.pdf`)
  benchmarks for $\phi^3$ ($\lambda = 0.2$) and double-well $\phi^4$ ($\lambda = 0.15$).

## Source correspondence

* `RG_oscillon_short_v8.tex` Sections III and IV: Eq. (15)
  (line 314), Eq. (17) (line 322), Eq. (18) (line 328), Eq. (19) (line 355), Eq. (21)
  (line 375), and Fig. 1 (`compar0a.pdf`, lines 278 and 337).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Single $Q$-Ball Definition and Basic Properties -/

section SingleQBallBasic

private lemma norm_cexp_i_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

/-- Exact complex single-$Q$-ball solution `singleQBall lam (t, x) = (lam / cosh(lam * x)) *
exp (I * qBallFreq lam * t)` on `ℝ × ℝ`. -/
def singleQBall (lam : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((lam / Real.cosh (lam * p.2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ))

/-- Definitional unfolding of `singleQBall`. -/
theorem singleQBall_def (lam : ℝ) :
    singleQBall lam = fun p : ℝ × ℝ ↦
      ((lam / Real.cosh (lam * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `singleQBall`. -/
@[simp]
theorem singleQBall_apply (lam : ℝ) (p : ℝ × ℝ) :
    singleQBall lam p =
      ((lam / Real.cosh (lam * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) := by
  rfl

/-- Vanishing of `singleQBall` at `lam = 0`. -/
theorem singleQBall_zero (p : ℝ × ℝ) : singleQBall 0 p = 0 := by
  simp [singleQBall_apply]

/-- Exact modulus of `singleQBall lam p`. -/
theorem norm_singleQBall (lam : ℝ) (p : ℝ × ℝ) :
    ‖singleQBall lam p‖ = |lam| / Real.cosh (lam * p.2) := by
  rw [singleQBall_apply, norm_mul, norm_cexp_i_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos (lam * p.2))]

/-- Exact squared modulus of `singleQBall lam p`. -/
theorem norm_singleQBall_sq (lam : ℝ) (p : ℝ × ℝ) :
    ‖singleQBall lam p‖ ^ 2 = lam ^ 2 / Real.cosh (lam * p.2) ^ 2 := by
  rw [norm_singleQBall, div_pow, sq_abs]

/-- Global amplitude bound `‖singleQBall lam p‖ ≤ |lam|`. -/
theorem norm_singleQBall_le_abs (lam : ℝ) (p : ℝ × ℝ) :
    ‖singleQBall lam p‖ ≤ |lam| := by
  rw [norm_singleQBall]
  exact div_le_self (abs_nonneg lam) (Real.one_le_cosh (lam * p.2))

/-- Strict sub-unit modulus bound `‖singleQBall lam p‖ < 1` whenever `|lam| < 1`. -/
theorem norm_singleQBall_lt_one {lam : ℝ} (h : |lam| < 1) (p : ℝ × ℝ) :
    ‖singleQBall lam p‖ < 1 :=
  (norm_singleQBall_le_abs lam p).trans_lt h

/-- Global `ContDiff ℝ ⊤` regularity of `singleQBall lam` on `ℝ × ℝ`. -/
theorem contDiff_singleQBall (lam : ℝ) : ContDiff ℝ ⊤ (singleQBall lam) := by
  rw [singleQBall_def]
  have hcosh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh (lam * p.2)) :=
    (contDiff_const.mul contDiff_snd).cosh
  have hamp : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((lam / Real.cosh (lam * p.2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.div hcosh fun p ↦ (Real.cosh_pos (lam * p.2)).ne')
  have hphase : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ))) :=
    (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst))).cexp
  exact hamp.mul hphase

/-- Exact reduction of `twoQBall lam 0` to `-Complex.I * singleQBall lam`, for `lam ≠ 0`
(so `twoQBallDen lam 0 p > 0`). -/
theorem twoQBall_zero_right {lam : ℝ} (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    twoQBall lam 0 p = -Complex.I * singleQBall lam p := by
  have hne : 1 - qBallFreq lam ≠ 0 := sub_ne_zero.mpr (qBallFreq_lt_one h0).ne'
  have hch : Real.cosh (lam * p.2) ≠ 0 := (Real.cosh_pos (lam * p.2)).ne'
  have hnec : ((1 - qBallFreq lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hchc : (Real.cosh (lam * p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hch
  have hnum : twoQBallClearedNum lam 0 p =
      -((1 - qBallFreq lam : ℝ) : ℂ) * Complex.I * (lam : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) := by
    rw [twoQBallClearedNum_def]
    simp only [qBallFreq_zero, zero_mul, Real.cosh_zero, mul_one, Complex.ofReal_zero,
      sub_zero, Complex.ofReal_sub, Complex.ofReal_one]
    rw [show Complex.I * (qBallFreq lam : ℂ) * (p.1 : ℂ) =
      Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ) by rw [Complex.ofReal_mul, mul_assoc]]
    ring
  have hden : (twoQBallClearedDen lam 0 p : ℂ) =
      ((1 - qBallFreq lam : ℝ) : ℂ) * (Real.cosh (lam * p.2) : ℂ) := by
    rw [twoQBallClearedDen_def]
    simp only [qBallFreq_zero, zero_mul, Real.cosh_zero, mul_one, mul_zero, sub_zero,
      Complex.ofReal_mul]
  rw [twoQBall_eq_cleared, hnum, hden, singleQBall_apply, Complex.ofReal_div]
  field_simp [hnec, hchc]

/-- Exact reduction of `twoQBall 0 lam` to `-Complex.I * singleQBall lam`, for `lam ≠ 0`,
by parameter exchange symmetry. -/
theorem twoQBall_zero_left {lam : ℝ} (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    twoQBall 0 lam p = -Complex.I * singleQBall lam p := by
  rw [twoQBall_swap, twoQBall_zero_right h0]

end SingleQBallBasic

/-! ### 2. Exact Derivatives, Minkowski Identities, and RG / CsG PDEs -/

section SingleQBallPDE

private lemma hasDerivAt_singleQBall_fst (lam : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ singleQBall lam (t, p.2))
      (Complex.I * (qBallFreq lam : ℂ) * singleQBall lam p) p.1 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((qBallFreq lam * t : ℝ) : ℂ))
      (Complex.I * (qBallFreq lam : ℂ)) p.1 := by
    have h1 := ((hasDerivAt_id p.1).const_mul (qBallFreq lam)).ofReal_comp.const_mul Complex.I
    simpa [mul_one] using h1
  have hfun : (fun t : ℝ ↦ singleQBall lam (t, p.2)) =
      fun t : ℝ ↦ ((lam / Real.cosh (lam * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * t : ℝ) : ℂ)) :=
    funext fun t ↦ singleQBall_apply lam (t, p.2)
  rw [hfun]
  convert hlin.cexp.const_mul ((lam / Real.cosh (lam * p.2) : ℝ) : ℂ) using 1
  rw [singleQBall_apply]
  ring

private lemma hasDerivAt_env_snd (lam x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ lam / Real.cosh (lam * y))
      (-(lam * Real.tanh (lam * x)) * (lam / Real.cosh (lam * x))) x := by
  have hinv : HasDerivAt (fun y : ℝ ↦ (Real.cosh (lam * y))⁻¹)
      (-Real.tanh (lam * x) * (Real.cosh (lam * x))⁻¹ * (lam * 1)) x :=
    (Real.hasDerivAt_inv_cosh (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
  have hfun : (fun y : ℝ ↦ lam / Real.cosh (lam * y)) =
      fun y : ℝ ↦ lam * (Real.cosh (lam * y))⁻¹ :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [hfun]
  refine (hinv.const_mul lam).congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

private lemma hasDerivAt_singleQBall_snd (lam : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ singleQBall lam (p.1, y))
      (-((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) * singleQBall lam p) p.2 := by
  have hfun : (fun y : ℝ ↦ singleQBall lam (p.1, y)) =
      fun y : ℝ ↦ ((lam / Real.cosh (lam * y) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) :=
    funext fun y ↦ singleQBall_apply lam (p.1, y)
  rw [hfun]
  have hc := (hasDerivAt_env_snd lam p.2).ofReal_comp.mul_const
    (Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)))
  convert hc using 1
  rw [singleQBall_apply]
  push_cast
  ring

/-- Exact first time partial derivative of `singleQBall lam`:
`∂_t Ψ = I * qBallFreq lam * Ψ`. -/
theorem partialFst_singleQBall (lam : ℝ) (p : ℝ × ℝ) :
    partialFst (singleQBall lam) p = Complex.I * (qBallFreq lam : ℂ) * singleQBall lam p :=
  (hasDerivAt_singleQBall_fst lam p).deriv

/-- Exact first spatial partial derivative of `singleQBall lam`:
`∂_x Ψ = -lam * tanh(lam * x) * Ψ`. -/
theorem partialSnd_singleQBall (lam : ℝ) (p : ℝ × ℝ) :
    partialSnd (singleQBall lam) p =
      -((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) * singleQBall lam p :=
  (hasDerivAt_singleQBall_snd lam p).deriv

private lemma partialFst_partialFst_singleQBall (lam : ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst (singleQBall lam)) p =
      -((qBallFreq lam : ℂ) ^ 2) * singleQBall lam p := by
  have hfn : partialFst (singleQBall lam) =
      fun q ↦ Complex.I * (qBallFreq lam : ℂ) * singleQBall lam q :=
    funext (partialFst_singleQBall lam)
  rw [hfn, partialFst_def]
  have hd := (hasDerivAt_singleQBall_fst lam p).const_mul (Complex.I * (qBallFreq lam : ℂ))
  rw [hd.deriv]
  calc Complex.I * (qBallFreq lam : ℂ) * (Complex.I * (qBallFreq lam : ℂ) * singleQBall lam p)
      = Complex.I ^ 2 * (qBallFreq lam : ℂ) ^ 2 * singleQBall lam p := by ring
    _ = -((qBallFreq lam : ℂ) ^ 2) * singleQBall lam p := by rw [Complex.I_sq]; ring

private lemma partialSnd_partialSnd_singleQBall (lam : ℝ) (p : ℝ × ℝ) :
    partialSnd (partialSnd (singleQBall lam)) p =
      ((lam ^ 2 : ℂ) - 2 * ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ)) * singleQBall lam p := by
  have hfn : partialSnd (singleQBall lam) =
      fun q ↦ -((lam * Real.tanh (lam * q.2) : ℝ) : ℂ) * singleQBall lam q :=
    funext (partialSnd_singleQBall lam)
  rw [hfn, partialSnd_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ lam * Real.tanh (lam * y))
      (lam ^ 2 / Real.cosh (lam * p.2) ^ 2) p.2 := by
    refine (((Real.hasDerivAt_tanh (lam * p.2)).comp p.2
      ((hasDerivAt_id p.2).const_mul lam)).const_mul lam).congr_deriv ?_
    ring
  have hd := h1.ofReal_comp.neg.mul (hasDerivAt_singleQBall_snd lam p)
  have hderiv : deriv (fun y : ℝ ↦ -((lam * Real.tanh (lam * y) : ℝ) : ℂ) *
      singleQBall lam (p.1, y)) p.2 =
      -((lam ^ 2 / Real.cosh (lam * p.2) ^ 2 : ℝ) : ℂ) * singleQBall lam p +
        -((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) *
          (-((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) * singleQBall lam p) :=
    hd.deriv
  rw [hderiv, norm_singleQBall_sq]
  have hsq_tanh : Real.tanh (lam * p.2) ^ 2 = 1 - 1 / Real.cosh (lam * p.2) ^ 2 := by
    linarith [Real.one_sub_tanh_sq (lam * p.2)]
  have hreal : -(lam ^ 2 / Real.cosh (lam * p.2) ^ 2) + (lam * Real.tanh (lam * p.2)) ^ 2 =
      lam ^ 2 - 2 * (lam ^ 2 / Real.cosh (lam * p.2) ^ 2) := by
    rw [mul_pow, hsq_tanh]
    ring
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hcast
  calc -((lam ^ 2 / Real.cosh (lam * p.2) ^ 2 : ℝ) : ℂ) * singleQBall lam p +
        -((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) *
          (-((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) * singleQBall lam p)
      = (-((lam ^ 2 / Real.cosh (lam * p.2) ^ 2 : ℝ) : ℂ) +
          ((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) ^ 2) * singleQBall lam p := by ring
    _ = ((lam : ℂ) ^ 2 - 2 * ((lam ^ 2 / Real.cosh (lam * p.2) ^ 2 : ℝ) : ℂ)) *
          singleQBall lam p := by rw [Complex.ofReal_mul, hcast]

/-- Exact action of the wave operator `waveOp` on `singleQBall lam` for `|lam| ≤ 1`:
`∂^2 Ψ = -Ψ + 2 * Ψ * |Ψ|^2`. -/
theorem waveOp_singleQBall {lam : ℝ} (h : |lam| ≤ 1) (p : ℝ × ℝ) :
    waveOp (singleQBall lam) p =
      -singleQBall lam p + 2 * singleQBall lam p * ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ) := by
  rw [waveOp_def, partialFst_partialFst_singleQBall, partialSnd_partialSnd_singleQBall]
  have hw : ((qBallFreq lam : ℂ) ^ 2) = 1 - (lam : ℂ) ^ 2 := by
    exact_mod_cast qBallFreq_sq_abs h
  rw [hw]
  ring

/-- Exact Klein–Gordon action on `singleQBall lam` for `|lam| ≤ 1`:
`(∂^2 + 1) Ψ = 2 * Ψ * |Ψ|^2`. -/
theorem kleinGordonOp_singleQBall {lam : ℝ} (h : |lam| ≤ 1) (p : ℝ × ℝ) :
    kleinGordonOp (singleQBall lam) p =
      2 * singleQBall lam p * ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ) := by
  rw [kleinGordonOp_def, waveOp_singleQBall h p]
  ring

/-- Exact complex Lorentzian squared-gradient identity for `singleQBall lam` when `|lam| ≤ 1`:
`minkowskiGradSq (singleQBall lam) p + (singleQBall lam p) ^ 2 = |Ψ|^2 * Ψ^2`. -/
theorem minkowskiGradSq_singleQBall {lam : ℝ} (h : |lam| ≤ 1) (p : ℝ × ℝ) :
    minkowskiGradSq (singleQBall lam) p + singleQBall lam p ^ 2 =
      ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ) * singleQBall lam p ^ 2 := by
  rw [minkowskiGradSq_def, partialFst_singleQBall, partialSnd_singleQBall, norm_singleQBall_sq]
  have hw : qBallFreq lam ^ 2 = 1 - lam ^ 2 := qBallFreq_sq_abs h
  have hsq_tanh : Real.tanh (lam * p.2) ^ 2 = 1 - 1 / Real.cosh (lam * p.2) ^ 2 := by
    linarith [Real.one_sub_tanh_sq (lam * p.2)]
  have hreal : -(qBallFreq lam ^ 2) - (lam * Real.tanh (lam * p.2)) ^ 2 + 1 =
      lam ^ 2 / Real.cosh (lam * p.2) ^ 2 := by
    rw [hw, mul_pow, hsq_tanh]
    ring
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one] at hcast
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (Complex.I * (qBallFreq lam : ℂ) * singleQBall lam p) ^ 2 -
        (-((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) * singleQBall lam p) ^ 2 +
          singleQBall lam p ^ 2
      = (Complex.I ^ 2 * (qBallFreq lam : ℂ) ^ 2 -
          ((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) ^ 2 + 1) * singleQBall lam p ^ 2 := by ring
    _ = (-((qBallFreq lam : ℂ) ^ 2) -
          ((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) ^ 2 + 1) * singleQBall lam p ^ 2 := by
        rw [hi]; ring
    _ = ((lam ^ 2 / Real.cosh (lam * p.2) ^ 2 : ℝ) : ℂ) * singleQBall lam p ^ 2 := by
        rw [hcast]

/-- Exact real Lorentzian kinetic-density identity for `singleQBall lam` when `|lam| ≤ 1`:
`minkowskiNormGradSq (singleQBall lam) p - ‖singleQBall lam p‖ ^ 2 =
-2 * lam ^ 2 * ‖singleQBall lam p‖ ^ 2 + ‖singleQBall lam p‖ ^ 4`. -/
theorem minkowskiNormGradSq_singleQBall {lam : ℝ} (h : |lam| ≤ 1) (p : ℝ × ℝ) :
    minkowskiNormGradSq (singleQBall lam) p - ‖singleQBall lam p‖ ^ 2 =
      -2 * lam ^ 2 * ‖singleQBall lam p‖ ^ 2 + ‖singleQBall lam p‖ ^ 4 := by
  rw [minkowskiNormGradSq_def, partialFst_singleQBall, partialSnd_singleQBall]
  have hnf : ‖Complex.I * (qBallFreq lam : ℂ) * singleQBall lam p‖ ^ 2 =
      qBallFreq lam ^ 2 * ‖singleQBall lam p‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hns : ‖-((lam * Real.tanh (lam * p.2) : ℝ) : ℂ) * singleQBall lam p‖ ^ 2 =
      (lam * Real.tanh (lam * p.2)) ^ 2 * ‖singleQBall lam p‖ ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hw : qBallFreq lam ^ 2 = 1 - lam ^ 2 := qBallFreq_sq_abs h
  have hsq_tanh : Real.tanh (lam * p.2) ^ 2 = 1 - 1 / Real.cosh (lam * p.2) ^ 2 := by
    linarith [Real.one_sub_tanh_sq (lam * p.2)]
  have hnorm_sq : ‖singleQBall lam p‖ ^ 2 = lam ^ 2 / Real.cosh (lam * p.2) ^ 2 :=
    norm_singleQBall_sq lam p
  rw [hnf, hns]
  calc qBallFreq lam ^ 2 * ‖singleQBall lam p‖ ^ 2 -
        (lam * Real.tanh (lam * p.2)) ^ 2 * ‖singleQBall lam p‖ ^ 2 - ‖singleQBall lam p‖ ^ 2
      = ((1 - lam ^ 2) - lam ^ 2 * (1 - 1 / Real.cosh (lam * p.2) ^ 2) - 1) *
          ‖singleQBall lam p‖ ^ 2 := by rw [hw, mul_pow, hsq_tanh]; ring
    _ = (-2 * lam ^ 2 + lam ^ 2 / Real.cosh (lam * p.2) ^ 2) * ‖singleQBall lam p‖ ^ 2 := by
          ring
    _ = (-2 * lam ^ 2 + ‖singleQBall lam p‖ ^ 2) * ‖singleQBall lam p‖ ^ 2 := by rw [hnorm_sq]
    _ = -2 * lam ^ 2 * ‖singleQBall lam p‖ ^ 2 + ‖singleQBall lam p‖ ^ 4 := by ring

/-- Exact vanishing of the universal RG $Q$-ball PDE residual on `singleQBall lam` for all
`|lam| ≤ 1`. -/
theorem rgResidual_singleQBall {lam : ℝ} (h : |lam| ≤ 1) (p : ℝ × ℝ) :
    rgResidual (singleQBall lam) p = 0 := by
  rw [rgResidual_def, kleinGordonOp_singleQBall h p, sub_self]

/-- Exact vanishing of the integrable complex sine-Gordon PDE residual on `singleQBall lam`
for all `|lam| < 1`. -/
theorem csgResidual_singleQBall {lam : ℝ} (h : |lam| < 1) (p : ℝ × ℝ) :
    csgResidual (singleQBall lam) p = 0 := by
  have hden_pos : 0 < 1 - ‖singleQBall lam p‖ ^ 2 := by
    have hlt := norm_singleQBall_lt_one h p
    nlinarith [norm_nonneg (singleQBall lam p)]
  have hden_ne : (1 : ℂ) - ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hmg : minkowskiGradSq (singleQBall lam) p =
      -(1 - ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ)) * singleQBall lam p ^ 2 := by
    linear_combination minkowskiGradSq_singleQBall h.le p
  have hconj : starRingEnd ℂ (singleQBall lam p) * singleQBall lam p =
      ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [csgResidual_def, kleinGordonOp_singleQBall h.le p, hmg]
  have hdiv : starRingEnd ℂ (singleQBall lam p) *
      (-(1 - ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ)) * singleQBall lam p ^ 2) /
      (1 - ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ)) =
      -(singleQBall lam p * ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ)) := by
    field_simp [hden_ne]
    calc -(starRingEnd ℂ (singleQBall lam p) * singleQBall lam p ^ 2)
        = -(starRingEnd ℂ (singleQBall lam p) * singleQBall lam p * singleQBall lam p) := by ring
      _ = -(singleQBall lam p * ((‖singleQBall lam p‖ ^ 2 : ℝ) : ℂ)) := by rw [hconj]; ring
    ring
  rw [hdiv]
  ring

/-- Stationarity of the universal complex $\phi^4$ rectangular action at `singleQBall lam` for
all `|lam| ≤ 1`. -/
theorem isStationaryRect_rgLagrangian_singleQBall {lam : ℝ} (h : |lam| ≤ 1)
    {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ < t₂) (hx : x₁ < x₂) :
    IsStationaryRect rgLagrangian t₁ t₂ x₁ x₂ (singleQBall lam) := by
  have hcd : ContDiffOn ℝ 2 (singleQBall lam) Set.univ :=
    ((contDiff_singleQBall lam).of_le le_top).contDiffOn
  rw [isStationaryRect_rgLagrangian_iff ht hx isOpen_univ (Set.subset_univ _) hcd]
  intro p _
  exact rgResidual_singleQBall h p

/-- Stationarity of the complex sine-Gordon rectangular action at `singleQBall lam` for all
`|lam| < 1`. -/
theorem isStationaryRect_csgLagrangian_singleQBall {lam : ℝ} (h : |lam| < 1)
    {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ < t₂) (hx : x₁ < x₂) :
    IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (singleQBall lam) := by
  have hcd : ContDiffOn ℝ 2 (singleQBall lam) Set.univ :=
    ((contDiff_singleQBall lam).of_le le_top).contDiffOn
  have hbound : ∀ p ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, ‖singleQBall lam p‖ < 1 :=
    fun p _ ↦ norm_singleQBall_lt_one h p
  rw [isStationaryRect_csgLagrangian_iff ht hx isOpen_univ (Set.subset_univ _) hcd hbound]
  intro p _
  exact csgResidual_singleQBall h p

end SingleQBallPDE

/-! ### 3. Asymptotic Oscillon Theorems and Benchmarks -/

section AsymptoticsAndBenchmarks

private lemma abs_le_one_nhds : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε| ≤ 1 := by
  have h : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  exact h.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))

/-- Asymptotic amplitude bound `singleQBall ε p =O[𝓝 0] (fun ε ↦ ε)`. -/
theorem singleQBall_isBigO (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ singleQBall ε p) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε :=
  Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by
    simpa [Real.norm_eq_abs] using norm_singleQBall_le_abs ε p

/-- Asymptotic `O(ε ^ 4)` bound for the complex Minkowski gradient defect
`minkowskiGradSq (singleQBall ε) p + singleQBall ε p ^ 2`. -/
theorem minkowskiGradSq_add_sq_singleQBall_isBigO (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ minkowskiGradSq (singleQBall ε) p + singleQBall ε p ^ 2) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 4 := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [abs_le_one_nhds] with ε hε
  rw [minkowskiGradSq_singleQBall hε p, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_pow, one_mul,
    show ‖singleQBall ε p‖ ^ 2 * ‖singleQBall ε p‖ ^ 2 = ‖singleQBall ε p‖ ^ 4 by ring]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_singleQBall_le_abs ε p) 4

/-- Asymptotic `O(ε ^ 4)` bound for the real Lorentzian kinetic defect
`minkowskiNormGradSq (singleQBall ε) p - ‖singleQBall ε p‖ ^ 2`. -/
theorem minkowskiNormGradSq_sub_normSq_singleQBall_isBigO (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ minkowskiNormGradSq (singleQBall ε) p - ‖singleQBall ε p‖ ^ 2) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 4 := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [abs_le_one_nhds] with ε hε
  rw [minkowskiNormGradSq_singleQBall hε p, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hle : ‖singleQBall ε p‖ ≤ |ε| := norm_singleQBall_le_abs ε p
  have hsq : ‖singleQBall ε p‖ ^ 2 ≤ |ε| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hq4 : ‖singleQBall ε p‖ ^ 4 ≤ |ε| ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
  have hε2 : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
  calc |-2 * ε ^ 2 * ‖singleQBall ε p‖ ^ 2 + ‖singleQBall ε p‖ ^ 4|
      ≤ |-2 * ε ^ 2 * ‖singleQBall ε p‖ ^ 2| + |‖singleQBall ε p‖ ^ 4| := abs_add_le _ _
    _ = 2 * |ε| ^ 2 * ‖singleQBall ε p‖ ^ 2 + ‖singleQBall ε p‖ ^ 4 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg (norm_nonneg _) 2),
          abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), hε2]
    _ ≤ 2 * |ε| ^ 2 * |ε| ^ 2 + |ε| ^ 4 := by nlinarith
    _ = 3 * |ε| ^ 4 := by ring

/-- Asymptotic `O(ε ^ 4)` bound for `rgResidual (singleQBall ε) p` (which vanishes identically
for `|ε| ≤ 1`). -/
theorem rgResidual_singleQBall_isBigO (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ rgResidual (singleQBall ε) p) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [abs_le_one_nhds] with ε hε
  rw [rgResidual_singleQBall hε p]
  simp

/-- **Dressed single-$Q$-ball oscillon theorem for cubic-quartic potentials**: for
`0 < betaCoeff a₃ a₄`, `dressedOscillon a₃ a₄ (singleQBall ε)` solves the scalar nonlinear wave
equation `∂^2 φ + φ - a₃ φ^2 - a₄ φ^3 = O(ε ^ 4)` as `ε → 0`. -/
theorem dressedOscillon_singleQBall_pde_residual_isBigO (a₃ a₄ : ℝ) (hβ : 0 < betaCoeff a₃ a₄)
    (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon a₃ a₄ (singleQBall ε)) p +
      cubicQuadPotentialDeriv a₃ a₄ (dressedOscillon a₃ a₄ (singleQBall ε) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  refine dressedOscillon_pde_residual_isBigO a₃ a₄ hβ p singleQBall ?_ (singleQBall_isBigO p)
    ?_ (minkowskiGradSq_add_sq_singleQBall_isBigO p)
    (minkowskiNormGradSq_sub_normSq_singleQBall_isBigO p)
  · exact Filter.Eventually.of_forall fun ε ↦
      ((contDiff_singleQBall ε).of_le le_top).contDiffAt
  · simpa only [rgResidual_def] using rgResidual_singleQBall_isBigO p

/-- **Dressed single-$Q$-ball oscillon theorem for general `C^5` potentials**: for
`0 < betaCoeff a₃ a₄` and any `C^5` potential `V` with `V'(0) = 0`, `V''(0) = 1`,
`V'''(0) = -2 * a₃`, `V''''(0) = -6 * a₄`, `dressedOscillon a₃ a₄ (singleQBall ε)` satisfies
`∂^2 φ + V'(φ) = O(ε ^ 4)` as `ε → 0`. -/
theorem dressedOscillon_singleQBall_general_potential_residual_isBigO (a₃ a₄ : ℝ)
    (hβ : 0 < betaCoeff a₃ a₄) (p : ℝ × ℝ) {V : ℝ → ℝ} (hV : ContDiffAt ℝ 5 V 0)
    (hV1 : deriv V 0 = 0) (hV2 : iteratedDeriv 2 V 0 = 1)
    (hV3 : iteratedDeriv 3 V 0 = -2 * a₃) (hV4 : iteratedDeriv 4 V 0 = -6 * a₄) :
    (fun ε ↦ waveOp (dressedOscillon a₃ a₄ (singleQBall ε)) p +
      deriv V (dressedOscillon a₃ a₄ (singleQBall ε) p)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  refine dressedOscillon_general_potential_residual_isBigO a₃ a₄ hβ p singleQBall ?_
    (singleQBall_isBigO p) ?_ (minkowskiGradSq_add_sq_singleQBall_isBigO p)
    (minkowskiNormGradSq_sub_normSq_singleQBall_isBigO p) hV hV1 hV2 hV3 hV4
  · exact Filter.Eventually.of_forall fun ε ↦
      ((contDiff_singleQBall ε).of_le le_top).contDiffAt
  · simpa only [rgResidual_def] using rgResidual_singleQBall_isBigO p

/-- Explicit trigonometric expansion of `dressedOscillon a₃ a₄ (singleQBall lam) p`. -/
theorem dressedOscillon_singleQBall_eq (a₃ a₄ lam : ℝ) (p : ℝ × ℝ) :
    let β := betaCoeff a₃ a₄
    let α := alphaCoeff a₃ a₄
    let s := Real.sqrt (2 / β)
    let amp := lam / Real.cosh (lam * p.2)
    let θ := qBallFreq lam * p.1
    dressedOscillon a₃ a₄ (singleQBall lam) p =
      2 * s * amp * Real.cos θ -
        (4 * a₃ / (3 * β)) * amp ^ 2 * Real.cos (2 * θ) +
        (4 * a₃ / β) * amp ^ 2 +
        2 * α * s ^ 3 * amp ^ 3 * Real.cos (3 * θ) := by
  dsimp only
  set β := betaCoeff a₃ a₄
  set α := alphaCoeff a₃ a₄
  set s := Real.sqrt (2 / β)
  set amp := lam / Real.cosh (lam * p.2)
  set θ := qBallFreq lam * p.1
  set E : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hΨ : singleQBall lam p = (amp : ℂ) * E := singleQBall_apply lam p
  have hnorm : ‖singleQBall lam p‖ ^ 2 = amp ^ 2 := by
    rw [norm_singleQBall_sq, div_pow]
  have hE1 : E.re = Real.cos θ := by
    rw [show E = Complex.exp ((θ : ℂ) * Complex.I) by simp [E, mul_comm]]
    exact Complex.exp_ofReal_mul_I_re θ
  have hE2 : (E ^ 2).re = Real.cos (2 * θ) := by
    rw [← Complex.exp_nat_mul]
    rw [show (2 : ℕ) * (Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re (2 * θ)
  have hE3 : (E ^ 3).re = Real.cos (3 * θ) := by
    rw [← Complex.exp_nat_mul]
    rw [show (3 : ℕ) * (Complex.I * (θ : ℂ)) = ((3 * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re (3 * θ)
  have hre1 : ((singleQBall lam p)).re = amp * Real.cos θ := by
    rw [hΨ, Complex.re_ofReal_mul, hE1]
  have hre2 : (singleQBall lam p ^ 2).re = amp ^ 2 * Real.cos (2 * θ) := by
    rw [hΨ, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hE2]
  have hre3 : (singleQBall lam p ^ 3).re = amp ^ 3 * Real.cos (3 * θ) := by
    rw [hΨ, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hE3]
  rw [dressedOscillon_apply, twoRe_def]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hre1, hre2, hre3, hnorm]
  ring

/-- Sub-unit parameter bound `|0.2| < 1` for the `φ³` benchmark. -/
theorem abs_phi3_benchmark_lt_one : |(0.2 : ℝ)| < 1 := by norm_num

/-- Sub-unit parameter bound `|0.15| < 1` for the double-well `φ⁴` benchmark. -/
theorem abs_doubleWellPhi4_benchmark_lt_one : |(0.15 : ℝ)| < 1 := by norm_num

/-- Frequency `qBallFreq (0.2 : ℝ) = √(24 / 25)` for the `φ³` benchmark. -/
theorem qBallFreq_phi3_benchmark : qBallFreq (0.2 : ℝ) = Real.sqrt (24 / 25) := by
  rw [qBallFreq_def]
  norm_num

/-- Frequency `qBallFreq (0.15 : ℝ) = √(391 / 400)` for the double-well `φ⁴` benchmark. -/
theorem qBallFreq_doubleWellPhi4_benchmark : qBallFreq (0.15 : ℝ) = Real.sqrt (391 / 400) := by
  rw [qBallFreq_def]
  norm_num

/-- Exact dressing coefficients `(α, β) = (1 / 12, 10 / 3)` and explicit trigonometric dressing
formula for `dressedOscillon 1 0 (singleQBall (0.2 : ℝ))` (`φ³` benchmark). -/
theorem dressedOscillon_phi3_benchmark_eq (p : ℝ × ℝ) :
    alphaCoeff 1 0 = 1 / 12 ∧ betaCoeff 1 0 = 10 / 3 ∧
      dressedOscillon 1 0 (singleQBall (0.2 : ℝ)) p =
        2 * Real.sqrt (3 / 5) * (0.2 / Real.cosh (0.2 * p.2)) *
            Real.cos (qBallFreq 0.2 * p.1) -
          (2 / 5) * (0.2 / Real.cosh (0.2 * p.2)) ^ 2 *
            Real.cos (2 * (qBallFreq 0.2 * p.1)) +
          (6 / 5) * (0.2 / Real.cosh (0.2 * p.2)) ^ 2 +
          (1 / 6) * Real.sqrt (3 / 5) ^ 3 * (0.2 / Real.cosh (0.2 * p.2)) ^ 3 *
            Real.cos (3 * (qBallFreq 0.2 * p.1)) := by
  refine ⟨alpha_beta_phi3.1, alpha_beta_phi3.2, ?_⟩
  rw [dressedOscillon_singleQBall_eq 1 0 0.2 p, alpha_beta_phi3.1, alpha_beta_phi3.2]
  norm_num

/-- Exact dressing coefficients `(α, β) = (1 / 4, 6)` and explicit trigonometric dressing formula
for `dressedOscillon (3 / 2) (-1 / 2) (singleQBall (0.15 : ℝ))` (double-well `φ⁴` benchmark). -/
theorem dressedOscillon_doubleWellPhi4_benchmark_eq (p : ℝ × ℝ) :
    alphaCoeff (3 / 2) (-1 / 2) = 1 / 4 ∧ betaCoeff (3 / 2) (-1 / 2) = 6 ∧
      dressedOscillon (3 / 2) (-1 / 2) (singleQBall (0.15 : ℝ)) p =
        2 * Real.sqrt (1 / 3) * (0.15 / Real.cosh (0.15 * p.2)) *
            Real.cos (qBallFreq 0.15 * p.1) -
          (1 / 3) * (0.15 / Real.cosh (0.15 * p.2)) ^ 2 *
            Real.cos (2 * (qBallFreq 0.15 * p.1)) +
          (0.15 / Real.cosh (0.15 * p.2)) ^ 2 +
          (1 / 2) * Real.sqrt (1 / 3) ^ 3 * (0.15 / Real.cosh (0.15 * p.2)) ^ 3 *
            Real.cos (3 * (qBallFreq 0.15 * p.1)) := by
  refine ⟨alpha_beta_doubleWellPhi4.1, alpha_beta_doubleWellPhi4.2, ?_⟩
  rw [dressedOscillon_singleQBall_eq (3 / 2) (-1 / 2) 0.15 p,
    alpha_beta_doubleWellPhi4.1, alpha_beta_doubleWellPhi4.2]
  norm_num

/-- Exact PDE residuals and unit-disc bound for `singleQBall (0.2 : ℝ)` (`φ³` benchmark). -/
theorem singleQBall_phi3_residual_zero (p : ℝ × ℝ) :
    rgResidual (singleQBall (0.2 : ℝ)) p = 0 ∧
      csgResidual (singleQBall (0.2 : ℝ)) p = 0 ∧
      ‖singleQBall (0.2 : ℝ) p‖ < 1 :=
  ⟨rgResidual_singleQBall abs_phi3_benchmark_lt_one.le p,
    csgResidual_singleQBall abs_phi3_benchmark_lt_one p,
    norm_singleQBall_lt_one abs_phi3_benchmark_lt_one p⟩

/-- Exact PDE residuals and unit-disc bound for `singleQBall (0.15 : ℝ)`
(double-well `φ⁴` benchmark). -/
theorem singleQBall_doubleWellPhi4_residual_zero (p : ℝ × ℝ) :
    rgResidual (singleQBall (0.15 : ℝ)) p = 0 ∧
      csgResidual (singleQBall (0.15 : ℝ)) p = 0 ∧
      ‖singleQBall (0.15 : ℝ) p‖ < 1 :=
  ⟨rgResidual_singleQBall abs_doubleWellPhi4_benchmark_lt_one.le p,
    csgResidual_singleQBall abs_doubleWellPhi4_benchmark_lt_one p,
    norm_singleQBall_lt_one abs_doubleWellPhi4_benchmark_lt_one p⟩

/-- Exact derivative of the `φ³` potential `phi3Potential`. -/
theorem deriv_phi3Potential (φ : ℝ) :
    deriv phi3Potential φ = cubicQuadPotentialDeriv 1 0 φ := by
  have hfn : phi3Potential = cubicQuadPotential 1 0 := funext fun x ↦ by
    rw [phi3Potential_def, cubicQuadPotential_def]
    ring
  rw [hfn]
  exact (hasDerivAt_cubicQuadPotential 1 0 φ).deriv

/-- Exact derivative of the double-well `φ⁴` potential `doubleWellPhi4Potential`. -/
theorem deriv_doubleWellPhi4Potential (φ : ℝ) :
    deriv doubleWellPhi4Potential φ = cubicQuadPotentialDeriv (3 / 2) (-1 / 2) φ := by
  have hfn : doubleWellPhi4Potential = cubicQuadPotential (3 / 2) (-1 / 2) := funext fun x ↦ by
    rw [doubleWellPhi4Potential_eq, cubicQuadPotential_def]
    ring
  rw [hfn]
  exact (hasDerivAt_cubicQuadPotential (3 / 2) (-1 / 2) φ).deriv

/-- Asymptotic `O(ε ^ 4)` PDE residual bound for the dressed single-$Q$-ball oscillon in the
`φ³` theory (`a₃ = 1, a₄ = 0`). -/
theorem singleOscillon_phi3_isBigO (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon 1 0 (singleQBall ε)) p +
      deriv phi3Potential (dressedOscillon 1 0 (singleQBall ε) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  have hβ : 0 < betaCoeff 1 0 := by rw [alpha_beta_phi3.2]; norm_num
  simpa only [deriv_phi3Potential] using
    dressedOscillon_singleQBall_pde_residual_isBigO 1 0 hβ p

/-- Asymptotic `O(ε ^ 4)` PDE residual bound for the dressed single-$Q$-ball oscillon in the
double-well `φ⁴` theory (`a₃ = 3 / 2, a₄ = -1 / 2`). -/
theorem singleOscillon_doubleWellPhi4_isBigO (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon (3 / 2) (-1 / 2) (singleQBall ε)) p +
      deriv doubleWellPhi4Potential
        (dressedOscillon (3 / 2) (-1 / 2) (singleQBall ε) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  have hβ : 0 < betaCoeff (3 / 2) (-1 / 2) := by
    rw [alpha_beta_doubleWellPhi4.2]
    norm_num
  simpa only [deriv_doubleWellPhi4Potential] using
    dressedOscillon_singleQBall_pde_residual_isBigO (3 / 2) (-1 / 2) hβ p

end AsymptoticsAndBenchmarks

end Papers.arxiv_2410_24109
