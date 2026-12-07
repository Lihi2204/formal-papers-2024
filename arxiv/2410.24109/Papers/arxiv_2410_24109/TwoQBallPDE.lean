module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v2), https://arxiv.org/abs/2410.24109v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.TwoQBall
public import Papers.arxiv_2410_24109.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-$Q$-Ball Complex Sine-Gordon PDE Verification and Benchmarks

Exact spacetime derivatives, Hirota bilinear identity, general $C^2$ quotient reduction for the
complex sine-Gordon ($\mathbb{C}\mathrm{sG}$) PDE, global cleared and quotient PDE solutions for
`twoQBall`, rectangular action stationarity, and Figs. 2–3 benchmarks (`arXiv:2410.24109v2`),
under standard Lean axioms.

## Main declarations

* `partialFst_twoQBallClearedNum`, `partialSnd_twoQBallClearedNum`, `waveOp_twoQBallClearedNum`,
  `partialFst_twoQBallClearedDen`, `partialSnd_twoQBallClearedDen`, `waveOp_twoQBallClearedDen`.
* `twoQBallClearedDen_hirota_eq`: real Hirota identity $D \square D - (D_t^2 - D_x^2) + |N|^2 = 0$.
* `partialFst_div_ofReal`, `partialSnd_div_ofReal`, `waveOp_div_ofReal`,
  `csgClearedResidual_div_ofReal_eq`, `csgResidual_div_ofReal_eq`: $C^2$ quotient formulas.
* `csgClearedResidual_twoQBall`, `norm_twoQBall_lt_one`, `csgResidual_twoQBall_of_norm_ne_one`,
  `csgResidual_twoQBall`, `isStationaryRect_csgLagrangian_twoQBall`, and Figs. 2–3 benchmarks.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section IV (`\label{sec:IV}`, lines 342, 353–382): Eqs. (19)–(21)
  and Figs. 2–3 benchmark parameters.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Exact Derivatives of the Cleared Two-$Q$-Ball Numerator and Denominator -/

section ClearedDerivatives

private lemma hasDerivAt_cexp_i_mul (w t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (w : ℂ) * (s : ℂ)))
      (Complex.I * (w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))) t := by
  convert ((hasDerivAt_id' t).ofReal_comp.const_mul (Complex.I * (w : ℂ))).cexp using 1
  simp; ring

private lemma hasDerivAt_cosh_mul (lam x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (lam * y)) (lam * Real.sinh (lam * x)) x :=
  ((hasDerivAt_id' x).const_mul lam).cosh.congr_deriv (by ring)

private lemma hasDerivAt_sinh_mul (lam x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (lam * y)) (lam * Real.cosh (lam * x)) x :=
  ((hasDerivAt_id' x).const_mul lam).sinh.congr_deriv (by ring)

/-- Exact first time partial derivative of `twoQBallClearedNum lam₁ lam₂`. -/
theorem partialFst_twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialFst (twoQBallClearedNum lam₁ lam₂) p =
      -((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) *
        (((lam₁ * qBallFreq lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
          ((lam₂ * qBallFreq lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) := by
  rw [partialFst_def, funext fun t ↦ twoQBallClearedNum_apply lam₁ lam₂ t p.2]; dsimp only
  have d1 := (hasDerivAt_cexp_i_mul (qBallFreq lam₁) p.1).const_mul
    ((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ)
  have d2 := (hasDerivAt_cexp_i_mul (qBallFreq lam₂) p.1).const_mul
    ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ)
  rw [((d1.fun_sub d2).const_mul
    (Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ))).deriv]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact first spatial partial derivative of `twoQBallClearedNum lam₁ lam₂`. -/
theorem partialSnd_twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialSnd (twoQBallClearedNum lam₁ lam₂) p =
      Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) * ((lam₁ * lam₂ : ℝ) : ℂ) *
        ((Real.sinh (lam₂ * p.2) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
          (Real.sinh (lam₁ * p.2) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) := by
  rw [partialSnd_def, funext fun x ↦ twoQBallClearedNum_apply lam₁ lam₂ p.1 x]; dsimp only
  have d1 := ((hasDerivAt_cosh_mul lam₂ p.2).const_mul lam₁).ofReal_comp.mul_const
    (Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)))
  have d2 := ((hasDerivAt_cosh_mul lam₁ p.2).const_mul lam₂).ofReal_comp.mul_const
    (Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ)))
  rw [((d1.fun_sub d2).const_mul
    (Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ))).deriv]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]; ring

/-- Exact wave operator (d'Alembertian) applied to `twoQBallClearedNum lam₁ lam₂`. -/
theorem waveOp_twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    waveOp (twoQBallClearedNum lam₁ lam₂) p =
      Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) *
        (((-lam₁ * (qBallFreq lam₁ ^ 2 + lam₂ ^ 2) * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
          ((-lam₂ * (qBallFreq lam₂ ^ 2 + lam₁ ^ 2) * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) := by
  rw [waveOp_def, funext (partialFst_twoQBallClearedNum lam₁ lam₂),
    funext (partialSnd_twoQBallClearedNum lam₁ lam₂), partialFst_def, partialSnd_def]
  dsimp only
  have d1t := (hasDerivAt_cexp_i_mul (qBallFreq lam₁) p.1).const_mul
    ((lam₁ * qBallFreq lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ)
  have d2t := (hasDerivAt_cexp_i_mul (qBallFreq lam₂) p.1).const_mul
    ((lam₂ * qBallFreq lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ)
  have d1x := (hasDerivAt_sinh_mul lam₂ p.2).ofReal_comp.mul_const
    (Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)))
  have d2x := (hasDerivAt_sinh_mul lam₁ p.2).ofReal_comp.mul_const
    (Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ)))
  rw [((d1t.fun_sub d2t).const_mul (-((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ))).deriv,
    ((d1x.fun_sub d2x).const_mul (Complex.I *
      ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) * ((lam₁ * lam₂ : ℝ) : ℂ))).deriv]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg]; ring

/-- Exact first time partial derivative of `twoQBallClearedDen lam₁ lam₂`. -/
theorem partialFst_twoQBallClearedDen (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialFst (twoQBallClearedDen lam₁ lam₂) p =
      lam₁ * lam₂ * (qBallFreq lam₁ - qBallFreq lam₂) *
        Real.sin (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)) := by
  rw [partialFst_def, funext fun t ↦ twoQBallClearedDen_apply lam₁ lam₂ t p.2]; dsimp only
  have dcos := (((hasDerivAt_id' p.1).mul_const (qBallFreq lam₁ - qBallFreq lam₂)).cos).const_add
    (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2))
  rw [((hasDerivAt_const p.1 ((1 - qBallFreq lam₁ * qBallFreq lam₂) * Real.cosh (lam₁ * p.2) *
    Real.cosh (lam₂ * p.2))).fun_sub (dcos.const_mul (lam₁ * lam₂))).deriv]
  ring

/-- Exact first spatial partial derivative of `twoQBallClearedDen lam₁ lam₂`. -/
theorem partialSnd_twoQBallClearedDen (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialSnd (twoQBallClearedDen lam₁ lam₂) p =
      (1 - qBallFreq lam₁ * qBallFreq lam₂) *
          (lam₁ * Real.sinh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) +
            lam₂ * Real.cosh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)) -
        lam₁ * lam₂ *
          (lam₁ * Real.cosh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
            lam₂ * Real.sinh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) := by
  rw [partialSnd_def, funext fun x ↦ twoQBallClearedDen_apply lam₁ lam₂ p.1 x]; dsimp only
  have d1 := ((hasDerivAt_cosh_mul lam₁ p.2).const_mul
    (1 - qBallFreq lam₁ * qBallFreq lam₂)).fun_mul (hasDerivAt_cosh_mul lam₂ p.2)
  have d2 := (((hasDerivAt_sinh_mul lam₁ p.2).fun_mul (hasDerivAt_sinh_mul lam₂ p.2)).add_const
    (Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)))).const_mul (lam₁ * lam₂)
  rw [(d1.fun_sub d2).deriv]; ring

/-- Exact wave operator (d'Alembertian) applied to `twoQBallClearedDen lam₁ lam₂`. -/
theorem waveOp_twoQBallClearedDen (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    waveOp (twoQBallClearedDen lam₁ lam₂) p =
      lam₁ * lam₂ * (qBallFreq lam₁ - qBallFreq lam₂) ^ 2 *
          Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)) -
        ((1 - qBallFreq lam₁ * qBallFreq lam₂) *
            ((lam₁ ^ 2 + lam₂ ^ 2) * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) +
              2 * lam₁ * lam₂ * Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)) -
          lam₁ * lam₂ *
            ((lam₁ ^ 2 + lam₂ ^ 2) * Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
              2 * lam₁ * lam₂ * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2))) := by
  rw [waveOp_def, funext (partialFst_twoQBallClearedDen lam₁ lam₂),
    funext (partialSnd_twoQBallClearedDen lam₁ lam₂), partialFst_def, partialSnd_def]
  dsimp only
  have dt := (((hasDerivAt_id' p.1).mul_const (qBallFreq lam₁ - qBallFreq lam₂)).sin).const_mul
    (lam₁ * lam₂ * (qBallFreq lam₁ - qBallFreq lam₂))
  have dc1 := hasDerivAt_cosh_mul lam₁ p.2; have dc2 := hasDerivAt_cosh_mul lam₂ p.2
  have ds1 := hasDerivAt_sinh_mul lam₁ p.2; have ds2 := hasDerivAt_sinh_mul lam₂ p.2
  have da := ((ds1.const_mul lam₁).fun_mul dc2).fun_add ((dc1.const_mul lam₂).fun_mul ds2)
  have db := ((dc1.const_mul lam₁).fun_mul ds2).fun_add ((ds1.const_mul lam₂).fun_mul dc2)
  rw [dt.deriv, ((da.const_mul (1 - qBallFreq lam₁ * qBallFreq lam₂)).fun_sub
    (db.const_mul (lam₁ * lam₂))).deriv]
  ring

end ClearedDerivatives

/-! ### 2. Hirota Bilinear Identity and General $C^2$ Quotient Reduction -/

section HirotaAndQuotient

private lemma conj_cexp_i_mul (w t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_conj]; simp [mul_assoc]

private lemma cexp_i_mul_cancel (w t : ℝ) :
    Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]; simp

private lemma two_cos_sub_eq_exp (w₁ w₂ t : ℝ) :
    2 * (Real.cos (t * (w₁ - w₂)) : ℂ) =
      Complex.exp (Complex.I * (w₁ : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (w₂ : ℂ) * (t : ℂ)) +
        Complex.exp (-Complex.I * (w₁ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (w₂ : ℂ) * (t : ℂ)) := by
  have ha : Complex.I * (w₁ : ℂ) * (t : ℂ) + -Complex.I * (w₂ : ℂ) * (t : ℂ) =
      ((t * (w₁ - w₂) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hb : -Complex.I * (w₁ : ℂ) * (t : ℂ) + Complex.I * (w₂ : ℂ) * (t : ℂ) =
      -((t * (w₁ - w₂) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [← Complex.exp_add, ← Complex.exp_add, ha, hb, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring

private lemma conj_twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    starRingEnd ℂ (twoQBallClearedNum lam₁ lam₂ p) =
      -Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) *
        (((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
          ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) := by
  rw [twoQBallClearedNum_def]
  simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, conj_cexp_i_mul]

private lemma sq_norm_twoQBallClearedNum (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    ‖twoQBallClearedNum lam₁ lam₂ p‖ ^ 2 =
      (qBallFreq lam₁ - qBallFreq lam₂) ^ 2 *
        (lam₁ ^ 2 * Real.cosh (lam₂ * p.2) ^ 2 + lam₂ ^ 2 * Real.cosh (lam₁ * p.2) ^ 2 -
          2 * lam₁ * lam₂ * Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) *
            Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))) := by
  refine Complex.ofReal_injective ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_twoQBallClearedNum,
    twoQBallClearedNum_def]; dsimp only
  set ω₁ := qBallFreq lam₁; set ω₂ := qBallFreq lam₂
  set a : ℂ := ((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ)
  set b : ℂ := ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ)
  set E₁ := Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))
  set E₂ := Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))
  set E₁c := Complex.exp (-Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))
  set E₂c := Complex.exp (-Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))
  have hfac : (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) * (a * E₁ - b * E₂)) *
      (-Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) * (a * E₁c - b * E₂c)) =
      -(Complex.I ^ 2) * ((ω₁ - ω₂ : ℝ) : ℂ) ^ 2 *
        (a ^ 2 * (E₁ * E₁c) + b ^ 2 * (E₂ * E₂c) - a * b * (E₁ * E₂c + E₁c * E₂)) := by ring
  rw [hfac, cexp_i_mul_cancel ω₁ p.1, cexp_i_mul_cancel ω₂ p.1,
    (two_cos_sub_eq_exp ω₁ ω₂ p.1).symm, Complex.I_sq]
  dsimp only [a, b, ω₁, ω₂]; push_cast; ring

/-- **Hirota bilinear identity** for `twoQBallClearedDen` and `twoQBallClearedNum`:
`D * waveOp D - (partialFst D ^ 2 - partialSnd D ^ 2) + ‖N‖ ^ 2 = 0` for all `|lam₁| ≤ 1`,
`|lam₂| ≤ 1`, and `p : ℝ × ℝ`. -/
theorem twoQBallClearedDen_hirota_eq {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1)
    (p : ℝ × ℝ) :
    twoQBallClearedDen lam₁ lam₂ p * waveOp (twoQBallClearedDen lam₁ lam₂) p -
        (partialFst (twoQBallClearedDen lam₁ lam₂) p ^ 2 -
          partialSnd (twoQBallClearedDen lam₁ lam₂) p ^ 2) +
      ‖twoQBallClearedNum lam₁ lam₂ p‖ ^ 2 = 0 := by
  rw [twoQBallClearedDen_def, waveOp_twoQBallClearedDen, partialFst_twoQBallClearedDen,
    partialSnd_twoQBallClearedDen, sq_norm_twoQBallClearedNum]; dsimp only
  set ω₁ := qBallFreq lam₁; set ω₂ := qBallFreq lam₂
  set c₁ := Real.cosh (lam₁ * p.2); set s₁ := Real.sinh (lam₁ * p.2)
  set c₂ := Real.cosh (lam₂ * p.2); set s₂ := Real.sinh (lam₂ * p.2)
  set C := Real.cos (p.1 * (ω₁ - ω₂)); set S := Real.sin (p.1 * (ω₁ - ω₂))
  linear_combination
    (-lam₁ ^ 2 * lam₂ ^ 2 * (ω₁ - ω₂) ^ 2) *
        (by linarith [Real.sin_sq_add_cos_sq (p.1 * (ω₁ - ω₂))] : S ^ 2 + C ^ 2 - 1 = 0) +
      (lam₁ ^ 2 * (-c₂ ^ 2 * lam₂ ^ 4 - 2 * c₂ ^ 2 * lam₂ ^ 2 * ω₁ * ω₂ + 2 * c₂ ^ 2 * lam₂ ^ 2 -
        c₂ ^ 2 * ω₁ ^ 2 * ω₂ ^ 2 + 2 * c₂ ^ 2 * ω₁ * ω₂ - c₂ ^ 2 + lam₁ ^ 2 * lam₂ ^ 2 * s₂ ^ 2 +
        lam₂ ^ 4 * s₂ ^ 2 + 2 * lam₂ ^ 2 * s₂ ^ 2 * ω₁ * ω₂ - 2 * lam₂ ^ 2 * s₂ ^ 2)) *
        (by linarith [Real.cosh_sq_sub_sinh_sq (lam₁ * p.2)] : c₁ ^ 2 - s₁ ^ 2 - 1 = 0) +
      (-lam₂ ^ 2 * (-c₁ ^ 2 * lam₁ ^ 2 * lam₂ ^ 2 + c₁ ^ 2 * ω₁ ^ 2 * ω₂ ^ 2 -
        2 * c₁ ^ 2 * ω₁ * ω₂ + c₁ ^ 2 + lam₁ ^ 4 + lam₁ ^ 2 * lam₂ ^ 2 +
        2 * lam₁ ^ 2 * ω₁ * ω₂ - 2 * lam₁ ^ 2)) *
        (by linarith [Real.cosh_sq_sub_sinh_sq (lam₂ * p.2)] : c₂ ^ 2 - s₂ ^ 2 - 1 = 0) +
      (-C * c₁ * c₂ * lam₁ * lam₂ * ω₁ * ω₂ + 2 * C * c₁ * c₂ * lam₁ * lam₂ * ω₂ ^ 2 -
        C * c₁ * c₂ * lam₁ * lam₂ - C * lam₁ ^ 2 * lam₂ ^ 2 * s₁ * s₂ -
        c₁ ^ 2 * lam₂ ^ 2 * ω₂ ^ 2 + c₁ ^ 2 * lam₂ ^ 2 - c₂ ^ 2 * lam₁ ^ 2 * ω₂ ^ 2 +
        c₂ ^ 2 * lam₁ ^ 2 - lam₁ ^ 2 * lam₂ ^ 2) *
        (by linarith [qBallFreq_sq_abs h₁] : ω₁ ^ 2 + lam₁ ^ 2 - 1 = 0) +
      (-2 * C * c₁ * c₂ * lam₁ ^ 3 * lam₂ - C * c₁ * c₂ * lam₁ * lam₂ * ω₁ * ω₂ +
        C * c₁ * c₂ * lam₁ * lam₂ - C * lam₁ ^ 2 * lam₂ ^ 2 * s₁ * s₂ +
        c₁ ^ 2 * lam₁ ^ 2 * lam₂ ^ 2 + c₂ ^ 2 * lam₁ ^ 4 - lam₁ ^ 2 * lam₂ ^ 2) *
        (by linarith [qBallFreq_sq_abs h₂] : ω₂ ^ 2 + lam₂ ^ 2 - 1 = 0)

private lemma exists_isOpen_contDiffOn_ne_zero {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : ContDiffAt ℝ 2 N p) (hD : ContDiffAt ℝ 2 D p) (hD0 : D p ≠ 0) :
    ∃ Ω : Set (ℝ × ℝ), p ∈ Ω ∧ IsOpen Ω ∧
      ContDiffOn ℝ 2 N Ω ∧ ContDiffOn ℝ 2 D Ω ∧ ∀ q ∈ Ω, D q ≠ 0 := by
  obtain ⟨u₁, hu₁_m, hu₁_c⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
    (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mp hN.contDiffWithinAt
  obtain ⟨u₂, hu₂_m, hu₂_c⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
    (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mp hD.contDiffWithinAt
  rw [insert_eq_of_mem (mem_univ p), nhdsWithin_univ, mem_nhds_iff] at hu₁_m hu₂_m
  rcases hu₁_m with ⟨U₁, hU₁s, hU₁o, hpU₁⟩; rcases hu₂_m with ⟨U₂, hU₂s, hU₂o, hpU₂⟩
  have hDU : ContDiffOn ℝ 2 D (U₁ ∩ U₂) := (hu₂_c.mono hU₂s).mono Set.inter_subset_right
  refine ⟨(U₁ ∩ U₂) ∩ D ⁻¹' {0}ᶜ, ⟨⟨hpU₁, hpU₂⟩, hD0⟩,
    hDU.continuousOn.isOpen_inter_preimage (hU₁o.inter hU₂o) isOpen_compl_singleton,
    ((hu₁_c.mono hU₁s).mono Set.inter_subset_left).mono Set.inter_subset_left,
    hDU.mono Set.inter_subset_left, fun _ hq ↦ hq.2⟩

/-- First time partial derivative of a quotient `N q / (D q : ℂ)` at a nonvanishing `C¹` point. -/
theorem partialFst_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : DifferentiableAt ℝ (fun t ↦ N (t, p.2)) p.1)
    (hD : DifferentiableAt ℝ (fun t ↦ D (t, p.2)) p.1) (hD0 : D p ≠ 0) :
    partialFst (fun q ↦ N q / (D q : ℂ)) p =
      (partialFst N p * (D p : ℂ) - N p * ((partialFst D p : ℝ) : ℂ)) / (D p : ℂ) ^ 2 := by
  rw [partialFst_def]
  exact (hN.hasDerivAt.fun_div hD.hasDerivAt.ofReal_comp (Complex.ofReal_ne_zero.mpr hD0)).deriv

/-- First spatial partial derivative of `N q / (D q : ℂ)` at a nonvanishing `C¹` point. -/
theorem partialSnd_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : DifferentiableAt ℝ (fun x ↦ N (p.1, x)) p.2)
    (hD : DifferentiableAt ℝ (fun x ↦ D (p.1, x)) p.2) (hD0 : D p ≠ 0) :
    partialSnd (fun q ↦ N q / (D q : ℂ)) p =
      (partialSnd N p * (D p : ℂ) - N p * ((partialSnd D p : ℝ) : ℂ)) / (D p : ℂ) ^ 2 := by
  rw [partialSnd_def]
  exact (hN.hasDerivAt.fun_div hD.hasDerivAt.ofReal_comp (Complex.ofReal_ne_zero.mpr hD0)).deriv

private lemma deriv_quot_num_div_sq {f f₁ : ℝ → ℂ} {g g₁ : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hf₁ : DifferentiableAt ℝ f₁ t)
    (hg : DifferentiableAt ℝ g t) (hg₁ : DifferentiableAt ℝ g₁ t) (hg0 : g t ≠ 0) :
    deriv (fun s ↦ (f₁ s * (g s : ℂ) - f s * ((g₁ s : ℝ) : ℂ)) / (g s : ℂ) ^ 2) t =
      (deriv f₁ t * (g t : ℂ) ^ 2 - f₁ t * (g t : ℂ) * ((deriv g t : ℝ) : ℂ) -
        deriv f t * (g t : ℂ) * ((g₁ t : ℝ) : ℂ) - f t * ((deriv g₁ t : ℝ) : ℂ) * (g t : ℂ) +
        2 * f t * ((g₁ t : ℝ) : ℂ) * ((deriv g t : ℝ) : ℂ)) / (g t : ℂ) ^ 3 := by
  have hgc : (g t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have dg := hg.hasDerivAt.ofReal_comp; have dg₁ := hg₁.hasDerivAt.ofReal_comp
  rw [(((hf₁.hasDerivAt.fun_mul dg).fun_sub (hf.hasDerivAt.fun_mul dg₁)).fun_div (dg.fun_pow 2)
    (pow_ne_zero 2 hgc)).deriv]
  field_simp [hgc]; ring

/-- Exact wave operator formula for a `C²` quotient `N q / (D q : ℂ)` when `D p ≠ 0`. -/
theorem waveOp_div_ofReal {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : ContDiffAt ℝ 2 N p) (hD : ContDiffAt ℝ 2 D p) (hD0 : D p ≠ 0) :
    waveOp (fun q ↦ N q / (D q : ℂ)) p =
      (waveOp N p * (D p : ℂ) ^ 2 -
        2 * (partialFst N p * ((partialFst D p : ℝ) : ℂ) -
          partialSnd N p * ((partialSnd D p : ℝ) : ℂ)) * (D p : ℂ) -
        N p * ((waveOp D p : ℝ) : ℂ) * (D p : ℂ) +
        2 * N p * (((partialFst D p : ℝ) : ℂ) ^ 2 - ((partialSnd D p : ℝ) : ℂ) ^ 2)) /
        (D p : ℂ) ^ 3 := by
  rcases p with ⟨t, x⟩
  obtain ⟨Ω, hpΩ, hΩ, hNΩ, hDΩ, hDne⟩ := exists_isOpen_contDiffOn_ne_zero hN hD hD0
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have h2eq : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hFt : EqOn (partialFst (fun q ↦ N q / (D q : ℂ))) (fun q ↦
      (partialFst N q * (D q : ℂ) - N q * ((partialFst D q : ℝ) : ℂ)) / (D q : ℂ) ^ 2) Ω :=
    fun q hq ↦ partialFst_div_ofReal (hNΩ.differentiableAt_fst hΩ h12 hq)
      (hDΩ.differentiableAt_fst hΩ h12 hq) (hDne q hq)
  have hFx : EqOn (partialSnd (fun q ↦ N q / (D q : ℂ))) (fun q ↦
      (partialSnd N q * (D q : ℂ) - N q * ((partialSnd D q : ℝ) : ℂ)) / (D q : ℂ) ^ 2) Ω :=
    fun q hq ↦ partialSnd_div_ofReal (hNΩ.differentiableAt_snd hΩ h12 hq)
      (hDΩ.differentiableAt_snd hΩ h12 hq) (hDne q hq)
  have h11 := deriv_quot_num_div_sq (hNΩ.differentiableAt_fst hΩ h12 hpΩ)
    ((h2eq ▸ hNΩ).partialFst hΩ |>.differentiableAt_fst hΩ le_rfl hpΩ)
    (hDΩ.differentiableAt_fst hΩ h12 hpΩ)
    ((h2eq ▸ hDΩ).partialFst hΩ |>.differentiableAt_fst hΩ le_rfl hpΩ) hD0
  have h22 := deriv_quot_num_div_sq (hNΩ.differentiableAt_snd hΩ h12 hpΩ)
    ((h2eq ▸ hNΩ).partialSnd hΩ |>.differentiableAt_snd hΩ le_rfl hpΩ)
    (hDΩ.differentiableAt_snd hΩ h12 hpΩ)
    ((h2eq ▸ hDΩ).partialSnd hΩ |>.differentiableAt_snd hΩ le_rfl hpΩ) hD0
  rw [waveOp_def, partialFst_congrOn hΩ hpΩ hFt, partialSnd_congrOn hΩ hpΩ hFx,
    partialFst_def, partialSnd_def, h11, h22, waveOp_def, waveOp_def]
  simp only [partialFst_def, partialSnd_def, Complex.ofReal_sub]
  field_simp [Complex.ofReal_ne_zero.mpr hD0]; ring

private lemma one_sub_norm_sq_ne_zero_c {z : ℂ} (hz : ‖z‖ ≠ 1) :
    (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
    show (1 : ℝ) - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hz.symm) (by positivity))

/-- **Cleared-denominator quotient reduction** for `csgResidual`: if `N : ℝ × ℝ → ℂ` and
`D : ℝ × ℝ → ℝ` are `C²` at `p`, `D p ≠ 0`, and satisfy the Hirota relation
`D p * waveOp D p - (partialFst D p ^ 2 - partialSnd D p ^ 2) + ‖N p‖ ^ 2 = 0`, then `(D p : ℂ) ^ 3`
times the cleared complex sine-Gordon residual of `N / D` reduces to a cubic polynomial in `(N, D)`
and their derivatives. -/
theorem csgClearedResidual_div_ofReal_eq {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : ContDiffAt ℝ 2 N p) (hD : ContDiffAt ℝ 2 D p) (hD0 : D p ≠ 0)
    (hH : D p * waveOp D p - (partialFst D p ^ 2 - partialSnd D p ^ 2) + ‖N p‖ ^ 2 = 0) :
    let ψ : ℝ × ℝ → ℂ := fun q ↦ N q / (D q : ℂ)
    (D p : ℂ) ^ 3 *
        ((1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) *
            (kleinGordonOp ψ p - ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (ψ p) * minkowskiGradSq ψ p) =
      (D p : ℂ) *
          ((D p : ℂ) * (waveOp N p + N p) -
            2 * (partialFst N p * ((partialFst D p : ℝ) : ℂ) -
              partialSnd N p * ((partialSnd D p : ℝ) : ℂ)) +
            N p * ((waveOp D p : ℝ) : ℂ)) +
        starRingEnd ℂ (N p) * (minkowskiGradSq N p - N p * waveOp N p) := by
  dsimp only
  have hNt := hN.differentiableAt (by norm_num); have hDt := hD.differentiableAt (by norm_num)
  have hft := partialFst_div_ofReal
    (hNt.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
    (hDt.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))) hD0
  have hfx := partialSnd_div_ofReal
    (hNt.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
    (hDt.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)) hD0
  have hconj : starRingEnd ℂ (N p / (D p : ℂ)) = starRingEnd ℂ (N p) / (D p : ℂ) := by
    simp only [map_div₀, Complex.conj_ofReal]
  have hnormSq : ((‖N p / (D p : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      N p * starRingEnd ℂ (N p) / (D p : ℂ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]; ring
  have hHc : (D p : ℂ) * ((waveOp D p : ℝ) : ℂ) -
      (((partialFst D p : ℝ) : ℂ) ^ 2 - ((partialSnd D p : ℝ) : ℂ) ^ 2) +
      N p * starRingEnd ℂ (N p) = 0 := by
    have hH' := hH; rw [← Complex.normSq_eq_norm_sq] at hH'
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hH'
    push_cast at hc; rwa [← Complex.mul_conj] at hc
  rw [kleinGordonOp_def, minkowskiGradSq_def, minkowskiGradSq_def, hft, hfx,
    waveOp_div_ofReal hN hD hD0, hconj, hnormSq]
  field_simp [Complex.ofReal_ne_zero.mpr hD0]
  linear_combination (N p * starRingEnd ℂ (N p) - 2 * (D p : ℂ) ^ 2) * N p * hHc

/-- **General $C^2$ quotient formula for `csgResidual`**: whenever `N` and `D` are `C²` at `p`,
`D p ≠ 0`, `‖N p / (D p : ℂ)‖ ≠ 1`, and the Hirota relation holds at `p`, `(D p : ℂ) ^ 4 *
(1 - ‖N p / (D p : ℂ)‖ ^ 2) * csgResidual (fun q ↦ N q / (D q : ℂ)) p` simplifies to a degree-4
polynomial in `(N, D)` and their spacetime derivatives. -/
theorem csgResidual_div_ofReal_eq {N : ℝ × ℝ → ℂ} {D : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : ContDiffAt ℝ 2 N p) (hD : ContDiffAt ℝ 2 D p) (hD0 : D p ≠ 0)
    (hnorm : ‖N p / (D p : ℂ)‖ ≠ 1)
    (hH : D p * waveOp D p - (partialFst D p ^ 2 - partialSnd D p ^ 2) + ‖N p‖ ^ 2 = 0) :
    (D p : ℂ) ^ 4 * (1 - ((‖N p / (D p : ℂ)‖ ^ 2 : ℝ) : ℂ)) *
        csgResidual (fun q ↦ N q / (D q : ℂ)) p =
      (D p : ℂ) *
        ((D p : ℂ) *
            ((D p : ℂ) * (waveOp N p + N p) -
              2 * (partialFst N p * ((partialFst D p : ℝ) : ℂ) -
                partialSnd N p * ((partialSnd D p : ℝ) : ℂ)) +
              N p * ((waveOp D p : ℝ) : ℂ)) +
          starRingEnd ℂ (N p) * (minkowskiGradSq N p - N p * waveOp N p)) := by
  let ψ : ℝ × ℝ → ℂ := fun q ↦ N q / (D q : ℂ)
  have hden_ne : (1 : ℂ) - ((‖ψ p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_sub_norm_sq_ne_zero_c hnorm
  have hmul : (1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) * csgResidual ψ p =
      (1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) * (kleinGordonOp ψ p - ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) +
        starRingEnd ℂ (ψ p) * minkowskiGradSq ψ p := by
    rw [csgResidual_def]; field_simp [hden_ne]
  rw [show (D p : ℂ) ^ 4 * (1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) * csgResidual ψ p =
      (D p : ℂ) * ((D p : ℂ) ^ 3 * ((1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) * csgResidual ψ p)) by ring,
    hmul, csgClearedResidual_div_ofReal_eq hN hD hD0 hH]

end HirotaAndQuotient

/-! ### 3. Cleared Complex Sine-Gordon Cancellation for `twoQBall` -/

section TwoQBallClearedPDE

private lemma grad_wave_alg (l₁ l₂ ω₁ ω₂ c₁ s₁ c₂ s₂ C E₁ E₂ : ℂ)
    (hc₁ : c₁ ^ 2 - s₁ ^ 2 - 1 = 0) (hc₂ : c₂ ^ 2 - s₂ ^ 2 - 1 = 0)
    (hw₁ : ω₁ ^ 2 + l₁ ^ 2 - 1 = 0) (hw₂ : ω₂ ^ 2 + l₂ ^ 2 - 1 = 0)
    (hcos : 2 * E₁ * E₂ * C - (E₁ ^ 2 + E₂ ^ 2) = 0) :
    (-(ω₁ - ω₂) * (l₁ * ω₁ * c₂ * E₁ - l₂ * ω₂ * c₁ * E₂)) ^ 2 -
        (Complex.I * (ω₁ - ω₂) * (l₁ * l₂) * (s₂ * E₁ - s₁ * E₂)) ^ 2 -
      Complex.I * (ω₁ - ω₂) * (l₁ * c₂ * E₁ - l₂ * c₁ * E₂) *
        (Complex.I * (ω₁ - ω₂) * (-l₁ * (ω₁ ^ 2 + l₂ ^ 2) * c₂ * E₁ -
          -l₂ * (ω₂ ^ 2 + l₁ ^ 2) * c₁ * E₂)) =
      2 * ((ω₁ - ω₂) ^ 2 * l₁ * l₂) * E₁ * E₂ *
        ((1 - ω₁ * ω₂) * c₁ * c₂ - l₁ * l₂ * (s₁ * s₂ + C)) := by
  have hi : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  linear_combination
    (-(ω₁ - ω₂) ^ 2 * (-(E₁ ^ 2 * c₂ ^ 2 * l₁ ^ 2 * l₂ ^ 2) - E₁ ^ 2 * c₂ ^ 2 * l₁ ^ 2 * ω₁ ^ 2 +
      E₁ ^ 2 * l₁ ^ 2 * l₂ ^ 2 * s₂ ^ 2 + E₁ * E₂ * c₁ * c₂ * l₁ ^ 3 * l₂ +
      E₁ * E₂ * c₁ * c₂ * l₁ * l₂ ^ 3 + E₁ * E₂ * c₁ * c₂ * l₁ * l₂ * ω₁ ^ 2 +
      E₁ * E₂ * c₁ * c₂ * l₁ * l₂ * ω₂ ^ 2 - 2 * E₁ * E₂ * l₁ ^ 2 * l₂ ^ 2 * s₁ * s₂ -
      E₂ ^ 2 * c₁ ^ 2 * l₁ ^ 2 * l₂ ^ 2 - E₂ ^ 2 * c₁ ^ 2 * l₂ ^ 2 * ω₂ ^ 2 +
      E₂ ^ 2 * l₁ ^ 2 * l₂ ^ 2 * s₁ ^ 2)) * hi +
      (-E₂ ^ 2 * l₁ ^ 2 * l₂ ^ 2 * (ω₁ - ω₂) ^ 2) * hc₁ +
      (-E₁ ^ 2 * l₁ ^ 2 * l₂ ^ 2 * (ω₁ - ω₂) ^ 2) * hc₂ +
      (E₁ * E₂ * c₁ * c₂ * l₁ * l₂ * (l₂ ^ 2 + ω₁ ^ 2 - 2 * ω₁ * ω₂ + 2 * ω₂ ^ 2 - 1)) * hw₁ +
      (-E₁ * E₂ * c₁ * c₂ * l₁ * l₂ * (l₁ ^ 2 + 2 * ω₁ * ω₂ - ω₂ ^ 2 - 1)) * hw₂ +
      ((ω₁ - ω₂) ^ 2 * l₁ ^ 2 * l₂ ^ 2) * hcos

private lemma twoQBallClearedNum_grad_wave_eq {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1)
    (p : ℝ × ℝ) :
    minkowskiGradSq (twoQBallClearedNum lam₁ lam₂) p -
        twoQBallClearedNum lam₁ lam₂ p * waveOp (twoQBallClearedNum lam₁ lam₂) p =
      2 * (((qBallFreq lam₁ - qBallFreq lam₂) ^ 2 * lam₁ * lam₂ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) *
        Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ)) *
        (twoQBallClearedDen lam₁ lam₂ p : ℂ) := by
  set ω₁ := qBallFreq lam₁; set ω₂ := qBallFreq lam₂
  set c₁ := Real.cosh (lam₁ * p.2); set s₁ := Real.sinh (lam₁ * p.2)
  set c₂ := Real.cosh (lam₂ * p.2); set s₂ := Real.sinh (lam₂ * p.2)
  set C := Real.cos (p.1 * (ω₁ - ω₂))
  set E₁ := Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))
  set E₂ := Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))
  have hcos : 2 * E₁ * E₂ * (C : ℂ) - (E₁ ^ 2 + E₂ ^ 2) = 0 := by
    linear_combination (E₁ * E₂) * two_cos_sub_eq_exp ω₁ ω₂ p.1 +
      E₁ ^ 2 * cexp_i_mul_cancel ω₂ p.1 + E₂ ^ 2 * cexp_i_mul_cancel ω₁ p.1
  have hc₁ : (c₁ : ℂ) ^ 2 - (s₁ : ℂ) ^ 2 - 1 = 0 := by
    exact_mod_cast (by linarith [Real.cosh_sq_sub_sinh_sq (lam₁ * p.2)] : c₁ ^ 2 - s₁ ^ 2 - 1 = 0)
  have hc₂ : (c₂ : ℂ) ^ 2 - (s₂ : ℂ) ^ 2 - 1 = 0 := by
    exact_mod_cast (by linarith [Real.cosh_sq_sub_sinh_sq (lam₂ * p.2)] : c₂ ^ 2 - s₂ ^ 2 - 1 = 0)
  have hw₁ : (ω₁ : ℂ) ^ 2 + (lam₁ : ℂ) ^ 2 - 1 = 0 := by
    exact_mod_cast (by linarith [qBallFreq_sq_abs h₁] : ω₁ ^ 2 + lam₁ ^ 2 - 1 = 0)
  have hw₂ : (ω₂ : ℂ) ^ 2 + (lam₂ : ℂ) ^ 2 - 1 = 0 := by
    exact_mod_cast (by linarith [qBallFreq_sq_abs h₂] : ω₂ ^ 2 + lam₂ ^ 2 - 1 = 0)
  rw [minkowskiGradSq_def, partialFst_twoQBallClearedNum, partialSnd_twoQBallClearedNum,
    twoQBallClearedNum_def, waveOp_twoQBallClearedNum, twoQBallClearedDen_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  exact grad_wave_alg lam₁ lam₂ ω₁ ω₂ c₁ s₁ c₂ s₂ C E₁ E₂ hc₁ hc₂ hw₁ hw₂ hcos

private lemma b2_spatial_real_coeff (l₁ l₂ ω₁ ω₂ c₁ s₁ c₂ s₂ : ℝ)
    (hw₁ : ω₁ ^ 2 = 1 - l₁ ^ 2) (hc₂ : c₂ ^ 2 - s₂ ^ 2 = 1) :
    ((1 - ω₁ * ω₂) * c₁ * c₂ - l₁ * l₂ * s₁ * s₂) * l₁ * (l₁ ^ 2 - l₂ ^ 2) * c₂ +
      2 * ((1 - ω₁ * ω₂) * (l₁ * s₁ * c₂ + l₂ * c₁ * s₂) -
          l₁ * l₂ * (l₁ * c₁ * s₂ + l₂ * s₁ * c₂)) * l₁ * l₂ * s₂ -
      l₁ * c₂ * ((1 - ω₁ * ω₂) * ((l₁ ^ 2 + l₂ ^ 2) * c₁ * c₂ + 2 * l₁ * l₂ * s₁ * s₂) -
          l₁ * l₂ * ((l₁ ^ 2 + l₂ ^ 2) * s₁ * s₂ + 2 * l₁ * l₂ * c₁ * c₂)) =
      -2 * l₁ * l₂ ^ 2 * (ω₁ - ω₂) * ω₁ * c₁ := by
  linear_combination (2 * c₁ * l₁ * l₂ ^ 2 * (l₁ ^ 2 + ω₁ * ω₂ - 1)) *
      (by linarith : c₂ ^ 2 - s₂ ^ 2 - 1 = 0) +
    (2 * c₁ * l₁ * l₂ ^ 2) * (by linarith : ω₁ ^ 2 + l₁ ^ 2 - 1 = 0)

private lemma b2_bilinear_alg (l₁ l₂ ω₁ ω₂ c₁ s₁ c₂ s₂ C S E₁ E₂ D₀ Dx Dxx : ℂ)
    (hw₁ : ω₁ ^ 2 + l₁ ^ 2 - 1 = 0) (hw₂ : ω₂ ^ 2 + l₂ ^ 2 - 1 = 0)
    (hE₂ : (C - Complex.I * S) * E₁ - E₂ = 0) (hE₁ : (C + Complex.I * S) * E₂ - E₁ = 0)
    (h1c : D₀ * l₁ * (l₁ ^ 2 - l₂ ^ 2) * c₂ + 2 * Dx * l₁ * l₂ * s₂ -
      l₁ * c₂ * Dxx + 2 * l₁ * l₂ ^ 2 * (ω₁ - ω₂) * ω₁ * c₁ = 0)
    (h2c : D₀ * l₂ * (l₁ ^ 2 - l₂ ^ 2) * c₁ - 2 * Dx * l₁ * l₂ * s₁ +
      l₂ * c₁ * Dxx + 2 * l₁ ^ 2 * l₂ * (ω₁ - ω₂) * ω₂ * c₂ = 0) :
    let Nv := Complex.I * (ω₁ - ω₂) * (l₁ * c₂ * E₁ - l₂ * c₁ * E₂);
    let Nt := -(ω₁ - ω₂) * (l₁ * ω₁ * c₂ * E₁ - l₂ * ω₂ * c₁ * E₂);
    let Nx := Complex.I * (ω₁ - ω₂) * (l₁ * l₂) * (s₂ * E₁ - s₁ * E₂);
    let boxN := Complex.I * (ω₁ - ω₂) *
      (-l₁ * (ω₁ ^ 2 + l₂ ^ 2) * c₂ * E₁ - -l₂ * (ω₂ ^ 2 + l₁ ^ 2) * c₁ * E₂);
    (D₀ - l₁ * l₂ * C) * (boxN + Nv) - 2 * (Nt * (l₁ * l₂ * (ω₁ - ω₂) * S) - Nx * Dx) +
      Nv * (l₁ * l₂ * (ω₁ - ω₂) ^ 2 * C - Dxx) =
      -2 * Complex.I * (ω₁ - ω₂) ^ 3 * l₁ * l₂ * (l₂ * c₁ * E₁ - l₁ * c₂ * E₂) := by
  have hi : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  linear_combination
    (2 * S * l₁ * l₂ * (ω₁ - ω₂) ^ 2 * (E₁ * c₂ * l₁ * ω₁ - E₂ * c₁ * l₂ * ω₂)) * hi +
      (-D₀ * Complex.I * (ω₁ - ω₂) * l₁ * c₂ * E₁ -
        C * E₂ * c₁ * Complex.I * l₁ * l₂ ^ 2 * (ω₁ - ω₂)) * hw₁ +
      (D₀ * Complex.I * (ω₁ - ω₂) * l₂ * c₁ * E₂ +
        C * E₁ * c₂ * Complex.I * l₁ ^ 2 * l₂ * (ω₁ - ω₂)) * hw₂ +
      (2 * Complex.I * l₁ ^ 2 * l₂ * (ω₁ - ω₂) ^ 2 * ω₁ * c₂) * hE₂ +
      (2 * Complex.I * l₁ * l₂ ^ 2 * (ω₁ - ω₂) ^ 2 * ω₂ * c₁) * hE₁ +
      (Complex.I * (ω₁ - ω₂) * E₁) * h1c + (Complex.I * (ω₁ - ω₂) * E₂) * h2c

private lemma sub_I_sin_mul_cexp (ω₁ ω₂ t : ℝ) :
    ((Real.cos (t * (ω₁ - ω₂)) : ℂ) - Complex.I * (Real.sin (t * (ω₁ - ω₂)) : ℂ)) *
        Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) := by
  rw [show (Real.cos (t * (ω₁ - ω₂)) : ℂ) - Complex.I * (Real.sin (t * (ω₁ - ω₂)) : ℂ) =
      Complex.exp (-((t * (ω₁ - ω₂) : ℝ) : ℂ) * Complex.I) by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]; ring, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma add_I_sin_mul_cexp (ω₁ ω₂ t : ℝ) :
    ((Real.cos (t * (ω₁ - ω₂)) : ℂ) + Complex.I * (Real.sin (t * (ω₁ - ω₂)) : ℂ)) *
        Complex.exp (Complex.I * (ω₂ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ω₁ : ℂ) * (t : ℂ)) := by
  rw [show (Real.cos (t * (ω₁ - ω₂)) : ℂ) + Complex.I * (Real.sin (t * (ω₁ - ω₂)) : ℂ) =
      Complex.exp (((t * (ω₁ - ω₂) : ℝ) : ℂ) * Complex.I) by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma twoQBallClearedNum_den_bilinear_eq {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1)
    (h₂ : |lam₂| ≤ 1) (p : ℝ × ℝ) :
    let ω₁ := qBallFreq lam₁; let ω₂ := qBallFreq lam₂
    let N := twoQBallClearedNum lam₁ lam₂; let D := twoQBallClearedDen lam₁ lam₂
    (D p : ℂ) * (waveOp N p + N p) -
        2 * (partialFst N p * ((partialFst D p : ℝ) : ℂ) -
          partialSnd N p * ((partialSnd D p : ℝ) : ℂ)) +
        N p * ((waveOp D p : ℝ) : ℂ) =
      -2 * Complex.I * (((ω₁ - ω₂) ^ 3 * lam₁ * lam₂ : ℝ) : ℂ) *
        (((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ)) -
          ((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))) := by
  dsimp only
  set ω₁ := qBallFreq lam₁; set ω₂ := qBallFreq lam₂
  set c₁ := Real.cosh (lam₁ * p.2); set s₁ := Real.sinh (lam₁ * p.2)
  set c₂ := Real.cosh (lam₂ * p.2); set s₂ := Real.sinh (lam₂ * p.2)
  set C := Real.cos (p.1 * (ω₁ - ω₂)); set S := Real.sin (p.1 * (ω₁ - ω₂))
  set E₁ := Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))
  set E₂ := Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))
  set D₀ : ℝ := (1 - ω₁ * ω₂) * c₁ * c₂ - lam₁ * lam₂ * s₁ * s₂
  set Dx : ℝ := (1 - ω₁ * ω₂) * (lam₁ * s₁ * c₂ + lam₂ * c₁ * s₂) -
    lam₁ * lam₂ * (lam₁ * c₁ * s₂ + lam₂ * s₁ * c₂)
  set Dxx : ℝ := (1 - ω₁ * ω₂) * ((lam₁ ^ 2 + lam₂ ^ 2) * c₁ * c₂ + 2 * lam₁ * lam₂ * s₁ * s₂) -
    lam₁ * lam₂ * ((lam₁ ^ 2 + lam₂ ^ 2) * s₁ * s₂ + 2 * lam₁ * lam₂ * c₁ * c₂)
  have hw₁c : (ω₁ : ℂ) ^ 2 + (lam₁ : ℂ) ^ 2 - 1 = 0 := by
    exact_mod_cast (by linarith [qBallFreq_sq_abs h₁] : ω₁ ^ 2 + lam₁ ^ 2 - 1 = 0)
  have hw₂c : (ω₂ : ℂ) ^ 2 + (lam₂ : ℂ) ^ 2 - 1 = 0 := by
    exact_mod_cast (by linarith [qBallFreq_sq_abs h₂] : ω₂ ^ 2 + lam₂ ^ 2 - 1 = 0)
  have h1c : (D₀ : ℂ) * (lam₁ : ℂ) * ((lam₁ : ℂ) ^ 2 - (lam₂ : ℂ) ^ 2) * (c₂ : ℂ) +
      2 * (Dx : ℂ) * (lam₁ : ℂ) * (lam₂ : ℂ) * (s₂ : ℂ) - (lam₁ : ℂ) * (c₂ : ℂ) * (Dxx : ℂ) +
      2 * (lam₁ : ℂ) * (lam₂ : ℂ) ^ 2 * ((ω₁ : ℂ) - (ω₂ : ℂ)) * (ω₁ : ℂ) * (c₁ : ℂ) = 0 := by
    exact_mod_cast (by
      have := b2_spatial_real_coeff lam₁ lam₂ ω₁ ω₂ c₁ s₁ c₂ s₂
        (qBallFreq_sq_abs h₁) (Real.cosh_sq_sub_sinh_sq _); dsimp only [D₀, Dx, Dxx]; linarith)
  have h2c : (D₀ : ℂ) * (lam₂ : ℂ) * ((lam₁ : ℂ) ^ 2 - (lam₂ : ℂ) ^ 2) * (c₁ : ℂ) -
      2 * (Dx : ℂ) * (lam₁ : ℂ) * (lam₂ : ℂ) * (s₁ : ℂ) + (lam₂ : ℂ) * (c₁ : ℂ) * (Dxx : ℂ) +
      2 * (lam₁ : ℂ) ^ 2 * (lam₂ : ℂ) * ((ω₁ : ℂ) - (ω₂ : ℂ)) * (ω₂ : ℂ) * (c₂ : ℂ) = 0 := by
    exact_mod_cast (by
      have := b2_spatial_real_coeff lam₂ lam₁ ω₂ ω₁ c₂ s₂ c₁ s₁
        (qBallFreq_sq_abs h₂) (Real.cosh_sq_sub_sinh_sq _); dsimp only [D₀, Dx, Dxx]; linarith)
  have hD : (twoQBallClearedDen lam₁ lam₂ p : ℂ) =
      (D₀ : ℂ) - (lam₁ : ℂ) * (lam₂ : ℂ) * (C : ℂ) := by
    rw [twoQBallClearedDen_def]; dsimp only [D₀, ω₁, ω₂, c₁, s₁, c₂, s₂, C]; push_cast; ring
  have hDt : ((partialFst (twoQBallClearedDen lam₁ lam₂) p : ℝ) : ℂ) =
      (lam₁ : ℂ) * (lam₂ : ℂ) * ((ω₁ : ℂ) - (ω₂ : ℂ)) * (S : ℂ) := by
    rw [partialFst_twoQBallClearedDen]; dsimp only [ω₁, ω₂, S]; push_cast; ring
  have hDx : ((partialSnd (twoQBallClearedDen lam₁ lam₂) p : ℝ) : ℂ) = (Dx : ℂ) := by
    rw [partialSnd_twoQBallClearedDen]
  have hDxx : ((waveOp (twoQBallClearedDen lam₁ lam₂) p : ℝ) : ℂ) =
      (lam₁ : ℂ) * (lam₂ : ℂ) * ((ω₁ : ℂ) - (ω₂ : ℂ)) ^ 2 * (C : ℂ) - (Dxx : ℂ) := by
    rw [waveOp_twoQBallClearedDen]; dsimp only [Dxx, ω₁, ω₂, c₁, s₁, c₂, s₂, C]; push_cast; ring
  rw [hD, hDt, hDx, hDxx, twoQBallClearedNum_def, partialFst_twoQBallClearedNum,
    partialSnd_twoQBallClearedNum, waveOp_twoQBallClearedNum]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg]
  refine (b2_bilinear_alg lam₁ lam₂ ω₁ ω₂ c₁ s₁ c₂ s₂ C S E₁ E₂ D₀ Dx Dxx hw₁c hw₂c
    (sub_eq_zero.mpr (sub_I_sin_mul_cexp ω₁ ω₂ p.1))
    (sub_eq_zero.mpr (add_I_sin_mul_cexp ω₁ ω₂ p.1)) h1c h2c).trans ?_
  ring

private lemma twoQBallCleared_cubic_eq {lam₁ lam₂ : ℝ} (h₁ : |lam₁| ≤ 1) (h₂ : |lam₂| ≤ 1)
    (p : ℝ × ℝ) :
    let N := twoQBallClearedNum lam₁ lam₂; let D := twoQBallClearedDen lam₁ lam₂
    (D p : ℂ) *
        ((D p : ℂ) * (waveOp N p + N p) -
          2 * (partialFst N p * ((partialFst D p : ℝ) : ℂ) -
            partialSnd N p * ((partialSnd D p : ℝ) : ℂ)) +
          N p * ((waveOp D p : ℝ) : ℂ)) +
      starRingEnd ℂ (N p) * (minkowskiGradSq N p - N p * waveOp N p) = 0 := by
  dsimp only
  set ω₁ := qBallFreq lam₁; set ω₂ := qBallFreq lam₂
  set E₁ := Complex.exp (Complex.I * (ω₁ : ℂ) * (p.1 : ℂ))
  set E₂ := Complex.exp (Complex.I * (ω₂ : ℂ) * (p.1 : ℂ))
  have hNcE : starRingEnd ℂ (twoQBallClearedNum lam₁ lam₂ p) * (E₁ * E₂) -
      Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) *
        (((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) * E₁ -
          ((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) * E₂) = 0 := by
    rw [conj_twoQBallClearedNum]
    linear_combination
      (-Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) * ((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) * E₂) *
        cexp_i_mul_cancel ω₁ p.1 +
      (Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) * ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) * E₁) *
        cexp_i_mul_cancel ω₂ p.1
  rw [twoQBallClearedNum_den_bilinear_eq h₁ h₂ p, twoQBallClearedNum_grad_wave_eq h₁ h₂ p]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] at hNcE ⊢
  linear_combination (2 * ((ω₁ : ℂ) - (ω₂ : ℂ)) ^ 2 * (lam₁ : ℂ) * (lam₂ : ℂ) *
    (twoQBallClearedDen lam₁ lam₂ p : ℂ)) * hNcE

/-- **Global cleared-denominator complex sine-Gordon identity** for `twoQBall lam₁ lam₂`, valid for
all `|lam₁| < 1`, `|lam₂| < 1`, `lam₁ ≠ lam₂`, and all `p : ℝ × ℝ` (including points where
`‖twoQBall‖ = 1`). -/
theorem csgClearedResidual_twoQBall {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) (p : ℝ × ℝ) :
    (1 - ((‖twoQBall lam₁ lam₂ p‖ ^ 2 : ℝ) : ℂ)) *
        (kleinGordonOp (twoQBall lam₁ lam₂) p -
          twoQBall lam₁ lam₂ p * ((‖twoQBall lam₁ lam₂ p‖ ^ 2 : ℝ) : ℂ)) +
      starRingEnd ℂ (twoQBall lam₁ lam₂ p) * minkowskiGradSq (twoQBall lam₁ lam₂) p = 0 := by
  have hDpos := twoQBallClearedDen_pos h₁ h₂ hne p
  have hDc3 : (twoQBallClearedDen lam₁ lam₂ p : ℂ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hDpos.ne')
  have hdiv := csgClearedResidual_div_ofReal_eq
    ((contDiff_twoQBallClearedNum lam₁ lam₂).of_le le_top).contDiffAt
    ((contDiff_twoQBallClearedDen lam₁ lam₂).of_le le_top).contDiffAt
    hDpos.ne' (twoQBallClearedDen_hirota_eq h₁.le h₂.le p)
  have hcub := twoQBallCleared_cubic_eq h₁.le h₂.le p
  dsimp only at hdiv hcub; rw [hcub] at hdiv; rw [funext (twoQBall_eq_cleared lam₁ lam₂)]
  exact (mul_eq_zero.mp hdiv).resolve_left hDc3

end TwoQBallClearedPDE

/-! ### 4. Quotient $\mathbb{C}\mathrm{sG}$ PDE and Rectangular Action Stationarity -/

section TwoQBallQuotientPDE

/-- Strict global unit-disc bound `‖twoQBall lam₁ lam₂ p‖ < 1` for `|lam₁| < 1`, `|lam₂| < 1`,
`lam₁ ≠ lam₂`, whenever `lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂`. -/
theorem norm_twoQBall_lt_one {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) (hsub : lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂) (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ p‖ < 1 :=
  (norm_twoQBall_lt_one_iff h₁ h₂ hne).mpr hsub p

/-- **Pointwise complex sine-Gordon PDE** for `twoQBall lam₁ lam₂` at every spacetime point `p`
where `‖twoQBall lam₁ lam₂ p‖ ≠ 1` (assuming `|lam₁| < 1`, `|lam₂| < 1`, `lam₁ ≠ lam₂`). -/
theorem csgResidual_twoQBall_of_norm_ne_one {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) {p : ℝ × ℝ} (hnorm : ‖twoQBall lam₁ lam₂ p‖ ≠ 1) :
    csgResidual (twoQBall lam₁ lam₂) p = 0 := by
  have hden_ne := one_sub_norm_sq_ne_zero_c hnorm
  have hmul : (1 - ((‖twoQBall lam₁ lam₂ p‖ ^ 2 : ℝ) : ℂ)) *
      csgResidual (twoQBall lam₁ lam₂) p = 0 := by
    rw [csgResidual_def]; field_simp [hden_ne]
    linear_combination csgClearedResidual_twoQBall h₁ h₂ hne p
  exact (mul_eq_zero.mp hmul).resolve_left hden_ne

/-- **Global complex sine-Gordon PDE** for `twoQBall lam₁ lam₂`: for `|lam₁| < 1`, `|lam₂| < 1`,
`lam₁ ≠ lam₂`, and `lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂`,
`csgResidual (twoQBall lam₁ lam₂) p = 0` at every spacetime point `p : ℝ × ℝ`. -/
theorem csgResidual_twoQBall {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) (hsub : lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂) (p : ℝ × ℝ) :
    csgResidual (twoQBall lam₁ lam₂) p = 0 :=
  csgResidual_twoQBall_of_norm_ne_one h₁ h₂ hne (norm_twoQBall_lt_one h₁ h₂ hne hsub p).ne

/-- **Euler-Lagrange stationarity of the complex sine-Gordon action** at `twoQBall lam₁ lam₂` on
every rectangle `[t₁, t₂] × [x₁, x₂]` whenever `|lam₁| < 1`, `|lam₂| < 1`, `lam₁ ≠ lam₂`, and
`lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂`. -/
theorem isStationaryRect_csgLagrangian_twoQBall {lam₁ lam₂ : ℝ} (h₁ : |lam₁| < 1) (h₂ : |lam₂| < 1)
    (hne : lam₁ ≠ lam₂) (hsub : lam₁ ^ 2 + lam₂ ^ 2 < 1 ∨ lam₁ = -lam₂)
    {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ < t₂) (hx : x₁ < x₂) :
    IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall lam₁ lam₂) := by
  rw [isStationaryRect_csgLagrangian_iff ht hx isOpen_univ (Set.subset_univ _)
    ((contDiff_twoQBall h₁ h₂ hne).of_le le_top).contDiffOn
    (fun p _ ↦ norm_twoQBall_lt_one h₁ h₂ hne hsub p)]
  exact fun p _ ↦ csgResidual_twoQBall h₁ h₂ hne hsub p

end TwoQBallQuotientPDE

/-! ### 5. Benchmark Two-$Q$-Ball Parameter Instantiations -/

section Benchmarks

private theorem twoQBall_benchmark_package {lam₁ lam₂ : ℝ}
    (h₁ : |lam₁| < 1 := by norm_num) (h₂ : |lam₂| < 1 := by norm_num)
    (hne : lam₁ ≠ lam₂ := by norm_num) (hneg : lam₁ ≠ -lam₂ := by norm_num)
    (hsum : lam₁ ^ 2 + lam₂ ^ 2 < 1 := by norm_num) :
    (lam₁ ≠ lam₂ ∧ lam₁ ≠ -lam₂ ∧ lam₁ ^ 2 + lam₂ ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall lam₁ lam₂) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall lam₁ lam₂)) :=
  ⟨⟨hne, hneg, hsum⟩, fun p ↦ csgResidual_twoQBall h₁ h₂ hne (Or.inl hsum) p,
    fun ht hx ↦ isStationaryRect_csgLagrangian_twoQBall h₁ h₂ hne (Or.inl hsum) ht hx⟩

/-- $\mathbb{C}\mathrm{sG}$ benchmark for the $\phi^3$ modulation comparison at `(0.3, -0.05)`. -/
theorem twoQBall_phi3_mod_benchmark :
    ((0.3 : ℝ) ≠ -0.05 ∧ (0.3 : ℝ) ≠ -(-0.05 : ℝ) ∧ (0.3 : ℝ) ^ 2 + (-0.05 : ℝ) ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall 0.3 (-0.05)) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall 0.3 (-0.05))) :=
  twoQBall_benchmark_package

/-- $\mathbb{C}\mathrm{sG}$ benchmark for the $\phi^4$ modulation comparison at `(0.15, -0.05)`. -/
theorem twoQBall_doubleWellPhi4_mod_benchmark :
    ((0.15 : ℝ) ≠ -0.05 ∧ (0.15 : ℝ) ≠ -(-0.05 : ℝ) ∧ (0.15 : ℝ) ^ 2 + (-0.05 : ℝ) ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall 0.15 (-0.05)) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall 0.15 (-0.05))) :=
  twoQBall_benchmark_package

/-- $\mathbb{C}\mathrm{sG}$ benchmark for the $\phi^3$ density left panel at `(0.3, -0.1)`. -/
theorem twoQBall_phi3_wave_left_benchmark :
    ((0.3 : ℝ) ≠ -0.1 ∧ (0.3 : ℝ) ≠ -(-0.1 : ℝ) ∧ (0.3 : ℝ) ^ 2 + (-0.1 : ℝ) ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall 0.3 (-0.1)) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall 0.3 (-0.1))) :=
  twoQBall_benchmark_package

/-- $\mathbb{C}\mathrm{sG}$ benchmark for the $\phi^3$ density right panel at `(0.25, -0.15)`. -/
theorem twoQBall_phi3_wave_right_benchmark :
    ((0.25 : ℝ) ≠ -0.15 ∧ (0.25 : ℝ) ≠ -(-0.15 : ℝ) ∧ (0.25 : ℝ) ^ 2 + (-0.15 : ℝ) ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall 0.25 (-0.15)) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall 0.25 (-0.15))) :=
  twoQBall_benchmark_package

/-- $\mathbb{C}\mathrm{sG}$ benchmark for the $\phi^4$ density left panel at `(0.05, -0.15)`. -/
theorem twoQBall_doubleWellPhi4_wave_left_benchmark :
    ((0.05 : ℝ) ≠ -0.15 ∧ (0.05 : ℝ) ≠ -(-0.15 : ℝ) ∧ (0.05 : ℝ) ^ 2 + (-0.15 : ℝ) ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall 0.05 (-0.15)) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall 0.05 (-0.15))) :=
  twoQBall_benchmark_package

/-- $\mathbb{C}\mathrm{sG}$ benchmark for the $\phi^4$ density right panel at `(0.1, -0.15)`. -/
theorem twoQBall_doubleWellPhi4_wave_right_benchmark :
    ((0.1 : ℝ) ≠ -0.15 ∧ (0.1 : ℝ) ≠ -(-0.15 : ℝ) ∧ (0.1 : ℝ) ^ 2 + (-0.15 : ℝ) ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall 0.1 (-0.15)) p = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, t₁ < t₂ → x₁ < x₂ →
        IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ (twoQBall 0.1 (-0.15))) :=
  twoQBall_benchmark_package

end Benchmarks

end Papers.arxiv_2410_24109
