module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02755.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Curvature Compatibility, Symmetries, Dirac Solitons, and Linear Pencil Reduction

This module establishes the foundational integrable-systems and symmetry properties of the
massive Thirring model (MTM) in laboratory coordinates:

1. **Zero-curvature compatibility**: entrywise flatness `L_t - M_x + L * M - M * L = 0` for
   every `\lambda \neq 0` along any classical MTM solution `(u, v)`.
2. **Continuous symmetries**: invariance of `IsMTMSolution` under relativistic Lorentz boosts
   `c \in (-1, 1)` and spacetime translations plus global phase rotations `(x_0, t_0, \theta_0)`.
3. **Standing-wave reduction and spatial invariants**: equivalence of `IsMTMSolution` for
   time-harmonic fields with `IsStandingWaveODE`, and conservation of the spatial Hamiltonian
   `H(U, V)` and spatial momentum `F(U, V)`.
4. **Dirac gap soliton**: nonvanishing of the complex hyperbolic secant denominators for
   `\gamma \in (0, \pi)`, conjugation relation between components, verification of the standing
   ODE and MTM PDE, and vanishing of the spatial Hamiltonian.
5. **Linear eigenvalue pencil reduction**: exact equivalence between the spatial Lax spectral
   problem and the `8 \times 8` companion block operator (and its Floquet-Bloch counterpart
   when `|V|^2 = |U|^2`) for `\lambda \neq 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_02755

open Complex

/-! ### Helper Calculus Lemmas -/

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') x := by
  simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_normSq_coe {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (Complex.normSq (f s) : ℂ))
      (f' * starRingEnd ℂ (f x) + f x * starRingEnd ℂ f') x := by
  have hmul : HasDerivAt (fun s ↦ f s * starRingEnd ℂ (f s))
      (f' * starRingEnd ℂ (f x) + f x * starRingEnd ℂ f') x :=
    hf.mul (hasDerivAt_conj hf)
  simpa only [Complex.mul_conj] using hmul

private lemma hasDerivAt_exp_neg_I_mul {omega : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * (omega : ℂ) * (s : ℂ)))
      (-I * (omega : ℂ) * Complex.exp (-I * (omega : ℂ) * (t : ℂ))) t := by
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ ↦ -I * (omega : ℂ) * (s : ℂ)) (-I * (omega : ℂ)) t := by
    simpa using hofReal.const_mul (-I * (omega : ℂ))
  simpa [mul_comm] using hlin.cexp

private lemma normSq_exp_I_mul (theta : ℝ) :
    Complex.normSq (Complex.exp (I * (theta : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm I (theta : ℂ), Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma normSq_exp_neg_I_mul (omega t : ℝ) :
    Complex.normSq (Complex.exp (-I * (omega : ℂ) * (t : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq,
    show -I * (omega : ℂ) * (t : ℂ) = (((-omega * t : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

/-! ### 1. Zero-Curvature Compatibility -/

/-- Zero-curvature compatibility of the MTM Lax pair `(L, M)`: along any solution `(u, v)` of
`IsMTMSolution`, the flatness condition `L_t - M_x + L * M - M * L = 0` holds entrywise for
every spectral parameter `\lambda \neq 0`. -/
theorem zeroCurvature_compatibility {u v : ℝ → ℝ → ℂ} (hsol : IsMTMSolution u v)
    {lam : ℂ} (hlam : lam ≠ 0) (x t : ℝ) :
    ∀ i j : Fin 2,
      deriv (fun t' ↦ laxMatrixL (u x t') (v x t') lam i j) t -
        deriv (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam i j) x +
        (laxMatrixL (u x t) (v x t) lam * laxMatrixM (u x t) (v x t) lam -
          laxMatrixM (u x t) (v x t) lam * laxMatrixL (u x t) (v x t) lam) i j = 0 := by
  obtain ⟨hux, hut, hvx, hvt, heqU, heqV⟩ := (isMTMSolution_def u v).mp hsol x t
  set ux := deriv (fun x' ↦ u x' t) x
  set ut := deriv (fun t' ↦ u x t') t
  set vx := deriv (fun x' ↦ v x' t) x
  set vt := deriv (fun t' ↦ v x t') t
  have hut_val : ut = -ux + I * v x t + I * (Complex.normSq (v x t) : ℂ) * u x t := by
    calc ut = ut + I * (I * (ut + ux) + v x t + (Complex.normSq (v x t) : ℂ) * u x t) := by
          rw [heqU, mul_zero, add_zero]
      _ = -ux + I * v x t + I * (Complex.normSq (v x t) : ℂ) * u x t := by
          ring_nf
          rw [Complex.I_sq]
          ring
  have hvt_val : vt = vx + I * u x t + I * (Complex.normSq (u x t) : ℂ) * v x t := by
    calc vt = vt + I * (I * (vt - vx) + u x t + (Complex.normSq (u x t) : ℂ) * v x t) := by
          rw [heqV, mul_zero, add_zero]
      _ = vx + I * u x t + I * (Complex.normSq (u x t) : ℂ) * v x t := by
          ring_nf
          rw [Complex.I_sq]
          ring
  have huxd : HasDerivAt (fun x' ↦ u x' t) ux x := hux.hasDerivAt
  have hutd : HasDerivAt (fun t' ↦ u x t') ut t := hut.hasDerivAt
  have hvxd : HasDerivAt (fun x' ↦ v x' t) vx x := hvx.hasDerivAt
  have hvtd : HasDerivAt (fun t' ↦ v x t') vt t := hvt.hasDerivAt
  have hLt00d : HasDerivAt (fun t' ↦ laxMatrixL (u x t') (v x t') lam 0 0)
      ((I / 4) * ((ut * starRingEnd ℂ (u x t) + u x t * starRingEnd ℂ ut) -
        (vt * starRingEnd ℂ (v x t) + v x t * starRingEnd ℂ vt))) t := by
    simp only [laxMatrixL_00]
    exact ((hasDerivAt_normSq_coe hutd).sub (hasDerivAt_normSq_coe hvtd)).const_mul
      (I / 4) |>.const_add _
  have hMx00d : HasDerivAt (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 0 0)
      (-(I / 4) * ((ux * starRingEnd ℂ (u x t) + u x t * starRingEnd ℂ ux) +
        (vx * starRingEnd ℂ (v x t) + v x t * starRingEnd ℂ vx))) x := by
    simp only [laxMatrixM_00]
    have hsub := ((hasDerivAt_normSq_coe huxd).add (hasDerivAt_normSq_coe hvxd)).const_mul
      (I / 4) |>.const_sub ((I / 4) * (lam ^ 2 + 1 / lam ^ 2))
    simpa [neg_mul] using hsub
  have hLt00 : deriv (fun t' ↦ laxMatrixL (u x t') (v x t') lam 0 0) t = _ := hLt00d.deriv
  have hMx00 : deriv (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 0 0) x = _ := hMx00d.deriv
  have hLt01 : deriv (fun t' ↦ laxMatrixL (u x t') (v x t') lam 0 1) t =
      -(I * lam / 2) * starRingEnd ℂ vt + (I / (2 * lam)) * starRingEnd ℂ ut := by
    simp only [laxMatrixL_01]
    exact (((hasDerivAt_conj hvtd).const_mul (-(I * lam / 2))).add
      ((hasDerivAt_conj hutd).const_mul (I / (2 * lam)))).deriv
  have hMx01 : deriv (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 0 1) x =
      -(I * lam / 2) * starRingEnd ℂ vx - (I / (2 * lam)) * starRingEnd ℂ ux := by
    simp only [laxMatrixM_01]
    exact (((hasDerivAt_conj hvxd).const_mul (-(I * lam / 2))).sub
      ((hasDerivAt_conj huxd).const_mul (I / (2 * lam)))).deriv
  have hLt10 : deriv (fun t' ↦ laxMatrixL (u x t') (v x t') lam 1 0) t =
      -(I * lam / 2) * vt + (I / (2 * lam)) * ut := by
    simp only [laxMatrixL_10]
    exact ((hvtd.const_mul (-(I * lam / 2))).add (hutd.const_mul (I / (2 * lam)))).deriv
  have hMx10 : deriv (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 1 0) x =
      -(I * lam / 2) * vx - (I / (2 * lam)) * ux := by
    simp only [laxMatrixM_10]
    exact ((hvxd.const_mul (-(I * lam / 2))).sub (huxd.const_mul (I / (2 * lam)))).deriv
  have hLt11 : deriv (fun t' ↦ laxMatrixL (u x t') (v x t') lam 1 1) t =
      -deriv (fun t' ↦ laxMatrixL (u x t') (v x t') lam 0 0) t := by
    have h11d : HasDerivAt (fun t' ↦ laxMatrixL (u x t') (v x t') lam 1 1)
        (-((I / 4) * ((ut * starRingEnd ℂ (u x t) + u x t * starRingEnd ℂ ut) -
          (vt * starRingEnd ℂ (v x t) + v x t * starRingEnd ℂ vt)))) t := by
      convert hLt00d.neg using 1
      ext t'
      simp only [Pi.neg_apply, laxMatrixL_11, laxMatrixL_00]
      ring
    rw [h11d.deriv, hLt00]
  have hMx11 : deriv (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 1 1) x =
      -deriv (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 0 0) x := by
    have h11d : HasDerivAt (fun x' ↦ laxMatrixM (u x' t) (v x' t) lam 1 1)
        (-(-(I / 4) * ((ux * starRingEnd ℂ (u x t) + u x t * starRingEnd ℂ ux) +
          (vx * starRingEnd ℂ (v x t) + v x t * starRingEnd ℂ vx)))) x := by
      convert hMx00d.neg using 1
      ext x'
      simp only [Pi.neg_apply, laxMatrixM_11, laxMatrixM_00]
      ring
    rw [h11d.deriv, hMx00]
  have hnu : (Complex.normSq (u x t) : ℂ) = u x t * starRingEnd ℂ (u x t) :=
    (Complex.mul_conj (u x t)).symm
  have hnv : (Complex.normSq (v x t) : ℂ) = v x t * starRingEnd ℂ (v x t) :=
    (Complex.mul_conj (v x t)).symm
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hLt00, hMx00, hut_val, hvt_val]
    simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_10,
      laxMatrixM_00, laxMatrixM_01, laxMatrixM_10,
      map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    field_simp [hlam]; rw [hnu, hnv]; ring
  · rw [hLt01, hMx01, hut_val, hvt_val]
    simp only [laxMatrixL_00, laxMatrixL_01, laxMatrixL_11,
      laxMatrixM_00, laxMatrixM_01, laxMatrixM_11,
      map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    field_simp [hlam]; rw [hnu, hnv]; ring
  · rw [hLt10, hMx10, hut_val, hvt_val]
    simp only [laxMatrixL_00, laxMatrixL_10, laxMatrixL_11,
      laxMatrixM_00, laxMatrixM_10, laxMatrixM_11]
    field_simp [hlam]; rw [hnu, hnv]; ring
  · rw [hLt11, hMx11, hLt00, hMx00, hut_val, hvt_val]
    simp only [laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
      laxMatrixM_01, laxMatrixM_10, laxMatrixM_11,
      map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    field_simp [hlam]; rw [hnu, hnv]; ring

/-! ### 2. Lorentz Boost, Translation, and Phase Rotation Symmetries -/

private lemma hasDerivAt_lorentz_line {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x0 t0 vx vt s : ℝ) :
    HasDerivAt (fun r ↦ f (x0 + vx * r) (t0 + vt * r))
      (vx * deriv (fun X ↦ f X (t0 + vt * s)) (x0 + vx * s) +
        vt * deriv (fun T ↦ f (x0 + vx * s) T) (t0 + vt * s)) s := by
  set X0 := x0 + vx * s
  set T0 := t0 + vt * s
  have hF : DifferentiableAt ℝ (Function.uncurry f) (X0, T0) :=
    (hf.differentiable (by simp)).differentiableAt
  have hX : HasDerivAt (fun X ↦ f X T0) (fderiv ℝ (Function.uncurry f) (X0, T0) (1, 0)) X0 := by
    have hp : HasDerivAt (fun X : ℝ ↦ (X, T0)) (1, 0) X0 :=
      (hasDerivAt_id X0).prodMk (hasDerivAt_const X0 T0)
    exact hF.hasFDerivAt.comp_hasDerivAt X0 hp
  have hT : HasDerivAt (fun T ↦ f X0 T) (fderiv ℝ (Function.uncurry f) (X0, T0) (0, 1)) T0 := by
    have hp : HasDerivAt (fun T : ℝ ↦ (X0, T)) (0, 1) T0 :=
      (hasDerivAt_const T0 X0).prodMk (hasDerivAt_id T0)
    exact hF.hasFDerivAt.comp_hasDerivAt T0 hp
  have hpath : HasDerivAt (fun r : ℝ ↦ (x0 + vx * r, t0 + vt * r)) (vx, vt) s := by
    have hx' : HasDerivAt (fun r : ℝ ↦ x0 + vx * r) vx s := by
      simpa using ((hasDerivAt_id s).const_mul vx).const_add x0
    have ht' : HasDerivAt (fun r : ℝ ↦ t0 + vt * r) vt s := by
      simpa using ((hasDerivAt_id s).const_mul vt).const_add t0
    exact hx'.prodMk ht'
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt s hpath
  have hlin : (vx, vt) = vx • ((1 : ℝ), (0 : ℝ)) + vt • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hlin, map_add, map_smul, map_smul, ← hX.deriv, ← hT.deriv] at hcomp
  simpa only [Function.comp_def, Function.uncurry_apply_pair, Algebra.smul_def,
    Complex.coe_algebraMap] using hcomp

private lemma lorentz_algebra (alpha beta a b : ℂ) {uX uT vX vT u0 v0 : ℂ}
    (hab : alpha * beta = 1) (hap : alpha * (a + b) = beta) (ham : beta * (a - b) = alpha)
    (heqU : I * (uT + uX) + v0 + (Complex.normSq v0 : ℂ) * u0 = 0)
    (heqV : I * (vT - vX) + u0 + (Complex.normSq u0 : ℂ) * v0 = 0) :
    (I * (alpha * (b * uX + a * uT) + alpha * (a * uX + b * uT)) +
      beta * v0 + (beta * beta * (Complex.normSq v0 : ℂ)) * (alpha * u0) = 0) ∧
    (I * (beta * (b * vX + a * vT) - beta * (a * vX + b * vT)) +
      alpha * u0 + (alpha * alpha * (Complex.normSq u0 : ℂ)) * (beta * v0) = 0) := by
  constructor
  · calc I * (alpha * (b * uX + a * uT) + alpha * (a * uX + b * uT)) +
          beta * v0 + (beta * beta * (Complex.normSq v0 : ℂ)) * (alpha * u0)
        = alpha * (a + b) * (I * (uT + uX)) + beta * v0 +
            beta * (alpha * beta) * (Complex.normSq v0 : ℂ) * u0 := by ring
      _ = beta * (I * (uT + uX) + v0 + (Complex.normSq v0 : ℂ) * u0) := by
          rw [hap, hab]; ring
      _ = 0 := by rw [heqU, mul_zero]
  · calc I * (beta * (b * vX + a * vT) - beta * (a * vX + b * vT)) +
          alpha * u0 + (alpha * alpha * (Complex.normSq u0 : ℂ)) * (beta * v0)
        = beta * (a - b) * (I * (vT - vX)) + alpha * u0 +
            alpha * (alpha * beta) * (Complex.normSq u0 : ℂ) * v0 := by ring
      _ = alpha * (I * (vT - vX) + u0 + (Complex.normSq u0 : ℂ) * v0) := by
          rw [ham, hab]; ring
      _ = 0 := by rw [heqV, mul_zero]

/-- Relativistic Lorentz boost invariance of the massive Thirring model: for any velocity
`c \in (-1, 1)`, if `(u, v)` is a `C^1` solution of `IsMTMSolution`, then its Lorentz boost
`lorentzTransform c u v` also solves `IsMTMSolution`. -/
theorem isMTMSolution_lorentzTransform {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hsol : IsMTMSolution u v) :
    IsMTMSolution (lorentzTransform c u v).1 (lorentzTransform c u v).2 := by
  rw [isMTMSolution_def]
  have h1mc : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  set a : ℝ := 1 / s
  set b : ℝ := c / s
  set alpha : ℝ := ((1 - c) / (1 + c)) ^ (1 / 4 : ℝ)
  set beta : ℝ := ((1 + c) / (1 - c)) ^ (1 / 4 : ℝ)
  have halpha_pos : 0 < alpha := Real.rpow_pos_of_pos (div_pos h1mc h1pc) _
  have hbeta_pos : 0 < beta := Real.rpow_pos_of_pos (div_pos h1pc h1mc) _
  have hab_prod : alpha * beta = 1 := by
    dsimp [alpha, beta]
    rw [← Real.mul_rpow (div_pos h1mc h1pc).le (div_pos h1pc h1mc).le]
    have h1 : ((1 - c) / (1 + c)) * ((1 + c) / (1 - c)) = 1 := by field_simp
    rw [h1, Real.one_rpow]
  have hab_plus : alpha * (a + b) = beta := by
    have hpow : beta / alpha = ((1 + c) / (1 - c)) ^ (1 / 2 : ℝ) := by
      dsimp [alpha, beta]
      have hinv : ((1 - c) / (1 + c)) ^ (1 / 4 : ℝ) =
          (((1 + c) / (1 - c)) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.inv_rpow (div_pos h1pc h1mc).le, inv_div]
      rw [hinv, div_inv_eq_mul, ← Real.rpow_add (div_pos h1pc h1mc)]
      norm_num
    have hsqrt : ((1 + c) / (1 - c)) ^ (1 / 2 : ℝ) = (1 + c) / s := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
      have hmul : Real.sqrt (1 + c) * Real.sqrt (1 + c) = 1 + c :=
        Real.mul_self_sqrt (by linarith)
      have hden : Real.sqrt (1 - c) * Real.sqrt (1 + c) = s := by
        dsimp [s]
        rw [← Real.sqrt_mul (by linarith)]
        congr 1
        ring
      have hsq1mc : Real.sqrt (1 - c) ≠ 0 := Real.sqrt_ne_zero'.mpr h1mc
      have hsq1pc : Real.sqrt (1 + c) ≠ 0 := Real.sqrt_ne_zero'.mpr h1pc
      rw [div_eq_div_iff hsq1mc (by rw [← hden]; exact mul_ne_zero hsq1mc hsq1pc)]
      calc Real.sqrt (1 + c) * s
          = Real.sqrt (1 + c) * (Real.sqrt (1 - c) * Real.sqrt (1 + c)) := by rw [hden]
        _ = (Real.sqrt (1 + c) * Real.sqrt (1 + c)) * Real.sqrt (1 - c) := by ring
        _ = (1 + c) * Real.sqrt (1 - c) := by rw [hmul]
    have hba : beta / alpha = a + b := by
      rw [hpow, hsqrt]
      dsimp [a, b]
      ring
    rw [← hba]
    field_simp [halpha_pos.ne']
  have hab_minus : beta * (a - b) = alpha := by
    have hprod : (alpha * (a + b)) * (beta * (a - b)) = alpha * beta := by
      calc (alpha * (a + b)) * (beta * (a - b))
          = alpha * beta * (a ^ 2 - b ^ 2) := by ring
        _ = alpha * beta * ((1 - c ^ 2) / s ^ 2) := by dsimp [a, b]; ring
        _ = alpha * beta * 1 := by rw [hs2, div_self (by nlinarith)]
        _ = alpha * beta := mul_one _
    rw [hab_plus, hab_prod] at hprod
    have h1 : beta * (beta * (a - b)) = beta * alpha := by
      linear_combination hprod - hab_prod
    exact mul_left_cancel₀ hbeta_pos.ne' h1
  intro x t
  set X := b * t + a * x
  set T := a * t + b * x
  obtain ⟨_, _, _, _, heqU, heqV⟩ := (isMTMSolution_def u v).mp hsol X T
  have hcoord : ∀ x' t', (x' + c * t') / s = b * t' + a * x' :=
    fun x' t' ↦ by dsimp [a, b]; ring
  have huxd := (hasDerivAt_lorentz_line hu (b * t) (a * t) a b x).const_mul (alpha : ℂ)
  have hutd := (hasDerivAt_lorentz_line hu (a * x) (b * x) b a t).const_mul (alpha : ℂ)
  have hvxd := (hasDerivAt_lorentz_line hv (b * t) (a * t) a b x).const_mul (beta : ℂ)
  have hvtd := (hasDerivAt_lorentz_line hv (a * x) (b * x) b a t).const_mul (beta : ℂ)
  have hux_fn : (fun x' ↦ (lorentzTransform c u v).1 x' t) =
      fun x' ↦ (alpha : ℂ) * u (b * t + a * x') (a * t + b * x') := by
    ext x'
    simp only [lorentzTransform_fst]
    exact congrArg (fun z ↦ (alpha : ℂ) * z)
      (congrArg₂ u (hcoord x' t) (by rw [hcoord t x', add_comm]))
  have hut_fn : (fun t' ↦ (lorentzTransform c u v).1 x t') =
      fun t' ↦ (alpha : ℂ) * u (a * x + b * t') (b * x + a * t') := by
    ext t'
    simp only [lorentzTransform_fst]
    exact congrArg (fun z ↦ (alpha : ℂ) * z)
      (congrArg₂ u (by rw [hcoord x t', add_comm]) (hcoord t' x))
  have hvx_fn : (fun x' ↦ (lorentzTransform c u v).2 x' t) =
      fun x' ↦ (beta : ℂ) * v (b * t + a * x') (a * t + b * x') := by
    ext x'
    simp only [lorentzTransform_snd]
    exact congrArg (fun z ↦ (beta : ℂ) * z)
      (congrArg₂ v (hcoord x' t) (by rw [hcoord t x', add_comm]))
  have hvt_fn : (fun t' ↦ (lorentzTransform c u v).2 x t') =
      fun t' ↦ (beta : ℂ) * v (a * x + b * t') (b * x + a * t') := by
    ext t'
    simp only [lorentzTransform_snd]
    exact congrArg (fun z ↦ (beta : ℂ) * z)
      (congrArg₂ v (by rw [hcoord x t', add_comm]) (hcoord t' x))
  rw [hux_fn, hut_fn, hvx_fn, hvt_fn]
  refine ⟨huxd.differentiableAt, hutd.differentiableAt, hvxd.differentiableAt,
    hvtd.differentiableAt, ?_⟩
  rw [huxd.deriv, hutd.deriv, hvxd.deriv, hvtd.deriv]
  simp only [lorentzTransform_fst, lorentzTransform_snd, map_mul, Complex.normSq_ofReal]
  have hcoord1 : (x + c * t) / s = X := hcoord x t
  have hcoord2 : (t + c * x) / s = T := by rw [hcoord t x, add_comm]
  have hut_eq : deriv (fun T' ↦ u (a * x + b * t) T') (b * x + a * t) =
      deriv (fun T' ↦ u X T') T := by
    have h1 : (fun T' ↦ u (a * x + b * t) T') = fun T' ↦ u X T' := by
      ext T'; rw [add_comm (a * x) (b * t)]
    rw [h1, add_comm (b * x) (a * t)]
  have hux_eq : deriv (fun X' ↦ u X' (b * x + a * t)) (a * x + b * t) =
      deriv (fun X' ↦ u X' T) X := by
    have h1 : (fun X' ↦ u X' (b * x + a * t)) = fun X' ↦ u X' T := by
      ext X'; rw [add_comm (b * x) (a * t)]
    rw [h1, add_comm (a * x) (b * t)]
  have hvt_eq : deriv (fun T' ↦ v (a * x + b * t) T') (b * x + a * t) =
      deriv (fun T' ↦ v X T') T := by
    have h1 : (fun T' ↦ v (a * x + b * t) T') = fun T' ↦ v X T' := by
      ext T'; rw [add_comm (a * x) (b * t)]
    rw [h1, add_comm (b * x) (a * t)]
  have hvx_eq : deriv (fun X' ↦ v X' (b * x + a * t)) (a * x + b * t) =
      deriv (fun X' ↦ v X' T) X := by
    have h1 : (fun X' ↦ v X' (b * x + a * t)) = fun X' ↦ v X' T := by
      ext X'; rw [add_comm (b * x) (a * t)]
    rw [h1, add_comm (a * x) (b * t)]
  rw [hut_eq, hux_eq, hvt_eq, hvx_eq]
  have hu0 : u ((x + c * t) / s) ((t + c * x) / s) = u X T := congrArg₂ u hcoord1 hcoord2
  have hv0 : v ((x + c * t) / s) ((t + c * x) / s) = v X T := congrArg₂ v hcoord1 hcoord2
  rw [hu0, hv0]
  dsimp only [alpha, beta, X, T] at *
  simp only [Complex.ofReal_mul]
  exact lorentz_algebra
    (((((1 - c) / (1 + c)) ^ (1 / 4 : ℝ) : ℝ) : ℂ))
    (((((1 + c) / (1 - c)) ^ (1 / 4 : ℝ) : ℝ) : ℂ))
    (a : ℂ) (b : ℂ)
    (by exact_mod_cast hab_prod) (by exact_mod_cast hab_plus)
    (by exact_mod_cast hab_minus) heqU heqV

/-- Space-time translation and phase rotation invariance of the massive Thirring model: for any
`(x_0, t_0, \theta_0) \in \mathbb{R}^3`, `translateRotateTransform x0 t0 theta0 u v` preserves
`IsMTMSolution`. -/
theorem isMTMSolution_translateRotate (x0 t0 theta0 : ℝ) {u v : ℝ → ℝ → ℂ}
    (hsol : IsMTMSolution u v) :
    IsMTMSolution (translateRotateTransform x0 t0 theta0 u v).1
      (translateRotateTransform x0 t0 theta0 u v).2 := by
  rw [isMTMSolution_def]
  intro x t
  obtain ⟨hux, hut, hvx, hvt, heqU, heqV⟩ := (isMTMSolution_def u v).mp hsol (x + x0) (t + t0)
  set ph := Complex.exp (I * (theta0 : ℂ))
  have hph : Complex.normSq ph = 1 := normSq_exp_I_mul theta0
  have hshx : HasDerivAt (fun x' : ℝ ↦ x' + x0) 1 x := by
    simpa using (hasDerivAt_id x).add_const x0
  have hsht : HasDerivAt (fun t' : ℝ ↦ t' + t0) 1 t := by
    simpa using (hasDerivAt_id t).add_const t0
  have hux1 : HasDerivAt (fun x' ↦ u (x' + x0) (t + t0))
      (deriv (fun X ↦ u X (t + t0)) (x + x0)) x := by
    simpa [Function.comp_def] using hux.hasDerivAt.scomp x hshx
  have hut1 : HasDerivAt (fun t' ↦ u (x + x0) (t' + t0))
      (deriv (fun T ↦ u (x + x0) T) (t + t0)) t := by
    simpa [Function.comp_def] using hut.hasDerivAt.scomp t hsht
  have hvx1 : HasDerivAt (fun x' ↦ v (x' + x0) (t + t0))
      (deriv (fun X ↦ v X (t + t0)) (x + x0)) x := by
    simpa [Function.comp_def] using hvx.hasDerivAt.scomp x hshx
  have hvt1 : HasDerivAt (fun t' ↦ v (x + x0) (t' + t0))
      (deriv (fun T ↦ v (x + x0) T) (t + t0)) t := by
    simpa [Function.comp_def] using hvt.hasDerivAt.scomp t hsht
  have huxd : HasDerivAt (fun x' ↦ (translateRotateTransform x0 t0 theta0 u v).1 x' t)
      (deriv (fun X ↦ u X (t + t0)) (x + x0) * ph) x := by
    simpa only [translateRotateTransform_fst] using hux1.mul_const ph
  have hutd : HasDerivAt (fun t' ↦ (translateRotateTransform x0 t0 theta0 u v).1 x t')
      (deriv (fun T ↦ u (x + x0) T) (t + t0) * ph) t := by
    simpa only [translateRotateTransform_fst] using hut1.mul_const ph
  have hvxd : HasDerivAt (fun x' ↦ (translateRotateTransform x0 t0 theta0 u v).2 x' t)
      (deriv (fun X ↦ v X (t + t0)) (x + x0) * ph) x := by
    simpa only [translateRotateTransform_snd] using hvx1.mul_const ph
  have hvtd : HasDerivAt (fun t' ↦ (translateRotateTransform x0 t0 theta0 u v).2 x t')
      (deriv (fun T ↦ v (x + x0) T) (t + t0) * ph) t := by
    simpa only [translateRotateTransform_snd] using hvt1.mul_const ph
  refine ⟨huxd.differentiableAt, hutd.differentiableAt, hvxd.differentiableAt,
    hvtd.differentiableAt, ?_, ?_⟩
  · rw [hutd.deriv, huxd.deriv]
    simp only [translateRotateTransform_fst, translateRotateTransform_snd, map_mul]
    rw [show Complex.normSq (Complex.exp (I * (theta0 : ℂ))) = 1 from hph]
    simp only [mul_one]
    calc I * (deriv (fun T ↦ u (x + x0) T) (t + t0) * ph +
            deriv (fun X ↦ u X (t + t0)) (x + x0) * ph) +
          v (x + x0) (t + t0) * ph +
          (Complex.normSq (v (x + x0) (t + t0)) : ℂ) * (u (x + x0) (t + t0) * ph)
        = (I * (deriv (fun T ↦ u (x + x0) T) (t + t0) +
            deriv (fun X ↦ u X (t + t0)) (x + x0)) +
            v (x + x0) (t + t0) +
            (Complex.normSq (v (x + x0) (t + t0)) : ℂ) * u (x + x0) (t + t0)) * ph := by ring
      _ = 0 := by rw [heqU, zero_mul]
  · rw [hvtd.deriv, hvxd.deriv]
    simp only [translateRotateTransform_fst, translateRotateTransform_snd, map_mul]
    rw [show Complex.normSq (Complex.exp (I * (theta0 : ℂ))) = 1 from hph]
    simp only [mul_one]
    calc I * (deriv (fun T ↦ v (x + x0) T) (t + t0) * ph -
            deriv (fun X ↦ v X (t + t0)) (x + x0) * ph) +
          u (x + x0) (t + t0) * ph +
          (Complex.normSq (u (x + x0) (t + t0)) : ℂ) * (v (x + x0) (t + t0) * ph)
        = (I * (deriv (fun T ↦ v (x + x0) T) (t + t0) -
            deriv (fun X ↦ v X (t + t0)) (x + x0)) +
            u (x + x0) (t + t0) +
            (Complex.normSq (u (x + x0) (t + t0)) : ℂ) * v (x + x0) (t + t0)) * ph := by ring
      _ = 0 := by rw [heqV, zero_mul]

/-! ### 3. Standing-Wave Reduction and Spatial Invariants -/

/-- Equivalence between time-harmonic MTM PDE solutions `(u, v)(x, t) = (U(x), V(x)) e^{-i\omega t}`
and solutions `(U, V)` of the stationary coupled Dirac ODE system `IsStandingWaveODE`. -/
theorem isMTMSolution_standingWave_iff (omega : ℝ) (U V : ℝ → ℂ) :
    IsMTMSolution (standingWaveField omega U) (standingWaveField omega V) ↔
      IsStandingWaveODE omega U V := by
  rw [isMTMSolution_def, isStandingWaveODE_def]
  constructor
  · intro hsol x
    obtain ⟨hux, hut, hvx, hvt, heqU, heqV⟩ := hsol x 0
    have hU0 : (fun x' ↦ standingWaveField omega U x' 0) = U := by
      ext x'
      simp only [standingWaveField_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hV0 : (fun x' ↦ standingWaveField omega V x' 0) = V := by
      ext x'
      simp only [standingWaveField_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hUt : HasDerivAt (fun t' ↦ standingWaveField omega U x t')
        (-I * (omega : ℂ) * U x) 0 := by
      have h := (hasDerivAt_exp_neg_I_mul (omega := omega) 0).const_mul (U x)
      simpa [standingWaveField_apply, mul_comm, mul_left_comm, mul_assoc] using h
    have hVt : HasDerivAt (fun t' ↦ standingWaveField omega V x t')
        (-I * (omega : ℂ) * V x) 0 := by
      have h := (hasDerivAt_exp_neg_I_mul (omega := omega) 0).const_mul (V x)
      simpa [standingWaveField_apply, mul_comm, mul_left_comm, mul_assoc] using h
    rw [hU0] at hux heqU
    rw [hV0] at hvx heqV
    rw [hUt.deriv] at heqU
    rw [hVt.deriv] at heqV
    simp only [standingWaveField_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      at heqU heqV
    refine ⟨hux, hvx, ?_, ?_⟩
    · calc I * deriv U x + (omega : ℂ) * U x + V x + (Complex.normSq (V x) : ℂ) * U x
          = I * (-I * (omega : ℂ) * U x + deriv U x) +
              V x + (Complex.normSq (V x) : ℂ) * U x := by
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = 0 := heqU
    · calc -I * deriv V x + (omega : ℂ) * V x + U x + (Complex.normSq (U x) : ℂ) * V x
          = I * (-I * (omega : ℂ) * V x - deriv V x) +
              U x + (Complex.normSq (U x) : ℂ) * V x := by
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = 0 := heqV
  · intro hode x t
    obtain ⟨hUx, hVx, heqU, heqV⟩ := hode x
    set ph : ℂ := Complex.exp (-I * (omega : ℂ) * (t : ℂ))
    have hph : Complex.normSq ph = 1 := normSq_exp_neg_I_mul omega t
    have huxd : HasDerivAt (fun x' ↦ standingWaveField omega U x' t) (deriv U x * ph) x := by
      simpa only [standingWaveField_apply] using hUx.hasDerivAt.mul_const ph
    have hutd : HasDerivAt (fun t' ↦ standingWaveField omega U x t')
        (U x * (-I * (omega : ℂ) * ph)) t := by
      simpa only [standingWaveField_apply] using
        (hasDerivAt_exp_neg_I_mul (omega := omega) t).const_mul (U x)
    have hvxd : HasDerivAt (fun x' ↦ standingWaveField omega V x' t) (deriv V x * ph) x := by
      simpa only [standingWaveField_apply] using hVx.hasDerivAt.mul_const ph
    have hvtd : HasDerivAt (fun t' ↦ standingWaveField omega V x t')
        (V x * (-I * (omega : ℂ) * ph)) t := by
      simpa only [standingWaveField_apply] using
        (hasDerivAt_exp_neg_I_mul (omega := omega) t).const_mul (V x)
    refine ⟨huxd.differentiableAt, hutd.differentiableAt, hvxd.differentiableAt,
      hvtd.differentiableAt, ?_, ?_⟩
    · rw [hutd.deriv, huxd.deriv]
      simp only [standingWaveField_apply, map_mul]
      rw [show Complex.normSq (Complex.exp (-I * (omega : ℂ) * (t : ℂ))) = 1 from hph]
      simp only [mul_one]
      calc I * (U x * (-I * (omega : ℂ) * ph) + deriv U x * ph) +
            V x * ph + (Complex.normSq (V x) : ℂ) * (U x * ph)
          = (I * deriv U x + (omega : ℂ) * U x + V x +
              (Complex.normSq (V x) : ℂ) * U x) * ph := by
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = 0 := by rw [heqU, zero_mul]
    · rw [hvtd.deriv, hvxd.deriv]
      simp only [standingWaveField_apply, map_mul]
      rw [show Complex.normSq (Complex.exp (-I * (omega : ℂ) * (t : ℂ))) = 1 from hph]
      simp only [mul_one]
      calc I * (V x * (-I * (omega : ℂ) * ph) - deriv V x * ph) +
            U x * ph + (Complex.normSq (U x) : ℂ) * (V x * ph)
          = (-I * deriv V x + (omega : ℂ) * V x + U x +
              (Complex.normSq (U x) : ℂ) * V x) * ph := by
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = 0 := by rw [heqV, zero_mul]

private lemma standingWaveODE_deriv_vals {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    DifferentiableAt ℝ U x ∧ DifferentiableAt ℝ V x ∧
      deriv U x = I * ((omega : ℂ) * U x + V x + (Complex.normSq (V x) : ℂ) * U x) ∧
      deriv V x = -I * ((omega : ℂ) * V x + U x + (Complex.normSq (U x) : ℂ) * V x) := by
  obtain ⟨hUx, hVx, heqU, heqV⟩ := (isStandingWaveODE_def omega U V).mp hode x
  refine ⟨hUx, hVx, ?_, ?_⟩
  · calc deriv U x = deriv U x + I * (I * deriv U x + (omega : ℂ) * U x + V x +
            (Complex.normSq (V x) : ℂ) * U x) := by rw [heqU, mul_zero, add_zero]
      _ = I * ((omega : ℂ) * U x + V x + (Complex.normSq (V x) : ℂ) * U x) := by
          ring_nf; rw [Complex.I_sq]; ring
  · calc deriv V x = deriv V x - I * (-I * deriv V x + (omega : ℂ) * V x + U x +
            (Complex.normSq (U x) : ℂ) * V x) := by rw [heqV, mul_zero, sub_zero]
      _ = -I * ((omega : ℂ) * V x + U x + (Complex.normSq (U x) : ℂ) * V x) := by
          ring_nf; rw [Complex.I_sq]; ring

private lemma hasDerivAt_spatialHamiltonian {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    HasDerivAt (fun x' ↦ spatialHamiltonian omega (U x') (V x')) 0 x := by
  obtain ⟨hUx, hVx, hu', hv'⟩ := standingWaveODE_deriv_vals hode x
  have hnU := hasDerivAt_normSq_coe hUx.hasDerivAt
  have hnV := hasDerivAt_normSq_coe hVx.hasDerivAt
  have hUV : HasDerivAt (fun x' ↦ starRingEnd ℂ (U x') * V x' + starRingEnd ℂ (V x') * U x')
      ((starRingEnd ℂ (deriv U x) * V x + starRingEnd ℂ (U x) * deriv V x) +
        (starRingEnd ℂ (deriv V x) * U x + starRingEnd ℂ (V x) * deriv U x)) x :=
    ((hasDerivAt_conj hUx.hasDerivAt).mul hVx.hasDerivAt).add
      ((hasDerivAt_conj hVx.hasDerivAt).mul hUx.hasDerivAt)
  have hHc : HasDerivAt (fun x' ↦ -(omega : ℂ) *
        ((Complex.normSq (U x') : ℂ) + (Complex.normSq (V x') : ℂ)) -
        (Complex.normSq (U x') : ℂ) * (Complex.normSq (V x') : ℂ) -
        (starRingEnd ℂ (U x') * V x' + starRingEnd ℂ (V x') * U x'))
      (-(omega : ℂ) *
        ((deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)) +
          (deriv V x * starRingEnd ℂ (V x) + V x * starRingEnd ℂ (deriv V x))) -
        ((deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)) *
            (Complex.normSq (V x) : ℂ) +
          (Complex.normSq (U x) : ℂ) *
            (deriv V x * starRingEnd ℂ (V x) + V x * starRingEnd ℂ (deriv V x))) -
        ((starRingEnd ℂ (deriv U x) * V x + starRingEnd ℂ (U x) * deriv V x) +
          (starRingEnd ℂ (deriv V x) * U x + starRingEnd ℂ (V x) * deriv U x))) x :=
    (((hnU.add hnV).const_mul (-(omega : ℂ))).sub (hnU.mul hnV)).sub hUV
  have hzero :
      -(omega : ℂ) *
        ((deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)) +
          (deriv V x * starRingEnd ℂ (V x) + V x * starRingEnd ℂ (deriv V x))) -
        ((deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)) *
            (Complex.normSq (V x) : ℂ) +
          (Complex.normSq (U x) : ℂ) *
            (deriv V x * starRingEnd ℂ (V x) + V x * starRingEnd ℂ (deriv V x))) -
        ((starRingEnd ℂ (deriv U x) * V x + starRingEnd ℂ (U x) * deriv V x) +
          (starRingEnd ℂ (deriv V x) * U x + starRingEnd ℂ (V x) * deriv U x)) = 0 := by
    rw [hu', hv']
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.mul_conj (U x), ← Complex.mul_conj (V x)]
    ring_nf
  rw [hzero] at hHc
  have hre : HasDerivAt (fun x' ↦ (-(omega : ℂ) *
        ((Complex.normSq (U x') : ℂ) + (Complex.normSq (V x') : ℂ)) -
        (Complex.normSq (U x') : ℂ) * (Complex.normSq (V x') : ℂ) -
        (starRingEnd ℂ (U x') * V x' + starRingEnd ℂ (V x') * U x')).re) 0 x := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hHc
  convert hre using 1
  ext x'
  rw [← spatialHamiltonian_eq_complex omega (U x') (V x'), Complex.ofReal_re]

/-- Along any solution `(U, V)` of `IsStandingWaveODE`, the spatial derivative of the
Hamiltonian `H(U(x), V(x))` vanishes identically. -/
theorem deriv_spatialHamiltonian_eq_zero {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    deriv (fun x' ↦ spatialHamiltonian omega (U x') (V x')) x = 0 :=
  (hasDerivAt_spatialHamiltonian hode x).deriv

/-- Spatial Hamiltonian conservation: `H(U(x), V(x))` is constant along any solution `(U, V)`
of `IsStandingWaveODE`. -/
theorem spatialHamiltonian_const {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x y : ℝ) :
    spatialHamiltonian omega (U x) (V x) = spatialHamiltonian omega (U y) (V y) :=
  is_const_of_deriv_eq_zero (fun z ↦ (hasDerivAt_spatialHamiltonian hode z).differentiableAt)
    (deriv_spatialHamiltonian_eq_zero hode) x y

private lemma hasDerivAt_spatialMomentum {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    HasDerivAt (fun x' ↦ spatialMomentum (U x') (V x')) 0 x := by
  obtain ⟨hUx, hVx, hu', hv'⟩ := standingWaveODE_deriv_vals hode x
  have hFc : HasDerivAt (fun x' ↦ (Complex.normSq (U x') : ℂ) - (Complex.normSq (V x') : ℂ))
      ((deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)) -
        (deriv V x * starRingEnd ℂ (V x) + V x * starRingEnd ℂ (deriv V x))) x :=
    (hasDerivAt_normSq_coe hUx.hasDerivAt).sub (hasDerivAt_normSq_coe hVx.hasDerivAt)
  have hzero :
      (deriv U x * starRingEnd ℂ (U x) + U x * starRingEnd ℂ (deriv U x)) -
        (deriv V x * starRingEnd ℂ (V x) + V x * starRingEnd ℂ (deriv V x)) = 0 := by
    rw [hu', hv']
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.mul_conj (U x), ← Complex.mul_conj (V x)]
    ring
  rw [hzero] at hFc
  have hre : HasDerivAt (fun x' ↦
        ((Complex.normSq (U x') : ℂ) - (Complex.normSq (V x') : ℂ)).re) 0 x := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hFc
  convert hre using 1
  ext x'
  simp only [spatialMomentum_def, Complex.sub_re, Complex.ofReal_re]

/-- Along any solution `(U, V)` of `IsStandingWaveODE`, the spatial derivative of the
momentum `F(U(x), V(x)) = |U(x)|^2 - |V(x)|^2` vanishes identically. -/
theorem deriv_spatialMomentum_eq_zero {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x : ℝ) :
    deriv (fun x' ↦ spatialMomentum (U x') (V x')) x = 0 :=
  (hasDerivAt_spatialMomentum hode x).deriv

/-- Spatial momentum conservation: `F(U(x), V(x)) = |U(x)|^2 - |V(x)|^2` is constant along any
solution `(U, V)` of `IsStandingWaveODE`. -/
theorem spatialMomentum_const {omega : ℝ} {U V : ℝ → ℂ}
    (hode : IsStandingWaveODE omega U V) (x y : ℝ) :
    spatialMomentum (U x) (V x) = spatialMomentum (U y) (V y) :=
  is_const_of_deriv_eq_zero (fun z ↦ (hasDerivAt_spatialMomentum hode z).differentiableAt)
    (deriv_spatialMomentum_eq_zero hode) x y

/-! ### 4. Dirac Gap Soliton -/

private lemma cosh_ofReal_add_mul_I_ne_zero (a b : ℝ) (hb : Real.cos b ≠ 0) :
    Complex.cosh ((a : ℂ) + (b : ℂ) * I) ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
    ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero, Complex.zero_re] at hre
  exact mul_ne_zero (Real.cosh_pos a).ne' hb hre

/-- Nonvanishing of the complex hyperbolic cosine denominators of the Dirac gap soliton
for every `\gamma \in (0, \pi)` and `x \in \mathbb{R}`. -/
theorem diracSoliton_cosh_ne_zero {gamma : ℝ} (h0 : 0 < gamma) (hpi : gamma < Real.pi) (x : ℝ) :
    Complex.cosh ((Real.sin gamma : ℂ) * (x : ℂ) - I * ((gamma : ℂ) / 2)) ≠ 0 ∧
      Complex.cosh ((Real.sin gamma : ℂ) * (x : ℂ) + I * ((gamma : ℂ) / 2)) ≠ 0 := by
  have hcos_pos : 0 < Real.cos (gamma / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_neg : Real.cos (-(gamma / 2)) ≠ 0 := by
    rw [Real.cos_neg]
    exact hcos_pos.ne'
  constructor
  · have harg : (Real.sin gamma : ℂ) * (x : ℂ) - I * ((gamma : ℂ) / 2) =
        ((Real.sin gamma * x : ℝ) : ℂ) + ((-(gamma / 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg]
    exact cosh_ofReal_add_mul_I_ne_zero (Real.sin gamma * x) (-(gamma / 2)) hcos_neg
  · have harg : (Real.sin gamma : ℂ) * (x : ℂ) + I * ((gamma : ℂ) / 2) =
        ((Real.sin gamma * x : ℝ) : ℂ) + ((gamma / 2 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg]
    exact cosh_ofReal_add_mul_I_ne_zero (Real.sin gamma * x) (gamma / 2) hcos_pos.ne'

/-- Complex conjugation symmetry `V(x) = \overline{U(x)}` between the spatial profiles of the
Dirac gap soliton components. -/
theorem diracSoliton_conj (gamma x : ℝ) :
    diracSolitonV gamma x 0 = starRingEnd ℂ (diracSolitonU gamma x 0) := by
  simp only [diracSolitonU_def, diracSolitonV_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.cosh_conj, map_sub, map_ofNat]
  simp only [neg_mul, neg_div, sub_neg_eq_add]

/-- Time-reflected complex conjugation symmetry `v(x, t) = \overline{u(x, -t)}` between the
Dirac gap soliton components. -/
theorem diracSoliton_conj_time (gamma x t : ℝ) :
    diracSolitonV gamma x t = starRingEnd ℂ (diracSolitonU gamma x (-t)) := by
  simp only [diracSolitonU_def, diracSolitonV_def, map_div₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.cosh_conj, map_sub, map_ofNat, ← Complex.exp_conj,
    map_neg, Complex.ofReal_neg]
  simp only [neg_mul, neg_div, sub_neg_eq_add, mul_neg, neg_neg]

/-- Time-harmonic decomposition of the `u`-component of the Dirac gap soliton with frequency
`\omega = \cos \gamma`. -/
theorem diracSolitonU_eq_standingWave (gamma x t : ℝ) :
    diracSolitonU gamma x t =
      standingWaveField (Real.cos gamma) (fun y ↦ diracSolitonU gamma y 0) x t := by
  simp only [diracSolitonU_def, standingWaveField_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]

/-- Time-harmonic decomposition of the `v`-component of the Dirac gap soliton with frequency
`\omega = \cos \gamma`. -/
theorem diracSolitonV_eq_standingWave (gamma x t : ℝ) :
    diracSolitonV gamma x t =
      standingWaveField (Real.cos gamma) (fun y ↦ diracSolitonV gamma y 0) x t := by
  simp only [diracSolitonV_def, standingWaveField_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]

private lemma diracSoliton_hyperbolic_alg (a b sA cA sB cB : ℂ)
    (hab : a ^ 2 + b ^ 2 = 1) (hA : cA ^ 2 - sA ^ 2 = 1) (hB : cB ^ 2 - sB ^ 2 = 1)
    (hc2B : cB ^ 2 + sB ^ 2 = b) (hs2B : 2 * sB * cB = I * a) :
    a ^ 2 * (sA * cB - cA * sB) * (cA * cB + sA * sB) +
      I * a * b * (cA * cB - sA * sB) * (cA * cB + sA * sB) -
      I * a * (cA * cB - sA * sB) ^ 2 + I * a ^ 3 = 0 := by
  have hcB2 : cB ^ 2 = (b + 1) / 2 := by linear_combination (hc2B + hB) / 2
  have hsB2 : sB ^ 2 = (b - 1) / 2 := by linear_combination (hc2B - hB) / 2
  have hcA2 : cA ^ 2 = sA ^ 2 + 1 := by linear_combination hA
  have hscB : sB * cB = I * a / 2 := by linear_combination hs2B / 2
  calc a ^ 2 * (sA * cB - cA * sB) * (cA * cB + sA * sB) +
        I * a * b * (cA * cB - sA * sB) * (cA * cB + sA * sB) -
        I * a * (cA * cB - sA * sB) ^ 2 + I * a ^ 3
      = a ^ 2 * (sA * cA * (cB ^ 2 - sB ^ 2) + (sA ^ 2 - cA ^ 2) * (sB * cB)) +
          I * a * b * (cA ^ 2 * cB ^ 2 - sA ^ 2 * sB ^ 2) -
          I * a * (cA ^ 2 * cB ^ 2 + sA ^ 2 * sB ^ 2 - 2 * sA * cA * (sB * cB)) +
          I * a ^ 3 := by ring
    _ = a ^ 2 * (sA * cA * 1 + (-1) * (I * a / 2)) +
          I * a * b * ((sA ^ 2 + 1) * ((b + 1) / 2) - sA ^ 2 * ((b - 1) / 2)) -
          I * a * ((sA ^ 2 + 1) * ((b + 1) / 2) + sA ^ 2 * ((b - 1) / 2) -
            2 * sA * cA * (I * a / 2)) + I * a ^ 3 := by
        rw [hB, show sA ^ 2 - cA ^ 2 = -1 by linear_combination -hA, hscB, hcA2, hcB2, hsB2]
    _ = I * a * (a ^ 2 + b ^ 2 - 1) / 2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = 0 := by rw [hab]; ring

/-- For every `\gamma \in (0, \pi)`, the spatial profile of the Dirac gap soliton solves
`IsStandingWaveODE (Real.cos gamma)`. -/
theorem diracSoliton_isStandingWaveODE {gamma : ℝ} (h0 : 0 < gamma) (hpi : gamma < Real.pi) :
    IsStandingWaveODE (Real.cos gamma)
      (fun x ↦ diracSolitonU gamma x 0) (fun x ↦ diracSolitonV gamma x 0) := by
  rw [isStandingWaveODE_def]
  intro x
  set a : ℂ := (Real.sin gamma : ℂ)
  set b : ℂ := (Real.cos gamma : ℂ)
  set A : ℂ := a * (x : ℂ)
  set B : ℂ := I * ((gamma : ℂ) / 2)
  set z : ℂ := A - B
  set w : ℂ := A + B
  obtain ⟨hcz, hcw⟩ := diracSoliton_cosh_ne_zero h0 hpi x
  have hz_eq : (Real.sin gamma : ℂ) * (x : ℂ) - I * ((gamma : ℂ) / 2) = z := rfl
  have hw_eq : (Real.sin gamma : ℂ) * (x : ℂ) + I * ((gamma : ℂ) / 2) = w := rfl
  rw [hz_eq] at hcz
  rw [hw_eq] at hcw
  have hzd : HasDerivAt (fun x' : ℝ ↦ a * (x' : ℂ) - B) a x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul a).sub_const B
  have hwd : HasDerivAt (fun x' : ℝ ↦ a * (x' : ℂ) + B) a x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul a).add_const B
  have hczd : HasDerivAt (fun x' : ℝ ↦ Complex.cosh (a * (x' : ℂ) - B))
      (a * Complex.sinh z) x := by
    simpa [Function.comp_def, z, A] using (Complex.hasDerivAt_cosh z).scomp x hzd
  have hcwd : HasDerivAt (fun x' : ℝ ↦ Complex.cosh (a * (x' : ℂ) + B))
      (a * Complex.sinh w) x := by
    simpa [Function.comp_def, w, A] using (Complex.hasDerivAt_cosh w).scomp x hwd
  have hUd : HasDerivAt (fun x' ↦ diracSolitonU gamma x' 0)
      ((I * a) * (-(a * Complex.sinh z) / Complex.cosh z ^ 2)) x := by
    have hinv := (hczd.inv hcz).const_mul (I * a)
    convert hinv using 1
    ext x'
    simp only [diracSolitonU_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      div_eq_mul_inv, Pi.inv_apply, a, B]
  have hVd : HasDerivAt (fun x' ↦ diracSolitonV gamma x' 0)
      ((-I * a) * (-(a * Complex.sinh w) / Complex.cosh w ^ 2)) x := by
    have hinv := (hcwd.inv hcw).const_mul (-I * a)
    convert hinv using 1
    ext x'
    simp only [diracSolitonV_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      div_eq_mul_inv, Pi.inv_apply, a, B]
  have hUval : diracSolitonU gamma x 0 = I * a / Complex.cosh z := by
    simp only [diracSolitonU_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      a, z, A, B]
  have hVval : diracSolitonV gamma x 0 = -I * a / Complex.cosh w := by
    simp only [diracSolitonV_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      a, w, A, B]
  have hnV : (Complex.normSq (diracSolitonV gamma x 0) : ℂ) =
      diracSolitonU gamma x 0 * diracSolitonV gamma x 0 := by
    rw [diracSoliton_conj, Complex.normSq_conj, ← Complex.mul_conj, ← diracSoliton_conj]
  have heqU : I * deriv (fun x' ↦ diracSolitonU gamma x' 0) x +
      (Real.cos gamma : ℂ) * diracSolitonU gamma x 0 +
      diracSolitonV gamma x 0 +
      (Complex.normSq (diracSolitonV gamma x 0) : ℂ) * diracSolitonU gamma x 0 = 0 := by
    rw [hUd.deriv, hnV, hUval, hVval]
    change I * ((I * a) * (-(a * Complex.sinh z) / Complex.cosh z ^ 2)) +
        b * (I * a / Complex.cosh z) + (-I * a / Complex.cosh w) +
        (I * a / Complex.cosh z * (-I * a / Complex.cosh w)) * (I * a / Complex.cosh z) = 0
    have hnum : a ^ 2 * Complex.sinh z * Complex.cosh w +
        I * a * b * Complex.cosh z * Complex.cosh w -
        I * a * Complex.cosh z ^ 2 + I * a ^ 3 = 0 := by
      have hab : a ^ 2 + b ^ 2 = 1 := by
        dsimp [a, b]
        exact_mod_cast Real.sin_sq_add_cos_sq gamma
      have h2B : 2 * B = (gamma : ℂ) * I := by
        dsimp [B]
        ring
      have hc2B : Complex.cosh B ^ 2 + Complex.sinh B ^ 2 = b := by
        dsimp [b]
        rw [← Complex.cosh_two_mul, h2B, Complex.cosh_mul_I, Complex.ofReal_cos]
      have hs2B : 2 * Complex.sinh B * Complex.cosh B = I * a := by
        dsimp [a]
        rw [← Complex.sinh_two_mul, h2B, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
      have hsz : Complex.sinh z = Complex.sinh A * Complex.cosh B -
          Complex.cosh A * Complex.sinh B := Complex.sinh_sub A B
      have hcz_exp : Complex.cosh z = Complex.cosh A * Complex.cosh B -
          Complex.sinh A * Complex.sinh B := Complex.cosh_sub A B
      have hcw_exp : Complex.cosh w = Complex.cosh A * Complex.cosh B +
          Complex.sinh A * Complex.sinh B := Complex.cosh_add A B
      rw [hsz, hcz_exp, hcw_exp]
      exact diracSoliton_hyperbolic_alg a b (Complex.sinh A) (Complex.cosh A)
        (Complex.sinh B) (Complex.cosh B) hab (Complex.cosh_sq_sub_sinh_sq A)
        (Complex.cosh_sq_sub_sinh_sq B) hc2B hs2B
    field_simp [hcz, hcw]
    calc I * a * ((-(I * a * Complex.sinh z) + Complex.cosh z * b) * Complex.cosh w +
            -Complex.cosh z ^ 2 + -(I ^ 2 * a ^ 2))
        = (-I ^ 2) * a ^ 2 * Complex.sinh z * Complex.cosh w +
            I * a * b * Complex.cosh z * Complex.cosh w -
            I * a * Complex.cosh z ^ 2 + (-I ^ 2) * I * a ^ 3 := by ring
      _ = a ^ 2 * Complex.sinh z * Complex.cosh w +
            I * a * b * Complex.cosh z * Complex.cosh w -
            I * a * Complex.cosh z ^ 2 + I * a ^ 3 := by
          rw [Complex.I_sq]; ring
      _ = Complex.cosh z ^ 2 * Complex.cosh w * 0 := by rw [hnum, mul_zero]
  have hVconj_fn : (fun x' ↦ diracSolitonV gamma x' 0) =
      fun x' ↦ starRingEnd ℂ (diracSolitonU gamma x' 0) := by
    ext x'
    exact diracSoliton_conj gamma x'
  have hVd_conj : deriv (fun x' ↦ diracSolitonV gamma x' 0) x =
      starRingEnd ℂ (deriv (fun x' ↦ diracSolitonU gamma x' 0) x) := by
    rw [hVconj_fn, (hasDerivAt_conj hUd).deriv, hUd.deriv]
  have heqV : -I * deriv (fun x' ↦ diracSolitonV gamma x' 0) x +
      (Real.cos gamma : ℂ) * diracSolitonV gamma x 0 +
      diracSolitonU gamma x 0 +
      (Complex.normSq (diracSolitonU gamma x 0) : ℂ) * diracSolitonV gamma x 0 = 0 := by
    have hconj := congrArg (starRingEnd ℂ) heqU
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_zero] at hconj
    have hconjU : starRingEnd ℂ (diracSolitonU gamma x 0) = diracSolitonV gamma x 0 :=
      (diracSoliton_conj gamma x).symm
    have hconjV : starRingEnd ℂ (diracSolitonV gamma x 0) = diracSolitonU gamma x 0 := by
      rw [diracSoliton_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hn_eq : Complex.normSq (diracSolitonV gamma x 0) =
        Complex.normSq (diracSolitonU gamma x 0) := by
      rw [diracSoliton_conj, Complex.normSq_conj]
    rw [← hVd_conj, hconjU, hconjV, hn_eq] at hconj
    exact hconj
  exact ⟨hUd.differentiableAt, hVd.differentiableAt, heqU, heqV⟩

/-- For every `\gamma \in (0, \pi)`, the Dirac gap soliton
`(diracSolitonU gamma, diracSolitonV gamma)` is an exact solution of `IsMTMSolution`. -/
theorem diracSoliton_isMTMSolution {gamma : ℝ} (h0 : 0 < gamma) (hpi : gamma < Real.pi) :
    IsMTMSolution (diracSolitonU gamma) (diracSolitonV gamma) := by
  have hU : diracSolitonU gamma =
      standingWaveField (Real.cos gamma) (fun x ↦ diracSolitonU gamma x 0) := by
    ext x t
    exact diracSolitonU_eq_standingWave gamma x t
  have hV : diracSolitonV gamma =
      standingWaveField (Real.cos gamma) (fun x ↦ diracSolitonV gamma x 0) := by
    ext x t
    exact diracSolitonV_eq_standingWave gamma x t
  rw [hU, hV, isMTMSolution_standingWave_iff]
  exact diracSoliton_isStandingWaveODE h0 hpi

private lemma spatialHamiltonian_standingWave (omega : ℝ) (U V : ℝ → ℂ) (x t : ℝ) :
    spatialHamiltonian omega (standingWaveField omega U x t)
        (standingWaveField omega V x t) =
      spatialHamiltonian omega (U x) (V x) := by
  rw [← Complex.ofReal_inj]
  simp only [spatialHamiltonian_eq_complex, standingWaveField_apply, map_mul,
    normSq_exp_neg_I_mul, mul_one]
  set ph : ℂ := Complex.exp (-I * (omega : ℂ) * (t : ℂ))
  have hph_mul : starRingEnd ℂ ph * ph = 1 := by
    rw [mul_comm, Complex.mul_conj, normSq_exp_neg_I_mul]
    norm_num
  calc -(omega : ℂ) * ((Complex.normSq (U x) : ℂ) + (Complex.normSq (V x) : ℂ)) -
        (Complex.normSq (U x) : ℂ) * (Complex.normSq (V x) : ℂ) -
        ((starRingEnd ℂ (U x) * starRingEnd ℂ ph) * (V x * ph) +
          (starRingEnd ℂ (V x) * starRingEnd ℂ ph) * (U x * ph))
      = -(omega : ℂ) * ((Complex.normSq (U x) : ℂ) + (Complex.normSq (V x) : ℂ)) -
          (Complex.normSq (U x) : ℂ) * (Complex.normSq (V x) : ℂ) -
          (starRingEnd ℂ (U x) * V x * (starRingEnd ℂ ph * ph) +
            starRingEnd ℂ (V x) * U x * (starRingEnd ℂ ph * ph)) := by ring
    _ = -(omega : ℂ) * ((Complex.normSq (U x) : ℂ) + (Complex.normSq (V x) : ℂ)) -
          (Complex.normSq (U x) : ℂ) * (Complex.normSq (V x) : ℂ) -
          (starRingEnd ℂ (U x) * V x + starRingEnd ℂ (V x) * U x) := by
        rw [hph_mul, mul_one, mul_one]

/-- The spatial Hamiltonian `H(u, v)` vanishes identically along the Dirac gap soliton for
every `\gamma \in (0, \pi)` and `(x, t) \in \mathbb{R}^2`. -/
theorem diracSoliton_spatialHamiltonian_eq_zero {gamma : ℝ} (h0 : 0 < gamma)
    (hpi : gamma < Real.pi) (x t : ℝ) :
    spatialHamiltonian (Real.cos gamma)
        (diracSolitonU gamma x t) (diracSolitonV gamma x t) = 0 := by
  rw [diracSolitonU_eq_standingWave, diracSolitonV_eq_standingWave, spatialHamiltonian_standingWave,
    ← Complex.ofReal_inj, Complex.ofReal_zero]
  set a : ℂ := (Real.sin gamma : ℂ)
  set b : ℂ := (Real.cos gamma : ℂ)
  set A : ℂ := a * (x : ℂ)
  set B : ℂ := I * ((gamma : ℂ) / 2)
  set z : ℂ := A - B
  set w : ℂ := A + B
  obtain ⟨hcz, hcw⟩ := diracSoliton_cosh_ne_zero h0 hpi x
  have hz_eq : (Real.sin gamma : ℂ) * (x : ℂ) - I * ((gamma : ℂ) / 2) = z := rfl
  have hw_eq : (Real.sin gamma : ℂ) * (x : ℂ) + I * ((gamma : ℂ) / 2) = w := rfl
  rw [hz_eq] at hcz
  rw [hw_eq] at hcw
  have hUval : diracSolitonU gamma x 0 = I * a / Complex.cosh z := by
    simp only [diracSolitonU_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      a, z, A, B]
  have hVval : diracSolitonV gamma x 0 = -I * a / Complex.cosh w := by
    simp only [diracSolitonV_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      a, w, A, B]
  have hnU : (Complex.normSq (diracSolitonU gamma x 0) : ℂ) =
      diracSolitonU gamma x 0 * diracSolitonV gamma x 0 := by
    rw [← Complex.mul_conj, ← diracSoliton_conj]
  have hnV : (Complex.normSq (diracSolitonV gamma x 0) : ℂ) =
      diracSolitonU gamma x 0 * diracSolitonV gamma x 0 := by
    rw [diracSoliton_conj, Complex.normSq_conj, ← Complex.mul_conj, ← diracSoliton_conj]
  have hconjU : starRingEnd ℂ (diracSolitonU gamma x 0) = diracSolitonV gamma x 0 :=
    (diracSoliton_conj gamma x).symm
  have hconjV : starRingEnd ℂ (diracSolitonV gamma x 0) = diracSolitonU gamma x 0 := by
    rw [diracSoliton_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [spatialHamiltonian_eq_complex, hnU, hnV, hconjU, hconjV, hUval, hVval]
  change -b * ((I * a / Complex.cosh z * (-I * a / Complex.cosh w)) +
      (I * a / Complex.cosh z * (-I * a / Complex.cosh w))) -
      (I * a / Complex.cosh z * (-I * a / Complex.cosh w)) *
      (I * a / Complex.cosh z * (-I * a / Complex.cosh w)) -
      ((-I * a / Complex.cosh w) * (-I * a / Complex.cosh w) +
      (I * a / Complex.cosh z) * (I * a / Complex.cosh z)) = 0
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    exact_mod_cast Real.sin_sq_add_cos_sq gamma
  have h2B : 2 * B = (gamma : ℂ) * I := by dsimp [B]; ring
  have hc2B : Complex.cosh B ^ 2 + Complex.sinh B ^ 2 = b := by
    dsimp [b]
    rw [← Complex.cosh_two_mul, h2B, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hB : Complex.cosh B ^ 2 - Complex.sinh B ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq B
  have hA : Complex.cosh A ^ 2 - Complex.sinh A ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq A
  have hcB2 : Complex.cosh B ^ 2 = (b + 1) / 2 := by linear_combination (hc2B + hB) / 2
  have hsB2 : Complex.sinh B ^ 2 = (b - 1) / 2 := by linear_combination (hc2B - hB) / 2
  have hcA2 : Complex.cosh A ^ 2 = Complex.sinh A ^ 2 + 1 := by linear_combination hA
  have hcz_exp : Complex.cosh z = Complex.cosh A * Complex.cosh B -
      Complex.sinh A * Complex.sinh B := Complex.cosh_sub A B
  have hcw_exp : Complex.cosh w = Complex.cosh A * Complex.cosh B +
      Complex.sinh A * Complex.sinh B := Complex.cosh_add A B
  field_simp [hcz, hcw]
  have hnum : -2 * a ^ 2 * b * Complex.cosh z * Complex.cosh w - a ^ 4 +
      a ^ 2 * (Complex.cosh w ^ 2 + Complex.cosh z ^ 2) = 0 := by
    rw [hcz_exp, hcw_exp]
    calc -2 * a ^ 2 * b * (Complex.cosh A * Complex.cosh B - Complex.sinh A * Complex.sinh B) *
          (Complex.cosh A * Complex.cosh B + Complex.sinh A * Complex.sinh B) - a ^ 4 +
          a ^ 2 * ((Complex.cosh A * Complex.cosh B + Complex.sinh A * Complex.sinh B) ^ 2 +
            (Complex.cosh A * Complex.cosh B - Complex.sinh A * Complex.sinh B) ^ 2)
        = -2 * a ^ 2 * b * (Complex.cosh A ^ 2 * Complex.cosh B ^ 2 -
            Complex.sinh A ^ 2 * Complex.sinh B ^ 2) - a ^ 4 +
          2 * a ^ 2 * (Complex.cosh A ^ 2 * Complex.cosh B ^ 2 +
            Complex.sinh A ^ 2 * Complex.sinh B ^ 2) := by ring
      _ = -2 * a ^ 2 * b * ((Complex.sinh A ^ 2 + 1) * ((b + 1) / 2) -
            Complex.sinh A ^ 2 * ((b - 1) / 2)) - a ^ 4 +
          2 * a ^ 2 * ((Complex.sinh A ^ 2 + 1) * ((b + 1) / 2) +
            Complex.sinh A ^ 2 * ((b - 1) / 2)) := by rw [hcA2, hcB2, hsB2]
      _ = a ^ 2 * (1 - a ^ 2 - b ^ 2) := by ring
      _ = 0 := by rw [show 1 - a ^ 2 - b ^ 2 = 0 by linear_combination -hab, mul_zero]
  calc I ^ 2 * a ^ 2 * (-(b * Complex.cosh z * Complex.cosh w * (-1 + -1)) -
          I ^ 2 * a ^ 2 - (Complex.cosh z ^ 2 + Complex.cosh w ^ 2))
      = (2 * I ^ 2) * a ^ 2 * b * Complex.cosh z * Complex.cosh w -
          I ^ 4 * a ^ 4 - I ^ 2 * a ^ 2 * (Complex.cosh w ^ 2 + Complex.cosh z ^ 2) := by ring
    _ = -2 * a ^ 2 * b * Complex.cosh z * Complex.cosh w - a ^ 4 +
          a ^ 2 * (Complex.cosh w ^ 2 + Complex.cosh z ^ 2) := by
        rw [show I ^ 4 = (I ^ 2) ^ 2 by ring, Complex.I_sq]; ring
    _ = Complex.cosh z ^ 2 * Complex.cosh w ^ 2 * 0 := by rw [hnum, mul_zero]

/-! ### 5. Linear Eigenvalue Pencil Reduction (Appendix A) -/

/-- Extended 8-component companion differential operator `\mathcal{L}(U, V)` linearizing the
quadratic spectral parameter `\lambda` in the spatial Lax problem `\psi_x = L(U, V, \lambda)\psi`.
Here components `(0, 1)`, `(2, 3)`, `(4, 5)`, `(6, 7)` correspond to `\psi_0 = \lambda\psi`,
`\psi`, `\psi_1 = \lambda^{-1}\psi`, and `\psi_2 = \lambda^{-1}\psi_1`. -/
def companionPencilAction (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) : Fin 8 → ℂ
  | 0 => 2 * starRingEnd ℂ (V x) * w x 1 +
      ((Complex.normSq (V x) : ℂ) - (Complex.normSq (U x) : ℂ)) * w x 2 -
      4 * I * deriv (fun x' ↦ w x' 2) x -
      2 * starRingEnd ℂ (U x) * w x 5 + w x 6
  | 1 => -2 * V x * w x 0 +
      ((Complex.normSq (V x) : ℂ) - (Complex.normSq (U x) : ℂ)) * w x 3 +
      4 * I * deriv (fun x' ↦ w x' 3) x +
      2 * U x * w x 4 + w x 7
  | 2 => w x 0
  | 3 => w x 1
  | 4 => w x 2
  | 5 => w x 3
  | 6 => w x 4
  | 7 => w x 5

@[simp]
theorem companionPencilAction_0 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 0 =
      2 * starRingEnd ℂ (V x) * w x 1 +
        ((Complex.normSq (V x) : ℂ) - (Complex.normSq (U x) : ℂ)) * w x 2 -
        4 * I * deriv (fun x' ↦ w x' 2) x -
        2 * starRingEnd ℂ (U x) * w x 5 + w x 6 :=
  rfl

@[simp]
theorem companionPencilAction_1 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 1 =
      -2 * V x * w x 0 +
        ((Complex.normSq (V x) : ℂ) - (Complex.normSq (U x) : ℂ)) * w x 3 +
        4 * I * deriv (fun x' ↦ w x' 3) x +
        2 * U x * w x 4 + w x 7 :=
  rfl

@[simp]
theorem companionPencilAction_2 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 2 = w x 0 :=
  rfl

@[simp]
theorem companionPencilAction_3 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 3 = w x 1 :=
  rfl

@[simp]
theorem companionPencilAction_4 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 4 = w x 2 :=
  rfl

@[simp]
theorem companionPencilAction_5 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 5 = w x 3 :=
  rfl

@[simp]
theorem companionPencilAction_6 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 6 = w x 4 :=
  rfl

@[simp]
theorem companionPencilAction_7 (U V : ℝ → ℂ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    companionPencilAction U V w x 7 = w x 5 :=
  rfl

/-- Canonical 8-component lift `(\lambda p, \lambda q, p, q, \lambda^{-1} p, \lambda^{-1} q,
\lambda^{-2} p, \lambda^{-2} q)` of a 2-component Lax spinor `(p, q)`. -/
def companionSpinor (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) : Fin 8 → ℂ
  | 0 => lam * p x
  | 1 => lam * q x
  | 2 => p x
  | 3 => q x
  | 4 => lam⁻¹ * p x
  | 5 => lam⁻¹ * q x
  | 6 => lam⁻¹ * (lam⁻¹ * p x)
  | 7 => lam⁻¹ * (lam⁻¹ * q x)

@[simp]
theorem companionSpinor_0 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 0 = lam * p x :=
  rfl

@[simp]
theorem companionSpinor_1 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 1 = lam * q x :=
  rfl

@[simp]
theorem companionSpinor_2 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 2 = p x :=
  rfl

@[simp]
theorem companionSpinor_3 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 3 = q x :=
  rfl

@[simp]
theorem companionSpinor_4 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 4 = lam⁻¹ * p x :=
  rfl

@[simp]
theorem companionSpinor_5 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 5 = lam⁻¹ * q x :=
  rfl

@[simp]
theorem companionSpinor_6 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 6 = lam⁻¹ * (lam⁻¹ * p x) :=
  rfl

@[simp]
theorem companionSpinor_7 (lam : ℂ) (p q : ℝ → ℂ) (x : ℝ) :
    companionSpinor lam p q x 7 = lam⁻¹ * (lam⁻¹ * q x) :=
  rfl

private lemma companion_row0_iff {lam : ℂ} (hlam : lam ≠ 0) (U V p q dp : ℂ) :
    2 * starRingEnd ℂ V * (lam * q) +
        ((Complex.normSq V : ℂ) - (Complex.normSq U : ℂ)) * p -
        4 * I * dp - 2 * starRingEnd ℂ U * (lam⁻¹ * q) + lam⁻¹ * (lam⁻¹ * p) =
      lam * (lam * p) ↔
      dp = laxMatrixL U V lam 0 0 * p + laxMatrixL U V lam 0 1 * q := by
  simp only [laxMatrixL_00, laxMatrixL_01]
  constructor <;> intro h
  · calc
      dp = dp - (I / 4) * (2 * starRingEnd ℂ V * (lam * q) +
          ((Complex.normSq V : ℂ) - (Complex.normSq U : ℂ)) * p -
          4 * I * dp - 2 * starRingEnd ℂ U * (lam⁻¹ * q) +
          lam⁻¹ * (lam⁻¹ * p) - lam * (lam * p)) := by
        rw [sub_eq_zero.mpr h, mul_zero, sub_zero]
      _ = (I / 4 * (lam ^ 2 - 1 / lam ^ 2) +
          I / 4 * ((Complex.normSq U : ℂ) - (Complex.normSq V : ℂ))) * p +
          (-(I * lam / 2) * starRingEnd ℂ V + I / (2 * lam) * starRingEnd ℂ U) * q := by
        field_simp [hlam]
        ring_nf
        rw [Complex.I_sq]
        ring
  · rw [h]
    field_simp [hlam]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma companion_row1_iff {lam : ℂ} (hlam : lam ≠ 0) (U V p q dq : ℂ) :
    -2 * V * (lam * p) +
        ((Complex.normSq V : ℂ) - (Complex.normSq U : ℂ)) * q +
        4 * I * dq + 2 * U * (lam⁻¹ * p) + lam⁻¹ * (lam⁻¹ * q) =
      lam * (lam * q) ↔
      dq = laxMatrixL U V lam 1 0 * p + laxMatrixL U V lam 1 1 * q := by
  simp only [laxMatrixL_10, laxMatrixL_11]
  constructor <;> intro h
  · calc
      dq = dq + (I / 4) * (-2 * V * (lam * p) +
          ((Complex.normSq V : ℂ) - (Complex.normSq U : ℂ)) * q +
          4 * I * dq + 2 * U * (lam⁻¹ * p) +
          lam⁻¹ * (lam⁻¹ * q) - lam * (lam * q)) := by
        rw [sub_eq_zero.mpr h, mul_zero, add_zero]
      _ = (-(I * lam / 2) * V + I / (2 * lam) * U) * p +
          (-(I / 4) * (lam ^ 2 - 1 / lam ^ 2) -
          I / 4 * ((Complex.normSq U : ℂ) - (Complex.normSq V : ℂ))) * q := by
        field_simp [hlam]
        ring_nf
        rw [Complex.I_sq]
        ring
  · rw [h]
    field_simp [hlam]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- For differentiable `(p, q)` and `\lambda \neq 0`, the companion eigenvalue equation
`companionPencilAction U V (companionSpinor lam p q) x = lam • companionSpinor lam p q x`
holds everywhere iff `(p, q)` solves `IsLaxSpectralSolution U V lam p q`. -/
theorem companionPencil_eq_smul_iff {U V : ℝ → ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    {p q : ℝ → ℂ} (hp : ∀ x : ℝ, DifferentiableAt ℝ p x)
    (hq : ∀ x : ℝ, DifferentiableAt ℝ q x) :
    (∀ x : ℝ, companionPencilAction U V (companionSpinor lam p q) x =
      lam • companionSpinor lam p q x) ↔
      IsLaxSpectralSolution U V lam p q := by
  rw [isLaxSpectralSolution_def]
  constructor
  · intro heig x
    refine ⟨hp x, hq x, ?_, ?_⟩
    · have h0 := congrArg (fun v : Fin 8 → ℂ ↦ v 0) (heig x)
      simp only [companionPencilAction_0, companionSpinor_1, companionSpinor_2,
        companionSpinor_5, companionSpinor_6, companionSpinor_0, Pi.smul_apply,
        smul_eq_mul] at h0
      exact (companion_row0_iff hlam (U x) (V x) (p x) (q x) (deriv p x)).mp h0
    · have h1 := congrArg (fun v : Fin 8 → ℂ ↦ v 1) (heig x)
      simp only [companionPencilAction_1, companionSpinor_0, companionSpinor_3,
        companionSpinor_4, companionSpinor_7, companionSpinor_1, Pi.smul_apply,
        smul_eq_mul] at h1
      exact (companion_row1_iff hlam (U x) (V x) (p x) (q x) (deriv q x)).mp h1
  · intro hspec x
    obtain ⟨_, _, hdp, hdq⟩ := hspec x
    ext i
    fin_cases i
    · dsimp [companionPencilAction, companionSpinor]
      exact (companion_row0_iff hlam (U x) (V x) (p x) (q x) (deriv p x)).mpr hdp
    · dsimp [companionPencilAction, companionSpinor]
      exact (companion_row1_iff hlam (U x) (V x) (p x) (q x) (deriv q x)).mpr hdq
    · simp [Pi.smul_apply, smul_eq_mul]
    · simp [Pi.smul_apply, smul_eq_mul]
    · simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hlam]
    · simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hlam]
    · simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hlam]
    · simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hlam]

/-- Exact equivalence between the spatial Lax spectral system `IsLaxSpectralSolution U V lam p q`
and existence of an 8-component eigenfunction `w` of `companionPencilAction U V` with
middle entries `(w x 2, w x 3) = (p x, q x)`. -/
theorem companionPencil_exists_iff {U V : ℝ → ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    (p q : ℝ → ℂ) :
    IsLaxSpectralSolution U V lam p q ↔
      ∃ w : ℝ → Fin 8 → ℂ,
        (∀ x : ℝ, w x 2 = p x ∧ w x 3 = q x) ∧
        (∀ x : ℝ, DifferentiableAt ℝ (fun x' ↦ w x' 2) x ∧
          DifferentiableAt ℝ (fun x' ↦ w x' 3) x) ∧
        (∀ x : ℝ, companionPencilAction U V w x = lam • w x) := by
  constructor
  · intro hspec
    have hp : ∀ x : ℝ, DifferentiableAt ℝ p x :=
      fun x ↦ ((isLaxSpectralSolution_def _ _ _ _ _).mp hspec x).1
    have hq : ∀ x : ℝ, DifferentiableAt ℝ q x :=
      fun x ↦ ((isLaxSpectralSolution_def _ _ _ _ _).mp hspec x).2.1
    refine ⟨companionSpinor lam p q, fun _ ↦ ⟨rfl, rfl⟩, fun x ↦ ⟨hp x, hq x⟩, ?_⟩
    exact (companionPencil_eq_smul_iff hlam hp hq).mpr hspec
  · rintro ⟨w, hw23, hdiff, heig⟩
    have hw2_fn : (fun x' ↦ w x' 2) = p := funext fun x ↦ (hw23 x).1
    have hw3_fn : (fun x' ↦ w x' 3) = q := funext fun x ↦ (hw23 x).2
    have hp : ∀ x : ℝ, DifferentiableAt ℝ p x := by
      rw [← hw2_fn]
      exact fun x ↦ (hdiff x).1
    have hq : ∀ x : ℝ, DifferentiableAt ℝ q x := by
      rw [← hw3_fn]
      exact fun x ↦ (hdiff x).2
    have hw_eq : w = companionSpinor lam p q := by
      ext x i
      have h2 := congrArg (fun v : Fin 8 → ℂ ↦ v 2) (heig x)
      have h3 := congrArg (fun v : Fin 8 → ℂ ↦ v 3) (heig x)
      have h4 := congrArg (fun v : Fin 8 → ℂ ↦ v 4) (heig x)
      have h5 := congrArg (fun v : Fin 8 → ℂ ↦ v 5) (heig x)
      have h6 := congrArg (fun v : Fin 8 → ℂ ↦ v 6) (heig x)
      have h7 := congrArg (fun v : Fin 8 → ℂ ↦ v 7) (heig x)
      simp only [companionPencilAction_2, companionPencilAction_3, companionPencilAction_4,
        companionPencilAction_5, companionPencilAction_6, companionPencilAction_7,
        Pi.smul_apply, smul_eq_mul, (hw23 x).1, (hw23 x).2] at h2 h3 h4 h5 h6 h7
      have hw0 : w x 0 = lam * p x := h2
      have hw1 : w x 1 = lam * q x := h3
      have hw4 : w x 4 = lam⁻¹ * p x := by rw [h4, inv_mul_cancel_left₀ hlam]
      have hw5 : w x 5 = lam⁻¹ * q x := by rw [h5, inv_mul_cancel_left₀ hlam]
      have hw6 : w x 6 = lam⁻¹ * (lam⁻¹ * p x) := by
        calc
          w x 6 = lam⁻¹ * (lam * w x 6) := (inv_mul_cancel_left₀ hlam _).symm
          _ = lam⁻¹ * w x 4 := by rw [← h6]
          _ = lam⁻¹ * (lam⁻¹ * p x) := by rw [hw4]
      have hw7 : w x 7 = lam⁻¹ * (lam⁻¹ * q x) := by
        calc
          w x 7 = lam⁻¹ * (lam * w x 7) := (inv_mul_cancel_left₀ hlam _).symm
          _ = lam⁻¹ * w x 5 := by rw [← h7]
          _ = lam⁻¹ * (lam⁻¹ * q x) := by rw [hw5]
      fin_cases i
      · exact hw0
      · exact hw1
      · exact (hw23 x).1
      · exact (hw23 x).2
      · exact hw4
      · exact hw5
      · exact hw6
      · exact hw7
    rw [hw_eq] at heig
    exact (companionPencil_eq_smul_iff hlam hp hq).mp heig

/-- Floquet-Bloch 8-component differential operator at quasimomentum `\mu \in \mathbb{R}`
under the zero-momentum reduction `|V|^2 = |U|^2`. -/
def floquetPencilAction (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) : Fin 8 → ℂ
  | 0 => 2 * starRingEnd ℂ (V x) * w x 1 -
      4 * I * (deriv (fun x' ↦ w x' 2) x + I * (mu : ℂ) * w x 2) -
      2 * starRingEnd ℂ (U x) * w x 5 + w x 6
  | 1 => -2 * V x * w x 0 +
      4 * I * (deriv (fun x' ↦ w x' 3) x + I * (mu : ℂ) * w x 3) +
      2 * U x * w x 4 + w x 7
  | 2 => w x 0
  | 3 => w x 1
  | 4 => w x 2
  | 5 => w x 3
  | 6 => w x 4
  | 7 => w x 5

@[simp]
theorem floquetPencilAction_0 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 0 =
      2 * starRingEnd ℂ (V x) * w x 1 -
        4 * I * (deriv (fun x' ↦ w x' 2) x + I * (mu : ℂ) * w x 2) -
        2 * starRingEnd ℂ (U x) * w x 5 + w x 6 :=
  rfl

@[simp]
theorem floquetPencilAction_1 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 1 =
      -2 * V x * w x 0 +
        4 * I * (deriv (fun x' ↦ w x' 3) x + I * (mu : ℂ) * w x 3) +
        2 * U x * w x 4 + w x 7 :=
  rfl

@[simp]
theorem floquetPencilAction_2 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 2 = w x 0 :=
  rfl

@[simp]
theorem floquetPencilAction_3 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 3 = w x 1 :=
  rfl

@[simp]
theorem floquetPencilAction_4 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 4 = w x 2 :=
  rfl

@[simp]
theorem floquetPencilAction_5 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 5 = w x 3 :=
  rfl

@[simp]
theorem floquetPencilAction_6 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 6 = w x 4 :=
  rfl

@[simp]
theorem floquetPencilAction_7 (U V : ℝ → ℂ) (mu : ℝ) (w : ℝ → Fin 8 → ℂ) (x : ℝ) :
    floquetPencilAction U V mu w x 7 = w x 5 :=
  rfl

private lemma hasDerivAt_exp_I_mul (mu x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ Complex.exp (I * (mu : ℂ) * (x' : ℂ)))
      (I * (mu : ℂ) * Complex.exp (I * (mu : ℂ) * (x : ℂ))) x := by
  have hofReal : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hlin : HasDerivAt (fun x' : ℝ ↦ I * (mu : ℂ) * (x' : ℂ)) (I * (mu : ℂ)) x := by
    simpa using hofReal.const_mul (I * (mu : ℂ))
  simpa [mul_comm] using hlin.cexp

/-- Under `|V(x)|^2 = |U(x)|^2`, Bloch modulation `w(x) \mapsto e^{i\mu x} w(x)` intertwines
`floquetPencilAction U V mu` with `companionPencilAction U V`. -/
theorem floquetPencil_eq_companionPencil {U V : ℝ → ℂ}
    (hmom : ∀ x : ℝ, Complex.normSq (V x) = Complex.normSq (U x))
    (mu : ℝ) (w : ℝ → Fin 8 → ℂ) {x : ℝ}
    (hw2 : DifferentiableAt ℝ (fun x' ↦ w x' 2) x)
    (hw3 : DifferentiableAt ℝ (fun x' ↦ w x' 3) x) :
    companionPencilAction U V
        (fun x' i ↦ Complex.exp (I * (mu : ℂ) * (x' : ℂ)) * w x' i) x =
      Complex.exp (I * (mu : ℂ) * (x : ℂ)) • floquetPencilAction U V mu w x := by
  set bl : ℝ → ℂ := fun x' ↦ Complex.exp (I * (mu : ℂ) * (x' : ℂ))
  have hd2 : HasDerivAt (fun x' : ℝ ↦ bl x' * w x' 2)
      ((I * (mu : ℂ) * bl x) * w x 2 + bl x * deriv (fun x' ↦ w x' 2) x) x :=
    (hasDerivAt_exp_I_mul mu x).mul hw2.hasDerivAt
  have hd3 : HasDerivAt (fun x' : ℝ ↦ bl x' * w x' 3)
      ((I * (mu : ℂ) * bl x) * w x 3 + bl x * deriv (fun x' ↦ w x' 3) x) x :=
    (hasDerivAt_exp_I_mul mu x).mul hw3.hasDerivAt
  have hdiff : (Complex.normSq (V x) : ℂ) - (Complex.normSq (U x) : ℂ) = 0 := by
    rw [hmom x, sub_self]
  ext i
  fin_cases i
  · dsimp [companionPencilAction, floquetPencilAction, bl]
    simp only [hdiff, zero_mul, add_zero]
    rw [hd2.deriv]
    ring
  · dsimp [companionPencilAction, floquetPencilAction, bl]
    simp only [hdiff, zero_mul, add_zero]
    rw [hd3.deriv]
    ring
  · simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul]

/-- Exact Floquet-Bloch equivalence under the zero-momentum condition `|V|^2 = |U|^2`:
a Bloch-modulated pair `(p(x) e^{i\mu x}, q(x) e^{i\mu x})` solves the spatial Lax spectral
system at `\lambda \neq 0` iff there exists an 8-component eigenfunction `w` of
`floquetPencilAction U V mu` at `\lambda` with middle entries `(w x 2, w x 3) = (p x, q x)`. -/
theorem floquetPencil_exists_iff {U V : ℝ → ℂ}
    (hmom : ∀ x : ℝ, Complex.normSq (V x) = Complex.normSq (U x))
    (mu : ℝ) {lam : ℂ} (hlam : lam ≠ 0) (p q : ℝ → ℂ) :
    IsLaxSpectralSolution U V lam
        (fun x ↦ p x * Complex.exp (I * (mu : ℂ) * (x : ℂ)))
        (fun x ↦ q x * Complex.exp (I * (mu : ℂ) * (x : ℂ))) ↔
      ∃ w : ℝ → Fin 8 → ℂ,
        (∀ x : ℝ, w x 2 = p x ∧ w x 3 = q x) ∧
        (∀ x : ℝ, DifferentiableAt ℝ (fun x' ↦ w x' 2) x ∧
          DifferentiableAt ℝ (fun x' ↦ w x' 3) x) ∧
        (∀ x : ℝ, floquetPencilAction U V mu w x = lam • w x) := by
  rw [companionPencil_exists_iff hlam]
  set bl : ℝ → ℂ := fun x' ↦ Complex.exp (I * (mu : ℂ) * (x' : ℂ))
  have hbl_ne : ∀ x : ℝ, bl x ≠ 0 := fun x ↦ Complex.exp_ne_zero _
  constructor
  · rintro ⟨W, hW23, hWdiff, hWeig⟩
    refine ⟨fun x i ↦ (bl x)⁻¹ * W x i, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨h2, h3⟩ := hW23 x
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [h2, mul_comm (p x) (bl x), inv_mul_cancel_left₀ (hbl_ne x)]
      · rw [h3, mul_comm (q x) (bl x), inv_mul_cancel_left₀ (hbl_ne x)]
    · intro x
      have hinv_diff : DifferentiableAt ℝ (fun x' ↦ (bl x')⁻¹) x :=
        (hasDerivAt_exp_I_mul mu x).differentiableAt.inv (hbl_ne x)
      exact ⟨hinv_diff.mul (hWdiff x).1, hinv_diff.mul (hWdiff x).2⟩
    · intro x
      have hinv_diff : DifferentiableAt ℝ (fun x' ↦ (bl x')⁻¹) x :=
        (hasDerivAt_exp_I_mul mu x).differentiableAt.inv (hbl_ne x)
      have hw2 : DifferentiableAt ℝ (fun x' ↦ (bl x')⁻¹ * W x' 2) x :=
        hinv_diff.mul (hWdiff x).1
      have hw3 : DifferentiableAt ℝ (fun x' ↦ (bl x')⁻¹ * W x' 3) x :=
        hinv_diff.mul (hWdiff x).2
      have hinter := floquetPencil_eq_companionPencil hmom mu
        (fun x' i ↦ (bl x')⁻¹ * W x' i) hw2 hw3
      have hW_lift : (fun x' i ↦ bl x' * ((bl x')⁻¹ * W x' i)) = W := by
        ext x' i
        exact mul_inv_cancel_left₀ (hbl_ne x') (W x' i)
      rw [hW_lift, hWeig x] at hinter
      ext i
      have hi := congrArg (fun v : Fin 8 → ℂ ↦ (bl x)⁻¹ * v i) hinter
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [inv_mul_cancel_left₀ (hbl_ne x)] at hi
      rw [← hi]
      ring
  · rintro ⟨w, hw23, hwdiff, hweig⟩
    refine ⟨fun x i ↦ bl x * w x i, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨h2, h3⟩ := hw23 x
      dsimp only
      exact ⟨by rw [h2, mul_comm], by rw [h3, mul_comm]⟩
    · intro x
      have hbl_diff : DifferentiableAt ℝ bl x := (hasDerivAt_exp_I_mul mu x).differentiableAt
      exact ⟨hbl_diff.mul (hwdiff x).1, hbl_diff.mul (hwdiff x).2⟩
    · intro x
      have hinter := floquetPencil_eq_companionPencil hmom mu w (hwdiff x).1 (hwdiff x).2
      dsimp only [bl] at hinter ⊢
      rw [hinter, hweig x]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

end Papers.arxiv_2409_02755

end
