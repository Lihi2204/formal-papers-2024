module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Nonlinear integral
   extension of PID control with improved convergence of perturbed second-order dynamic
   systems", arXiv:2404.02502 (v3), https://arxiv.org/abs/2404.02502. Original paper copyright
   (c) 2025 Michael Ruderman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.FrequencyResponse

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.KalmanYakubovichPopov
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Preliminaries: Linear PID Closed-Loop Realization and Time-Varying Circle Criterion

This module formalizes Section 2 of Michael Ruderman,
*Nonlinear integral extension of PID control with improved convergence of perturbed second-order
dynamic systems* (`arXiv:2404.02502v3`):

1. **State-space realization of the PID-controlled double integrator** (Section 2.1,
   eqs. (1)–(4), (10)): `pidMatrix`, `pidInputVec`, `pidOutputVec`, characteristic
   polynomial `charpoly_pidMatrix` ($s^3 + a s^2 + b s + c$), Routh–Hurwitz stability
   equivalence `isHurwitzStable_pidMatrix_iff` ($c < a b$ for $a, b, c > 0$), controllability and
   observability (`isControllable_pidMatrix`, `isObservable_pidMatrix`), transfer function
   `sisoTransferFun_pidMatrix`, frequency response `sisoFreqResp_pidMatrix`, and global
   exponential disturbance rejection for constant perturbations
   `linearPid_const_disturbance_exp_conv`.
2. **Circle criterion for time-varying sector nonlinearities** (Section 2.2,
   Theorem 1, eqs. (5)–(7)): sector predicate `InSectorZeroK` on $[0, k]$
   and `circle_criterion_timeVarying_sector` establishing uniform Lyapunov stability, quadratic
   Lyapunov decay, and global exponential convergence to the origin.

## Main declarations

- `pidMatrix`, `pidInputVec`, `pidOutputVec`, `pidInputMat`, `pidOutputMat`.
- `charpoly_pidMatrix`, `isHurwitzStable_pidMatrix_iff`, `isControllable_pidMatrix`,
  `isObservable_pidMatrix`.
- `sisoTransferFun_pidMatrix`, `sisoFreqResp_pidMatrix`, `re_sisoFreqResp_pidMatrix`.
- `linearPid_const_disturbance_exp_conv`.
- `InSectorZeroK`, `circle_criterion_timeVarying_sector`,
  `circle_criterion_pid_ground_witness`.

## Source correspondence

- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 2.1, eqs. (1)–(4):
  `pidMatrix`, `charpoly_pidMatrix`, `isHurwitzStable_pidMatrix_iff`,
  `linearPid_const_disturbance_exp_conv`.
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 2.2, eqs. (5)–(7), Theorem 1:
  `InSectorZeroK`, `circle_criterion_timeVarying_sector` (in eq. (6), the source writes
  $H(s) = C(sI - A)^{-1} + D$ omitting $B$; eq. (13) uses the standard SISO formula
  $H(s) = C(sI - A)^{-1} B$ with $D = 0$, formalized via `Matrix.sisoTransferFun` and
  `Matrix.sisoFreqResp`).
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3.1, eqs. (10), (13):
  `isControllable_pidMatrix`, `isObservable_pidMatrix`, `sisoFreqResp_pidMatrix`.
-/

public section

namespace Papers.arxiv_2404_02502

open Filter Matrix Polynomial Topology

/-! ### 1. State-Space Realization of the Linear PID Closed-Loop System -/

section PidStateSpace

/-- State matrix $A \in \mathbb{R}^{3 \times 3}$ of the linear PID closed-loop double integrator
with state $x = (\int y\,dt, y, \dot{y})^\top$ and gains $a, b, c > 0$ (eqs. (2.1)–(2.3),
(3.1.1)):
$$A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ -c & -b & -a \end{pmatrix}.$$ -/
def pidMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => -c
    | 2, 1 => -b
    | 2, 2 => -a
    | _, _ => 0

/-- Definitional expansion of `pidMatrix`. -/
theorem pidMatrix_def (a b c : ℝ) :
    pidMatrix a b c = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 0 => -c
      | 2, 1 => -b
      | 2, 2 => -a
      | _, _ => 0 := by
  delta pidMatrix; rfl

/-- Entrywise evaluation of `pidMatrix`. -/
@[simp, grind =]
theorem pidMatrix_apply (a b c : ℝ) (i j : Fin 3) :
    pidMatrix a b c i j =
      match i, j with
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 0 => -c
      | 2, 1 => -b
      | 2, 2 => -a
      | _, _ => 0 := by
  delta pidMatrix; rfl

/-- Input vector $B = [0, 0, 1]^\top \in \mathbb{R}^3$ of the Lur'e realization (eq. (3.1.1)). -/
def pidInputVec : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional expansion of `pidInputVec`. -/
theorem pidInputVec_def : pidInputVec = ![0, 0, 1] := by
  delta pidInputVec; rfl

/-- Coordinate values of `pidInputVec`. -/
@[simp, grind =]
theorem pidInputVec_zero : pidInputVec 0 = 0 := by
  delta pidInputVec; rfl

/-- Coordinate values of `pidInputVec`. -/
@[simp, grind =]
theorem pidInputVec_one : pidInputVec 1 = 0 := by
  delta pidInputVec; rfl

/-- Coordinate values of `pidInputVec`. -/
@[simp, grind =]
theorem pidInputVec_two : pidInputVec 2 = 1 := by
  delta pidInputVec; rfl

/-- Output vector $C^\top = [1, 0, 0]^\top \in \mathbb{R}^3$ selecting the integral error
$z = x_1 = \int y\,dt$ (eq. (3.1.1)). -/
def pidOutputVec : Fin 3 → ℝ := ![1, 0, 0]

/-- Definitional expansion of `pidOutputVec`. -/
theorem pidOutputVec_def : pidOutputVec = ![1, 0, 0] := by
  delta pidOutputVec; rfl

/-- Coordinate values of `pidOutputVec`. -/
@[simp, grind =]
theorem pidOutputVec_zero : pidOutputVec 0 = 1 := by
  delta pidOutputVec; rfl

/-- Coordinate values of `pidOutputVec`. -/
@[simp, grind =]
theorem pidOutputVec_one : pidOutputVec 1 = 0 := by
  delta pidOutputVec; rfl

/-- Coordinate values of `pidOutputVec`. -/
@[simp, grind =]
theorem pidOutputVec_two : pidOutputVec 2 = 0 := by
  delta pidOutputVec; rfl

/-- Input matrix $B \in \mathbb{R}^{3 \times 1}$ corresponding to `pidInputVec`. -/
def pidInputMat : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i (_ : Fin 1) ↦ pidInputVec i

/-- Entrywise evaluation of `pidInputMat`. -/
@[simp, grind =]
theorem pidInputMat_apply (i : Fin 3) (j : Fin 1) :
    pidInputMat i j = pidInputVec i := by
  delta pidInputMat; rfl

/-- Output matrix $C \in \mathbb{R}^{1 \times 3}$ corresponding to `pidOutputVec`. -/
def pidOutputMat : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun (_ : Fin 1) j ↦ pidOutputVec j

/-- Entrywise evaluation of `pidOutputMat`. -/
@[simp, grind =]
theorem pidOutputMat_apply (i : Fin 1) (j : Fin 3) :
    pidOutputMat i j = pidOutputVec j := by
  delta pidOutputMat; rfl

/-- Inner product with `pidOutputVec` extracts the first state coordinate $x_0 = \int y\,dt$. -/
@[simp, grind =]
theorem dotProduct_pidOutputVec (x : Fin 3 → ℝ) :
    dotProduct pidOutputVec x = x 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Scalar-vector product with `pidInputVec` places the scalar into the third state coordinate. -/
@[simp, grind =]
theorem smul_pidInputVec (u : ℝ) :
    u • pidInputVec = ![0, 0, u] := by
  ext i
  fin_cases i <;> simp

/-- Action of `pidMatrix a b c` on a state vector $x = (x_0, x_1, x_2)^\top$. -/
@[simp]
theorem pidMatrix_mulVec (a b c : ℝ) (x : Fin 3 → ℝ) :
    pidMatrix a b c *ᵥ x = ![x 1, x 2, -c * x 0 - b * x 1 - a * x 2] := by
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
  · simp [mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Characteristic polynomial of `pidMatrix a b c` is $s^3 + a s^2 + b s + c$ (eq. (2.3)). -/
theorem charpoly_pidMatrix (a b c : ℝ) :
    (pidMatrix a b c).charpoly = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
  rw [Matrix.charpoly_fin_three_eq]
  have htr : (pidMatrix a b c).trace = -a := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hmin : (pidMatrix a b c 0 0 * pidMatrix a b c 1 1 -
      pidMatrix a b c 0 1 * pidMatrix a b c 1 0) +
      (pidMatrix a b c 0 0 * pidMatrix a b c 2 2 -
        pidMatrix a b c 0 2 * pidMatrix a b c 2 0) +
      (pidMatrix a b c 1 1 * pidMatrix a b c 2 2 -
        pidMatrix a b c 1 2 * pidMatrix a b c 2 1) = b := by
    simp
  have hdet : (pidMatrix a b c).det = -c := by
    simp [Matrix.det_fin_three]
  rw [htr, hmin, hdet]
  simp only [map_neg]
  ring

/-- **Routh–Hurwitz stability criterion (eq. (2.4))**: for positive PID gains $a, b, c > 0$,
`pidMatrix a b c` is Hurwitz stable if and only if $c < a b$ (equivalently $a b - c > 0$). -/
theorem isHurwitzStable_pidMatrix_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (pidMatrix a b c).IsHurwitzStable ↔ c < a * b := by
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly (charpoly_pidMatrix a b c)]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨ha, hb, hc, h⟩⟩

private lemma pidInputMat_mulVec (u : Fin 1 → ℝ) :
    pidInputMat *ᵥ u = ![0, 0, u 0] := by
  ext i
  fin_cases i
  · simp [pidInputMat_apply, Matrix.mulVec, dotProduct]
  · simp [pidInputMat_apply, Matrix.mulVec, dotProduct]
  · simp [pidInputMat_apply, Matrix.mulVec, dotProduct]

/-- Controllability of `(pidMatrix a b c, pidInputMat)` for all $a, b, c \in \mathbb{R}$
(Section 3.1, assumption (i) of Theorem 1). -/
theorem isControllable_pidMatrix (a b c : ℝ) :
    Matrix.IsControllable (pidMatrix a b c) pidInputMat := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  intro x₀ x
  let d : Fin 3 → ℝ := x - (pidMatrix a b c ^ 3) *ᵥ x₀
  refine ⟨3, fun k ↦ fun _ ↦
    match k with
    | 0 => d 0
    | 1 => d 1 + a * d 0
    | _ => d 2 + a * d 1 + b * d 0, ?_⟩
  have hpow3 : (pidMatrix a b c ^ 3) *ᵥ x₀ =
      pidMatrix a b c *ᵥ (pidMatrix a b c *ᵥ (pidMatrix a b c *ᵥ x₀)) := by
    rw [pow_succ', sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, pidInputMat_mulVec,
    pidMatrix_mulVec]
  ext i
  fin_cases i
  · simp [d, hpow3, Matrix.vecHead]
  · simp [d, hpow3, Matrix.vecHead, Matrix.vecTail]; ring
  · simp [d, hpow3, Matrix.vecHead, Matrix.vecTail]; ring

/-- Observability of `(pidMatrix a b c, pidOutputMat)` for all $a, b, c \in \mathbb{R}$
(Section 3.1, assumption (i) of Theorem 1). -/
theorem isObservable_pidMatrix (a b c : ℝ) :
    Matrix.IsObservable (pidMatrix a b c) pidOutputMat := by
  rw [Matrix.isObservable_iff_forall_fin]
  intro v hv
  have h0 : pidOutputMat *ᵥ v = 0 := by simpa using hv 0
  have h1 : (pidOutputMat * pidMatrix a b c) *ᵥ v = 0 := by simpa using hv 1
  have h2 : (pidOutputMat * (pidMatrix a b c * pidMatrix a b c)) *ᵥ v = 0 := by
    simpa [sq] using hv 2
  have hc0 := congrFun h0 0
  have hc1 := congrFun h1 0
  have hc2 := congrFun h2 0
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
    pidOutputMat_apply, pidOutputVec_zero, pidOutputVec_one, pidOutputVec_two,
    pidMatrix_apply, Pi.zero_apply] at hc0 hc1 hc2
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith
  · simp; linarith

/-- Denominator polynomial of `(pidMatrix a b c).map Complex.ofRealHom` evaluated at
$s \in \mathbb{C}$. -/
theorem sisoDenomPoly_pidMatrix_eval (a b c : ℝ) (s : ℂ) :
    (Matrix.sisoDenomPoly ((pidMatrix a b c).map Complex.ofRealHom)).eval s =
      s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ) := by
  rw [Matrix.sisoDenomPoly_def, Matrix.charpoly_fin_three_eq]
  have htr : ((pidMatrix a b c).map Complex.ofRealHom).trace = -(a : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hmin : (((pidMatrix a b c).map Complex.ofRealHom) 0 0 *
      ((pidMatrix a b c).map Complex.ofRealHom) 1 1 -
      ((pidMatrix a b c).map Complex.ofRealHom) 0 1 *
      ((pidMatrix a b c).map Complex.ofRealHom) 1 0) +
      (((pidMatrix a b c).map Complex.ofRealHom) 0 0 *
      ((pidMatrix a b c).map Complex.ofRealHom) 2 2 -
      ((pidMatrix a b c).map Complex.ofRealHom) 0 2 *
      ((pidMatrix a b c).map Complex.ofRealHom) 2 0) +
      (((pidMatrix a b c).map Complex.ofRealHom) 1 1 *
      ((pidMatrix a b c).map Complex.ofRealHom) 2 2 -
      ((pidMatrix a b c).map Complex.ofRealHom) 1 2 *
      ((pidMatrix a b c).map Complex.ofRealHom) 2 1) = (b : ℂ) := by
    simp
  have hdet : ((pidMatrix a b c).map Complex.ofRealHom).det = -(c : ℂ) := by
    simp [Matrix.det_fin_three]
  rw [htr, hmin, hdet]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Numerator polynomial of `(pidMatrix a b c, pidInputVec, pidOutputVec)` is identically $1$. -/
theorem sisoNumerPoly_pidMatrix_eval (a b c : ℝ) (s : ℂ) :
    (Matrix.sisoNumerPoly ((pidMatrix a b c).map Complex.ofRealHom)
      (Complex.ofReal ∘ pidInputVec) (Complex.ofReal ∘ pidOutputVec)).eval s = 1 := by
  rw [Matrix.sisoNumerPoly_eval]
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Fin.sum_univ_three,
    pidOutputVec_zero, pidOutputVec_one, pidOutputVec_two, pidInputVec_zero,
    pidInputVec_one, pidInputVec_two, Complex.ofReal_one, Complex.ofReal_zero]
  simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, pidMatrix_apply]
  norm_num

/-- SISO loop transfer function $H(s) = C(sI - A)^{-1} B = (s^3 + a s^2 + b s + c)^{-1}$
(eqs. (2.6), (3.1.4)). -/
theorem sisoTransferFun_pidMatrix (a b c : ℝ) {s : ℂ}
    (hs : s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ) ≠ 0) :
    Matrix.sisoTransferFun ((pidMatrix a b c).map Complex.ofRealHom)
      (Complex.ofReal ∘ pidInputVec) (Complex.ofReal ∘ pidOutputVec) s =
      1 / (s ^ 3 + (a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ)) := by
  have hden : (Matrix.sisoDenomPoly ((pidMatrix a b c).map Complex.ofRealHom)).eval s ≠ 0 := by
    rwa [sisoDenomPoly_pidMatrix_eval]
  rw [Matrix.sisoTransferFun_eq_div _ _ _ hden, sisoNumerPoly_pidMatrix_eval,
    sisoDenomPoly_pidMatrix_eval]

/-- Imaginary-axis denominator nonvanishing for Hurwitz PID gains $a, b, c > 0$, $c < a b$. -/
theorem pid_imag_denom_ne_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : c < a * b) (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (b : ℂ) * (Complex.I * (ω : ℂ)) + (c : ℂ)) ≠ 0 := by
  have hhurw := (isHurwitzStable_pidMatrix_iff ha hb hc).mpr habc
  have hden := Matrix.sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hhurw ω
  have hmap : (pidMatrix a b c).map Complex.ofReal = (pidMatrix a b c).map Complex.ofRealHom := rfl
  rw [hmap, sisoDenomPoly_pidMatrix_eval] at hden
  exact hden

/-- Frequency-response function
$H(j\omega) = -\bigl(a\omega^2 - c + j\omega(\omega^2 - b)\bigr)^{-1}$ (eq. (3.1.4)). -/
theorem sisoFreqResp_pidMatrix {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : c < a * b) (ω : ℝ) :
    Matrix.sisoFreqResp (pidMatrix a b c) pidInputVec pidOutputVec ω =
      -(1 / (((a * ω ^ 2 - c : ℝ) : ℂ) +
        Complex.I * ((ω * (ω ^ 2 - b) : ℝ) : ℂ))) := by
  have hmap : (pidMatrix a b c).map Complex.ofReal = (pidMatrix a b c).map Complex.ofRealHom := rfl
  rw [Matrix.sisoFreqResp_eq_sisoTransferFun, hmap,
    sisoTransferFun_pidMatrix a b c (pid_imag_denom_ne_zero ha hb hc habc ω)]
  have hpoly : (Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (b : ℂ) * (Complex.I * (ω : ℂ)) + (c : ℂ) =
      -(((a * ω ^ 2 - c : ℝ) : ℂ) + Complex.I * ((ω * (ω ^ 2 - b) : ℝ) : ℂ)) := by
    calc (Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
          (b : ℂ) * (Complex.I * (ω : ℂ)) + (c : ℂ)
        = (Complex.I ^ 2) * Complex.I * (ω : ℂ) ^ 3 +
            (a : ℂ) * ((Complex.I ^ 2) * (ω : ℂ) ^ 2) +
            (b : ℂ) * Complex.I * (ω : ℂ) + (c : ℂ) := by ring
      _ = (-1 : ℂ) * Complex.I * (ω : ℂ) ^ 3 +
            (a : ℂ) * ((-1 : ℂ) * (ω : ℂ) ^ 2) +
            (b : ℂ) * Complex.I * (ω : ℂ) + (c : ℂ) := by rw [Complex.I_sq]
      _ = -(((a * ω ^ 2 - c : ℝ) : ℂ) + Complex.I * ((ω * (ω ^ 2 - b) : ℝ) : ℂ)) := by
          push_cast; ring
  rw [hpoly, div_neg]

/-- Real part of $H(j\omega)$ for the linear PID loop transfer function (eqs. (2.7), (3.1.3)). -/
theorem re_sisoFreqResp_pidMatrix {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : c < a * b) (ω : ℝ) :
    (Matrix.sisoFreqResp (pidMatrix a b c) pidInputVec pidOutputVec ω).re =
      (c - a * ω ^ 2) / ((b * ω - ω ^ 3) ^ 2 + (c - a * ω ^ 2) ^ 2) := by
  rw [sisoFreqResp_pidMatrix ha hb hc habc ω, Complex.neg_re, one_div, Complex.inv_re]
  have hre : (((a * ω ^ 2 - c : ℝ) : ℂ) +
      Complex.I * ((ω * (ω ^ 2 - b) : ℝ) : ℂ)).re = a * ω ^ 2 - c := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (((a * ω ^ 2 - c : ℝ) : ℂ) +
      Complex.I * ((ω * (ω ^ 2 - b) : ℝ) : ℂ)).im = ω * (ω ^ 2 - b) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnormSq : Complex.normSq (((a * ω ^ 2 - c : ℝ) : ℂ) +
      Complex.I * ((ω * (ω ^ 2 - b) : ℝ) : ℂ)) =
      (b * ω - ω ^ 3) ^ 2 + (c - a * ω ^ 2) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    ring
  rw [hre, hnormSq, ← neg_div, neg_sub]

/-- **Linear PID global asymptotic stability under constant perturbation (Section 2.1)**:
for $a, b, c > 0$ with $c < a b$ and any constant disturbance $\sigma_0 \in \mathbb{R}$, every
solution $x(t) = (\int y\,dt, y(t), \dot{y}(t))^\top$ of
$\dot{x} = A x + \sigma_0 B$ converges exponentially to $[\sigma_0 / c, 0, 0]^\top$, so
$y(t) \to 0$ and $\dot{y}(t) \to 0$ as $t \to \infty$. -/
theorem linearPid_const_disturbance_exp_conv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : c < a * b) (σ₀ : ℝ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (x : ℝ → Fin 3 → ℝ),
        (∀ t : ℝ, HasDerivAt x (pidMatrix a b c *ᵥ x t + σ₀ • pidInputVec) t) →
        ∀ t : ℝ, 0 ≤ t →
          ‖x t - ![σ₀ / c, 0, 0]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![σ₀ / c, 0, 0]‖ := by
  have hhurw := (isHurwitzStable_pidMatrix_iff ha hb hc).mpr habc
  obtain ⟨K, α, hK, hα, hdecay⟩ := hhurw.exists_exp_decay
  refine ⟨K, α, hK, hα, fun x hx t ht ↦ ?_⟩
  let xEq : Fin 3 → ℝ := ![σ₀ / c, 0, 0]
  have heq : pidMatrix a b c *ᵥ xEq + σ₀ • pidInputVec = 0 := by
    ext i
    fin_cases i
    · simp [xEq, pidMatrix_mulVec, smul_pidInputVec]
    · simp [xEq, pidMatrix_mulVec, smul_pidInputVec]
    · simp [xEq, pidMatrix_mulVec, smul_pidInputVec]
      field_simp [hc.ne']
      ring
  have hdiff : ∀ s : ℝ, HasDerivAt (fun r ↦ x r - xEq)
      (pidMatrix a b c *ᵥ (x s - xEq)) s := by
    intro s
    have hd : HasDerivAt (fun r ↦ x r - xEq)
        (pidMatrix a b c *ᵥ x s + σ₀ • pidInputVec - 0) s :=
      (hx s).sub (hasDerivAt_const s xEq)
    refine hd.congr_deriv ?_
    rw [sub_zero, Matrix.mulVec_sub]
    calc pidMatrix a b c *ᵥ x s + σ₀ • pidInputVec
        = pidMatrix a b c *ᵥ x s + σ₀ • pidInputVec -
            (pidMatrix a b c *ᵥ xEq + σ₀ • pidInputVec) := by rw [heq, sub_zero]
      _ = pidMatrix a b c *ᵥ x s - pidMatrix a b c *ᵥ xEq := by abel
  simpa [xEq] using hdecay t ht (fun r ↦ x r - xEq) hdiff

end PidStateSpace

/-! ### 2. Circle Criterion for Time-Varying Sector Nonlinearities (Theorem 1) -/

section TimeVaryingCircleCriterion

/-- A memoryless time-varying nonlinearity $\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
belongs to the sector $[0, k]$ if $0 \le \phi(z, t) \le k z$ for $z \ge 0$ and
$k z \le \phi(z, t) \le 0$ for $z \le 0$ (Section 2.2, eq. (2.7), assumption (iii)). -/
def InSectorZeroK (k : ℝ) (ϕ : ℝ → ℝ → ℝ) : Prop :=
  ∀ z t : ℝ, (0 ≤ z → 0 ≤ ϕ z t ∧ ϕ z t ≤ k * z) ∧ (z ≤ 0 → k * z ≤ ϕ z t ∧ ϕ z t ≤ 0)

/-- Definitional expansion of `InSectorZeroK`. -/
theorem inSectorZeroK_def (k : ℝ) (ϕ : ℝ → ℝ → ℝ) :
    InSectorZeroK k ϕ =
      ∀ z t : ℝ, (0 ≤ z → 0 ≤ ϕ z t ∧ ϕ z t ≤ k * z) ∧ (z ≤ 0 → k * z ≤ ϕ z t ∧ ϕ z t ≤ 0) := by
  delta InSectorZeroK; rfl

/-- Any sector-$[0, k]$ nonlinearity vanishes at the origin: $\phi(0, t) = 0$. -/
theorem InSectorZeroK.apply_zero {k : ℝ} {ϕ : ℝ → ℝ → ℝ} (hϕ : InSectorZeroK k ϕ) (t : ℝ) :
    ϕ 0 t = 0 := by
  obtain ⟨h0, h1⟩ := (hϕ 0 t).1 le_rfl
  linarith

/-- Product sector bounds $0 \le z \phi(z, t) \le k z^2$ for a sector-$[0, k]$ nonlinearity. -/
theorem InSectorZeroK.mul_mem {k : ℝ} {ϕ : ℝ → ℝ → ℝ} (hϕ : InSectorZeroK k ϕ) (z t : ℝ) :
    0 ≤ z * ϕ z t ∧ z * ϕ z t ≤ k * z ^ 2 := by
  rcases le_total 0 z with hz | hz
  · obtain ⟨h0, h1⟩ := (hϕ z t).1 hz
    refine ⟨mul_nonneg hz h0, ?_⟩
    calc z * ϕ z t ≤ z * (k * z) := mul_le_mul_of_nonneg_left h1 hz
      _ = k * z ^ 2 := by ring
  · obtain ⟨h0, h1⟩ := (hϕ z t).2 hz
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hz h1, ?_⟩
    have hmul : ϕ z t * z ≤ (k * z) * z := mul_le_mul_of_nonpos_right h0 hz
    calc z * ϕ z t = ϕ z t * z := mul_comm _ _
      _ ≤ (k * z) * z := hmul
      _ = k * z ^ 2 := by ring

/-- Passivity sector inequality $0 \le \phi(z, t)(z - k^{-1}\phi(z, t))$ for $0 < k$. -/
theorem InSectorZeroK.passivity_nonneg {k : ℝ} {ϕ : ℝ → ℝ → ℝ} (hϕ : InSectorZeroK k ϕ)
    (hk : 0 < k) (z t : ℝ) :
    0 ≤ ϕ z t * (z - k⁻¹ * ϕ z t) := by
  rcases le_total 0 z with hz | hz
  · obtain ⟨h0, h1⟩ := (hϕ z t).1 hz
    have hinv : k⁻¹ * ϕ z t ≤ z := by
      calc k⁻¹ * ϕ z t ≤ k⁻¹ * (k * z) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk.le)
        _ = z := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    exact mul_nonneg h0 (sub_nonneg.mpr hinv)
  · obtain ⟨h0, h1⟩ := (hϕ z t).2 hz
    have hinv : z ≤ k⁻¹ * ϕ z t := by
      calc z = k⁻¹ * (k * z) := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
        _ ≤ k⁻¹ * ϕ z t := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hk.le)
    exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr hinv)

private lemma quadratic_bounds_pi {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP_pos : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : n → ℝ, c₁ * ‖x‖ ^ 2 ≤ dotProduct x (P *ᵥ x) ∧
        dotProduct x (P *ᵥ x) ≤ c₂ * ‖x‖ ^ 2 := by
  classical
  by_cases hn : IsEmpty n
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · rw [not_isEmpty_iff] at hn
    obtain ⟨a, b, ha_pos, _, hab⟩ := TauCeti.exists_uniform_quadratic_bounds
      (fun _ : Unit ↦ P) continuous_const (fun _ ↦ hP_pos)
    let e : (n → ℝ) → EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm
    have he_norm_sq : ∀ x : n → ℝ, ‖e x‖ ^ 2 = ∑ i : n, ‖x i‖ ^ 2 := fun x ↦ by
      simpa [e] using EuclideanSpace.real_norm_sq_eq (e x)
    have hx_le_e : ∀ x : n → ℝ, ‖x‖ ^ 2 ≤ ‖e x‖ ^ 2 := fun x ↦ by
      have h1 : ‖x‖ ≤ ‖e x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (e x))).mpr fun i ↦ by
          simpa [e] using PiLp.norm_apply_le (e x) i
      exact pow_le_pow_left₀ (norm_nonneg x) h1 2
    have he_le_card : ∀ x : n → ℝ, ‖e x‖ ^ 2 ≤ Fintype.card n * ‖x‖ ^ 2 := fun x ↦ by
      rw [he_norm_sq]
      calc (∑ i : n, ‖x i‖ ^ 2)
          ≤ ∑ _ : n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
        _ = Fintype.card n * ‖x‖ ^ 2 := by simp
    have hb_pos : 0 < b := by
      let x₀ : n → ℝ := fun _ ↦ 1
      have h0 := hab () (e x₀)
      have hnorm : ‖e x₀‖ ^ 2 = (Fintype.card n : ℝ) := by
        rw [he_norm_sq]
        simp [x₀]
      rw [hnorm] at h0
      have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
      nlinarith [h0.1, h0.2]
    refine ⟨a, Fintype.card n * b, ha_pos, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hb_pos,
      fun x ↦ ?_⟩
    have hquad := hab () (e x)
    have hquad_eq : Matrix.toQuadraticForm' P (e x) = dotProduct x (P *ᵥ x) := by
      simp only [e, Matrix.toQuadraticForm'_apply]
      rfl
    rw [hquad_eq] at hquad
    refine ⟨(mul_le_mul_of_nonneg_left (hx_le_e x) ha_pos.le).trans hquad.1, ?_⟩
    have hmul : b * ‖e x‖ ^ 2 ≤ b * (Fintype.card n * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (he_le_card x) hb_pos.le
    linarith [hquad.2]

private lemma le_of_deriv_nonpos_on_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt g (g' s) s)
    (hg_nonpos : ∀ s ∈ Set.Ioo a b, g' s ≤ 0) : g b ≤ g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
    have hnonpos : (g b - g a) / (b - a) ≤ 0 := hslope ▸ hg_nonpos c hc
    have hsub_pos : 0 < b - a := sub_pos.mpr hlt
    have hnum : g b - g a ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact absurd (div_pos hpos hsub_pos) hnonpos.not_gt
    linarith

private lemma exp_decay_of_deriv_le {V V' : ℝ → ℝ} {ε t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hV_cont : ContinuousOn V (Set.Icc t₀ t₁))
    (hV_deriv : ∀ s ∈ Set.Ioo t₀ t₁, HasDerivAt V (V' s) s)
    (hV_ineq : ∀ s ∈ Set.Ioo t₀ t₁, V' s ≤ -ε * V s) :
    V t₁ ≤ Real.exp (-ε * (t₁ - t₀)) * V t₀ := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (ε * s) * V s
  let g' : ℝ → ℝ := fun s ↦ Real.exp (ε * s) * (ε * V s + V' s)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV_cont
  have hg_deriv : ∀ s ∈ Set.Ioo t₀ t₁, HasDerivAt g (g' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (ε * r)) (Real.exp (ε * s) * ε) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul ε).exp
    refine (hexp.mul (hV_deriv s hs)).congr_deriv ?_
    dsimp only [g']
    ring
  have hle : g t₁ ≤ g t₀ :=
    le_of_deriv_nonpos_on_Icc ht₀₁ hg_cont hg_deriv fun s hs ↦
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hV_ineq s hs])
  have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-ε * t₁)).le
  have hL : Real.exp (-ε * t₁) * g t₁ = V t₁ := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    have harg : -ε * t₁ + ε * t₁ = 0 := by ring
    rw [harg, Real.exp_zero, one_mul]
  have hR : Real.exp (-ε * t₁) * g t₀ = Real.exp (-ε * (t₁ - t₀)) * V t₀ := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rwa [hL, hR] at h1

/-- **Circle criterion for time-varying sector nonlinearities (Section 2.2, Theorem 1)**:
for a Hurwitz-stable matrix $A \in \mathbb{R}^{n \times n}$, vectors $B, C \in \mathbb{R}^n$, and
sector bound $k > 0$ satisfying the frequency-domain circle inequality
$\mathrm{Re}\bigl[1 + k\, C(j\omega I - A)^{-1} B\bigr] > 0$ for all $\omega \in \mathbb{R}$
(eq. (7)), there exist a symmetric positive definite Lyapunov matrix $P$ and uniform constants
$\varepsilon, C_1 > 0$ (independent of $\phi$ and $x$) such that:
1. Uniform Lyapunov stability of the origin:
   $\forall \delta_{\mathrm{out}} > 0, \exists \delta_{\mathrm{in}} > 0$ (independent of $\phi$
   and $x$) such that for every sector-$[0, k]$ nonlinearity $\phi$ and forward trajectory $x$ on
   $t \in \mathbb{R}_+$ of $\dot{x}(t) = A x(t) - \phi(C x(t), t) B$,
   $\|x(0)\| < \delta_{\mathrm{in}} \implies \forall t \ge 0, \|x(t)\| < \delta_{\mathrm{out}}$;
2. For every sector-$[0, k]$ nonlinearity $\phi(z, t)$ and every forward trajectory
   $x : \mathbb{R} \to \mathbb{R}^n$ of $\dot{x}(t) = A x(t) - \phi(C x(t), t) B$ ($t \ge 0$):
   - Quadratic Lyapunov decay:
     $x(t_1)^\top P x(t_1) \le e^{-\varepsilon(t_1 - t_0)} x(t_0)^\top P x(t_0)$
     for all $0 \le t_0 \le t_1$;
   - Global exponential decay:
     $\|x(t_1)\| \le C_1 e^{-(\varepsilon/2)(t_1 - t_0)} \|x(t_0)\|$ for all $0 \le t_0 \le t_1$;
   - Global attractivity: $x(t) \to 0$ as $t \to \infty$. -/
theorem circle_criterion_timeVarying_sector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B C : n → ℝ) {k : ℝ} (hk : 0 < k)
    (hfreq : ∀ ω : ℝ, 0 < (1 + (k : ℂ) * Matrix.sisoFreqResp A B C ω).re) :
    ∃ (P : Matrix n n ℝ) (ε C₁ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧
      (∀ δ_out : ℝ, 0 < δ_out → ∃ δ_in : ℝ, 0 < δ_in ∧
        ∀ (ϕ : ℝ → ℝ → ℝ) (x : ℝ → n → ℝ),
          InSectorZeroK k ϕ →
          (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t - ϕ (dotProduct C (x t)) t • B) t) →
          ‖x 0‖ < δ_in → ∀ t : ℝ, 0 ≤ t → ‖x t‖ < δ_out) ∧
      (∀ (ϕ : ℝ → ℝ → ℝ) (x : ℝ → n → ℝ),
        InSectorZeroK k ϕ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t - ϕ (dotProduct C (x t)) t • B) t) →
        (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
          dotProduct (x t₁) (P *ᵥ x t₁) ≤
            Real.exp (-ε * (t₁ - t₀)) * dotProduct (x t₀) (P *ᵥ x t₀)) ∧
        (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
          ‖x t₁‖ ≤ C₁ * Real.exp (-(ε / 2) * (t₁ - t₀)) * ‖x t₀‖) ∧
        Tendsto x atTop (𝓝 0)) := by
  have hfreq' : ∀ ω : ℝ, (Matrix.sisoFreqResp A (-B) C ω).re < k⁻¹ := by
    intro ω
    have h1 := hfreq ω
    have hneg : Matrix.sisoFreqResp A (-B) C ω = -Matrix.sisoFreqResp A B C ω := by
      simp only [Matrix.sisoFreqResp_def]
      have hvec : (Complex.ofReal ∘ (-B)) = -(Complex.ofReal ∘ B) := by
        ext i; simp
      rw [hvec, Matrix.mulVec_neg, dotProduct_neg]
    rw [hneg, Complex.neg_re]
    have hre : (1 + (k : ℂ) * Matrix.sisoFreqResp A B C ω).re =
        1 + k * (Matrix.sisoFreqResp A B C ω).re := by simp
    rw [hre] at h1
    have hlt : -k⁻¹ < (Matrix.sisoFreqResp A B C ω).re := by
      have hmul : -1 < k * (Matrix.sisoFreqResp A B C ω).re := by linarith
      have hdiv := div_lt_div_of_pos_right hmul hk
      rw [mul_div_cancel_left₀ _ hk.ne', neg_div, one_div] at hdiv
      exact hdiv
    linarith
  obtain ⟨P, ε, hP_symm, hP_pos, hε, hkyp⟩ :=
    Matrix.exists_posDef_kyp_of_hurwitz_freq_lt A hA (-B) C hk hfreq'
  obtain ⟨c₁, c₂, hc₁, hc₂, hquad⟩ := quadratic_bounds_pi hP_pos
  let C₁ : ℝ := Real.sqrt (c₂ / c₁)
  have hC₁ : 0 < C₁ := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hlyap : ∀ (ϕ : ℝ → ℝ → ℝ) (x : ℝ → n → ℝ),
      InSectorZeroK k ϕ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t - ϕ (dotProduct C (x t)) t • B) t) →
      ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
        dotProduct (x t₁) (P *ᵥ x t₁) ≤
          Real.exp (-ε * (t₁ - t₀)) * dotProduct (x t₀) (P *ᵥ x t₀) := by
    intro ϕ x hϕ hx t₀ t₁ ht₀ ht₀₁
    let V : ℝ → ℝ := fun s ↦ dotProduct (x s) (P *ᵥ x s)
    let V' : ℝ → ℝ := fun s ↦ 2 * dotProduct (x s) (P *ᵥ (A *ᵥ x s - ϕ (dotProduct C (x s)) s • B))
    have hV_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt V (V' s) s := by
      intro s hs
      have hd := Matrix.hasDerivAt_half_dotProduct_mulVec
        (Matrix.isHermitian_iff_isSymm.mpr hP_symm) (hx s hs)
      have hd2 := hd.const_mul 2
      convert hd2 using 1
      funext r; dsimp only [V]; ring
    have hV_ineq : ∀ s : ℝ, V' s ≤ -ε * V s := by
      intro s
      let u : ℝ := ϕ (dotProduct C (x s)) s
      have hkyp_s := Matrix.dotProduct_kyp_le_neg_mul hP_symm hkyp (x s) u
      have hpass : 0 ≤ 2 * u * (dotProduct C (x s) - k⁻¹ * u) := by
        have hp := hϕ.passivity_nonneg hk (dotProduct C (x s)) s
        dsimp only [u]
        linarith
      have hvec : A *ᵥ x s + u • (-B) = A *ᵥ x s - u • B := by
        rw [smul_neg, sub_eq_add_neg]
      rw [hvec] at hkyp_s
      dsimp only [V', V, u]
      linarith
    exact exp_decay_of_deriv_le ht₀₁
      (fun s hs ↦ (hV_deriv s (ht₀.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hV_deriv s (ht₀.trans hs.1.le)) (fun s _ ↦ hV_ineq s)
  have hexp_norm : ∀ (ϕ : ℝ → ℝ → ℝ) (x : ℝ → n → ℝ),
      InSectorZeroK k ϕ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A *ᵥ x t - ϕ (dotProduct C (x t)) t • B) t) →
      ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
        ‖x t₁‖ ≤ C₁ * Real.exp (-(ε / 2) * (t₁ - t₀)) * ‖x t₀‖ := by
    intro ϕ x hϕ hx t₀ t₁ ht₀ ht₀₁
    have hV := hlyap ϕ x hϕ hx t₀ t₁ ht₀ ht₀₁
    have hlow := (hquad (x t₁)).1
    have hhigh := (hquad (x t₀)).2
    have hc₁_le : c₁ * ‖x t₁‖ ^ 2 ≤
        Real.exp (-ε * (t₁ - t₀)) * (c₂ * ‖x t₀‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hhigh (Real.exp_pos (-ε * (t₁ - t₀))).le
      linarith
    have hsq : ‖x t₁‖ ^ 2 ≤ (C₁ * Real.exp (-(ε / 2) * (t₁ - t₀)) * ‖x t₀‖) ^ 2 := by
      have hdiv : ‖x t₁‖ ^ 2 ≤ (c₂ / c₁) * Real.exp (-ε * (t₁ - t₀)) * ‖x t₀‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hc₁]
        linarith
      refine hdiv.trans_eq ?_
      dsimp only [C₁]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), ← Real.exp_nat_mul]
      ring_nf
    have hnonneg : 0 ≤ C₁ * Real.exp (-(ε / 2) * (t₁ - t₀)) * ‖x t₀‖ := by positivity
    nlinarith [norm_nonneg (x t₁)]
  refine ⟨P, ε, C₁, hP_symm, hP_pos, hε, hC₁, ?_, ?_⟩
  · intro δ_out hδ_out
    refine ⟨δ_out / C₁, div_pos hδ_out hC₁, fun ϕ x hϕ hx hx0 t ht ↦ ?_⟩
    have hexp_le : Real.exp (-(ε / 2) * (t - 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have h1 := hexp_norm ϕ x hϕ hx 0 t le_rfl ht
    have h2 : C₁ * Real.exp (-(ε / 2) * (t - 0)) * ‖x 0‖ ≤ C₁ * ‖x 0‖ := by
      have := mul_le_mul_of_nonneg_left hexp_le hC₁.le
      nlinarith [norm_nonneg (x 0)]
    have h3 : C₁ * ‖x 0‖ < δ_out := by
      have := (lt_div_iff₀' hC₁).mp hx0
      linarith
    linarith
  · intro ϕ x hϕ hx
    refine ⟨hlyap ϕ x hϕ hx, hexp_norm ϕ x hϕ hx, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-(ε / 2) * (t - 0)) * ‖x 0‖) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(ε / 2) * (t - 0)) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ (ε / 2) * t) atTop atTop :=
          Tendsto.const_mul_atTop (half_pos hε) tendsto_id
        have h2 : Tendsto (fun t : ℝ ↦ -((ε / 2) * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp h1
        simpa [sub_zero, neg_mul] using h2
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(ε / 2) * (t - 0))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hmul : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-(ε / 2) * (t - 0)) * ‖x 0‖)
          atTop (𝓝 (C₁ * 0 * ‖x 0‖)) :=
        (hexp0.const_mul C₁).mul_const ‖x 0‖
      simpa using hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with t
      exact norm_nonneg (x t)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hexp_norm ϕ x hϕ hx 0 t le_rfl ht

/-- Direct ground-witness instantiation of `circle_criterion_timeVarying_sector` for the
Hurwitz PID matrix `pidMatrix 2 2 1`, nonzero input vector `pidInputVec`, output vector
`pidOutputVec`, and sector bound `k = 1 > 0`. -/
theorem circle_criterion_pid_ground_witness :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ε C₁ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧
      (∀ δ_out : ℝ, 0 < δ_out → ∃ δ_in : ℝ, 0 < δ_in ∧
        ∀ (ϕ : ℝ → ℝ → ℝ) (x : ℝ → Fin 3 → ℝ),
          InSectorZeroK 1 ϕ →
          (∀ t : ℝ, 0 ≤ t → HasDerivAt x
            (pidMatrix 2 2 1 *ᵥ x t - ϕ (dotProduct pidOutputVec (x t)) t • pidInputVec) t) →
          ‖x 0‖ < δ_in → ∀ t : ℝ, 0 ≤ t → ‖x t‖ < δ_out) ∧
      (∀ (ϕ : ℝ → ℝ → ℝ) (x : ℝ → Fin 3 → ℝ),
        InSectorZeroK 1 ϕ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x
          (pidMatrix 2 2 1 *ᵥ x t - ϕ (dotProduct pidOutputVec (x t)) t • pidInputVec) t) →
        (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
          dotProduct (x t₁) (P *ᵥ x t₁) ≤
            Real.exp (-ε * (t₁ - t₀)) * dotProduct (x t₀) (P *ᵥ x t₀)) ∧
        (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
          ‖x t₁‖ ≤ C₁ * Real.exp (-(ε / 2) * (t₁ - t₀)) * ‖x t₀‖) ∧
        Tendsto x atTop (𝓝 0)) := by
  have hhurw : (pidMatrix 2 2 1).IsHurwitzStable :=
    (isHurwitzStable_pidMatrix_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  refine circle_criterion_timeVarying_sector hhurw pidInputVec pidOutputVec zero_lt_one fun ω ↦ ?_
  have hre : (1 + ((1 : ℝ) : ℂ) *
      Matrix.sisoFreqResp (pidMatrix 2 2 1) pidInputVec pidOutputVec ω).re =
      1 + (1 - 2 * ω ^ 2) / ((2 * ω - ω ^ 3) ^ 2 + (1 - 2 * ω ^ 2) ^ 2) := by
    simp [re_sisoFreqResp_pidMatrix (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2 * 2)]
  rw [hre]
  have hden_eq : (2 * ω - ω ^ 3) ^ 2 + (1 - 2 * ω ^ 2) ^ 2 = ω ^ 6 + 1 := by ring
  rw [hden_eq]
  have hden_pos : 0 < ω ^ 6 + 1 := by positivity
  have hnum_pos : 0 < (ω ^ 6 + 1) + (1 - 2 * ω ^ 2) := by
    rw [show (ω ^ 6 + 1) + (1 - 2 * ω ^ 2) = (ω ^ 2 - 1) ^ 2 * (ω ^ 2 + 2) + ω ^ 2 by ring]
    by_cases hω : ω = 0
    · subst hω; norm_num
    · positivity
  have hdiv := div_pos hnum_pos hden_pos
  have hrewrite : ((ω ^ 6 + 1) + (1 - 2 * ω ^ 2)) / (ω ^ 6 + 1) =
      1 + (1 - 2 * ω ^ 2) / (ω ^ 6 + 1) := by
    rw [add_div, div_self hden_pos.ne']
  linarith

end TimeVaryingCircleCriterion

end Papers.arxiv_2404_02502
