module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   potentials in Wigner-Dunkl quantum mechanics", arXiv:2401.04586 (v1),
   https://arxiv.org/abs/2401.04586. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2401_04586.TridiagonalSpectrum

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exactly and Quasi-Exactly Solvable Radial Oscillators

Formalizes the 3D radial oscillator and its quasi-exactly solvable (QES) sextic extension
from Section 2 of Quesne (2024), `arXiv:2401.04586v1` (`main.tex`
lines 95–136, Eqs. (4)–(8)), under standard Lean axioms:
* Generalized Laguerre eigenfunctions, energies, and `L²` orthogonality for the ES radial
  oscillator (`radialOscHam`, `radialOscEigenfun`, `radialOscEnergy`).
* The QES sextic radial oscillator (`radialQESOscHam`), exponential-polynomial ansatz
  (`radialQESOscAnsatz`), tridiagonal algebraic operator (`radialQESOscPolyOp`), existence of
  `n + 1` strictly ordered nodal eigenstates (`exists_radialQESOsc_eigenstates`), ground-state
  minimality, and explicit `n = 0` and `n = 1` algebraic solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

/-! ### Section 1: Radial Schrödinger Operators and Oscillator Potentials -/

/-- 1D / radial Schrödinger differential operator `-φ''(r) + V(r) φ(r)`. -/
def radialSchrodingerOp (V φ : ℝ → ℝ) (r : ℝ) : ℝ := -deriv (deriv φ) r + V r * φ r
/-- Definitional expansion of `radialSchrodingerOp`. -/
theorem radialSchrodingerOp_def (V φ : ℝ → ℝ) :
    radialSchrodingerOp V φ = fun r ↦ -deriv (deriv φ) r + V r * φ r := by rfl
/-- Pointwise evaluation of `radialSchrodingerOp`. -/
@[simp, grind =] theorem radialSchrodingerOp_apply (V φ : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp V φ r = -deriv (deriv φ) r + V r * φ r := by rfl

/-- ES radial oscillator potential `r² + l(l + 1)/r²` (Eq. (4)). -/
def radialOscPotential (l : ℝ) (r : ℝ) : ℝ := r ^ 2 + l * (l + 1) / r ^ 2
/-- Definitional expansion of `radialOscPotential`. -/
theorem radialOscPotential_def (l : ℝ) :
    radialOscPotential l = fun r ↦ r ^ 2 + l * (l + 1) / r ^ 2 := by rfl
/-- Pointwise evaluation of `radialOscPotential`. -/
@[simp, grind =] theorem radialOscPotential_apply (l r : ℝ) :
    radialOscPotential l r = r ^ 2 + l * (l + 1) / r ^ 2 := by rfl

/-- ES radial oscillator Hamiltonian `H_l` (Eq. (4)). -/
def radialOscHam (l : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialSchrodingerOp (radialOscPotential l) φ r
/-- Definitional expansion of `radialOscHam`. -/
theorem radialOscHam_def (l : ℝ) (φ : ℝ → ℝ) :
    radialOscHam l φ = fun r ↦ radialSchrodingerOp (radialOscPotential l) φ r := by rfl
/-- Expression of `radialOscHam` in terms of `radialSchrodingerOp`. -/
theorem radialOscHam_eq_radialSchrodingerOp (l : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialOscHam l φ r = radialSchrodingerOp (radialOscPotential l) φ r := by rfl
/-- Pointwise evaluation of `radialOscHam`. -/
@[simp, grind =] theorem radialOscHam_apply (l : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialOscHam l φ r = -deriv (deriv φ) r + (r ^ 2 + l * (l + 1) / r ^ 2) * φ r := by rfl

/-- QES radial sextic oscillator potential `H^{(n)}_{a,b,l}` (Eq. (6)). -/
def radialQESOscPotential (a b l : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  a ^ 2 * r ^ 6 + 2 * a * b * r ^ 4 +
    (b ^ 2 - (2 * l + 5 + 4 * (n : ℝ)) * a) * r ^ 2 + l * (l + 1) / r ^ 2
/-- Definitional expansion of `radialQESOscPotential`. -/
theorem radialQESOscPotential_def (a b l : ℝ) (n : ℕ) :
    radialQESOscPotential a b l n = fun r ↦ a ^ 2 * r ^ 6 + 2 * a * b * r ^ 4 +
      (b ^ 2 - (2 * l + 5 + 4 * (n : ℝ)) * a) * r ^ 2 + l * (l + 1) / r ^ 2 := by rfl
/-- Pointwise evaluation of `radialQESOscPotential`. -/
@[simp, grind =] theorem radialQESOscPotential_apply (a b l : ℝ) (n : ℕ) (r : ℝ) :
    radialQESOscPotential a b l n r = a ^ 2 * r ^ 6 + 2 * a * b * r ^ 4 +
      (b ^ 2 - (2 * l + 5 + 4 * (n : ℝ)) * a) * r ^ 2 + l * (l + 1) / r ^ 2 := by rfl

/-- QES radial oscillator Hamiltonian `H^{(n)}_{a,b,l}` (Eq. (6)). -/
def radialQESOscHam (a b l : ℝ) (n : ℕ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialSchrodingerOp (radialQESOscPotential a b l n) φ r
/-- Definitional expansion of `radialQESOscHam`. -/
theorem radialQESOscHam_def (a b l : ℝ) (n : ℕ) (φ : ℝ → ℝ) :
    radialQESOscHam a b l n φ =
      fun r ↦ radialSchrodingerOp (radialQESOscPotential a b l n) φ r := by rfl
/-- Expression of `radialQESOscHam` in terms of `radialSchrodingerOp`. -/
theorem radialQESOscHam_eq_radialSchrodingerOp (a b l : ℝ) (n : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    radialQESOscHam a b l n φ r = radialSchrodingerOp (radialQESOscPotential a b l n) φ r := by
  rfl
/-- Pointwise evaluation of `radialQESOscHam`. -/
@[simp, grind =] theorem radialQESOscHam_apply (a b l : ℝ) (n : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    radialQESOscHam a b l n φ r = -deriv (deriv φ) r + (a ^ 2 * r ^ 6 + 2 * a * b * r ^ 4 +
      (b ^ 2 - (2 * l + 5 + 4 * (n : ℝ)) * a) * r ^ 2 + l * (l + 1) / r ^ 2) * φ r := by rfl

/-- At `a = 0, b = 1`, the QES potential reduces to the ES radial oscillator potential. -/
theorem radialQESOscPotential_zero_one (l : ℝ) (n : ℕ) (r : ℝ) :
    radialQESOscPotential 0 1 l n r = radialOscPotential l r := by
  simp [radialQESOscPotential_apply, radialOscPotential_apply]

/-! ### Section 2: Quartic Exponential Asymptotics and Integrability -/

private lemma rpow_mul_exp_neg_quartic_le {c : ℝ} (hc : 0 < c) (d s : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2) ≤
      Real.exp (d ^ 2 / (2 * c)) * (r ^ s * Real.exp (-(c / 2) * r ^ (4 : ℝ))) := by
  have hsq : 0 ≤ (c / 2) * (r ^ 2 + d / c) ^ 2 := mul_nonneg (half_pos hc).le (sq_nonneg _)
  have hle : -c * r ^ 4 - d * r ^ 2 ≤ -(c / 2) * r ^ (4 : ℝ) + d ^ 2 / (2 * c) := by
    rw [show (r : ℝ) ^ (4 : ℝ) = r ^ 4 from by norm_cast]
    have hid : (c / 2) * (r ^ 2 + d / c) ^ 2 =
        (-(c / 2) * r ^ 4 + d ^ 2 / (2 * c)) - (-c * r ^ 4 - d * r ^ 2) := by
      field_simp [hc.ne']; ring
    linarith
  calc r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2)
      ≤ r ^ s * Real.exp (-(c / 2) * r ^ (4 : ℝ) + d ^ 2 / (2 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Real.rpow_nonneg hr.le s)
    _ = Real.exp (d ^ 2 / (2 * c)) * (r ^ s * Real.exp (-(c / 2) * r ^ (4 : ℝ))) := by
        rw [Real.exp_add]; ring

/-- Decay at `∞` of `r ^ s * exp (-c r⁴ - d r²)` for `0 < c` and arbitrary `s, d : ℝ`. -/
theorem tendsto_rpow_mul_exp_neg_quartic_atTop (s : ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2)) atTop (𝓝 0) := by
  have hlo := rpow_mul_exp_neg_mul_rpow_isLittleO_exp_neg s (p := 4) (by norm_num) (half_pos hc)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1 / 2) (by norm_num)
  have h0 : Tendsto (fun r : ℝ ↦ Real.exp (d ^ 2 / (2 * c)) *
      (r ^ s * Real.exp (-(c / 2) * r ^ (4 : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hlo.tendsto_zero_of_tendsto hexp).const_mul _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.le s) (Real.exp_pos _).le)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ rpow_mul_exp_neg_quartic_le hc d s hr)

/-- Half-line integrability of `r ^ s * exp (-c r⁴ - d r²)` for `-1 < s` and `0 < c`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_quartic {s c : ℝ} (hs : -1 < s) (hc : 0 < c)
    (d : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2)) (Set.Ioi 0) := by
  have hmaj : IntegrableOn (fun r : ℝ ↦ Real.exp (d ^ 2 / (2 * c)) *
      (r ^ s * Real.exp (-(c / 2) * r ^ (4 : ℝ)))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs (by norm_num : (0 : ℝ) < 4)
      (half_pos hc)).const_mul _
  refine hmaj.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le s) (Real.exp_pos _).le)]
  exact rpow_mul_exp_neg_quartic_le hc d s hr

private lemma poly_sq_rpow_mul_exp_eq_sum (s c d : ℝ) (q : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2) * q.eval (r ^ 2) =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i * (r ^ (s + 2 * (i : ℝ)) * Real.exp (-c * r ^ 4 - d * r ^ 2)) := by
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_add hr, Real.rpow_mul hr.le, Real.rpow_two, Real.rpow_natCast]; ring

/-- Decay at `∞` of `r ^ s * exp (-c r⁴ - d r²) * q(r²)` for `0 < c`. -/
theorem tendsto_poly_sq_rpow_mul_exp_neg_quartic_atTop (s : ℝ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) (q : ℝ[X]) :
    Tendsto (fun r : ℝ ↦ r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2) * q.eval (r ^ 2))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun r : ℝ ↦ ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i * (r ^ (s + 2 * (i : ℝ)) * Real.exp (-c * r ^ 4 - d * r ^ 2))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ Finset.range (q.natDegree + 1), (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun i _ ↦ by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_quartic_atTop (s + 2 * (i : ℝ)) hc d).const_mul (q.coeff i)
  exact hsum.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦
    (poly_sq_rpow_mul_exp_eq_sum s c d q hr).symm)

/-- Half-line integrability of `r ^ s * exp (-c r⁴ - d r²) * q(r²)` for `-1 < s`, `0 < c`. -/
theorem integrableOn_Ioi_poly_sq_rpow_mul_exp_neg_quartic {s c : ℝ} (hs : -1 < s) (hc : 0 < c)
    (d : ℝ) (q : ℝ[X]) :
    IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-c * r ^ 4 - d * r ^ 2) * q.eval (r ^ 2))
      (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun r : ℝ ↦ ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i * (r ^ (s + 2 * (i : ℝ)) * Real.exp (-c * r ^ 4 - d * r ^ 2))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun i _ ↦
      (integrableOn_Ioi_rpow_mul_exp_neg_quartic (by linarith [Nat.cast_nonneg (α := ℝ) i]) hc
        d).const_mul (q.coeff i)
  exact hsum.congr_fun (fun r (hr : 0 < r) ↦ (poly_sq_rpow_mul_exp_eq_sum s c d q hr).symm)
    measurableSet_Ioi

/-! ### Section 3: QES Radial Oscillator Ansatz and Polynomial Operator (Eqs. (6)–(8)) -/

/-- Radial QES ansatz `exp (-a/4 r⁴ - b/2 r²) r^(l + 1) q(r²)` (Eq. (8)). -/
def radialQESOscAnsatz (a b l : ℝ) (q : ℝ[X]) (r : ℝ) : ℝ :=
  Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1) * q.eval (r ^ 2)
/-- Definitional expansion of `radialQESOscAnsatz`. -/
theorem radialQESOscAnsatz_def (a b l : ℝ) (q : ℝ[X]) :
    radialQESOscAnsatz a b l q = fun r ↦
      Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1) * q.eval (r ^ 2) := by rfl
/-- Pointwise evaluation of `radialQESOscAnsatz`. -/
@[simp, grind =] theorem radialQESOscAnsatz_apply (a b l : ℝ) (q : ℝ[X]) (r : ℝ) :
    radialQESOscAnsatz a b l q r =
      Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1) * q.eval (r ^ 2) := by rfl

/-- Polynomial differential operator conjugated from `radialQESOscHam a b l n`. -/
def radialQESOscPolyOp (a b l : ℝ) (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun q := -4 * X * q.derivative.derivative +
    (4 * C a * X ^ 2 + 4 * C b * X - C (4 * l + 6)) * q.derivative +
    (C (b * (2 * l + 3)) - 4 * C ((n : ℝ) * a) * X) * q
  map_add' _ _ := by simp only [derivative_add]; ring
  map_smul' _ _ := by simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply]; ring
/-- Definitional expansion of `radialQESOscPolyOp`. -/
theorem radialQESOscPolyOp_def (a b l : ℝ) (n : ℕ) :
    ⇑(radialQESOscPolyOp a b l n) = fun q : ℝ[X] ↦ -4 * X * q.derivative.derivative +
      (4 * C a * X ^ 2 + 4 * C b * X - C (4 * l + 6)) * q.derivative +
      (C (b * (2 * l + 3)) - 4 * C ((n : ℝ) * a) * X) * q := by rfl
/-- Pointwise application of `radialQESOscPolyOp`. -/
@[simp, grind =] theorem radialQESOscPolyOp_apply (a b l : ℝ) (n : ℕ) (q : ℝ[X]) :
    radialQESOscPolyOp a b l n q = -4 * X * q.derivative.derivative +
      (4 * C a * X ^ 2 + 4 * C b * X - (4 * C l + 6)) * q.derivative +
      (C b * (2 * C l + 3) - 4 * (n : ℝ[X]) * C a * X) * q := by
  change -4 * X * q.derivative.derivative +
    (4 * C a * X ^ 2 + 4 * C b * X - C (4 * l + 6)) * q.derivative +
    (C (b * (2 * l + 3)) - 4 * C ((n : ℝ) * a) * X) * q = _
  simp only [map_add, map_mul, map_ofNat, map_natCast]; ring

/-- Smoothness (`C^∞`) of `radialQESOscAnsatz a b l q` on `(0, ∞)`. -/
theorem contDiffOn_top_radialQESOscAnsatz (a b l : ℝ) (q : ℝ[X]) :
    ContDiffOn ℝ ∞ (radialQESOscAnsatz a b l q) (Set.Ioi 0) := by
  have hexp : ContDiff ℝ ∞ (fun r : ℝ ↦ Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2)) :=
    ((contDiff_const.mul (contDiff_id.pow 4)).sub (contDiff_const.mul (contDiff_id.pow 2))).exp
  have hrpow : ContDiffOn ℝ ∞ (fun r : ℝ ↦ r ^ (l + 1)) (Set.Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr
  have hpoly : ContDiff ℝ ∞ (fun r : ℝ ↦ q.eval (r ^ 2)) := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simpa only [eval_add] using hp₁.add hp₂
    | monomial m c =>
      simp only [eval_monomial, ← pow_mul]
      exact contDiff_const.mul (contDiff_id.pow (2 * m))
  exact ((hexp.contDiffOn.mul hrpow).mul hpoly.contDiffOn).congr fun _ _ ↦ rfl

/-- `C²` regularity of `radialQESOscAnsatz a b l q` on `(0, ∞)`. -/
theorem contDiffOn_radialQESOscAnsatz (a b l : ℝ) (q : ℝ[X]) :
    ContDiffOn ℝ 2 (radialQESOscAnsatz a b l q) (Set.Ioi 0) :=
  (contDiffOn_top_radialQESOscAnsatz a b l q).of_le (by norm_num)

private lemma hasDerivAt_exp_quartic (a b r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-a / 4 * t ^ 4 - b / 2 * t ^ 2))
      ((-a * r ^ 3 - b * r) * Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -a / 4 * t ^ 4 - b / 2 * t ^ 2) (-a * r ^ 3 - b * r) r :=
    (((hasDerivAt_pow 4 r).const_mul (-a / 4)).sub
      ((hasDerivAt_pow 2 r).const_mul (b / 2))).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_poly_sq (q : ℝ[X]) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ q.eval (t ^ 2)) (2 * r * q.derivative.eval (r ^ 2)) r := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  simpa [Function.comp_def, mul_comm] using (q.hasDerivAt (r ^ 2)).comp r h2

private lemma hasDerivAt_radialQESOscAnsatz (a b l : ℝ) (q : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialQESOscAnsatz a b l q) (Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ l *
      ((-a * r ^ 4 - b * r ^ 2 + (l + 1)) * q.eval (r ^ 2) +
        2 * r ^ 2 * q.derivative.eval (r ^ 2))) r := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (l + 1)) ((l + 1) * r ^ l) r := by
    simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (x := r) (p := l + 1) (Or.inl hr.ne')
  refine (((hasDerivAt_exp_quartic a b r).mul hrpow).mul (hasDerivAt_poly_sq q r)).congr_deriv ?_
  have hr1 : r ^ (l + 1) = r * r ^ l := by rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
  simp only [Pi.mul_apply]; rw [hr1]; ring

/-- First derivative of `radialQESOscAnsatz a b l q` at `r > 0`. -/
theorem deriv_radialQESOscAnsatz (a b l : ℝ) (q : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    deriv (radialQESOscAnsatz a b l q) r = Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ l *
      ((-a * r ^ 4 - b * r ^ 2 + (l + 1)) * q.eval (r ^ 2) +
        2 * r ^ 2 * q.derivative.eval (r ^ 2)) :=
  (hasDerivAt_radialQESOscAnsatz a b l q hr).deriv

/-- Action of `radialQESOscHam` on `radialQESOscAnsatz` for `r > 0` (Eqs. (6)–(8)). -/
theorem radialQESOscHam_radialQESOscAnsatz (a b l : ℝ) (n : ℕ) (q : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    radialQESOscHam a b l n (radialQESOscAnsatz a b l q) r =
      Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1) *
        (radialQESOscPolyOp a b l n q).eval (r ^ 2) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-a / 4 * t ^ 4 - b / 2 * t ^ 2)
  let G : ℝ → ℝ := fun t ↦
    (-a * t ^ 4 - b * t ^ 2 + (l + 1)) * q.eval (t ^ 2) + 2 * t ^ 2 * q.derivative.eval (t ^ 2)
  have hev : deriv (radialQESOscAnsatz a b l q) =ᶠ[𝓝 r] fun t ↦ E t * t ^ l * G t :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hr) fun t ht ↦ deriv_radialQESOscAnsatz a b l q ht
  have hrl0 : r ^ l = r * r ^ (l - 1) := by
    rw [show r * r ^ (l - 1) = r ^ (1 : ℝ) * r ^ (l - 1) by simp, ← Real.rpow_add hr]
    congr 1; ring
  have hrl1 : r ^ (l + 1) = r ^ 2 * r ^ (l - 1) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr]; congr 1; ring
  have hd_F : HasDerivAt (fun t : ℝ ↦ E t * t ^ l)
      (E r * r ^ (l - 1) * (-a * r ^ 4 - b * r ^ 2 + l)) r := by
    refine ((hasDerivAt_exp_quartic a b r).mul
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))).congr_deriv ?_
    rw [hrl0]; ring
  have hd_G : HasDerivAt G (2 * r * ((-2 * a * r ^ 2 - b) * q.eval (r ^ 2) +
      (-a * r ^ 4 - b * r ^ 2 + l + 3) * q.derivative.eval (r ^ 2) +
      2 * r ^ 2 * q.derivative.derivative.eval (r ^ 2))) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 4 - b * t ^ 2 + (l + 1))
        (-4 * a * r ^ 3 - 2 * b * r) r :=
      ((((hasDerivAt_pow 4 r).const_mul (-a)).sub
        ((hasDerivAt_pow 2 r).const_mul b)).add_const (l + 1)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * r) r :=
      ((hasDerivAt_pow 2 r).const_mul 2).congr_deriv (by ring)
    exact ((h1.mul (hasDerivAt_poly_sq q r)).add
      (h2.mul (hasDerivAt_poly_sq q.derivative r))).congr_deriv (by ring)
  have hmul : HasDerivAt (fun t ↦ E t * t ^ l * G t)
      (E r * r ^ (l - 1) * (-a * r ^ 4 - b * r ^ 2 + l) * G r +
        E r * r ^ l * (2 * r * ((-2 * a * r ^ 2 - b) * q.eval (r ^ 2) +
          (-a * r ^ 4 - b * r ^ 2 + l + 3) * q.derivative.eval (r ^ 2) +
          2 * r ^ 2 * q.derivative.derivative.eval (r ^ 2)))) r :=
    (hd_F.mul hd_G).congr_deriv rfl
  rw [radialQESOscHam_apply, radialQESOscAnsatz_apply, hev.deriv_eq, hmul.deriv]
  simp only [radialQESOscPolyOp_apply, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X,
    eval_pow, eval_ofNat, eval_natCast, G, E]
  rw [hrl1, hrl0]; have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'; field_simp [hr2]; ring

/-- Polynomial-ansatz eigenvalue equivalence on `(0, ∞)`. -/
theorem radialQESOscHam_radialQESOscAnsatz_iff_polyOp (a b l : ℝ) (n : ℕ) (q : ℝ[X]) (E' : ℝ) :
    (∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l q) r =
        E' * radialQESOscAnsatz a b l q r) ↔
      radialQESOscPolyOp a b l n q = C E' * q := by
  refine ⟨fun h ↦ sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ?_), fun h r hr ↦ ?_⟩
  · refine Set.Ioi_infinite (0 : ℝ) |>.mono fun u hu ↦ ?_
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have h1 := h (Real.sqrt u) hs
    rw [radialQESOscHam_radialQESOscAnsatz a b l n q hs, radialQESOscAnsatz_apply,
      Real.sq_sqrt (le_of_lt hu)] at h1
    have hpre : Real.exp (-a / 4 * (Real.sqrt u) ^ 4 - b / 2 * u) *
        (Real.sqrt u) ^ (l + 1) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hs _).ne'
    have hev : (radialQESOscPolyOp a b l n q).eval u = E' * q.eval u :=
      mul_left_cancel₀ hpre (by linear_combination h1)
    change (radialQESOscPolyOp a b l n q - C E' * q).eval u = 0
    rw [eval_sub, eval_mul, eval_C, hev, sub_self]
  · rw [radialQESOscHam_radialQESOscAnsatz a b l n q hr, h, eval_mul, eval_C,
      radialQESOscAnsatz_apply]; ring

/-- Tridiagonal action of `radialQESOscPolyOp a b l n` on `X ^ j` (Eq. (8)). -/
theorem radialQESOscPolyOp_monomial (a b l : ℝ) (n j : ℕ) :
    radialQESOscPolyOp a b l n (X ^ j) =
      C (4 * a * ((j : ℝ) - n)) * X ^ (j + 1) +
      C (b * (4 * (j : ℝ) + 2 * l + 3)) * X ^ j +
      C (-4 * (j : ℝ) * ((j : ℝ) + l + 1 / 2)) * X ^ (j - 1) := by
  rw [radialQESOscPolyOp_apply, show (-4 : ℝ) * (j : ℝ) * ((j : ℝ) + l + 1 / 2) =
    -4 * (j : ℝ) ^ 2 - 4 * (j : ℝ) * l - 2 * (j : ℝ) by ring]
  rcases j with _ | _ | k
  · simp only [pow_zero, derivative_one, mul_zero, add_zero, zero_mul, Nat.cast_zero, zero_sub,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, zero_add, Nat.zero_sub,
      map_zero, map_mul, map_add, map_sub, map_neg, map_ofNat, map_natCast]; ring
  · simp only [zero_add, pow_one, derivative_X, derivative_one, mul_zero, Nat.cast_one, one_pow,
      mul_one, tsub_self, pow_zero, map_sub, map_add, map_mul, map_neg, map_ofNat, map_one,
      map_natCast]; ring
  · have h1 : (X ^ (k + 2) : ℝ[X]).derivative = C ((k : ℝ) + 2) * X ^ (k + 1) := by
      rw [derivative_X_pow]; push_cast; simp only [map_add, map_natCast, map_ofNat]
    have h2 : (X ^ (k + 2) : ℝ[X]).derivative.derivative =
        C (((k : ℝ) + 2) * ((k : ℝ) + 1)) * X ^ k := by
      rw [h1, derivative_C_mul_X_pow]; push_cast
      simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
    rw [h2, h1, show k + 2 - 1 = k + 1 by omega]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_one, map_natCast]
    rw [show (X : ℝ[X]) ^ (k + 2 + 1) = X ^ 3 * X ^ k by ring,
      show (X : ℝ[X]) ^ (k + 2) = X ^ 2 * X ^ k by ring,
      show (X : ℝ[X]) ^ (k + 1) = X * X ^ k by ring]
    push_cast; ring

/-! ### Section 4: Exactly Solvable Radial Oscillator (Eqs. (4)–(5)) -/

/-- ES radial oscillator eigenfunction `φ^{(l)}_k(r)` (Eq. (5)). -/
def radialOscEigenfun (l : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * r ^ 2) * r ^ (l + 1) *
    (Polynomial.genLaguerre ℝ (l + 1 / 2) k).eval (r ^ 2)
/-- Definitional expansion of `radialOscEigenfun`. -/
theorem radialOscEigenfun_def (l : ℝ) (k : ℕ) :
    radialOscEigenfun l k = fun r ↦ Real.exp (-(1 / 2 : ℝ) * r ^ 2) * r ^ (l + 1) *
      (Polynomial.genLaguerre ℝ (l + 1 / 2) k).eval (r ^ 2) := by rfl
/-- Pointwise evaluation of `radialOscEigenfun`. -/
@[simp, grind =] theorem radialOscEigenfun_apply (l : ℝ) (k : ℕ) (r : ℝ) :
    radialOscEigenfun l k r = Real.exp (-(2⁻¹ : ℝ) * r ^ 2) * r ^ (l + 1) *
      (Polynomial.genLaguerre ℝ (l + 2⁻¹) k).eval (r ^ 2) := by simp [radialOscEigenfun]

/-- ES radial oscillator energy `2(2k + l + 3/2)` (Eq. (5)). -/
def radialOscEnergy (l : ℝ) (k : ℕ) : ℝ := 2 * (2 * (k : ℝ) + l + 3 / 2)
/-- Definitional expansion of `radialOscEnergy`. -/
theorem radialOscEnergy_def (l : ℝ) (k : ℕ) :
    radialOscEnergy l k = 2 * (2 * (k : ℝ) + l + 3 / 2) := by rfl
/-- Pointwise evaluation of `radialOscEnergy`. -/
@[simp, grind =] theorem radialOscEnergy_apply (l : ℝ) (k : ℕ) :
    radialOscEnergy l k = 2 * (2 * (k : ℝ) + l + 3 / 2) := by rfl

/-- Relation `radialOscEigenfun l k = radialQESOscAnsatz 0 1 l (genLaguerre ℝ (l + 1/2) k)`. -/
theorem radialOscEigenfun_eq_radialQESOscAnsatz (l : ℝ) (k : ℕ) :
    radialOscEigenfun l k =
      radialQESOscAnsatz 0 1 l (Polynomial.genLaguerre ℝ (l + 1 / 2) k) := by ext r; simp

/-- `C²` regularity of `radialOscEigenfun l k` on `(0, ∞)`. -/
theorem contDiffOn_radialOscEigenfun (l : ℝ) (k : ℕ) :
    ContDiffOn ℝ 2 (radialOscEigenfun l k) (Set.Ioi 0) := by
  rw [radialOscEigenfun_eq_radialQESOscAnsatz]; exact contDiffOn_radialQESOscAnsatz 0 1 l _

/-- ES radial oscillator Schrödinger eigenvalue equation (Eq. (5)). -/
theorem radialOscHam_radialOscEigenfun (l : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    radialOscHam l (radialOscEigenfun l k) r =
      radialOscEnergy l k * radialOscEigenfun l k r := by
  have hham : radialOscHam l = radialQESOscHam 0 1 l 0 := by
    ext φ x; simp [radialOscHam_apply, radialQESOscHam_apply]
  rw [hham, radialOscEigenfun_eq_radialQESOscAnsatz,
    radialQESOscHam_radialQESOscAnsatz 0 1 l 0 _ hr]
  have hode := congrArg (eval (r ^ 2)) (Polynomial.genLaguerre_ode ℝ (l + 1 / 2) k)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hode
  have hop : (radialQESOscPolyOp 0 1 l 0 (Polynomial.genLaguerre ℝ (l + 1 / 2) k)).eval (r ^ 2) =
      radialOscEnergy l k * (Polynomial.genLaguerre ℝ (l + 1 / 2) k).eval (r ^ 2) := by
    simp only [radialQESOscPolyOp_apply, radialOscEnergy_apply, eval_add, eval_sub, eval_mul,
      eval_neg, eval_C, eval_X, eval_pow, eval_ofNat]
    linear_combination -4 * hode
  rw [hop, radialQESOscAnsatz_apply]; ring

/-- `L²` inner product and orthogonality of `radialOscEigenfun` on `(0, ∞)` for `-3/2 < l`. -/
theorem integral_radialOscEigenfun_mul {l : ℝ} (hl : -3 / 2 < l) (j k : ℕ) :
    IntegrableOn (fun r ↦ radialOscEigenfun l j r * radialOscEigenfun l k r) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi 0, radialOscEigenfun l j r * radialOscEigenfun l k r =
        if j = k then Real.Gamma (l + (k : ℝ) + 3 / 2) / (2 * (Nat.factorial k : ℝ)) else 0 := by
  let L₁ := Polynomial.genLaguerre ℝ (l + 1 / 2) j
  let L₂ := Polynomial.genLaguerre ℝ (l + 1 / 2) k
  let g : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * (L₁.eval u * L₂.eval u * (u ^ (l + 1 / 2) * Real.exp (-u)))
  have hα : -1 < l + 1 / 2 := by linarith
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    ((Polynomial.integrableOn_poly_mul_laguerreWeight hα (L₁ * L₂)).congr_fun
      (fun u _ ↦ by simp [eval_mul]) measurableSet_Ioi).const_mul (1 / 2)
  have hcomp : ∀ r ∈ Set.Ioi (0 : ℝ), (2 * r ^ (2 - 1 : ℝ)) • g (r ^ (2 : ℝ)) =
      radialOscEigenfun l j r * radialOscEigenfun l k r := by
    intro r (hr : 0 < r)
    have hrpow : (r ^ (2 : ℝ)) ^ (l + 1 / 2) = r ^ (2 * l + 1) := by
      rw [← Real.rpow_mul hr.le]; congr 1; ring
    have hrpow2 : r ^ (l + 1) * r ^ (l + 1) = r * r ^ (2 * l + 1) := by
      conv_rhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    have hexp : Real.exp (-(1 / 2 : ℝ) * r ^ 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) =
        Real.exp (-(r ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [g, smul_eq_mul]
    rw [show (2 - 1 : ℝ) = 1 from by norm_num, Real.rpow_one, hrpow, Real.rpow_two,
      radialOscEigenfun_def, radialOscEigenfun_def, ← hexp]
    calc 2 * r * (1 / 2 * (L₁.eval (r ^ 2) * L₂.eval (r ^ 2) * (r ^ (2 * l + 1) *
          (Real.exp (-(1 / 2 : ℝ) * r ^ 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)))))
        = (r * r ^ (2 * l + 1)) *
            (Real.exp (-(1 / 2 : ℝ) * r ^ 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) *
            (L₁.eval (r ^ 2) * L₂.eval (r ^ 2)) := by ring
      _ = _ := by rw [← hrpow2]; dsimp only [L₁, L₂]; ring
  have hint : IntegrableOn (fun r ↦ radialOscEigenfun l j r * radialOscEigenfun l k r)
      (Set.Ioi 0) :=
    ((integrableOn_Ioi_comp_rpow_iff g (p := 2) (by norm_num)).mpr hg_int).congr_fun
      (fun r hr ↦ by simpa using hcomp r hr) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have hval := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi hcomp] at hval
  rw [hval, show ∫ u in Set.Ioi 0, g u = (1 / 2 : ℝ) * ∫ u in Set.Ioi 0,
      L₁.eval u * L₂.eval u * (u ^ (l + 1 / 2) * Real.exp (-u)) from integral_const_mul _ _,
    Polynomial.integral_genLaguerre_mul hα j k]
  split_ifs with hjk
  · subst j; rw [show l + 1 / 2 + (k : ℝ) + 1 = l + (k : ℝ) + 3 / 2 by ring]; ring
  · simp

/-- `L²(0, ∞)` square-integrability of `radialOscEigenfun l k` for `-3/2 < l`. -/
theorem integrableOn_radialOscEigenfun_sq {l : ℝ} (hl : -3 / 2 < l) (k : ℕ) :
    IntegrableOn (fun r ↦ (radialOscEigenfun l k r) ^ 2) (Set.Ioi 0) := by
  simpa [sq] using (integral_radialOscEigenfun_mul hl k k).1

/-- Orthogonality of distinct ES radial oscillator eigenfunctions on `(0, ∞)` for `-3/2 < l`. -/
theorem integral_radialOscEigenfun_mul_eq_zero {l : ℝ} (hl : -3 / 2 < l) {j k : ℕ}
    (hjk : j ≠ k) :
    ∫ r in Set.Ioi 0, radialOscEigenfun l j r * radialOscEigenfun l k r = 0 := by
  simpa [hjk] using (integral_radialOscEigenfun_mul hl j k).2

/-! ### Section 5: QES Spectrum, Nodal Counts, Orthogonality, and Minimality -/

private lemma radialQESOscHam_eq_schrodinger_zero {a b l : ℝ} {n : ℕ} {φ : ℝ → ℝ} {E r : ℝ}
    (h : radialQESOscHam a b l n φ r = E * φ r) :
    -deriv (deriv φ) r + (radialQESOscPotential a b l n r - E) * φ r = 0 := by
  rw [radialQESOscHam_eq_radialSchrodingerOp, radialSchrodingerOp_apply] at h
  linear_combination h

private lemma comp_sq_ne_zero {q : ℝ[X]} (hq : q ≠ 0) : q.comp (X ^ 2) ≠ 0 := fun h0 ↦
  (Polynomial.comp_eq_zero_iff.mp h0).elim hq
    fun ⟨_, h⟩ ↦ by simpa using congrArg Polynomial.natDegree h

private def wronskianAnsatzAux (a b l : ℝ) (q₁ q₂ : ℝ[X]) (r : ℝ) : ℝ :=
  2 * Real.exp (-a / 2 * r ^ 4 - b * r ^ 2) * r ^ (2 * l + 3) *
    (q₁.derivative.eval (r ^ 2) * q₂.eval (r ^ 2) - q₁.eval (r ^ 2) * q₂.derivative.eval (r ^ 2))

private lemma continuous_wronskianAnsatzAux (a b : ℝ) {l : ℝ} (hl : -3 / 2 < l) (q₁ q₂ : ℝ[X]) :
    Continuous (wronskianAnsatzAux a b l q₁ q₂) := by
  have hrpow : Continuous fun r : ℝ ↦ r ^ (2 * l + 3) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hexp : Continuous fun r : ℝ ↦ Real.exp (-a / 2 * r ^ 4 - b * r ^ 2) := by fun_prop
  have hpoly : Continuous fun r : ℝ ↦ q₁.derivative.eval (r ^ 2) * q₂.eval (r ^ 2) -
      q₁.eval (r ^ 2) * q₂.derivative.eval (r ^ 2) :=
    ((q₁.derivative.continuous.comp (continuous_pow 2)).mul
      (q₂.continuous.comp (continuous_pow 2))).sub
      ((q₁.continuous.comp (continuous_pow 2)).mul
      (q₂.derivative.continuous.comp (continuous_pow 2)))
  exact ((continuous_const.mul hexp).mul hrpow).mul hpoly

private lemma wronskian_radialQESOscAnsatz_eq (a b l : ℝ) (q₁ q₂ : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    deriv (radialQESOscAnsatz a b l q₁) r * radialQESOscAnsatz a b l q₂ r -
      radialQESOscAnsatz a b l q₁ r * deriv (radialQESOscAnsatz a b l q₂) r =
      wronskianAnsatzAux a b l q₁ q₂ r := by
  rw [deriv_radialQESOscAnsatz a b l q₁ hr, deriv_radialQESOscAnsatz a b l q₂ hr,
    radialQESOscAnsatz_apply, radialQESOscAnsatz_apply, wronskianAnsatzAux]
  have hexp : Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) *
      Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) = Real.exp (-a / 2 * r ^ 4 - b * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow : r ^ l * r ^ (l + 1) * r ^ 2 = r ^ (2 * l + 3) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  rw [← hexp, ← hrpow]; ring

private lemma tendsto_wronskian_radialQESOscAnsatz_nhdsGT_zero (a b : ℝ) {l : ℝ} (hl : -3 / 2 < l)
    (q₁ q₂ : ℝ[X]) :
    Tendsto (fun r ↦ deriv (radialQESOscAnsatz a b l q₁) r * radialQESOscAnsatz a b l q₂ r -
      radialQESOscAnsatz a b l q₁ r * deriv (radialQESOscAnsatz a b l q₂) r) (𝓝[>] 0) (𝓝 0) := by
  have h0 : wronskianAnsatzAux a b l q₁ q₂ 0 = 0 := by
    simp [wronskianAnsatzAux, Real.zero_rpow (by linarith : 2 * l + 3 ≠ 0)]
  have hc :=
    (continuous_wronskianAnsatzAux a b hl q₁ q₂).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  rw [ContinuousWithinAt, h0] at hc
  exact hc.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun r (hr : 0 < r) ↦
    (wronskian_radialQESOscAnsatz_eq a b l q₁ q₂ hr).symm)

private lemma tendsto_wronskian_radialQESOscAnsatz_atTop {a : ℝ} (ha : 0 < a) (b l : ℝ)
    (q₁ q₂ : ℝ[X]) :
    Tendsto (fun r ↦ deriv (radialQESOscAnsatz a b l q₁) r * radialQESOscAnsatz a b l q₂ r -
      radialQESOscAnsatz a b l q₁ r * deriv (radialQESOscAnsatz a b l q₂) r) atTop (𝓝 0) := by
  let P : ℝ[X] := q₁.derivative * q₂ - q₁ * q₂.derivative
  have hlim : Tendsto (fun r ↦ 2 * (r ^ (2 * l + 3) * Real.exp (-(a / 2) * r ^ 4 - b * r ^ 2) *
      P.eval (r ^ 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_poly_sq_rpow_mul_exp_neg_quartic_atTop (2 * l + 3) (half_pos ha) b P).const_mul 2
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ ?_)
  dsimp only
  rw [wronskian_radialQESOscAnsatz_eq a b l q₁ q₂ hr, wronskianAnsatzAux]
  simp only [P, eval_sub, eval_mul]
  rw [show -(a / 2) * r ^ 4 - b * r ^ 2 = -a / 2 * r ^ 4 - b * r ^ 2 by ring]; ring

/-- Half-line integrability of products of `radialQESOscAnsatz` for `0 < a` and `-3/2 < l`. -/
theorem integrableOn_radialQESOscAnsatz_mul {a b l : ℝ} (ha : 0 < a) (hl : -3 / 2 < l)
    (q₁ q₂ : ℝ[X]) :
    IntegrableOn (fun r ↦ radialQESOscAnsatz a b l q₁ r * radialQESOscAnsatz a b l q₂ r)
      (Set.Ioi 0) := by
  have hbase := integrableOn_Ioi_poly_sq_rpow_mul_exp_neg_quartic
    (by linarith : -1 < 2 * l + 2) (half_pos ha) b (q₁ * q₂)
  refine hbase.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  have hexp : Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) *
      Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) = Real.exp (-(a / 2) * r ^ 4 - b * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow : r ^ (l + 1) * r ^ (l + 1) = r ^ (2 * l + 2) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  simp only [radialQESOscAnsatz_apply, Polynomial.eval_mul]; rw [← hexp, ← hrpow]; ring

private lemma hasDerivAt_twice_of_contDiffOn {φ : ℝ → ℝ} (hc : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt φ (deriv φ r) r ∧ HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
  ⟨((hc.of_le (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt,
    ((hc.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt⟩

/-- Lagrange–Green orthogonality on `(0, ∞)` for distinct QES radial oscillator eigenstates. -/
theorem integral_radialQESOscAnsatz_mul_eq_zero {a b l : ℝ} (ha : 0 < a) (hl : -3 / 2 < l)
    (n : ℕ) {q₁ q₂ : ℝ[X]} {E₁ E₂ : ℝ} (hE : E₁ ≠ E₂)
    (hq₁ : ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l q₁) r =
      E₁ * radialQESOscAnsatz a b l q₁ r)
    (hq₂ : ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l q₂) r =
      E₂ * radialQESOscAnsatz a b l q₂ r) :
    ∫ r in Set.Ioi 0, radialQESOscAnsatz a b l q₁ r * radialQESOscAnsatz a b l q₂ r = 0 := by
  let φ₁ := radialQESOscAnsatz a b l q₁; let φ₂ := radialQESOscAnsatz a b l q₂
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (wronskianAnsatzAux a b l q₁ q₂) ((E₂ - E₁) * (φ₁ r * φ₂ r)) r := by
    intro r (hr : 0 < r)
    obtain ⟨hd₁, hdd₁⟩ := hasDerivAt_twice_of_contDiffOn (contDiffOn_radialQESOscAnsatz a b l q₁) hr
    obtain ⟨hd₂, hdd₂⟩ := hasDerivAt_twice_of_contDiffOn (contDiffOn_radialQESOscAnsatz a b l q₂) hr
    have hW : HasDerivAt (fun t ↦ deriv φ₁ t * φ₂ t - φ₁ t * deriv φ₂ t)
        (deriv (deriv φ₁) r * φ₂ r - φ₁ r * deriv (deriv φ₂) r) r :=
      ((hdd₁.mul hd₂).sub (hd₁.mul hdd₂)).congr_deriv (by ring)
    have hev : wronskianAnsatzAux a b l q₁ q₂ =ᶠ[𝓝 r]
        fun t ↦ deriv φ₁ t * φ₂ t - φ₁ t * deriv φ₂ t :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hr) fun t ht ↦
        (wronskian_radialQESOscAnsatz_eq a b l q₁ q₂ ht).symm
    have h1 := radialQESOscHam_eq_schrodinger_zero (hq₁ r hr)
    have h2 := radialQESOscHam_eq_schrodinger_zero (hq₂ r hr)
    exact (hW.congr_of_eventuallyEq hev).congr_deriv
      (by linear_combination -φ₂ r * h1 + φ₁ r * h2)
  have htop : Tendsto (wronskianAnsatzAux a b l q₁ q₂) atTop (𝓝 0) :=
    (tendsto_wronskian_radialQESOscAnsatz_atTop ha b l q₁ q₂).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦
        wronskian_radialQESOscAnsatz_eq a b l q₁ q₂ hr)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_wronskianAnsatzAux a b hl q₁ q₂).continuousWithinAt hderiv
    ((integrableOn_radialQESOscAnsatz_mul ha hl q₁ q₂).const_mul _) htop
  have hF0 : wronskianAnsatzAux a b l q₁ q₂ 0 = 0 := by
    simp [wronskianAnsatzAux, Real.zero_rpow (by linarith : 2 * l + 3 ≠ 0)]
  rw [hF0, sub_zero, integral_const_mul] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left (sub_ne_zero.mpr hE.symm)

/-- Existence of `n + 1` QES radial oscillator eigenstates with strictly increasing eigenvalues,
monic polynomials nonvanishing at `0`, exact nodal counts, `L²` orthogonality, and completeness
in the degree-`≤ n` polynomial ansatz space (Eqs. (6)–(8)). -/
theorem exists_radialQESOsc_eigenstates {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ} (hl : -3 / 2 < l)
    (n : ℕ) :
    ∃ (E : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]),
      StrictMono E ∧
      (∀ k, (p k).Monic ∧ (p k).natDegree = n ∧ (p k).eval 0 ≠ 0) ∧
      (∀ k, ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l (p k)) r =
        E k * radialQESOscAnsatz a b l (p k) r) ∧
      (∀ k, posRootsCount (p k) = k.1) ∧
      (∀ k, IntegrableOn (fun r ↦ (radialQESOscAnsatz a b l (p k) r) ^ 2) (Set.Ioi 0)) ∧
      (∀ j k, j ≠ k →
        ∫ r in Set.Ioi 0, radialQESOscAnsatz a b l (p j) r *
          radialQESOscAnsatz a b l (p k) r = 0) ∧
      (∀ E' : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n →
        radialQESOscPolyOp a b l n q = C E' * q → E' ∈ Set.range E) := by
  let sub : ℕ → ℝ := fun j ↦ 4 * a * ((j : ℝ) - n)
  let diag : ℕ → ℝ := fun j ↦ b * (4 * (j : ℝ) + 2 * l + 3)
  let sup : ℕ → ℝ := fun j ↦ -4 * (j : ℝ) * ((j : ℝ) + l + 1 / 2)
  have hsup_neg : ∀ j < n, sup (j + 1) < 0 := fun j _ ↦ by
    dsimp [sup]; have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + l + 1 / 2 := by push_cast; linarith
    nlinarith
  obtain ⟨E, p, hE_mono, hp_monic, hp_eig, hp_comp⟩ :=
    exists_strictMono_monic_eigenvalues_polyOp (radialQESOscPolyOp a b l n) sub diag sup
      (fun j _ ↦ radialQESOscPolyOp_monomial a b l n j) (by simp [sub]) (by simp [sup])
      (fun j hj ↦ mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr (by exact_mod_cast hj)))
      hsup_neg
  have hp_ham : ∀ k, ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l (p k)) r =
      E k * radialQESOscAnsatz a b l (p k) r := fun k ↦
    (radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n (p k) (E k)).mpr (hp_eig k)
  have hp_nodal : ∀ k, posRootsCount (p k) = k.1 := fun k ↦ by
    have hnod := nodal_count_eq_index_of_radial_family
      (fun k ↦ radialQESOscAnsatz a b l (p k)) (fun k r ↦ radialQESOscPotential a b l n r - E k)
      (fun _ r ↦ Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1))
      (fun k ↦ (p k).comp (X ^ 2))
      (fun k r _ ↦ by simp [radialQESOscAnsatz_apply, Polynomial.eval_comp])
      (fun _ r hr ↦ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _))
      (fun k ↦ comp_sq_ne_zero (hp_monic k).1.ne_zero)
      (fun k ↦ by
        rw [posRootsCount_comp_sq]
        exact (posRootsCount_le_natDegree (p k)).trans (hp_monic k).2.1.le)
      (fun k ↦ contDiffOn_radialQESOscAnsatz a b l (p k))
      (fun k r hr ↦ radialQESOscHam_eq_schrodinger_zero (hp_ham k r hr))
      (fun j k hjk r _ ↦ sub_lt_sub_left (hE_mono hjk) _)
      (fun j k _ ↦ tendsto_wronskian_radialQESOscAnsatz_nhdsGT_zero a b hl (p j) (p k))
      (fun j k _ ↦ tendsto_wronskian_radialQESOscAnsatz_atTop ha b l (p j) (p k))
    simpa [posRootsCount_comp_sq] using hnod k
  refine ⟨E, p, hE_mono, hp_monic, hp_ham, hp_nodal,
    fun k ↦ by simpa [sq] using integrableOn_radialQESOscAnsatz_mul ha hl (p k) (p k),
    fun j k hjk ↦ integral_radialQESOscAnsatz_mul_eq_zero ha hl n (hE_mono.injective.ne hjk)
      (hp_ham j) (hp_ham k),
    fun E' q hq0 hqdeg hqeig ↦ let ⟨k, hk⟩ := hp_comp E' q hq0 hqdeg hqeig; ⟨k, hk⟩⟩

/-- Ground-state minimality: no smooth radial state `ψ(r) = exp (-a/4 r⁴ - b/2 r²) r^(l+1) f(r)`
with `f` right-continuous and nonvanishing at `0` and vanishing Wronskian against the ground state
at `0⁺` and `∞` can solve `radialQESOscHam a b l n ψ = E' ψ` with `E' < E₀`. -/
theorem radialQESOsc_no_eigenvalue_below_ground_state (a b l : ℝ) (n : ℕ) {p₀ : ℝ[X]}
    {E₀ E' : ℝ} (hp₀_ne : p₀ ≠ 0)
    (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_ham : ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l p₀) r =
      E₀ * radialQESOscAnsatz a b l p₀ r)
    {ψ f : ℝ → ℝ} (hψ : ∀ r > 0, ψ r = Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) *
      r ^ (l + 1) * f r)
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcψ : ContDiffOn ℝ 2 ψ (Set.Ioi 0))
    (hψ_ham : ∀ r > 0, radialQESOscHam a b l n ψ r = E' * ψ r) (hE' : E' < E₀)
    (hW₀ : Tendsto (fun r ↦ deriv ψ r * radialQESOscAnsatz a b l p₀ r -
      ψ r * deriv (radialQESOscAnsatz a b l p₀) r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Tendsto (fun r ↦ deriv ψ r * radialQESOscAnsatz a b l p₀ r -
      ψ r * deriv (radialQESOscAnsatz a b l p₀) r) atTop (𝓝 0)) : False := by
  let pre : ℝ → ℝ := fun r ↦ Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1)
  have hpre : ∀ r > 0, 0 < pre r :=
    fun r hr ↦ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)
  refine no_eigenvalue_below_ground_state_of_posRootsCount_zero
    (φ₀ := radialQESOscAnsatz a b l p₀) (ψ := ψ)
    (V₀ := fun r ↦ radialQESOscPotential a b l n r - E₀)
    (V_ψ := fun r ↦ radialQESOscPotential a b l n r - E')
    (pre₀ := pre) (pre₁ := pre) (f := f) (q₀ := p₀.comp (X ^ 2))
    (fun r _ ↦ by simp [pre, radialQESOscAnsatz_apply, Polynomial.eval_comp]) hpre
    (comp_sq_ne_zero hp₀_ne) (by rw [posRootsCount_comp_sq, hp₀_cnt]) hψ hpre hf_cont hf0
    (contDiffOn_radialQESOscAnsatz a b l p₀) hcψ
    (fun r hr ↦ radialQESOscHam_eq_schrodinger_zero (hp₀_ham r hr))
    (fun r hr ↦ radialQESOscHam_eq_schrodinger_zero (hψ_ham r hr))
    (fun _ _ ↦ sub_lt_sub_left hE' _) hW₀ hWtop

/-- Ground-state minimality for arbitrary nontrivial polynomial ansätze
`radialQESOscAnsatz a b l q`: no `q ≠ 0` can solve `radialQESOscHam a b l n` with `E' < E₀`. -/
theorem radialQESOsc_no_poly_eigenvalue_below_ground_state {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ}
    (hl : -3 / 2 < l) (n : ℕ) {p₀ q : ℝ[X]} {E₀ E' : ℝ} (hp₀_ne : p₀ ≠ 0)
    (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_ham : ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l p₀) r =
      E₀ * radialQESOscAnsatz a b l p₀ r)
    (hq_ne : q ≠ 0)
    (hq_ham : ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l q) r =
      E' * radialQESOscAnsatz a b l q r)
    (hE' : E' < E₀) : False := by
  have hpre : ∀ r > 0, Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1) ≠ 0 :=
    fun r hr ↦ mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hr _).ne'
  have hroot {g : ℝ[X]} (hg : g ≠ 0) {r : ℝ} (hr : 0 < r)
      (hz : radialQESOscAnsatz a b l g r = 0) : r ∈ posRootsFinset (g.comp (X ^ 2)) := by
    rw [radialQESOscAnsatz_apply, mul_eq_zero] at hz
    exact mem_posRootsFinset_iff.mpr
      ⟨comp_sq_ne_zero hg, hr, by simpa [Polynomial.IsRoot] using hz.resolve_left (hpre r hr)⟩
  have hnear : ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, radialQESOscAnsatz a b l q r ≠ 0 := by
    by_cases h0 : q.eval 0 ≠ 0
    · have hcont : ContinuousWithinAt (fun r : ℝ ↦ q.eval (r ^ 2)) (Set.Ici 0) 0 :=
        (q.continuous.comp (continuous_pow 2)).continuousWithinAt
      obtain ⟨δ, hδ0, hδ⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hcont.eventually_ne (by simpa using h0))
      refine ⟨δ, hδ0, fun r hr hz ↦ ?_⟩
      rw [radialQESOscAnsatz_apply, mul_eq_zero] at hz
      exact hδ ⟨by simpa [Real.dist_eq, abs_of_pos hr.1] using hr.2, hr.1.le⟩
        (hz.resolve_left (hpre r hr.1))
    · rcases Finset.eq_empty_or_nonempty (posRootsFinset (q.comp (X ^ 2))) with hempty | hne
      · exact ⟨1, one_pos, fun r hr hz ↦ absurd (hroot hq_ne hr.1 hz) (by simp [hempty])⟩
      · exact ⟨Finset.min' _ hne, (mem_posRootsFinset_iff.mp (Finset.min'_mem _ hne)).2.1,
          fun r hr hz ↦ hr.2.not_ge (Finset.min'_le _ _ (hroot hq_ne hr.1 hz))⟩
  refine no_eigenvalue_below_ground_state
    (V₀ := fun r ↦ radialQESOscPotential a b l n r - E₀)
    (V_ψ := fun r ↦ radialQESOscPotential a b l n r - E')
    (contDiffOn_radialQESOscAnsatz a b l p₀) (contDiffOn_radialQESOscAnsatz a b l q)
    (fun r hr ↦ radialQESOscHam_eq_schrodinger_zero (hp₀_ham r hr))
    (fun r hr ↦ radialQESOscHam_eq_schrodinger_zero (hq_ham r hr)) (fun _ _ ↦ sub_lt_sub_left hE' _)
    (fun r hr hz ↦ by
      have hc : (posRootsFinset (p₀.comp (X ^ 2))).card = 0 := by
        rw [← posRootsCount_def, posRootsCount_comp_sq, hp₀_cnt]
      simpa [Finset.card_eq_zero.mp hc] using hroot hp₀_ne hr hz)
    hnear (tendsto_wronskian_radialQESOscAnsatz_nhdsGT_zero a b hl q p₀)
    (tendsto_wronskian_radialQESOscAnsatz_atTop ha b l q p₀)

/-! ### Section 6: Explicit `n = 0` and `n = 1` QES Radial Oscillator Solutions -/

/-- Explicit `n = 0` polynomial eigenvalue relation for `radialQESOscPolyOp`. -/
theorem radialQESOscPolyOp_n0 (a b l : ℝ) :
    radialQESOscPolyOp a b l 0 1 = C (b * (2 * l + 3)) * 1 := by
  simp only [radialQESOscPolyOp_apply, derivative_one, derivative_zero, mul_zero, zero_add,
    add_zero, Nat.cast_zero, zero_mul, sub_zero, mul_one, map_mul, map_add, map_ofNat]

/-- Explicit `n = 0` radial QES Schrödinger eigenstate on `(0, ∞)`. -/
theorem radialQESOscHam_n0 (a b l : ℝ) {r : ℝ} (hr : 0 < r) :
    radialQESOscHam a b l 0 (radialQESOscAnsatz a b l 1) r =
      (b * (2 * l + 3)) * radialQESOscAnsatz a b l 1 r :=
  (radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l 0 1 _).mpr
    (radialQESOscPolyOp_n0 a b l) r hr

/-- Explicit `n = 1` polynomial eigenvalue relation for `radialQESOscPolyOp` (`σ² = 1`). -/
theorem radialQESOscPolyOp_n1_branch (a b l σ : ℝ) (hσ : σ ^ 2 = 1)
    (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 3)) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3))
    let q := 2 * C a * X + C (b + σ * s)
    radialQESOscPolyOp a b l 1 q = C (b * (2 * l + 5) - 2 * σ * s) * q := by
  intro s q
  have hs2 : s ^ 2 = b ^ 2 + 2 * a * (2 * l + 3) := Real.sq_sqrt hΔ
  have hd1 : q.derivative = 2 * C a := by simp [q]
  have hd2 : q.derivative.derivative = 0 := by rw [hd1]; simp
  rw [radialQESOscPolyOp_apply, hd2, hd1]
  dsimp only [q]; simp only [map_add, map_sub, map_mul, map_ofNat, Nat.cast_one]
  have hCσ : (C σ) ^ 2 = 1 := by rw [← map_pow, hσ, map_one]
  have hCs : (C s) ^ 2 = (C b) ^ 2 + 2 * C a * (2 * C l + 3) := by
    rw [← map_pow, hs2]; simp only [map_add, map_mul, map_pow, map_ofNat]
  linear_combination 2 * ((C b) ^ 2 + 2 * C a * (2 * C l + 3)) * hCσ + 2 * (C σ) ^ 2 * hCs

/-- Explicit `n = 1` radial QES Schrödinger eigenstate on `(0, ∞)` (`σ² = 1`). -/
theorem radialQESOscHam_n1_branch (a b l σ : ℝ) (hσ : σ ^ 2 = 1)
    (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 3)) {r : ℝ} (hr : 0 < r) :
    let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3))
    let q := 2 * C a * X + C (b + σ * s)
    radialQESOscHam a b l 1 (radialQESOscAnsatz a b l q) r =
      (b * (2 * l + 5) - 2 * σ * s) * radialQESOscAnsatz a b l q r :=
  (radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l 1 _ _).mpr
    (radialQESOscPolyOp_n1_branch a b l σ hσ hΔ) r hr

/-- Nodal count `0` for the `n = 1` ground-state polynomial (`σ = 1`) when `a > 0, l > -3/2`. -/
theorem posRootsCount_n1_ground {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ} (hl : -3 / 2 < l) :
    posRootsCount (2 * C a * X + C (b + Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3)))) = 0 := by
  let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3))
  have hs_gt : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs b]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  have hbs : 0 < b + s := by linarith [(abs_lt.mp hs_gt).1]
  rw [posRootsCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro r hr; rcases mem_posRootsFinset_iff.mp hr with ⟨_, hr0, hrt⟩
  simp only [Polynomial.IsRoot, eval_add, eval_mul, eval_ofNat, eval_C, eval_X] at hrt
  nlinarith

/-- Nodal count `1` for the `n = 1` first-excited polynomial (`σ = -1`) when `a > 0, l > -3/2`. -/
theorem posRootsCount_n1_excited {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ} (hl : -3 / 2 < l) :
    posRootsCount (2 * C a * X + C (b - Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3)))) = 1 := by
  let s := Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3))
  let q := 2 * C a * X + C (b - s)
  have hs_gt : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs b]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  have hbs : b - s < 0 := by linarith [(abs_lt.mp hs_gt).2]
  have hq_ne : q ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp [q] at this; linarith
  let r₀ := (s - b) / (2 * a)
  have hr₀_mem : r₀ ∈ posRootsFinset q := mem_posRootsFinset_iff.mpr
    ⟨hq_ne, div_pos (by linarith) (by linarith),
      by simp [q, r₀, Polynomial.IsRoot]; field_simp [ha.ne']; ring⟩
  rw [posRootsCount_def]
  refine Finset.card_eq_one.mpr ⟨r₀, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hr₀_mem, fun r hr ↦ ?_⟩⟩
  rcases mem_posRootsFinset_iff.mp hr with ⟨_, _, hrt⟩
  simp only [Polynomial.IsRoot, eval_add, eval_mul, eval_ofNat, eval_C, eval_X] at hrt
  dsimp only [r₀]; field_simp [ha.ne']; linarith

end Papers.arxiv_2401_04586
