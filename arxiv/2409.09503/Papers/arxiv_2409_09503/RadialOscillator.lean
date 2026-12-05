module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "A class of exactly solvable
   Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry",
   arXiv:2409.09503 (v1), https://arxiv.org/abs/2409.09503v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2409_09503.Similarity
public import Papers.arxiv_2409_09503.Supersymmetry

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Radial Oscillator Potential, Wavefunctions, Orthonormality, and Shape Invariance

This module defines the radial harmonic oscillator potential, repaired `L²` normalization
constants, generalized Laguerre wavefunctions, and spectrum, and proves `C³` smoothness, the
stationary Schroedinger equation, `L²((0, ∞))` orthonormality, Darboux shape invariance, and
the SUSY annihilation ladder identity.

## Main declarations

* `Papers.arxiv_2409_09503.radialPotential`,
  `Papers.arxiv_2409_09503.radialNormConst`,
  `Papers.arxiv_2409_09503.radialWavefun`,
  `Papers.arxiv_2409_09503.radialEnergy`: repaired radial oscillator potential, `L²`
  normalization constant, eigenfunctions, and spectrum.
* `Papers.arxiv_2409_09503.radialNormConst_pos`,
  `Papers.arxiv_2409_09503.radialWavefun_ground_pos`,
  `Papers.arxiv_2409_09503.radialWavefun_contDiffOn`,
  `Papers.arxiv_2409_09503.radialWavefun_isSchrodingerSolOn`,
  `Papers.arxiv_2409_09503.radialWavefun_orthonormal`: regularity, positivity, eigenvalue
  equation, and `L²((0, ∞))` orthonormality for all `n : ℕ`, `ω > 0`, and `ℓ > 0`.
* `Papers.arxiv_2409_09503.radialPotential_darboux`,
  `Papers.arxiv_2409_09503.radialWavefun_intertwine`: Darboux shape invariance with
  `step(ℓ) = ℓ + 1` and `R = 2ω`, and the exact annihilation ladder relation.

## Source correspondence

* `SUSY_similarCDR_arX.tex` (`arXiv:2409.09503v1`):
  - Subsection 5.3: `radialPotential`, `radialNormConst`, `radialWavefun`, `radialEnergy`,
    `radialWavefun_isSchrodingerSolOn`, `radialWavefun_orthonormal`, `radialPotential_darboux`,
    `radialWavefun_intertwine`.

## Formalization Notes

* In Subsection 5.3 (`SUSY_similarCDR_arX.tex`, lines 290 and 300--305), the centrifugal term
  of `V₀` is written `(ℓ + 1) / x²` instead of `ℓ (ℓ + 1) / x²`, and the normalization constant
  `Nₙℓ` carries exponent `-1` instead of `-1/2`. This module formalizes the repaired potential
  and normalization; concrete disproofs of the literal expressions appear in `Errata`.
-/

public section

namespace Papers.arxiv_2409_09503

open Set MeasureTheory

/-! ### Section 1: Radial Oscillator Definitions, Positivity, and Regularity -/

/-- Repaired radial oscillator potential
`V₀(x; ω, ℓ) = (1/4) ω² x² + ℓ(ℓ + 1) / x² - ω(ℓ + 3/2)`. -/
@[expose] noncomputable def radialPotential (ω ℓ x : ℝ) : ℝ :=
  1 / 4 * ω ^ 2 * x ^ 2 + ℓ * (ℓ + 1) / x ^ 2 - ω * (ℓ + 3 / 2)

/-- Definition lemma for `radialPotential`. -/
@[simp]
lemma radialPotential_apply (ω ℓ x : ℝ) :
    radialPotential ω ℓ x = 1 / 4 * ω ^ 2 * x ^ 2 + ℓ * (ℓ + 1) / x ^ 2 - ω * (ℓ + 3 / 2) :=
  rfl

/-- Repaired radial oscillator `L²` normalization constant
`Nₙℓ = (2ω)^(1/4) [choose (n + ℓ + 1/2) n * Γ(ℓ + 3/2)]^(-1/2)`. -/
@[expose] noncomputable def radialNormConst (ω ℓ : ℝ) (n : ℕ) : ℝ :=
  (2 * ω) ^ ((1 : ℝ) / 4) *
    (Ring.choose (ℓ + 1 / 2 + n) n * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ))

/-- Definition lemma for `radialNormConst`. -/
@[simp]
lemma radialNormConst_apply (ω ℓ : ℝ) (n : ℕ) :
    radialNormConst ω ℓ n =
      (2 * ω) ^ ((1 : ℝ) / 4) *
        (Ring.choose (ℓ + 1 / 2 + n) n * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Radial oscillator wavefunction
`uₙ^(0)(x; ω, ℓ) = Nₙℓ y^((ℓ+1)/2) exp(-y/2) Lₙ^(ℓ + 1/2)(y)` where `y = (1/2) ω x²`. -/
@[expose] noncomputable def radialWavefun (ω ℓ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  radialNormConst ω ℓ n *
    ((1 / 2 * ω * x ^ 2) ^ ((ℓ + 1) / 2) * Real.exp (-(1 / 2 * ω * x ^ 2) / 2) *
      (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (1 / 2 * ω * x ^ 2))

/-- Definition lemma for `radialWavefun`. -/
@[simp]
lemma radialWavefun_apply (ω ℓ : ℝ) (n : ℕ) (x : ℝ) :
    radialWavefun ω ℓ n x =
      radialNormConst ω ℓ n *
        ((1 / 2 * ω * x ^ 2) ^ ((ℓ + 1) / 2) * Real.exp (-(1 / 2 * ω * x ^ 2) / 2) *
          (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (1 / 2 * ω * x ^ 2)) :=
  rfl

/-- Radial oscillator energy eigenvalue `Eₙ^(0) = 2 n ω`. -/
@[expose] def radialEnergy (ω : ℝ) (n : ℕ) : ℝ := 2 * (n : ℝ) * ω

/-- Definition lemma for `radialEnergy`. -/
@[simp]
lemma radialEnergy_apply (ω : ℝ) (n : ℕ) : radialEnergy ω n = 2 * (n : ℝ) * ω := rfl

lemma radial_choose_gamma_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    0 < Ring.choose (ℓ + 1 / 2 + n) n * Real.Gamma (ℓ + 3 / 2) := by
  have hc : 0 < Ring.choose (ℓ + 1 / 2 + n) n := by
    have h := Polynomial.ring_choose_add_sub_one_pos (r := ℓ + 3 / 2) (by linarith) n
    rwa [show (n : ℝ) + (ℓ + 3 / 2) - 1 = ℓ + 1 / 2 + n by ring] at h
  have hg : 0 < Real.Gamma (ℓ + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact mul_pos hc hg

/-- Strict positivity of `radialNormConst` for `ω > 0` and `ℓ > 0`. -/
theorem radialNormConst_pos {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (n : ℕ) :
    0 < radialNormConst ω ℓ n := by
  rw [radialNormConst_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (radial_choose_gamma_pos hℓ n) _)

/-- Strict positivity of the ground-state radial wavefunction `u₀^(0)(x; ω, ℓ)` for `x > 0`. -/
theorem radialWavefun_ground_pos {ω ℓ x : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (hx : 0 < x) :
    0 < radialWavefun ω ℓ 0 x := by
  rw [radialWavefun_apply, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
  have hy : 0 < 1 / 2 * ω * x ^ 2 := by positivity
  exact mul_pos (radialNormConst_pos hω hℓ 0)
    (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _))

/-- Smoothness (`C³`) of every radial wavefunction `uₙ^(0)(·; ω, ℓ)` on `(0, ∞)` when `ω > 0`. -/
theorem radialWavefun_contDiffOn {ω ℓ : ℝ} (hω : 0 < ω) (n : ℕ) :
    ContDiffOn ℝ 3 (radialWavefun ω ℓ n) (Ioi (0 : ℝ)) := by
  have hy : ContDiffOn ℝ 3 (fun x : ℝ ↦ 1 / 2 * ω * x ^ 2) (Ioi (0 : ℝ)) :=
    (contDiffOn_const.mul (contDiffOn_id.pow 2))
  have hy_ne : ∀ x ∈ Ioi (0 : ℝ), 1 / 2 * ω * x ^ 2 ≠ 0 := fun x (hx : 0 < x) ↦ by positivity
  have hrpow : ContDiffOn ℝ 3 (fun x : ℝ ↦ (1 / 2 * ω * x ^ 2) ^ ((ℓ + 1) / 2)) (Ioi (0 : ℝ)) :=
    hy.rpow_const_of_ne hy_ne
  have hexp : ContDiffOn ℝ 3 (fun x : ℝ ↦ Real.exp (-(1 / 2 * ω * x ^ 2) / 2)) (Ioi (0 : ℝ)) :=
    ((hy.neg).div_const 2).exp
  have hpoly : ContDiffOn ℝ 3
      (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (1 / 2 * ω * x ^ 2))
      (Ioi (0 : ℝ)) := by
    have hsum : ContDiffOn ℝ 3
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).coeff k * (1 / 2 * ω * x ^ 2) ^ k)
        (Ioi (0 : ℝ)) :=
      ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hy.pow k)
    refine hsum.congr fun x _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
      (Polynomial.natDegree_genLaguerre ℝ (ℓ + 1 / 2) n).le (Nat.lt_succ_self n))]
  have hfull : ContDiffOn ℝ 3
      (fun x : ℝ ↦ radialNormConst ω ℓ n *
        ((1 / 2 * ω * x ^ 2) ^ ((ℓ + 1) / 2) * Real.exp (-(1 / 2 * ω * x ^ 2) / 2) *
          (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (1 / 2 * ω * x ^ 2)))
      (Ioi (0 : ℝ)) :=
    contDiffOn_const.mul ((hrpow.mul hexp).mul hpoly)
  exact hfull

/-! ### Section 2: Radial Oscillator Schroedinger Equation -/

private noncomputable def radialProfile (ℓ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) * (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval y

private noncomputable def radialProfileD1 (ℓ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
    ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).derivative.eval y +
      (((ℓ + 1) / 2) / y - 1 / 2) * (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval y)

private noncomputable def radialProfileD2 (ℓ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  let p := (ℓ + 1) / 2
  let f := Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n
  y ^ p * Real.exp (-y / 2) *
    (f.derivative.derivative.eval y + (2 * p / y - 1) * f.derivative.eval y +
      (p * (p - 1) / y ^ 2 - p / y + 1 / 4) * f.eval y)

private lemma hasDerivAt_radialProfile {ℓ : ℝ} (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (radialProfile ℓ n) (radialProfileD1 ℓ n y) y := by
  let p := (ℓ + 1) / 2
  let f := Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * y ^ (p - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2 : ℝ) * Real.exp (-y / 2)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) y := by
      simpa [neg_div] using ((hasDerivAt_id y).neg.div_const (2 : ℝ))
    simpa [mul_comm] using hlin.exp
  have hf : HasDerivAt (fun t : ℝ ↦ f.eval t) (f.derivative.eval y) y := f.hasDerivAt y
  have hprod := (hpow.fun_mul hexp).fun_mul hf
  refine hprod.congr_deriv ?_
  have hpr : y ^ (p - 1) = y ^ p / y := by
    rw [Real.rpow_sub hy, Real.rpow_one]
  rw [hpr]
  dsimp only [radialProfileD1, p, f]
  field_simp [hy.ne']
  ring

private lemma hasDerivAt_radialProfileD1 {ℓ : ℝ} (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (radialProfileD1 ℓ n) (radialProfileD2 ℓ n y) y := by
  let p := (ℓ + 1) / 2
  let f := Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * y ^ (p - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2 : ℝ) * Real.exp (-y / 2)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) y := by
      simpa [neg_div] using ((hasDerivAt_id y).neg.div_const (2 : ℝ))
    simpa [mul_comm] using hlin.exp
  have hw : HasDerivAt (fun t : ℝ ↦ t ^ p * Real.exp (-t / 2))
      (p * y ^ (p - 1) * Real.exp (-y / 2) + y ^ p * (-(1 / 2) * Real.exp (-y / 2))) y :=
    hpow.fun_mul hexp
  have hf : HasDerivAt (fun t : ℝ ↦ f.eval t) (f.derivative.eval y) y := f.hasDerivAt y
  have hf' : HasDerivAt (fun t : ℝ ↦ f.derivative.eval t) (f.derivative.derivative.eval y) y :=
    f.derivative.hasDerivAt y
  have hinv : HasDerivAt (fun t : ℝ ↦ p / t - 1 / 2) (-p / y ^ 2) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p * t⁻¹) (p * (-(y ^ 2)⁻¹)) y :=
      (hasDerivAt_inv hy.ne').const_mul p
    have h2 : HasDerivAt (fun t : ℝ ↦ p / t - 1 / 2) (p * (-(y ^ 2)⁻¹)) y := by
      simpa [div_eq_mul_inv] using h1.sub_const (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    ring
  have hfac := hf'.fun_add (hinv.fun_mul hf)
  have hfull := hw.fun_mul hfac
  refine hfull.congr_deriv ?_
  have hpr : y ^ (p - 1) = y ^ p / y := by
    rw [Real.rpow_sub hy, Real.rpow_one]
  rw [hpr]
  dsimp only [radialProfileD2, p, f]
  field_simp [hy.ne']
  ring

private lemma radialProfile_ode {ℓ : ℝ} (n : ℕ) {y : ℝ} (hy : 0 < y) :
    radialProfileD1 ℓ n y + 2 * y * radialProfileD2 ℓ n y =
      ((ℓ * (ℓ + 1) / (2 * y) - (ℓ + 3 / 2) + y / 2) - 2 * (n : ℝ)) * radialProfile ℓ n y := by
  let p := (ℓ + 1) / 2
  let f := Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n
  have hlag := congrArg (Polynomial.eval y) (Polynomial.genLaguerre_ode ℝ (ℓ + 1 / 2) n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hlag
  dsimp only [radialProfileD1, radialProfileD2, radialProfile, p, f]
  have halg : y * f.derivative.derivative.eval y +
      ((ℓ + 1 / 2) + 1 - y) * f.derivative.eval y = -(n : ℝ) * f.eval y := by
    dsimp only [f]
    linear_combination hlag
  calc y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
          (f.derivative.eval y + (((ℓ + 1) / 2) / y - 1 / 2) * f.eval y) +
        2 * y * (y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
          (f.derivative.derivative.eval y + (2 * ((ℓ + 1) / 2) / y - 1) * f.derivative.eval y +
            (((ℓ + 1) / 2) * ((ℓ + 1) / 2 - 1) / y ^ 2 - ((ℓ + 1) / 2) / y + 1 / 4) * f.eval y))
      = y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
          (2 * (y * f.derivative.derivative.eval y +
              ((ℓ + 1 / 2) + 1 - y) * f.derivative.eval y) +
            (ℓ * (ℓ + 1) / (2 * y) - (ℓ + 3 / 2) + y / 2) * f.eval y) := by
          field_simp [hy.ne']
          ring
    _ = y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
          (2 * (-(n : ℝ) * f.eval y) +
            (ℓ * (ℓ + 1) / (2 * y) - (ℓ + 3 / 2) + y / 2) * f.eval y) := by
          rw [halg]
    _ = ((ℓ * (ℓ + 1) / (2 * y) - (ℓ + 3 / 2) + y / 2) - 2 * (n : ℝ)) *
          (y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) * f.eval y) := by
          ring

private lemma hasDerivAt_quad (ω t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 / 2 * ω * s ^ 2) (ω * t) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t).fun_pow 2
  exact (hp.const_mul (1 / 2 * ω)).congr_deriv (by ring)

/-- Every radial wavefunction `uₙ^(0)(x; ω, ℓ)` solves the radial oscillator Schroedinger
equation `-u'' + (V₀(x; ω, ℓ) - 2 n ω) u = 0` on `(0, ∞)` for all `n : ℕ`, `ω > 0`, and
`ℓ > 0`. -/
theorem radialWavefun_isSchrodingerSolOn {ω ℓ : ℝ} (hω : 0 < ω) (n : ℕ) :
    IsSchrodingerSolOn (Ioi (0 : ℝ)) (radialPotential ω ℓ) (radialEnergy ω n)
      (radialWavefun ω ℓ n) := by
  refine ⟨(radialWavefun_contDiffOn hω n).of_le (by norm_num), fun x (hx : 0 < x) ↦ ?_⟩
  let yfn : ℝ → ℝ := fun t ↦ 1 / 2 * ω * t ^ 2
  have hev1 : deriv (radialWavefun ω ℓ n) =ᶠ[nhds x]
      fun t ↦ radialNormConst ω ℓ n * (ω * t * radialProfileD1 ℓ n (yfn t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    have hyt : 0 < yfn t := by dsimp only [yfn]; positivity
    have hdu : HasDerivAt (radialWavefun ω ℓ n)
        (radialNormConst ω ℓ n * (radialProfileD1 ℓ n (yfn t) * (ω * t))) t := by
      have hg := (hasDerivAt_radialProfile (ℓ := ℓ) n hyt).comp t (hasDerivAt_quad ω t)
      exact (hg.const_mul (radialNormConst ω ℓ n)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hdu.deriv]
    ring
  have hyx : 0 < yfn x := by dsimp only [yfn]; positivity
  have hd2_y : HasDerivAt (fun t ↦ radialProfileD1 ℓ n (yfn t))
      (radialProfileD2 ℓ n (yfn x) * (ω * x)) x :=
    (hasDerivAt_radialProfileD1 n hyx).comp x (hasDerivAt_quad ω x)
  have hd2_lin : HasDerivAt (fun t ↦ ω * t) ω x := by
    simpa using (hasDerivAt_id x).const_mul ω
  have hd2 : HasDerivAt (fun t ↦ radialNormConst ω ℓ n * (ω * t * radialProfileD1 ℓ n (yfn t)))
      (radialNormConst ω ℓ n *
        (ω * radialProfileD1 ℓ n (yfn x) +
          ω * x * (radialProfileD2 ℓ n (yfn x) * (ω * x)))) x :=
    (hd2_lin.fun_mul hd2_y).const_mul (radialNormConst ω ℓ n)
  have hdd : deriv (deriv (radialWavefun ω ℓ n)) x =
      radialNormConst ω ℓ n * ω *
        (radialProfileD1 ℓ n (yfn x) + 2 * yfn x * radialProfileD2 ℓ n (yfn x)) := by
    rw [(hd2.congr_of_eventuallyEq hev1).deriv]
    dsimp only [yfn]
    ring
  rw [hdd, radialProfile_ode n hyx]
  have hu : radialWavefun ω ℓ n x = radialNormConst ω ℓ n * radialProfile ℓ n (yfn x) := rfl
  rw [hu, radialPotential_apply, radialEnergy_apply]
  dsimp only [yfn]
  field_simp [hω.ne', hx.ne']
  ring

/-! ### Section 3: `L²((0, ∞))` Orthonormality of Radial Wavefunctions -/

/-- Exact `L²((0, ∞))` orthonormality of the radial oscillator wavefunctions:
`∫ x in (0, ∞), uₖ^(0)(x; ω, ℓ) uₙ^(0)(x; ω, ℓ) dx = δₖₙ`. -/
theorem radialWavefun_orthonormal {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (k n : ℕ) :
    ∫ x in Ioi (0 : ℝ), radialWavefun ω ℓ k x * radialWavefun ω ℓ n x =
      if k = n then 1 else 0 := by
  let f : ℝ → ℝ := fun x ↦ 1 / 2 * ω * x ^ 2
  let f' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ω * x)
  have hf' : ∀ x ∈ Ioi (0 : ℝ), HasFDerivWithinAt f (f' x) (Ioi (0 : ℝ)) x := fun x _ ↦
    (hasDerivAt_quad ω x).hasFDerivAt.hasFDerivWithinAt
  have hfinj : InjOn f (Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    dsimp only [f] at hxy
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ (by positivity : 1 / 2 * ω ≠ 0) hxy
    nlinarith [sq_nonneg (x - y)]
  have hfimg : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx : 0 < x, rfl⟩
      change 0 < f x
      dsimp only [f]
      positivity
    · intro (hy : 0 < y)
      refine ⟨Real.sqrt (2 * y / ω), Real.sqrt_pos.mpr (by positivity), ?_⟩
      dsimp only [f]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hω.ne']
  let g : ℝ → ℝ := fun y ↦
    (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval y *
      (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval y * (y ^ (ℓ + 1 / 2) * Real.exp (-y))
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) measurableSet_Ioi hf' hfinj g
  rw [hfimg] at hcov
  have hlag_int : ∫ y in Ioi (0 : ℝ), g y =
      if k = n then Real.Gamma (ℓ + 1 / 2 + n + 1) / (Nat.factorial n : ℝ) else 0 :=
    Polynomial.integral_genLaguerre_mul (α := ℓ + 1 / 2) (by linarith) k n
  have hint_eq : ∫ x in Ioi (0 : ℝ),
        radialWavefun ω ℓ k x * radialWavefun ω ℓ n x =
      (radialNormConst ω ℓ k * radialNormConst ω ℓ n * (2 * ω) ^ (-(1 / 2 : ℝ))) *
        ∫ y in Ioi (0 : ℝ), g y := by
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hdet : |(f' x).det| = ω * x := by
      rw [ContinuousLinearMap.det, LinearMap.det_ring]
      simpa [f'] using abs_of_pos (mul_pos hω hx)
    rw [hdet, smul_eq_mul]
    have hfy : 0 < f x := by dsimp only [f]; positivity
    have hpow_y : (f x) ^ ((ℓ + 1) / 2) * (f x) ^ ((ℓ + 1) / 2) = f x * (f x) ^ ℓ := by
      rw [← Real.rpow_add hfy, show (ℓ + 1) / 2 + (ℓ + 1) / 2 = 1 + ℓ by ring,
        Real.rpow_add hfy, Real.rpow_one]
    have hpow_half : f x ^ (ℓ + 1 / 2) = f x ^ ℓ * f x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_add hfy]
    have hwx : ω * x = (2 * ω) ^ (1 / 2 : ℝ) * (f x) ^ (1 / 2 : ℝ) := by
      have hsq : (f x) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2 * ω) * x := by
        rw [← Real.sqrt_eq_rpow]
        dsimp only [f]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
      rw [hsq, ← Real.sqrt_eq_rpow]
      have h2w : Real.sqrt (2 * ω) * Real.sqrt (1 / 2 * ω) = ω := by
        rw [← Real.sqrt_mul (by positivity),
          show (2 * ω) * (1 / 2 * ω) = ω ^ 2 by ring, Real.sqrt_sq hω.le]
      calc ω * x = (Real.sqrt (2 * ω) * Real.sqrt (1 / 2 * ω)) * x := by rw [h2w]
        _ = Real.sqrt (2 * ω) * (Real.sqrt (1 / 2 * ω) * x) := by ring
    have h2w_cancel : (2 * ω) ^ (-(1 / 2 : ℝ)) * (2 * ω) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    have hexp_sq : Real.exp (-(f x) / 2) * Real.exp (-(f x) / 2) = Real.exp (-(f x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [radialWavefun, g]
    change radialNormConst ω ℓ k *
          (f x ^ ((ℓ + 1) / 2) * Real.exp (-(f x) / 2) *
            (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x)) *
          (radialNormConst ω ℓ n *
            (f x ^ ((ℓ + 1) / 2) * Real.exp (-(f x) / 2) *
              (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x))) =
        radialNormConst ω ℓ k * radialNormConst ω ℓ n * (2 * ω) ^ (-(1 / 2 : ℝ)) *
          (ω * x * ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
            (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x) *
            (f x ^ (ℓ + 1 / 2) * Real.exp (-(f x)))))
    calc radialNormConst ω ℓ k *
            (f x ^ ((ℓ + 1) / 2) * Real.exp (-(f x) / 2) *
              (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x)) *
            (radialNormConst ω ℓ n *
              (f x ^ ((ℓ + 1) / 2) * Real.exp (-(f x) / 2) *
                (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x)))
        = radialNormConst ω ℓ k * radialNormConst ω ℓ n *
            ((f x ^ ((ℓ + 1) / 2) * f x ^ ((ℓ + 1) / 2)) *
              (Real.exp (-(f x) / 2) * Real.exp (-(f x) / 2)) *
              ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
                (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x))) := by ring
      _ = radialNormConst ω ℓ k * radialNormConst ω ℓ n *
            ((f x * f x ^ ℓ) * Real.exp (-(f x)) *
              ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
                (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x))) := by
            rw [hpow_y, hexp_sq]
      _ = radialNormConst ω ℓ k * radialNormConst ω ℓ n *
            (((2 * ω) ^ (-(1 / 2 : ℝ)) * (2 * ω) ^ (1 / 2 : ℝ)) *
              (f x * f x ^ ℓ) * Real.exp (-(f x)) *
              ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
                (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x))) := by
            rw [h2w_cancel, one_mul]
      _ = radialNormConst ω ℓ k * radialNormConst ω ℓ n * (2 * ω) ^ (-(1 / 2 : ℝ)) *
            (((2 * ω) ^ (1 / 2 : ℝ) * (f x) ^ (1 / 2 : ℝ)) *
              ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
                (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x) *
                (f x ^ ℓ * (f x) ^ (1 / 2 : ℝ) * Real.exp (-(f x))))) := by
            have hfx_sq : f x ^ (1 / 2 : ℝ) * f x ^ (1 / 2 : ℝ) = f x := by
              rw [← Real.rpow_add hfy]
              norm_num
            calc radialNormConst ω ℓ k * radialNormConst ω ℓ n *
                  ((2 * ω) ^ (-(1 / 2 : ℝ)) * (2 * ω) ^ (1 / 2 : ℝ) * (f x * f x ^ ℓ) *
                    Real.exp (-(f x)) *
                    ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
                      (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x)))
                = radialNormConst ω ℓ k * radialNormConst ω ℓ n *
                    ((2 * ω) ^ (-(1 / 2 : ℝ)) * (2 * ω) ^ (1 / 2 : ℝ) *
                      ((f x ^ (1 / 2 : ℝ) * f x ^ (1 / 2 : ℝ)) * f x ^ ℓ) *
                      Real.exp (-(f x)) *
                      ((Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (f x) *
                        (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) n).eval (f x))) := by
                      rw [hfx_sq]
              _ = _ := by ring
      _ = _ := by rw [← hwx, ← hpow_half]
  rw [hint_eq, hlag_int]
  by_cases hkn : k = n
  · subst hkn
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hgam := Polynomial.Gamma_add_nat_add_one_div_factorial (α := ℓ + 1 / 2) (by linarith) k
    have hnorm_pos : 0 < Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2) :=
      radial_choose_gamma_pos hℓ k
    have h2w_pos : 0 < 2 * ω := by linarith
    have hgam_eq : Real.Gamma (ℓ + 1 / 2 + k + 1) / (Nat.factorial k : ℝ) =
        Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2) := by
      rw [hgam]
      have harg : ℓ + 1 / 2 + 1 = ℓ + 3 / 2 := by ring
      rw [harg, mul_comm]
    rw [hgam_eq]
    simp only [radialNormConst_apply]
    have hA : (2 * ω) ^ ((1 : ℝ) / 4) * (2 * ω) ^ ((1 : ℝ) / 4) * (2 * ω) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add h2w_pos, ← Real.rpow_add h2w_pos]
      norm_num
    have hB : (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ)) *
          (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ)) *
          (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) = 1 := by
      nth_rw 3 [← Real.rpow_one (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2))]
      rw [← Real.rpow_add hnorm_pos, ← Real.rpow_add hnorm_pos]
      norm_num
    calc ((2 * ω) ^ ((1 : ℝ) / 4) *
            (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ)) *
            ((2 * ω) ^ ((1 : ℝ) / 4) *
              (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ))) *
            (2 * ω) ^ (-(1 / 2 : ℝ))) *
          (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2))
        = ((2 * ω) ^ ((1 : ℝ) / 4) * (2 * ω) ^ ((1 : ℝ) / 4) * (2 * ω) ^ (-(1 / 2 : ℝ))) *
            ((Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ)) *
              (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2)) ^ (-(1 / 2 : ℝ)) *
              (Ring.choose (ℓ + 1 / 2 + k) k * Real.Gamma (ℓ + 3 / 2))) := by ring
      _ = 1 := by rw [hA, hB, mul_one]
  · simp [hkn]

/-! ### Section 4: Radial Oscillator Shape Invariance and Ladder Identity -/

private lemma radialWavefun_logDeriv {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) :
    ∀ t ∈ Ioi (0 : ℝ),
      deriv (radialWavefun ω ℓ 0) t / radialWavefun ω ℓ 0 t = (ℓ + 1) / t - ω * t / 2 := by
  intro t (ht : 0 < t)
  let y := 1 / 2 * ω * t ^ 2
  have hy : 0 < y := by dsimp only [y]; positivity
  have hdu : HasDerivAt (radialWavefun ω ℓ 0)
      (radialNormConst ω ℓ 0 * (radialProfileD1 ℓ 0 y * (ω * t))) t := by
    have hg := (hasDerivAt_radialProfile (ℓ := ℓ) 0 hy).comp t (hasDerivAt_quad ω t)
    exact (hg.const_mul (radialNormConst ω ℓ 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hdu.deriv]
  have hu0 : radialWavefun ω ℓ 0 t = radialNormConst ω ℓ 0 * radialProfile ℓ 0 y := rfl
  rw [hu0]
  have hN : radialNormConst ω ℓ 0 ≠ 0 := (radialNormConst_pos hω hℓ 0).ne'
  dsimp only [radialProfileD1, radialProfile]
  rw [Polynomial.genLaguerre_zero, Polynomial.derivative_one, Polynomial.eval_zero,
    Polynomial.eval_one]
  dsimp only [y]
  field_simp [hN, ht.ne', hω.ne',
    (Real.rpow_pos_of_pos hy ((ℓ + 1) / 2)).ne', (Real.exp_pos (-y / 2)).ne']
  ring

/-- **Radial oscillator shape invariance**: the ground-state Darboux partner potential equals
`radialPotential ω (ℓ + 1) x + 2 ω`, giving parameter shift `ℓ ↦ ℓ + 1` and constant remainder
`R = 2 ω`. -/
theorem radialPotential_darboux {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) {x : ℝ} (hx : 0 < x) :
    darbouxPotential (radialPotential ω ℓ) (radialWavefun ω ℓ 0) x =
      radialPotential ω (ℓ + 1) x + 2 * ω := by
  have hev : (fun t ↦ deriv (radialWavefun ω ℓ 0) t / radialWavefun ω ℓ 0 t) =ᶠ[nhds x]
      fun t ↦ (ℓ + 1) / t - ω * t / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact radialWavefun_logDeriv hω hℓ t ht
  have hd : HasDerivAt (fun t ↦ (ℓ + 1) / t - ω * t / 2)
      (-(ℓ + 1) / x ^ 2 - ω / 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (ℓ + 1) * t⁻¹) ((ℓ + 1) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx.ne').const_mul (ℓ + 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ ω / 2 * t) (ω / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (ω / 2)
    have hsub := h1.fun_sub h2
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · ring
    · ring
  rw [darbouxPotential_apply, (hd.congr_of_eventuallyEq hev).deriv]
  simp only [radialPotential_apply]
  ring

/-- **Radial oscillator annihilation ladder identity**:
`(∂ₓ - (ln u₀^(0))') uₙ₊₁^(0)(x; ω, ℓ) = -√(2 ω (n + 1)) uₙ^(0)(x; ω, ℓ + 1)`. -/
theorem radialWavefun_intertwine {ω ℓ : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (n : ℕ) {x : ℝ}
    (hx : 0 < x) :
    darbouxState (radialWavefun ω ℓ 0) (radialWavefun ω ℓ (n + 1)) x =
      -Real.sqrt (2 * ω * (n + 1)) * radialWavefun ω (ℓ + 1) n x := by
  let y := 1 / 2 * ω * x ^ 2
  have hy : 0 < y := by dsimp only [y]; positivity
  have hdu : HasDerivAt (radialWavefun ω ℓ (n + 1))
      (radialNormConst ω ℓ (n + 1) * (radialProfileD1 ℓ (n + 1) y * (ω * x))) x := by
    have hg := (hasDerivAt_radialProfile (ℓ := ℓ) (n + 1) hy).comp x (hasDerivAt_quad ω x)
    exact (hg.const_mul (radialNormConst ω ℓ (n + 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [darbouxState_apply, hdu.deriv, radialWavefun_logDeriv hω hℓ x hx]
  have hder_lag : (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) (n + 1)).derivative =
      -Polynomial.genLaguerre ℝ (ℓ + 1 + 1 / 2) n := by
    rw [Polynomial.derivative_genLaguerre_succ, show ℓ + 1 / 2 + 1 = ℓ + 1 + 1 / 2 by ring]
  have hgam1 :=
    Polynomial.Gamma_add_nat_add_one_div_factorial (α := ℓ + 1 / 2) (by linarith) (n + 1)
  have hgam2 :=
    Polynomial.Gamma_add_nat_add_one_div_factorial (α := ℓ + 1 + 1 / 2) (by linarith) n
  have hpos1 : 0 < Ring.choose (ℓ + 1 / 2 + ↑(n + 1)) (n + 1) * Real.Gamma (ℓ + 3 / 2) :=
    radial_choose_gamma_pos hℓ (n + 1)
  have hpos2 : 0 < Ring.choose (ℓ + 1 + 1 / 2 + n) n * Real.Gamma (ℓ + 1 + 3 / 2) :=
    radial_choose_gamma_pos (by linarith) n
  have hratio_sq : (Ring.choose (ℓ + 1 + 1 / 2 + n) n * Real.Gamma (ℓ + 1 + 3 / 2)) /
      (Ring.choose (ℓ + 1 / 2 + ↑(n + 1)) (n + 1) * Real.Gamma (ℓ + 3 / 2)) = (n : ℝ) + 1 := by
    have h1 : Ring.choose (ℓ + 1 / 2 + ↑(n + 1)) (n + 1) * Real.Gamma (ℓ + 3 / 2) =
        Real.Gamma (ℓ + 1 / 2 + ↑(n + 1) + 1) / (Nat.factorial (n + 1) : ℝ) := by
      rw [hgam1]
      have harg : ℓ + 1 / 2 + 1 = ℓ + 3 / 2 := by ring
      rw [harg, mul_comm]
    have h2 : Ring.choose (ℓ + 1 + 1 / 2 + n) n * Real.Gamma (ℓ + 1 + 3 / 2) =
        Real.Gamma (ℓ + 1 + 1 / 2 + n + 1) / (Nat.factorial n : ℝ) := by
      rw [hgam2]
      have harg : ℓ + 1 + 1 / 2 + 1 = ℓ + 1 + 3 / 2 := by ring
      rw [harg, mul_comm]
    rw [h1, h2, show ℓ + 1 + 1 / 2 + n + 1 = ℓ + 1 / 2 + ↑(n + 1) + 1 by push_cast; ring]
    have hnf : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hgne : Real.Gamma (ℓ + 1 / 2 + ↑(n + 1) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hnf, hgne]
  have hnorm_rel : radialNormConst ω ℓ (n + 1) =
      Real.sqrt (n + 1) * radialNormConst ω (ℓ + 1) n := by
    rw [radialNormConst_apply, radialNormConst_apply, Real.sqrt_eq_rpow, ← hratio_sq]
    rw [Real.div_rpow hpos2.le hpos1.le, Real.rpow_neg hpos1.le, Real.rpow_neg hpos2.le]
    have h2_pos :
        0 < (Ring.choose (ℓ + 1 + 1 / 2 + ↑n) n * Real.Gamma (ℓ + 1 + 3 / 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hpos2 _
    set A := (2 * ω) ^ ((1 : ℝ) / 4)
    set B₁ := (Ring.choose (ℓ + 1 / 2 + ↑(n + 1)) (n + 1) * Real.Gamma (ℓ + 3 / 2)) ^ (1 / 2 : ℝ)
    set B₂ := (Ring.choose (ℓ + 1 + 1 / 2 + ↑n) n * Real.Gamma (ℓ + 1 + 3 / 2)) ^ (1 / 2 : ℝ)
    have hB₂ : B₂ ≠ 0 := h2_pos.ne'
    calc A * B₁⁻¹ = A * B₁⁻¹ * (B₂ * B₂⁻¹) := by rw [mul_inv_cancel₀ hB₂, mul_one]
      _ = B₂ / B₁ * (A * B₂⁻¹) := by rw [div_eq_mul_inv]; ring
  have hy_pow : y ^ ((ℓ + 1 + 1) / 2) = y ^ ((ℓ + 1) / 2) * y ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hwx : ω * x = Real.sqrt (2 * ω) * y ^ (1 / 2 : ℝ) := by
    have hsq : y ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2 * ω) * x := by
      rw [← Real.sqrt_eq_rpow]
      dsimp only [y]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
    rw [hsq]
    have h2w : Real.sqrt (2 * ω) * Real.sqrt (1 / 2 * ω) = ω := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * ω) * (1 / 2 * ω) = ω ^ 2 by ring, Real.sqrt_sq hω.le]
    calc ω * x = (Real.sqrt (2 * ω) * Real.sqrt (1 / 2 * ω)) * x := by rw [h2w]
      _ = Real.sqrt (2 * ω) * (Real.sqrt (1 / 2 * ω) * x) := by ring
  have hsqrt_prod : Real.sqrt (2 * ω) * Real.sqrt (n + 1) = Real.sqrt (2 * ω * (n + 1)) := by
    rw [← Real.sqrt_mul (by positivity)]
  rw [radialWavefun_apply, radialWavefun_apply]
  dsimp only [radialProfileD1]
  rw [hder_lag, Polynomial.eval_neg]
  have hcancel : (((ℓ + 1) / 2 / y - 1 / 2) * (ω * x)) = (ℓ + 1) / x - ω * x / 2 := by
    dsimp only [y]
    field_simp [hx.ne', hω.ne']
  have hy_eq : 1 / 2 * ω * x ^ 2 = y := rfl
  rw [hy_eq, hy_pow, hnorm_rel]
  calc Real.sqrt (↑n + 1) * radialNormConst ω (ℓ + 1) n *
          (y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
            (-(Polynomial.genLaguerre ℝ (ℓ + 1 + 1 / 2) n).eval y +
              ((ℓ + 1) / 2 / y - 1 / 2) *
                (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) (n + 1)).eval y) * (ω * x)) -
        ((ℓ + 1) / x - ω * x / 2) *
          (Real.sqrt (↑n + 1) * radialNormConst ω (ℓ + 1) n *
            (y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2) *
              (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) (n + 1)).eval y))
      = Real.sqrt (↑n + 1) * radialNormConst ω (ℓ + 1) n *
          (y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2)) *
          ((-(Polynomial.genLaguerre ℝ (ℓ + 1 + 1 / 2) n).eval y) * (ω * x) +
            ((((ℓ + 1) / 2 / y - 1 / 2) * (ω * x)) - ((ℓ + 1) / x - ω * x / 2)) *
              (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) (n + 1)).eval y) := by ring
    _ = Real.sqrt (↑n + 1) * radialNormConst ω (ℓ + 1) n *
          (y ^ ((ℓ + 1) / 2) * Real.exp (-y / 2)) *
          ((-(Polynomial.genLaguerre ℝ (ℓ + 1 + 1 / 2) n).eval y) *
            (Real.sqrt (2 * ω) * y ^ (1 / 2 : ℝ))) := by
          rw [hcancel, sub_self, zero_mul, add_zero, hwx]
    _ = -(Real.sqrt (2 * ω) * Real.sqrt (↑n + 1)) *
          (radialNormConst ω (ℓ + 1) n *
            (y ^ ((ℓ + 1) / 2) * y ^ (1 / 2 : ℝ) * Real.exp (-y / 2) *
              (Polynomial.genLaguerre ℝ (ℓ + 1 + 1 / 2) n).eval y)) := by ring
    _ = _ := by rw [hsqrt_prod]

end Papers.arxiv_2409_09503

end
