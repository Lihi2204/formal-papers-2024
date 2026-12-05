module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein Ellipses and Chebyshev Approximation (Trefethen Theorems 8.1 and 8.2, Eq. 7)

Unconditional formalization (under standard Lean axioms) of the analytic Chebyshev approximation
error bound cited as Equation (7) (Section 3.1.1, lines 585–588) of O'Brien and Sünderhauf,
"Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`), proved via Cauchy's theorem
on horizontal strips and Fourier series convergence on `AddCircle (2 * π)`.

## Main definitions

* `Papers.arxiv_2409_07332.bernsteinEllipse`:
  open Bernstein ellipse `E_ρ = { cos w | |Im w| < log ρ } = { (ζ + ζ⁻¹)/2 | ρ⁻¹ < |ζ| < ρ }`.
* `Papers.arxiv_2409_07332.chebyshevTrunc`:
  degree-`≤ d` Chebyshev projection polynomial of a real function on `[-1, 1]`.

## Main results

* `Papers.arxiv_2409_07332.mem_bernsteinEllipse_iff_joukowsky`:
  equivalence between the strip parametrization `cos w` and the Joukowsky annulus
  `{ (ζ + ζ⁻¹)/2 | ρ⁻¹ < |ζ| < ρ }`.
* `Papers.arxiv_2409_07332.chebyshevApprox_error_le`:
  **Equation (7)** (Trefethen Theorems 8.1 and 8.2, line 587) — for any `F` holomorphic on
  `E_ρ` (`ρ > 1`) with `‖F z - c₀‖ ≤ M` on `E_ρ` and agreeing with `f : ℝ → ℝ` on `[-1, 1]`,
  `∀ x ∈ [-1, 1], |f x - (chebyshevTrunc f d).eval x| ≤ (2 * M / (ρ - 1)) * ρ ^ (-d)`.
-/

public section

namespace Papers.arxiv_2409_07332

open Polynomial MeasureTheory Filter
open scoped Real Topology

/-- The open Bernstein ellipse `E_ρ = { cos w | |Im w| < log ρ }` with foci `±1` and
semi-major axis `(ρ + ρ⁻¹) / 2` (Section 3.1.1, line 585). -/
public def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ w : ℂ, |w.im| < Real.log ρ ∧ z = Complex.cos w}

/-- Defining membership characterization of `bernsteinEllipse`. -/
public theorem mem_bernsteinEllipse_iff (ρ : ℝ) (z : ℂ) :
    z ∈ bernsteinEllipse ρ ↔ ∃ w : ℂ, |w.im| < Real.log ρ ∧ z = Complex.cos w := by
  rfl

/-- Equivalence between `bernsteinEllipse ρ` and the Joukowsky image of the open annulus
`ρ⁻¹ < ‖ζ‖ < ρ`. -/
public theorem mem_bernsteinEllipse_iff_joukowsky {ρ : ℝ} (hρ : 1 < ρ) (z : ℂ) :
    z ∈ bernsteinEllipse ρ ↔ ∃ ζ : ℂ, ρ⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < ρ ∧ z = (ζ + ζ⁻¹) / 2 := by
  have hρpos : 0 < ρ := by linarith
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Complex.exp (Complex.I * w), ?_, ?_, ?_⟩
    · rw [Complex.norm_exp]
      have him : (Complex.I * w).re = -w.im := by simp
      rw [him, ← Real.exp_log hρpos, ← Real.exp_neg, Real.exp_lt_exp]
      have := (abs_lt.mp hw).2
      linarith
    · rw [Complex.norm_exp]
      have him : (Complex.I * w).re = -w.im := by simp
      rw [him, ← Real.exp_log hρpos, Real.exp_lt_exp]
      have := (abs_lt.mp hw).1
      linarith
    · rw [Complex.cos, show w * Complex.I = Complex.I * w by ring,
        show -w * Complex.I = -(Complex.I * w) by ring, Complex.exp_neg]
  · rintro ⟨ζ, hlo, hhi, rfl⟩
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hlo
      linarith [inv_pos.mpr hρpos]
    let w : ℂ := -Complex.I * Complex.log ζ
    refine ⟨w, ?_, ?_⟩
    · have hwim : w.im = -Real.log ‖ζ‖ := by simp [w, Complex.log_re]
      rw [hwim, abs_neg, abs_lt]
      constructor
      · rw [← Real.log_inv]
        exact Real.log_lt_log (inv_pos.mpr hρpos) hlo
      · exact Real.log_lt_log (norm_pos_iff.mpr hζ0) hhi
    · have hexp : Complex.exp (Complex.I * w) = ζ := by
        have h1 : Complex.I * w = Complex.log ζ := by
          simp only [w]
          have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -Complex.log ζ * hi
        rw [h1, Complex.exp_log hζ0]
      rw [Complex.cos, show w * Complex.I = Complex.I * w by ring,
        show -w * Complex.I = -(Complex.I * w) by ring, Complex.exp_neg, hexp]

/-- Every point of `[-1, 1]` lies in `bernsteinEllipse ρ` for `ρ > 1`. -/
public theorem ofReal_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : (x : ℂ) ∈ bernsteinEllipse ρ := by
  refine ⟨(Real.arccos x : ℂ), ?_, ?_⟩
  · simp [Real.log_pos hρ]
  · rw [← Complex.ofReal_cos, Real.cos_arccos hx.1 hx.2]

private theorem cosPeriodic (f : ℝ → ℝ) :
    Function.Periodic (fun θ : ℝ ↦ (f (Real.cos θ) : ℂ)) (2 * Real.pi) := fun θ ↦ by
  simp [Real.cos_add_two_pi]

/-- Periodic lift of `θ ↦ (f (Real.cos θ) : ℂ)` to `AddCircle (2 * π)`. -/
private noncomputable def cosPeriodicLift (f : ℝ → ℝ) : AddCircle (2 * Real.pi) → ℂ :=
  (cosPeriodic f).lift

private theorem cosPeriodicLift_coe (f : ℝ → ℝ) (θ : ℝ) :
    cosPeriodicLift f (θ : AddCircle (2 * Real.pi)) = (f (Real.cos θ) : ℂ) :=
  (cosPeriodic f).lift_coe θ

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The `k`-th real Chebyshev-Fourier coefficient `c_k = Re(fourierCoeff (f ∘ cos) k)`. -/
public noncomputable def chebyshevFourierCoeff (f : ℝ → ℝ) (k : ℤ) : ℝ :=
  (fourierCoeff (cosPeriodicLift f) k).re

/-- Degree-`≤ d` Chebyshev projection polynomial of `f : ℝ → ℝ` on `[-1, 1]`:
`c_0 + ∑_{k=1}^d (2 c_k) T_k(X)`. -/
public noncomputable def chebyshevTrunc (f : ℝ → ℝ) (d : ℕ) : ℝ[X] :=
  Polynomial.C (chebyshevFourierCoeff f 0) +
    ∑ k ∈ Finset.Icc 1 d,
      Polynomial.C (2 * chebyshevFourierCoeff f (k : ℤ)) * Polynomial.Chebyshev.T ℝ k

/-- `chebyshevTrunc f d` has degree at most `d`. -/
public theorem natDegree_chebyshevTrunc_le (f : ℝ → ℝ) (d : ℕ) :
    (chebyshevTrunc f d).natDegree ≤ d := by
  unfold chebyshevTrunc
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.Chebyshev.natDegree_T]
  simpa using hkd

private theorem eval_chebyshevTrunc_cos (f : ℝ → ℝ) (d : ℕ) (θ : ℝ) :
    (chebyshevTrunc f d).eval (Real.cos θ) =
      chebyshevFourierCoeff f 0 +
        ∑ k ∈ Finset.range d,
          2 * chebyshevFourierCoeff f ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  unfold chebyshevTrunc
  rw [eval_add, eval_C]
  have hsum :
      (∑ k ∈ Finset.Icc 1 d,
        C (2 * chebyshevFourierCoeff f (k : ℤ)) * Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) =
      ∑ k ∈ Finset.Icc 1 d,
        (C (2 * chebyshevFourierCoeff f (k : ℤ)) * Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) :=
    map_sum (Polynomial.evalRingHom (Real.cos θ)) _ _
  rw [hsum]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [eval_mul, eval_C, Polynomial.Chebyshev.T_real_cos]
    simp

private theorem fourier_two_pi_neg (k : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  push_cast
  field_simp [hpi]

private theorem fourier_two_pi (k : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  push_cast
  field_simp [hpi]

private theorem integral_exp_I_mul_nat_eq_zero {n : ℕ} (hn : 0 < n) :
    ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) = 0 := by
  let a : ℂ := Complex.I * (n : ℂ)
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ a⁻¹ * Complex.exp (a * (t : ℂ)))
        (Complex.exp (a * (x : ℂ))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
    have h2 := (Complex.hasDerivAt_exp (a * (x : ℂ))).comp x h1
    have h3 := h2.const_mul a⁻¹
    have hsimp : a⁻¹ * (Complex.exp (a * (x : ℂ)) * a) = Complex.exp (a * (x : ℂ)) := by
      field_simp [ha]
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp : Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have : a * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [a]; push_cast; ring
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private theorem fourierCoeff_cosPeriodicLift_neg (f : ℝ → ℝ) (k : ℤ) :
    fourierCoeff (cosPeriodicLift f) (-k) = fourierCoeff (cosPeriodicLift f) k := by
  rw [fourierCoeff_eq_intervalIntegral _ (-k) 0, fourierCoeff_eq_intervalIntegral _ k 0]
  congr 1
  simp only [zero_add, smul_eq_mul, cosPeriodicLift_coe, neg_neg, fourier_two_pi]
  have hper : Function.Periodic
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (f (Real.cos x) : ℂ))
      (2 * Real.pi) := by
    intro x
    dsimp only
    have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
      have h1 : -Complex.I * (k : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (k : ℂ) * (x : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, Real.cos_add_two_pi]
  have hneg :
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (f (Real.cos x) : ℂ)) =
      ∫ x : ℝ in (-(2 * Real.pi))..(0 : ℝ),
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (f (Real.cos x) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (f (Real.cos x) : ℂ))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.ofReal_neg, Real.cos_neg]
    congr 2; ring
  rw [hneg]
  simpa [neg_add_cancel] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0

/-- **Trefethen Theorem 8.1 (Chebyshev coefficient decay)** (line 585):
if `F : ℂ → ℂ` is holomorphic on `bernsteinEllipse ρ` (`ρ > 1`), satisfies `‖F z - c₀‖ ≤ M` on
`bernsteinEllipse ρ` (`M ≥ 0`), and agrees with `f : ℝ → ℝ` on `[-1, 1]`, then for every nonzero
`k : ℤ`, `‖fourierCoeff (cosPeriodicLift f) k‖ ≤ M * ρ ^ (-|k|)`. -/
private theorem fourierCoeff_bernstein_bound {ρ M : ℝ} (hρ : 1 < ρ)
    {c₀ : ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bernsteinEllipse ρ))
    (hFbnd : ∀ z ∈ bernsteinEllipse ρ, ‖F z - c₀‖ ≤ M)
    {f : ℝ → ℝ} (hfF : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (f x : ℂ) = F x) :
    ∀ k : ℤ, k ≠ 0 →
      ‖fourierCoeff (cosPeriodicLift f) k‖ ≤ M * ρ ^ (-(k.natAbs : ℤ)) := by
  have hg_eq : ∀ θ : ℝ, (f (Real.cos θ) : ℂ) = F (Complex.cos θ) := fun θ ↦ by
    rw [hfF (Real.cos θ) (Real.cos_mem_Icc θ), Complex.ofReal_cos]
  have hF_strip : ∀ w : ℂ, |w.im| < Real.log ρ → Complex.cos w ∈ bernsteinEllipse ρ :=
    fun w hw ↦ ⟨w, hw, rfl⟩
  have hneg_nat : ∀ n : ℕ, 0 < n →
      ‖fourierCoeff (cosPeriodicLift f) (-(n : ℤ))‖ ≤ M * ρ ^ (-(n : ℤ)) := by
    intro n hn
    have hη_bound : ∀ η : ℝ, 0 < η → η < Real.log ρ →
        ‖fourierCoeff (cosPeriodicLift f) (-(n : ℤ))‖ ≤ M * Real.exp (-(n * η)) := by
      intro η hηpos hηlt
      let h : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (n : ℂ) * w) * (F (Complex.cos w) - c₀)
      have hrect_sub :
          (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ℂ Set.uIcc (0 : ℝ) η) ⊆
            {w : ℂ | |w.im| < Real.log ρ} := by
        intro w hw
        change |w.im| < Real.log ρ
        have him : w.im ∈ Set.Icc (0 : ℝ) η := by
          simpa [Set.uIcc_of_le hηpos.le] using hw.2
        rw [abs_of_nonneg him.1]
        exact lt_of_le_of_lt him.2 hηlt
      have hdiff_h : DifferentiableOn ℂ h
          (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ℂ Set.uIcc (0 : ℝ) η) := by
        refine DifferentiableOn.mul ?_ ?_
        · exact ((differentiable_id.const_mul _).cexp).differentiableOn
        · refine DifferentiableOn.sub ?_ (differentiableOn_const c₀)
          exact hF.comp Complex.differentiable_cos.differentiableOn fun w hw ↦
            hF_strip w (hrect_sub hw)
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h 0
        ((2 * Real.pi : ℝ) + η * Complex.I) (by simpa using hdiff_h)
      have hvert :
          (∫ y : ℝ in (0 : ℝ)..η, h (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y : ℝ in (0 : ℝ)..η, h ((0 : ℂ) + (y : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp only [h, zero_add]
        have hexp :
            Complex.exp (Complex.I * (n : ℂ) * (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
            Complex.exp (Complex.I * (n : ℂ) * ((y : ℂ) * Complex.I)) := by
          have h1 : Complex.I * (n : ℂ) * (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
              Complex.I * (n : ℂ) * ((y : ℂ) * Complex.I) +
                (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
        have hcos : Complex.cos (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
            Complex.cos ((y : ℂ) * Complex.I) := by
          rw [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cos_add_two_pi]
        rw [hexp, hcos]
      have hshift :
          (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h (x : ℂ)) =
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (η : ℂ) * Complex.I) := by
        simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add] at hcauchy
        rw [hvert] at hcauchy
        have h1 : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + 0 * Complex.I)) -
            (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (η : ℂ) * Complex.I)) = 0 := by
          linear_combination hcauchy
        simpa using sub_eq_zero.mp h1
      have hfc_eq : fourierCoeff (cosPeriodicLift f) (-(n : ℤ)) =
          ((2 * Real.pi : ℝ)⁻¹ : ℝ) •
            ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (η : ℂ) * Complex.I) := by
        rw [fourierCoeff_eq_intervalIntegral _ (-(n : ℤ)) 0, zero_add, one_div]
        congr 1
        have hbot :
            (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
              fourier (T := 2 * Real.pi) (-(-(n : ℤ))) (x : AddCircle (2 * Real.pi)) •
                cosPeriodicLift f (x : AddCircle (2 * Real.pi))) =
            ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h (x : ℂ) := by
          have hint1 : IntervalIntegrable
              (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * F (Complex.cos x))
              volume 0 (2 * Real.pi) := by
            have hc : ContinuousOn (fun w : ℂ ↦ F (Complex.cos w))
                (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ℂ Set.uIcc (0 : ℝ) η) :=
              (hF.comp Complex.differentiable_cos.differentiableOn fun w hw ↦
                hF_strip w (hrect_sub hw)).continuousOn
            have hcr : ContinuousOn (fun x : ℝ ↦ F (Complex.cos (x : ℂ)))
                (Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
              hc.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
                ⟨by simpa using hx, by simp [hηpos.le]⟩
            exact (ContinuousOn.mul (by fun_prop) hcr).intervalIntegrable
          have hint2 : IntervalIntegrable
              (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * c₀)
              volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (by fun_prop) _ _
          have hsub_int :
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h (x : ℂ)) =
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * F (Complex.cos x)) -
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * c₀) := by
            rw [← intervalIntegral.integral_sub hint1 hint2]
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            simp only [h]; ring
          have hc0_zero :
              (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * c₀) = 0 := by
            rw [intervalIntegral.integral_mul_const, integral_exp_I_mul_nat_eq_zero hn, zero_mul]
          rw [hsub_int, hc0_zero, sub_zero]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [neg_neg, smul_eq_mul, cosPeriodicLift_coe, fourier_two_pi, Int.cast_natCast,
            hg_eq]
        rw [hbot, hshift]
      rw [hfc_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
      have hbound_top : ∀ x ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖h ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ M * Real.exp (-(n * η)) := by
        intro x _
        simp only [h, norm_mul, Complex.norm_exp]
        have hre : (Complex.I * (n : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I)).re = -(n * η) := by
          simp
        rw [hre, mul_comm]
        have hmem : Complex.cos ((x : ℂ) + (η : ℂ) * Complex.I) ∈ bernsteinEllipse ρ := by
          refine hF_strip _ ?_
          simp [abs_of_pos hηpos, hηlt]
        exact mul_le_mul_of_nonneg_right (hFbnd _ hmem) (Real.exp_nonneg _)
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_top
      rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (η : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ * (M * Real.exp (-(n * η)) * (2 * Real.pi)) := by gcongr
        _ = M * Real.exp (-(n * η)) := by
            have hpi : (2 * Real.pi) ≠ 0 := by positivity
            field_simp [hpi]
    have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
    let ηSeq : ℕ → ℝ := fun m ↦ Real.log ρ * (1 - 1 / ((m : ℝ) + 2))
    have hη_tend : Tendsto ηSeq atTop (𝓝 (Real.log ρ)) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun m : ℕ ↦ 1 - (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h1
      have h3 := h2.const_mul (Real.log ρ)
      rw [sub_zero, mul_one] at h3
      exact h3
    have hbound_tend : Tendsto (fun m : ℕ ↦ M * Real.exp (-(n * ηSeq m))) atTop
        (𝓝 (M * Real.exp (-(n * Real.log ρ)))) := by
      have h1 : Tendsto (fun m : ℕ ↦ -((n : ℝ) * ηSeq m)) atTop (𝓝 (-((n : ℝ) * Real.log ρ))) :=
        (hη_tend.const_mul (n : ℝ)).neg
      exact (Real.continuous_exp.tendsto _ |>.comp h1).const_mul M
    have hle_exp : ‖fourierCoeff (cosPeriodicLift f) (-(n : ℤ))‖ ≤
        M * Real.exp (-(n * Real.log ρ)) := by
      refine ge_of_tendsto hbound_tend (Eventually.of_forall fun m ↦ ?_)
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1div : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have h1div_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have hηpos : 0 < ηSeq m := mul_pos hlog_pos (by linarith)
      have hηlt : ηSeq m < Real.log ρ := by
        have : 1 - 1 / ((m : ℝ) + 2) < 1 := by linarith
        nlinarith
      exact hη_bound (ηSeq m) hηpos hηlt
    have hrpow : Real.exp (-((n : ℝ) * Real.log ρ)) = ρ ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rwa [hrpow] at hle_exp
  intro k hk
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have hn : 0 < n := by omega
    rw [← fourierCoeff_cosPeriodicLift_neg f (n : ℤ)]
    simpa using hneg_nat n hn
  · have hn : 0 < n := by omega
    simpa using hneg_nat n hn

/-- **Equation (7)** (Trefethen Theorems 8.1 and 8.2, Section 3.1.1, line 587):
if `F : ℂ → ℂ` is holomorphic on `bernsteinEllipse ρ` (`ρ > 1`), satisfies `‖F z - c₀‖ ≤ M` for
all `z ∈ bernsteinEllipse ρ` (for any constant offset `c₀ : ℂ`, including `c₀ = 0`), and agrees
with `f : ℝ → ℝ` on `[-1, 1]`, then the degree-`≤ d` Chebyshev projection `chebyshevTrunc f d`
satisfies:
`∀ x ∈ [-1, 1], |f x - (chebyshevTrunc f d).eval x| ≤ (2 * M / (ρ - 1)) * ρ ^ (-d)`. -/
public theorem chebyshevApprox_error_le {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    {c₀ : ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (bernsteinEllipse ρ))
    (hFbnd : ∀ z ∈ bernsteinEllipse ρ, ‖F z - c₀‖ ≤ M)
    {f : ℝ → ℝ} (hfF : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (f x : ℂ) = F x) (d : ℕ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - (chebyshevTrunc f d).eval x| ≤ (2 * M / (ρ - 1)) * ρ ^ (-(d : ℤ)) := by
  have hρpos : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hinv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρpos.le
  have hg_cont_real : Continuous (fun θ : ℝ ↦ (f (Real.cos θ) : ℂ)) := by
    have heq : (fun θ : ℝ ↦ (f (Real.cos θ) : ℂ)) = fun θ : ℝ ↦ F (Complex.cos θ) := by
      funext θ
      rw [hfF (Real.cos θ) (Real.cos_mem_Icc θ), Complex.ofReal_cos]
    rw [heq]
    exact hF.continuousOn.comp_continuous (Complex.continuous_cos.comp Complex.continuous_ofReal)
      fun θ ↦ ⟨(θ : ℂ), by simp [Real.log_pos hρ], rfl⟩
  have hg_cont : Continuous (cosPeriodicLift f) := hg_cont_real.quotient_liftOn' _
  let gC : C(AddCircle (2 * Real.pi), ℂ) := ⟨cosPeriodicLift f, hg_cont⟩
  have hcoeff_bnd := fourierCoeff_bernstein_bound hρ hF hFbnd hfF
  -- Summability of `fourierCoeff gC`
  let M' : ℝ := max ‖fourierCoeff gC 0‖ M
  have hM'_nn : 0 ≤ M' := le_trans hM (le_max_right _ _)
  have hgeom_M' : Summable (fun n : ℕ ↦ M' * (ρ⁻¹) ^ n) :=
    (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left M'
  have hsumm_norm : Summable (fun k : ℤ ↦ ‖fourierCoeff gC k‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom_M'
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [Nat.cast_zero, pow_zero, mul_one]; exact le_max_left _ _
      · have h1 : ‖fourierCoeff gC (n : ℤ)‖ ≤ M * ρ ^ (-(n : ℤ)) := by
          have hb := hcoeff_bnd (n : ℤ) (Int.natCast_ne_zero.mpr hn0)
          rwa [Int.natAbs_natCast] at hb
        rw [zpow_neg, zpow_natCast, ← inv_pow] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hinv_nn n))
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom_M'
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [Nat.cast_zero, neg_zero, pow_zero, mul_one]; exact le_max_left _ _
      · have h1 : ‖fourierCoeff gC (-(n : ℤ))‖ ≤ M * ρ ^ (-(n : ℤ)) := by
          have hb := hcoeff_bnd (-(n : ℤ)) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn0))
          rwa [Int.natAbs_neg, Int.natAbs_natCast] at hb
        rw [zpow_neg, zpow_natCast, ← inv_pow] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hinv_nn n))
  have hsumm_fc : Summable (fourierCoeff gC) := hsumm_norm.of_norm
  intro x hx
  set θ : ℝ := Real.arccos x
  have hcos_θ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos_θ, eval_chebyshevTrunc_cos]
  have hpoint := has_pointwise_sum_fourier_series_of_summable hsumm_fc (θ : AddCircle (2 * Real.pi))
  have hsumm_terms :
      Summable (fun k : ℤ ↦ fourierCoeff gC k • fourier k (θ : AddCircle (2 * Real.pi))) :=
    hpoint.summable
  -- Pair `k + 1` and `-(k + 1)` using `tsum_of_nat_of_neg_add_one`
  have htsum_eq :
      (f (Real.cos θ) : ℂ) =
        fourierCoeff gC 0 +
          ∑' k : ℕ, 2 * fourierCoeff gC ((k + 1 : ℕ) : ℤ) *
            (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) := by
    have h1 : (f (Real.cos θ) : ℂ) =
        ∑' k : ℤ, fourierCoeff gC k • fourier k (θ : AddCircle (2 * Real.pi)) := by
      have := hpoint.tsum_eq.symm
      simpa [gC, cosPeriodicLift_coe] using this
    rw [h1]
    have hnat_summ : Summable (fun n : ℕ ↦
        fourierCoeff gC (n : ℤ) • fourier (n : ℤ) (θ : AddCircle (2 * Real.pi))) :=
      hsumm_terms.comp_injective Int.ofNat_injective
    have hneg_summ : Summable (fun n : ℕ ↦
        fourierCoeff gC (-((n : ℤ) + 1)) •
          fourier (-((n : ℤ) + 1)) (θ : AddCircle (2 * Real.pi))) :=
      hsumm_terms.comp_injective (fun a b hab ↦ by omega)
    rw [tsum_of_nat_of_neg_add_one hnat_summ hneg_summ]
    rw [hnat_summ.tsum_eq_zero_add]
    have hnat_succ_summ : Summable (fun k : ℕ ↦
        fourierCoeff gC ((k + 1 : ℕ) : ℤ) •
          fourier ((k + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi))) :=
      (summable_nat_add_iff 1).mpr hnat_summ
    rw [add_assoc, ← hnat_succ_summ.tsum_add hneg_summ]
    simp only [Nat.cast_zero, fourier_zero, smul_eq_mul, mul_one]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hcast : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    have heven : fourierCoeff gC (-((k + 1 : ℕ) : ℤ)) = fourierCoeff gC ((k + 1 : ℕ) : ℤ) :=
      fourierCoeff_cosPeriodicLift_neg f ((k + 1 : ℕ) : ℤ)
    rw [heven, fourier_two_pi, fourier_two_pi_neg]
    have hcos_euler :
        Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) =
        2 * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      have h1 : (((k : ℂ) + 1) * (θ : ℂ)) * Complex.I = Complex.I * ((k : ℂ) + 1) * (θ : ℂ) := by
        ring
      have h2 : -(((k : ℂ) + 1) * (θ : ℂ)) * Complex.I =
          -Complex.I * ((k : ℂ) + 1) * (θ : ℂ) := by ring
      rw [h1, h2]
      ring
    calc fourierCoeff gC ((k + 1 : ℕ) : ℤ) *
            Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          fourierCoeff gC ((k + 1 : ℕ) : ℤ) *
            Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))
        = fourierCoeff gC ((k + 1 : ℕ) : ℤ) *
            (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) +
              Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) := by ring
      _ = fourierCoeff gC ((k + 1 : ℕ) : ℤ) *
            (2 * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ)) := by rw [hcos_euler]
      _ = 2 * fourierCoeff gC ((k + 1 : ℕ) : ℤ) *
            (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) := by ring
  -- Take real parts of `htsum_eq` using `Complex.reCLM`
  let term : ℕ → ℂ := fun k ↦
    2 * fourierCoeff gC ((k + 1 : ℕ) : ℤ) * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ)
  have hterm_bnd : ∀ k : ℕ, ‖term k‖ ≤ 2 * M * (ρ⁻¹) ^ (k + 1) := by
    intro k
    simp only [term, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖fourierCoeff gC ((k + 1 : ℕ) : ℤ)‖ ≤ M * (ρ⁻¹) ^ (k + 1) := by
      have hb := hcoeff_bnd ((k + 1 : ℕ) : ℤ) (by positivity)
      rw [Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow] at hb
      exact hb
    have hcos1 : |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    calc 2 * ‖fourierCoeff gC ((k + 1 : ℕ) : ℤ)‖ * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)|
        ≤ 2 * (M * (ρ⁻¹) ^ (k + 1)) * 1 := by
          gcongr
      _ = 2 * M * (ρ⁻¹) ^ (k + 1) := by ring
  have hgeom_2M : Summable (fun k : ℕ ↦ 2 * M * (ρ⁻¹) ^ (k + 1)) := by
    have : (fun k : ℕ ↦ 2 * M * (ρ⁻¹) ^ (k + 1)) = fun k : ℕ ↦ (2 * M * ρ⁻¹) * (ρ⁻¹) ^ k := by
      funext k; rw [pow_succ]; ring
    rw [this]
    exact (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
  have hterm_summ_norm : Summable (fun k : ℕ ↦ ‖term k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bnd hgeom_2M
  have hterm_summ : Summable term := hterm_summ_norm.of_norm
  have hterm_re : ∀ k : ℕ, (term k).re =
      2 * chebyshevFourierCoeff f ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := fun k ↦ by
    simp only [term, chebyshevFourierCoeff, gC, ContinuousMap.coe_mk, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul]
  have hre_eq : f (Real.cos θ) =
      chebyshevFourierCoeff f 0 +
        ∑' k : ℕ, 2 * chebyshevFourierCoeff f ((k + 1 : ℕ) : ℤ) *
          Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
    have hre := congrArg Complex.re htsum_eq
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    rw [hre]
    congr 1
    have hmap := Complex.reCLM.map_tsum hterm_summ
    simp only [Complex.reCLM_apply] at hmap
    change (∑' k : ℕ, term k).re = _
    rw [hmap]
    exact tsum_congr hterm_re
  have hre_summ : Summable (fun k : ℕ ↦
      2 * chebyshevFourierCoeff f ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
    have heq : (fun k : ℕ ↦
        2 * chebyshevFourierCoeff f ((k + 1 : ℕ) : ℤ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
        fun k ↦ (term k).re := funext fun k ↦ (hterm_re k).symm
    rw [heq]
    exact Complex.reCLM.summable hterm_summ
  -- Split off the first `d` terms
  rw [hre_eq, ← hre_summ.sum_add_tsum_nat_add d]
  have hdiff :
      chebyshevFourierCoeff f 0 +
          ((∑ i ∈ Finset.range d,
              2 * chebyshevFourierCoeff f ((i + 1 : ℕ) : ℤ) *
                Real.cos (((i + 1 : ℕ) : ℝ) * θ)) +
            ∑' m : ℕ,
              2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
                Real.cos (((m + d + 1 : ℕ) : ℝ) * θ)) -
        (chebyshevFourierCoeff f 0 +
          ∑ i ∈ Finset.range d,
            2 * chebyshevFourierCoeff f ((i + 1 : ℕ) : ℤ) *
              Real.cos (((i + 1 : ℕ) : ℝ) * θ)) =
      ∑' m : ℕ,
        2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
          Real.cos (((m + d + 1 : ℕ) : ℝ) * θ) := by ring
  rw [hdiff]
  have htail_bnd : ∀ m : ℕ,
      ‖2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
          Real.cos (((m + d + 1 : ℕ) : ℝ) * θ)‖ ≤
        (2 * M * (ρ⁻¹) ^ (d + 1)) * (ρ⁻¹) ^ m := by
    intro m
    rw [← hterm_re (m + d)]
    calc ‖(term (m + d)).re‖ ≤ ‖term (m + d)‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * M * (ρ⁻¹) ^ (m + d + 1) := hterm_bnd (m + d)
      _ = (2 * M * (ρ⁻¹) ^ (d + 1)) * (ρ⁻¹) ^ m := by
          rw [show m + d + 1 = (d + 1) + m by omega, pow_add]; ring
  have htail_geom : Summable (fun m : ℕ ↦ (2 * M * (ρ⁻¹) ^ (d + 1)) * (ρ⁻¹) ^ m) :=
    (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
  have htail_norm_summ : Summable (fun m : ℕ ↦
      ‖2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
        Real.cos (((m + d + 1 : ℕ) : ℝ) * θ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bnd htail_geom
  calc |∑' m : ℕ, 2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
          Real.cos (((m + d + 1 : ℕ) : ℝ) * θ)|
      = ‖∑' m : ℕ, 2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
          Real.cos (((m + d + 1 : ℕ) : ℝ) * θ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖2 * chebyshevFourierCoeff f ((m + d + 1 : ℕ) : ℤ) *
          Real.cos (((m + d + 1 : ℕ) : ℝ) * θ)‖ := norm_tsum_le_tsum_norm htail_norm_summ
    _ ≤ ∑' m : ℕ, (2 * M * (ρ⁻¹) ^ (d + 1)) * (ρ⁻¹) ^ m :=
        htail_norm_summ.tsum_le_tsum htail_bnd htail_geom
    _ = (2 * M * (ρ⁻¹) ^ (d + 1)) * (1 - ρ⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt]
    _ = (2 * M / (ρ - 1)) * ρ ^ (-(d : ℤ)) := by
        rw [zpow_neg, zpow_natCast, pow_succ, ← inv_pow]
        have hρm1 : ρ - 1 ≠ 0 := by linarith
        have h1m : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp [hρpos.ne']
        rw [h1m]
        field_simp [hρpos.ne', hρm1]

end Papers.arxiv_2409_07332
