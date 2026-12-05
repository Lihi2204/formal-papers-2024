module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian L Burrows, "Solutions of
   time-dependent Schrodinger equations for model non-Hermitian quantum mechanical systems",
   arXiv:2412.07457 (v1), https://arxiv.org/abs/2412.07457. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Infinite-Interval Asymptotics and Origin Regularity

Formalization of the appendix of Brian L Burrows, *Solutions of time-dependent Schrodinger
equations for model non-Hermitian quantum mechanical systems*, analyzing `-D^2 + i x^m` on the
real line via the exponential gauge `ψ(x) = exp(-b x^p) ψ₁(x)`.

All declarations live in `namespace Papers.arxiv_2412_07457` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2412_07457

public section

/-! ## Parameters and Algebraic Elimination -/

/-- Asymptotic gauge exponent `p = (m + 2) / 2` chosen so `2 * p - 2 = m`. -/
noncomputable def asympPower (m : ℕ) : ℝ := ((m : ℝ) + 2) / 2

/-- Definitional equation for `asympPower`. -/
theorem asympPower_def (m : ℕ) : asympPower m = ((m : ℝ) + 2) / 2 := by rfl

/-- Decaying gauge constant `b = (√2 / (m + 2)) * (1 + i)` on `(0, ∞)` with `b^2 p^2 = i`. -/
noncomputable def asympDecayConst (m : ℕ) : ℂ :=
  ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) * (1 + Complex.I)

/-- Definitional equation for `asympDecayConst`. -/
theorem asympDecayConst_def (m : ℕ) :
    asympDecayConst m = ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) * (1 + Complex.I) := by rfl

/-- Reflected decaying gauge constant `b₋ = (√2 / (m + 2)) * (1 - i)` on `(-∞, 0)`. -/
noncomputable def asympDecayConstNeg (m : ℕ) : ℂ :=
  ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) * (1 - Complex.I)

/-- Definitional equation for `asympDecayConstNeg`. -/
theorem asympDecayConstNeg_def (m : ℕ) :
    asympDecayConstNeg m = ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) * (1 - Complex.I) := by rfl

private lemma natCast_add_two_ne_zero (m : ℕ) : ((m : ℂ) + 2) ≠ 0 := by
  intro h
  have hre : ((m : ℂ) + 2).re = 0 := by rw [h, Complex.zero_re]
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat] at hre
  linarith

/-- Real part of `asympDecayConst m`. -/
theorem asympDecayConst_re (m : ℕ) :
    (asympDecayConst m).re = Real.sqrt 2 / ((m : ℝ) + 2) := by
  rw [asympDecayConst_def]
  have hcast : ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) =
      (((Real.sqrt 2 / ((m : ℝ) + 2) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp

/-- Real part of `asympDecayConstNeg m`. -/
theorem asympDecayConstNeg_re (m : ℕ) :
    (asympDecayConstNeg m).re = Real.sqrt 2 / ((m : ℝ) + 2) := by
  rw [asympDecayConstNeg_def]
  have hcast : ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) =
      (((Real.sqrt 2 / ((m : ℝ) + 2) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp

/-- The positive-side decay constant has strictly positive real part. -/
theorem asympDecayConst_re_pos (m : ℕ) : 0 < (asympDecayConst m).re := by
  rw [asympDecayConst_re]; positivity

/-- The negative-side decay constant has strictly positive real part. -/
theorem asympDecayConstNeg_re_pos (m : ℕ) : 0 < (asympDecayConstNeg m).re := by
  rw [asympDecayConstNeg_re]; positivity

/-- The positive-side decay constant is nonzero. -/
theorem asympDecayConst_ne_zero (m : ℕ) : asympDecayConst m ≠ 0 := fun h ↦
  lt_irrefl 0 (by simpa [h] using asympDecayConst_re_pos m)

/-- The negative-side decay constant is nonzero. -/
theorem asympDecayConstNeg_ne_zero (m : ℕ) : asympDecayConstNeg m ≠ 0 := fun h ↦
  lt_irrefl 0 (by simpa [h] using asympDecayConstNeg_re_pos m)

private lemma asympDecay_mul_power_sq_aux (m : ℕ) (z : ℂ) :
    ((((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) * z) * (asympPower m : ℂ)) ^ 2 =
      (1 / 2 : ℂ) * z ^ 2 := by
  rw [asympPower_def]
  have hm := natCast_add_two_ne_zero m
  have hprod : ((Real.sqrt 2 : ℂ) / ((m : ℂ) + 2)) * z * ((((m : ℝ) + 2) / 2 : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℂ) / 2) * z := by push_cast; field_simp [hm]
  have hsqrt : ((Real.sqrt 2 : ℂ) / 2) ^ 2 = (1 / 2 : ℂ) := by
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hprod, mul_pow, hsqrt]

/-- Algebraic elimination `(b * p)^2 = i` on `(0, ∞)`. -/
theorem asympDecayConst_mul_asympPower_sq (m : ℕ) :
    (asympDecayConst m * (asympPower m : ℂ)) ^ 2 = Complex.I := by
  rw [asympDecayConst_def, asympDecay_mul_power_sq_aux]
  ring_nf; rw [Complex.I_sq]; ring

/-- Algebraic elimination `(b₋ * p)^2 = -i` on `(-∞, 0)`. -/
theorem asympDecayConstNeg_mul_asympPower_sq (m : ℕ) :
    (asympDecayConstNeg m * (asympPower m : ℂ)) ^ 2 = -Complex.I := by
  rw [asympDecayConstNeg_def, asympDecay_mul_power_sq_aux]
  ring_nf; rw [Complex.I_sq]; ring

/-- Exponent matching identity `2 * p - 2 = m`. -/
theorem two_mul_asympPower_sub_two (m : ℕ) : 2 * asympPower m - 2 = (m : ℝ) := by
  rw [asympPower_def]; ring

/-- Coefficient identity `p * (p - 1) = (m^2 + 2 * m) / 4`. -/
theorem asympPower_mul_sub_one (m : ℕ) :
    asympPower m * (asympPower m - 1) = ((m : ℝ) ^ 2 + 2 * m) / 4 := by
  rw [asympPower_def]; ring

/-- Coefficient identity `2 * b * p = (m + 2) * b`. -/
theorem two_mul_asympDecayConst_mul_asympPower (m : ℕ) :
    2 * asympDecayConst m * (asympPower m : ℂ) = ((m : ℂ) + 2) * asympDecayConst m := by
  rw [asympPower_def]; push_cast; ring

/-- Negative-side coefficient identity `2 * b₋ * p = (m + 2) * b₋`. -/
theorem two_mul_asympDecayConstNeg_mul_asympPower (m : ℕ) :
    2 * asympDecayConstNeg m * (asympPower m : ℂ) =
      ((m : ℂ) + 2) * asympDecayConstNeg m := by
  rw [asympPower_def]; push_cast; ring

/-! ## Exponential Gauge Transformation and Reduced ODE -/

/-- Exponential gauge transformation `ψ(x) = exp(-b x^p) ψ₁(x)` for `x > 0`. -/
noncomputable def asympGauge (m : ℕ) (ψ₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) * ψ₁ x

/-- Unapplied definitional equation for `asympGauge`. -/
theorem asympGauge_def (m : ℕ) (ψ₁ : ℝ → ℂ) :
    asympGauge m ψ₁ = fun x ↦
      Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) * ψ₁ x := by rfl

/-- Applied evaluation lemma for `asympGauge`. -/
@[simp]
theorem asympGauge_apply (m : ℕ) (ψ₁ : ℝ → ℂ) (x : ℝ) :
    asympGauge m ψ₁ x =
      Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) * ψ₁ x := by rfl

/-- First derivative profile of `asympGauge m ψ₁` on `(0, ∞)`. -/
noncomputable def asympGaugeDeriv (m : ℕ) (ψ₁ ψ₁' : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) *
    (ψ₁' x - asympDecayConst m * (asympPower m : ℂ) *
      ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁ x)

/-- Applied evaluation lemma for `asympGaugeDeriv`. -/
@[simp]
theorem asympGaugeDeriv_apply (m : ℕ) (ψ₁ ψ₁' : ℝ → ℂ) (x : ℝ) :
    asympGaugeDeriv m ψ₁ ψ₁' x =
      Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) *
        (ψ₁' x - asympDecayConst m * (asympPower m : ℂ) *
          ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁ x) := by rfl

/-- Reduced second-order differential operator on `ψ₁` after canceling `i x^m`. -/
noncomputable def reducedDiffOp (m : ℕ) (E : ℂ) (ψ₁ ψ₁' ψ₁'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  -ψ₁'' x + asympDecayConst m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
    ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x +
    ((m : ℂ) + 2) * asympDecayConst m * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x - E * ψ₁ x

/-- Unapplied definitional equation for `reducedDiffOp`. -/
theorem reducedDiffOp_def (m : ℕ) (E : ℂ) (ψ₁ ψ₁' ψ₁'' : ℝ → ℂ) :
    reducedDiffOp m E ψ₁ ψ₁' ψ₁'' = fun x ↦
      -ψ₁'' x + asympDecayConst m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
        ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x +
        ((m : ℂ) + 2) * asympDecayConst m * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x -
        E * ψ₁ x := by rfl

/-- Applied evaluation lemma for `reducedDiffOp`. -/
@[simp]
theorem reducedDiffOp_apply (m : ℕ) (E : ℂ) (ψ₁ ψ₁' ψ₁'' : ℝ → ℂ) (x : ℝ) :
    reducedDiffOp m E ψ₁ ψ₁' ψ₁'' x =
      -ψ₁'' x + asympDecayConst m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
        ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x +
        ((m : ℂ) + 2) * asympDecayConst m * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x -
        E * ψ₁ x := by rfl

private lemma hasDerivAt_ofReal_rpow (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ)) ((r : ℂ) * ((x ^ (r - 1) : ℝ) : ℂ)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).ofReal_comp
  simpa [Complex.ofReal_mul] using h

private lemma hasDerivAt_expGaugeFactor (b : ℂ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-b * ((y ^ asympPower m : ℝ) : ℂ)))
      (Complex.exp (-b * ((x ^ asympPower m : ℝ) : ℂ)) *
        (-b * (asympPower m : ℂ) * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ))) x := by
  have hr := (hasDerivAt_ofReal_rpow (asympPower m) hx).const_mul (-b)
  have hexp := (Complex.hasDerivAt_exp _).complexToReal_fderiv.comp_hasDerivAt x hr
  have hsub : asympPower m - 1 = (m : ℝ) / 2 := by rw [asympPower_def]; ring
  refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [hsub, smul_apply, one_apply_eq_self, smul_eq_mul]
  ring

private lemma hasDerivAt_gaugeDeriv_aux {m : ℕ} (b s : ℂ)
    (hb : (b * (asympPower m : ℂ)) ^ 2 = s) {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hψ₁ : HasDerivAt ψ₁ (ψ₁' x) x) (hψ₁' : HasDerivAt ψ₁' (ψ₁'' x) x) :
    HasDerivAt
      (fun y ↦ Complex.exp (-b * ((y ^ asympPower m : ℝ) : ℂ)) *
        (ψ₁' y - b * (asympPower m : ℂ) * ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁ y))
      (Complex.exp (-b * ((x ^ asympPower m : ℝ) : ℂ)) *
        (ψ₁'' x - b * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
          ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x -
          ((m : ℂ) + 2) * b * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x +
          s * ((x ^ m : ℝ) : ℂ) * ψ₁ x)) x := by
  have hexp := hasDerivAt_expGaugeFactor b m hx
  have hprod := hexp.mul (hψ₁'.sub (((hasDerivAt_ofReal_rpow ((m : ℝ) / 2) hx).mul hψ₁).const_mul
    (b * (asympPower m : ℂ))))
  have hrpow_sq : ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) =
      ((x ^ m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hx,
      show (m : ℝ) / 2 + (m : ℝ) / 2 = (m : ℝ) by ring, Real.rpow_natCast]
  have hcoeff1 : (asympPower m : ℂ) * (((m : ℝ) / 2 : ℝ) : ℂ) =
      ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) := by rw [asympPower_def]; push_cast; ring
  have h2bp : 2 * b * (asympPower m : ℂ) = ((m : ℂ) + 2) * b := by
    rw [asympPower_def]; push_cast; ring
  have heq : (fun y ↦ Complex.exp (-b * ((y ^ asympPower m : ℝ) : ℂ)) *
      (ψ₁' y - b * (asympPower m : ℂ) * ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁ y)) =ᶠ[nhds x]
      ((fun y ↦ Complex.exp (-b * ((y ^ asympPower m : ℝ) : ℂ))) *
        (ψ₁' - fun y ↦ b * (asympPower m : ℂ) *
          ((fun y ↦ ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ)) * ψ₁) y)) :=
    Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, Pi.sub_apply, mul_assoc]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show (m : ℝ) / 2 - 1 = ((m : ℝ) - 2) / 2 by ring]
  calc
    _ = Complex.exp (-b * ((x ^ asympPower m : ℝ) : ℂ)) *
          (ψ₁'' x - b * ((asympPower m : ℂ) * (((m : ℝ) / 2 : ℝ) : ℂ)) *
            ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x -
          (2 * b * (asympPower m : ℂ)) * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x +
          (b * (asympPower m : ℂ)) ^ 2 *
            (((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ)) * ψ₁ x) := by
        dsimp [Pi.mul_apply, Pi.sub_apply]; ring
    _ = _ := by rw [hcoeff1, h2bp, hb, hrpow_sq]

/-- First derivative of `asympGauge m ψ₁` at `x > 0`. -/
theorem hasDerivAt_asympGauge {m : ℕ} {ψ₁ ψ₁' : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hψ₁ : HasDerivAt ψ₁ (ψ₁' x) x) :
    HasDerivAt (asympGauge m ψ₁) (asympGaugeDeriv m ψ₁ ψ₁' x) x := by
  have hprod := (hasDerivAt_expGaugeFactor (asympDecayConst m) m hx).mul hψ₁
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
    (asympGauge_apply _ _ _).symm)).congr_deriv ?_
  rw [asympGaugeDeriv_apply]; ring

/-- Second derivative of `asympGauge m ψ₁` expressed via `asympGaugeDeriv`. -/
theorem hasDerivAt_asympGaugeDeriv {m : ℕ} {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hψ₁ : HasDerivAt ψ₁ (ψ₁' x) x) (hψ₁' : HasDerivAt ψ₁' (ψ₁'' x) x) :
    HasDerivAt (asympGaugeDeriv m ψ₁ ψ₁')
      (Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) *
        (ψ₁'' x - asympDecayConst m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
          ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x -
          ((m : ℂ) + 2) * asympDecayConst m * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x +
          Complex.I * ((x ^ m : ℝ) : ℂ) * ψ₁ x)) x :=
  (hasDerivAt_gaugeDeriv_aux (asympDecayConst m) Complex.I
    (asympDecayConst_mul_asympPower_sq m) hx hψ₁ hψ₁').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (asympGaugeDeriv_apply _ _ _ _).symm)

/-- Second derivative of `asympGauge m ψ₁` when `HasDerivAt ψ₁ (ψ₁' y) y` holds near `x`. -/
theorem hasDerivAt_deriv_asympGauge {m : ℕ} {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hψ₁ : ∀ᶠ y in nhds x, HasDerivAt ψ₁ (ψ₁' y) y) (hψ₁' : HasDerivAt ψ₁' (ψ₁'' x) x) :
    HasDerivAt (deriv (asympGauge m ψ₁))
      (Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) *
        (ψ₁'' x - asympDecayConst m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
          ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ψ₁ x -
          ((m : ℂ) + 2) * asympDecayConst m * ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x +
          Complex.I * ((x ^ m : ℝ) : ℂ) * ψ₁ x)) x := by
  have hev : deriv (asympGauge m ψ₁) =ᶠ[nhds x] asympGaugeDeriv m ψ₁ ψ₁' := by
    filter_upwards [Ioi_mem_nhds hx, hψ₁] with y hy hψy
    exact (hasDerivAt_asympGauge hy hψy).deriv
  exact (hasDerivAt_asympGaugeDeriv hx hψ₁.self_of_nhds hψ₁').congr_of_eventuallyEq hev

/-- Exact differential operator identity on `(0, ∞)` under the gauge transformation. -/
theorem schrodingerOp_asympGauge {m : ℕ} (E : ℂ) {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hψ₁ : ∀ᶠ y in nhds x, HasDerivAt ψ₁ (ψ₁' y) y) (hψ₁' : HasDerivAt ψ₁' (ψ₁'' x) x) :
    -deriv (deriv (asympGauge m ψ₁)) x +
      (Complex.I * ((x ^ m : ℝ) : ℂ) - E) * asympGauge m ψ₁ x =
      Complex.exp (-asympDecayConst m * ((x ^ asympPower m : ℝ) : ℂ)) *
        reducedDiffOp m E ψ₁ ψ₁' ψ₁'' x := by
  rw [(hasDerivAt_deriv_asympGauge hx hψ₁ hψ₁').deriv, asympGauge_apply, reducedDiffOp_apply]
  ring

/-- Equivalence on `(0, ∞)` between the original eigenvalue ODE and `reducedDiffOp = 0`. -/
theorem schrodingerOp_asympGauge_eq_zero_iff {m : ℕ} (E : ℂ) {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ} {x : ℝ}
    (hx : 0 < x) (hψ₁ : ∀ᶠ y in nhds x, HasDerivAt ψ₁ (ψ₁' y) y)
    (hψ₁' : HasDerivAt ψ₁' (ψ₁'' x) x) :
    -deriv (deriv (asympGauge m ψ₁)) x +
      (Complex.I * ((x ^ m : ℝ) : ℂ) - E) * asympGauge m ψ₁ x = 0 ↔
      reducedDiffOp m E ψ₁ ψ₁' ψ₁'' x = 0 := by
  rw [schrodingerOp_asympGauge E hx hψ₁ hψ₁', mul_eq_zero]; simp [Complex.exp_ne_zero]

/-- Negative-side gauge transformation `ψ(x) = exp(-b₋ (-x)^p) φ(-x)` for `x < 0`. -/
noncomputable def asympGaugeNeg (m : ℕ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-asympDecayConstNeg m * (((-x) ^ asympPower m : ℝ) : ℂ)) * φ (-x)

/-- Applied evaluation lemma for `asympGaugeNeg`. -/
@[simp]
theorem asympGaugeNeg_apply (m : ℕ) (φ : ℝ → ℂ) (x : ℝ) :
    asympGaugeNeg m φ x =
      Complex.exp (-asympDecayConstNeg m * (((-x) ^ asympPower m : ℝ) : ℂ)) * φ (-x) := by rfl

/-- Reflected reduced operator on `(-∞, 0)` obtained by setting `y = -x` and `i ↦ -i`. -/
noncomputable def reducedDiffOpNeg (m : ℕ) (E : ℂ) (φ φ' φ'' : ℝ → ℂ) (y : ℝ) : ℂ :=
  -φ'' y + asympDecayConstNeg m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
    ((y ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * φ y +
    ((m : ℂ) + 2) * asympDecayConstNeg m * ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * φ' y - E * φ y

/-- Applied evaluation lemma for `reducedDiffOpNeg`. -/
@[simp]
theorem reducedDiffOpNeg_apply (m : ℕ) (E : ℂ) (φ φ' φ'' : ℝ → ℂ) (y : ℝ) :
    reducedDiffOpNeg m E φ φ' φ'' y =
      -φ'' y + asympDecayConstNeg m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
        ((y ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * φ y +
        ((m : ℂ) + 2) * asympDecayConstNeg m * ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * φ' y -
        E * φ y := by rfl

/-- Exact differential identity on `(-∞, 0)` for odd `m` under `y = -x`. -/
theorem schrodingerOp_asympGaugeNeg {m : ℕ} (hm : Odd m) (E : ℂ) {φ φ' φ'' : ℝ → ℂ} {x : ℝ}
    (hx : x < 0) (hφ : ∀ᶠ y in nhds (-x), HasDerivAt φ (φ' y) y)
    (hφ' : HasDerivAt φ' (φ'' (-x)) (-x)) :
    -deriv (deriv (asympGaugeNeg m φ)) x +
      (Complex.I * ((x ^ m : ℝ) : ℂ) - E) * asympGaugeNeg m φ x =
      Complex.exp (-asympDecayConstNeg m * (((-x) ^ asympPower m : ℝ) : ℂ)) *
        reducedDiffOpNeg m E φ φ' φ'' (-x) := by
  let g' : ℝ → ℂ := fun y ↦
    Complex.exp (-asympDecayConstNeg m * ((y ^ asympPower m : ℝ) : ℂ)) *
      (φ' y - asympDecayConstNeg m * (asympPower m : ℂ) * ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * φ y)
  have hev_deriv : deriv (asympGaugeNeg m φ) =ᶠ[nhds x] fun z ↦ -g' (-z) := by
    have hφneg : ∀ᶠ z in nhds x, HasDerivAt φ (φ' (-z)) (-z) :=
      (continuous_neg.continuousAt.tendsto).eventually hφ
    filter_upwards [Iio_mem_nhds hx, hφneg] with z hz hφz
    have hprod := (hasDerivAt_expGaugeFactor (asympDecayConstNeg m) m (neg_pos.mpr hz)).mul hφz
    have hcomp := (hprod.scomp z (hasDerivAt_neg z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (asympGaugeNeg_apply _ _ _).symm)
    exact (hcomp.congr_deriv (by dsimp [g']; simp; ring)).deriv
  have hg' := hasDerivAt_gaugeDeriv_aux (asympDecayConstNeg m) (-Complex.I)
    (asympDecayConstNeg_mul_asympPower_sq m) (neg_pos.mpr hx) hφ.self_of_nhds hφ'
  have hd2 := ((hg'.scomp x (hasDerivAt_neg x)).neg).congr_of_eventuallyEq hev_deriv
  have hodd : ((-x) ^ m : ℝ) = -(x ^ m) := hm.neg_pow x
  have hxpow : (x ^ m : ℝ) = -((-x) ^ m) := by linarith
  rw [hd2.deriv, asympGaugeNeg_apply, reducedDiffOpNeg_apply, hxpow]
  simp only [neg_smul, one_smul, neg_neg, Complex.ofReal_neg]
  ring

/-! ## Origin Regularity Dichotomy (`x → 0⁺`) -/

/-- For `m ≥ 2`, the coefficient power `x^((m - 2)/2)` is continuous on `[0, ∞)`. -/
theorem continuousOn_rpow_sub_two_div_two {m : ℕ} (hm : 2 ≤ m) :
    ContinuousOn (fun x : ℝ ↦ x ^ (((m : ℝ) - 2) / 2)) (Set.Ici 0) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.continuous_rpow_const (by linarith)).continuousOn

/-- For all `m : ℕ`, `x^(m / 2)` is continuous on `[0, ∞)`. -/
theorem continuousOn_rpow_div_two (m : ℕ) :
    ContinuousOn (fun x : ℝ ↦ x ^ ((m : ℝ) / 2)) (Set.Ici 0) :=
  (Real.continuous_rpow_const (by positivity)).continuousOn

/-- For `m ≥ 2`, `x^((m - 2)/2)` is bounded above on `(0, 1)`. -/
theorem bddAbove_rpow_sub_two_div_two_Ioo {m : ℕ} (hm : 2 ≤ m) :
    BddAbove ((fun x : ℝ ↦ x ^ (((m : ℝ) - 2) / 2)) '' Set.Ioo 0 1) := by
  refine ⟨1, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.rpow_le_one hx.1.le hx.2.le (by linarith)

/-- For all `m : ℕ`, `x^(m / 2)` is bounded above on `(0, 1)`. -/
theorem bddAbove_rpow_div_two_Ioo (m : ℕ) :
    BddAbove ((fun x : ℝ ↦ x ^ ((m : ℝ) / 2)) '' Set.Ioo 0 1) := by
  refine ⟨1, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  exact Real.rpow_le_one hx.1.le hx.2.le (by positivity)

/-- For `m = 1`, if `ψ₁` satisfies the reduced ODE with `ψ₁(x) → c ≠ 0` and
`x^(1/2) * ψ₁'(x) → 0` as `x → 0⁺`, then `‖ψ₁'' x‖ → +∞` as `x → 0⁺`. -/
theorem norm_sndDeriv_tendsto_atTop_of_reducedDiffOp_one (E c : ℂ) (hc : c ≠ 0)
    {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ}
    (hode : ∀ x ∈ Set.Ioi (0 : ℝ), reducedDiffOp 1 E ψ₁ ψ₁' ψ₁'' x = 0)
    (hψ₁ : Filter.Tendsto ψ₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (hψ₁' : Filter.Tendsto (fun x : ℝ ↦ ((x ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun x : ℝ ↦ ‖ψ₁'' x‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  let K : ℂ := asympDecayConst 1 * (((3 / 4 : ℝ) : ℂ))
  have hKc : 0 < ‖K * c‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (asympDecayConst_ne_zero 1) (by norm_num)) hc)
  have hprod_atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).atTop_mul_pos hKc
      (Filter.Tendsto.const_mul K hψ₁).norm
  have hrem_tendsto : Filter.Tendsto
      (fun x : ℝ ↦ ((3 : ℂ) * asympDecayConst 1) *
        (((x ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x) - E * ψ₁ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-E * c)) := by
    simpa [mul_zero, zero_sub, neg_mul] using
      (Filter.Tendsto.const_mul ((3 : ℂ) * asympDecayConst 1) hψ₁').sub
        (Filter.Tendsto.const_mul E hψ₁)
  refine Filter.tendsto_atTop_mono' _ ?_ (hprod_atTop.atTop_add hrem_tendsto.norm.neg)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hode_x := hode x hx
  rw [reducedDiffOp_apply] at hode_x
  have hψ''_eq : ψ₁'' x = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (K * ψ₁ x) +
      (((3 : ℂ) * asympDecayConst 1) * (((x ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x) - E * ψ₁ x) := by
    norm_num at hode_x; dsimp [K]; push_cast; linear_combination -hode_x
  rw [hψ''_eq]
  have hrev := norm_sub_norm_le (((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (K * ψ₁ x))
    (-(((3 : ℂ) * asympDecayConst 1) * (((x ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x) - E * ψ₁ x))
  have hnp : ‖((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (K * ψ₁ x)‖ =
      x ^ (-(1 / 2 : ℝ)) * ‖K * ψ₁ x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  rw [norm_neg, hnp, sub_neg_eq_add] at hrev
  exact hrev

/-- For `m = 1`, under the hypotheses of `norm_sndDeriv_tendsto_atTop_of_reducedDiffOp_one`,
`ψ₁''` cannot remain bounded near `0⁺`. -/
theorem not_bdd_norm_sndDeriv_of_reducedDiffOp_one (E c : ℂ) (hc : c ≠ 0)
    {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ}
    (hode : ∀ x ∈ Set.Ioi (0 : ℝ), reducedDiffOp 1 E ψ₁ ψ₁' ψ₁'' x = 0)
    (hψ₁ : Filter.Tendsto ψ₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (hψ₁' : Filter.Tendsto (fun x : ℝ ↦ ((x ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ¬ ∃ M : ℝ, ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), ‖ψ₁'' x‖ ≤ M := by
  rintro ⟨M, hM⟩
  have hlim := norm_sndDeriv_tendsto_atTop_of_reducedDiffOp_one E c hc hode hψ₁ hψ₁'
  have hlt := (Filter.tendsto_atTop.mp hlim) (M + 1)
  rcases (hlt.and hM).exists with ⟨_, hge, hle⟩
  linarith

/-! ## Asymptotic Balance as `x → ± ∞` and `m = 1, E ≠ 0` Counterexample -/

/-- Leading asymptotic balance equation fixes `q = -m / 4`. -/
theorem leading_coeff_eq_zero_iff (m : ℕ) (q : ℂ) :
    ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) * asympDecayConst m +
      ((m : ℂ) + 2) * asympDecayConst m * q = 0 ↔
      q = -(((m : ℝ) / 4 : ℝ) : ℂ) := by
  have hfac : ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) * asympDecayConst m +
      ((m : ℂ) + 2) * asympDecayConst m * q =
      ((m : ℂ) + 2) * asympDecayConst m * (q + (((m : ℝ) / 4 : ℝ) : ℂ)) := by push_cast; ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (absurd · (natCast_add_two_ne_zero m))
    (absurd · (asympDecayConst_ne_zero m))) eq_neg_of_add_eq_zero_left,
    fun hq ↦ Or.inr (by rw [hq, neg_add_cancel])⟩

private lemma tendsto_rpow_mul_isBigO_zero {f : ℝ → ℂ} (b : ℝ) {a : ℝ}
    (hf : Asymptotics.IsBigO Filter.atTop f (fun x : ℝ ↦ x ^ a)) (hab : b + a < 0) :
    Filter.Tendsto (fun x : ℝ ↦ ((x ^ b : ℝ) : ℂ) * f x) Filter.atTop (nhds 0) := by
  have hk : Asymptotics.IsBigO Filter.atTop (fun x : ℝ ↦ ((x ^ b : ℝ) : ℂ))
      (fun x : ℝ ↦ x ^ b) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ b * x ^ a) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ ↦ x ^ (b + a)) Filter.atTop (nhds 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hab)
    refine hneg.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    exact Real.rpow_add hx b a
  exact (hk.mul hf).trans_tendsto hpow

private lemma reducedDiffOp_rpow_ansatz_eq (m : ℕ) (E : ℂ) {g g' g'' : ℝ → ℂ} {x : ℝ}
    (hx : 0 < x) (hg : ∀ᶠ y in nhds x, HasDerivAt g (g' y) y)
    (hg' : HasDerivAt g' (g'' x) x) :
    reducedDiffOp m E (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y))
      (deriv (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y)))
      (deriv (deriv (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y)))) x =
      ((m : ℂ) + 2) * asympDecayConst m *
          (((x ^ (-(m : ℝ) / 4 + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) * g' x) -
        ((-(m : ℝ) / 4 : ℝ) : ℂ) * ((-(m : ℝ) / 4 - 1 : ℝ) : ℂ) *
          (((x ^ (-(m : ℝ) / 4 - 2) : ℝ) : ℂ) * (1 + g x)) -
        2 * ((-(m : ℝ) / 4 : ℝ) : ℂ) * (((x ^ (-(m : ℝ) / 4 - 1) : ℝ) : ℂ) * g' x) -
        (((x ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * g'' x) -
        E * (((x ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g x)) := by
  let q : ℝ := -(m : ℝ) / 4
  let ψ₁ : ℝ → ℂ := fun y ↦ ((y ^ q : ℝ) : ℂ) * (1 + g y)
  let ψ₁' : ℝ → ℂ := fun y ↦
    (q : ℂ) * ((y ^ (q - 1) : ℝ) : ℂ) * (1 + g y) + ((y ^ q : ℝ) : ℂ) * g' y
  let ψ₁'' : ℝ → ℂ := fun y ↦
    (q : ℂ) * ((q - 1 : ℝ) : ℂ) * ((y ^ (q - 2) : ℝ) : ℂ) * (1 + g y) +
      2 * (q : ℂ) * ((y ^ (q - 1) : ℝ) : ℂ) * g' y + ((y ^ q : ℝ) : ℂ) * g'' y
  have hψ₁ : ∀ᶠ y in nhds x, HasDerivAt ψ₁ (ψ₁' y) y := by
    filter_upwards [Ioi_mem_nhds hx, hg] with y hy hgy
    refine ((hasDerivAt_ofReal_rpow q hy).mul
      ((hasDerivAt_const y (1 : ℂ)).add hgy)).congr_deriv ?_
    dsimp [ψ₁']; ring
  have hψ₁' : HasDerivAt ψ₁' (ψ₁'' x) x := by
    have hr1 := (hasDerivAt_ofReal_rpow (q - 1) hx).const_mul (q : ℂ)
    have hsum := (hr1.mul ((hasDerivAt_const x (1 : ℂ)).add hg.self_of_nhds)).add
      ((hasDerivAt_ofReal_rpow q hx).mul hg')
    refine hsum.congr_deriv ?_
    rw [show q - 1 - 1 = q - 2 by ring]; dsimp [ψ₁'']; push_cast; ring
  have hd1 : deriv ψ₁ x = ψ₁' x := hψ₁.self_of_nhds.deriv
  have hd2 : deriv (deriv ψ₁) x = ψ₁'' x := by
    rw [Filter.EventuallyEq.deriv_eq (hψ₁.mono fun _ hy ↦ hy.deriv)]; exact hψ₁'.deriv
  change reducedDiffOp m E ψ₁ (deriv ψ₁) (deriv (deriv ψ₁)) x = _
  rw [reducedDiffOp_apply, hd1, hd2]
  dsimp [ψ₁, ψ₁', ψ₁'']
  have hrpow_mul : ∀ a b : ℝ,
      ((x ^ a : ℝ) : ℂ) * ((x ^ b : ℝ) : ℂ) = ((x ^ (a + b) : ℝ) : ℂ) := fun a b ↦ by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hx]
  have hm1 : ((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ((x ^ q : ℝ) : ℂ) =
      ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by rw [hrpow_mul]; congr 2; ring
  have hm2 : ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((x ^ (q - 1) : ℝ) : ℂ) =
      ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by rw [hrpow_mul]; congr 2; ring
  have hm3 : ((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((x ^ q : ℝ) : ℂ) =
      ((x ^ (q + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) := by rw [hrpow_mul]; congr 2; ring
  calc
    _ = -((q : ℂ) * ((q - 1 : ℝ) : ℂ) * ((x ^ (q - 2) : ℝ) : ℂ) * (1 + g x) +
          2 * (q : ℂ) * ((x ^ (q - 1) : ℝ) : ℂ) * g' x + ((x ^ q : ℝ) : ℂ) * g'' x) +
        asympDecayConst m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
          (((x ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ((x ^ q : ℝ) : ℂ)) * (1 + g x) +
        ((m : ℂ) + 2) * asympDecayConst m * (q : ℂ) *
          (((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((x ^ (q - 1) : ℝ) : ℂ)) * (1 + g x) +
        ((m : ℂ) + 2) * asympDecayConst m *
          (((x ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((x ^ q : ℝ) : ℂ)) * g' x -
        E * (((x ^ q : ℝ) : ℂ) * (1 + g x)) := by ring
    _ = _ := by rw [hm1, hm2, hm3]; dsimp [q]; push_cast; ring

/-- For `m ≥ 3` (any `E`) or `E = 0`, an ansatz `ψ₁(x) = x^(-m/4) * (1 + g x)` with
`g = O(x⁻¹)`, `g' = O(x⁻²)`, `g'' = O(x⁻³)` solves the reduced ODE modulo
`o(x^(-m/4 + (m-2)/2))`. -/
theorem tendsto_reducedDiffOp_div_asymp_of_isBigO {m : ℕ} (E : ℂ)
    (hmE : 3 ≤ m ∨ E = 0) {g g' g'' : ℝ → ℂ}
    (hg_deriv : ∀ᶠ x in Filter.atTop, HasDerivAt g (g' x) x)
    (hg'_deriv : ∀ᶠ x in Filter.atTop, HasDerivAt g' (g'' x) x)
    (hg : Asymptotics.IsBigO Filter.atTop g (fun x : ℝ ↦ x ^ (-1 : ℝ)))
    (hg' : Asymptotics.IsBigO Filter.atTop g' (fun x : ℝ ↦ x ^ (-2 : ℝ)))
    (hg'' : Asymptotics.IsBigO Filter.atTop g'' (fun x : ℝ ↦ x ^ (-3 : ℝ))) :
    Filter.Tendsto
      (fun x : ℝ ↦
        reducedDiffOp m E (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y))
          (deriv (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y)))
          (deriv (deriv (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y)))) x /
          ((x ^ (-(m : ℝ) / 4 + ((m : ℝ) - 2) / 2) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
  let q : ℝ := -(m : ℝ) / 4
  have hnhds_g : ∀ᶠ x in Filter.atTop, ∀ᶠ y in nhds x, HasDerivAt g (g' y) y := by
    rcases Filter.eventually_atTop.mp hg_deriv with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N + 1, fun x hx ↦
      Filter.Eventually.mono (Ioi_mem_nhds (show N < x by linarith)) fun _ hy ↦ hN _ hy.le⟩
  have hdiv_eq : ∀ᶠ x in Filter.atTop,
      reducedDiffOp m E (fun y : ℝ ↦ ((y ^ q : ℝ) : ℂ) * (1 + g y))
          (deriv (fun y : ℝ ↦ ((y ^ q : ℝ) : ℂ) * (1 + g y)))
          (deriv (deriv (fun y : ℝ ↦ ((y ^ q : ℝ) : ℂ) * (1 + g y)))) x /
          ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((m : ℂ) + 2) * asympDecayConst m * (((x ^ (1 : ℝ) : ℝ) : ℂ) * g' x) -
          (q : ℂ) * ((q - 1 : ℝ) : ℂ) *
            (((x ^ (-((m : ℝ) + 2) / 2) : ℝ) : ℂ) * (1 + g x)) -
          2 * (q : ℂ) * (((x ^ (-((m : ℝ) / 2) : ℝ) : ℝ) : ℂ) * g' x) -
          (((x ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) * g'' x) -
          E * (((x ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) * (1 + g x)) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hnhds_g, hg'_deriv] with x hx hng hg'x
    rw [reducedDiffOp_rpow_ansatz_eq m E hx hng hg'x]
    have hrpow_eq : ∀ a b : ℝ,
        ((x ^ a : ℝ) : ℂ) / ((x ^ b : ℝ) : ℂ) = ((x ^ (a - b) : ℝ) : ℂ) := fun a b ↦ by
      rw [← Complex.ofReal_div, ← Real.rpow_sub hx]
    have h1 : ((x ^ (q + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) /
        ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) = ((x ^ (1 : ℝ) : ℝ) : ℂ) := by
      rw [hrpow_eq]; congr 2; ring
    have h2 : ((x ^ (q - 2) : ℝ) : ℂ) / ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((x ^ (-((m : ℝ) + 2) / 2) : ℝ) : ℂ) := by rw [hrpow_eq]; congr 2; ring
    have h3 : ((x ^ (q - 1) : ℝ) : ℂ) / ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((x ^ (-((m : ℝ) / 2) : ℝ) : ℝ) : ℂ) := by rw [hrpow_eq]; congr 2; ring
    have h4 : ((x ^ q : ℝ) : ℂ) / ((x ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((x ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by rw [hrpow_eq]; congr 2; ring
    have hrearr : ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 b4 c4 a5 b5 c5 D : ℂ,
        (a1 * (b1 * c1) - a2 * (b2 * c2) - a3 * (b3 * c3) - b4 * c4 - a5 * (b5 * c5)) / D =
          a1 * ((b1 / D) * c1) - a2 * ((b2 / D) * c2) - a3 * ((b3 / D) * c3) -
            ((b4 / D) * c4) - a5 * ((b5 / D) * c5) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
      ring
    dsimp [q] at h1 h2 h3 h4 ⊢
    rw [hrearr, h1, h2, h3, h4]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1g : Asymptotics.IsBigO Filter.atTop (fun x ↦ (1 : ℂ) + g x)
      (fun x : ℝ ↦ x ^ (0 : ℝ)) := by
    have hg0 := hg.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num))
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add hg0).isBigO_one ℝ
  have ht1 := Filter.Tendsto.const_mul (((m : ℂ) + 2) * asympDecayConst m)
    (tendsto_rpow_mul_isBigO_zero 1 hg' (by norm_num))
  have ht2 := Filter.Tendsto.const_mul ((q : ℂ) * ((q - 1 : ℝ) : ℂ))
    (tendsto_rpow_mul_isBigO_zero (-((m : ℝ) + 2) / 2) h1g (by linarith))
  have ht3 := Filter.Tendsto.const_mul (2 * (q : ℂ))
    (tendsto_rpow_mul_isBigO_zero (-((m : ℝ) / 2)) hg' (by linarith))
  have ht4 := tendsto_rpow_mul_isBigO_zero (-((m : ℝ) - 2) / 2) hg'' (by linarith)
  have ht5 : Filter.Tendsto
      (fun x : ℝ ↦ E * (((x ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) * (1 + g x)))
      Filter.atTop (nhds 0) := by
    rcases hmE with hm3 | rfl
    · have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      simpa using Filter.Tendsto.const_mul E
        (tendsto_rpow_mul_isBigO_zero (-((m : ℝ) - 2) / 2) h1g (by linarith))
    · simp
  have hsum := (((ht1.sub ht2).sub ht3).sub ht4).sub ht5
  simp only [mul_zero, sub_zero] at hsum
  exact hsum.congr' (Filter.EventuallyEq.symm hdiv_eq)

/-- Leading power ansatz `ψ₁(x) = x^(-m/4)` solves the reduced ODE asymptotically when
`m ≥ 3` (for any `E`) or `E = 0` (in particular for `m = 1, E = 0`). -/
theorem tendsto_reducedDiffOp_div_asymp_leading {m : ℕ} (E : ℂ) (hmE : 3 ≤ m ∨ E = 0) :
    Filter.Tendsto
      (fun x : ℝ ↦
        reducedDiffOp m E (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ))
          (deriv (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ)))
          (deriv (deriv (fun y : ℝ ↦ ((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ)))) x /
          ((x ^ (-(m : ℝ) / 4 + ((m : ℝ) - 2) / 2) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
  simpa using tendsto_reducedDiffOp_div_asymp_of_isBigO E hmE (g := 0) (g' := 0) (g'' := 0)
    (Filter.Eventually.of_forall fun x ↦ hasDerivAt_const x (0 : ℂ))
    (Filter.Eventually.of_forall fun x ↦ hasDerivAt_const x (0 : ℂ))
    (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _)

/-- Exact formula for `reducedDiffOp 1 1` evaluated on the leading ansatz `ψ₁(x) = x^(-1/4)`
for `x > 0`. -/
theorem reducedDiffOp_one_ansatz_eq {x : ℝ} (hx : 0 < x) :
    reducedDiffOp 1 1 (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
      (deriv (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) x =
      -((5 / 16 : ℂ)) * ((x ^ (-9 / 4 : ℝ) : ℝ) : ℂ) - ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) := by
  have h := reducedDiffOp_rpow_ansatz_eq 1 1 (g := 0) (g' := 0) (g'' := 0) hx
    (Filter.Eventually.of_forall fun y ↦ hasDerivAt_const y (0 : ℂ)) (hasDerivAt_const x (0 : ℂ))
  norm_num at h ⊢
  simpa [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num,
    show (-9 / 4 : ℝ) = -(9 / 4) by norm_num] using h

/-- Counterexample for `m = 1, E = 1`: dividing `reducedDiffOp` on `x^(-1/4)` by
`x^(q + (m - 2)/2) = x^(-3/4)` diverges to `-∞` in real part instead of tending to `0`. -/
theorem reducedDiffOp_one_div_leading_re_tendsto_atBot :
    Filter.Tendsto
      (fun x : ℝ ↦
        (reducedDiffOp 1 1 (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
          (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
          (deriv (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) x /
          ((x ^ (-3 / 4 : ℝ) : ℝ) : ℂ)).re)
      Filter.atTop Filter.atBot := by
  have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (-3 / 2 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [show -(3 / 2 : ℝ) = (-3 / 2 : ℝ) by norm_num] using
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)
  have h1 : Filter.Tendsto (fun x : ℝ ↦ -(5 / 16 : ℝ) * x ^ (-3 / 2 : ℝ))
      Filter.atTop (nhds 0) := by simpa [mul_zero] using hpow.const_mul (-(5 / 16 : ℝ))
  have h2 : Filter.Tendsto (fun x : ℝ ↦ -(x ^ (1 / 2 : ℝ))) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine (Filter.Tendsto.add_atBot h1 h2).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [reducedDiffOp_one_ansatz_eq hx]
  have hr1 : ((x ^ (-9 / 4 : ℝ) : ℝ) : ℂ) / ((x ^ (-3 / 4 : ℝ) : ℝ) : ℂ) =
      ((x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.rpow_sub hx]; congr 2; norm_num
  have hr2 : ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) / ((x ^ (-3 / 4 : ℝ) : ℝ) : ℂ) =
      ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.rpow_sub hx]; congr 2; norm_num
  have hdiv :
      (-((5 / 16 : ℂ)) * ((x ^ (-9 / 4 : ℝ) : ℝ) : ℂ) - ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) /
          ((x ^ (-3 / 4 : ℝ) : ℝ) : ℂ) =
        ((-((5 / 16 : ℝ)) * x ^ (-3 / 2 : ℝ) + -(x ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [sub_div, mul_div_assoc, hr1, hr2]; push_cast; ring
  rw [hdiv, Complex.ofReal_re]

/-- For `m = 1, E = 1`, dividing `reducedDiffOp` on `x^(-1/4)` by `x^(-1/4)` tends to `-1`,
confirming that the `-E ψ₁` term dominates as `x → ∞`. -/
theorem reducedDiffOp_one_div_ansatz_tendsto_neg_one :
    Filter.Tendsto
      (fun x : ℝ ↦
        reducedDiffOp 1 1 (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
          (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
          (deriv (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) x /
          ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds (-1)) := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [show -(2 : ℝ) = (-2 : ℝ) by norm_num] using
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ -((5 / 16 : ℂ)) * ((x ^ (-2 : ℝ) : ℝ) : ℂ) - (1 : ℂ))
      Filter.atTop (nhds (-1)) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp h0).const_mul
      (-(5 / 16 : ℂ))).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [reducedDiffOp_one_ansatz_eq hx]
  have hx0 : ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  have hr : ((x ^ (-9 / 4 : ℝ) : ℝ) : ℂ) / ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
      ((x ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.rpow_sub hx]; congr 2; norm_num
  rw [sub_div, mul_div_assoc, hr, div_self hx0]

private lemma tendsto_norm_exp_decay_abs {b : ℂ} (hb : 0 < b.re) {m : ℕ}
    {l : Filter ℝ} (hl : Filter.Tendsto (fun x : ℝ ↦ |x|) l Filter.atTop) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
          ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖) l (nhds 0) := by
  have hp_pos : 0 < asympPower m := by rw [asympPower_def]; positivity
  have hexp_atBot := Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
    (neg_lt_zero.mpr hb) ((tendsto_rpow_atTop hp_pos).comp hl))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_atBot
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hl.eventually_ge_atTop 1] with x hx
  rw [norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  have hre : (-b * ((|x| ^ asympPower m : ℝ) : ℂ)).re = -b.re * |x| ^ asympPower m := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [show (0 : ℝ) ≤ m from by positivity]))

/-- Leading asymptotic waveform decays to `0` as `x → +∞`. -/
theorem tendsto_norm_asympLead_atTop (m : ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ‖Complex.exp (-asympDecayConst m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
          ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖)
      Filter.atTop (nhds 0) :=
  tendsto_norm_exp_decay_abs (asympDecayConst_re_pos m)
    (Filter.tendsto_atTop_mono (fun x ↦ le_abs_self x) Filter.tendsto_id)

/-- Reflected leading asymptotic waveform decays to `0` as `x → -∞`. -/
theorem tendsto_norm_asympLeadNeg_atBot (m : ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ‖Complex.exp (-asympDecayConstNeg m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
          ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖)
      Filter.atBot (nhds 0) :=
  tendsto_norm_exp_decay_abs (asympDecayConstNeg_re_pos m)
    (Filter.tendsto_atTop_mono (fun x ↦ neg_le_abs x) Filter.tendsto_neg_atBot_atTop)

/-- For `m = 1`, the asymptotic prefactor `x^(-1/4)` diverges to `+∞` as `x → 0⁺`. -/
theorem tendsto_rpow_neg_one_fourth_nhdsGT_zero :
    Filter.Tendsto (fun x : ℝ ↦ x ^ (-1 / 4 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by norm_num)

/-- Bounded-`C²` origin impossibility for `m = 1` (Appendix eqs. (21)–(22), (26)):
if `ψ₁` satisfies `reducedDiffOp 1 E ψ₁ ψ₁' ψ₁'' = 0` on `(0, ∞)` with `ψ₁(x) → c` and
`x^(1/2) * ψ₁'(x) → 0` as `x → 0⁺`, and `ψ₁''` remains bounded near `0⁺`, then `c = 0`. -/
theorem appendix_m1_origin_impossibility (E c : ℂ) {ψ₁ ψ₁' ψ₁'' : ℝ → ℂ}
    (hode : ∀ x ∈ Set.Ioi (0 : ℝ), reducedDiffOp 1 E ψ₁ ψ₁' ψ₁'' x = 0)
    (hψ₁ : Filter.Tendsto ψ₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (hψ₁' : Filter.Tendsto (fun x : ℝ ↦ ((x ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ψ₁' x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hbdd : ∃ M : ℝ, ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), ‖ψ₁'' x‖ ≤ M) :
    c = 0 := by
  by_contra hc
  exact not_bdd_norm_sndDeriv_of_reducedDiffOp_one E c hc hode hψ₁ hψ₁' hbdd

/-- Leading asymptotic balance on `(-∞, 0)` fixes `q = -m / 4` as well. -/
theorem leadingNeg_coeff_eq_zero_iff (m : ℕ) (q : ℂ) :
    ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) * asympDecayConstNeg m +
      ((m : ℂ) + 2) * asympDecayConstNeg m * q = 0 ↔
      q = -(((m : ℝ) / 4 : ℝ) : ℂ) := by
  have hfac : ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) * asympDecayConstNeg m +
      ((m : ℂ) + 2) * asympDecayConstNeg m * q =
      ((m : ℂ) + 2) * asympDecayConstNeg m * (q + (((m : ℝ) / 4 : ℝ) : ℂ)) := by push_cast; ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (absurd · (natCast_add_two_ne_zero m))
    (absurd · (asympDecayConstNeg_ne_zero m))) eq_neg_of_add_eq_zero_left,
    fun hq ↦ Or.inr (by rw [hq, neg_add_cancel])⟩

private lemma reducedDiffOpNeg_rpow_ansatz_eq (m : ℕ) (E : ℂ) {g g' g'' : ℝ → ℂ} {y : ℝ}
    (hy : 0 < y) (hg : ∀ᶠ z in nhds y, HasDerivAt g (g' z) z)
    (hg' : HasDerivAt g' (g'' y) y) :
    reducedDiffOpNeg m E (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g z))
      (deriv (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g z)))
      (deriv (deriv (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g z)))) y =
      ((m : ℂ) + 2) * asympDecayConstNeg m *
          (((y ^ (-(m : ℝ) / 4 + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) * g' y) -
        ((-(m : ℝ) / 4 : ℝ) : ℂ) * ((-(m : ℝ) / 4 - 1 : ℝ) : ℂ) *
          (((y ^ (-(m : ℝ) / 4 - 2) : ℝ) : ℂ) * (1 + g y)) -
        2 * ((-(m : ℝ) / 4 : ℝ) : ℂ) * (((y ^ (-(m : ℝ) / 4 - 1) : ℝ) : ℂ) * g' y) -
        (((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * g'' y) -
        E * (((y ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g y)) := by
  let q : ℝ := -(m : ℝ) / 4
  let φ : ℝ → ℂ := fun z ↦ ((z ^ q : ℝ) : ℂ) * (1 + g z)
  let φ' : ℝ → ℂ := fun z ↦
    (q : ℂ) * ((z ^ (q - 1) : ℝ) : ℂ) * (1 + g z) + ((z ^ q : ℝ) : ℂ) * g' z
  let φ'' : ℝ → ℂ := fun z ↦
    (q : ℂ) * ((q - 1 : ℝ) : ℂ) * ((z ^ (q - 2) : ℝ) : ℂ) * (1 + g z) +
      2 * (q : ℂ) * ((z ^ (q - 1) : ℝ) : ℂ) * g' z + ((z ^ q : ℝ) : ℂ) * g'' z
  have hφ : ∀ᶠ z in nhds y, HasDerivAt φ (φ' z) z := by
    filter_upwards [Ioi_mem_nhds hy, hg] with z hz hgz
    refine ((hasDerivAt_ofReal_rpow q hz).mul
      ((hasDerivAt_const z (1 : ℂ)).add hgz)).congr_deriv ?_
    dsimp [φ']; ring
  have hφ' : HasDerivAt φ' (φ'' y) y := by
    have hr1 := (hasDerivAt_ofReal_rpow (q - 1) hy).const_mul (q : ℂ)
    have hsum := (hr1.mul ((hasDerivAt_const y (1 : ℂ)).add hg.self_of_nhds)).add
      ((hasDerivAt_ofReal_rpow q hy).mul hg')
    refine hsum.congr_deriv ?_
    rw [show q - 1 - 1 = q - 2 by ring]; dsimp [φ'']; push_cast; ring
  have hd1 : deriv φ y = φ' y := hφ.self_of_nhds.deriv
  have hd2 : deriv (deriv φ) y = φ'' y := by
    rw [Filter.EventuallyEq.deriv_eq (hφ.mono fun _ hz ↦ hz.deriv)]; exact hφ'.deriv
  change reducedDiffOpNeg m E φ (deriv φ) (deriv (deriv φ)) y = _
  rw [reducedDiffOpNeg_apply, hd1, hd2]
  dsimp [φ, φ', φ'']
  have hrpow_mul : ∀ a b : ℝ,
      ((y ^ a : ℝ) : ℂ) * ((y ^ b : ℝ) : ℂ) = ((y ^ (a + b) : ℝ) : ℂ) := fun a b ↦ by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hy]
  have hm1 : ((y ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ((y ^ q : ℝ) : ℂ) =
      ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by rw [hrpow_mul]; congr 2; ring
  have hm2 : ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((y ^ (q - 1) : ℝ) : ℂ) =
      ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by rw [hrpow_mul]; congr 2; ring
  have hm3 : ((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((y ^ q : ℝ) : ℂ) =
      ((y ^ (q + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) := by rw [hrpow_mul]; congr 2; ring
  calc
    _ = -((q : ℂ) * ((q - 1 : ℝ) : ℂ) * ((y ^ (q - 2) : ℝ) : ℂ) * (1 + g y) +
          2 * (q : ℂ) * ((y ^ (q - 1) : ℝ) : ℂ) * g' y + ((y ^ q : ℝ) : ℂ) * g'' y) +
        asympDecayConstNeg m * ((((m : ℝ) ^ 2 + 2 * m) / 4 : ℝ) : ℂ) *
          (((y ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ) * ((y ^ q : ℝ) : ℂ)) * (1 + g y) +
        ((m : ℂ) + 2) * asympDecayConstNeg m * (q : ℂ) *
          (((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((y ^ (q - 1) : ℝ) : ℂ)) * (1 + g y) +
        ((m : ℂ) + 2) * asympDecayConstNeg m *
          (((y ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((y ^ q : ℝ) : ℂ)) * g' y -
        E * (((y ^ q : ℝ) : ℂ) * (1 + g y)) := by ring
    _ = _ := by rw [hm1, hm2, hm3]; dsimp [q]; push_cast; ring

/-- Negative-side version of `tendsto_reducedDiffOp_div_asymp_of_isBigO` in `y = -x`. -/
theorem tendsto_reducedDiffOpNeg_div_asymp_of_isBigO {m : ℕ} (E : ℂ)
    (hmE : 3 ≤ m ∨ E = 0) {g g' g'' : ℝ → ℂ}
    (hg_deriv : ∀ᶠ y in Filter.atTop, HasDerivAt g (g' y) y)
    (hg'_deriv : ∀ᶠ y in Filter.atTop, HasDerivAt g' (g'' y) y)
    (hg : Asymptotics.IsBigO Filter.atTop g (fun y : ℝ ↦ y ^ (-1 : ℝ)))
    (hg' : Asymptotics.IsBigO Filter.atTop g' (fun y : ℝ ↦ y ^ (-2 : ℝ)))
    (hg'' : Asymptotics.IsBigO Filter.atTop g'' (fun y : ℝ ↦ y ^ (-3 : ℝ))) :
    Filter.Tendsto
      (fun y : ℝ ↦
        reducedDiffOpNeg m E (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g z))
          (deriv (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g z)))
          (deriv (deriv (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ) * (1 + g z)))) y /
          ((y ^ (-(m : ℝ) / 4 + ((m : ℝ) - 2) / 2) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
  let q : ℝ := -(m : ℝ) / 4
  have hnhds_g : ∀ᶠ y in Filter.atTop, ∀ᶠ z in nhds y, HasDerivAt g (g' z) z := by
    rcases Filter.eventually_atTop.mp hg_deriv with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N + 1, fun y hy ↦
      Filter.Eventually.mono (Ioi_mem_nhds (show N < y by linarith)) fun _ hz ↦ hN _ hz.le⟩
  have hdiv_eq : ∀ᶠ y in Filter.atTop,
      reducedDiffOpNeg m E (fun z : ℝ ↦ ((z ^ q : ℝ) : ℂ) * (1 + g z))
          (deriv (fun z : ℝ ↦ ((z ^ q : ℝ) : ℂ) * (1 + g z)))
          (deriv (deriv (fun z : ℝ ↦ ((z ^ q : ℝ) : ℂ) * (1 + g z)))) y /
          ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((m : ℂ) + 2) * asympDecayConstNeg m * (((y ^ (1 : ℝ) : ℝ) : ℂ) * g' y) -
          (q : ℂ) * ((q - 1 : ℝ) : ℂ) *
            (((y ^ (-((m : ℝ) + 2) / 2) : ℝ) : ℂ) * (1 + g y)) -
          2 * (q : ℂ) * (((y ^ (-((m : ℝ) / 2) : ℝ) : ℝ) : ℂ) * g' y) -
          (((y ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) * g'' y) -
          E * (((y ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) * (1 + g y)) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hnhds_g, hg'_deriv] with y hy hng hg'y
    rw [reducedDiffOpNeg_rpow_ansatz_eq m E hy hng hg'y]
    have hrpow_eq : ∀ a b : ℝ,
        ((y ^ a : ℝ) : ℂ) / ((y ^ b : ℝ) : ℂ) = ((y ^ (a - b) : ℝ) : ℂ) := fun a b ↦ by
      rw [← Complex.ofReal_div, ← Real.rpow_sub hy]
    have h1 : ((y ^ (q + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) /
        ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) = ((y ^ (1 : ℝ) : ℝ) : ℂ) := by
      rw [hrpow_eq]; congr 2; ring
    have h2 : ((y ^ (q - 2) : ℝ) : ℂ) / ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((y ^ (-((m : ℝ) + 2) / 2) : ℝ) : ℂ) := by rw [hrpow_eq]; congr 2; ring
    have h3 : ((y ^ (q - 1) : ℝ) : ℂ) / ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((y ^ (-((m : ℝ) / 2) : ℝ) : ℝ) : ℂ) := by rw [hrpow_eq]; congr 2; ring
    have h4 : ((y ^ q : ℝ) : ℂ) / ((y ^ (q + ((m : ℝ) - 2) / 2) : ℝ) : ℂ) =
        ((y ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) := by rw [hrpow_eq]; congr 2; ring
    have hrearr : ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 b4 c4 a5 b5 c5 D : ℂ,
        (a1 * (b1 * c1) - a2 * (b2 * c2) - a3 * (b3 * c3) - b4 * c4 - a5 * (b5 * c5)) / D =
          a1 * ((b1 / D) * c1) - a2 * ((b2 / D) * c2) - a3 * ((b3 / D) * c3) -
            ((b4 / D) * c4) - a5 * ((b5 / D) * c5) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
      ring
    dsimp [q] at h1 h2 h3 h4 ⊢
    rw [hrearr, h1, h2, h3, h4]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1g : Asymptotics.IsBigO Filter.atTop (fun y ↦ (1 : ℂ) + g y)
      (fun y : ℝ ↦ y ^ (0 : ℝ)) := by
    have hg0 := hg.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num))
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add hg0).isBigO_one ℝ
  have ht1 := Filter.Tendsto.const_mul (((m : ℂ) + 2) * asympDecayConstNeg m)
    (tendsto_rpow_mul_isBigO_zero 1 hg' (by norm_num))
  have ht2 := Filter.Tendsto.const_mul ((q : ℂ) * ((q - 1 : ℝ) : ℂ))
    (tendsto_rpow_mul_isBigO_zero (-((m : ℝ) + 2) / 2) h1g (by linarith))
  have ht3 := Filter.Tendsto.const_mul (2 * (q : ℂ))
    (tendsto_rpow_mul_isBigO_zero (-((m : ℝ) / 2)) hg' (by linarith))
  have ht4 := tendsto_rpow_mul_isBigO_zero (-((m : ℝ) - 2) / 2) hg'' (by linarith)
  have ht5 : Filter.Tendsto
      (fun y : ℝ ↦ E * (((y ^ (-((m : ℝ) - 2) / 2) : ℝ) : ℂ) * (1 + g y)))
      Filter.atTop (nhds 0) := by
    rcases hmE with hm3 | rfl
    · have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      simpa using Filter.Tendsto.const_mul E
        (tendsto_rpow_mul_isBigO_zero (-((m : ℝ) - 2) / 2) h1g (by linarith))
    · simp
  have hsum := (((ht1.sub ht2).sub ht3).sub ht4).sub ht5
  simp only [mul_zero, sub_zero] at hsum
  exact hsum.congr' (Filter.EventuallyEq.symm hdiv_eq)

/-- Negative-side leading power ansatz `φ(y) = y^(-m/4)` solves
`reducedDiffOpNeg = o(y^(-m/4 + (m-2)/2))` for `m ≥ 3` or `E = 0`. -/
theorem tendsto_reducedDiffOpNeg_div_asymp_leading {m : ℕ} (E : ℂ) (hmE : 3 ≤ m ∨ E = 0) :
    Filter.Tendsto
      (fun y : ℝ ↦
        reducedDiffOpNeg m E (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ))
          (deriv (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ)))
          (deriv (deriv (fun z : ℝ ↦ ((z ^ (-(m : ℝ) / 4) : ℝ) : ℂ)))) y /
          ((y ^ (-(m : ℝ) / 4 + ((m : ℝ) - 2) / 2) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
  simpa using tendsto_reducedDiffOpNeg_div_asymp_of_isBigO E hmE (g := 0) (g' := 0) (g'' := 0)
    (Filter.Eventually.of_forall fun y ↦ hasDerivAt_const y (0 : ℂ))
    (Filter.Eventually.of_forall fun y ↦ hasDerivAt_const y (0 : ℂ))
    (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _)

/-- Exact formula for `reducedDiffOp 1 E` evaluated on `x^(-1/4)` for arbitrary `E` and `x > 0`. -/
theorem reducedDiffOp_one_eq (E : ℂ) {x : ℝ} (hx : 0 < x) :
    reducedDiffOp 1 E (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
      (deriv (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) x =
      -((5 / 16 : ℂ)) * ((x ^ (-9 / 4 : ℝ) : ℝ) : ℂ) - E * ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) := by
  have h := reducedDiffOp_rpow_ansatz_eq 1 E (g := 0) (g' := 0) (g'' := 0) hx
    (Filter.Eventually.of_forall fun y ↦ hasDerivAt_const y (0 : ℂ)) (hasDerivAt_const x (0 : ℂ))
  norm_num at h ⊢
  simpa [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num,
    show (-9 / 4 : ℝ) = -(9 / 4) by norm_num] using h

/-- For `m = 1` and any `E : ℂ`, dividing `reducedDiffOp 1 E` on `x^(-1/4)` by `x^(-1/4)` tends
to `-E`, showing the `-E ψ₁` term dominates whenever `E ≠ 0`. -/
theorem reducedDiffOp_one_div_ansatz_tendsto_neg (E : ℂ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        reducedDiffOp 1 E (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
          (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
          (deriv (deriv (fun y : ℝ ↦ ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) x /
          ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds (-E)) := by
  have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [show -(2 : ℝ) = (-2 : ℝ) by norm_num] using
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ -((5 / 16 : ℂ)) * ((x ^ (-2 : ℝ) : ℝ) : ℂ) - E)
      Filter.atTop (nhds (-E)) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp h0).const_mul
      (-(5 / 16 : ℂ))).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [reducedDiffOp_one_eq E hx]
  have hx0 : ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  have hr : ((x ^ (-9 / 4 : ℝ) : ℝ) : ℂ) / ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
      ((x ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.rpow_sub hx]; congr 2; norm_num
  rw [sub_div, mul_div_assoc, hr, mul_div_cancel_right₀ _ hx0]

/-- Negative-side exact formula for `reducedDiffOpNeg 1 E` evaluated on `y^(-1/4)` for `y > 0`. -/
theorem reducedDiffOpNeg_one_eq (E : ℂ) {y : ℝ} (hy : 0 < y) :
    reducedDiffOpNeg 1 E (fun z : ℝ ↦ ((z ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      (deriv (fun z : ℝ ↦ ((z ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
      (deriv (deriv (fun z : ℝ ↦ ((z ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) y =
      -((5 / 16 : ℂ)) * ((y ^ (-9 / 4 : ℝ) : ℝ) : ℂ) - E * ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) := by
  have h := reducedDiffOpNeg_rpow_ansatz_eq 1 E (g := 0) (g' := 0) (g'' := 0) hy
    (Filter.Eventually.of_forall fun z ↦ hasDerivAt_const z (0 : ℂ)) (hasDerivAt_const y (0 : ℂ))
  norm_num at h ⊢
  simpa [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num,
    show (-9 / 4 : ℝ) = -(9 / 4) by norm_num] using h

/-- Negative-side `m = 1, E = 1` counterexample: dividing `reducedDiffOpNeg 1 1` on `y^(-1/4)` by
`y^(-1/4)` tends to `-1` as `y = -x → ∞`. -/
theorem reducedDiffOpNeg_one_div_ansatz_tendsto_neg_one :
    Filter.Tendsto
      (fun y : ℝ ↦
        reducedDiffOpNeg 1 1 (fun z : ℝ ↦ ((z ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
          (deriv (fun z : ℝ ↦ ((z ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))
          (deriv (deriv (fun z : ℝ ↦ ((z ^ (-1 / 4 : ℝ) : ℝ) : ℂ)))) y /
          ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds (-1)) := by
  have h0 : Filter.Tendsto (fun y : ℝ ↦ y ^ (-2 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [show -(2 : ℝ) = (-2 : ℝ) by norm_num] using
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
  have hlim : Filter.Tendsto
      (fun y : ℝ ↦ -((5 / 16 : ℂ)) * ((y ^ (-2 : ℝ) : ℝ) : ℂ) - (1 : ℂ))
      Filter.atTop (nhds (-1)) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp h0).const_mul
      (-(5 / 16 : ℂ))).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with y hy
  rw [reducedDiffOpNeg_one_eq 1 hy]
  have hy0 : ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy _).ne'
  have hr : ((y ^ (-9 / 4 : ℝ) : ℝ) : ℂ) / ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
      ((y ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.rpow_sub hy]; congr 2; norm_num
  rw [sub_div, mul_div_assoc, hr, one_mul, div_self hy0]

/-- Positive-side leading asymptotic waveform `exp(-b |x|^p) |x|^{-m/4}`. -/
noncomputable def asympLead (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-asympDecayConst m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
    ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)

theorem asympLead_def (m : ℕ) :
    asympLead m = fun x ↦
      Complex.exp (-asympDecayConst m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ) := by rfl

@[simp]
theorem asympLead_apply (m : ℕ) (x : ℝ) :
    asympLead m x =
      Complex.exp (-asympDecayConst m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ) := by rfl

/-- Negative-side leading asymptotic waveform `exp(-b₋ |x|^p) |x|^{-m/4}`. -/
noncomputable def asympLeadNeg (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-asympDecayConstNeg m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
    ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)

theorem asympLeadNeg_def (m : ℕ) :
    asympLeadNeg m = fun x ↦
      Complex.exp (-asympDecayConstNeg m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ) := by rfl

@[simp]
theorem asympLeadNeg_apply (m : ℕ) (x : ℝ) :
    asympLeadNeg m x =
      Complex.exp (-asympDecayConstNeg m * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ) := by rfl

private lemma continuousOn_norm_sq_exp_decay_abs {b : ℂ} (m : ℕ)
    {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn
      (fun x : ℝ ↦ ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2) s := by
  refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
  have h1 : ContinuousOn (fun x : ℝ ↦ |x| ^ asympPower m) s :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by rw [asympPower_def]; positivity)).continuousOn
  have h2 : ContinuousOn (fun x : ℝ ↦ |x| ^ (-(m : ℝ) / 4)) s := fun x hx ↦
    (continuous_abs.continuousAt.rpow_const
      (Or.inl (abs_ne_zero.mpr (hs x hx)))).continuousWithinAt
  exact (Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1))).mul
    (Complex.continuous_ofReal.comp_continuousOn h2)

private lemma integrableOn_norm_sq_exp_decay_Ici {b : ℂ} (hb : 0 < b.re) (m : ℕ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2) (Set.Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hp1 : 1 ≤ asympPower m := by
    rw [asympPower_def]; linarith [show (0 : ℝ) ≤ m from by positivity]
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    (continuousOn_norm_sq_exp_decay_abs (b := b) m fun x hx ↦
      by linarith [Set.mem_Ioi.mp hx]).aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_exp_mul_Ioi (a := -(2 * b.re)) (by linarith) 1).mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxgt : 1 < x := Set.mem_Ioi.mp hx
  have hx1 : (1 : ℝ) ≤ x := hxgt.le
  have hx_abs : |x| = x := abs_of_nonneg (by linarith)
  have hrpow1 : x ≤ x ^ asympPower m := Real.self_le_rpow_of_one_le hx1 hp1
  have hrpow2 : x ^ (-(m : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [show (0 : ℝ) ≤ m from by positivity])
  have hre : (-b * ((|x| ^ asympPower m : ℝ) : ℂ)).re = -b.re * |x| ^ asympPower m := by
    simp [Complex.mul_re]
  have hnorm : ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
      ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2 =
      Real.exp (-2 * b.re * x ^ asympPower m) * (x ^ (-(m : ℝ) / 4)) ^ 2 := by
    rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), hx_abs, mul_pow,
      ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), hnorm]
  have hsq_le : (x ^ (-(m : ℝ) / 4)) ^ 2 ≤ 1 := by
    have hnn := Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) (-(m : ℝ) / 4)
    nlinarith
  have hexp_le : Real.exp (-2 * b.re * x ^ asympPower m) ≤ Real.exp (-(2 * b.re) * x) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hb]
  calc Real.exp (-2 * b.re * x ^ asympPower m) * (x ^ (-(m : ℝ) / 4)) ^ 2
      ≤ Real.exp (-2 * b.re * x ^ asympPower m) * 1 :=
        mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
    _ = Real.exp (-2 * b.re * x ^ asympPower m) := mul_one _
    _ ≤ Real.exp (-(2 * b.re) * x) := hexp_le

private lemma integrableOn_norm_sq_exp_decay_Iic {b : ℂ} (hb : 0 < b.re) (m : ℕ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2) (Set.Iic (-1)) := by
  have hp1 : 1 ≤ asympPower m := by
    rw [asympPower_def]; linarith [show (0 : ℝ) ≤ m from by positivity]
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
        ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Iic (-1 : ℝ))) :=
    (continuousOn_norm_sq_exp_decay_abs (b := b) m fun x hx ↦
      by linarith [Set.mem_Iic.mp hx]).aestronglyMeasurable measurableSet_Iic
  refine (integrableOn_exp_mul_Iic (a := 2 * b.re) (by linarith) (-1)).mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with x hx
  have hxle : x ≤ -1 := Set.mem_Iic.mp hx
  have hx1 : (1 : ℝ) ≤ -x := by linarith
  have hx_abs : |x| = -x := abs_of_nonpos (by linarith)
  have hrpow1 : -x ≤ (-x) ^ asympPower m := Real.self_le_rpow_of_one_le hx1 hp1
  have hrpow2 : (-x) ^ (-(m : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [show (0 : ℝ) ≤ m from by positivity])
  have hre : (-b * ((|x| ^ asympPower m : ℝ) : ℂ)).re = -b.re * |x| ^ asympPower m := by
    simp [Complex.mul_re]
  have hnorm : ‖Complex.exp (-b * ((|x| ^ asympPower m : ℝ) : ℂ)) *
      ((|x| ^ (-(m : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2 =
      Real.exp (-2 * b.re * (-x) ^ asympPower m) * ((-x) ^ (-(m : ℝ) / 4)) ^ 2 := by
    rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), hx_abs, mul_pow,
      ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), hnorm]
  have hsq_le : ((-x) ^ (-(m : ℝ) / 4)) ^ 2 ≤ 1 := by
    have hnn := Real.rpow_nonneg (show (0 : ℝ) ≤ -x by linarith) (-(m : ℝ) / 4)
    nlinarith
  have hexp_le : Real.exp (-2 * b.re * (-x) ^ asympPower m) ≤ Real.exp (2 * b.re * x) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hb]
  calc Real.exp (-2 * b.re * (-x) ^ asympPower m) * ((-x) ^ (-(m : ℝ) / 4)) ^ 2
      ≤ Real.exp (-2 * b.re * (-x) ^ asympPower m) * 1 :=
        mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
    _ = Real.exp (-2 * b.re * (-x) ^ asympPower m) := mul_one _
    _ ≤ Real.exp (2 * b.re * x) := hexp_le

/-- Positive-side asymptotic waveform `asympLead m` is square-integrable (`L²`) on `[1, ∞)`. -/
theorem integrableOn_norm_sq_asympLead_Ici (m : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ ‖asympLead m x‖ ^ 2) (Set.Ici 1) := by
  simpa only [asympLead_apply] using
    integrableOn_norm_sq_exp_decay_Ici (asympDecayConst_re_pos m) m

/-- Reflected negative-side asymptotic waveform `asympLeadNeg m` is square-integrable (`L²`) on
`(-∞, -1]`. -/
theorem integrableOn_norm_sq_asympLeadNeg_Iic (m : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ ‖asympLeadNeg m x‖ ^ 2) (Set.Iic (-1)) := by
  simpa only [asympLeadNeg_apply] using
    integrableOn_norm_sq_exp_decay_Iic (asympDecayConstNeg_re_pos m) m

end

end Papers.arxiv_2412_07457
