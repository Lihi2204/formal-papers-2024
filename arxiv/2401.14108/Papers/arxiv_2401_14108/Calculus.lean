/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2401_14108.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.Bilinear

/-!
# Fourier Differentiation and Smoothness in Weighted Periodic Wiener Spaces

This module develops continuous linear differentiation operators on
`PeriodicWiener`, proves that every `U : PeriodicWiener m` is `C^m` with pointwise
derivatives given by termwise differentiation of its Fourier series, establishes exact norm
identities (showing in particular that `‖U'‖₁ = ‖U‖₂ - |c₀|` and `‖U''‖₀ = ‖U‖₂ - |c₀|`), product
rules, shift commutation, trigonometric derivative identities, and `C^∞` regularity of quadratic
maps `U ↦ L (mulWeighted U U)`.

## Main declarations

* `PeriodicWiener.derivCLM`: continuous linear differentiation
  `PeriodicWiener (m + 1) →L[ℝ] PeriodicWiener m`.
* `PeriodicWiener.deriv1CLM`,
  `PeriodicWiener.derivToOneCLM`,
  `PeriodicWiener.deriv2CLM`: first- and second-order differentiation operators
  on $Y \to X$, $Z \to Y$, and $Z \to X$.
* `PeriodicWiener.hasDerivAt_derivCLM`,
  `PeriodicWiener.deriv_eq_derivCLM`,
  `PeriodicWiener.contDiff`: termwise Fourier differentiation and `ContDiff ℝ m`.
* `PeriodicWiener.norm_derivCLM_eq`,
  `PeriodicWiener.norm_deriv2CLM_eq`: exact weighted norm identities.
* `PeriodicWiener.deriv1CLM_mulWeighted`,
  `PeriodicWiener.derivToOneCLM_mulWeighted`,
  `PeriodicWiener.deriv2CLM_mulWeighted`: first- and second-order product rules.
* `PeriodicWiener.contDiff_clm_mulSelf`: `C^∞` regularity and Fréchet
  derivatives of `U ↦ L (mulWeighted U U)`.

## Source correspondence

* `P3.tex`:
  * Spaces $Y, Z$ and norms $\|\cdot\|_1, \|\cdot\|_2$:
    `PeriodicWiener.deriv1CLM`,
    `PeriodicWiener.deriv2CLM`,
    `PeriodicWiener.norm_deriv1CLM_le`,
    `PeriodicWiener.norm_deriv2CLM_le`.
  * Product and shift differentiation identities in Lemma 2 and Section 3:
    `PeriodicWiener.deriv1CLM_mulWeighted`,
    `PeriodicWiener.deriv2CLM_mulWeighted`,
    `PeriodicWiener.derivCLM_shiftCLM`.

## Formalization Notes

* In `P3.tex` (`\label{Lem2}` proof, line 192), the text writes $\|U'\| = \|U\|_1$ and
  $\|U''\| = \|U\|_2$. The exact identities proved here are `‖deriv1CLM U‖ = ‖U‖ - ‖coeff U 0‖`
  (`norm_deriv1CLM_eq`) and `‖deriv2CLM U‖ = ‖U‖ - ‖coeff U 0‖` (`norm_deriv2CLM_eq`), which are
  strictly smaller than `‖U‖` whenever `coeff U 0 ≠ 0`. The inequalities `‖deriv1CLM U‖ ≤ ‖U‖`
  and `‖deriv2CLM U‖ ≤ ‖U‖` still hold, so Lemma 2 itself is unaffected.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff ComplexConjugate

namespace Papers.arxiv_2401_14108.PeriodicWiener

/-! ### Continuous linear differentiation operators `derivCLM` -/

section DerivCLM

private theorem norm_intCast_eq (k : ℤ) : ‖(k : ℂ)‖ = (k.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem deriv_coeff_symm {m : ℕ} (U : PeriodicWiener (m + 1)) (k : ℤ) :
    ((-k : ℤ) : ℂ) * Complex.I * coeff U (-k) =
      star ((k : ℂ) * Complex.I * coeff U k) := by
  rw [coeff_neg_mode, star_mul', star_mul', RCLike.star_def, Complex.conj_I]
  simp [Int.cast_neg]

private theorem weight_deriv_term_eq (m : ℕ) (U : PeriodicWiener (m + 1)) (k : ℤ) :
    wienerWeight m k * ‖(k : ℂ) * Complex.I * coeff U k‖ =
      if k = 0 then 0 else wienerWeight (m + 1) k * ‖coeff U k‖ := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [wienerWeight_of_ne_zero m hk, wienerWeight_of_ne_zero (m + 1) hk,
      norm_mul, norm_mul, Complex.norm_I, mul_one, norm_intCast_eq, pow_succ']
    ring

private theorem weight_deriv_term_le (m : ℕ) (U : PeriodicWiener (m + 1)) (k : ℤ) :
    wienerWeight m k * ‖(k : ℂ) * Complex.I * coeff U k‖ ≤
      wienerWeight (m + 1) k * ‖coeff U k‖ := by
  rw [weight_deriv_term_eq]
  split_ifs
  · exact mul_nonneg (wienerWeight_nonneg _ _) (norm_nonneg _)
  · exact le_rfl

private theorem deriv_coeff_summable (m : ℕ) (U : PeriodicWiener (m + 1)) :
    Summable fun k : ℤ ↦ wienerWeight m k * ‖(k : ℂ) * Complex.I * coeff U k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (wienerWeight_nonneg m _) (norm_nonneg _))
    (weight_deriv_term_le m U) U.summable_weight_norm_coeff

/-- Continuous linear differentiation operator `PeriodicWiener (m + 1) →L[ℝ] PeriodicWiener m`,
acting on Fourier coefficients via `c_k ↦ i k c_k`. -/
def derivCLM (m : ℕ) : PeriodicWiener (m + 1) →L[ℝ] PeriodicWiener m :=
  LinearMap.mkContinuous
    { toFun := fun U ↦
        ofRealCoeff m (fun k ↦ (k : ℂ) * Complex.I * coeff U k)
          (deriv_coeff_symm U) (deriv_coeff_summable m U)
      map_add' := fun U V ↦ ext_coeff fun k ↦ by
        simp only [coeff_ofRealCoeff, coeff_add]; ring
      map_smul' := fun r U ↦ ext_coeff fun k ↦ by
        simp only [coeff_ofRealCoeff, RingHom.id_apply, coeff_smul]; ring }
    1
    (fun U ↦ by
      rw [one_mul, norm_def, norm_def]
      change (∑' k : ℤ, wienerWeight m k *
        ‖coeff (ofRealCoeff m (fun k ↦ (k : ℂ) * Complex.I * coeff U k)
          (deriv_coeff_symm U) (deriv_coeff_summable m U)) k‖) ≤ _
      simp_rw [coeff_ofRealCoeff]
      exact (deriv_coeff_summable m U).tsum_le_tsum (weight_deriv_term_le m U)
        U.summable_weight_norm_coeff)

/-- Fourier coefficients of `derivCLM m U`: `coeff (derivCLM m U) k = i k coeff U k`. -/
@[simp, grind =] theorem coeff_derivCLM (m : ℕ) (U : PeriodicWiener (m + 1)) (k : ℤ) :
    coeff (derivCLM m U) k = (k : ℂ) * Complex.I * coeff U k := by
  change coeff (ofRealCoeff m (fun j ↦ (j : ℂ) * Complex.I * coeff U j)
    (deriv_coeff_symm U) (deriv_coeff_summable m U)) k = _
  rw [coeff_ofRealCoeff]

/-- Exact weighted norm identity for `derivCLM`: `‖derivCLM m U‖ = ‖U‖ - ‖coeff U 0‖`. -/
theorem norm_derivCLM_eq (m : ℕ) (U : PeriodicWiener (m + 1)) :
    ‖derivCLM m U‖ = ‖U‖ - ‖coeff U 0‖ := by
  have hdiff : ∀ k : ℤ,
      wienerWeight (m + 1) k * ‖coeff U k‖ - wienerWeight m k * ‖coeff (derivCLM m U) k‖ =
        if k = 0 then ‖coeff U 0‖ else 0 := by
    intro k
    rw [coeff_derivCLM, weight_deriv_term_eq]
    split_ifs with hk
    · subst hk; simp
    · ring
  have hsum_deriv : Summable fun k : ℤ ↦ wienerWeight m k * ‖coeff (derivCLM m U) k‖ :=
    (derivCLM m U).summable_weight_norm_coeff
  have htsum : (∑' k : ℤ, wienerWeight (m + 1) k * ‖coeff U k‖) -
      (∑' k : ℤ, wienerWeight m k * ‖coeff (derivCLM m U) k‖) =
      ∑' k : ℤ, (if k = 0 then ‖coeff U 0‖ else 0) := by
    rw [← U.summable_weight_norm_coeff.tsum_sub hsum_deriv]
    exact tsum_congr hdiff
  rw [← norm_def U, ← norm_def (derivCLM m U), tsum_ite_eq] at htsum
  linarith

/-- Norm bound `‖derivCLM m U‖ ≤ ‖U‖`. -/
theorem norm_derivCLM_le (m : ℕ) (U : PeriodicWiener (m + 1)) : ‖derivCLM m U‖ ≤ ‖U‖ := by
  rw [norm_derivCLM_eq]
  linarith [norm_nonneg (coeff U 0)]

/-- Operator norm bound `‖derivCLM m‖ ≤ 1`. -/
theorem opNorm_derivCLM_le (m : ℕ) :
    ‖(derivCLM m : PeriodicWiener (m + 1) →L[ℝ] PeriodicWiener m)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun U ↦ by
    simpa using norm_derivCLM_le m U)

/-- Strict inequality `‖derivCLM m U‖ < ‖U‖` whenever `coeff U 0 ≠ 0`. -/
theorem norm_derivCLM_lt_of_coeff_zero_ne_zero (m : ℕ) {U : PeriodicWiener (m + 1)}
    (h0 : coeff U 0 ≠ 0) : ‖derivCLM m U‖ < ‖U‖ := by
  rw [norm_derivCLM_eq]
  linarith [norm_pos_iff.mpr h0]

/-- `derivCLM` commutes with inclusions `inclCLM`. -/
theorem inclCLM_derivCLM_succ {m n : ℕ} (h : m ≤ n) (U : PeriodicWiener (n + 1)) :
    inclCLM h (derivCLM n U) = derivCLM m (inclCLM (Nat.add_le_add_right h 1) U) := by
  refine ext_coeff fun k ↦ ?_
  simp

/-- `derivCLM` commutes with spatial shifts `shiftCLM`. -/
@[simp] theorem derivCLM_shiftCLM (m : ℕ) (a : ℝ) (U : PeriodicWiener (m + 1)) :
    derivCLM m (shiftCLM (m + 1) a U) = shiftCLM m a (derivCLM m U) := by
  refine ext_coeff fun k ↦ ?_
  simp [mul_assoc, mul_left_comm]

/-- First derivative operator `PeriodicWiener 1 →L[ℝ] PeriodicWiener 0` ($Y \to X$). -/
def deriv1CLM : PeriodicWiener 1 →L[ℝ] PeriodicWiener 0 := derivCLM 0

/-- First derivative operator `PeriodicWiener 2 →L[ℝ] PeriodicWiener 1` ($Z \to Y$). -/
def derivToOneCLM : PeriodicWiener 2 →L[ℝ] PeriodicWiener 1 := derivCLM 1

/-- Second derivative operator `PeriodicWiener 2 →L[ℝ] PeriodicWiener 0` ($Z \to X$). -/
def deriv2CLM : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 := (derivCLM 0).comp (derivCLM 1)

/-- Definitional equation for `deriv1CLM`. -/
theorem deriv1CLM_def : deriv1CLM = derivCLM 0 := (rfl)

/-- Definitional equation for `derivToOneCLM`. -/
theorem derivToOneCLM_def : derivToOneCLM = derivCLM 1 := (rfl)

/-- Definitional equation for `deriv2CLM`. -/
theorem deriv2CLM_def : deriv2CLM = deriv1CLM.comp derivToOneCLM := (rfl)

@[simp, grind =] theorem coeff_deriv1CLM (U : PeriodicWiener 1) (k : ℤ) :
    coeff (deriv1CLM U) k = (k : ℂ) * Complex.I * coeff U k :=
  coeff_derivCLM 0 U k

@[simp, grind =] theorem coeff_derivToOneCLM (U : PeriodicWiener 2) (k : ℤ) :
    coeff (derivToOneCLM U) k = (k : ℂ) * Complex.I * coeff U k :=
  coeff_derivCLM 1 U k

@[simp, grind =] theorem coeff_deriv2CLM (U : PeriodicWiener 2) (k : ℤ) :
    coeff (deriv2CLM U) k = -((k : ℂ) ^ 2) * coeff U k := by
  rw [deriv2CLM_def, ContinuousLinearMap.comp_apply, coeff_deriv1CLM, coeff_derivToOneCLM]
  calc
    (k : ℂ) * Complex.I * ((k : ℂ) * Complex.I * coeff U k)
        = (k : ℂ) ^ 2 * Complex.I ^ 2 * coeff U k := by ring
    _ = -((k : ℂ) ^ 2) * coeff U k := by rw [Complex.I_sq]; ring

/-- Compatibility of `derivToOneCLM` and `deriv1CLM` under inclusion:
`inclCLM (Nat.zero_le 1) (derivToOneCLM U) = deriv1CLM (inclCLM (Nat.le_succ 1) U)`. -/
@[simp] theorem inclCLM_derivToOneCLM (U : PeriodicWiener 2) :
    inclCLM (Nat.zero_le 1) (derivToOneCLM U) = deriv1CLM (inclCLM (Nat.le_succ 1) U) :=
  inclCLM_derivCLM_succ (Nat.zero_le 1) U

/-- Exact norm identity for `deriv1CLM`: `‖deriv1CLM U‖ = ‖U‖ - ‖coeff U 0‖`. -/
theorem norm_deriv1CLM_eq (U : PeriodicWiener 1) :
    ‖deriv1CLM U‖ = ‖U‖ - ‖coeff U 0‖ :=
  norm_derivCLM_eq 0 U

/-- Norm bound `‖deriv1CLM U‖ ≤ ‖U‖`. -/
theorem norm_deriv1CLM_le (U : PeriodicWiener 1) : ‖deriv1CLM U‖ ≤ ‖U‖ :=
  norm_derivCLM_le 0 U

/-- Exact norm identity for `derivToOneCLM`: `‖derivToOneCLM U‖ = ‖U‖ - ‖coeff U 0‖`. -/
theorem norm_derivToOneCLM_eq (U : PeriodicWiener 2) :
    ‖derivToOneCLM U‖ = ‖U‖ - ‖coeff U 0‖ :=
  norm_derivCLM_eq 1 U

/-- Exact norm identity for `deriv2CLM`: `‖deriv2CLM U‖ = ‖U‖ - ‖coeff U 0‖`. -/
theorem norm_deriv2CLM_eq (U : PeriodicWiener 2) :
    ‖deriv2CLM U‖ = ‖U‖ - ‖coeff U 0‖ := by
  rw [deriv2CLM_def, ContinuousLinearMap.comp_apply, norm_deriv1CLM_eq, coeff_derivToOneCLM,
    norm_derivToOneCLM_eq]
  simp

/-- Norm bound `‖deriv2CLM U‖ ≤ ‖U‖`. -/
theorem norm_deriv2CLM_le (U : PeriodicWiener 2) : ‖deriv2CLM U‖ ≤ ‖U‖ := by
  rw [norm_deriv2CLM_eq]
  linarith [norm_nonneg (coeff U 0)]

/-- Operator norm bound `‖deriv1CLM‖ ≤ 1`. -/
theorem opNorm_deriv1CLM_le : ‖deriv1CLM‖ ≤ 1 := opNorm_derivCLM_le 0

/-- Operator norm bound `‖derivToOneCLM‖ ≤ 1`. -/
theorem opNorm_derivToOneCLM_le : ‖derivToOneCLM‖ ≤ 1 := opNorm_derivCLM_le 1

/-- Operator norm bound `‖deriv2CLM‖ ≤ 1`. -/
theorem opNorm_deriv2CLM_le : ‖deriv2CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun U ↦ by
    simpa using norm_deriv2CLM_le U)

/-- `deriv1CLM` commutes with spatial shifts. -/
@[simp] theorem deriv1CLM_shiftCLM (a : ℝ) (U : PeriodicWiener 1) :
    deriv1CLM (shiftCLM 1 a U) = shiftCLM 0 a (deriv1CLM U) :=
  derivCLM_shiftCLM 0 a U

/-- `derivToOneCLM` commutes with spatial shifts. -/
@[simp] theorem derivToOneCLM_shiftCLM (a : ℝ) (U : PeriodicWiener 2) :
    derivToOneCLM (shiftCLM 2 a U) = shiftCLM 1 a (derivToOneCLM U) :=
  derivCLM_shiftCLM 1 a U

/-- `deriv2CLM` commutes with spatial shifts. -/
@[simp] theorem deriv2CLM_shiftCLM (a : ℝ) (U : PeriodicWiener 2) :
    deriv2CLM (shiftCLM 2 a U) = shiftCLM 0 a (deriv2CLM U) := by
  rw [deriv2CLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    derivToOneCLM_shiftCLM, deriv1CLM_shiftCLM]

end DerivCLM

/-! ### Pointwise differentiability and `ContDiff ℝ m` regularity -/

section PointwiseCalculus

private def fourierTerm (c : ℤ → ℂ) (k : ℤ) (z : ℝ) : ℂ :=
  c k * Complex.exp ((k : ℂ) * Complex.I * z)

private theorem hasDerivAt_fourierTerm (c : ℤ → ℂ) (k : ℤ) (z : ℝ) :
    HasDerivAt (fourierTerm c k) ((k : ℂ) * Complex.I * c k *
      Complex.exp ((k : ℂ) * Complex.I * z)) z := by
  have harg : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * Complex.I * (t : ℂ))
      ((k : ℂ) * Complex.I) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) z := Complex.ofRealCLM.hasDerivAt
    simpa using h1.const_mul ((k : ℂ) * Complex.I)
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)))
      (((k : ℂ) * Complex.I) • Complex.exp ((k : ℂ) * Complex.I * (z : ℂ))) z :=
    (Complex.hasDerivAt_exp ((k : ℂ) * Complex.I * (z : ℂ))).scomp z harg
  change HasDerivAt (fun t : ℝ ↦ c k * Complex.exp ((k : ℂ) * Complex.I * t)) _ z
  exact (hexp.const_mul (c k)).congr_deriv (by simp [smul_eq_mul]; ring)

private theorem norm_deriv_fourierTerm (c : ℤ → ℂ) (k : ℤ) (z : ℝ) :
    ‖(k : ℂ) * Complex.I * c k * Complex.exp ((k : ℂ) * Complex.I * z)‖ =
      (k.natAbs : ℝ) * ‖c k‖ := by
  have hexp : Complex.exp ((k : ℂ) * Complex.I * z) =
      Complex.exp (((k : ℝ) * z : ℝ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul,
    Complex.norm_I, mul_one, norm_intCast_eq]

private theorem norm_deriv_fourierTerm_le_weight {m : ℕ} (U : PeriodicWiener (m + 1)) (k : ℤ)
    (z : ℝ) :
    ‖(k : ℂ) * Complex.I * coeff U k * Complex.exp ((k : ℂ) * Complex.I * z)‖ ≤
      wienerWeight (m + 1) k * ‖coeff U k‖ := by
  rw [norm_deriv_fourierTerm]
  by_cases hk : k = 0
  · subst hk; simp [norm_nonneg]
  · rw [wienerWeight_of_ne_zero (m + 1) hk]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by exact_mod_cast Int.natAbs_pos.mpr hk) (Nat.succ_ne_zero m))
      (norm_nonneg _)

/-- Every `U : PeriodicWiener (m + 1)` is differentiable everywhere on `ℝ` with pointwise
derivative `derivCLM m U z`. -/
theorem hasDerivAt_derivCLM {m : ℕ} (U : PeriodicWiener (m + 1)) (z : ℝ) :
    HasDerivAt (U : ℝ → ℝ) (derivCLM m U z) z := by
  have hcomplex : HasDerivAt (fun t : ℝ ↦ ∑' k : ℤ, fourierTerm (coeff U) k t)
      (∑' k : ℤ, (k : ℂ) * Complex.I * coeff U k *
        Complex.exp ((k : ℂ) * Complex.I * z)) z :=
    hasDerivAt_tsum U.summable_weight_norm_coeff
      (fun k t ↦ hasDerivAt_fourierTerm (coeff U) k t)
      (fun k t ↦ norm_deriv_fourierTerm_le_weight U k t)
      ((U.hasSum_fourier 0).summable) z
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hcomplex
  have hfun : (⇑Complex.reCLM ∘ fun t : ℝ ↦ ∑' k : ℤ, fourierTerm (coeff U) k t) = ⇑U :=
    funext fun t ↦ (U.apply_eq_re_tsum t).symm
  have hval : Complex.reCLM (∑' k : ℤ, (k : ℂ) * Complex.I * coeff U k *
        Complex.exp ((k : ℂ) * Complex.I * z)) = derivCLM m U z := by
    rw [Complex.reCLM_apply, (derivCLM m U).apply_eq_re_tsum z]
    congr 1
    exact tsum_congr fun k ↦ by rw [coeff_derivCLM]
  rw [hfun, hval] at hreal
  exact hreal

/-- Pointwise derivative equality `deriv U z = derivCLM m U z`. -/
@[simp] theorem deriv_eq_derivCLM {m : ℕ} (U : PeriodicWiener (m + 1)) (z : ℝ) :
    deriv U z = derivCLM m U z :=
  (U.hasDerivAt_derivCLM z).deriv

/-- Function-level derivative equality `deriv U = derivCLM m U`. -/
theorem deriv_fun_eq_derivCLM {m : ℕ} (U : PeriodicWiener (m + 1)) :
    deriv (U : ℝ → ℝ) = ⇑(derivCLM m U) :=
  funext U.deriv_eq_derivCLM

/-- `HasDerivAt` specialization for `deriv1CLM : PeriodicWiener 1 →L[ℝ] PeriodicWiener 0`. -/
theorem hasDerivAt_deriv1CLM (U : PeriodicWiener 1) (z : ℝ) :
    HasDerivAt (U : ℝ → ℝ) (deriv1CLM U z) z :=
  hasDerivAt_derivCLM U z

/-- `HasDerivAt` specialization for `derivToOneCLM : PeriodicWiener 2 →L[ℝ] PeriodicWiener 1`. -/
theorem hasDerivAt_derivToOneCLM (U : PeriodicWiener 2) (z : ℝ) :
    HasDerivAt (U : ℝ → ℝ) (derivToOneCLM U z) z :=
  hasDerivAt_derivCLM U z

/-- Second-order pointwise derivative identity for `U : PeriodicWiener 2`:
`HasDerivAt (deriv U) (deriv2CLM U z) z`. -/
theorem hasDerivAt_deriv_deriv2CLM (U : PeriodicWiener 2) (z : ℝ) :
    HasDerivAt (deriv (U : ℝ → ℝ)) (deriv2CLM U z) z := by
  rw [deriv_fun_eq_derivCLM (m := 1) U]
  exact (derivToOneCLM U).hasDerivAt_derivCLM z

/-- Second-order pointwise derivative formula for `U : PeriodicWiener 2`:
`deriv (deriv U) z = deriv2CLM U z`. -/
@[simp] theorem deriv_deriv_eq_deriv2CLM (U : PeriodicWiener 2) (z : ℝ) :
    deriv (deriv (U : ℝ → ℝ)) z = deriv2CLM U z :=
  (U.hasDerivAt_deriv_deriv2CLM z).deriv

/-- Every `U : PeriodicWiener 2` is differentiable at every `z : ℝ`. -/
theorem differentiable_deriv (U : PeriodicWiener 2) : Differentiable ℝ (deriv (U : ℝ → ℝ)) :=
  fun z ↦ (U.hasDerivAt_deriv_deriv2CLM z).differentiableAt

/-- Every `U : PeriodicWiener (m + 1)` is differentiable at every `z : ℝ`. -/
theorem differentiable {m : ℕ} (U : PeriodicWiener (m + 1)) : Differentiable ℝ (U : ℝ → ℝ) :=
  fun z ↦ (U.hasDerivAt_derivCLM z).differentiableAt

private theorem contDiff_fourierTerm (c : ℤ → ℂ) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fourierTerm c k) := by
  unfold fourierTerm
  have harg : ContDiff ℝ (⊤ : ℕ∞ω) (fun z : ℝ ↦ (k : ℂ) * Complex.I * (z : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞ω)))
  have hexp0 : ContDiff ℂ (⊤ : ℕ∞ω) Complex.exp := Complex.contDiff_exp
  have hexp1 : ContDiff ℝ (⊤ : ℕ∞ω) Complex.exp := hexp0.restrict_scalars ℝ
  have hexp : ContDiff ℝ (⊤ : ℕ∞ω) (fun z : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (z : ℂ))) :=
    hexp1.comp harg
  exact contDiff_const.mul hexp

private theorem iteratedDeriv_fourierTerm (c : ℤ → ℂ) (k : ℤ) (n : ℕ) :
    iteratedDeriv n (fourierTerm c k) =
      fun z ↦ ((k : ℂ) * Complex.I) ^ n * fourierTerm c k z := by
  induction n generalizing c with
  | zero => ext z; simp
  | succ n ih =>
    ext z
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fourierTerm c k) = fourierTerm (fun j ↦ (k : ℂ) * Complex.I * c j) k := by
      ext t
      exact (hasDerivAt_fourierTerm c k t).deriv
    rw [hderiv, ih (fun j ↦ (k : ℂ) * Complex.I * c j)]
    simp only [fourierTerm, pow_succ]
    ring

private theorem norm_iteratedFDeriv_fourierTerm (c : ℤ → ℂ) (k : ℤ) (n : ℕ) (z : ℝ) :
    ‖iteratedFDeriv ℝ n (fourierTerm c k) z‖ = (k.natAbs : ℝ) ^ n * ‖c k‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fourierTerm]
  have hexp : Complex.exp ((k : ℂ) * Complex.I * z) =
      Complex.exp (((k : ℝ) * z : ℝ) * Complex.I) := by
    congr 1; push_cast; ring
  simp only [fourierTerm]
  rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_mul,
    Complex.norm_I, mul_one, norm_intCast_eq]

/-- Every `U : PeriodicWiener m` is `C^m` as a real function `ℝ → ℝ`. -/
theorem contDiff {m : ℕ} (U : PeriodicWiener m) : ContDiff ℝ m (U : ℝ → ℝ) := by
  have hsum : ContDiff ℝ m (fun z : ℝ ↦ ∑' k : ℤ, fourierTerm (coeff U) k z) := by
    refine contDiff_tsum (fun k ↦ (contDiff_fourierTerm (coeff U) k).of_le le_top)
      (fun n _ ↦ U.summable_weight_norm_coeff) fun n k z hn ↦ ?_
    rw [norm_iteratedFDeriv_fourierTerm]
    have hnm : n ≤ m := WithTop.coe_le_coe.mp (mod_cast hn)
    by_cases hk : k = 0
    · subst hk
      cases n with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    · rw [wienerWeight_of_ne_zero m hk]
      have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1 hnm) (norm_nonneg _)
  have hfun : (fun z : ℝ ↦ (∑' k : ℤ, fourierTerm (coeff U) k z).re) = ⇑U :=
    funext fun z ↦ (U.apply_eq_re_tsum z).symm
  rw [← hfun]
  exact (Complex.reCLM.contDiff.of_le le_top).comp hsum

/-- Every `U : PeriodicWiener 2` belongs to `C²(ℝ, ℝ)`. -/
theorem contDiff_two (U : PeriodicWiener 2) : ContDiff ℝ 2 (U : ℝ → ℝ) :=
  U.contDiff

end PointwiseCalculus

/-! ### Product rules and trigonometric derivative identities -/

section ProductAndTrigRules

/-- Product rule for `deriv1CLM` on `PeriodicWiener 1`. -/
theorem deriv1CLM_mulWeighted (U V : PeriodicWiener 1) :
    deriv1CLM (mulWeighted U V) =
      mulWeighted (inclCLM (Nat.zero_le 1) U) (deriv1CLM V) +
        mulWeighted (deriv1CLM U) (inclCLM (Nat.zero_le 1) V) := by
  refine ext_apply fun z ↦ ?_
  have hU : HasDerivAt (U : ℝ → ℝ) (deriv1CLM U z) z := U.hasDerivAt_deriv1CLM z
  have hV : HasDerivAt (V : ℝ → ℝ) (deriv1CLM V z) z := V.hasDerivAt_deriv1CLM z
  have hUV : HasDerivAt (mulWeighted U V : ℝ → ℝ) (deriv1CLM (mulWeighted U V) z) z :=
    (mulWeighted U V).hasDerivAt_deriv1CLM z
  have hmul : HasDerivAt (fun t ↦ U t * V t) (deriv1CLM U z * V z + U z * deriv1CLM V z) z :=
    hU.mul hV
  have heq : (mulWeighted U V : ℝ → ℝ) = fun t ↦ U t * V t :=
    funext fun t ↦ mulWeighted_apply U V t
  rw [heq] at hUV
  have h := hUV.unique hmul
  simp only [coe_add, mulWeighted_apply, inclCLM_apply]
  linarith

/-- Product rule for `derivToOneCLM` on `PeriodicWiener 2`. -/
theorem derivToOneCLM_mulWeighted (U V : PeriodicWiener 2) :
    derivToOneCLM (mulWeighted U V) =
      mulWeighted (inclCLM (Nat.le_succ 1) U) (derivToOneCLM V) +
        mulWeighted (derivToOneCLM U) (inclCLM (Nat.le_succ 1) V) := by
  refine ext_apply fun z ↦ ?_
  have hU : HasDerivAt (U : ℝ → ℝ) (derivToOneCLM U z) z := U.hasDerivAt_derivToOneCLM z
  have hV : HasDerivAt (V : ℝ → ℝ) (derivToOneCLM V z) z := V.hasDerivAt_derivToOneCLM z
  have hUV : HasDerivAt (mulWeighted U V : ℝ → ℝ) (derivToOneCLM (mulWeighted U V) z) z :=
    (mulWeighted U V).hasDerivAt_derivToOneCLM z
  have hmul : HasDerivAt (fun t ↦ U t * V t)
      (derivToOneCLM U z * V z + U z * derivToOneCLM V z) z :=
    hU.mul hV
  have heq : (mulWeighted U V : ℝ → ℝ) = fun t ↦ U t * V t :=
    funext fun t ↦ mulWeighted_apply U V t
  rw [heq] at hUV
  have h := hUV.unique hmul
  simp only [coe_add, mulWeighted_apply, inclCLM_apply]
  linarith

/-- Second-order product rule `(U * V)'' = U * V'' + 2 U' * V' + U'' * V` in `PeriodicWiener 0`.
-/
theorem deriv2CLM_mulWeighted (U V : PeriodicWiener 2) :
    deriv2CLM (mulWeighted U V) =
      mulWeighted (inclCLM (Nat.zero_le 2) U) (deriv2CLM V) +
        (2 : ℝ) • mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
            (deriv1CLM (inclCLM (Nat.le_succ 1) V)) +
        mulWeighted (deriv2CLM U) (inclCLM (Nat.zero_le 2) V) := by
  rw [deriv2CLM_def, ContinuousLinearMap.comp_apply, derivToOneCLM_mulWeighted, map_add,
    deriv1CLM_mulWeighted, deriv1CLM_mulWeighted]
  refine ext_apply fun z ↦ ?_
  have hW (W : PeriodicWiener 2) :
      deriv1CLM (inclCLM (Nat.le_succ 1) W) z = derivToOneCLM W z := by
    rw [← inclCLM_derivToOneCLM W, inclCLM_apply]
  simp only [coe_add, coe_smul, mulWeighted_apply, inclCLM_apply, hW]
  simp only [ContinuousLinearMap.comp_apply]
  ring

/-- Second derivative of the square `U^2` for `U : PeriodicWiener 2`:
`(U^2)'' = 2 * ((U')^2 + U * U'')`. -/
theorem deriv2CLM_mulSelf (U : PeriodicWiener 2) :
    deriv2CLM (mulWeighted U U) =
      (2 : ℝ) • (mulWeighted (deriv1CLM (inclCLM (Nat.le_succ 1) U))
          (deriv1CLM (inclCLM (Nat.le_succ 1) U)) +
        mulWeighted (inclCLM (Nat.zero_le 2) U) (deriv2CLM U)) := by
  rw [deriv2CLM_mulWeighted]
  refine ext_apply fun z ↦ ?_
  simp only [coe_add, coe_smul, mulWeighted_apply, inclCLM_apply]
  ring

@[simp] theorem derivCLM_constMode (m : ℕ) (a : ℝ) : derivCLM m (constMode (m + 1) a) = 0 := by
  refine ext_coeff fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk]

@[simp] theorem deriv1CLM_constMode (a : ℝ) : deriv1CLM (constMode 1 a) = 0 :=
  derivCLM_constMode 0 a

@[simp] theorem deriv2CLM_constMode (a : ℝ) : deriv2CLM (constMode 2 a) = 0 := by
  rw [deriv2CLM_def, ContinuousLinearMap.comp_apply, derivToOneCLM_def, derivCLM_constMode,
    map_zero]

@[simp] theorem derivCLM_pairMode (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) :
    derivCLM m (pairMode (m + 1) k₀ hk₀ c) = pairMode m k₀ hk₀ ((k₀ : ℂ) * Complex.I * c) := by
  have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
  refine ext_coeff fun k ↦ ?_
  rw [coeff_derivCLM, coeff_pairMode, coeff_pairMode]
  by_cases h1 : k = k₀
  · simp [h1]
  · by_cases h2 : k = -k₀
    · simp only [↓reduceIte, h2, hne, star_mul', RCLike.star_def, Complex.conj_I,
        map_intCast, Int.cast_neg]
      ring
    · simp [h1, h2]

@[simp] theorem deriv1CLM_cosMode (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    deriv1CLM (cosMode 1 k₀ hk₀) = (-(k₀ : ℝ)) • sinMode 0 k₀ hk₀ := by
  refine ext_coeff fun k ↦ ?_
  simp only [coeff_deriv1CLM, coeff_smul, coeff_cosMode, coeff_sinMode,
    Complex.ofReal_neg, Complex.ofReal_intCast]
  split_ifs with h1 h2
  · rw [h1]; ring
  · rw [h2]; push_cast; ring
  · ring

@[simp] theorem deriv1CLM_sinMode (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    deriv1CLM (sinMode 1 k₀ hk₀) = (k₀ : ℝ) • cosMode 0 k₀ hk₀ := by
  refine ext_coeff fun k ↦ ?_
  simp only [coeff_deriv1CLM, coeff_smul, coeff_cosMode, coeff_sinMode, Complex.ofReal_intCast]
  split_ifs with h1 h2
  · rw [h1]
    calc
      (k₀ : ℂ) * Complex.I * -(Complex.I / 2)
          = -((k₀ : ℂ) * (Complex.I ^ 2) / 2) := by ring
      _ = (k₀ : ℂ) * (1 / 2) := by rw [Complex.I_sq]; ring
  · rw [h2]
    calc
      ((-k₀ : ℤ) : ℂ) * Complex.I * (Complex.I / 2)
          = -((k₀ : ℂ) * (Complex.I ^ 2) / 2) := by push_cast; ring
      _ = (k₀ : ℂ) * (1 / 2) := by rw [Complex.I_sq]; ring
  · ring

@[simp] theorem deriv2CLM_cosMode (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    deriv2CLM (cosMode 2 k₀ hk₀) = (-((k₀ : ℝ) ^ 2)) • cosMode 0 k₀ hk₀ := by
  refine ext_coeff fun k ↦ ?_
  simp only [coeff_deriv2CLM, coeff_smul, coeff_cosMode, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]; push_cast; ring
  · ring

@[simp] theorem deriv2CLM_sinMode (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    deriv2CLM (sinMode 2 k₀ hk₀) = (-((k₀ : ℝ) ^ 2)) • sinMode 0 k₀ hk₀ := by
  refine ext_coeff fun k ↦ ?_
  simp only [coeff_deriv2CLM, coeff_smul, coeff_sinMode, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]; push_cast; ring
  · ring

@[simp] theorem deriv2CLM_pairMode (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) :
    deriv2CLM (pairMode 2 k₀ hk₀ c) = (-((k₀ : ℝ) ^ 2)) • pairMode 0 k₀ hk₀ c := by
  refine ext_coeff fun k ↦ ?_
  simp only [coeff_deriv2CLM, coeff_smul, coeff_pairMode, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]; push_cast; ring
  · ring

end ProductAndTrigRules

/-! ### Smoothness and Fréchet derivatives of quadratic Wiener operators -/

section SmoothQuadratic

private def quadBilin {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : PeriodicWiener m →L[ℝ] E) : PeriodicWiener m →L[ℝ] PeriodicWiener m →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ (PeriodicWiener m) (PeriodicWiener m) E L).comp (mulBilin m)

private theorem quadBilin_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : PeriodicWiener m →L[ℝ] E) (X Y : PeriodicWiener m) :
    quadBilin L X Y = L (mulWeighted X Y) := by
  rw [quadBilin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, mulBilin_apply]

/-- A quadratic operator `U ↦ L (mulWeighted U U)` composed with any continuous linear map `L` on
`PeriodicWiener m` is `C^∞`. -/
theorem contDiff_clm_mulSelf {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : PeriodicWiener m →L[ℝ] E) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun U : PeriodicWiener m ↦ L (mulWeighted U U)) := by
  have hfun : (fun U : PeriodicWiener m ↦ L (mulWeighted U U)) =
      fun U ↦ L (mulBilin m U U) := funext fun U ↦ by rw [mulBilin_apply]
  rw [hfun]
  exact (L.contDiff.of_le le_top).comp (ContinuousLinearMap.contDiff_apply_self (mulBilin m))

/-- First Fréchet derivative of `U ↦ L (mulWeighted U U)` at `U` applied to `V`:
`2 • L (mulWeighted U V)`. -/
@[simp] theorem fderiv_clm_mulSelf_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : PeriodicWiener m →L[ℝ] E) (U V : PeriodicWiener m) :
    fderiv ℝ (fun W : PeriodicWiener m ↦ L (mulWeighted W W)) U V =
      (2 : ℝ) • L (mulWeighted U V) := by
  have hsymm (X Y : PeriodicWiener m) : (quadBilin L).flip X Y = quadBilin L X Y := by
    rw [ContinuousLinearMap.flip_apply, quadBilin_apply, quadBilin_apply]
    congr 1
    exact ext_apply fun z ↦ by simp [mulWeighted_apply, mul_comm]
  have hfun : (fun W : PeriodicWiener m ↦ L (mulWeighted W W)) = fun W ↦ quadBilin L W W :=
    funext fun W ↦ (quadBilin_apply L W W).symm
  rw [hfun, ContinuousLinearMap.fderiv_apply_self (quadBilin L) U, add_apply,
    hsymm, quadBilin_apply, two_smul]

/-- Second Fréchet derivative of `U ↦ L (mulWeighted U U)` at `U` applied to `(V, W)`:
`2 • L (mulWeighted V W)`. -/
@[simp] theorem fderiv_fderiv_clm_mulSelf_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : PeriodicWiener m →L[ℝ] E) (U V W : PeriodicWiener m) :
    fderiv ℝ (fderiv ℝ (fun X : PeriodicWiener m ↦ L (mulWeighted X X))) U V W =
      (2 : ℝ) • L (mulWeighted V W) := by
  have hfun : (fun X : PeriodicWiener m ↦ L (mulWeighted X X)) = fun X ↦ quadBilin L X X :=
    funext fun X ↦ (quadBilin_apply L X X).symm
  have hmul : mulWeighted W V = mulWeighted V W :=
    ext_apply fun z ↦ by simp [mulWeighted_apply, mul_comm]
  rw [hfun, ContinuousLinearMap.fderiv_fderiv_apply_self (quadBilin L) U,
    add_apply, add_apply, ContinuousLinearMap.flip_apply, quadBilin_apply, quadBilin_apply,
    hmul, two_smul]

end SmoothQuadratic

end Papers.arxiv_2401_14108.PeriodicWiener
