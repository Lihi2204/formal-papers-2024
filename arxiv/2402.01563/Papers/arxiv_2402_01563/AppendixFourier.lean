module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix Two-Dimensional Fourier Coefficient Summability

This module formalizes the two-dimensional Fourier coefficient summability criterion from
Section 8.2 (Lemma 7) of Sergiy Shklyar, *First-order planar autoregressive model*
(`arXiv:2402.01563v1`).

## Main declarations

* `summable_norm_biperiodic_fourierCoeff`: absolute summability over `ℤ × ℤ` of the
  two-dimensional Fourier coefficients on `[0, 1]²` of a `1`-biperiodic function `ℝ → ℝ → ℂ`
  with continuous first partial derivatives and continuous mixed partial derivative.
* `summable_norm_biperiodic_fourierCoeff_symm`: centered `[-1/2, 1/2]²` form of
  `summable_norm_biperiodic_fourierCoeff`.
* `summable_norm_biperiodic_fourierCoeff_real`: real-valued specialization of
  `summable_norm_biperiodic_fourierCoeff`.
* `summable_norm_biperiodic_fourierCoeff_symm_real`: real-valued specialization of
  `summable_norm_biperiodic_fourierCoeff_symm`.
* `summable_norm_biperiodic_fourierCoeff_of_contDiff`: specialization of
  `summable_norm_biperiodic_fourierCoeff` to `1`-biperiodic `C²` functions.
* `summable_norm_biperiodic_fourierCoeff_symm_of_contDiff`: specialization of
  `summable_norm_biperiodic_fourierCoeff_symm` to `1`-biperiodic `C²` functions.

## Source correspondence

* Section 8.2, Lemma 7:
  `summable_norm_biperiodic_fourierCoeff`,
  `summable_norm_biperiodic_fourierCoeff_symm`,
  `summable_norm_biperiodic_fourierCoeff_real`,
  `summable_norm_biperiodic_fourierCoeff_symm_real`,
  `summable_norm_biperiodic_fourierCoeff_of_contDiff`,
  `summable_norm_biperiodic_fourierCoeff_symm_of_contDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open MeasureTheory
open scoped ComplexConjugate

/-! ### Common exponential helpers on `[0, 1]` and `[-1/2, 1/2]` -/

private lemma cexp_two_pi_I_int_periodic (n : ℤ) :
    Function.Periodic (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * x)) 1 := by
  intro x; dsimp only
  have hsplit : (2 * Real.pi * Complex.I * n * (((x + 1 : ℝ) : ℂ))) =
      2 * Real.pi * Complex.I * n * (x : ℂ) + n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cexp_two_pi_I_int_one (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * ((1 : ℝ) : ℂ)) = 1 := by
  have h := cexp_two_pi_I_int_periodic n 0
  dsimp only at h; rw [zero_add] at h; simpa using h

private lemma cexp_two_pi_I_int_half_eq (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) := by
  have h := cexp_two_pi_I_int_periodic n (-1 / 2)
  dsimp only at h
  have hnum : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rwa [hnum] at h

private lemma norm_cexp_two_pi_I_mul_real (c : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (c : ℂ)) = ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * c)

private lemma hasDerivAt_cexp_two_pi_I_int (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t))
      (2 * Real.pi * Complex.I * n * Complex.exp (2 * Real.pi * Complex.I * n * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * n : ℂ) * t)
      (2 * Real.pi * Complex.I * n) x := by
    simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp).const_mul
      (2 * Real.pi * Complex.I * n : ℂ)
  simpa [mul_comm] using hlin.cexp

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma integral_cexp_unit (n : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * n * x) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 :=
      mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t) /
            (2 * Real.pi * Complex.I * n))
          (Complex.exp (2 * Real.pi * Complex.I * n * x)) x := fun x _ ↦ by
      simpa [mul_div_cancel_left₀ _ hc] using
        (hasDerivAt_cexp_two_pi_I_int n x).div_const (2 * Real.pi * Complex.I * n)
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t)) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * n * t))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, cexp_two_pi_I_int_one]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_cexp_symm (n : ℤ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * n * x) =
      if n = 0 then 1 else 0 := by
  have hshift := (cexp_two_pi_I_int_periodic n).intervalIntegral_add_eq (-1 / 2) 0
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) + 1 = 1 := by norm_num
  rw [h1, h2] at hshift
  rw [hshift, integral_cexp_unit]


/-! ### Section 8.2: Lemma 7 (2D Fourier coefficient summability) -/

private noncomputable def fourierMode2D (p : ℤ × ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y))

private noncomputable def fourierCoeff2D (g : ℝ → ℝ → ℂ) (p : ℤ × ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fourierMode2D p x y * g x y

private lemma fourierMode2D_split (p : ℤ × ℤ) (x y : ℝ) :
    fourierMode2D p x y =
      Complex.exp (2 * Real.pi * Complex.I * p.1 * x) *
        Complex.exp (2 * Real.pi * Complex.I * p.2 * y) := by
  dsimp [fourierMode2D]; rw [← Complex.exp_add]; congr 1; ring

private lemma fourierMode2D_conj (p : ℤ × ℤ) (x y : ℝ) :
    conj (fourierMode2D p x y) = fourierMode2D (-p) x y := by
  rcases p with ⟨k, l⟩; dsimp [fourierMode2D]; rw [← Complex.exp_conj]; congr 1
  simp only [Int.cast_neg, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_ofNat]
  ring

private lemma fourierMode2D_mul (p q : ℤ × ℤ) (x y : ℝ) :
    fourierMode2D p x y * fourierMode2D q x y = fourierMode2D (p + q) x y := by
  rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
  dsimp [fourierMode2D]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma continuous_fourierMode2D_uncurry (p : ℤ × ℤ) :
    Continuous (Function.uncurry (fourierMode2D p)) := by
  change Continuous (fun q : ℝ × ℝ ↦
    Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * q.1 + (p.2 : ℂ) * q.2)))
  fun_prop

private lemma integral_fourierMode2D (p : ℤ × ℤ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fourierMode2D p x y =
      if p = (0, 0) then 1 else 0 := by
  simp_rw [fourierMode2D_split, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, integral_cexp_unit]
  rcases p with ⟨k, l⟩
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl]

private lemma doubleIntegral_add {F G : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F x y + G x y)) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y) +
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G x y := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (F x y + G x y)) =
      (∫ y in (0 : ℝ)..1, F x y) + ∫ y in (0 : ℝ)..1, G x y := fun x ↦
    intervalIntegral.integral_add
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  simp_rw [hinner]
  have houtF : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, F x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have houtG : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, G x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 1
  exact intervalIntegral.integral_add (houtF.intervalIntegrable 0 1) (houtG.intervalIntegrable 0 1)

private lemma doubleIntegral_finsetSum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℂ}
    (hF : ∀ i ∈ s, Continuous (Function.uncurry (F i))) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∑ i ∈ s, F i x y) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cont : Continuous (Function.uncurry (F a)) := hF a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (Function.uncurry fun x y ↦ ∑ i ∈ s, F i x y) := by
      change Continuous (fun q : ℝ × ℝ ↦ ∑ i ∈ s, Function.uncurry (F i) q)
      exact continuous_finsetSum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [doubleIntegral_add ha_cont hs_cont,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private lemma doubleIntegral_re {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F x y).re) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y).re := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (F x y).re) =
      (∫ y in (0 : ℝ)..1, F x y).re := fun x ↦ by
    have hc : Continuous (fun y : ℝ ↦ F x y) := hF.comp (continuous_const.prodMk continuous_id)
    exact Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  simp_rw [hinner]
  have hout : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, F x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  exact Complex.reCLM.intervalIntegral_comp_comm (hout.intervalIntegrable (μ := volume) 0 1)

private lemma swap_unit_integrals {F : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x y :=
  intervalIntegral_intervalIntegral_swap
    ((hF.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma ibp_cexp_unit {g g' : ℝ → ℂ} {k : ℤ} (hk : k ≠ 0)
    (hper : g 1 = g 0) (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * x) * g x =
      (Complex.I / (2 * Real.pi * k)) *
        ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * x) * g' x := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  let P : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * k * x) * g x
  let c : ℂ := 2 * Real.pi * Complex.I * k
  have hc : c ≠ 0 := mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hk)
  have hP_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P
      (c * (Complex.exp (2 * Real.pi * Complex.I * k * x) * g x) +
        Complex.exp (2 * Real.pi * Complex.I * k * x) * g' x) x := fun x _ ↦ by
    refine ((hasDerivAt_cexp_two_pi_I_int k x).mul (hderiv x)).congr_deriv ?_
    dsimp [c]; ring
  have hint₁ : IntervalIntegrable
      (fun x : ℝ ↦ c * (Complex.exp (2 * Real.pi * Complex.I * k * x) * g x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ ↦
      c * (Complex.exp (2 * Real.pi * Complex.I * k * x) * g x))).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * x) * g' x) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * k * x) * g' x)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint₁.add hint₂)
  have hP10 : P 1 - P 0 = 0 := by
    dsimp [P]
    have h1 := cexp_two_pi_I_int_one k
    rw [Complex.ofReal_one] at h1
    rw [h1, hper]; simp
  rw [hP10, intervalIntegral.integral_add hint₁ hint₂,
    intervalIntegral.integral_const_mul] at hftc
  have hsolve : ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * x) * g x =
      (-c⁻¹) * ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * x) * g' x := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc, neg_one_mul]
    linear_combination hftc
  rw [hsolve]; congr 1; dsimp [c]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  field_simp [hpi, hkC, Complex.I_ne_zero]; simp [Complex.I_sq]

private lemma bessel_finset_fourierCoeff2D {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) (s : Finset (ℤ × ℤ)) :
    ∑ p ∈ s, ‖fourierCoeff2D g p‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖g x y‖ ^ 2 := by
  classical
  let S : ℝ → ℝ → ℂ := fun x y ↦ ∑ p ∈ s, fourierCoeff2D g p * conj (fourierMode2D p x y)
  have hS_cont : Continuous (Function.uncurry S) := by
    change Continuous (fun q : ℝ × ℝ ↦
      ∑ p ∈ s, fourierCoeff2D g p * conj (Function.uncurry (fourierMode2D p) q))
    exact continuous_finsetSum s fun p _ ↦
      continuous_const.mul (Complex.continuous_conj.comp (continuous_fourierMode2D_uncurry p))
  have h_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖g x y - S x y‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have h_cross : ∀ p : ℤ × ℤ,
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        g x y * conj (fourierCoeff2D g p * conj (fourierMode2D p x y))) =
        ((‖fourierCoeff2D g p‖ ^ 2 : ℝ) : ℂ) := fun p ↦ by
    have hrew : ∀ x y : ℝ,
        g x y * conj (fourierCoeff2D g p * conj (fourierMode2D p x y)) =
          conj (fourierCoeff2D g p) * (fourierMode2D p x y * g x y) := fun x y ↦ by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    change conj (fourierCoeff2D g p) * fourierCoeff2D g p = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_orth : ∀ p q : ℤ × ℤ,
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (fourierCoeff2D g p * conj (fourierMode2D p x y)) *
          conj (fourierCoeff2D g q * conj (fourierMode2D q x y))) =
        if p = q then ((‖fourierCoeff2D g p‖ ^ 2 : ℝ) : ℂ) else 0 := fun p q ↦ by
    have hrew : ∀ x y : ℝ,
        (fourierCoeff2D g p * conj (fourierMode2D p x y)) *
          conj (fourierCoeff2D g q * conj (fourierMode2D q x y)) =
          (fourierCoeff2D g p * conj (fourierCoeff2D g q)) *
            fourierMode2D (q + (-p)) x y := fun x y ↦ by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, fourierMode2D_conj]
      calc (fourierCoeff2D g p * fourierMode2D (-p) x y) *
            (conj (fourierCoeff2D g q) * fourierMode2D q x y)
          = (fourierCoeff2D g p * conj (fourierCoeff2D g q)) *
              (fourierMode2D q x y * fourierMode2D (-p) x y) := by ring
        _ = (fourierCoeff2D g p * conj (fourierCoeff2D g q)) *
              fourierMode2D (q + (-p)) x y := by rw [fourierMode2D_mul]
    simp_rw [hrew, intervalIntegral.integral_const_mul, integral_fourierMode2D]
    have hpq : (q + (-p) = (0, 0)) ↔ p = q := by
      rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
      simp only [Prod.mk_add_mk, Prod.neg_mk, Prod.mk.injEq]; omega
    rw [if_congr hpq rfl rfl]
    split_ifs with h
    · subst h; rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp
  have hI_gS : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g x y * conj (S x y)).re) =
      ∑ p ∈ s, ‖fourierCoeff2D g p‖ ^ 2 := by
    have hcont : Continuous (Function.uncurry fun x y ↦ g x y * conj (S x y)) :=
      Continuous.mul hg (Complex.continuous_conj.comp hS_cont)
    rw [doubleIntegral_re hcont]
    have hpt : ∀ x y : ℝ, g x y * conj (S x y) =
        ∑ p ∈ s, g x y * conj (fourierCoeff2D g p * conj (fourierMode2D p x y)) := fun x y ↦ by
      simp [S, map_sum, Finset.mul_sum]
    simp_rw [hpt]
    rw [doubleIntegral_finsetSum s]
    · simp_rw [h_cross]; rw [← Complex.ofReal_sum, Complex.ofReal_re]
    · intro p _
      exact Continuous.mul hg (Complex.continuous_conj.comp
        (continuous_const.mul (Complex.continuous_conj.comp (continuous_fourierMode2D_uncurry p))))
  have hI_SS : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (S x y * conj (S x y)).re) =
      ∑ p ∈ s, ‖fourierCoeff2D g p‖ ^ 2 := by
    have hcont : Continuous (Function.uncurry fun x y ↦ S x y * conj (S x y)) :=
      Continuous.mul hS_cont (Complex.continuous_conj.comp hS_cont)
    rw [doubleIntegral_re hcont]
    let T : (ℤ × ℤ) → (ℤ × ℤ) → ℝ → ℝ → ℂ := fun p q x y ↦
      (fourierCoeff2D g p * conj (fourierMode2D p x y)) *
        conj (fourierCoeff2D g q * conj (fourierMode2D q x y))
    have hT_cont : ∀ p q, Continuous (Function.uncurry (T p q)) := fun p q ↦
      Continuous.mul
        (continuous_const.mul (Complex.continuous_conj.comp (continuous_fourierMode2D_uncurry p)))
        (Complex.continuous_conj.comp (continuous_const.mul
          (Complex.continuous_conj.comp (continuous_fourierMode2D_uncurry q))))
    have hpt : ∀ x y : ℝ, S x y * conj (S x y) = ∑ p ∈ s, ∑ q ∈ s, T p q x y := fun x y ↦ by
      dsimp only [S, T]; rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [doubleIntegral_finsetSum s]
    · have hout : ∀ p ∈ s, (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∑ q ∈ s, T p q x y) =
          ((‖fourierCoeff2D g p‖ ^ 2 : ℝ) : ℂ) := fun p hp ↦ by
        rw [doubleIntegral_finsetSum s (fun q _ ↦ hT_cont p q)]
        simp_rw [T, h_orth]
        simp [hp]
      rw [Finset.sum_congr rfl hout, ← Complex.ofReal_sum, Complex.ofReal_re]
    · intro p _
      change Continuous (fun r : ℝ × ℝ ↦ ∑ q ∈ s, Function.uncurry (T p q) r)
      exact continuous_finsetSum s fun q _ ↦ hT_cont p q
  have h_re_pt : ∀ x y : ℝ,
      ((‖g x y - S x y‖ ^ 2 : ℝ) : ℂ) =
        (((‖g x y‖ ^ 2 : ℝ) : ℂ) +
          ((-2 * (g x y * conj (S x y)).re : ℝ) : ℂ)) +
          (((S x y * conj (S x y)).re : ℝ) : ℂ) := fun x y ↦ by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    have h1 : (‖g x y - S x y‖ : ℝ) ^ 2 = ((g x y - S x y) * conj (g x y - S x y)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : (‖g x y‖ : ℝ) ^ 2 = (g x y * conj (g x y)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h3 : (S x y * conj (g x y)).re = (g x y * conj (S x y)).re := by
      have hc : S x y * conj (g x y) = conj (g x y * conj (S x y)) := by simp [mul_comm]
      rw [hc, Complex.conj_re]
    rw [h1, h2]
    have hexp : (g x y - S x y) * conj (g x y - S x y) =
        g x y * conj (g x y) - g x y * conj (S x y) - S x y * conj (g x y) +
          S x y * conj (S x y) := by rw [map_sub]; ring
    rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, h3]; ring
  have hc_lhs : Continuous (Function.uncurry fun x y ↦ ((‖g x y - S x y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp (Continuous.sub hg hS_cont)).pow 2)
  have hc1 : Continuous (Function.uncurry fun x y ↦ ((‖g x y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp hg).pow 2)
  have hc2 : Continuous (Function.uncurry fun x y ↦ ((-2 * (g x y * conj (S x y)).re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (Complex.continuous_re.comp (Continuous.mul hg (Complex.continuous_conj.comp hS_cont))))
  have hc12 : Continuous (Function.uncurry fun x y ↦
      (((‖g x y‖ ^ 2 : ℝ) : ℂ) + ((-2 * (g x y * conj (S x y)).re : ℝ) : ℂ))) :=
    Continuous.add hc1 hc2
  have hc3 : Continuous (Function.uncurry fun x y ↦ (((S x y * conj (S x y)).re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (Continuous.mul hS_cont (Complex.continuous_conj.comp hS_cont)))
  have hdecomp :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖g x y - S x y‖ ^ 2) =
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖g x y‖ ^ 2) -
          2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g x y * conj (S x y)).re) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (S x y * conj (S x y)).re) := by
    have hC_int : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((‖g x y - S x y‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((‖g x y‖ ^ 2 : ℝ) : ℂ)) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((-2 * (g x y * conj (S x y)).re : ℝ) : ℂ))) +
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (((S x y * conj (S x y)).re : ℝ) : ℂ)) := by
      simp_rw [h_re_pt]
      rw [doubleIntegral_add hc12 hc3, doubleIntegral_add hc1 hc2]
    have hC := congrArg Complex.re hC_int
    rw [← doubleIntegral_re hc_lhs, Complex.add_re, Complex.add_re,
      ← doubleIntegral_re hc1, ← doubleIntegral_re hc2, ← doubleIntegral_re hc3] at hC
    simp only [Complex.ofReal_re] at hC
    have hmul : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, -2 * (g x y * conj (S x y)).re) =
        -2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g x y * conj (S x y)).re := by
      simp_rw [intervalIntegral.integral_const_mul]
    linarith
  rw [hdecomp, hI_gS, hI_SS] at h_nonneg
  linarith

private lemma summable_sq_fourierCoeff2D {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) :
    Summable (fun p : ℤ × ℤ ↦ ‖fourierCoeff2D g p‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (bessel_finset_fourierCoeff2D hg)

private lemma fourierCoeff2D_ibp_fst {f fx : ℝ → ℝ → ℂ} {k l : ℤ} (hk : k ≠ 0)
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y)
    (hf : Continuous (Function.uncurry f))
    (hfx_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ f u y) (fx x y) x)
    (hfx : Continuous (Function.uncurry fx)) :
    fourierCoeff2D f (k, l) = (Complex.I / (2 * Real.pi * k)) * fourierCoeff2D fx (k, l) := by
  dsimp [fourierCoeff2D]
  have hm1 : Continuous (Function.uncurry fun x y ↦ fourierMode2D (k, l) x y * f x y) :=
    Continuous.mul (continuous_fourierMode2D_uncurry (k, l)) hf
  have hm2 : Continuous (Function.uncurry fun x y ↦ fourierMode2D (k, l) x y * fx x y) :=
    Continuous.mul (continuous_fourierMode2D_uncurry (k, l)) hfx
  rw [swap_unit_integrals hm1, swap_unit_integrals hm2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hsplit₁ : ∀ x : ℝ, fourierMode2D (k, l) x y * f x y =
      Complex.exp (2 * Real.pi * Complex.I * l * y) *
        (Complex.exp (2 * Real.pi * Complex.I * k * x) * f x y) := fun x ↦ by
    rw [fourierMode2D_split]; ring
  have hsplit₂ : ∀ x : ℝ, fourierMode2D (k, l) x y * fx x y =
      Complex.exp (2 * Real.pi * Complex.I * l * y) *
        (Complex.exp (2 * Real.pi * Complex.I * k * x) * fx x y) := fun x ↦ by
    rw [fourierMode2D_split]; ring
  simp_rw [hsplit₁, hsplit₂, intervalIntegral.integral_const_mul]
  have hf10 : f 1 y = f 0 y := by simpa using hper₁ 0 y
  have hfx_cont : Continuous (fun x : ℝ ↦ fx x y) :=
    hfx.comp (continuous_id.prodMk continuous_const)
  rw [ibp_cexp_unit hk hf10 (fun x ↦ hfx_deriv x y) hfx_cont]; ring

private lemma fourierCoeff2D_ibp_snd {f fy : ℝ → ℝ → ℂ} {k l : ℤ} (hl : l ≠ 0)
    (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hfy_deriv : ∀ x y : ℝ, HasDerivAt (fun v ↦ f x v) (fy x y) y)
    (hfy : Continuous (Function.uncurry fy)) :
    fourierCoeff2D f (k, l) = (Complex.I / (2 * Real.pi * l)) * fourierCoeff2D fy (k, l) := by
  dsimp [fourierCoeff2D]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsplit₁ : ∀ y : ℝ, fourierMode2D (k, l) x y * f x y =
      Complex.exp (2 * Real.pi * Complex.I * k * x) *
        (Complex.exp (2 * Real.pi * Complex.I * l * y) * f x y) := fun y ↦ by
    rw [fourierMode2D_split]; ring
  have hsplit₂ : ∀ y : ℝ, fourierMode2D (k, l) x y * fy x y =
      Complex.exp (2 * Real.pi * Complex.I * k * x) *
        (Complex.exp (2 * Real.pi * Complex.I * l * y) * fy x y) := fun y ↦ by
    rw [fourierMode2D_split]; ring
  simp_rw [hsplit₁, hsplit₂, intervalIntegral.integral_const_mul]
  have hf10 : f x 1 = f x 0 := by simpa using hper₂ x 0
  have hfy_cont : Continuous (fun y : ℝ ↦ fy x y) :=
    hfy.comp (continuous_const.prodMk continuous_id)
  rw [ibp_cexp_unit hl hf10 (fun y ↦ hfy_deriv x y) hfy_cont]; ring

private lemma norm_I_div_two_pi_int_le {k : ℤ} (hk : k ≠ 0) :
    ‖(Complex.I / (2 * Real.pi * k) : ℂ)‖ ≤ |(k : ℝ)|⁻¹ := by
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have h2pi_ge_one : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hnorm_den : ‖(2 * Real.pi * k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
    have hcast : (2 * Real.pi * k : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
  rw [norm_div, Complex.norm_I, hnorm_den, one_div]
  exact inv_anti₀ hk_pos (le_mul_of_one_le_left hk_pos.le h2pi_ge_one)

private lemma summable_int_sq_inv : Summable (fun k : ℤ ↦ ((k : ℝ) ^ 2)⁻¹) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simp [Real.summable_nat_pow_inv]
  · simp [Real.summable_nat_pow_inv]

private lemma biperiodic_fourierCoeff_symm_eq_unit {f : ℝ → ℝ → ℂ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y)
    (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (p : ℤ × ℤ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * f x y) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * f x y := by
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) + 1 = 1 := by norm_num
  have hmode_per₁ : ∀ x y : ℝ, fourierMode2D p (x + 1) y = fourierMode2D p x y := fun x y ↦ by
    have hx := cexp_two_pi_I_int_periodic p.1 x
    dsimp only at hx
    rw [fourierMode2D_split, fourierMode2D_split, hx]
  have hmode_per₂ : ∀ x y : ℝ, fourierMode2D p x (y + 1) = fourierMode2D p x y := fun x y ↦ by
    have hy := cexp_two_pi_I_int_periodic p.2 y
    dsimp only at hy
    rw [fourierMode2D_split, fourierMode2D_split, hy]
  change (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
      fourierMode2D p x y * f x y) =
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fourierMode2D p x y * f x y
  have hinner : ∀ x : ℝ,
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), fourierMode2D p x y * f x y) =
        ∫ y in (0 : ℝ)..1, fourierMode2D p x y * f x y := fun x ↦ by
    have hpery : Function.Periodic (fun y : ℝ ↦ fourierMode2D p x y * f x y) 1 := fun y ↦ by
      dsimp only; rw [hmode_per₂, hper₂]
    have hs := hpery.intervalIntegral_add_eq (-1 / 2) 0
    rwa [h1, h2] at hs
  simp_rw [hinner]
  have hperx : Function.Periodic
      (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, fourierMode2D p x y * f x y) 1 := fun x ↦ by
    dsimp only
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [hmode_per₁, hper₁]
  have hs := hperx.intervalIntegral_add_eq (-1 / 2) 0
  rwa [h1, h2] at hs

/-- If `f : ℝ → ℝ → ℂ` is `1`-biperiodic and `f`, its first partial derivatives `fx` and `fy`,
and its mixed partial derivative `fxy` are continuous on `ℝ × ℝ`, then the norms of the
two-dimensional Fourier coefficients of `f` over `[0, 1]²` are summable over `ℤ × ℤ`. -/
theorem summable_norm_biperiodic_fourierCoeff {f fx fy fxy : ℝ → ℝ → ℂ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y) (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hf : Continuous (Function.uncurry f))
    (hfx_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ f u y) (fx x y) x)
    (hfx : Continuous (Function.uncurry fx))
    (hfy_deriv : ∀ x y : ℝ, HasDerivAt (fun v ↦ f x v) (fy x y) y)
    (hfy : Continuous (Function.uncurry fy))
    (hfxy_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ fy u y) (fxy x y) x)
    (hfxy : Continuous (Function.uncurry fxy)) :
    Summable (fun p : ℤ × ℤ ↦ ‖∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * f x y‖) := by
  have hfy_per₁ : ∀ x y : ℝ, fy (x + 1) y = fy x y := fun x y ↦ by
    have h1 : HasDerivAt (fun v ↦ f (x + 1) v) (fy (x + 1) y) y := hfy_deriv (x + 1) y
    rw [show (fun v ↦ f (x + 1) v) = (fun v ↦ f x v) from funext (hper₁ x)] at h1
    exact h1.unique (hfy_deriv x y)
  have hsum_zero : Summable (fun p : ℤ × ℤ ↦
      if p = (0, 0) then ‖fourierCoeff2D f (0, 0)‖ else 0) :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦ by simp [Finset.mem_singleton.not.mp hp]
  have hsum_axis₁ : Summable (fun p : ℤ × ℤ ↦ if p.2 = 0 then ((p.1 : ℝ) ^ 2)⁻¹ else 0) := by
    refine ((show Function.Injective (fun k : ℤ ↦ ((k, (0 : ℤ)) : ℤ × ℤ)) from
      fun _ _ h ↦ (Prod.mk.inj h).1).summable_iff ?_).mp (summable_int_sq_inv.congr fun _ ↦ by simp)
    exact fun p hp ↦ by simp [show p.2 ≠ 0 from fun h0 ↦ hp ⟨p.1, Prod.ext rfl h0.symm⟩]
  have hsum_axis₂ : Summable (fun p : ℤ × ℤ ↦ if p.1 = 0 then ((p.2 : ℝ) ^ 2)⁻¹ else 0) := by
    refine ((show Function.Injective (fun l : ℤ ↦ (((0 : ℤ), l) : ℤ × ℤ)) from
      fun _ _ h ↦ (Prod.mk.inj h).2).summable_iff ?_).mp (summable_int_sq_inv.congr fun _ ↦ by simp)
    exact fun p hp ↦ by simp [show p.1 ≠ 0 from fun h0 ↦ hp ⟨p.2, Prod.ext h0.symm rfl⟩]
  have hsum_prod : Summable (fun p : ℤ × ℤ ↦ ((p.1 : ℝ) ^ 2)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹) :=
    summable_int_sq_inv.mul_of_nonneg summable_int_sq_inv
      (fun _ ↦ inv_nonneg.mpr (sq_nonneg _)) (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
  have hsum_majorant := ((((((hsum_zero.add hsum_axis₁).add hsum_axis₂).add hsum_prod).add
    (summable_sq_fourierCoeff2D hfx)).add (summable_sq_fourierCoeff2D hfy)).add
    (summable_sq_fourierCoeff2D hfxy))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, l⟩ ↦ ?_) hsum_majorant
  change ‖fourierCoeff2D f (k, l)‖ ≤
    (if ((k, l) : ℤ × ℤ) = (0, 0) then ‖fourierCoeff2D f (0, 0)‖ else 0) +
      (if l = 0 then ((k : ℝ) ^ 2)⁻¹ else 0) + (if k = 0 then ((l : ℝ) ^ 2)⁻¹ else 0) +
      ((k : ℝ) ^ 2)⁻¹ * ((l : ℝ) ^ 2)⁻¹ + ‖fourierCoeff2D fx (k, l)‖ ^ 2 +
      ‖fourierCoeff2D fy (k, l)‖ ^ 2 + ‖fourierCoeff2D fxy (k, l)‖ ^ 2
  have hn1 : 0 ≤ (if ((k, l) : ℤ × ℤ) = (0, 0) then ‖fourierCoeff2D f (0, 0)‖ else 0) := by
    split_ifs <;> positivity
  have hn2 : 0 ≤ (if l = 0 then ((k : ℝ) ^ 2)⁻¹ else 0) := by split_ifs <;> positivity
  have hn3 : 0 ≤ (if k = 0 then ((l : ℝ) ^ 2)⁻¹ else 0) := by split_ifs <;> positivity
  have hn4 : 0 ≤ ((k : ℝ) ^ 2)⁻¹ * ((l : ℝ) ^ 2)⁻¹ := by positivity
  have hn5 : 0 ≤ ‖fourierCoeff2D fx (k, l)‖ ^ 2 := sq_nonneg _
  have hn6 : 0 ≤ ‖fourierCoeff2D fy (k, l)‖ ^ 2 := sq_nonneg _
  have hn7 : 0 ≤ ‖fourierCoeff2D fxy (k, l)‖ ^ 2 := sq_nonneg _
  by_cases hk : k = 0 <;> by_cases hl : l = 0
  · subst hk hl; simp only [↓reduceIte]; linarith
  · subst hk
    rw [fourierCoeff2D_ibp_snd hl hper₂ hfy_deriv hfy, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right (norm_I_div_two_pi_int_le hl)
      (norm_nonneg (fourierCoeff2D fy (0, l)))
    have hsq := sq_nonneg (|(l : ℝ)|⁻¹ - ‖fourierCoeff2D fy (0, l)‖)
    have habs : (|(l : ℝ)|⁻¹) ^ 2 = ((l : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
    simp only [↓reduceIte] at hn3 ⊢; nlinarith
  · subst hl
    rw [fourierCoeff2D_ibp_fst hk hper₁ hf hfx_deriv hfx, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right (norm_I_div_two_pi_int_le hk)
      (norm_nonneg (fourierCoeff2D fx (k, 0)))
    have hsq := sq_nonneg (|(k : ℝ)|⁻¹ - ‖fourierCoeff2D fx (k, 0)‖)
    have habs : (|(k : ℝ)|⁻¹) ^ 2 = ((k : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
    simp only [↓reduceIte] at hn2 ⊢; nlinarith
  · rw [fourierCoeff2D_ibp_snd hl hper₂ hfy_deriv hfy,
      fourierCoeff2D_ibp_fst hk hfy_per₁ hfy hfxy_deriv hfxy, norm_mul, norm_mul, ← mul_assoc]
    have hprod : ‖(Complex.I / (2 * Real.pi * l) : ℂ)‖ *
        ‖(Complex.I / (2 * Real.pi * k) : ℂ)‖ ≤ |(k : ℝ)|⁻¹ * |(l : ℝ)|⁻¹ := by
      rw [mul_comm |(k : ℝ)|⁻¹]
      exact mul_le_mul (norm_I_div_two_pi_int_le hl) (norm_I_div_two_pi_int_le hk)
        (norm_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hprod (norm_nonneg (fourierCoeff2D fxy (k, l)))
    have hsq := sq_nonneg (|(k : ℝ)|⁻¹ * |(l : ℝ)|⁻¹ - ‖fourierCoeff2D fxy (k, l)‖)
    have habs : (|(k : ℝ)|⁻¹ * |(l : ℝ)|⁻¹) ^ 2 = ((k : ℝ) ^ 2)⁻¹ * ((l : ℝ) ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow, inv_pow, sq_abs, sq_abs]
    nlinarith

/-- Centered `[-1/2, 1/2]²` form of `summable_norm_biperiodic_fourierCoeff`: for a `1`-biperiodic
function `f : ℝ → ℝ → ℂ` with continuous partial derivatives `fx`, `fy` and continuous mixed
partial derivative `fxy` on `ℝ × ℝ`, the norms of its Fourier coefficients over `[-1/2, 1/2]²`
are summable over `ℤ × ℤ`. -/
theorem summable_norm_biperiodic_fourierCoeff_symm {f fx fy fxy : ℝ → ℝ → ℂ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y) (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hf : Continuous (Function.uncurry f))
    (hfx_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ f u y) (fx x y) x)
    (hfx : Continuous (Function.uncurry fx))
    (hfy_deriv : ∀ x y : ℝ, HasDerivAt (fun v ↦ f x v) (fy x y) y)
    (hfy : Continuous (Function.uncurry fy))
    (hfxy_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ fy u y) (fxy x y) x)
    (hfxy : Continuous (Function.uncurry fxy)) :
    Summable (fun p : ℤ × ℤ ↦ ‖∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * f x y‖) := by
  simp_rw [biperiodic_fourierCoeff_symm_eq_unit hper₁ hper₂]
  exact summable_norm_biperiodic_fourierCoeff hper₁ hper₂ hf hfx_deriv hfx hfy_deriv hfy
    hfxy_deriv hfxy

/-- Real-valued specialization of `summable_norm_biperiodic_fourierCoeff` for a `1`-biperiodic
function `f : ℝ → ℝ → ℝ` with continuous partial derivatives `fx`, `fy` and continuous mixed
partial derivative `fxy` on `ℝ × ℝ`. -/
theorem summable_norm_biperiodic_fourierCoeff_real {f fx fy fxy : ℝ → ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y) (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hf : Continuous (Function.uncurry f))
    (hfx_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ f u y) (fx x y) x)
    (hfx : Continuous (Function.uncurry fx))
    (hfy_deriv : ∀ x y : ℝ, HasDerivAt (fun v ↦ f x v) (fy x y) y)
    (hfy : Continuous (Function.uncurry fy))
    (hfxy_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ fy u y) (fxy x y) x)
    (hfxy : Continuous (Function.uncurry fxy)) :
    Summable (fun p : ℤ × ℤ ↦ ‖∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * (f x y : ℂ)‖) :=
  summable_norm_biperiodic_fourierCoeff
    (f := fun x y ↦ (f x y : ℂ)) (fx := fun x y ↦ (fx x y : ℂ))
    (fy := fun x y ↦ (fy x y : ℂ)) (fxy := fun x y ↦ (fxy x y : ℂ))
    (fun x y ↦ congrArg Complex.ofReal (hper₁ x y))
    (fun x y ↦ congrArg Complex.ofReal (hper₂ x y)) (Complex.continuous_ofReal.comp hf)
    (fun x y ↦ (hfx_deriv x y).ofReal_comp) (Complex.continuous_ofReal.comp hfx)
    (fun x y ↦ (hfy_deriv x y).ofReal_comp) (Complex.continuous_ofReal.comp hfy)
    (fun x y ↦ (hfxy_deriv x y).ofReal_comp) (Complex.continuous_ofReal.comp hfxy)

/-- Centered `[-1/2, 1/2]²` real-valued specialization of
`summable_norm_biperiodic_fourierCoeff_symm`. -/
theorem summable_norm_biperiodic_fourierCoeff_symm_real {f fx fy fxy : ℝ → ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y) (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hf : Continuous (Function.uncurry f))
    (hfx_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ f u y) (fx x y) x)
    (hfx : Continuous (Function.uncurry fx))
    (hfy_deriv : ∀ x y : ℝ, HasDerivAt (fun v ↦ f x v) (fy x y) y)
    (hfy : Continuous (Function.uncurry fy))
    (hfxy_deriv : ∀ x y : ℝ, HasDerivAt (fun u ↦ fy u y) (fxy x y) x)
    (hfxy : Continuous (Function.uncurry fxy)) :
    Summable (fun p : ℤ × ℤ ↦ ‖∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * (f x y : ℂ)‖) := by
  simp_rw [biperiodic_fourierCoeff_symm_eq_unit (f := fun x y ↦ (f x y : ℂ))
    (fun x y ↦ congrArg Complex.ofReal (hper₁ x y))
    (fun x y ↦ congrArg Complex.ofReal (hper₂ x y))]
  exact summable_norm_biperiodic_fourierCoeff_real hper₁ hper₂ hf hfx_deriv hfx hfy_deriv hfy
    hfxy_deriv hfxy

/-- If `f : ℝ → ℝ → ℂ` is `1`-biperiodic and `C²` on `ℝ × ℝ`, then the norms of its Fourier
coefficients over `[0, 1]²` are summable over `ℤ × ℤ`. -/
theorem summable_norm_biperiodic_fourierCoeff_of_contDiff {f : ℝ → ℝ → ℂ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y) (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Summable (fun p : ℤ × ℤ ↦ ‖∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * f x y‖) := by
  let F : ℝ × ℝ → ℂ := Function.uncurry f
  have hF_succ : Differentiable ℝ F ∧ ContDiff ℝ 1 (fderiv ℝ F) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) F := hf
    exact ⟨(contDiff_succ_iff_fderiv.mp h2).1, (contDiff_succ_iff_fderiv.mp h2).2.2⟩
  let fx : ℝ → ℝ → ℂ := fun x y ↦ fderiv ℝ F (x, y) (1, 0)
  let fy : ℝ → ℝ → ℂ := fun x y ↦ fderiv ℝ F (x, y) (0, 1)
  have hfx_cd : ContDiff ℝ 1 (Function.uncurry fx) :=
    (ContinuousLinearMap.apply ℝ ℂ ((1, 0) : ℝ × ℝ)).contDiff.comp hF_succ.2
  have hfy_cd : ContDiff ℝ 1 (Function.uncurry fy) :=
    (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)).contDiff.comp hF_succ.2
  have hfy_diff : Differentiable ℝ (Function.uncurry fy) := (contDiff_one_iff_fderiv.mp hfy_cd).1
  have hfy_fderiv_cont : Continuous (fderiv ℝ (Function.uncurry fy)) :=
    (contDiff_one_iff_fderiv.mp hfy_cd).2
  let fxy : ℝ → ℝ → ℂ := fun x y ↦ fderiv ℝ (Function.uncurry fy) (x, y) (1, 0)
  refine summable_norm_biperiodic_fourierCoeff hper₁ hper₂ hf.continuous
    (fx := fx) (fy := fy) (fxy := fxy)
    (fun x y ↦ HasFDerivAt.comp_hasDerivAt (f := fun u ↦ (u, y)) (l := F) x
      (hF_succ.1 (x, y)).hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y)))
    hfx_cd.continuous
    (fun x y ↦ HasFDerivAt.comp_hasDerivAt (f := fun v ↦ (x, v)) (l := F) y
      (hF_succ.1 (x, y)).hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y)))
    hfy_cd.continuous
    (fun x y ↦ HasFDerivAt.comp_hasDerivAt (f := fun u ↦ (u, y)) (l := Function.uncurry fy) x
      (hfy_diff (x, y)).hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y)))
    ((ContinuousLinearMap.apply ℝ ℂ ((1, 0) : ℝ × ℝ)).continuous.comp hfy_fderiv_cont)

/-- Centered `[-1/2, 1/2]²` specialization of `summable_norm_biperiodic_fourierCoeff_symm` for a
`1`-biperiodic `C²` function `f : ℝ → ℝ → ℂ`. -/
theorem summable_norm_biperiodic_fourierCoeff_symm_of_contDiff
    {f : ℝ → ℝ → ℂ}
    (hper₁ : ∀ x y : ℝ, f (x + 1) y = f x y)
    (hper₂ : ∀ x y : ℝ, f x (y + 1) = f x y)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Summable (fun p : ℤ × ℤ ↦
      ‖∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (p.1 * x + p.2 * y)) * f x y‖) := by
  simp_rw [biperiodic_fourierCoeff_symm_eq_unit hper₁ hper₂]
  exact summable_norm_biperiodic_fourierCoeff_of_contDiff hper₁ hper₂ hf


end Papers.arxiv_2402_01563
