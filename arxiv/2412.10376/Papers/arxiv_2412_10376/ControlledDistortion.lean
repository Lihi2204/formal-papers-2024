module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Sluchak, "Estimations of Fourier
   Coefficients For Controlled Distortion of a Periodic Function", arXiv:2412.10376 (v1),
   https://arxiv.org/abs/2412.10376v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10376.TrigonometricBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled Distortion of Periodic Functions and Proximity Band Bounds

This module formalizes the controlled harmonic reduction framework for a target distortion
`f̃` relative to a zero-harmonic reference `f^{a_j = 0}` on `[0, 2π]`, including the trivial
constant reference, the `L²`-minimal single-mode subtraction `f(x) - a_j(f) cos(j x)`, the total
variation sufficiency criterion, the extremal-count proximity band width `δ = |a_j^0| π j / (q N)`
(and the zero-extremum equidistant case `N = 0`), and the oscillation-based band width
`δ = |a_j^0| π / (2 q)`.

## Main declarations

- `Papers.arxiv_2412_10376.InProximityBand`: predicate `|f̃(x) - f₀(x)| ≤ δ / 2` on `[0, 2π]`.
- `Papers.arxiv_2412_10376.realFourierCosCoeff_const_two_pi_eq_zero`: vanishing of `a_j` (`j ≥ 1`)
  for constant functions on `[0, 2π]`.
- `Papers.arxiv_2412_10376.realFourierCosCoeff_sub_cos_mode_eq_zero`: vanishing of `a_j` for
  `f(x) - a_j(f) cos(j x)`.
- `Papers.arxiv_2412_10376.integral_sq_sub_cos_mode_le`: minimal squared deviation of
  `f(x) - a_j(f) cos(j x)` among continuous functions with vanishing `j`-th cosine coefficient.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_div_of_eVariationOn_le`: total variation
  bound `V_0^{2π}(f_Δ) ≤ |a_j^0| π j / q` implies `|a_j(f̃)| ≤ |a_j^0| / q`.
- `Papers.arxiv_2412_10376.eVariationOn_le_mul_of_inProximityBand`: `V_0^{2π}(f_Δ) ≤ N δ` inside
  a `δ`-proximity band with `N` monotone pieces.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_div_of_inProximityBand_lap`: proximity band
  width `δ ≤ |a_j^0| π j / (q N)` implies `|a_j(f̃)| ≤ |a_j^0| / q`.
- `Papers.arxiv_2412_10376.realFourierCosCoeff_eq_of_const_diff`: equidistant `N = 0` case
  where `f̃ - f₀` is constant on `[0, 2π]`.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_div_of_inProximityBand_oscillation`:
  oscillation proximity band width `δ ≤ |a_j^0| π / (2 q)` implies `|a_j(f̃)| ≤ |a_j^0| / q`.

## Source correspondence

Formalizes equations `(9)`--`(12)` and the accompanying reference-function and `N = 0` claims
from `FourierEstimate0.tex` (`arXiv:2412.10376v1`, lines 148--215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10376

open MeasureTheory Set
open scoped Interval

/-- A target function `fTilde` lies inside the proximity band of width `δ` centered at `fZero` on
`[0, 2π]` when `|fTilde x - fZero x| ≤ δ / 2` for all `x ∈ [0, 2π]`. -/
@[expose] def InProximityBand (fTilde fZero : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |fTilde x - fZero x| ≤ δ / 2

lemma inProximityBand_def (fTilde fZero : ℝ → ℝ) (δ : ℝ) :
    InProximityBand fTilde fZero δ =
      (∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |fTilde x - fZero x| ≤ δ / 2) := rfl

@[simp, grind =]
lemma inProximityBand_iff {fTilde fZero : ℝ → ℝ} {δ : ℝ} :
    InProximityBand fTilde fZero δ ↔
      ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |fTilde x - fZero x| ≤ δ / 2 := Iff.rfl

private lemma integral_cos_two_pi_eq_zero {j : ℕ} (hj : 1 ≤ j) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * x) = 0 := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t) / (j : ℝ)) (Real.cos ((j : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ (j : ℝ) * t) (j : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (j : ℝ)
    have h2 : HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t))
        (Real.cos ((j : ℝ) * x) * (j : ℝ)) x :=
      Real.hasDerivAt_sin ((j : ℝ) * x) |>.comp x h1
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hjr] using h2.div_const (j : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [mul_zero, Real.sin_zero, show (j : ℝ) * (2 * Real.pi) = 0 + (j : ℤ) * (2 * Real.pi) by simp,
    Real.sin_add_int_mul_two_pi, Real.sin_zero]
  ring

private lemma integral_cos_sq_two_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * x) ^ 2 = Real.pi := by
  have hcos_sq : ∀ x : ℝ, Real.cos ((j : ℝ) * x) ^ 2 =
      1 / 2 + (1 / 2) * Real.cos (((2 * j : ℕ) : ℝ) * x) := by
    intro x
    have h := Real.cos_two_mul ((j : ℝ) * x)
    have harg : 2 * ((j : ℝ) * x) = ((2 * j : ℕ) : ℝ) * x := by push_cast; ring
    rw [harg] at h
    linarith
  simp_rw [hcos_sq]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_cos_two_pi_eq_zero (by omega : 1 ≤ 2 * j)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero, add_zero]
  ring

/-- Any constant function on `[0, 2π]` has zero `j`-th cosine Fourier coefficient for `j ≥ 1`. -/
theorem realFourierCosCoeff_const_two_pi_eq_zero (c : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi) (fun _ ↦ c) j = 0 := by
  rw [FourierSeries.realFourierCosCoeff_def, FourierSeries.fourierFreq_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfreq : 2 * Real.pi * (j : ℝ) / (2 * Real.pi) = (j : ℝ) := by field_simp
  simp_rw [hfreq]
  rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_eq_zero hj, mul_zero, mul_zero]

/-- Subtracting the `j`-th cosine mode `a_j(f) cos(j x)` annihilates the `j`-th cosine Fourier
coefficient (`j ≥ 1`). -/
theorem realFourierCosCoeff_sub_cos_mode_eq_zero {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) {j : ℕ} (hj : 1 ≤ j) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi)
      (fun x ↦ f x - FourierSeries.realFourierCosCoeff (2 * Real.pi) f j *
        Real.cos ((j : ℝ) * x)) j = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfreq : FourierSeries.fourierFreq (2 * Real.pi) j = (j : ℝ) := by
    rw [FourierSeries.fourierFreq_def]; field_simp
  rw [FourierSeries.realFourierCosCoeff_sub hf (Continuous.intervalIntegrable (by fun_prop) _ _),
    FourierSeries.realFourierCosCoeff_smul, FourierSeries.realFourierCosCoeff_def, hfreq,
    FourierSeries.realFourierCosCoeff_def, hfreq]
  have hcos : 2 / (2 * Real.pi) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * t) * Real.cos ((j : ℝ) * t) = 1 := by
    have hsq : ∀ t : ℝ, Real.cos ((j : ℝ) * t) * Real.cos ((j : ℝ) * t) =
        Real.cos ((j : ℝ) * t) ^ 2 := fun t ↦ (sq _).symm
    simp_rw [hsq]
    rw [integral_cos_sq_two_pi hj]
    field_simp
  rw [hcos, mul_one, sub_self]

/-- Minimal squared deviation property: among all interval-integrable functions `g` on `[0, 2π]`
with vanishing `j`-th cosine Fourier coefficient (`j ≥ 1`), `f₀(x) = f(x) - a_j(f) cos(j x)`
minimizes the `L²` distance `∫_0^{2π} (f(x) - g(x))^2 dx`. -/
theorem integral_sq_sub_cos_mode_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)))
    (hg : ContinuousOn g (Icc (0 : ℝ) (2 * Real.pi)))
    {j : ℕ} (hj : 1 ≤ j)
    (hgj : FourierSeries.realFourierCosCoeff (2 * Real.pi) g j = 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      (f x - (f x - FourierSeries.realFourierCosCoeff (2 * Real.pi) f j *
        Real.cos ((j : ℝ) * x))) ^ 2 ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), (f x - g x) ^ 2 := by
  set a := FourierSeries.realFourierCosCoeff (2 * Real.pi) f j
  set f₀ : ℝ → ℝ := fun x ↦ f x - a * Real.cos ((j : ℝ) * x)
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    hf.intervalIntegrable_of_Icc (by positivity)
  have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    hg.intervalIntegrable_of_Icc (by positivity)
  have hf₀_int : IntervalIntegrable f₀ volume 0 (2 * Real.pi) :=
    hf_int.sub (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hf₀_zero : FourierSeries.realFourierCosCoeff (2 * Real.pi) f₀ j = 0 :=
    realFourierCosCoeff_sub_cos_mode_eq_zero hf_int hj
  have horth_coeff :
      FourierSeries.realFourierCosCoeff (2 * Real.pi) (fun x ↦ f₀ x - g x) j = 0 := by
    rw [FourierSeries.realFourierCosCoeff_sub hf₀_int hg_int, hf₀_zero, hgj, sub_zero]
  have horth_int : ∫ x in (0 : ℝ)..(2 * Real.pi), (f₀ x - g x) * Real.cos ((j : ℝ) * x) = 0 := by
    rw [FourierSeries.realFourierCosCoeff_def, FourierSeries.fourierFreq_def] at horth_coeff
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfreq : 2 * Real.pi * (j : ℝ) / (2 * Real.pi) = (j : ℝ) := by field_simp
    simp_rw [hfreq] at horth_coeff
    have hfac : (2 / (2 * Real.pi)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp horth_coeff).resolve_left hfac
  have hid : ∀ x : ℝ, (f x - g x) ^ 2 =
      (a * Real.cos ((j : ℝ) * x)) ^ 2 + 2 * a * ((f₀ x - g x) * Real.cos ((j : ℝ) * x)) +
        (f₀ x - g x) ^ 2 := by
    intro x
    dsimp [f₀]
    ring
  have h_simplify_lhs : ∀ x : ℝ,
      (f x - (f x - a * Real.cos ((j : ℝ) * x))) ^ 2 = (a * Real.cos ((j : ℝ) * x)) ^ 2 := by
    intro x; ring
  simp_rw [h_simplify_lhs, hid]
  have h1_int : IntervalIntegrable (fun x ↦ (a * Real.cos ((j : ℝ) * x)) ^ 2)
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2_int : IntervalIntegrable (fun x ↦ 2 * a * ((f₀ x - g x) * Real.cos ((j : ℝ) * x)))
      volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    exact continuousOn_const.mul
      (((hf.sub (Continuous.continuousOn (by fun_prop))).sub hg).mul
        (Continuous.continuousOn (by fun_prop)))
  have h3_int : IntervalIntegrable (fun x ↦ (f₀ x - g x) ^ 2) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    exact ((hf.sub (Continuous.continuousOn (by fun_prop))).sub hg).pow 2
  rw [intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
    intervalIntegral.integral_add h1_int h2_int,
    intervalIntegral.integral_const_mul, horth_int, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (f₀ x - g x) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ sq_nonneg _
  linarith

/-- If `fZero` has vanishing `j`-th cosine Fourier coefficient, then `a_j(fTilde)` equals
`a_j(fTilde - fZero)`. -/
theorem realFourierCosCoeff_eq_sub_of_zero_mode {fTilde fZero : ℝ → ℝ}
    (hfTilde : IntervalIntegrable fTilde volume 0 (2 * Real.pi))
    (hfZero : IntervalIntegrable fZero volume 0 (2 * Real.pi)) {j : ℕ}
    (hzero : FourierSeries.realFourierCosCoeff (2 * Real.pi) fZero j = 0) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi) fTilde j =
      FourierSeries.realFourierCosCoeff (2 * Real.pi) (fun x ↦ fTilde x - fZero x) j := by
  rw [FourierSeries.realFourierCosCoeff_sub hfTilde hfZero, hzero, sub_zero]

/-- Total variation sufficiency condition for reducing the `j`-th cosine harmonic amplitude by at
least a factor `q > 0`: if `V_0^{2π}(fTilde - fZero) ≤ |a0| * (π j / q)`, then
`|a_j(fTilde)| ≤ |a0| / q`. -/
theorem abs_realFourierCosCoeff_le_div_of_eVariationOn_le {fTilde fZero : ℝ → ℝ} {a0 q : ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hq : 0 < q)
    (hzero : FourierSeries.realFourierCosCoeff (2 * Real.pi) fZero j = 0)
    (hfZero : IntervalIntegrable fZero volume 0 (2 * Real.pi))
    (hdiff_cont : ContinuousOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi)))
    (hdiff_bv : BoundedVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi)))
    (hvar : (eVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi))).toReal ≤
      |a0| * (Real.pi * (j : ℝ) / q)) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) fTilde j| ≤ |a0| / q := by
  have hdiff_int : IntervalIntegrable (fun x ↦ fTilde x - fZero x) volume 0 (2 * Real.pi) :=
    hdiff_cont.intervalIntegrable_of_Icc (by positivity)
  have hfTilde_int : IntervalIntegrable fTilde volume 0 (2 * Real.pi) := by
    have heq : fTilde = fun x ↦ (fTilde x - fZero x) + fZero x := by ext x; ring
    rw [heq]
    exact hdiff_int.add hfZero
  rw [realFourierCosCoeff_eq_sub_of_zero_mode hfTilde_int hfZero hzero, le_div_iff₀ hq]
  have hpij : 0 < Real.pi * (j : ℝ) := by positivity
  calc
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) (fun x ↦ fTilde x - fZero x) j| * q ≤
        ((eVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi))).toReal /
          (Real.pi * (j : ℝ))) * q :=
      mul_le_mul_of_nonneg_right
        (abs_realFourierCosCoeff_le_eVariationOn_div hdiff_cont hdiff_bv hj) hq.le
    _ = ((eVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi))).toReal * q) /
          (Real.pi * (j : ℝ)) := by ring
    _ ≤ (|a0| * (Real.pi * (j : ℝ) / q) * q) / (Real.pi * (j : ℝ)) := by
      gcongr
    _ = |a0| := by field_simp

/-- Inside a proximity band `|fTilde - fZero| ≤ δ / 2` on `[0, 2π]`, any difference `fTilde - fZero`
admitting an `N`-lap monotone subdivision has total variation at most `N * δ`. -/
theorem eVariationOn_le_mul_of_inProximityBand {N : ℕ} {fTilde fZero : ℝ → ℝ} {δ : ℝ}
    {s : Fin (N + 1) → ℝ}
    (hband : InProximityBand fTilde fZero δ)
    (hs : Dynamics.IsLapSubdivision (fun x ↦ fTilde x - fZero x) 0 (2 * Real.pi) s) :
    (eVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi))).toReal ≤
      (N : ℝ) * δ := by
  rw [Dynamics.eVariationOn_eq_sum_of_isLapSubdivision hs,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  calc
    ∑ i : Fin N, |(fTilde (s i.succ) - fZero (s i.succ)) -
        (fTilde (s i.castSucc) - fZero (s i.castSucc))| ≤
        ∑ _i : Fin N, δ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi1 : s i.succ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        hs.isIntervalSubdivision.mem_Icc i.succ
      have hi0 : s i.castSucc ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        hs.isIntervalSubdivision.mem_Icc i.castSucc
      have h1 := hband (s i.succ) hi1
      have h0 := hband (s i.castSucc) hi0
      calc
        |(fTilde (s i.succ) - fZero (s i.succ)) -
            (fTilde (s i.castSucc) - fZero (s i.castSucc))| ≤
            |fTilde (s i.succ) - fZero (s i.succ)| +
              |fTilde (s i.castSucc) - fZero (s i.castSucc)| := abs_sub _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add h1 h0
        _ = δ := add_halves δ
    _ = (N : ℝ) * δ := by simp

/-- Proximity-band sufficiency theorem for piecewise monotone deviations: if `fTilde - fZero` has
`N ≥ 1` monotone laps on `[0, 2π]` and fits in a proximity band of width
`δ ≤ |a0| * (π j / (q N))`, then `V_0^{2π}(fTilde - fZero) ≤ N * δ ≤ |a0| * (π j / q)` and
`|a_j(fTilde)| ≤ |a0| / q`. -/
theorem abs_realFourierCosCoeff_le_div_of_inProximityBand_lap {N : ℕ} {fTilde fZero : ℝ → ℝ}
    {a0 q δ : ℝ} {s : Fin (N + 1) → ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hN : 1 ≤ N) (hq : 0 < q)
    (hzero : FourierSeries.realFourierCosCoeff (2 * Real.pi) fZero j = 0)
    (hfZero : IntervalIntegrable fZero volume 0 (2 * Real.pi))
    (hdiff_cont : ContinuousOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi)))
    (hs : Dynamics.IsLapSubdivision (fun x ↦ fTilde x - fZero x) 0 (2 * Real.pi) s)
    (hband : InProximityBand fTilde fZero δ)
    (hδ : δ ≤ |a0| * (Real.pi * (j : ℝ) / (q * (N : ℝ)))) :
    (eVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi))).toReal ≤
      (N : ℝ) * δ ∧
    (N : ℝ) * δ ≤ |a0| * (Real.pi * (j : ℝ) / q) ∧
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) fTilde j| ≤ |a0| / q := by
  have hvar1 : (eVariationOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi))).toReal ≤
      (N : ℝ) * δ :=
    eVariationOn_le_mul_of_inProximityBand hband hs
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar2 : (N : ℝ) * δ ≤ |a0| * (Real.pi * (j : ℝ) / q) := by
    calc
      (N : ℝ) * δ ≤ (N : ℝ) * (|a0| * (Real.pi * (j : ℝ) / (q * (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg N)
      _ = |a0| * (Real.pi * (j : ℝ) / q) := by field_simp
  refine ⟨hvar1, hvar2, abs_realFourierCosCoeff_le_div_of_eVariationOn_le hj hq hzero hfZero
    hdiff_cont hs.boundedVariationOn (hvar1.trans hvar2)⟩

/-- Zero-extremum (`N = 0`) equidistant case: if `fTilde - fZero` is constant on `[0, 2π]`, then
`fTilde` and `fZero` have identical `j`-th cosine Fourier coefficients for every `j ≥ 1`. -/
theorem realFourierCosCoeff_eq_of_const_diff {fTilde fZero : ℝ → ℝ} {c : ℝ}
    (hfZero : IntervalIntegrable fZero volume 0 (2 * Real.pi))
    (hconst : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), fTilde x - fZero x = c)
    {j : ℕ} (hj : 1 ≤ j) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi) fTilde j =
      FourierSeries.realFourierCosCoeff (2 * Real.pi) fZero j := by
  have hcongr : FourierSeries.realFourierCosCoeff (2 * Real.pi) (fun x ↦ fTilde x - fZero x) j =
      FourierSeries.realFourierCosCoeff (2 * Real.pi) (fun _ ↦ c) j := by
    simp only [FourierSeries.realFourierCosCoeff_def]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by positivity)] at hx
    rw [hconst x hx]
  have hdiff_int : IntervalIntegrable (fun x ↦ fTilde x - fZero x) volume 0 (2 * Real.pi) := by
    refine (Continuous.intervalIntegrable
      (continuous_const : Continuous fun _ : ℝ ↦ c) (0 : ℝ) (2 * Real.pi)).congr ?_
    intro x hx
    rw [uIoc_of_le (by positivity)] at hx
    exact (hconst x (Ioc_subset_Icc_self hx)).symm
  have hfTilde_int : IntervalIntegrable fTilde volume 0 (2 * Real.pi) := by
    have heq : fTilde = fun x ↦ (fTilde x - fZero x) + fZero x := by ext x; ring
    rw [heq]
    exact hdiff_int.add hfZero
  rw [FourierSeries.realFourierCosCoeff_sub hfTilde_int hfZero] at hcongr
  rw [realFourierCosCoeff_const_two_pi_eq_zero c hj] at hcongr
  exact sub_eq_zero.mp hcongr

/-- Oscillation-based proximity-band sufficiency theorem: if `fTilde - fZero` is continuous on
`[0, 2π]` and fits inside a proximity band of width `δ ≤ |a0| * (π / (2 q))`, then
`|a_j(fTilde)| ≤ |a0| / q` for every `j ≥ 1`. -/
theorem abs_realFourierCosCoeff_le_div_of_inProximityBand_oscillation {fTilde fZero : ℝ → ℝ}
    {a0 q δ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hq : 0 < q)
    (hzero : FourierSeries.realFourierCosCoeff (2 * Real.pi) fZero j = 0)
    (hfZero : IntervalIntegrable fZero volume 0 (2 * Real.pi))
    (hdiff_cont : ContinuousOn (fun x ↦ fTilde x - fZero x) (Icc (0 : ℝ) (2 * Real.pi)))
    (hband : InProximityBand fTilde fZero δ)
    (hδ : δ ≤ |a0| * (Real.pi / (2 * q))) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) fTilde j| ≤ |a0| / q := by
  have hdiff_int : IntervalIntegrable (fun x ↦ fTilde x - fZero x) volume 0 (2 * Real.pi) :=
    hdiff_cont.intervalIntegrable_of_Icc (by positivity)
  have hfTilde_int : IntervalIntegrable fTilde volume 0 (2 * Real.pi) := by
    have heq : fTilde = fun x ↦ (fTilde x - fZero x) + fZero x := by ext x; ring
    rw [heq]
    exact hdiff_int.add hfZero
  rw [realFourierCosCoeff_eq_sub_of_zero_mode hfTilde_int hfZero hzero]
  refine (abs_realFourierCosCoeff_le_two_div_pi_mul_oscillation hdiff_cont hj).trans ?_
  have hosc : oscillationOn (fun x ↦ fTilde x - fZero x) 0 (2 * Real.pi) ≤ δ := by
    have h1 := oscillationOn_le_two_mul_of_abs_le (f := fun x ↦ fTilde x - fZero x)
      (M := δ / 2) (by positivity) hband
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (2 / Real.pi) * oscillationOn (fun x ↦ fTilde x - fZero x) 0 (2 * Real.pi) ≤
        (2 / Real.pi) * δ := mul_le_mul_of_nonneg_left hosc (by positivity)
    _ ≤ (2 / Real.pi) * (|a0| * (Real.pi / (2 * q))) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = |a0| / q := by field_simp

end Papers.arxiv_2412_10376
