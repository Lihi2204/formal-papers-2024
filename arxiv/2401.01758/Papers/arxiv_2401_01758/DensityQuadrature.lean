module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Notes on the SWIFT
   method based on Shannon Wavelets for Option Pricing -- Revisited", arXiv:2401.01758 (v1),
   https://arxiv.org/abs/2401.01758. Original paper copyright (c) 2023 Fabien Le Floc'h, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01758.Defs
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 4.2: Density Quadrature, Dyadic Point Reuse, and Euler–Maclaurin Correction

Formalizes Section 4.2 ("For the density", lines 242–293) and Section 6 (line 332) of Fabien
Le Floc'h, *Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited*,
`arXiv:2401.01758v1`, under standard Lean axioms.

## Main declarations

- `swiftDensityCoeff_eq_parseval`, `swiftDensityCoeff_eq_parseval_charFun`: $[0, 1/2]$ Parseval
  integral representation of $c_{m,k}$ (`\label{eqn:density_parseval}`).
- `midpointParsevalDensityCoeff`, `midpointParsevalDensityCoeff_eq_vietaDensityCoeff`:
  equivalence of the $[0, 1/2]$ composite midpoint rule with `vietaDensityCoeff`.
- `trapezoidalDensityCoeff`, `trapezoidalDensityCoeff_eq_compositeTrapezoidal`,
  `trapezoidalDensityCoeff_eq_integral_trigTrapezoidalSum`, `trapezoidalDensityCoeff_j0_term`,
  `trapezoidalDensityCoeff_j0_term_of_fHat_zero_eq_one`, `trapezoidalDftInput`,
  `trapezoidalDensityCoeff_eq_dft`, `trapezoidalDensityCoeffUnweightedRight`,
  `trapezoidalDensityCoeffUnweightedRight_sub`: trapezoidal density rule ($w_0 = w_J = 1/2$),
  bridges to `compositeTrapezoidal` and `trigTrapezoidalSum`, $j = 0$ simplification
  ($\phi(0) = 1$), `ZMod (2 * J)` DFT form, and boundary discrepancy for $w_J = 1$.
- `trapezoidalFreqNode`, `midpointFreqNode`, `trapezoidalFreqNode_two_mul_even`,
  `trapezoidalDensityCoeff_two_mul_split`, `midpointFreqNode_two_mul_disjoint`: dyadic reuse of
  all $J + 1$ trapezoidal nodes under $J \mapsto 2J$ versus disjointness of midpoint nodes.
- `densityFirstEMCoeff`, `densityFirstEMCoeff_eq_eulerMaclaurin_deriv`,
  `densityFirstEMCoeff_error_le`, `densityFirstEMCoeff_error_le_fourth_order`: first
  Euler–Maclaurin rule with first-derivative boundary correction and $O(J^{-2})$ / $O(J^{-4})$
  error bounds.

## Source correspondence

- `swift_notes_revisited.tex` (`arXiv:2401.01758v1`, Section 4.2,
  lines 242–293, and Section 6, line 332).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_01758

open scoped BigOperators Nat Topology
open Complex intervalIntegral MeasureTheory PaperLib.Quadrature Quadrature Set

/-! ### 1. Parseval Integral Representation of Density Coefficients -/

/-- **Parseval integral representation of the SWIFT density coefficient**
(`\label{eqn:density_parseval}`, Section 4.2, line 284): for $f \in L^1(\mathbb{R})$,
$c_{m,k} = 2^{m/2 + 1} \mathrm{Re}\bigl\{\int_0^{1/2} \hat{f}(2^{m+1}\pi t)
e^{2 i \pi k t}\,dt\bigr\}$. -/
theorem swiftDensityCoeff_eq_parseval {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (m : ℕ)
    (k : ℤ) :
    swiftDensityCoeff f m k =
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * (∫ t in (0 : ℝ)..(1 / 2),
        (fourierTransform f ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) := by
  rw [swiftDensityCoeff_apply]; simp_rw [fourierTransform_apply]
  exact (re_fourier_mul_cexp_eq_integral_shannonScaling hf m k).symm

/-- Characteristic-function form of `\label{eqn:density_parseval}` for a nonnegative $L^1$
density $f$, substituting $\hat{f}(\omega) = \psi(-\omega)$ (`fourierTransform_eq_charFun_neg`). -/
theorem swiftDensityCoeff_eq_parseval_charFun {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : MeasureTheory.Integrable f) (m : ℕ) (k : ℤ) :
    swiftDensityCoeff f m k =
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * (∫ t in (0 : ℝ)..(1 / 2),
        (MeasureTheory.charFun (volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
            (-((2 : ℝ) ^ (m + 1) * Real.pi * t)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) := by
  rw [swiftDensityCoeff_eq_parseval hf_int m k]
  simp_rw [fourierTransform_eq_charFun_neg hf_nn hf_int]

/-! ### 2. Midpoint Rule on Parseval Integral and Equivalence with Vieta Expansion -/

/-- Composite midpoint rule with $J$ panels on $[0, 1/2]$ applied to the Parseval integrand
(`\label{eqn:density_parseval}`, Section 4.2, line 243). -/
def midpointParsevalDensityCoeff (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
    compositeMidpointSum
      (fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0 (1 / 2) J

theorem midpointParsevalDensityCoeff_def :
    midpointParsevalDensityCoeff = fun (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) ↦
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * compositeMidpointSum (fun t ↦
        (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0 (1 / 2) J := by
  ext fHat m J k; rfl

@[simp, grind =]
theorem midpointParsevalDensityCoeff_apply (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    midpointParsevalDensityCoeff fHat m J k = (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
      compositeMidpointSum (fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0 (1 / 2) J := by rfl

/-- **Equivalence of the midpoint rule on the Parseval integral with the Vieta density
formula** (Section 4.2, line 243): for every $\hat{f} : \mathbb{R} \to \mathbb{C}$,
$m, J \in \mathbb{N}$, and $k \in \mathbb{Z}$,
`midpointParsevalDensityCoeff fHat m J k = vietaDensityCoeff fHat m J k`. -/
theorem midpointParsevalDensityCoeff_eq_vietaDensityCoeff (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    midpointParsevalDensityCoeff fHat m J k = vietaDensityCoeff fHat m J k := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    rw [midpointParsevalDensityCoeff_apply, compositeMidpointSum_def, vietaDensityCoeff_apply]
    have h2pow : (2 : ℝ) ^ (((m : ℝ) / 2) + 1) = (2 : ℝ) ^ ((m : ℝ) / 2) * 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hpref : (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * ((1 / 2 - 0) / (J : ℝ)) =
        (2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ) := by rw [h2pow]; field_simp [hJ0]; ring
    rw [← mul_assoc, hpref]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hfreq : (2 : ℝ) ^ (m + 1) * Real.pi *
        (0 + ((j : ℝ) + 1 / 2) * ((1 / 2 - 0) / (J : ℝ))) =
        trigMidpointNode J j * (2 : ℝ) ^ m := by
      rw [trigMidpointNode_def, pow_succ]; field_simp [hJ0]; ring
    have hexp : 2 * Real.pi * Complex.I * (k : ℂ) *
        ((0 + ((j : ℝ) + 1 / 2) * ((1 / 2 - 0) / (J : ℝ)) : ℝ) : ℂ) =
        Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ) := by
      rw [trigMidpointNode_def]; push_cast; field_simp [hJ0]; ring
    rw [hfreq, hexp]

/-! ### 3. Trapezoidal Rule on Parseval Integral, Frequency Grids, and DFT Form -/

/-- Frequency evaluation node $\omega_j 2^m = \frac{\pi j}{J} 2^m$ of the $J$-panel trapezoidal
density rule at resolution $m \in \mathbb{N}$ and index $j \in \mathbb{N}$. -/
def trapezoidalFreqNode (m J j : ℕ) : ℝ := (Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m

theorem trapezoidalFreqNode_def :
    trapezoidalFreqNode = fun (m J j : ℕ) ↦ (Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m := by
  ext m J j; rfl

@[simp, grind =]
theorem trapezoidalFreqNode_apply (m J j : ℕ) :
    trapezoidalFreqNode m J j = (Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m := by rfl

/-- Frequency evaluation node $\omega_{j+1} 2^m = \frac{\pi}{J}(j + 1/2) 2^m$ of the $J$-panel
Vieta/midpoint density rule at resolution $m \in \mathbb{N}$ and index $j \in \mathbb{N}$. -/
def midpointFreqNode (m J j : ℕ) : ℝ := trigMidpointNode J j * (2 : ℝ) ^ m

theorem midpointFreqNode_def :
    midpointFreqNode = fun (m J j : ℕ) ↦ trigMidpointNode J j * (2 : ℝ) ^ m := by
  ext m J j; rfl

@[simp, grind =]
theorem midpointFreqNode_apply (m J j : ℕ) :
    midpointFreqNode m J j = trigMidpointNode J j * (2 : ℝ) ^ m := by rfl

/-- Composite trapezoidal rule with $J$ panels applied to the $[0, 1/2]$ Parseval integral
(`\label{eqn:density_parseval}`, Section 4.2, lines 245 and 285–289), with endpoint weights
$w_0 = w_J = 1/2$ and interior weights $w_j = 1$ for $1 \le j \le J - 1$:
$c_{m,k}^{\mathrm{trap}} = \frac{2^{m/2}}{J} \sum_{j=0}^{J} w_j\,
\mathrm{Re}\bigl(\hat{f}(\frac{\pi j}{J} 2^m) e^{i \frac{\pi j}{J} k}\bigr)$. -/
def trapezoidalDensityCoeff (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
    (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
      (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
        Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re

theorem trapezoidalDensityCoeff_def :
    trapezoidalDensityCoeff = fun (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) ↦
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
        (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
          (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re := by
  ext fHat m J k; rfl

@[simp, grind =]
theorem trapezoidalDensityCoeff_apply (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    trapezoidalDensityCoeff fHat m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
        (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
          (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re := by rfl

private lemma sum_range_succ_endpoints {J : ℕ} (hJ : 0 < J) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (J + 1), (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) * F j =
      (F 0 + F J) / 2 + ∑ j ∈ Finset.Ico 1 J, F j := by
  rw [Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico (fun j ↦ (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) * F j) hJ]
  have hmid : ∑ j ∈ Finset.Ico 1 J,
      (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) * F j = ∑ j ∈ Finset.Ico 1 J, F j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; rw [ite_eq_right_iff.mpr (by omega), one_mul]
  simp only [true_or, or_true, ↓reduceIte, hmid]
  ring

/-- Exact identification of `trapezoidalDensityCoeff` with `intervalIntegral.compositeTrapezoidal`
on $[0, 1/2]$ scaled by $2^{m/2 + 1}$ for $J \ge 1$. -/
theorem trapezoidalDensityCoeff_eq_compositeTrapezoidal (fHat : ℝ → ℂ) (m : ℕ) {J : ℕ}
    (hJ : 0 < J) (k : ℤ) :
    trapezoidalDensityCoeff fHat m J k =
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
        intervalIntegral.compositeTrapezoidal
          (fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0 (1 / 2) J := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hJ0C : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  let g : ℝ → ℝ := fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re
  change trapezoidalDensityCoeff fHat m J k =
    (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * intervalIntegral.compositeTrapezoidal g 0 (1 / 2) J
  rw [trapezoidalDensityCoeff_apply,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g 0 (1 / 2) hJ.ne',
    intervalIntegral.trapezoidalStep_def]
  have hpref : (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * ((1 / 2 - 0) / (J : ℝ)) =
      (2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; field_simp [hJ0]; ring
  rw [← mul_assoc, hpref]
  refine congrArg _ ?_
  rw [sum_range_succ_endpoints hJ]
  have hg0 : (fHat ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
      Complex.exp (Complex.I * ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
      g 0 := by simp [g]
  have hgJ : (fHat ((Real.pi * (J : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
      Complex.exp (Complex.I * ((Real.pi * (J : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
      g (1 / 2) := by
    dsimp only [g]
    have hfreq : (Real.pi * (J : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m =
        (2 : ℝ) ^ (m + 1) * Real.pi * (1 / 2 : ℝ) := by rw [pow_succ]; field_simp [hJ0]
    have hexp : Complex.I * ((Real.pi * (J : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hJ0C]
    rw [hfreq, hexp]
  have hgj : ∀ j ∈ Finset.Ico 1 J,
      (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
        Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
        g (intervalIntegral.trapezoidalNode 0 (1 / 2) J j) := by
    intro j _; dsimp only [g]
    rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
    have hfreq : (Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m =
        (2 : ℝ) ^ (m + 1) * Real.pi * (0 + (j : ℝ) * ((1 / 2 - 0) / (J : ℝ))) := by
      rw [pow_succ]; field_simp [hJ0]; ring
    have hexp : Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * ((0 + (j : ℝ) * ((1 / 2 - 0) / (J : ℝ)) : ℝ) : ℂ) := by
      push_cast; field_simp [hJ0C]; ring
    rw [hfreq, hexp]
  rw [hg0, hgJ, Finset.sum_congr rfl hgj]

private lemma re_fourierTransform_mul_cexp_eq_integral_cos {f : ℝ → ℝ}
    (hf : MeasureTheory.Integrable f) (ω : ℝ) (m : ℕ) (k : ℤ) :
    (fourierTransform f (ω * (2 : ℝ) ^ m) *
        Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))).re =
      ∫ y : ℝ, f y * Real.cos (ω * ((2 : ℝ) ^ m * y - k)) := by
  have h_int : Integrable (fun y : ℝ ↦
      (f y : ℂ) * Complex.exp (-Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) := by
    refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (by fun_prop) |>.mul (by fun_prop)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ) =
          ((-(ω * (2 : ℝ) ^ m * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (ω : ℂ) * (k : ℂ) = (((ω * k : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  rw [fourierTransform_apply, ← MeasureTheory.integral_mul_const, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm h_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Complex.reCLM_apply]
  have hexp : Complex.exp (-Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ)) *
      Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) =
      Complex.exp ((-(ω * ((2 : ℝ) ^ m * y - k)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Bridge showing that for $f \in L^1(\mathbb{R})$, `trapezoidalDensityCoeff (fourierTransform f)`
equals substituting `Quadrature.trigTrapezoidalSum` for $\mathrm{sinc}$ in `swiftDensityCoeff`. -/
theorem trapezoidalDensityCoeff_eq_integral_trigTrapezoidalSum {f : ℝ → ℝ}
    (hf : MeasureTheory.Integrable f) (m J : ℕ) (k : ℤ) :
    trapezoidalDensityCoeff (fourierTransform f) m J k =
      (2 : ℝ) ^ ((m : ℝ) / 2) *
        ∫ y : ℝ, f y * Quadrature.trigTrapezoidalSum ((2 : ℝ) ^ m * y - k) J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [trapezoidalDensityCoeff_apply]; simp [trigTrapezoidalSum_def]
  · have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    rw [trapezoidalDensityCoeff_apply]
    have hsum_cos : ∑ j ∈ Finset.range (J + 1),
        (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
          (fourierTransform f ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
        ∑ j ∈ Finset.range (J + 1),
          (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
            ∫ y : ℝ, f y * Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← show ((Real.pi * (j : ℝ) / (J : ℝ) : ℝ) : ℂ) =
            (Real.pi : ℂ) * ((j : ℝ) : ℂ) / ((J : ℝ) : ℂ) by push_cast; rfl,
          re_fourierTransform_mul_cexp_eq_integral_cos hf]
    rw [hsum_cos, sum_range_succ_endpoints hJ]
    have h_int_cos : ∀ ω : ℝ, Integrable
        (fun y : ℝ ↦ f y * Real.cos (ω * ((2 : ℝ) ^ m * y - k))) := fun ω ↦
      hf.abs.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have h_int_avg : Integrable (fun y : ℝ ↦
        (f y * Real.cos ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) +
          f y * Real.cos ((Real.pi * (J : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k))) / 2) :=
      ((h_int_cos _).add (h_int_cos _)).div_const 2
    rw [← MeasureTheory.integral_finsetSum _ (fun _ _ ↦ h_int_cos _),
      ← MeasureTheory.integral_add (h_int_cos _) (h_int_cos _), ← MeasureTheory.integral_div,
      ← MeasureTheory.integral_add h_int_avg
        (MeasureTheory.integrable_finsetSum _ fun _ _ ↦ h_int_cos _),
      show ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * (∫ y : ℝ,
          ((f y * Real.cos ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) +
            f y * Real.cos ((Real.pi * (J : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k))) / 2 +
            ∑ j ∈ Finset.Ico 1 J,
              f y * Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)))) =
        (2 : ℝ) ^ ((m : ℝ) / 2) * ((1 / (J : ℝ)) * ∫ y : ℝ,
          ((f y * Real.cos ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) +
            f y * Real.cos ((Real.pi * (J : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k))) / 2 +
            ∑ j ∈ Finset.Ico 1 J,
              f y * Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)))) by ring]
    refine congrArg _ ?_
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [trigTrapezoidalSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ.ne')]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero, mul_one,
      show Real.pi * (J : ℝ) / (J : ℝ) = Real.pi by field_simp [hJ0], ← Finset.mul_sum]; ring

/-- Simplification of the $j = 0$ trapezoidal term (Section 4.2, line 278): the weight is $1/2$
and the frequency vanishes, so no complex exponential evaluation is needed. -/
theorem trapezoidalDensityCoeff_j0_term (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    (if (0 : ℕ) = 0 ∨ (0 : ℕ) = J then (1 / 2 : ℝ) else 1) *
        (fHat ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
          Complex.exp (Complex.I * ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
      (1 / 2 : ℝ) * (fHat 0).re := by simp

/-- When $\hat{f}(0) = 1$ (e.g., for a probability characteristic function $\phi(0) = 1$,
Section 4.2, line 278), the $j = 0$ trapezoidal term evaluates directly to $1/2$. -/
theorem trapezoidalDensityCoeff_j0_term_of_fHat_zero_eq_one {fHat : ℝ → ℂ} (hf0 : fHat 0 = 1)
    (m J : ℕ) (k : ℤ) :
    (if (0 : ℕ) = 0 ∨ (0 : ℕ) = J then (1 / 2 : ℝ) else 1) *
        (fHat ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
          Complex.exp (Complex.I * ((Real.pi * ((0 : ℕ) : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
      1 / 2 := by
  rw [trapezoidalDensityCoeff_j0_term, hf0, Complex.one_re, mul_one]

/-- Zero-padded length-$2J$ input vector $\Psi \in \mathbb{C}^{\mathbb{Z}/2J\mathbb{Z}}$ for
computing `trapezoidalDensityCoeff` via a single size-$2J$ discrete Fourier transform without
twiddle factors (Section 4.2, line 279). -/
def trapezoidalDftInput (fHat : ℝ → ℂ) (m J : ℕ) (u : ZMod (2 * J)) : ℂ :=
  if u.val < J then (if u.val = 0 then (1 / 2 : ℂ) else 1) * fHat (trapezoidalFreqNode m J u.val)
  else if u.val = J then (1 / 2 : ℂ) * fHat (trapezoidalFreqNode m J J)
  else 0

theorem trapezoidalDftInput_def :
    trapezoidalDftInput = fun (fHat : ℝ → ℂ) (m J : ℕ) (u : ZMod (2 * J)) ↦
      if u.val < J then
        (if u.val = 0 then (1 / 2 : ℂ) else 1) * fHat (trapezoidalFreqNode m J u.val)
      else if u.val = J then (1 / 2 : ℂ) * fHat (trapezoidalFreqNode m J J)
      else 0 := by ext fHat m J u; rfl

@[simp, grind =]
theorem trapezoidalDftInput_apply (fHat : ℝ → ℂ) (m J : ℕ) (u : ZMod (2 * J)) :
    trapezoidalDftInput fHat m J u =
      if u.val < J then
        (if u.val = 0 then (1 / 2 : ℂ) else 1) * fHat (trapezoidalFreqNode m J u.val)
      else if u.val = J then (1 / 2 : ℂ) * fHat (trapezoidalFreqNode m J J)
      else 0 := by rfl

/-- **Discrete Fourier transform representation of `trapezoidalDensityCoeff`** on `ZMod (2 * J)`
(Section 4.2, line 279): for $J \ge 1$, `trapezoidalDensityCoeff fHat m J k` is the scaled real
part of `ZMod.dft (trapezoidalDftInput fHat m J) (-k : ZMod (2 * J))`, requiring no twiddle
multiplications $e^{i\omega_j k}$. -/
theorem trapezoidalDensityCoeff_eq_dft (fHat : ℝ → ℂ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (k : ℤ) :
    trapezoidalDensityCoeff fHat m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        (@ZMod.dft (2 * J) ⟨by omega⟩ ℂ _ _
          (trapezoidalDftInput fHat m J) (-k : ZMod (2 * J))).re := by
  have : NeZero (2 * J) := ⟨by omega⟩
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [trapezoidalDensityCoeff_apply, ZMod.dft_apply]
  refine congrArg _ ?_
  have huniv : ∑ u : ZMod (2 * J),
      ZMod.stdAddChar (-(u * (-k : ZMod (2 * J)))) • trapezoidalDftInput fHat m J u =
      ∑ n ∈ Finset.range (2 * J),
        ZMod.stdAddChar (-((n : ZMod (2 * J)) * (-k : ZMod (2 * J)))) •
          trapezoidalDftInput fHat m J (n : ZMod (2 * J)) := by
    refine (Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ZMod (2 * J)))
      (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun u _ ↦ ⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u), ZMod.natCast_zmod_val u⟩)
      (fun _ _ ↦ rfl)).symm
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_range] at hn₁ hn₂
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hn₁, ZMod.val_natCast_of_lt hn₂] at hv
  rw [huniv, ← Finset.sum_range_add_sum_Ico _ (by omega : J + 1 ≤ 2 * J)]
  have htail : ∑ n ∈ Finset.Ico (J + 1) (2 * J),
      ZMod.stdAddChar (-((n : ZMod (2 * J)) * (-k : ZMod (2 * J)))) •
        trapezoidalDftInput fHat m J (n : ZMod (2 * J)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      rw [trapezoidalDftInput_apply, ZMod.val_natCast_of_lt hn.2,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), smul_zero]
  rw [htail, add_zero, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  have hchar : ZMod.stdAddChar (-((n : ZMod (2 * J)) * (-k : ZMod (2 * J)))) =
      Complex.exp (Complex.I * ((Real.pi * (n : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ)) := by
    rw [show -((n : ZMod (2 * J)) * (-k : ZMod (2 * J))) =
      (((n : ℤ) * k : ℤ) : ZMod (2 * J)) by push_cast; ring, ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp [hJ0]
  have hin : trapezoidalDftInput fHat m J (n : ZMod (2 * J)) =
      ((if n = 0 ∨ n = J then (1 / 2 : ℝ) else 1) : ℂ) *
        fHat ((Real.pi * (n : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) := by
    rw [trapezoidalDftInput_apply, ZMod.val_natCast_of_lt (by omega : n < 2 * J),
      trapezoidalFreqNode_apply]
    split_ifs <;> simp_all; omega
  rw [← Complex.ofReal_one, ← apply_ite Complex.ofReal] at hin
  rw [smul_eq_mul, hchar, hin, mul_left_comm, mul_comm (Complex.exp _), Complex.re_ofReal_mul]

/-- Trapezoidal density approximation with unweighted right endpoint ($w_J = 1$ instead of $1/2$),
matching the variant analyzed in Section 4.2, line 245. -/
def trapezoidalDensityCoeffUnweightedRight (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
    (if j = 0 then (1 / 2 : ℝ) else 1) *
      (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
        Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re

theorem trapezoidalDensityCoeffUnweightedRight_def :
    trapezoidalDensityCoeffUnweightedRight = fun (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) ↦
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
        (if j = 0 then (1 / 2 : ℝ) else 1) *
          (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re := by
  ext fHat m J k; rfl

@[simp, grind =]
theorem trapezoidalDensityCoeffUnweightedRight_apply (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    trapezoidalDensityCoeffUnweightedRight fHat m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
        (if j = 0 then (1 / 2 : ℝ) else 1) *
          (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re := by rfl

/-- Exact boundary discrepancy caused by omitting the right-endpoint weight $w_J = 1/2$
(Section 4.2, line 245): for $J \ge 1$, the unweighted-right sum exceeds `trapezoidalDensityCoeff`
by $\frac{2^{m/2}}{2J} \mathrm{Re}\bigl(\hat{f}(\pi 2^m) e^{i\pi k}\bigr)$. -/
theorem trapezoidalDensityCoeffUnweightedRight_sub (fHat : ℝ → ℂ) (m : ℕ) {J : ℕ}
    (hJ : 0 < J) (k : ℤ) :
    trapezoidalDensityCoeffUnweightedRight fHat m J k - trapezoidalDensityCoeff fHat m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (J : ℝ))) *
        (fHat (Real.pi * (2 : ℝ) ^ m) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ))).re := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hJ0C : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [trapezoidalDensityCoeffUnweightedRight_apply, trapezoidalDensityCoeff_apply, ← mul_sub,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hprefix : ∑ j ∈ Finset.range J,
      (if j = 0 then (1 / 2 : ℝ) else 1) *
        (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
          Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re =
      ∑ j ∈ Finset.range J,
        (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
          (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
  rw [hprefix, ite_eq_right_iff.mpr (by omega)]
  simp only [or_true, ↓reduceIte]; push_cast
  rw [show Real.pi * (J : ℝ) / (J : ℝ) = Real.pi by field_simp [hJ0],
    show (Real.pi : ℂ) * (J : ℂ) / (J : ℂ) = (Real.pi : ℂ) by field_simp [hJ0C]]; ring

/-! ### 4. Dyadic Point Reuse under $J \mapsto 2J$ vs. Midpoint Disjointness -/

/-- **Dyadic node reuse for the trapezoidal rule** (Section 4.2, line 280, and Section 6,
line 332): doubling $J \mapsto 2J$ maps every $J$-panel frequency node $j$ identically to the
even $(2J)$-panel node $2j$, reusing all $J + 1$ characteristic function evaluations. -/
theorem trapezoidalFreqNode_two_mul_even (m J j : ℕ) :
    trapezoidalFreqNode m (2 * J) (2 * j) = trapezoidalFreqNode m J j := by
  rw [trapezoidalFreqNode_apply, trapezoidalFreqNode_apply]; push_cast; ring

private lemma sum_range_two_mul_add_one (F : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Finset.range (2 * J + 1), F n =
      (∑ j ∈ Finset.range (J + 1), F (2 * j)) + ∑ j ∈ Finset.range J, F (2 * j + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = (2 * J + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j ↦ F (2 * j)) (J + 1),
      Finset.sum_range_succ (fun j ↦ F (2 * j + 1)) J,
      show 2 * J + 1 + 1 = 2 * (J + 1) by omega]; abel

/-- **Exact dyadic update identity for `trapezoidalDensityCoeff`** when doubling $J \mapsto 2J$
(Section 4.2, line 280): $c_{m,k}^{\mathrm{trap}}(2J)$ equals
$\frac{1}{2} c_{m,k}^{\mathrm{trap}}(J)$ plus the sum over the $J$ newly inserted odd
frequencies $\omega_{2j+1} 2^m$. -/
theorem trapezoidalDensityCoeff_two_mul_split (fHat : ℝ → ℂ) (m : ℕ) {J : ℕ} (hJ : 0 < J)
    (k : ℤ) :
    trapezoidalDensityCoeff fHat m (2 * J) k =
      (1 / 2 : ℝ) * trapezoidalDensityCoeff fHat m J k +
        ((2 : ℝ) ^ ((m : ℝ) / 2) / (2 * (J : ℝ))) *
          ∑ j ∈ Finset.range J,
            (fHat (trapezoidalFreqNode m (2 * J) (2 * j + 1)) *
              Complex.exp (Complex.I *
                ((Real.pi * ((2 * j + 1 : ℕ) : ℝ) / (2 * (J : ℝ))) : ℂ) * (k : ℂ))).re := by
  rw [trapezoidalDensityCoeff_apply, trapezoidalDensityCoeff_apply, sum_range_two_mul_add_one]
  have heven : ∑ j ∈ Finset.range (J + 1),
      (if 2 * j = 0 ∨ 2 * j = 2 * J then (1 / 2 : ℝ) else 1) *
        (fHat ((Real.pi * ((2 * j : ℕ) : ℝ) / ((2 * J : ℕ) : ℝ)) * (2 : ℝ) ^ m) *
          Complex.exp (Complex.I *
            ((Real.pi * ((2 * j : ℕ) : ℝ) / ((2 * J : ℕ) : ℝ)) : ℂ) * (k : ℂ))).re =
      ∑ j ∈ Finset.range (J + 1),
        (if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1) *
          (fHat ((Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ))).re :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hcond : (2 * j = 0 ∨ 2 * j = 2 * J) ↔ (j = 0 ∨ j = J) := by omega
      have hfreq : (Real.pi * ((2 * j : ℕ) : ℝ) / ((2 * J : ℕ) : ℝ)) * (2 : ℝ) ^ m =
          (Real.pi * (j : ℝ) / (J : ℝ)) * (2 : ℝ) ^ m := by push_cast; ring
      have hexp : Complex.I * ((Real.pi * ((2 * j : ℕ) : ℝ) / ((2 * J : ℕ) : ℝ)) : ℂ) * (k : ℂ) =
          Complex.I * ((Real.pi * (j : ℝ) / (J : ℝ)) : ℂ) * (k : ℂ) := by push_cast; ring
      simp only [hcond, hfreq, hexp]
  have hodd : ∑ j ∈ Finset.range J,
      (if 2 * j + 1 = 0 ∨ 2 * j + 1 = 2 * J then (1 / 2 : ℝ) else 1) *
        (fHat ((Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * J : ℕ) : ℝ)) * (2 : ℝ) ^ m) *
          Complex.exp (Complex.I *
            ((Real.pi * ((2 * j + 1 : ℕ) : ℝ) / ((2 * J : ℕ) : ℝ)) : ℂ) * (k : ℂ))).re =
      ∑ j ∈ Finset.range J,
        (fHat (trapezoidalFreqNode m (2 * J) (2 * j + 1)) *
          Complex.exp (Complex.I *
            ((Real.pi * ((2 * j + 1 : ℕ) : ℝ) / (2 * (J : ℝ))) : ℂ) * (k : ℂ))).re :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [ite_eq_right_iff.mpr (by omega), one_mul, trapezoidalFreqNode_apply]; push_cast; rfl
  rw [heven, hodd, show (((2 * J : ℕ) : ℝ)) = 2 * (J : ℝ) by push_cast; ring]; ring

/-- **Complete disjointness of midpoint frequency nodes under dyadic doubling** $J \mapsto 2J$
(Section 4.2, line 280, and Section 6, line 332): for $J \ge 1$, no midpoint frequency node of
the $(2J)$-panel grid coincides with any midpoint frequency node of the $J$-panel grid. -/
theorem midpointFreqNode_two_mul_disjoint (m : ℕ) {J j j' : ℕ} (hJ : 0 < J) :
    midpointFreqNode m (2 * J) j' ≠ midpointFreqNode m J j := by
  intro heq
  rw [midpointFreqNode_apply, midpointFreqNode_apply, trigMidpointNode_def,
    trigMidpointNode_def] at heq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have h1 := mul_right_cancel₀ (pow_ne_zero m two_ne_zero) heq
  have h2 : (2 * (j' : ℝ) + 1) / (4 * (J : ℝ)) = (4 * (j : ℝ) + 2) / (4 * (J : ℝ)) := by
    calc (2 * (j' : ℝ) + 1) / (4 * (J : ℝ))
        = Real.pi⁻¹ * ((Real.pi / ((2 * J : ℕ) : ℝ)) * ((j' : ℝ) + 1 / 2)) := by
            push_cast; field_simp [hpi, hJ0]; ring
      _ = Real.pi⁻¹ * ((Real.pi / (J : ℝ)) * ((j : ℝ) + 1 / 2)) := by rw [h1]
      _ = (4 * (j : ℝ) + 2) / (4 * (J : ℝ)) := by field_simp [hpi, hJ0]; ring
  have h3 : 2 * (j' : ℝ) + 1 = 4 * (j : ℝ) + 2 := by
    calc 2 * (j' : ℝ) + 1 = ((2 * (j' : ℝ) + 1) / (4 * (J : ℝ))) * (4 * (J : ℝ)) := by
          field_simp [hJ0]
      _ = ((4 * (j : ℝ) + 2) / (4 * (J : ℝ))) * (4 * (J : ℝ)) := by rw [h2]
      _ = 4 * (j : ℝ) + 2 := by field_simp [hJ0]
  have h4 : 2 * j' + 1 = 4 * j + 2 := by exact_mod_cast h3
  omega

/-! ### 5. First Euler–Maclaurin Formula with First-Derivative Correction -/

/-- The first Euler–Maclaurin density approximation with first-derivative boundary correction
(`\label{eqn:density_parseval}`, Section 4.2, lines 285–286):
$c_{m,k}^{\mathrm{FEM1}} = c_{m,k}^{\mathrm{trap}} - \frac{2^{m/2}}{12 J^2}
\mathrm{Re}\bigl\{i \pi k (\hat{f}(2^m \pi) e^{i \pi k} - \hat{f}(0)) +
2^m \pi (\hat{f}'(2^m \pi) e^{i \pi k} - \hat{f}'(0))\bigr\}$. -/
def densityFirstEMCoeff (fHat fHatDeriv : ℝ → ℂ) (m J : ℕ) (k : ℤ) : ℝ :=
  trapezoidalDensityCoeff fHat m J k - ((2 : ℝ) ^ ((m : ℝ) / 2) / (12 * (J : ℝ) ^ 2)) *
    (Complex.I * (Real.pi : ℂ) * (k : ℂ) *
        (fHat ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
          fHat 0) +
      ((2 : ℝ) ^ m * Real.pi : ℂ) *
        (fHatDeriv ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
          fHatDeriv 0)).re

theorem densityFirstEMCoeff_def :
    densityFirstEMCoeff = fun (fHat fHatDeriv : ℝ → ℂ) (m J : ℕ) (k : ℤ) ↦
      trapezoidalDensityCoeff fHat m J k - ((2 : ℝ) ^ ((m : ℝ) / 2) / (12 * (J : ℝ) ^ 2)) *
        (Complex.I * (Real.pi : ℂ) * (k : ℂ) *
            (fHat ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
              fHat 0) +
          ((2 : ℝ) ^ m * Real.pi : ℂ) *
            (fHatDeriv ((2 : ℝ) ^ m * Real.pi) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
              fHatDeriv 0)).re := by ext fHat fHatDeriv m J k; rfl

@[simp, grind =]
theorem densityFirstEMCoeff_apply (fHat fHatDeriv : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    densityFirstEMCoeff fHat fHatDeriv m J k =
      trapezoidalDensityCoeff fHat m J k - ((2 : ℝ) ^ ((m : ℝ) / 2) / (12 * (J : ℝ) ^ 2)) *
        (Complex.I * (Real.pi : ℂ) * (k : ℂ) *
            (fHat ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
              fHat 0) +
          ((2 : ℝ) ^ m * Real.pi : ℂ) *
            (fHatDeriv ((2 : ℝ) ^ m * Real.pi) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
              fHatDeriv 0)).re := by rfl

private lemma hasDerivAt_parseval_re {fHat fHatDeriv : ℝ → ℂ} (m : ℕ) (k : ℤ) {t : ℝ}
    (hf : HasDerivAt fHat (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t))
      ((2 : ℝ) ^ (m + 1) * Real.pi * t)) :
    HasDerivAt (fun s : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * s) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re)
      (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
          (((2 : ℝ) ^ (m + 1) * Real.pi : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) +
        fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
            (2 * Real.pi * Complex.I * (k : ℂ)))).re t := by
  have harg1 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (m + 1) * Real.pi * s)
      ((2 : ℝ) ^ (m + 1) * Real.pi) t := by
    simpa using ((hasDerivAt_id' t).const_mul ((2 : ℝ) ^ (m + 1) * Real.pi))
  have hf_comp : HasDerivAt (fun s : ℝ ↦ fHat ((2 : ℝ) ^ (m + 1) * Real.pi * s))
      (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
        (((2 : ℝ) ^ (m + 1) * Real.pi : ℝ) : ℂ)) t :=
    (HasDerivAt.scomp t hf harg1).congr_deriv (by rw [Complex.real_smul, mul_comm])
  have harg2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))
      (2 * Real.pi * Complex.I * (k : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (2 * Real.pi * Complex.I * (k : ℂ))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf_comp.mul harg2.cexp)

private lemma deriv_parseval_re_sub {fHat fHatDeriv : ℝ → ℂ} (m : ℕ) (k : ℤ)
    (hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt fHat (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t))
        ((2 : ℝ) ^ (m + 1) * Real.pi * t)) :
    deriv (fun t : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) (1 / 2) -
      deriv (fun t : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0 =
      2 * (Complex.I * (Real.pi : ℂ) * (k : ℂ) *
          (fHat ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
            fHat 0) +
        ((2 : ℝ) ^ m * Real.pi : ℂ) *
          (fHatDeriv ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
            fHatDeriv 0)).re := by
  rw [(hasDerivAt_parseval_re m k (hf_diff (1 / 2) ⟨by norm_num, le_rfl⟩)).deriv,
    (hasDerivAt_parseval_re m k (hf_diff 0 ⟨le_rfl, by norm_num⟩)).deriv, ← Complex.sub_re,
    show (2 : ℝ) ^ (m + 1) * Real.pi * (1 / 2 : ℝ) = (2 : ℝ) ^ m * Real.pi by rw [pow_succ]; ring,
    show 2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      Complex.I * (Real.pi : ℂ) * (k : ℂ) by push_cast; ring,
    show (2 : ℝ) ^ (m + 1) * Real.pi * (0 : ℝ) = 0 by ring,
    show 2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, mul_one, one_mul,
    show fHatDeriv ((2 : ℝ) ^ m * Real.pi) * (((2 : ℝ) ^ (m + 1) * Real.pi : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) +
        fHat ((2 : ℝ) ^ m * Real.pi) *
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) *
            (2 * Real.pi * Complex.I * (k : ℂ))) -
      (fHatDeriv 0 * (((2 : ℝ) ^ (m + 1) * Real.pi : ℝ) : ℂ) +
        fHat 0 * (2 * Real.pi * Complex.I * (k : ℂ))) =
      ((2 : ℝ) : ℂ) * (Complex.I * (Real.pi : ℂ) * (k : ℂ) *
            (fHat ((2 : ℝ) ^ m * Real.pi) * Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
              fHat 0) +
          ((2 : ℝ) ^ m * Real.pi : ℂ) *
            (fHatDeriv ((2 : ℝ) ^ m * Real.pi) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) -
              fHatDeriv 0)) by rw [pow_succ]; push_cast; ring,
    Complex.re_ofReal_mul]

/-- **Exact Euler–Maclaurin derivative identification for `densityFirstEMCoeff`**
(`\label{eqn:density_parseval}`, Section 4.2, lines 285–286): for $J \ge 1$ and $\hat{f}$
differentiable along $[0, 2^m \pi]$, `densityFirstEMCoeff` equals $2^{m/2 + 1}$ times the
$[0, 1/2]$ composite trapezoidal rule minus $\frac{1}{48 J^2}(g'(1/2) - g'(0))$. -/
theorem densityFirstEMCoeff_eq_eulerMaclaurin_deriv {fHat fHatDeriv : ℝ → ℂ} (m : ℕ) {J : ℕ}
    (hJ : 0 < J) (k : ℤ)
    (hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt fHat (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t))
        ((2 : ℝ) ^ (m + 1) * Real.pi * t)) :
    densityFirstEMCoeff fHat fHatDeriv m J k =
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
        (intervalIntegral.compositeTrapezoidal
          (fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0 (1 / 2) J -
          (1 / (48 * (J : ℝ) ^ 2)) *
            (deriv (fun t : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) (1 / 2) -
             deriv (fun t : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) 0)) := by
  rw [densityFirstEMCoeff_apply, trapezoidalDensityCoeff_eq_compositeTrapezoidal fHat m hJ k,
    deriv_parseval_re_sub m k hf_diff, Real.rpow_add two_pos, Real.rpow_one]
  ring

/-- **$C^2$ error bound for `densityFirstEMCoeff`** via the rescaled trapezoidal Euler–Maclaurin
remainder (`Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le` at $R = 1$): when the
$[0, 1/2]$ Parseval integrand $g$ is $C^2$ with $|g''(t)| \le B$ on $[0, 1/2]$, the error is
at most $2^{m/2 + 1} B / (96 J^2)$. -/
theorem densityFirstEMCoeff_error_le {fHat fHatDeriv : ℝ → ℂ} {B : ℝ} (m : ℕ) {J : ℕ}
    (hJ : 0 < J) (k : ℤ)
    (hf_c2 : ContDiff ℝ 2 (fun t : ℝ ↦
      (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re))
    (hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt fHat (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t))
        ((2 : ℝ) ^ (m + 1) * Real.pi * t))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |iteratedDeriv 2 (fun s : ℝ ↦
        (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * s) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re) t| ≤ B) :
    |densityFirstEMCoeff fHat fHatDeriv m J k -
        (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
          ∫ t in (0 : ℝ)..(1 / 2),
            (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re| ≤
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
        ((1 / 12 : ℝ) * B * (1 / 2 : ℝ) ^ 3 / (J : ℝ) ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re
  have hem := abs_compositeTrapezoidal_eulerMaclaurin_sub_le (f := g)
    (a := 0) (b := 1 / 2) (B := B) (N := J) (R := 1) (by norm_num) hJ le_rfl hf_c2 hB
  simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, show 2 - 1 = 1 from rfl,
    iteratedDeriv_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat, sub_zero,
    Nat.sub_self, pow_zero] at hem
  have h2f : ((2 ! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [show ((6 : ℝ)⁻¹ / ((2 ! : ℕ) : ℝ)) * ((1 / 2 : ℝ) / (J : ℝ)) ^ 2 *
      (deriv g (1 / 2) - deriv g 0) =
    (1 / (48 * (J : ℝ) ^ 2)) * (deriv g (1 / 2) - deriv g 0) by rw [h2f]; ring] at hem
  rw [densityFirstEMCoeff_eq_eulerMaclaurin_deriv m hJ k hf_diff, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
  convert hem using 2; ring

/-- **Fourth-order $O(J^{-4})$ accuracy bound for `densityFirstEMCoeff`** (Section 4.2,
lines 285–290): when the $[0, 1/2]$ Parseval integrand $g$ is $C^4$, subtracting the first
Euler–Maclaurin derivative boundary term eliminates the $O(J^{-2})$ trapezoidal error and
yields $O(J^{-4})$ accuracy. -/
theorem densityFirstEMCoeff_error_le_fourth_order {fHat fHatDeriv : ℝ → ℂ} {B3 B4 : ℝ}
    (m : ℕ) {J : ℕ} (hJ : 0 < J) (k : ℤ)
    (hf_c4 : ContDiff ℝ 4 (fun t : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re))
    (hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt fHat (fHatDeriv ((2 : ℝ) ^ (m + 1) * Real.pi * t))
        ((2 : ℝ) ^ (m + 1) * Real.pi * t))
    (hB3 : |iteratedDeriv 3 (fun s : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * s) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re) (1 / 2) -
      iteratedDeriv 3 (fun s : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * s) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re) 0| ≤ B3)
    (hB4 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |iteratedDeriv 4 (fun s : ℝ ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * s) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re) t| ≤ B4) :
    |densityFirstEMCoeff fHat fHatDeriv m J k -
        (2 : ℝ) ^ (((m : ℝ) / 2) + 1) * ∫ t in (0 : ℝ)..(1 / 2),
          (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re| ≤
      (2 : ℝ) ^ (((m : ℝ) / 2) + 1) *
        (B3 / (11520 * (J : ℝ) ^ 4) + B4 / (1536 * Real.pi ^ 2 * (J : ℝ) ^ 4)) := by
  let g : ℝ → ℝ := fun t ↦ (fHat ((2 : ℝ) ^ (m + 1) * Real.pi * t) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re
  have hem := abs_compositeTrapezoidal_eulerMaclaurin_sub_le (f := g)
    (a := 0) (b := 1 / 2) (B := B4) (N := J) (R := 2) (by norm_num) hJ (by omega) hf_c4 hB4
  have hb4 : (_root_.bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]; norm_num
  have hsum2 : ∑ j ∈ Finset.Icc 1 2,
      ((_root_.bernoulli (2 * j) : ℝ) / ((2 * j)! : ℝ)) * ((1 / 2 - 0) / (J : ℝ)) ^ (2 * j) *
        (iteratedDeriv (2 * j - 1) g (1 / 2) - iteratedDeriv (2 * j - 1) g 0) =
      (1 / (48 * (J : ℝ) ^ 2)) * (deriv g (1 / 2) - deriv g 0) -
        (1 / (11520 * (J : ℝ) ^ 4)) * (iteratedDeriv 3 g (1 / 2) - iteratedDeriv 3 g 0) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    simp only [mul_one, show 2 - 1 = 1 from rfl, iteratedDeriv_one, bernoulli_two, Rat.cast_inv,
      Rat.cast_ofNat, sub_zero, show 2 * 2 = 4 from rfl, show 4 - 1 = 3 from rfl, hb4]
    norm_num [Nat.factorial]; ring
  rw [hsum2, sub_zero,
    show (1 / (12 * (2 * Real.pi) ^ (2 * 2 - 2))) * B4 * (1 / 2 : ℝ) ^ (2 * 2 + 1) /
        (J : ℝ) ^ (2 * 2) = B4 / (1536 * Real.pi ^ 2 * (J : ℝ) ^ 4) by
      have := Real.pi_ne_zero; have : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
      norm_num; field_simp; ring] at hem
  have hinner : |intervalIntegral.compositeTrapezoidal g 0 (1 / 2) J -
      (1 / (48 * (J : ℝ) ^ 2)) * (deriv g (1 / 2) - deriv g 0) - ∫ t in (0 : ℝ)..(1 / 2), g t| ≤
      B3 / (11520 * (J : ℝ) ^ 4) + B4 / (1536 * Real.pi ^ 2 * (J : ℝ) ^ 4) := by
    rw [show intervalIntegral.compositeTrapezoidal g 0 (1 / 2) J -
        (1 / (48 * (J : ℝ) ^ 2)) * (deriv g (1 / 2) - deriv g 0) - ∫ t in (0 : ℝ)..(1 / 2), g t =
      (intervalIntegral.compositeTrapezoidal g 0 (1 / 2) J - (∫ t in (0 : ℝ)..(1 / 2), g t) -
        ((1 / (48 * (J : ℝ) ^ 2)) * (deriv g (1 / 2) - deriv g 0) -
          (1 / (11520 * (J : ℝ) ^ 4)) * (iteratedDeriv 3 g (1 / 2) - iteratedDeriv 3 g 0))) -
      (1 / (11520 * (J : ℝ) ^ 4)) * (iteratedDeriv 3 g (1 / 2) - iteratedDeriv 3 g 0) by ring]
    calc |_ - _| ≤ _ + |(1 / (11520 * (J : ℝ) ^ 4)) *
          (iteratedDeriv 3 g (1 / 2) - iteratedDeriv 3 g 0)| := abs_sub _ _
      _ ≤ B4 / (1536 * Real.pi ^ 2 * (J : ℝ) ^ 4) + (1 / (11520 * (J : ℝ) ^ 4)) * B3 := by
        refine add_le_add hem ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hB3 (by positivity)
      _ = B3 / (11520 * (J : ℝ) ^ 4) + B4 / (1536 * Real.pi ^ 2 * (J : ℝ) ^ 4) := by ring
  rw [densityFirstEMCoeff_eq_eulerMaclaurin_deriv m hJ k hf_diff, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
  exact mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg zero_le_two _)

end Papers.arxiv_2401_01758
end
