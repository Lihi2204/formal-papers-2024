module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionisio F. Yáñez, "Numerical integration
   rules based on B-spline bases", arXiv:2405.11469, https://arxiv.org/abs/2405.11469. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Basis
public import PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Speleers
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# B-Spline Integration Terms and Single-Panel Integration Rules

Formalizes Section 2 and Subsection 2.1 of Dionisio F. Yáñez, *"Numerical integration rules
based on B-spline bases"* (`arXiv:2405.11469`), under standard Lean axioms on top of centered
cardinal B-splines (`BSpline.cardinalBasis`) and Speleers quasi-interpolation
(`BSpline.speleersQuasiInterp`):

1. **Quasi-interpolation, box-kernel convolution, and cell averages**: linear stencil functional
   `ruleL`, quasi-interpolant `ruleQ`, scaled box kernel `kernelOmega`, shifted integrand
   `shiftedFun`, cell-average operator `cellAvg`, integral-to-cell-average reduction, and exact
   Speleers weight table (`speleersWeights_table`).
2. **Cell-average B-spline and coefficient identities**: degree-$p$ B-spline cell-average
   representation (`cellAvg_bspline_identity`), even-degree coefficient preservation
   (`prop1_even_coeff_eq`), and polynomial cell-average representation up to degree
   $2\lfloor p/2 \rfloor + 1$ (`cellAvg_eq_bspline_sum_of_le`).
3. **B-integration terms and single-panel quadrature rules**: compactly supported B-integration
   weights `bIntTerm`, reflection symmetry (`bIntTerm_symm`), unit total mass
   (`sum_bIntTerm_eq_one`) and half-sum (`sum_bIntTerm_half_eq_half`), single-panel quadrature
   rule `singlePanelRule`, polynomial exactness up to degree $2\lfloor p/2 \rfloor + 1$
   (`singlePanelRule_poly_eq_of_le`), recovery of the single-panel trapezoidal rule at $p = 1$
   (`singlePanelRule_p1_eq_trapezoidalRule`), and exact rational and decimal values for degrees
   $p = 1, \dots, 5$.

## Main declarations

* `ruleL`, `ruleL_def`, `ruleL_apply`, `ruleL_add`, `ruleL_smul`, `ruleL_neg`, `ruleL_sub`,
  `ruleL_symm`
* `ruleQ`, `ruleQ_def`, `ruleQ_apply`, `ruleQ_poly_eq`
* `kernelOmega`, `kernelOmega_def`, `kernelOmega_apply`, `kernelOmega_eq_indicator`,
  `shiftedFun`, `shiftedFun_def`, `shiftedFun_apply`, `cellAvg`, `cellAvg_def`, `cellAvg_apply`
* `integral_eq_integral_shiftedFun`, `integral_eq_mul_cellAvg_shiftedFun`,
  `cellAvg_eq_conv_kernelOmega`, `integrable_mul_kernelOmega`,
  `integral_eq_mul_conv_kernelOmega`, `integrable_shiftedFun_mul_kernelOmega`,
  `integral_eq_shifted_cellAvg`
* `speleersWeights_table`, `cellAvg_bspline_identity`, `cellAvg_eq_bspline_sum_of_le`,
  `prop1_even_coeff_eq`
* `bIntTerm`, `bIntTerm_def`, `bIntTerm_apply`, `bIntTerm_eq_sum_speleersNodes`,
  `bIntTerm_eq_zero_of_lt`, `bIntTerm_eq_zero_of_gt`, `bIntTerm_eq_zero_of_not_mem_Icc`,
  `bIntTerm_symm`
* `tsum_speleersFunctional_mul_cardinalBasis_half`, `singlePanelQuasiInterp_eq_sum_bIntTerm`,
  `tsum_speleersFunctional_mul_cardinalBasis_half_eq_sum_bIntTerm`,
  `sum_bIntTerm_mul_eq_symm_fold`
* `singlePanelRule`, `singlePanelRule_def`, `singlePanelRule_apply`, `singlePanelRule_self`,
  `singlePanelRule_zero`, `singlePanelRule_add`, `singlePanelRule_smul`, `singlePanelRule_neg`,
  `singlePanelRule_sub`, `singlePanelRule_symm`, `singlePanelRule_eq_symm_fold`,
  `singlePanelRule_poly_eq_of_le`, `singlePanelRule_poly_eq`,
  `singlePanelRule_poly_eq_succ_of_even`, `sum_bIntTerm_eq_one`, `sum_bIntTerm_half_eq_half`,
  `singlePanelRule_const`, `singlePanelRule_p1_eq_trapezoidalRule`
* `bIntTerm_table_deg1`, `bIntTerm_table_deg2`, `bIntTerm_table_deg3`, `bIntTerm_table_deg4`,
  `bIntTerm_table_deg5`, `bIntTerm_table_decimals`, `speleersWeights_deg_six_seven`,
  `bIntTerm_table_deg6`, `bIntTerm_table_deg7`

## Source correspondence

`main.tex` (Section 2 and Subsection 2.1):
* Eqs. `\eqref{operatorQ}`, `\eqref{operadorL}`: `ruleQ`, `ruleL`, `ruleQ_poly_eq`.
* Table `\ref{tablaCs}`: `speleersWeights_table`.
* Eq. `\eqref{problema1}`: `kernelOmega`, `shiftedFun`, `cellAvg`,
  `integral_eq_integral_shiftedFun`, `integral_eq_mul_cellAvg_shiftedFun`,
  `integral_eq_mul_conv_kernelOmega`, `integral_eq_shifted_cellAvg`.
* Eq. `\eqref{equality}`, Theorem `\ref{prop1}`: `cellAvg_bspline_identity`, `prop1_even_coeff_eq`.
* Eqs. `\eqref{polynomial}`, `\eqref{aprox}`, `\eqref{integrationterms}`:
  `cellAvg_eq_bspline_sum_of_le`, `bIntTerm`, `singlePanelQuasiInterp_eq_sum_bIntTerm`,
  `singlePanelRule`, `singlePanelRule_poly_eq_of_le`, `singlePanelRule_p1_eq_trapezoidalRule`.
* Lemma `\ref{lema1}`: `bIntTerm_symm`, `sum_bIntTerm_eq_one`, `sum_bIntTerm_half_eq_half`.
* Table `\ref{tablaTs}`: `bIntTerm_table_deg1`–`bIntTerm_table_deg5`, `bIntTerm_table_decimals`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11469

open BSpline Polynomial Finset
open scoped Polynomial
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero

/-! ### 1. Quasi-Interpolation Operators, Kernel, and Cell-Average Setup -/

/-- Linear Speleers stencil functional `L_p` acting on `v : ℤ → ℝ`. -/
noncomputable def ruleL (p : ℕ) (v : ℤ → ℝ) : ℝ := BSpline.speleersLinear p v

/-- Definitional unfolding of `ruleL`. -/
theorem ruleL_def (p : ℕ) : ruleL p = fun v ↦ BSpline.speleersLinear p v := rfl

/-- Pointwise evaluation of `ruleL`. -/
@[simp, grind =] theorem ruleL_apply (p : ℕ) (v : ℤ → ℝ) :
    ruleL p v = BSpline.speleersLinear p v := rfl

/-- Additivity of `ruleL`. -/
theorem ruleL_add (p : ℕ) (v w : ℤ → ℝ) : ruleL p (v + w) = ruleL p v + ruleL p w :=
  BSpline.speleersLinear_add p v w

/-- Scalar homogeneity of `ruleL`. -/
theorem ruleL_smul (p : ℕ) (c : ℝ) (v : ℤ → ℝ) : ruleL p (c • v) = c * ruleL p v :=
  BSpline.speleersLinear_smul p c v

/-- Negation invariance of `ruleL`. -/
theorem ruleL_neg (p : ℕ) (v : ℤ → ℝ) : ruleL p (-v) = -ruleL p v := by
  rw [← neg_one_smul ℝ v, ruleL_smul]
  ring

/-- Subtraction linearity of `ruleL`. -/
theorem ruleL_sub (p : ℕ) (v w : ℤ → ℝ) : ruleL p (v - w) = ruleL p v - ruleL p w := by
  rw [sub_eq_add_neg, ruleL_add, ruleL_neg, sub_eq_add_neg]

/-- Reflection symmetry of `ruleL` induced by `BSpline.speleersWeight_neg`. -/
theorem ruleL_symm (p : ℕ) (v : ℤ → ℝ) : ruleL p (fun j ↦ v (-j)) = ruleL p v := by
  simp only [ruleL_apply, BSpline.speleersLinear_apply]
  refine Finset.sum_bij (fun j _ ↦ -j)
    (fun j hj ↦ (BSpline.neg_mem_speleersNodes_iff p j).mpr hj)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨-j, (BSpline.neg_mem_speleersNodes_iff p j).mpr hj, neg_neg j⟩)
    (fun j _ ↦ by rw [BSpline.speleersWeight_neg])

/-- Speleers B-spline quasi-interpolation operator `Q_p` at mesh step `h`. -/
noncomputable def ruleQ (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  BSpline.speleersQuasiInterp p f h x

/-- Definitional unfolding of `ruleQ`. -/
theorem ruleQ_def (p : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    ruleQ p f h = fun x ↦ BSpline.speleersQuasiInterp p f h x := rfl

/-- Pointwise evaluation of `ruleQ`. -/
@[simp, grind =] theorem ruleQ_apply (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    ruleQ p f h x = BSpline.speleersQuasiInterp p f h x := rfl

/-- Exact polynomial reproduction of `ruleQ` up to degree `p` whenever `h ≠ 0`. -/
theorem ruleQ_poly_eq (p : ℕ) {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]} (hP : P.natDegree ≤ p) (x : ℝ) :
    ruleQ p (fun t ↦ P.eval t) h x = P.eval x :=
  BSpline.speleersQuasiInterp_poly_eq p hh hP x

/-- Scaled box kernel `ω_{h₁}(x) = h₁⁻¹` on `[-h₁ / 2, h₁ / 2]` and `0` elsewhere. -/
noncomputable def kernelOmega (h₁ x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-h₁ / 2) (h₁ / 2) then h₁⁻¹ else 0

/-- Definitional unfolding of `kernelOmega`. -/
theorem kernelOmega_def (h₁ : ℝ) :
    kernelOmega h₁ = fun x ↦ if x ∈ Set.Icc (-h₁ / 2) (h₁ / 2) then h₁⁻¹ else 0 := rfl

/-- Pointwise evaluation of `kernelOmega`. -/
@[simp, grind =] theorem kernelOmega_apply (h₁ x : ℝ) :
    kernelOmega h₁ x = if x ∈ Set.Icc (-h₁ / 2) (h₁ / 2) then h₁⁻¹ else 0 := rfl

/-- Characteristic-function formula `ω_{h₁}(x) = h₁⁻¹ · χ_{[-1/2, 1/2]}(x / h₁)` for `0 < h₁`. -/
theorem kernelOmega_eq_indicator {h₁ x : ℝ} (hh : 0 < h₁) :
    kernelOmega h₁ x = h₁⁻¹ * (if x / h₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then 1 else 0) := by
  rw [kernelOmega_apply]
  have hmem : x ∈ Set.Icc (-h₁ / 2) (h₁ / 2) ↔ x / h₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    simp only [Set.mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases h1 : x ∈ Set.Icc (-h₁ / 2) (h₁ / 2)
  · rw [ite_eq_left h1, ite_eq_left (hmem.mp h1), mul_one]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hmem.mpr h)), mul_zero]

/-- Left-translated function `f^a(x) = f(x + a)`. -/
def shiftedFun (f : ℝ → ℝ) (a x : ℝ) : ℝ := f (x + a)

/-- Definitional unfolding of `shiftedFun`. -/
theorem shiftedFun_def (f : ℝ → ℝ) (a : ℝ) : shiftedFun f a = fun x ↦ f (x + a) := rfl

/-- Pointwise evaluation of `shiftedFun`. -/
@[simp, grind =] theorem shiftedFun_apply (f : ℝ → ℝ) (a x : ℝ) :
    shiftedFun f a x = f (x + a) := rfl

/-- Cell-average operator `f̄(x) = h⁻¹ ∫_{x - h/2}^{x + h/2} f(t) dt`. -/
noncomputable def cellAvg (f : ℝ → ℝ) (h x : ℝ) : ℝ := BSpline.cellAverage f h x

/-- Definitional unfolding of `cellAvg`. -/
theorem cellAvg_def (f : ℝ → ℝ) (h : ℝ) :
    cellAvg f h = fun x ↦ BSpline.cellAverage f h x := rfl

/-- Pointwise evaluation of `cellAvg`. -/
@[simp, grind =] theorem cellAvg_apply (f : ℝ → ℝ) (h x : ℝ) :
    cellAvg f h x = BSpline.cellAverage f h x := rfl

/-- Translation invariance of the interval integral onto `[0, b - a]`. -/
theorem integral_eq_integral_shiftedFun (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, f x = ∫ x in (0 : ℝ)..(b - a), shiftedFun f a x := by
  have h := intervalIntegral.integral_comp_add_right f a (a := (0 : ℝ)) (b := b - a)
  rw [zero_add, sub_add_cancel] at h
  exact h.symm

/-- Representation of `∫ x in a..b, f x` as `(b - a)` times the midpoint cell average of
`shiftedFun f a` whenever `a ≠ b`. -/
theorem integral_eq_mul_cellAvg_shiftedFun (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    ∫ x in a..b, f x = (b - a) * cellAvg (shiftedFun f a) (b - a) ((b - a) / 2) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [integral_eq_integral_shiftedFun, cellAvg_apply, BSpline.cellAverage_apply,
    show (b - a) / 2 - (b - a) / 2 = (0 : ℝ) by ring,
    show (b - a) / 2 + (b - a) / 2 = b - a by ring,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Convolution formula `cellAvg g h x = ∫ t, g(x - t) * kernelOmega h t` for `0 < h`. -/
theorem cellAvg_eq_conv_kernelOmega (g : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    cellAvg g h x = ∫ t : ℝ, g (x - t) * kernelOmega h t := by
  have hfun : (fun t : ℝ ↦ g (x - t) * kernelOmega h t) =
      Set.indicator (Set.Icc (-h / 2) (h / 2)) (fun t ↦ h⁻¹ * g (x - t)) := by
    ext t
    rw [kernelOmega_apply, Set.indicator_apply]
    split_ifs <;> ring
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -h / 2 ≤ h / 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left g x,
    show x - (-h / 2) = x + h / 2 by ring, cellAvg_apply, BSpline.cellAverage_apply]

/-- Bochner integrability of `t ↦ g(x - t) * kernelOmega h t` from interval integrability of `g`
on `[x - h/2, x + h/2]`. -/
theorem integrable_mul_kernelOmega (g : ℝ → ℝ) (h x : ℝ)
    (hg : IntervalIntegrable g volume (x - h / 2) (x + h / 2)) :
    MeasureTheory.Integrable (fun t : ℝ ↦ g (x - t) * kernelOmega h t) := by
  rcases lt_or_ge 0 h with hh | hle
  · have hfun : (fun t : ℝ ↦ g (x - t) * kernelOmega h t) =
        Set.indicator (Set.Icc (-h / 2) (h / 2)) (fun t ↦ h⁻¹ * g (x - t)) := by
      ext t
      rw [kernelOmega_apply, Set.indicator_apply]
      split_ifs <;> ring
    rw [hfun, MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    have hcomp : IntervalIntegrable (fun t : ℝ ↦ g (x - t)) volume (-h / 2) (h / 2) := by
      have h0 := hg.comp_sub_left x
      rw [show x - (x + h / 2) = -h / 2 by ring, show x - (x - h / 2) = h / 2 by ring] at h0
      exact h0.symm
    have hIcc : MeasureTheory.IntegrableOn (fun t : ℝ ↦ g (x - t))
        (Set.Icc (-h / 2) (h / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -h / 2 ≤ h / 2)).mp hcomp
    exact hIcc.const_mul h⁻¹
  · have hzero : (fun t : ℝ ↦ g (x - t) * kernelOmega h t) = 0 := by
      ext t
      rw [Pi.zero_apply, kernelOmega_apply]
      split_ifs with hmem
      · have heq0 : h = 0 := by linarith [hmem.1, hmem.2]
        simp [heq0]
      · ring
    rw [hzero]
    exact MeasureTheory.integrable_zero ℝ ℝ volume

/-- Convolution representation of `∫ x in a..b, f x` via `kernelOmega` for `a ≤ b`. -/
theorem integral_eq_mul_conv_kernelOmega (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, f x =
      (b - a) * ∫ t : ℝ, shiftedFun f a ((b - a) / 2 - t) * kernelOmega (b - a) t := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [integral_eq_mul_cellAvg_shiftedFun f hlt.ne,
      cellAvg_eq_conv_kernelOmega (shiftedFun f a) (sub_pos.mpr hlt) ((b - a) / 2)]

/-- Bochner integrability of the kernel-convolved integrand in `integral_eq_mul_conv_kernelOmega`.
-/
theorem integrable_shiftedFun_mul_kernelOmega {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ shiftedFun f a ((b - a) / 2 - t) * kernelOmega (b - a) t) := by
  refine integrable_mul_kernelOmega (shiftedFun f a) (b - a) ((b - a) / 2) ?_
  rw [show (b - a) / 2 - (b - a) / 2 = (0 : ℝ) by ring,
    show (b - a) / 2 + (b - a) / 2 = b - a by ring]
  have hcomp : IntervalIntegrable (fun x ↦ f (x + a)) volume 0 (b - a) := by
    simpa [zero_add, sub_add_cancel] using hf.comp_add_right a
  exact hcomp

/-- Combined integral, cell-average, and convolution identities for `a < b`. -/
theorem integral_eq_shifted_cellAvg (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, f x = ∫ x in (0 : ℝ)..(b - a), shiftedFun f a x ∧
      ∫ x in a..b, f x = (b - a) * cellAvg (shiftedFun f a) (b - a) ((b - a) / 2) ∧
      ∫ x in a..b, f x =
        (b - a) * ∫ t : ℝ, shiftedFun f a ((b - a) / 2 - t) * kernelOmega (b - a) t :=
  ⟨integral_eq_integral_shiftedFun f a b,
    integral_eq_mul_cellAvg_shiftedFun f hab.ne,
    integral_eq_mul_conv_kernelOmega f hab.le⟩

/-! ### 2. Speleers Weights, Cell-Average Identity, and Even-Degree Theorem -/

/-- Exact rational Speleers weights `c_{p, j}` for `p ∈ {1, ..., 5}` and reflection symmetry
`c_{p, -j} = c_{p, j}`. -/
theorem speleersWeights_table :
    BSpline.speleersWeight 1 0 = 1 ∧
      BSpline.speleersWeight 2 0 = 5 / 4 ∧ BSpline.speleersWeight 2 1 = -1 / 8 ∧
      BSpline.speleersWeight 3 0 = 4 / 3 ∧ BSpline.speleersWeight 3 1 = -1 / 6 ∧
      BSpline.speleersWeight 4 0 = 319 / 192 ∧ BSpline.speleersWeight 4 1 = -107 / 288 ∧
      BSpline.speleersWeight 4 2 = 47 / 1152 ∧
      BSpline.speleersWeight 5 0 = 73 / 40 ∧ BSpline.speleersWeight 5 1 = -7 / 15 ∧
      BSpline.speleersWeight 5 2 = 13 / 240 ∧
      (∀ (p : ℕ) (j : ℤ), BSpline.speleersWeight p (-j) = BSpline.speleersWeight p j) :=
  ⟨BSpline.speleersWeight_low_deg.1,
    BSpline.speleersWeight_low_deg.2.1,
    BSpline.speleersWeight_low_deg.2.2.1,
    BSpline.speleersWeight_low_deg.2.2.2.1,
    BSpline.speleersWeight_low_deg.2.2.2.2,
    BSpline.speleersWeight_deg_four_five.1,
    BSpline.speleersWeight_deg_four_five.2.1,
    BSpline.speleersWeight_deg_four_five.2.2.1,
    BSpline.speleersWeight_deg_four_five.2.2.2.1,
    BSpline.speleersWeight_deg_four_five.2.2.2.2.1,
    BSpline.speleersWeight_deg_four_five.2.2.2.2.2,
    BSpline.speleersWeight_neg⟩

/-- Cell-average cardinal B-spline identity relating `ruleQ (p + 1)` on cell averages to point
evaluations of `P` of degree at most `p`. -/
theorem cellAvg_bspline_identity (p : ℕ) {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]} (hP : P.natDegree ≤ p)
    (x : ℝ) :
    ruleQ (p + 1) (cellAvg (fun t ↦ P.eval t) h) h x =
      ∑' n : ℤ, BSpline.speleersFunctional p (fun t ↦ P.eval t) h n *
        BSpline.cardinalBasis (p + 1) (x / h - (n : ℝ)) :=
  BSpline.speleersQuasiInterp_succ_cellAverage_eq p hh hP x

/-- Even-degree coefficient preservation: for even `p` and `P.natDegree ≤ p + 1`, the degree-`p+1`
Speleers coefficients of `cellAvg P h` equal the degree-`p` Speleers coefficients of `P`. -/
theorem prop1_even_coeff_eq {p : ℕ} (hp : Even p) {h : ℝ} (hh : h ≠ 0) (n : ℤ) {P : ℝ[X]}
    (hP : P.natDegree ≤ p + 1) :
    BSpline.speleersFunctional (p + 1) (cellAvg (fun t ↦ P.eval t) h) h n =
      BSpline.speleersFunctional p (fun t ↦ P.eval t) h n :=
  BSpline.speleersFunctional_succ_cellAverage_eq_of_even hp hh n hP

/-- Exact cell-average B-spline representation of `cellAvg P h` for every polynomial `P` of
degree at most `2 * (p / 2) + 1`. -/
theorem cellAvg_eq_bspline_sum_of_le (p : ℕ) {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * (p / 2) + 1) (x : ℝ) :
    cellAvg (fun t ↦ P.eval t) h x =
      ∑' n : ℤ, BSpline.speleersFunctional p (fun t ↦ P.eval t) h n *
        BSpline.cardinalBasis (p + 1) (x / h - (n : ℝ)) := by
  have hrepro : cellAvg (fun t ↦ P.eval t) h x =
      ruleQ (p + 1) (cellAvg (fun t ↦ P.eval t) h) h x := by
    have hdeg : (BSpline.cellAveragePoly P h).natDegree ≤ p + 1 :=
      (BSpline.natDegree_cellAveragePoly_le P h).trans (hP.trans (by omega))
    have hq := ruleQ_poly_eq (p + 1) hh hdeg x
    rw [show (fun t ↦ (BSpline.cellAveragePoly P h).eval t) = cellAvg (fun t ↦ P.eval t) h from
        funext fun t ↦ BSpline.eval_cellAveragePoly P hh t,
      BSpline.eval_cellAveragePoly P hh x] at hq
    exact hq.symm
  rw [hrepro]
  rcases Nat.even_or_odd p with hp | hp
  · have hP' : P.natDegree ≤ p + 1 := hP.trans (by
      rcases hp with ⟨m, rfl⟩
      omega)
    rw [ruleQ_apply, BSpline.speleersQuasiInterp_apply]
    congr 1
    ext n
    rw [prop1_even_coeff_eq hp hh n hP']
  · have hP' : P.natDegree ≤ p := hP.trans (by
      rcases hp with ⟨m, rfl⟩
      omega)
    exact cellAvg_bspline_identity p hh hP' x

/-! ### 3. B-Integration Terms and Single-Panel Quadrature Rule -/

/-- B-integration weight `τ_{p, j}` for degree `p` and stencil index `j : ℤ`. -/
noncomputable def bIntTerm (p : ℕ) (j : ℤ) : ℝ :=
  ∑ r ∈ Finset.Icc (j - 1 - ((p / 2 : ℕ) : ℤ)) (j + ((p / 2 : ℕ) : ℤ)),
    BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2)

/-- Definitional unfolding of `bIntTerm`. -/
theorem bIntTerm_def (p : ℕ) :
    bIntTerm p = fun j ↦
      ∑ r ∈ Finset.Icc (j - 1 - ((p / 2 : ℕ) : ℤ)) (j + ((p / 2 : ℕ) : ℤ)),
        BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2) :=
  rfl

/-- Pointwise evaluation of `bIntTerm`. -/
@[simp, grind =] theorem bIntTerm_apply (p : ℕ) (j : ℤ) :
    bIntTerm p j =
      ∑ r ∈ Finset.Icc (j - 1 - ((p / 2 : ℕ) : ℤ)) (j + ((p / 2 : ℕ) : ℤ)),
        BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2) :=
  rfl

private lemma cardinalBasis_succ_half_sub_eq_zero {p : ℕ} {n : ℤ}
    (hn : n ∉ Finset.Icc (-((p / 2 : ℕ) : ℤ)) (((p / 2 : ℕ) : ℤ) + 1)) :
    BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) = 0 := by
  by_contra hne
  have hmem := BSpline.mem_Ico_of_cardinalBasis_ne_zero hne
  have hend := (BSpline.cardinalBasis_eq_zero_endpoints (Nat.succ_pos p)).2
  have hneq : 1 / 2 - (n : ℝ) ≠ -(((p + 1 : ℕ) : ℝ) + 1) / 2 := by
    intro heq
    rw [heq, neg_div] at hne
    exact hne (by convert hend using 2)
  have hlt1 : -(((p + 1 : ℕ) : ℝ) + 1) / 2 < 1 / 2 - (n : ℝ) := by
    have hm1 : -(((p + 1 : ℕ) : ℝ) + 1) / 2 ≤ 1 / 2 - (n : ℝ) := by
      rw [neg_div]
      exact hmem.1
    exact lt_of_le_of_ne hm1 hneq.symm
  have hlt2 : 1 / 2 - (n : ℝ) < (((p + 1 : ℕ) : ℝ) + 1) / 2 := hmem.2
  let k : ℕ := p / 2
  have hp_le : (p : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    exact_mod_cast (show p ≤ 2 * k + 1 by omega)
  have hn1 : (-(k : ℤ) - 1 : ℤ) < n := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast at hlt1 hlt2 ⊢
    linarith
  have hn2 : n < ((k : ℤ) + 2 : ℤ) := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast at hlt1 hlt2 ⊢
    linarith
  exact hn (Finset.mem_Icc.mpr ⟨by change -(k : ℤ) ≤ n; omega, by change n ≤ (k : ℤ) + 1; omega⟩)

/-- Rewriting `bIntTerm p j` as a sum over the symmetric Speleers stencil
`BSpline.speleersNodes p`. -/
theorem bIntTerm_eq_sum_speleersNodes (p : ℕ) (j : ℤ) :
    bIntTerm p j = ∑ r ∈ BSpline.speleersNodes p,
      BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2) := by
  let k : ℤ := ((p / 2 : ℕ) : ℤ)
  let A : Finset ℤ := Finset.Icc (j - 1 - k) (j + k)
  let B : Finset ℤ := BSpline.speleersNodes p
  let f : ℤ → ℝ := fun r ↦
    BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2)
  have h1 : ∑ r ∈ A, f r = ∑ r ∈ A ∩ B, f r := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun r hr hnot ↦ ?_
    have hrB : r ∉ B := fun hb ↦ hnot (Finset.mem_inter.mpr ⟨hr, hb⟩)
    simp only [f, BSpline.speleersWeight_apply]
    rw [ite_eq_right hrB, zero_mul]
  have h2 : ∑ r ∈ B, f r = ∑ r ∈ A ∩ B, f r := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun r hr hnot ↦ ?_
    have hrA : r ∉ A := fun ha ↦ hnot (Finset.mem_inter.mpr ⟨ha, hr⟩)
    have hjr : j - r ∉ Finset.Icc (-k) (k + 1) := by
      intro hmem
      rw [Finset.mem_Icc] at hmem
      exact hrA (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcb : BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2) = 0 := by
      rw [show (r : ℝ) - (j : ℝ) + 1 / 2 = 1 / 2 - ((j - r : ℤ) : ℝ) by push_cast; ring]
      exact cardinalBasis_succ_half_sub_eq_zero hjr
    simp only [f, hcb, mul_zero]
  rw [bIntTerm_apply]
  exact h1.trans h2.symm

/-- Vanishing of `bIntTerm p j` for indices `j < -2 * ⌊p / 2⌋`. -/
theorem bIntTerm_eq_zero_of_lt {p : ℕ} {j : ℤ} (hj : j < -(2 * ((p / 2 : ℕ) : ℤ))) :
    bIntTerm p j = 0 := by
  rw [bIntTerm_eq_sum_speleersNodes]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [BSpline.mem_speleersNodes] at hr
  have hjr : j - r ∉ Finset.Icc (-((p / 2 : ℕ) : ℤ)) (((p / 2 : ℕ) : ℤ) + 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [show (r : ℝ) - (j : ℝ) + 1 / 2 = 1 / 2 - ((j - r : ℤ) : ℝ) by push_cast; ring,
    cardinalBasis_succ_half_sub_eq_zero hjr, mul_zero]

/-- Vanishing of `bIntTerm p j` for indices `2 * ⌊p / 2⌋ + 1 < j`. -/
theorem bIntTerm_eq_zero_of_gt {p : ℕ} {j : ℤ} (hj : 2 * ((p / 2 : ℕ) : ℤ) + 1 < j) :
    bIntTerm p j = 0 := by
  rw [bIntTerm_eq_sum_speleersNodes]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [BSpline.mem_speleersNodes] at hr
  have hjr : j - r ∉ Finset.Icc (-((p / 2 : ℕ) : ℤ)) (((p / 2 : ℕ) : ℤ) + 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [show (r : ℝ) - (j : ℝ) + 1 / 2 = 1 / 2 - ((j - r : ℤ) : ℝ) by push_cast; ring,
    cardinalBasis_succ_half_sub_eq_zero hjr, mul_zero]

/-- Compact support of `bIntTerm p` inside `Finset.Icc (-2 * ⌊p / 2⌋) (2 * ⌊p / 2⌋ + 1)`. -/
theorem bIntTerm_eq_zero_of_not_mem_Icc {p : ℕ} {j : ℤ}
    (hj : j ∉ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1)) :
    bIntTerm p j = 0 := by
  rw [Finset.mem_Icc] at hj
  rcases not_and_or.mp hj with hlt | hgt
  · exact bIntTerm_eq_zero_of_lt (by omega)
  · exact bIntTerm_eq_zero_of_gt (by omega)

/-- Reflection symmetry `τ_{p, 1 - j} = τ_{p, j}` of the B-integration weights. -/
theorem bIntTerm_symm (p : ℕ) (j : ℤ) : bIntTerm p (1 - j) = bIntTerm p j := by
  rw [bIntTerm_eq_sum_speleersNodes, bIntTerm_eq_sum_speleersNodes]
  refine Finset.sum_bij (fun r _ ↦ -r)
    (fun r hr ↦ (BSpline.neg_mem_speleersNodes_iff p r).mpr hr)
    (fun _ _ _ _ h ↦ by omega)
    (fun r hr ↦ ⟨-r, (BSpline.neg_mem_speleersNodes_iff p r).mpr hr, neg_neg r⟩)
    (fun r _ ↦ ?_)
  rw [BSpline.speleersWeight_neg,
    show (r : ℝ) - ((1 - j : ℤ) : ℝ) + 1 / 2 = -(((-r : ℤ) : ℝ) - (j : ℝ) + 1 / 2) by
      push_cast; ring,
    BSpline.cardinalBasis_succ_neg]

/-- Finite localization of `∑' n : ℤ, L_{p,h}(g)_n M_{p+2}(1/2 - n)` to
`Finset.Icc (-⌊p / 2⌋) (⌊p / 2⌋ + 1)`. -/
theorem tsum_speleersFunctional_mul_cardinalBasis_half (p : ℕ) (g : ℝ → ℝ) (h : ℝ) :
    ∑' n : ℤ, BSpline.speleersFunctional p g h n *
        BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) =
      ∑ n ∈ Finset.Icc (-((p / 2 : ℕ) : ℤ)) (((p / 2 : ℕ) : ℤ) + 1),
        BSpline.speleersFunctional p g h n *
          BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [cardinalBasis_succ_half_sub_eq_zero hn, mul_zero]

/-- Algebraic rearrangement collecting the quasi-interpolant sum at `x = h / 2` into
B-integration weights `bIntTerm p j` evaluated at grid points `j * h`. -/
theorem singlePanelQuasiInterp_eq_sum_bIntTerm (p : ℕ) (g : ℝ → ℝ) (h : ℝ) :
    ∑ n ∈ Finset.Icc (-((p / 2 : ℕ) : ℤ)) (((p / 2 : ℕ) : ℤ) + 1),
        BSpline.speleersFunctional p g h n * BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) =
      ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        bIntTerm p j * g ((j : ℝ) * h) := by
  let k : ℤ := ((p / 2 : ℕ) : ℤ)
  simp_rw [BSpline.speleersFunctional_apply, BSpline.speleersLinear_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ BSpline.speleersNodes p,
      ∑ n ∈ Finset.Icc (-k) (k + 1),
        BSpline.speleersWeight p r * g (((n + r : ℤ) : ℝ) * h) *
          BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) =
      ∑ j ∈ Finset.Icc (-2 * k) (2 * k + 1),
        BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2) *
          g ((j : ℝ) * h) := by
    intro r hr
    rw [BSpline.mem_speleersNodes] at hr
    have hshift :
        ∑ n ∈ Finset.Icc (-k) (k + 1),
          BSpline.speleersWeight p r * g (((n + r : ℤ) : ℝ) * h) *
            BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) =
        ∑ j ∈ Finset.Icc (-k + r) (k + 1 + r),
          BSpline.speleersWeight p r * BSpline.cardinalBasis (p + 1) ((r : ℝ) - (j : ℝ) + 1 / 2) *
            g ((j : ℝ) * h) := by
      refine Finset.sum_bij (fun n _ ↦ n + r)
        (fun n hn ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega))
        (fun _ _ _ _ heq ↦ by omega)
        (fun j hj ↦ ⟨j - r, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
        (fun n _ ↦ ?_)
      rw [show (r : ℝ) - ((n + r : ℤ) : ℝ) + 1 / 2 = 1 / 2 - (n : ℝ) by push_cast; ring]
      ring
    rw [hshift]
    refine Finset.sum_subset (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj ⊢
        omega)
      fun j _ hjnot ↦ ?_
    have hjr : j - r ∉ Finset.Icc (-k) (k + 1) := by
      intro hmem
      rw [Finset.mem_Icc] at hmem
      exact hjnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show (r : ℝ) - (j : ℝ) + 1 / 2 = 1 / 2 - ((j - r : ℤ) : ℝ) by push_cast; ring,
      cardinalBasis_succ_half_sub_eq_zero hjr, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bIntTerm_eq_sum_speleersNodes, Finset.sum_mul]

/-- Infinite-sum form of `singlePanelQuasiInterp_eq_sum_bIntTerm`. -/
theorem tsum_speleersFunctional_mul_cardinalBasis_half_eq_sum_bIntTerm (p : ℕ) (g : ℝ → ℝ)
    (h : ℝ) :
    ∑' n : ℤ, BSpline.speleersFunctional p g h n *
        BSpline.cardinalBasis (p + 1) (1 / 2 - (n : ℝ)) =
      ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        bIntTerm p j * g ((j : ℝ) * h) :=
  (tsum_speleersFunctional_mul_cardinalBasis_half p g h).trans
    (singlePanelQuasiInterp_eq_sum_bIntTerm p g h)

/-- Symmetric pairing of positive and nonpositive stencil nodes using `bIntTerm_symm`. -/
theorem sum_bIntTerm_mul_eq_symm_fold (p : ℕ) (g : ℝ → ℝ) (h : ℝ) :
    ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        bIntTerm p j * g ((j : ℝ) * h) =
      ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) 0,
        bIntTerm p j * (g ((j : ℝ) * h) + g ((1 - (j : ℝ)) * h)) := by
  let k : ℤ := ((p / 2 : ℕ) : ℤ)
  have hsplit : Finset.Icc (-2 * k) (2 * k + 1) =
      Finset.Icc (-2 * k) 0 ∪ Finset.Icc 1 (2 * k + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-2 * k) 0) (Finset.Icc 1 (2 * k + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2
    omega
  have hpos : ∑ j ∈ Finset.Icc 1 (2 * k + 1), bIntTerm p j * g ((j : ℝ) * h) =
      ∑ j ∈ Finset.Icc (-2 * k) 0, bIntTerm p j * g ((1 - (j : ℝ)) * h) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ 1 - j)
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨1 - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
      (fun j _ ↦ ?_)
    rw [bIntTerm_symm, Int.cast_sub, Int.cast_one]
  change ∑ j ∈ Finset.Icc (-2 * k) (2 * k + 1), bIntTerm p j * g ((j : ℝ) * h) =
    ∑ j ∈ Finset.Icc (-2 * k) 0, bIntTerm p j * (g ((j : ℝ) * h) + g ((1 - (j : ℝ)) * h))
  rw [hsplit, Finset.sum_union hdisj, hpos, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Single-panel degree-`p` B-spline quadrature rule on `[a, b]`. -/
noncomputable def singlePanelRule (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) * ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
    bIntTerm p j * f (a + (j : ℝ) * (b - a))

/-- Definitional unfolding of `singlePanelRule`. -/
theorem singlePanelRule_def (p : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    singlePanelRule p f a = fun b ↦
      (b - a) * ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        bIntTerm p j * f (a + (j : ℝ) * (b - a)) := rfl

/-- Pointwise evaluation of `singlePanelRule`. -/
@[simp, grind =] theorem singlePanelRule_apply (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p f a b =
      (b - a) * ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        bIntTerm p j * f (a + (j : ℝ) * (b - a)) := rfl

/-- Vanishing of `singlePanelRule` on degenerate intervals `[a, a]`. -/
theorem singlePanelRule_self (p : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    singlePanelRule p f a a = 0 := by
  simp [singlePanelRule_apply]

/-- Vanishing of `singlePanelRule` on the zero function. -/
theorem singlePanelRule_zero (p : ℕ) (a b : ℝ) :
    singlePanelRule p 0 a b = 0 := by
  simp [singlePanelRule_apply]

/-- Additivity of `singlePanelRule`. -/
theorem singlePanelRule_add (p : ℕ) (f g : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p (fun x ↦ f x + g x) a b =
      singlePanelRule p f a b + singlePanelRule p g a b := by
  simp only [singlePanelRule_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `singlePanelRule`. -/
theorem singlePanelRule_smul (p : ℕ) (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p (fun x ↦ c * f x) a b = c * singlePanelRule p f a b := by
  simp only [singlePanelRule_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation linearity of `singlePanelRule`. -/
theorem singlePanelRule_neg (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p (fun x ↦ -f x) a b = -singlePanelRule p f a b := by
  simp only [singlePanelRule_apply, mul_neg, Finset.sum_neg_distrib]

/-- Subtraction linearity of `singlePanelRule`. -/
theorem singlePanelRule_sub (p : ℕ) (f g : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p (fun x ↦ f x - g x) a b =
      singlePanelRule p f a b - singlePanelRule p g a b := by
  simp only [singlePanelRule_apply, mul_sub, Finset.sum_sub_distrib]

/-- Antisymmetry of `singlePanelRule` under reversing endpoints `a` and `b`. -/
theorem singlePanelRule_symm (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p f a b = -singlePanelRule p f b a := by
  rw [singlePanelRule_apply, singlePanelRule_apply, ← neg_mul, show -(a - b) = b - a by ring]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ 1 - j)
    (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun _ _ _ _ heq ↦ by omega)
    (fun j hj ↦ ⟨1 - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
    (fun j _ ↦ ?_)
  rw [bIntTerm_symm, Int.cast_sub, Int.cast_one]
  congr 2
  ring

/-- Symmetric folded expression for `singlePanelRule`. -/
theorem singlePanelRule_eq_symm_fold (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule p f a b =
      (b - a) * ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) 0,
        bIntTerm p j * (f (a + (j : ℝ) * (b - a)) + f (a + (1 - (j : ℝ)) * (b - a))) := by
  rw [singlePanelRule_apply]
  congr 1
  simpa [shiftedFun_apply, add_comm] using
    sum_bIntTerm_mul_eq_symm_fold p (shiftedFun f a) (b - a)

/-- Exactness of `singlePanelRule p` for all polynomials of degree at most `2 * ⌊p / 2⌋ + 1`. -/
theorem singlePanelRule_poly_eq_of_le (p : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * (p / 2) + 1)
    (a b : ℝ) :
    singlePanelRule p (fun t ↦ P.eval t) a b = ∫ x in a..b, P.eval x := by
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let Pa : ℝ[X] := P.comp (X + C a)
    have hPa_deg : Pa.natDegree ≤ 2 * (p / 2) + 1 :=
      natDegree_comp_le.trans (by simpa [natDegree_X_add_C] using hP)
    have hPa_eval : (fun t : ℝ ↦ Pa.eval t) = shiftedFun (fun t ↦ P.eval t) a := by
      ext t
      simp [Pa, shiftedFun_apply]
    rw [integral_eq_mul_cellAvg_shiftedFun _ hab, ← hPa_eval,
      cellAvg_eq_bspline_sum_of_le p hne hPa_deg ((b - a) / 2),
      show ((b - a) / 2) / (b - a) = 1 / 2 by field_simp [hne],
      tsum_speleersFunctional_mul_cardinalBasis_half_eq_sum_bIntTerm]
    rw [singlePanelRule_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pa, add_comm]

/-- Exactness of `singlePanelRule p` for all polynomials of degree at most `p`. -/
theorem singlePanelRule_poly_eq (p : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ p) (a b : ℝ) :
    singlePanelRule p (fun t ↦ P.eval t) a b = ∫ x in a..b, P.eval x :=
  singlePanelRule_poly_eq_of_le p (hP.trans (by omega)) a b

/-- Extra-degree polynomial exactness (`deg ≤ p + 1`) of `singlePanelRule p` for even `p`. -/
theorem singlePanelRule_poly_eq_succ_of_even {p : ℕ} (hp : Even p) {P : ℝ[X]}
    (hP : P.natDegree ≤ p + 1) (a b : ℝ) :
    singlePanelRule p (fun t ↦ P.eval t) a b = ∫ x in a..b, P.eval x :=
  singlePanelRule_poly_eq_of_le p (hP.trans (by rcases hp with ⟨m, rfl⟩; omega)) a b

/-- Partition-of-unity sum `∑_{j = -2⌊p/2⌋}^{2⌊p/2⌋ + 1} τ_{p, j} = 1`. -/
theorem sum_bIntTerm_eq_one (p : ℕ) :
    ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1), bIntTerm p j = 1 := by
  have h := singlePanelRule_poly_eq p (P := (1 : ℝ[X])) (by simp) 0 1
  simpa [singlePanelRule_apply] using h

/-- Half-stencil sum `∑_{j = -2⌊p/2⌋}^{0} τ_{p, j} = 1 / 2`. -/
theorem sum_bIntTerm_half_eq_half (p : ℕ) :
    ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) 0, bIntTerm p j = 1 / 2 := by
  have h := sum_bIntTerm_mul_eq_symm_fold p (fun _ ↦ (1 : ℝ)) 1
  simp only [mul_one] at h
  rw [sum_bIntTerm_eq_one] at h
  have h2 : 2 * ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) 0, bIntTerm p j = 1 := by
    calc
      2 * ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) 0, bIntTerm p j
          = ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) 0, bIntTerm p j * (1 + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := h.symm
  linarith

/-- Exactness of `singlePanelRule` on constant functions. -/
theorem singlePanelRule_const (p : ℕ) (c a b : ℝ) :
    singlePanelRule p (fun _ ↦ c) a b = (b - a) * c := by
  rw [singlePanelRule_apply, ← Finset.sum_mul, sum_bIntTerm_eq_one, one_mul, mul_comm]

/-! ### 4. Exact Values of `bIntTerm` for Degrees `1` to `5` and Trapezoidal Recovery -/

private lemma cbh6 (x nx val : ℝ) (hnx : nx = -x)
    (h : ((5 + 1 : ℕ).factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (5 + 3), (-1 : ℝ) ^ j *
      (((5 + 2).choose j : ℕ) : ℝ) * (max 0 (x + ((5 : ℝ) + 2) / 2 - (j : ℝ))) ^ (5 + 1) =
      val) :
    BSpline.cardinalBasis 6 x = val ∧ BSpline.cardinalBasis 6 nx = val :=
  have heq : BSpline.cardinalBasis 6 x = val :=
    (BSpline.cardinalBasis_succ_eq_truncated_powers 5 x).trans h
  ⟨heq, by rw [hnx, BSpline.cardinalBasis_succ_neg 5 x, heq]⟩

private lemma cardinalBasis_six_half :
    BSpline.cardinalBasis 6 (1 / 2) = 151 / 360 ∧
      BSpline.cardinalBasis 6 (-1 / 2) = 151 / 360 ∧
      BSpline.cardinalBasis 6 (3 / 2) = 19 / 240 ∧
      BSpline.cardinalBasis 6 (-3 / 2) = 19 / 240 ∧
      BSpline.cardinalBasis 6 (5 / 2) = 1 / 720 ∧
      BSpline.cardinalBasis 6 (-5 / 2) = 1 / 720 :=
  have h1 := cbh6 (1 / 2) (-1 / 2) (151 / 360) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h3 := cbh6 (3 / 2) (-3 / 2) (19 / 240) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h5 := cbh6 (5 / 2) (-5 / 2) (1 / 720) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  ⟨h1.1, h1.2, h3.1, h3.2, h5.1, h5.2⟩

/-- Exact B-integration terms for `p = 1`: `τ_{1, 0} = τ_{1, 1} = 1 / 2`. -/
theorem bIntTerm_table_deg1 : bIntTerm 1 0 = 1 / 2 ∧ bIntTerm 1 1 = 1 / 2 := by
  have h0 : bIntTerm 1 0 = 1 / 2 := by
    rw [bIntTerm_eq_sum_speleersNodes, show BSpline.speleersNodes 1 = {0} by decide,
      Finset.sum_singleton, speleersWeights_table.1]
    simp only [Int.cast_zero, sub_zero, zero_add, one_mul]
    exact BSpline.cardinalBasis_two_half.1
  exact ⟨h0, by rw [show (1 : ℤ) = 1 - 0 by norm_num, bIntTerm_symm, h0]⟩

/-- For `p = 1`, `singlePanelRule 1` coincides identically with `intervalIntegral.trapezoidalRule`.
-/
theorem singlePanelRule_p1_eq_trapezoidalRule (f : ℝ → ℝ) (a b : ℝ) :
    singlePanelRule 1 f a b = intervalIntegral.trapezoidalRule f a b := by
  rw [singlePanelRule_apply, intervalIntegral.trapezoidalRule_def,
    show Finset.Icc (-2 * ((1 / 2 : ℕ) : ℤ)) (2 * ((1 / 2 : ℕ) : ℤ) + 1) = {0, 1} by decide,
    Finset.sum_pair (by decide), bIntTerm_table_deg1.1, bIntTerm_table_deg1.2]
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, add_sub_cancel]
  ring

/-- Exact B-integration terms for `p = 2`: `τ_{2, 0} = 103 / 192`, `τ_{2, -1} = -13 / 384`,
`τ_{2, -2} = -1 / 384`. -/
theorem bIntTerm_table_deg2 :
    bIntTerm 2 0 = 103 / 192 ∧ bIntTerm 2 (-1) = -13 / 384 ∧ bIntTerm 2 (-2) = -1 / 384 := by
  have hS : BSpline.speleersNodes 2 = {-1, 0, 1} := by decide
  have hw0 := speleersWeights_table.2.1
  have hw1 := speleersWeights_table.2.2.1
  have hwm1 : BSpline.speleersWeight 2 (-1) = -1 / 8 := by rw [BSpline.speleersWeight_neg, hw1]
  have hb := BSpline.cardinalBasis_three_half
  have hbm1 : BSpline.cardinalBasis 3 (-(1 / 2)) = 23 / 48 := by
    rw [BSpline.cardinalBasis_succ_neg]; exact hb.1
  have hbz1 : BSpline.cardinalBasis 3 (5 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 3 (by norm_num)
  have hbz2 : BSpline.cardinalBasis 3 (7 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 3 (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [bIntTerm_eq_sum_speleersNodes, hS, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
      rw [hw0, hw1, hwm1]
      norm_num [hb.1, hb.2.2.1, hbm1, hbz1, hbz2]

/-- Exact B-integration terms for `p = 3`: `τ_{3, 0} = 19 / 36`, `τ_{3, -1} = -1 / 48`,
`τ_{3, -2} = -1 / 144`. -/
theorem bIntTerm_table_deg3 :
    bIntTerm 3 0 = 19 / 36 ∧ bIntTerm 3 (-1) = -1 / 48 ∧ bIntTerm 3 (-2) = -1 / 144 := by
  have hS : BSpline.speleersNodes 3 = {-1, 0, 1} := by decide
  have hw0 := speleersWeights_table.2.2.2.1
  have hw1 := speleersWeights_table.2.2.2.2.1
  have hwm1 : BSpline.speleersWeight 3 (-1) = -1 / 6 := by rw [BSpline.speleersWeight_neg, hw1]
  have hb := BSpline.cardinalBasis_four_half
  have hbm1 : BSpline.cardinalBasis 4 (-(1 / 2)) = 11 / 24 := by
    rw [BSpline.cardinalBasis_succ_neg]; exact hb.1
  have hbz1 : BSpline.cardinalBasis 4 (5 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 4 (by norm_num)
  have hbz2 : BSpline.cardinalBasis 4 (7 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 4 (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [bIntTerm_eq_sum_speleersNodes, hS, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
      rw [hw0, hw1, hwm1]
      norm_num [hb.1, hb.2.2.1, hbm1, hbz1, hbz2]

/-- Exact rational B-integration terms for `p = 4` (`j = 0, -1, -2, -3, -4`). -/
theorem bIntTerm_table_deg4 :
    bIntTerm 4 0 = 1204601 / 2211840 ∧
      bIntTerm 4 (-1) = -46913 / 1105920 ∧
      bIntTerm 4 (-2) = -5117 / 1105920 ∧
      bIntTerm 4 (-3) = 10711 / 4423680 ∧
      bIntTerm 4 (-4) = 47 / 4423680 := by
  have hS : BSpline.speleersNodes 4 = {-2, -1, 0, 1, 2} := by decide
  have hw0 := speleersWeights_table.2.2.2.2.2.1
  have hw1 := speleersWeights_table.2.2.2.2.2.2.1
  have hw2 := speleersWeights_table.2.2.2.2.2.2.2.1
  have hwm1 : BSpline.speleersWeight 4 (-1) = -107 / 288 := by
    rw [BSpline.speleersWeight_neg, hw1]
  have hwm2 : BSpline.speleersWeight 4 (-2) = 47 / 1152 := by
    rw [BSpline.speleersWeight_neg, hw2]
  have hb := BSpline.cardinalBasis_five_half
  have hbm1 : BSpline.cardinalBasis 5 (-(1 / 2)) = 841 / 1920 := by
    rw [BSpline.cardinalBasis_succ_neg]; exact hb.1
  have hbm3 : BSpline.cardinalBasis 5 (-(3 / 2)) = 79 / 1280 := by
    rw [BSpline.cardinalBasis_succ_neg]; exact hb.2.2.1
  have hz7 : BSpline.cardinalBasis 5 (7 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 5 (by norm_num)
  have hz9 : BSpline.cardinalBasis 5 (9 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 5 (by norm_num)
  have hz11 : BSpline.cardinalBasis 5 (11 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 5 (by norm_num)
  have hz13 : BSpline.cardinalBasis 5 (13 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 5 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [bIntTerm_eq_sum_speleersNodes, hS, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      rw [hw0, hw1, hw2, hwm1, hwm2]
      norm_num [hb.1, hb.2.2.1, hb.2.2.2.2.1, hbm1, hbm3, hz7, hz9, hz11, hz13]

/-- Exact rational B-integration terms for `p = 5` (`j = 0, -1, -2, -3, -4`). -/
theorem bIntTerm_table_deg5 :
    bIntTerm 5 0 = 46411 / 86400 ∧
      bIntTerm 5 (-1) = -1261 / 43200 ∧
      bIntTerm 5 (-2) = -101 / 8640 ∧
      bIntTerm 5 (-3) = 629 / 172800 ∧
      bIntTerm 5 (-4) = 13 / 172800 := by
  have hS : BSpline.speleersNodes 5 = {-2, -1, 0, 1, 2} := by decide
  have hw0 := speleersWeights_table.2.2.2.2.2.2.2.2.1
  have hw1 := speleersWeights_table.2.2.2.2.2.2.2.2.2.1
  have hw2 := speleersWeights_table.2.2.2.2.2.2.2.2.2.2.1
  have hwm1 : BSpline.speleersWeight 5 (-1) = -7 / 15 := by
    rw [BSpline.speleersWeight_neg, hw1]
  have hwm2 : BSpline.speleersWeight 5 (-2) = 13 / 240 := by
    rw [BSpline.speleersWeight_neg, hw2]
  have hb := cardinalBasis_six_half
  have hbm1 : BSpline.cardinalBasis 6 (-(1 / 2)) = 151 / 360 := by
    rw [BSpline.cardinalBasis_succ_neg]; exact hb.1
  have hbm3 : BSpline.cardinalBasis 6 (-(3 / 2)) = 19 / 240 := by
    rw [BSpline.cardinalBasis_succ_neg]; exact hb.2.2.1
  have hz7 : BSpline.cardinalBasis 6 (7 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 6 (by norm_num)
  have hz9 : BSpline.cardinalBasis 6 (9 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 6 (by norm_num)
  have hz11 : BSpline.cardinalBasis 6 (11 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 6 (by norm_num)
  have hz13 : BSpline.cardinalBasis 6 (13 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 6 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [bIntTerm_eq_sum_speleersNodes, hS, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      rw [hw0, hw1, hw2, hwm1, hwm2]
      norm_num [hb.1, hb.2.2.1, hb.2.2.2.2.1, hbm1, hbm3, hz7, hz9, hz11, hz13]

/-- Decimal verification of the tabulated `p = 4, 5` B-integration terms within `10⁻¹³`. -/
theorem bIntTerm_table_decimals :
    |bIntTerm 4 0 - 5.446148907696758e-01| < 1e-13 ∧
      |bIntTerm 4 (-1) - (-4.241988570601853e-02)| < 1e-13 ∧
      |bIntTerm 4 (-2) - (-4.626916956018520e-03)| < 1e-13 ∧
      |bIntTerm 4 (-3) - 2.421287254050926e-03| < 1e-13 ∧
      |bIntTerm 4 (-4) - 1.062463831018518e-05| < 1e-13 ∧
      |bIntTerm 5 0 - 5.371643518518517e-01| < 1e-13 ∧
      |bIntTerm 5 (-1) - (-2.918981481481481e-02)| < 1e-13 ∧
      |bIntTerm 5 (-2) - (-1.168981481481482e-02)| < 1e-13 ∧
      |bIntTerm 5 (-3) - 3.640046296296296e-03| < 1e-13 ∧
      |bIntTerm 5 (-4) - 7.523148148148149e-05| < 1e-13 := by
  have h4 := bIntTerm_table_deg4
  have h5 := bIntTerm_table_deg5
  rw [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2,
    h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma poly_eq_of_eval' {f g : ℝ[X]} (h : ∀ x : ℝ, f.eval x = g.eval x) : f = g :=
  eq_of_infinite_eval_eq f g (Set.infinite_univ.mono fun x _ ↦ h x)

private lemma speleersWeight_of_eq' {p : ℕ} {j : ℤ} {S : Finset ℤ} {L M : ℝ[X]}
    (hj : j ∈ BSpline.speleersNodes p) (hS : BSpline.speleersNodes p = S)
    (hL : Lagrange.basis S Int.cast j = L) (hM : BSpline.centeredMarsdenPoly p = M) :
    BSpline.speleersWeight p j = ∑ ν ∈ Finset.range (p + 1),
      ((-1 : ℝ) ^ (p - ν) / ((p.choose ν : ℕ) : ℝ)) * M.coeff (p - ν) * L.coeff ν := by
  rw [BSpline.speleersWeight_apply, ite_eq_left hj, hS, hL,
    BSpline.centeredDeBoorFix_eq_coeff_sum, hM]

/-- Exact rational Speleers stencil weights `c_{p, j}` for degrees `p = 6, 7`. -/
theorem speleersWeights_deg_six_seven :
    BSpline.speleersWeight 6 0 = 79879 / 34560 ∧
      BSpline.speleersWeight 6 1 = -37003 / 46080 ∧
      BSpline.speleersWeight 6 2 = 751 / 4608 ∧
      BSpline.speleersWeight 6 3 = -2159 / 138240 ∧
      BSpline.speleersWeight 7 0 = 2452 / 945 ∧
      BSpline.speleersWeight 7 1 = -1657 / 1680 ∧
      BSpline.speleersWeight 7 2 = 22 / 105 ∧
      BSpline.speleersWeight 7 3 = -311 / 15120 := by
  have hm6 : BSpline.centeredMarsdenPoly 6 =
      X ^ 6 - C (35 / 4 : ℝ) * X ^ 4 + C (259 / 16 : ℝ) * X ^ 2 - C (225 / 64 : ℝ) :=
    poly_eq_of_eval' fun x ↦ by
      rw [BSpline.centeredMarsdenPoly_eval,
        show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_pair (by decide)]
      simp
      ring
  have hm7 : BSpline.centeredMarsdenPoly 7 =
      -X ^ 7 + C (14 : ℝ) * X ^ 5 - C (49 : ℝ) * X ^ 3 + C (36 : ℝ) * X :=
    poly_eq_of_eval' fun x ↦ by
      rw [BSpline.centeredMarsdenPoly_eval,
        show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp
      ring
  have hS6 : BSpline.speleersNodes 6 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hS7 : BSpline.speleersNodes 7 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hL3 : Lagrange.basis ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) Int.cast 3 =
      C (1 / 720 : ℝ) * (X ^ 6 + C 3 * X ^ 5 - C 5 * X ^ 4 -
        C 15 * X ^ 3 + C 4 * X ^ 2 + C 12 * X) := poly_eq_of_eval' fun x ↦ by
    rw [Lagrange.basis, show ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ).erase 3 =
        {-3, -2, -1, 0, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    simp [Lagrange.basisDivisor]
    ring
  have hL2 : Lagrange.basis ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) Int.cast 2 =
      C (1 / 120 : ℝ) * (-X ^ 6 - C 2 * X ^ 5 + C 10 * X ^ 4 +
        C 20 * X ^ 3 - C 9 * X ^ 2 - C 18 * X) := poly_eq_of_eval' fun x ↦ by
    rw [Lagrange.basis, show ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ).erase 2 =
        {-3, -2, -1, 0, 1, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    simp [Lagrange.basisDivisor]
    ring
  have hL1 : Lagrange.basis ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) Int.cast 1 =
      C (1 / 48 : ℝ) * (X ^ 6 + X ^ 5 - C 13 * X ^ 4 -
        C 13 * X ^ 3 + C 36 * X ^ 2 + C 36 * X) := poly_eq_of_eval' fun x ↦ by
    rw [Lagrange.basis, show ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ).erase 1 =
        {-3, -2, -1, 0, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    simp [Lagrange.basisDivisor]
    ring
  have hL0 : Lagrange.basis ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) Int.cast 0 =
      C (1 / 36 : ℝ) * (-X ^ 6 + C 14 * X ^ 4 - C 49 * X ^ 2 + C 36) :=
    poly_eq_of_eval' fun x ↦ by
      rw [Lagrange.basis, show ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ).erase 0 =
          {-3, -2, -1, 1, 2, 3} by decide,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_pair (by decide)]
      simp [Lagrange.basisDivisor]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [rw [speleersWeight_of_eq' (by decide) hS6 hL0 hm6];
      rw [speleersWeight_of_eq' (by decide) hS6 hL1 hm6];
      rw [speleersWeight_of_eq' (by decide) hS6 hL2 hm6];
      rw [speleersWeight_of_eq' (by decide) hS6 hL3 hm6];
      rw [speleersWeight_of_eq' (by decide) hS7 hL0 hm7];
      rw [speleersWeight_of_eq' (by decide) hS7 hL1 hm7];
      rw [speleersWeight_of_eq' (by decide) hS7 hL2 hm7];
      rw [speleersWeight_of_eq' (by decide) hS7 hL3 hm7]] <;>
    (simp [Finset.sum_range_succ, Nat.choose, coeff_X_pow, coeff_X, coeff_C]; norm_num)

private lemma cbh78 (p : ℕ) (x nx val : ℝ) (hnx : nx = -x)
    (h : ((p + 1 : ℕ).factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (p + 3), (-1 : ℝ) ^ j *
      (((p + 2).choose j : ℕ) : ℝ) * (max 0 (x + ((p : ℝ) + 2) / 2 - (j : ℝ))) ^ (p + 1) =
      val) :
    BSpline.cardinalBasis (p + 1) x = val ∧ BSpline.cardinalBasis (p + 1) nx = val :=
  have heq : BSpline.cardinalBasis (p + 1) x = val :=
    (BSpline.cardinalBasis_succ_eq_truncated_powers p x).trans h
  ⟨heq, by rw [hnx, BSpline.cardinalBasis_succ_neg p x, heq]⟩

private lemma cardinalBasis_seven_half :
    BSpline.cardinalBasis 7 (1 / 2) = 259723 / 645120 ∧
      BSpline.cardinalBasis 7 (3 / 2) = 20219 / 215040 ∧
      BSpline.cardinalBasis 7 (5 / 2) = 2179 / 645120 ∧
      BSpline.cardinalBasis 7 (7 / 2) = 1 / 645120 ∧
      BSpline.cardinalBasis 7 (-(1 / 2)) = 259723 / 645120 ∧
      BSpline.cardinalBasis 7 (-(3 / 2)) = 20219 / 215040 ∧
      BSpline.cardinalBasis 7 (-(5 / 2)) = 2179 / 645120 :=
  have h1 := cbh78 6 (1 / 2) (-(1 / 2)) (259723 / 645120) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h3 := cbh78 6 (3 / 2) (-(3 / 2)) (20219 / 215040) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h5 := cbh78 6 (5 / 2) (-(5 / 2)) (2179 / 645120) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h7 := cbh78 6 (7 / 2) (-(7 / 2)) (1 / 645120) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  ⟨h1.1, h3.1, h5.1, h7.1, h1.2, h3.2, h5.2⟩

private lemma cardinalBasis_eight_half :
    BSpline.cardinalBasis 8 (1 / 2) = 15619 / 40320 ∧
      BSpline.cardinalBasis 8 (3 / 2) = 477 / 4480 ∧
      BSpline.cardinalBasis 8 (5 / 2) = 247 / 40320 ∧
      BSpline.cardinalBasis 8 (7 / 2) = 1 / 40320 ∧
      BSpline.cardinalBasis 8 (-(1 / 2)) = 15619 / 40320 ∧
      BSpline.cardinalBasis 8 (-(3 / 2)) = 477 / 4480 ∧
      BSpline.cardinalBasis 8 (-(5 / 2)) = 247 / 40320 :=
  have h1 := cbh78 7 (1 / 2) (-(1 / 2)) (15619 / 40320) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h3 := cbh78 7 (3 / 2) (-(3 / 2)) (477 / 4480) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h5 := cbh78 7 (5 / 2) (-(5 / 2)) (247 / 40320) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h7 := cbh78 7 (7 / 2) (-(7 / 2)) (1 / 40320) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  ⟨h1.1, h3.1, h5.1, h7.1, h1.2, h3.2, h5.2⟩

/-- Exact rational B-integration terms for `p = 6` (`j = 0, -1, ..., -6`). -/
theorem bIntTerm_table_deg6 :
    bIntTerm 6 0 = 452144251 / 825753600 ∧
      bIntTerm 6 (-1) = -1323991283 / 29727129600 ∧
      bIntTerm 6 (-2) = -29861653 / 3567255552 ∧
      bIntTerm 6 (-3) = 282145579 / 44590694400 ∧
      bIntTerm 6 (-4) = -13662767 / 14863564800 ∧
      bIntTerm 6 (-5) = -4681931 / 89181388800 ∧
      bIntTerm 6 (-6) = -2159 / 89181388800 := by
  have hS : BSpline.speleersNodes 6 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hw := speleersWeights_deg_six_seven
  have hwm1 : BSpline.speleersWeight 6 (-1) = -37003 / 46080 := by
    rw [BSpline.speleersWeight_neg, hw.2.1]
  have hwm2 : BSpline.speleersWeight 6 (-2) = 751 / 4608 := by
    rw [BSpline.speleersWeight_neg, hw.2.2.1]
  have hwm3 : BSpline.speleersWeight 6 (-3) = -2159 / 138240 := by
    rw [BSpline.speleersWeight_neg, hw.2.2.2.1]
  have hb := cardinalBasis_seven_half
  have hz9 : BSpline.cardinalBasis 7 (9 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 7 (by norm_num)
  have hz11 : BSpline.cardinalBasis 7 (11 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 7 (by norm_num)
  have hz13 : BSpline.cardinalBasis 7 (13 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 7 (by norm_num)
  have hz15 : BSpline.cardinalBasis 7 (15 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 7 (by norm_num)
  have hz17 : BSpline.cardinalBasis 7 (17 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 7 (by norm_num)
  have hz19 : BSpline.cardinalBasis 7 (19 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 7 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [bIntTerm_eq_sum_speleersNodes, hS, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hwm1, hwm2, hwm3]
      norm_num [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2, hz9, hz11, hz13, hz15, hz17, hz19]

/-- Exact rational B-integration terms for `p = 7` (`j = 0, -1, ..., -6`). -/
theorem bIntTerm_table_deg7 :
    bIntTerm 7 0 = 6877553 / 12700800 ∧
      bIntTerm 7 (-1) = -148427 / 4515840 ∧
      bIntTerm 7 (-2) = -1944527 / 121927680 ∧
      bIntTerm 7 (-3) = 182087 / 21772800 ∧
      bIntTerm 7 (-4) = -1051 / 1128960 ∧
      bIntTerm 7 (-5) = -73649 / 609638400 ∧
      bIntTerm 7 (-6) = -311 / 609638400 := by
  have hS : BSpline.speleersNodes 7 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hw := speleersWeights_deg_six_seven
  have hwm1 : BSpline.speleersWeight 7 (-1) = -1657 / 1680 := by
    rw [BSpline.speleersWeight_neg, hw.2.2.2.2.2.1]
  have hwm2 : BSpline.speleersWeight 7 (-2) = 22 / 105 := by
    rw [BSpline.speleersWeight_neg, hw.2.2.2.2.2.2.1]
  have hwm3 : BSpline.speleersWeight 7 (-3) = -311 / 15120 := by
    rw [BSpline.speleersWeight_neg, hw.2.2.2.2.2.2.2]
  have hb := cardinalBasis_eight_half
  have hz9 : BSpline.cardinalBasis 8 (9 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 8 (by norm_num)
  have hz11 : BSpline.cardinalBasis 8 (11 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 8 (by norm_num)
  have hz13 : BSpline.cardinalBasis 8 (13 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 8 (by norm_num)
  have hz15 : BSpline.cardinalBasis 8 (15 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 8 (by norm_num)
  have hz17 : BSpline.cardinalBasis 8 (17 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 8 (by norm_num)
  have hz19 : BSpline.cardinalBasis 8 (19 / 2) = 0 :=
    BSpline.cardinalBasis_eq_zero_of_right_le 8 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [bIntTerm_eq_sum_speleersNodes, hS, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      rw [hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2, hwm1, hwm2, hwm3]
      norm_num [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2, hz9, hz11, hz13, hz15, hz17, hz19]

end Papers.arxiv_2405_11469
