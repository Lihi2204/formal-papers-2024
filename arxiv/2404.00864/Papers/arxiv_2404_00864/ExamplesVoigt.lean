module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2404_00864.CharFunInversion

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Voigt Profile, Mills Ratio, and Odd-Degree Examples

This module formalizes Section 2.2.2 (Example 1, Proposition `Prop:Y=00003DZ+X_density`, and
Kendall's 1938 Voigt density `(eq:YdensityAnalytical)`), the Mills ratio identity (`line 610`),
and Section 2.2.3 (Example 2: polynomial characteristic functions for odd degrees of freedom and
closed-form densities $f_{t_1+t_3}$ and $f_{t_1+t_5}$) of Hansen and Tong (`arXiv:2404.00864v1`,
lines 563–658 and Appendix A lines 1809–1841).

## Main declarations

* `erfcx`, `erfcx_zero`, `erfcx_ofReal`, `continuous_erfcx`: the scaled complementary error
  function $\mathrm{erfcx}(z) = e^{z^2}\mathrm{erfc}(z)$.
* `unitPairVec`, `charFun_map_inner_convTMeasure_pair`,
  `map_inner_convTMeasure_voigt_eq_conv_cauchy`,
  `map_inner_convTMeasure_voigt_eq_conv_studentT`, `charFun_voigt`: canonical two-component
  $K=2$ convolution-$t$ realization of $Y = Z + X$ and equivalence with
  `gaussianReal 0 1 ∗ cauchyMeasure 0 1` and `gaussianReal 0 1 ∗ studentTMeasure 1`.
* `convTMarginalPDFReal_voigt_eq_integral`, `convTMarginalPDFReal_voigt_eq_erfcx`,
  `conv_gaussianReal_cauchyMeasure_eq_withDensity`,
  `conv_gaussianReal_studentTMeasure_one_eq_withDensity`: Kendall's (1938) Voigt density
  (`Prop:Y=00003DZ+X_density`, `(eq:YdensityAnalytical)`).
* `erfcx_div_sqrt_two`, `re_erfcx_div_sqrt_two`, `re_erfcx_div_sqrt_two_eq_cdf_div_pdf`:
  Mills ratio identity (`line 610`), noting the intermediate integral-bounds typos at lines 603
  and 610 of `Convolt.tex`.
* `oddStudentTCFPoly`, `natDegree_oddStudentTCFPoly`, `leadingCoeff_oddStudentTCFPoly`,
  `hurstCF_two_mul_add_one`, `hurstCF_three`, `hurstCF_five`, `hurstCF_seven`: general
  Bessel-recurrence polynomial representation of $\phi_{2m+1}(s)$ and explicit formulas for
  $\nu \in \{1, 3, 5, 7\}$.
* `integral_Ioi_pow_mul_cexp_neg`, `integral_Ioi_pow_mul_exp_neg_mul_cos`,
  `convTMarginalPDFReal_t1_add_t3`, `conv_studentTMeasure_one_three_eq_withDensity`,
  `convTMarginalPDFReal_t1_add_t5`, `conv_studentTMeasure_one_five_eq_withDensity`: exact
  rational densities for $t_1 + t_3$ (`line 641`) and $t_1 + t_5$ (`line 645`), noting the
  factor-of-$2$ half-line vs.\ full-line integral bounds typo at `line 637`.

## Formalization notes

None (minor intermediate display-equation typos at `Convolt.tex` lines 603, 610, and 637 do not
affect the stated identities; see the relevant docstrings).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2404_00864

/-! ### 1. Scaled Complementary Error Function `erfcx` -/

section Erfcx

/-- The scaled complementary error function $\mathrm{erfcx}(z) = \exp(z^2)\,\mathrm{erfc}(z)$
(`Convolt.tex` line 593). -/
def erfcx (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * Complex.erfc z

theorem erfcx_def (z : ℂ) : erfcx z = Complex.exp (z ^ 2) * Complex.erfc z := by
  rfl

@[simp]
theorem erfcx_zero : erfcx 0 = 1 := by
  simp [erfcx_def]

@[simp]
theorem erfcx_ofReal (x : ℝ) :
    erfcx (x : ℂ) = ((Real.exp (x ^ 2) * TauCeti.Real.erfc x : ℝ) : ℂ) := by
  rw [erfcx_def, Complex.erfc_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul]

@[fun_prop]
theorem continuous_erfcx : Continuous erfcx := by
  have hfun : erfcx = fun z : ℂ => Complex.exp (z ^ 2) * Complex.erfc z := funext erfcx_def
  rw [hfun]
  fun_prop

end Erfcx

/-! ### 2. Two-Component Additive Convolution-$t$ Setup and Voigt Profile -/

section VoigtProfile

/-- Unit-sum projection vector `v = (1, 1)` on `(_ : Fin 2) × Unit` for sums `X₀ + X₁` of two
independent univariate components. -/
def unitPairVec : EuclideanSpace ℝ ((_ : Fin 2) × Unit) :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

theorem unitPairVec_def : unitPairVec = WithLp.toLp 2 (fun _ => (1 : ℝ)) := by
  rfl

@[simp]
theorem unitPairVec_apply (p : (_ : Fin 2) × Unit) : unitPairVec p = 1 := by
  rfl

private lemma norm_transpose_colBlock_one_unitPairVec (k : Fin 2) :
    ‖(colBlock (1 : Matrix ((_ : Fin 2) × Unit) ((_ : Fin 2) × Unit) ℝ) k)ᵀ.toEuclideanLin
      unitPairVec‖ = 1 := by
  have hvec :
      (colBlock (1 : Matrix ((_ : Fin 2) × Unit) ((_ : Fin 2) × Unit) ℝ) k)ᵀ.toEuclideanLin
        unitPairVec = WithLp.toLp 2 (fun _ : Unit => (1 : ℝ)) := by
    ext i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, colBlock_apply, Matrix.one_apply, unitPairVec_apply]
    rw [Finset.sum_eq_single (⟨k, i⟩ : (_ : Fin 2) × Unit)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hvec, PiLp.norm_eq_of_L2]
  simp

private lemma exists_colBlock_one_unitPairVec_ne_zero :
    ∃ k : Fin 2,
      (colBlock (1 : Matrix ((_ : Fin 2) × Unit) ((_ : Fin 2) × Unit) ℝ) k)ᵀ.toEuclideanLin
        unitPairVec ≠ 0 := by
  refine ⟨0, fun h0 => ?_⟩
  have hn := congrArg norm h0
  rw [norm_transpose_colBlock_one_unitPairVec 0, norm_zero] at hn
  exact one_ne_zero hn

private lemma charFun_gaussianReal_zero_one (s : ℝ) :
    charFun (gaussianReal 0 1) s = (hurstCF ⊤ s : ℂ) := by
  rw [ProbabilityTheory.charFun_gaussianReal, hurstCF_top, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, zero_sub]
  push_cast
  ring

private lemma isProbabilityMeasure_map_inner_convTMeasure_pair {ν₀ ν₁ : WithTop ℝ}
    (hν₀ : 0 < ν₀) (hν₁ : 0 < ν₁) :
    IsProbabilityMeasure
      ((convTMeasure (fun _ : Fin 2 => Unit) 0 1 ![ν₀, ν₁]).map
        (fun x => ⟪unitPairVec, x⟫)) := by
  have hν : ∀ k : Fin 2, 0 < (![ν₀, ν₁] k) := fun k => by fin_cases k <;> assumption
  let Ξ : Matrix ((_ : Fin 2) × Unit) ((_ : Fin 2) × Unit) ℝ := 1
  have := isProbabilityMeasure_convTMeasure (fun _ : Fin 2 => Unit)
    (0 : EuclideanSpace ℝ ((_ : Fin 2) × Unit)) Ξ hν
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Characteristic function of the two-component sum `Y = X₀ + X₁` under `convTMeasure` with
`K = 2`, `Ξ = 1`, and `v = (1, 1)`. -/
theorem charFun_map_inner_convTMeasure_pair {ν₀ ν₁ : WithTop ℝ} (hν₀ : 0 < ν₀) (hν₁ : 0 < ν₁)
    (s : ℝ) :
    charFun
        ((convTMeasure (fun _ : Fin 2 => Unit) 0 1 ![ν₀, ν₁]).map
          (fun x => ⟪unitPairVec, x⟫)) s =
      (hurstCF ν₀ s : ℂ) * (hurstCF ν₁ s : ℂ) := by
  have hν : ∀ k : Fin 2, 0 < (![ν₀, ν₁] k) := fun k => by fin_cases k <;> assumption
  rw [charFun_map_inner_convTMeasure (fun _ : Fin 2 => Unit) 0 unitPairVec 1 hν s]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    norm_transpose_colBlock_one_unitPairVec, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The two-component `convTMeasure` marginal with `ν = ![r₀, r₁]` equals the convolution
`studentTMeasure r₀ ∗ studentTMeasure r₁`. -/
theorem map_inner_convTMeasure_pair_eq_conv_studentT {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    (convTMeasure (fun _ : Fin 2 => Unit) 0 1
        ![(r₀ : WithTop ℝ), (r₁ : WithTop ℝ)]).map (fun x => ⟪unitPairVec, x⟫) =
      TauCeti.Probability.studentTMeasure r₀ ∗ TauCeti.Probability.studentTMeasure r₁ := by
  have := isProbabilityMeasure_map_inner_convTMeasure_pair
    (WithTop.coe_pos.mpr hr₀) (WithTop.coe_pos.mpr hr₁)
  have := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hr₀
  have := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hr₁
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_map_inner_convTMeasure_pair (WithTop.coe_pos.mpr hr₀) (WithTop.coe_pos.mpr hr₁),
    charFun_conv, charFun_studentTMeasure_eq_hurstCF hr₀, charFun_studentTMeasure_eq_hurstCF hr₁]

/-- The Voigt parameters `![⊤, 1]` agree with `fun k : Fin 2 => if k = 0 then ⊤ else 1`. -/
theorem voigtNu_eq_ite :
    (![⊤, (1 : WithTop ℝ)] : Fin 2 → WithTop ℝ) =
      fun k : Fin 2 => if k = 0 then (⊤ : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by
  funext k
  fin_cases k <;> rfl

/-- The `K = 2`, `ν = ![⊤, 1]`, `Ξ = 1`, `v = (1, 1)` convolution-$t$ marginal equals the
convolution `gaussianReal 0 1 ∗ cauchyMeasure 0 1`. -/
theorem map_inner_convTMeasure_voigt_eq_conv_cauchy :
    (convTMeasure (fun _ : Fin 2 => Unit) 0 1 ![⊤, (1 : WithTop ℝ)]).map
        (fun x => ⟪unitPairVec, x⟫) =
      gaussianReal 0 1 ∗ cauchyMeasure 0 1 := by
  have h1 : (0 : WithTop ℝ) < 1 := zero_lt_one
  have := isProbabilityMeasure_map_inner_convTMeasure_pair (WithTop.coe_lt_top 0) h1
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_map_inner_convTMeasure_pair (WithTop.coe_lt_top 0) h1, charFun_conv,
    charFun_gaussianReal_zero_one, TauCeti.Probability.charFun_cauchyMeasure, hurstCF_one]
  simp [Complex.ofReal_exp]

/-- The `K = 2`, `ν = ![⊤, 1]`, `Ξ = 1`, `v = (1, 1)` convolution-$t$ marginal equals the
convolution `gaussianReal 0 1 ∗ studentTMeasure 1`. -/
theorem map_inner_convTMeasure_voigt_eq_conv_studentT :
    (convTMeasure (fun _ : Fin 2 => Unit) 0 1 ![⊤, (1 : WithTop ℝ)]).map
        (fun x => ⟪unitPairVec, x⟫) =
      gaussianReal 0 1 ∗ TauCeti.Probability.studentTMeasure 1 := by
  rw [TauCeti.Probability.studentTMeasure_one]
  exact map_inner_convTMeasure_voigt_eq_conv_cauchy

/-- Characteristic function of the Voigt profile $Y = Z + X$ (`Convolt.tex` line 578):
$\varphi_Y(s) = e^{-s^2 / 2 - |s|}$. -/
theorem charFun_voigt (s : ℝ) :
    charFun (gaussianReal 0 1 ∗ cauchyMeasure 0 1) s = (Real.exp (-s ^ 2 / 2 - |s|) : ℂ) := by
  have h1 : (0 : WithTop ℝ) < 1 := zero_lt_one
  rw [← map_inner_convTMeasure_voigt_eq_conv_cauchy,
    charFun_map_inner_convTMeasure_pair (WithTop.coe_lt_top 0) h1,
    hurstCF_top, hurstCF_one, ← Complex.ofReal_mul, ← Real.exp_add,
    show -s ^ 2 / 2 + -|s| = -s ^ 2 / 2 - |s| by ring]

/-- Intermediate Fourier inversion integral for the Voigt density (`Convolt.tex` lines 582 and
1811): $f_Y(y) = \frac{1}{\pi} \int_0^\infty \cos(s y)\,e^{-s^2/2 - s}\,\mathrm{d}s$. -/
theorem convTMarginalPDFReal_voigt_eq_integral (y : ℝ) :
    convTMarginalPDFReal (fun _ : Fin 2 => Unit) 0 unitPairVec 1 ![⊤, (1 : WithTop ℝ)] y =
      (1 / π) * ∫ s in Set.Ioi (0 : ℝ), Real.cos (s * y) * Real.exp (-s ^ 2 / 2 - s) := by
  rw [convTMarginalPDFReal_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have h1 : (0 : WithTop ℝ) < 1 := zero_lt_one
  have harg : -Complex.I * (s : ℂ) * (y : ℂ) = ((-(s * y) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [charFun_map_inner_convTMeasure_pair (WithTop.coe_lt_top 0) h1,
    hurstCF_top, hurstCF_one, abs_of_pos hs, ← Complex.ofReal_mul, ← Real.exp_add,
    show -s ^ 2 / 2 + -s = -s ^ 2 / 2 - s by ring, harg,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

/-- **Proposition `Prop:Y=00003DZ+X_density` (Kendall, 1938; `(eq:YdensityAnalytical)` at line
591)**: the Voigt density of $Y = Z + X$ equals
$(2\pi)^{-1/2}\,\mathrm{Re}[\mathrm{erfcx}((1 + i y)/\sqrt{2})]$. -/
theorem convTMarginalPDFReal_voigt_eq_erfcx (y : ℝ) :
    convTMarginalPDFReal (fun _ : Fin 2 => Unit) 0 unitPairVec 1 ![⊤, (1 : WithTop ℝ)] y =
      (1 / √(2 * π)) * (erfcx ((1 + Complex.I * y) / √2)).re := by
  let z : ℂ := (1 + Complex.I * y) / √2
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hs2_ne : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_pos.ne'
  have herfc_int :
      erfcx z = (2 / √π : ℂ) * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (z ^ 2 - (z + t) ^ 2) := by
    rw [erfcx_def, Complex.erfc_eq_integral_Ioi z, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← Complex.exp_add, sub_eq_add_neg]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => Complex.exp (z ^ 2 - (z + t) ^ 2)) (0 : ℝ) (inv_pos.mpr hs2_pos)
  rw [mul_zero, inv_inv, Complex.real_smul] at hscale
  have hsub_int :
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (z ^ 2 - (z + t) ^ 2) =
        ((√2)⁻¹ : ℝ) *
          ∫ s in Set.Ioi (0 : ℝ),
            (Real.exp (-s ^ 2 / 2 - s) : ℂ) * Complex.exp ((-(s * y) : ℝ) * Complex.I) := by
    have hmul := congrArg (fun w : ℂ => ((√2)⁻¹ : ℂ) * w) hscale.symm
    rw [← mul_assoc, inv_mul_cancel₀ hs2_ne, one_mul] at hmul
    rw [hmul, Complex.ofReal_inv]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hexp_eq :
        z ^ 2 - (z + (((√2)⁻¹ * s : ℝ) : ℂ)) ^ 2 =
          ((-s ^ 2 / 2 - s : ℝ) : ℂ) + ((-(s * y) : ℝ) : ℂ) * Complex.I := by
      have hs2_sq : (√2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
        norm_num
      dsimp only [z]
      push_cast
      field_simp [hs2_ne]
      rw [hs2_sq]
      ring
    rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp]
  have hint_s :
      IntegrableOn
        (fun s : ℝ =>
          (Real.exp (-s ^ 2 / 2 - s) : ℂ) * Complex.exp ((-(s * y) : ℝ) * Complex.I))
        (Set.Ioi 0) := by
    have hdom : Integrable (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hdom.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    linarith
  have hre_erfc :
      (erfcx z).re =
        (2 / √π) * (√2)⁻¹ *
          ∫ s in Set.Ioi (0 : ℝ), Real.cos (s * y) * Real.exp (-s ^ 2 / 2 - s) := by
    rw [herfc_int, hsub_int]
    have hpre :
        (2 / √π : ℂ) * (((√2)⁻¹ : ℝ) *
          ∫ s in Set.Ioi (0 : ℝ),
            (Real.exp (-s ^ 2 / 2 - s) : ℂ) * Complex.exp ((-(s * y) : ℝ) * Complex.I)) =
          (((2 / √π * (√2)⁻¹ : ℝ) : ℂ) *
            ∫ s in Set.Ioi (0 : ℝ),
              (Real.exp (-s ^ 2 / 2 - s) : ℂ) * Complex.exp ((-(s * y) : ℝ) * Complex.I)) := by
      push_cast; ring
    rw [hpre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_s]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  rw [convTMarginalPDFReal_voigt_eq_integral, hre_erfc, Real.sqrt_mul zero_le_two]
  have hconst : (1 / (√2 * √π)) * ((2 / √π) * (√2)⁻¹) = 1 / π := by
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsqpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    calc (1 / (√2 * √π)) * ((2 / √π) * (√2)⁻¹)
        = 2 / ((√2 * √2) * (√π * √π)) := by ring
      _ = 2 / (2 * π) := by rw [hsq2, hsqpi]
      _ = 1 / π := by ring
  rw [← mul_assoc, hconst]

/-- Lebesgue density identity for `gaussianReal 0 1 ∗ cauchyMeasure 0 1` via Kendall's formula. -/
theorem conv_gaussianReal_cauchyMeasure_eq_withDensity :
    gaussianReal 0 1 ∗ cauchyMeasure 0 1 =
      volume.withDensity fun y : ℝ =>
        ENNReal.ofReal ((1 / √(2 * π)) * (erfcx ((1 + Complex.I * y) / √2)).re) := by
  have hν : ∀ k : Fin 2, 0 < (![⊤, (1 : WithTop ℝ)] k) := fun k => by
    fin_cases k
    · exact WithTop.coe_lt_top 0
    · exact zero_lt_one
  rw [← map_inner_convTMeasure_voigt_eq_conv_cauchy,
    map_inner_convTMeasure_eq_withDensity (fun _ : Fin 2 => Unit) 0 unitPairVec 1 hν
      exists_colBlock_one_unitPairVec_ne_zero]
  simp_rw [convTMarginalPDFReal_voigt_eq_erfcx]

/-- Lebesgue density identity for `gaussianReal 0 1 ∗ studentTMeasure 1` via Kendall's formula. -/
theorem conv_gaussianReal_studentTMeasure_one_eq_withDensity :
    gaussianReal 0 1 ∗ TauCeti.Probability.studentTMeasure 1 =
      volume.withDensity fun y : ℝ =>
        ENNReal.ofReal ((1 / √(2 * π)) * (erfcx ((1 + Complex.I * y) / √2)).re) := by
  rw [TauCeti.Probability.studentTMeasure_one]
  exact conv_gaussianReal_cauchyMeasure_eq_withDensity

end VoigtProfile

/-! ### 3. Mills Ratio Identity (`line 610`) -/

section MillsRatioIdentity

/-- Complex-valued Mills ratio relation (`Convolt.tex` line 610):
$\mathrm{erfcx}(u / \sqrt{2}) = \sqrt{2/\pi}\,R(u)$.

Note: `Convolt.tex` lines 603 and 610 contain minor integral-bounds typos in intermediate displays
($\int_{-\infty}^z$ instead of $\int_0^z$ at line 603; $\int_{-\infty}^{u/\sqrt{2}}$ and
$\int_{-\infty}^u$ instead of $\int_{u/\sqrt{2}}^{\infty}$ and $\int_u^{\infty}$ at line 610),
while the resulting identity with $1 - \Phi(u)$ is exact. -/
theorem erfcx_div_sqrt_two (u : ℝ) :
    erfcx ((u / √2 : ℝ) : ℂ) = ((√(2 / π) * ProbabilityTheory.millsRatio u : ℝ) : ℂ) := by
  rw [erfcx_ofReal]
  congr 1
  have hQ : TauCeti.Real.erfc (u / √2) = 2 * ProbabilityTheory.gaussianQ u := by
    rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two]
    ring
  rw [hQ, ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq : (u / √2) ^ 2 = u ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  have hexp : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hconst : 2 * (√(2 * π))⁻¹ = √(2 / π) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hpine : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
    linarith
  calc Real.exp ((u / √2) ^ 2) *
        (2 * (ProbabilityTheory.millsRatio u * ((√(2 * π))⁻¹ * Real.exp (-(u ^ 2 / 2)))))
      = (Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2))) * (2 * (√(2 * π))⁻¹) *
          ProbabilityTheory.millsRatio u := by
        rw [hsq]; ring
    _ = √(2 / π) * ProbabilityTheory.millsRatio u := by rw [hexp, hconst, one_mul]

/-- Real-part Mills ratio identity (`Convolt.tex` line 610):
$\mathrm{Re}[\mathrm{erfcx}(u / \sqrt{2})] = \sqrt{2/\pi}\,\mathrm{millsRatio}(u)$. -/
theorem re_erfcx_div_sqrt_two (u : ℝ) :
    (erfcx ((u / √2 : ℝ) : ℂ)).re = √(2 / π) * ProbabilityTheory.millsRatio u := by
  rw [erfcx_div_sqrt_two, Complex.ofReal_re]

/-- Mills ratio identity in terms of the standard Gaussian CDF and density (`Convolt.tex` line
610): $\mathrm{Re}[\mathrm{erfcx}(u/\sqrt{2})] = \sqrt{2/\pi}\,(1 - \Phi(u)) / \varphi(u)$.

Note: `Convolt.tex` lines 603 and 610 contain minor integral-bounds typos in intermediate displays
($\int_{-\infty}^z$ instead of $\int_0^z$ at line 603; $\int_{-\infty}^{u/\sqrt{2}}$ and
$\int_{-\infty}^u$ instead of $\int_{u/\sqrt{2}}^{\infty}$ and $\int_u^{\infty}$ at line 610),
while the stated identity is exact. -/
theorem re_erfcx_div_sqrt_two_eq_cdf_div_pdf (u : ℝ) :
    (erfcx ((u / √2 : ℝ) : ℂ)).re =
      √(2 / π) * (1 - cdf (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u := by
  rw [re_erfcx_div_sqrt_two, ProbabilityTheory.millsRatio_def,
    ProbabilityTheory.gaussianQ_eq_one_sub_cdf, mul_div_assoc']

end MillsRatioIdentity

/-! ### 4. Odd-Degree Polynomial Characteristic Functions (`Example 2`, lines 622–632) -/

section OddDegreeCF

/-- Polynomial factor $p_m$ in the characteristic function of $t_{2m+1}(0, 1)$, satisfying
$\phi_{2m+1}(s) = e^{-s_{2m+1}} p_m(s_{2m+1})$ for $s_{2m+1} = \sqrt{2m+1}\,|s|$ (`Convolt.tex`
lines 622–632). Defined by the modified Bessel recurrence
$p_{m+2}(x) = p_{m+1}(x) + \frac{x^2}{(2m+1)(2m+3)} p_m(x)$. -/
def oddStudentTCFPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1 + Polynomial.X
  | m + 2 =>
      oddStudentTCFPoly (m + 1) +
        Polynomial.C (((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))⁻¹) *
          Polynomial.X ^ 2 * oddStudentTCFPoly m

@[simp]
theorem oddStudentTCFPoly_zero : oddStudentTCFPoly 0 = 1 := by
  rfl

@[simp]
theorem oddStudentTCFPoly_one : oddStudentTCFPoly 1 = 1 + Polynomial.X := by
  rfl

theorem oddStudentTCFPoly_succ_succ (m : ℕ) :
    oddStudentTCFPoly (m + 2) =
      oddStudentTCFPoly (m + 1) +
        Polynomial.C (((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))⁻¹) *
          Polynomial.X ^ 2 * oddStudentTCFPoly m := by
  rfl

@[simp]
theorem oddStudentTCFPoly_eval_zero (m : ℕ) : (oddStudentTCFPoly m).eval 0 = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 =>
    rw [oddStudentTCFPoly_succ_succ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow two_ne_zero,
      mul_zero, zero_mul, add_zero, ih1]

theorem oddStudentTCFPoly_two :
    oddStudentTCFPoly 2 = 1 + Polynomial.X + Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 2 := by
  rw [oddStudentTCFPoly_succ_succ 0, oddStudentTCFPoly_one, oddStudentTCFPoly_zero, mul_one]
  congr 2
  norm_num

theorem oddStudentTCFPoly_three :
    oddStudentTCFPoly 3 =
      1 + Polynomial.X + Polynomial.C (6 / 15 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 15 : ℝ) * Polynomial.X ^ 3 := by
  rw [oddStudentTCFPoly_succ_succ 1, oddStudentTCFPoly_two, oddStudentTCFPoly_one]
  have hc : (((2 * ((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 3))⁻¹) = (1 / 15 : ℝ) := by norm_num
  have h2 : Polynomial.C (6 / 15 : ℝ) = Polynomial.C (1 / 3 : ℝ) + Polynomial.C (1 / 15 : ℝ) := by
    rw [← Polynomial.C_add]
    congr 1
    norm_num
  rw [hc, h2]
  ring

private lemma doubleFactorial_two_mul_succ_sub_one (m : ℕ) :
    ((2 * (m + 1) - 1)‼ : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ) := by
  rcases m with _ | j
  · simp
  · rw [show 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    push_cast
    ring

private lemma doubleFactorial_two_mul_add_two_sub_one (m : ℕ) :
    ((2 * (m + 2) - 1)‼ : ℝ) =
      (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 1) * ((2 * m - 1)‼ : ℝ) := by
  rw [show m + 2 = (m + 1) + 1 by omega, doubleFactorial_two_mul_succ_sub_one,
    doubleFactorial_two_mul_succ_sub_one]
  push_cast
  ring

private lemma natDegree_and_leadingCoeff_oddStudentTCFPoly (m : ℕ) :
    (oddStudentTCFPoly m).natDegree = m ∧
      (oddStudentTCFPoly m).leadingCoeff = 1 / ((2 * m - 1)‼ : ℝ) := by
  have hstep : ∀ n : ℕ,
      ((oddStudentTCFPoly n).natDegree = n ∧
        (oddStudentTCFPoly n).leadingCoeff = 1 / ((2 * n - 1)‼ : ℝ)) ∧
      ((oddStudentTCFPoly (n + 1)).natDegree = n + 1 ∧
        (oddStudentTCFPoly (n + 1)).leadingCoeff = 1 / ((2 * (n + 1) - 1)‼ : ℝ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨by simp, by simp⟩, ⟨?_, ?_⟩⟩
      · rw [oddStudentTCFPoly_one, add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
      · rw [oddStudentTCFPoly_one, add_comm, ← Polynomial.C_1, Polynomial.leadingCoeff_X_add_C]
        simp
    | succ k ih =>
      rcases ih with ⟨⟨hdeg0, hlc0⟩, ⟨hdeg1, hlc1⟩⟩
      refine ⟨⟨hdeg1, hlc1⟩, ?_⟩
      let c : ℝ := ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))⁻¹
      have hc : c ≠ 0 := by dsimp only [c]; positivity
      have hp0_ne : oddStudentTCFPoly k ≠ 0 := by
        intro h0
        rw [h0, Polynomial.leadingCoeff_zero] at hlc0
        have hpos : (0 : ℝ) < 1 / ((2 * k - 1)‼ : ℝ) :=
          div_pos one_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
        linarith
      let q : Polynomial ℝ := Polynomial.C c * Polynomial.X ^ 2 * oddStudentTCFPoly k
      have hq_eq : q = Polynomial.C c * (oddStudentTCFPoly k * Polynomial.X ^ 2) := by
        dsimp only [q]; ring
      have hq_deg : q.natDegree = k + 2 := by
        rw [hq_eq, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_mul_X_pow 2 hp0_ne, hdeg0]
      have hlt : (oddStudentTCFPoly (k + 1)).degree < q.degree :=
        Polynomial.degree_lt_degree (by rw [hdeg1, hq_deg]; omega)
      have hdeg2 : (oddStudentTCFPoly (k + 2)).natDegree = k + 2 := by
        rw [oddStudentTCFPoly_succ_succ]
        change (oddStudentTCFPoly (k + 1) + q).natDegree = k + 2
        rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hq_deg]
      have hlc_q : q.leadingCoeff = c * (oddStudentTCFPoly k).leadingCoeff := by
        rw [hq_eq, Polynomial.leadingCoeff_mul' (by
          rw [Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_mul_X_pow]
          exact mul_ne_zero hc (Polynomial.leadingCoeff_ne_zero.mpr hp0_ne)),
          Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_mul_X_pow]
      have hlc2 : (oddStudentTCFPoly (k + 2)).leadingCoeff = 1 / ((2 * (k + 2) - 1)‼ : ℝ) := by
        rw [oddStudentTCFPoly_succ_succ]
        change (oddStudentTCFPoly (k + 1) + q).leadingCoeff = 1 / ((2 * (k + 2) - 1)‼ : ℝ)
        rw [Polynomial.leadingCoeff_add_of_degree_lt hlt, hlc_q, hlc0,
          doubleFactorial_two_mul_add_two_sub_one]
        dsimp only [c]
        have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have hne3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        have hne_df : ((2 * k - 1)‼ : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne'
        field_simp
      exact ⟨hdeg2, hlc2⟩
  exact (hstep m).1

theorem natDegree_oddStudentTCFPoly (m : ℕ) : (oddStudentTCFPoly m).natDegree = m :=
  (natDegree_and_leadingCoeff_oddStudentTCFPoly m).1

theorem oddStudentTCFPoly_ne_zero (m : ℕ) : oddStudentTCFPoly m ≠ 0 := by
  intro h0
  have h1 := oddStudentTCFPoly_eval_zero m
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

theorem leadingCoeff_oddStudentTCFPoly (m : ℕ) :
    (oddStudentTCFPoly m).leadingCoeff = 1 / ((2 * m - 1)‼ : ℝ) :=
  (natDegree_and_leadingCoeff_oddStudentTCFPoly m).2

/-- Footnote double-factorial identity (`Convolt.tex` line 629):
$(2m - 1)!! = 2^m\,\Gamma(m + 1/2) / \Gamma(1/2)$. -/
theorem doubleFactorial_odd_eq_two_pow_mul_gamma (m : ℕ) :
    ((2 * m - 1)‼ : ℝ) = 2 ^ m * Real.Gamma (m + 1 / 2) / Real.Gamma (1 / 2) := by
  rw [Real.Gamma_nat_add_half m, Real.Gamma_one_half_eq]
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp

private lemma besselK_half_add_nat_mul_rpow (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.besselK ((m : ℝ) + 1 / 2) x * x ^ ((m : ℝ) + 1 / 2) =
      ((2 * m - 1)‼ : ℝ) * √(π / 2) * Real.exp (-x) * (oddStudentTCFPoly m).eval x := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have h0df : (2 * 0 - 1)‼ = 1 := rfl
    simp only [Nat.cast_zero, zero_add, h0df, Nat.cast_one, one_mul, oddStudentTCFPoly_zero,
      Polynomial.eval_one, mul_one]
    rw [Real.besselK_one_half hx, ← Real.sqrt_eq_rpow,
      Real.sqrt_div Real.pi_pos.le (2 * x), Real.sqrt_div Real.pi_pos.le 2,
      Real.sqrt_mul zero_le_two]
    have hx_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp
  | one =>
    simp only [Nat.cast_one, mul_one, oddStudentTCFPoly_one, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X]
    have h1 : (2 * (1 : ℕ) - 1)‼ = 1 := by decide
    rw [h1, Nat.cast_one, one_mul, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      Real.besselK_three_halves hx, Real.sqrt_div Real.pi_pos.le (2 * x),
      Real.sqrt_div Real.pi_pos.le 2, Real.sqrt_mul zero_le_two,
      show x ^ ((3 : ℝ) / 2) = x * √x by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
          ← Real.sqrt_eq_rpow]]
    have hx_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hx.ne']
    ring
  | more m ih0 ih1 =>
    have hrec := Real.besselK_add_one_sub_besselK_sub_one ((m : ℝ) + 3 / 2) hx
    have hb : Real.besselK (((m + 2 : ℕ) : ℝ) + 1 / 2) x =
        Real.besselK ((m : ℝ) + 1 / 2) x +
          (2 * (m : ℝ) + 3) / x * Real.besselK (((m + 1 : ℕ) : ℝ) + 1 / 2) x := by
      rw [show (m : ℝ) + 3 / 2 + 1 = ((m + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        show (m : ℝ) + 3 / 2 - 1 = (m : ℝ) + 1 / 2 by ring,
        show (m : ℝ) + 3 / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at hrec
      have hc : 2 * (((m + 1 : ℕ) : ℝ) + 1 / 2) / x = (2 * (m : ℝ) + 3) / x := by
        push_cast; ring
      rw [hc] at hrec
      linarith
    have hpow1 : x ^ (((m + 2 : ℕ) : ℝ) + 1 / 2) = x ^ ((m : ℝ) + 1 / 2) * x ^ 2 := by
      rw [show (((m + 2 : ℕ) : ℝ) + 1 / 2) = ((m : ℝ) + 1 / 2) + (2 : ℕ) by push_cast; ring,
        Real.rpow_add hx, Real.rpow_natCast]
    have hpow2 : (2 * (m : ℝ) + 3) / x * Real.besselK (((m + 1 : ℕ) : ℝ) + 1 / 2) x *
        x ^ (((m + 2 : ℕ) : ℝ) + 1 / 2) =
        (2 * (m : ℝ) + 3) * (Real.besselK (((m + 1 : ℕ) : ℝ) + 1 / 2) x *
          x ^ (((m + 1 : ℕ) : ℝ) + 1 / 2)) := by
      rw [show (((m + 2 : ℕ) : ℝ) + 1 / 2) = (((m + 1 : ℕ) : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.rpow_add hx, Real.rpow_one]
      field_simp [hx.ne']
    have hterm1 : Real.besselK ((m : ℝ) + 1 / 2) x * x ^ (((m + 2 : ℕ) : ℝ) + 1 / 2) =
        ((2 * m - 1)‼ : ℝ) * √(π / 2) * Real.exp (-x) * (oddStudentTCFPoly m).eval x * x ^ 2 := by
      rw [hpow1, ← mul_assoc, ih0]
    rw [hb, add_mul, hterm1, hpow2, ih1,
      doubleFactorial_two_mul_succ_sub_one, oddStudentTCFPoly_succ_succ, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, doubleFactorial_two_mul_add_two_sub_one]
    have hne1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring

/-- General polynomial form of the Hurst characteristic function for any odd degree of freedom
$\nu = 2m + 1$ (`Convolt.tex` lines 623–625):
$\phi_{2m+1}(s) = e^{-\sqrt{2m+1}\,|s|} p_m(\sqrt{2m+1}\,|s|)$. -/
theorem hurstCF_two_mul_add_one (m : ℕ) (s : ℝ) :
    hurstCF ((2 * m + 1 : ℕ) : WithTop ℝ) s =
      Real.exp (-(√(2 * (m : ℝ) + 1) * |s|)) *
        (oddStudentTCFPoly m).eval (√(2 * (m : ℝ) + 1) * |s|) := by
  by_cases hs : s = 0
  · subst hs
    simp [hurstCF_zero]
  have hr : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hx : 0 < √(2 * (m : ℝ) + 1) * |s| := mul_pos (Real.sqrt_pos.mpr hr) (abs_pos.mpr hs)
  have hcast : ((2 * m + 1 : ℕ) : WithTop ℝ) = (((2 * (m : ℝ) + 1 : ℝ)) : WithTop ℝ) := by
    rw [show (2 * (m : ℝ) + 1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring]
    norm_cast
  rw [hcast, hurstCF_coe_of_ne_zero _ hs, show (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by ring,
    besselK_half_add_nat_mul_rpow m hx]
  have hden : Real.Gamma ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ ((m : ℝ) + 1 / 2 - 1) =
      ((2 * m - 1)‼ : ℝ) * √(π / 2) := by
    rw [Real.Gamma_nat_add_half m, Real.sqrt_div Real.pi_pos.le 2,
      show (m : ℝ) + 1 / 2 - 1 = (m : ℝ) + (-(1 / 2 : ℝ)) by ring,
      Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    field_simp
  rw [hden]
  have hdf_ne : ((2 * m - 1)‼ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne'
  have hpi2_ne : √(π / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- Closed-form characteristic function $\phi_3(s) = e^{-\sqrt{3}|s|}(1 + \sqrt{3}|s|)$
(`Convolt.tex` line 626). -/
theorem hurstCF_three (s : ℝ) :
    hurstCF (3 : WithTop ℝ) s = Real.exp (-(√3 * |s|)) * (1 + √3 * |s|) := by
  have h3 : (3 : WithTop ℝ) = ((2 * 1 + 1 : ℕ) : WithTop ℝ) := by norm_cast
  rw [h3, hurstCF_two_mul_add_one 1 s, oddStudentTCFPoly_one]
  norm_num

/-- Closed-form characteristic function $\phi_5(s) = e^{-\sqrt{5}|s|}(1 + \sqrt{5}|s| +
\frac{1}{3}(\sqrt{5}|s|)^2)$ (`Convolt.tex` line 626). -/
theorem hurstCF_five (s : ℝ) :
    hurstCF (5 : WithTop ℝ) s =
      Real.exp (-(√5 * |s|)) * (1 + √5 * |s| + (1 / 3 : ℝ) * (√5 * |s|) ^ 2) := by
  have h5 : (5 : WithTop ℝ) = ((2 * 2 + 1 : ℕ) : WithTop ℝ) := by norm_cast
  rw [h5, hurstCF_two_mul_add_one 2 s, oddStudentTCFPoly_two]
  norm_num

/-- Closed-form characteristic function $\phi_7(s) = e^{-\sqrt{7}|s|}(1 + \sqrt{7}|s| +
\frac{6}{15}(\sqrt{7}|s|)^2 + \frac{1}{15}(\sqrt{7}|s|)^3)$ (`Convolt.tex` line 627). -/
theorem hurstCF_seven (s : ℝ) :
    hurstCF (7 : WithTop ℝ) s =
      Real.exp (-(√7 * |s|)) *
        (1 + √7 * |s| + (6 / 15 : ℝ) * (√7 * |s|) ^ 2 + (1 / 15 : ℝ) * (√7 * |s|) ^ 3) := by
  have h7 : (7 : WithTop ℝ) = ((2 * 3 + 1 : ℕ) : WithTop ℝ) := by norm_cast
  rw [h7, hurstCF_two_mul_add_one 3 s, oddStudentTCFPoly_three]
  norm_num

/-- Leading-coefficient footnote check for $\nu = 13$ (`m = 6`, `Convolt.tex` line 628):
$(13 - 2)!! = 11!! = 10395$. -/
theorem leadingCoeff_oddStudentTCFPoly_six :
    (oddStudentTCFPoly 6).leadingCoeff = 1 / 10395 := by
  rw [leadingCoeff_oddStudentTCFPoly]
  have h11 : (2 * (6 : ℕ) - 1)‼ = 10395 := by decide
  rw [h11]
  norm_num

end OddDegreeCF

/-! ### 5. Closed-Form Densities $f_{t_1+t_3}(y)$ and $f_{t_1+t_5}(y)$ (`lines 634–646`) -/

section OddPairDensities

private lemma integrableOn_pow_mul_cexp_neg (n : ℕ) {α : ℝ} (hα : 0 < α) (y : ℝ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ n * Complex.exp (-(((α : ℂ) + Complex.I * y) * s)))
      (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hα).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
    Real.norm_eq_abs, abs_of_nonneg hs.le, sub_zero, le_rfl]

private lemma hasDerivAt_cexp_neg_mul (w : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(w * t))) (-w * Complex.exp (-(w * s))) s := by
  have hfun : (fun t : ℝ => -(w * (t : ℂ))) = fun t : ℝ => (-w) * (t : ℂ) :=
    funext fun t => by ring
  have hlin : HasDerivAt (fun t : ℝ => -(w * (t : ℂ))) (-w) s := by
    rw [hfun]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-w)
  simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp (-(w * s))).scomp s hlin

/-- Complex half-line moment integral for `α > 0`:
$\int_0^\infty s^k e^{-(\alpha + i y)s}\,\mathrm{d}s = k! / (\alpha + i y)^{k+1}$. -/
theorem integral_Ioi_pow_mul_cexp_neg (k : ℕ) {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ k * Complex.exp (-(((α : ℂ) + Complex.I * y) * s)) =
      (k.factorial : ℂ) / ((α : ℂ) + Complex.I * y) ^ (k + 1) := by
  let w : ℂ := (α : ℂ) + Complex.I * y
  have hw_re : w.re = α := by simp [w]
  have hw_ne : w ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0
    rw [hw_re, Complex.zero_re] at hre
    linarith
  have htend_fn : ∀ n : ℕ,
      Tendsto (fun s : ℝ => -(((s : ℂ) ^ n / w) * Complex.exp (-(w * s)))) atTop (𝓝 0) := by
    intro n
    have h0 : Tendsto (fun s : ℝ => s ^ n * Real.exp (-(α * s))) atTop (𝓝 0) := by
      have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop hα)
      have hsc : Tendsto (fun s : ℝ => (α ^ n)⁻¹ * ((α * s) ^ n * Real.exp (-(α * s))))
          atTop (𝓝 ((α ^ n)⁻¹ * 0)) := hlim.const_mul _
      rw [mul_zero] at hsc
      refine hsc.congr fun s => ?_
      have hαn : α ^ n ≠ 0 := pow_ne_zero n hα.ne'
      rw [mul_pow]
      field_simp
    refine squeeze_zero_norm' (a := fun s : ℝ => s ^ n * Real.exp (-(α * s)) / ‖w‖) ?_
      (by simpa using h0.div_const ‖w‖)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_exp,
      Complex.neg_re, Real.norm_eq_abs, abs_of_nonneg hs,
      show (w * (s : ℂ)).re = α * s by dsimp only [w]; simp]
    rw [div_mul_eq_mul_div]
  change ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ k * Complex.exp (-(w * s)) =
    (k.factorial : ℂ) / w ^ (k + 1)
  induction k with
  | zero =>
    let F : ℝ → ℂ := fun s => -((1 : ℂ) / w * Complex.exp (-(w * s)))
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt F ((s : ℂ) ^ 0 * Complex.exp (-(w * s))) s := fun s _ => by
      refine (((hasDerivAt_cexp_neg_mul w s).const_mul ((1 : ℂ) / w)).neg).congr_deriv ?_
      simp [pow_zero]
      field_simp [hw_ne]
    have hint0 := integrableOn_pow_mul_cexp_neg 0 hα y
    have htop0 : Tendsto F atTop (𝓝 0) := by simpa [F, pow_zero] using htend_fn 0
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint0 htop0]
    simp [F]
  | succ k ih =>
    let F : ℝ → ℂ := fun s => -(((s : ℂ) ^ (k + 1) / w) * Complex.exp (-(w * s)))
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt F
          ((s : ℂ) ^ (k + 1) * Complex.exp (-(w * s)) -
            (((k + 1 : ℕ) : ℂ) / w) * ((s : ℂ) ^ k * Complex.exp (-(w * s)))) s := by
      intro s _
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) / w)
          (((k + 1 : ℕ) : ℂ) * (s : ℂ) ^ k / w) s := by
        simpa [Function.comp_def, smul_eq_mul, Nat.cast_add, Nat.cast_one] using
          ((Complex.ofRealCLM.hasDerivAt (x := s)).pow (k + 1)).div_const w
      refine ((hp.mul (hasDerivAt_cexp_neg_mul w s)).neg).congr_deriv ?_
      field_simp [hw_ne]
      ring
    have hfnk := integrableOn_pow_mul_cexp_neg k hα y
    have hfnk1 := integrableOn_pow_mul_cexp_neg (k + 1) hα y
    have hint_diff : IntegrableOn
        (fun s : ℝ => (s : ℂ) ^ (k + 1) * Complex.exp (-(w * s)) -
          (((k + 1 : ℕ) : ℂ) / w) * ((s : ℂ) ^ k * Complex.exp (-(w * s))))
        (Set.Ioi 0) :=
      hfnk1.sub (hfnk.const_mul _)
    have hzero := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff
      (htend_fn (k + 1))
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, MeasureTheory.integral_sub hfnk1 (hfnk.const_mul _),
      MeasureTheory.integral_const_mul, ih] at hzero
    have heq : ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ (k + 1) * Complex.exp (-(w * s)) =
        (((k + 1 : ℕ) : ℂ) / w) * ((k.factorial : ℂ) / w ^ (k + 1)) :=
      sub_eq_zero.mp hzero
    rw [heq, Nat.factorial_succ]
    push_cast
    rw [pow_succ']
    field_simp [hw_ne]
    ring

/-- Real half-line cosine-exponential moment integral for `α > 0`:
$\int_0^\infty s^k e^{-\alpha s}\cos(s y)\,\mathrm{d}s =
k!\,\mathrm{Re}[(\alpha + i y)^{-(k+1)}]$. -/
theorem integral_Ioi_pow_mul_exp_neg_mul_cos (k : ℕ) {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-α * s) * Real.cos (s * y) =
      (k.factorial : ℝ) * (((α : ℂ) + Complex.I * y) ^ (-(k + 1 : ℤ))).re := by
  let w : ℂ := (α : ℂ) + Complex.I * y
  have hint := integrableOn_pow_mul_cexp_neg k hα y
  have hre := congrArg Complex.re (integral_Ioi_pow_mul_cexp_neg k hα y)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
  have hlhs :
      ∫ s in Set.Ioi (0 : ℝ), Complex.reCLM ((s : ℂ) ^ k * Complex.exp (-(w * s))) =
        ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-α * s) * Real.cos (s * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hexp : -(w * (s : ℂ)) = ((-α * s : ℝ) : ℂ) + ((-(s * y) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]; push_cast; ring
    rw [Complex.reCLM_apply, hexp, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hrhs :
      ((k.factorial : ℂ) / w ^ (k + 1)).re =
        (k.factorial : ℝ) * (w ^ (-(k + 1 : ℤ))).re := by
    rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
  rw [hlhs, hrhs] at hre
  exact hre

private lemma re_div_zpow_of_real_add_mul_I (a : ℝ) (ha : 0 < a) (y : ℝ) (n : ℕ) (num : ℂ) :
    (num / ((a : ℂ) + Complex.I * y) ^ n).re =
      (num * ((a : ℂ) - Complex.I * y) ^ n).re / (a ^ 2 + y ^ 2) ^ n := by
  let z : ℂ := (a : ℂ) + Complex.I * y
  have hz_ne : z ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith
  have hconj : starRingEnd ℂ z = (a : ℂ) - Complex.I * y := by
    simp [z, Complex.conj_I, sub_eq_add_neg]
  have hmul : z * starRingEnd ℂ z = ((a ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    simp [z, Complex.normSq_apply, sq]
  have hden_ne : (a ^ 2 + y ^ 2 : ℝ) ^ n ≠ 0 := by positivity
  have hdiv :
      num / z ^ n =
        (num * ((a : ℂ) - Complex.I * y) ^ n) / (((a ^ 2 + y ^ 2) ^ n : ℝ) : ℂ) := by
    rw [div_eq_div_iff (pow_ne_zero n hz_ne) (Complex.ofReal_ne_zero.mpr hden_ne), ← hconj,
      Complex.ofReal_pow]
    calc num * ((a ^ 2 + y ^ 2 : ℝ) : ℂ) ^ n
        = num * (z * starRingEnd ℂ z) ^ n := by rw [← hmul]
      _ = num * (starRingEnd ℂ z) ^ n * z ^ n := by rw [mul_pow]; ring
  have hre := congrArg Complex.re hdiv
  rw [hre, Complex.div_ofReal_re]

private lemma integrableOn_pow_mul_exp_neg_mul_cos (k : ℕ) {α : ℝ} (hα : 0 < α) (y : ℝ) :
    IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-α * s) * Real.cos (s * y)) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hα).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.le k),
    abs_of_pos (Real.exp_pos _), neg_mul]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hs.le k) (Real.exp_pos _).le)
    (Real.abs_cos_le_one _)

/-- Half-line Fourier integral for $t_1 + t_3$ (`Convolt.tex` line 637, where the source wrote
$\int_{-\infty}^{\infty}$ on the LHS for the half-line value; the two-sided integral is twice
this value, while `line 641` divides by $\pi$ rather than $2\pi$ and is exact). -/
theorem integral_Ioi_t1_add_t3_cos (y : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), (1 + √3 * s) * Real.exp (-(1 + √3) * s) * Real.cos (s * y) =
      ((Complex.I * y + 2 * √3 + 1) / (Complex.I * y + √3 + 1) ^ 2).re := by
  let α : ℝ := 1 + √3
  have hα : 0 < α := by positivity
  have hfun :
      (fun s : ℝ => (1 + √3 * s) * Real.exp (-α * s) * Real.cos (s * y)) =
        fun s : ℝ =>
          s ^ 0 * Real.exp (-α * s) * Real.cos (s * y) +
            √3 * (s ^ 1 * Real.exp (-α * s) * Real.cos (s * y)) := by
    funext s; ring
  have h0 := integrableOn_pow_mul_exp_neg_mul_cos 0 hα y
  have h1 := (integrableOn_pow_mul_exp_neg_mul_cos 1 hα y).const_mul (√3)
  rw [show -(1 + √3) = -α by rfl, hfun, integral_add h0 h1, integral_const_mul,
    integral_Ioi_pow_mul_exp_neg_mul_cos 0 hα y, integral_Ioi_pow_mul_exp_neg_mul_cos 1 hα y]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, zpow_neg]
  let z : ℂ := (α : ℂ) + Complex.I * y
  have hz_ne : z ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith
  have heq :
      (Complex.I * y + 2 * √3 + 1) / (Complex.I * y + √3 + 1) ^ 2 =
        z⁻¹ + (√3 : ℂ) * (z ^ 2)⁻¹ := by
    have hzeq : Complex.I * y + √3 + 1 = z := by dsimp only [z, α]; push_cast; ring
    rw [hzeq, inv_eq_one_div, inv_eq_one_div]
    field_simp [hz_ne]
    dsimp only [z, α]
    push_cast
    ring
  have hre_eq := congrArg Complex.re heq
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    at hre_eq
  rw [hre_eq, show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, zpow_one,
    show (1 : ℤ) + 1 = (2 : ℕ) by norm_num, zpow_natCast]

/-- Rational real-part simplification for $f_{t_1+t_3}(y)$ (`Convolt.tex` line 641). -/
theorem re_t1_add_t3_formula (y : ℝ) :
    ((Complex.I * y + 2 * √3 + 1) / (Complex.I * y + √3 + 1) ^ 2).re =
      (y ^ 2 + 16 + 10 * √3) / (y ^ 2 + 4 + 2 * √3) ^ 2 := by
  have hden : Complex.I * y + √3 + 1 = ((1 + √3 : ℝ) : ℂ) + Complex.I * y := by
    push_cast; ring
  rw [hden, re_div_zpow_of_real_add_mul_I (1 + √3) (by positivity) y 2]
  have hden_sq : (1 + √3) ^ 2 + y ^ 2 = y ^ 2 + 4 + 2 * √3 := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt zero_le_three
    linarith [show (1 + √3) ^ 2 = 1 + 2 * √3 + √3 ^ 2 by ring]
  have hnum_re :
      ((Complex.I * y + 2 * √3 + 1) * (((1 + √3 : ℝ) : ℂ) - Complex.I * y) ^ 2).re =
        y ^ 2 + 16 + 10 * √3 := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt zero_le_three
    have h3cube : √3 ^ 3 = 3 * √3 := by calc √3 ^ 3 = √3 ^ 2 * √3 := by ring
      _ = 3 * √3 := by rw [h3]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, sq,
      mul_zero, zero_mul, one_mul, sub_zero, zero_sub, zero_add]
    ring_nf
    linarith
  rw [hden_sq, hnum_re]

/-- Closed-form marginal density for $t_1 + t_3$ (`Convolt.tex` line 641) connected directly to
`convTMarginalPDFReal`:
$f_{t_1+t_3}(y) = \frac{1}{\pi} \frac{y^2 + 16 + 10\sqrt{3}}{(y^2 + 4 + 2\sqrt{3})^2}$. -/
theorem convTMarginalPDFReal_t1_add_t3 (y : ℝ) :
    convTMarginalPDFReal (fun _ : Fin 2 => Unit) 0 unitPairVec 1 ![(1 : WithTop ℝ), 3] y =
      (1 / π) * (y ^ 2 + 16 + 10 * √3) / (y ^ 2 + 4 + 2 * √3) ^ 2 := by
  rw [convTMarginalPDFReal_def]
  have h1 : (0 : WithTop ℝ) < 1 := zero_lt_one
  have h3 : (0 : WithTop ℝ) < (3 : WithTop ℝ) := by
    change ((0 : ℝ) : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ)
    exact WithTop.coe_pos.mpr (by norm_num)
  have hint :
      ∫ s in Set.Ioi (0 : ℝ),
          (Complex.exp (-Complex.I * s * y) *
            charFun
              ((convTMeasure (fun _ : Fin 2 => Unit) 0 1 ![(1 : WithTop ℝ), 3]).map
                (fun x => ⟪unitPairVec, x⟫)) s).re =
        ∫ s in Set.Ioi (0 : ℝ), (1 + √3 * s) * Real.exp (-(1 + √3) * s) * Real.cos (s * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    have harg : -Complex.I * (s : ℂ) * (y : ℂ) = ((-(s * y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [charFun_map_inner_convTMeasure_pair h1 h3, hurstCF_one, hurstCF_three, abs_of_pos hs,
      ← Complex.ofReal_mul, harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    calc Real.cos (s * y) * (Real.exp (-s) * (Real.exp (-(√3 * s)) * (1 + √3 * s)))
        = (1 + √3 * s) * (Real.exp (-s) * Real.exp (-(√3 * s))) * Real.cos (s * y) := by ring
      _ = (1 + √3 * s) * Real.exp (-(1 + √3) * s) * Real.cos (s * y) := by
          rw [← Real.exp_add, show -s + -(√3 * s) = -(1 + √3) * s by ring]
  rw [hint, integral_Ioi_t1_add_t3_cos, re_t1_add_t3_formula, mul_div_assoc']

/-- Exact Lebesgue density representation for `studentTMeasure 1 ∗ studentTMeasure 3`
(`Convolt.tex` line 641). -/
theorem conv_studentTMeasure_one_three_eq_withDensity :
    TauCeti.Probability.studentTMeasure 1 ∗ TauCeti.Probability.studentTMeasure 3 =
      volume.withDensity fun y : ℝ =>
        ENNReal.ofReal ((1 / π) * (y ^ 2 + 16 + 10 * √3) / (y ^ 2 + 4 + 2 * √3) ^ 2) := by
  have h3 : (0 : WithTop ℝ) < (3 : WithTop ℝ) := by
    change ((0 : ℝ) : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ)
    exact WithTop.coe_pos.mpr (by norm_num)
  have hν : ∀ k : Fin 2, 0 < (![(1 : WithTop ℝ), 3] k) := fun k => by
    fin_cases k
    · exact zero_lt_one
    · exact h3
  have h1 : (1 : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) := rfl
  have h3_eq : (3 : WithTop ℝ) = ((3 : ℝ) : WithTop ℝ) := rfl
  rw [← map_inner_convTMeasure_pair_eq_conv_studentT zero_lt_one (by norm_num : (0 : ℝ) < 3),
    ← h1, ← h3_eq,
    map_inner_convTMeasure_eq_withDensity (fun _ : Fin 2 => Unit) 0 unitPairVec 1 hν
      exists_colBlock_one_unitPairVec_ne_zero]
  simp_rw [convTMarginalPDFReal_t1_add_t3]

/-- Closed-form marginal density for $t_1 + t_5$ (`Convolt.tex` line 645) connected directly to
`convTMarginalPDFReal`:
$f_{t_1+t_5}(y) = \frac{1}{\pi} \frac{y^4 + 2(11 + 3\sqrt{5})y^2 + \frac{8}{3}(131 + 61\sqrt{5})}
{(y^2 + 2(3 + \sqrt{5}))^3}$. -/
theorem convTMarginalPDFReal_t1_add_t5 (y : ℝ) :
    convTMarginalPDFReal (fun _ : Fin 2 => Unit) 0 unitPairVec 1 ![(1 : WithTop ℝ), 5] y =
      (1 / π) * (y ^ 4 + 2 * (11 + 3 * √5) * y ^ 2 + (8 / 3 : ℝ) * (131 + 61 * √5)) /
        (y ^ 2 + 2 * (3 + √5)) ^ 3 := by
  rw [convTMarginalPDFReal_def]
  let α : ℝ := 1 + √5
  have hα : 0 < α := by positivity
  have h1 : (0 : WithTop ℝ) < 1 := zero_lt_one
  have h5 : (0 : WithTop ℝ) < (5 : WithTop ℝ) := by
    change ((0 : ℝ) : WithTop ℝ) < ((5 : ℝ) : WithTop ℝ)
    exact WithTop.coe_pos.mpr (by norm_num)
  have hint :
      ∫ s in Set.Ioi (0 : ℝ),
          (Complex.exp (-Complex.I * s * y) *
            charFun
              ((convTMeasure (fun _ : Fin 2 => Unit) 0 1 ![(1 : WithTop ℝ), 5]).map
                (fun x => ⟪unitPairVec, x⟫)) s).re =
        ∫ s in Set.Ioi (0 : ℝ),
          (s ^ 0 * Real.exp (-α * s) * Real.cos (s * y) +
            √5 * (s ^ 1 * Real.exp (-α * s) * Real.cos (s * y)) +
            (5 / 3 : ℝ) * (s ^ 2 * Real.exp (-α * s) * Real.cos (s * y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    have harg : -Complex.I * (s : ℂ) * (y : ℂ) = ((-(s * y) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [charFun_map_inner_convTMeasure_pair h1 h5, hurstCF_one, hurstCF_five, abs_of_pos hs,
      ← Complex.ofReal_mul, harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hsq5 : (√5 * s) ^ 2 = 5 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hexp : Real.exp (-s) * Real.exp (-(√5 * s)) = Real.exp (-α * s) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    calc Real.cos (s * y) *
          (Real.exp (-s) * (Real.exp (-(√5 * s)) * (1 + √5 * s + 1 / 3 * (√5 * s) ^ 2)))
        = Real.cos (s * y) *
            ((Real.exp (-s) * Real.exp (-(√5 * s))) * (1 + √5 * s + 5 / 3 * s ^ 2)) := by
          rw [hsq5]; ring
      _ = Real.cos (s * y) * (Real.exp (-α * s) * (1 + √5 * s + 5 / 3 * s ^ 2)) := by
          rw [hexp]
      _ = s ^ 0 * Real.exp (-α * s) * Real.cos (s * y) +
            √5 * (s ^ 1 * Real.exp (-α * s) * Real.cos (s * y)) +
            5 / 3 * (s ^ 2 * Real.exp (-α * s) * Real.cos (s * y)) := by
          ring
  have hi0 := integrableOn_pow_mul_exp_neg_mul_cos 0 hα y
  have hi1 := (integrableOn_pow_mul_exp_neg_mul_cos 1 hα y).const_mul (√5)
  have hi2 := (integrableOn_pow_mul_exp_neg_mul_cos 2 hα y).const_mul (5 / 3 : ℝ)
  have hi01 :
      IntegrableOn
        (fun s : ℝ =>
          s ^ 0 * Real.exp (-α * s) * Real.cos (s * y) +
            √5 * (s ^ 1 * Real.exp (-α * s) * Real.cos (s * y)))
        (Set.Ioi 0) :=
    hi0.add hi1
  rw [hint, integral_add hi01 hi2, integral_add hi0 hi1, integral_const_mul, integral_const_mul,
    integral_Ioi_pow_mul_exp_neg_mul_cos 0 hα y, integral_Ioi_pow_mul_exp_neg_mul_cos 1 hα y,
    integral_Ioi_pow_mul_exp_neg_mul_cos 2 hα y]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, one_mul, zpow_neg]
  let z : ℂ := (α : ℂ) + Complex.I * y
  have hz_ne : z ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith
  have hcomb :
      ((z ^ (((0 : ℕ) : ℤ) + 1))⁻¹).re + √5 * ((z ^ ((1 : ℤ) + 1))⁻¹).re +
          (5 / 3 : ℝ) * (2 * ((z ^ ((2 : ℤ) + 1))⁻¹).re) =
        ((z ^ 2 + (√5 : ℂ) * z + (10 / 3 : ℂ)) / z ^ 3).re := by
    have heq :
        (z ^ 2 + (√5 : ℂ) * z + (10 / 3 : ℂ)) / z ^ 3 =
          z⁻¹ + (√5 : ℂ) * (z ^ 2)⁻¹ + (5 / 3 : ℂ) * (2 * (z ^ 3)⁻¹) := by
      simp only [inv_eq_one_div]
      field_simp [hz_ne]
      ring
    have hre_eq := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im,
      zero_div, zero_mul, sub_zero] at hre_eq
    rw [hre_eq, show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, zpow_one,
      show (1 : ℤ) + 1 = (2 : ℕ) by norm_num, zpow_natCast,
      show (2 : ℤ) + 1 = (3 : ℕ) by norm_num, zpow_natCast]
  have hrat :
      ((z ^ 2 + (√5 : ℂ) * z + (10 / 3 : ℂ)) / z ^ 3).re =
        (y ^ 4 + 2 * (11 + 3 * √5) * y ^ 2 + (8 / 3 : ℝ) * (131 + 61 * √5)) /
          (y ^ 2 + 2 * (3 + √5)) ^ 3 := by
    change ((z ^ 2 + (√5 : ℂ) * z + (10 / 3 : ℂ)) / ((α : ℂ) + Complex.I * y) ^ 3).re = _
    rw [re_div_zpow_of_real_add_mul_I α hα y 3]
    have hden_sq : α ^ 2 + y ^ 2 = y ^ 2 + 2 * (3 + √5) := by
      dsimp only [α]
      have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linarith [show (1 + √5) ^ 2 = 1 + 2 * √5 + √5 ^ 2 by ring]
    have hnum_re :
        ((z ^ 2 + (√5 : ℂ) * z + (10 / 3 : ℂ)) * ((α : ℂ) - Complex.I * y) ^ 3).re =
          y ^ 4 + 2 * (11 + 3 * √5) * y ^ 2 + (8 / 3 : ℝ) * (131 + 61 * √5) := by
      have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h5_3 : √5 ^ 3 = 5 * √5 := by calc √5 ^ 3 = √5 ^ 2 * √5 := by ring
        _ = 5 * √5 := by rw [h5sq]
      have h5_4 : √5 ^ 4 = 25 := by calc √5 ^ 4 = (√5 ^ 2) ^ 2 := by ring
        _ = 25 := by rw [h5sq]; norm_num
      have h5_5 : √5 ^ 5 = 25 * √5 := by calc √5 ^ 5 = (√5 ^ 2) ^ 2 * √5 := by ring
        _ = 25 * √5 := by rw [h5sq]; norm_num
      dsimp only [z, α]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, pow_two, pow_three,
        Complex.div_ofNat_re, Complex.div_ofNat_im,
        mul_zero, zero_mul, one_mul, sub_zero, zero_sub, zero_add]
      ring_nf
      rw [h5sq, h5_3, h5_4, h5_5]
      ring
    rw [hden_sq, hnum_re]
  dsimp only [z] at hcomb hrat
  rw [hcomb, hrat, mul_div_assoc']

/-- Exact Lebesgue density representation for `studentTMeasure 1 ∗ studentTMeasure 5`
(`Convolt.tex` line 645). -/
theorem conv_studentTMeasure_one_five_eq_withDensity :
    TauCeti.Probability.studentTMeasure 1 ∗ TauCeti.Probability.studentTMeasure 5 =
      volume.withDensity fun y : ℝ =>
        ENNReal.ofReal
          ((1 / π) * (y ^ 4 + 2 * (11 + 3 * √5) * y ^ 2 + (8 / 3 : ℝ) * (131 + 61 * √5)) /
            (y ^ 2 + 2 * (3 + √5)) ^ 3) := by
  have h5 : (0 : WithTop ℝ) < (5 : WithTop ℝ) := by
    change ((0 : ℝ) : WithTop ℝ) < ((5 : ℝ) : WithTop ℝ)
    exact WithTop.coe_pos.mpr (by norm_num)
  have hν : ∀ k : Fin 2, 0 < (![(1 : WithTop ℝ), 5] k) := fun k => by
    fin_cases k
    · exact zero_lt_one
    · exact h5
  have h1 : (1 : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) := rfl
  have h5_eq : (5 : WithTop ℝ) = ((5 : ℝ) : WithTop ℝ) := rfl
  rw [← map_inner_convTMeasure_pair_eq_conv_studentT zero_lt_one (by norm_num : (0 : ℝ) < 5),
    ← h1, ← h5_eq,
    map_inner_convTMeasure_eq_withDensity (fun _ : Fin 2 => Unit) 0 unitPairVec 1 hν
      exists_colBlock_one_unitPairVec_ne_zero]
  simp_rw [convTMarginalPDFReal_t1_add_t5]

end OddPairDensities

end Papers.arxiv_2404_00864
