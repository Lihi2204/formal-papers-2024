module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v1), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import TauCeti.Probability.Distributions.Affine

/-!
# Generalized Inverse Gaussian Basics, Special Cases, Bessel Identities, and Reparametrization

This module formalizes the foundational properties of the generalized inverse Gaussian distribution
$\mathrm{GIG}(p, a, b)$ from `arXiv:2401.00749v1`, connecting `ProbabilityTheory.gigMeasure` and
`ProbabilityTheory.gigKernel` to their special and boundary families, establishing half-integer
modified Bessel identities, and developing the $(\omega, \eta)$ scale-shape reparametrization.

## Main declarations

* **Inverse Gaussian special cases and reciprocity**: `gigNormConst_neg_one_half`,
  `gigNormConst_one_half`, `gigPDFReal_neg_one_half`, `gigMeasure_neg_one_half`,
  `hasLaw_gigMeasure_neg_one_half`, `gigMeasure_one_half`, `hasLaw_gigMeasure_one_half`, and
  `hasLaw_inv_gigMeasure`.
* **Gamma and inverse-gamma boundary kernels**: `gigKernel_zero_right_eq_mul_gammaPDFReal` and
  `gigKernel_zero_left_eq_mul_inverseGammaPDFReal`.
* **Half-integer modified Bessel formulas and recurrence**: `besselK_neg_one_half`,
  `besselK_add_one`, and `besselK_neg_one_half_div_three_halves`.
* **$(\omega, \eta)$ reparametrization and scale invariance**: `gigOmega`, `gigEta`, `gigParamA`,
  `gigParamB`, round-trip parameter bijections (`gigParamA_gigOmega_gigEta`,
  `gigParamB_gigOmega_gigEta`, `gigOmega_gigParamA_gigParamB`, `gigEta_gigParamA_gigParamB`),
  `gigAltPDFReal`, `gigAltMeasure`, `gigAltPDFReal_of_pos`, `gigAltPDFReal_scale`,
  `gigAltMeasure_eq_map_mul`, and `hasLaw_gigMeasure_of_scale`.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v1`):
  - Section 1 & Section 1.1: GIG density form (`gigPDFReal_eq_rpow_div`), Gamma (`b = 0`) and
    inverse-gamma (`a = 0`) boundary kernels (`gigKernel_zero_right_eq_mul_gammaPDFReal`,
    `gigKernel_zero_left_eq_mul_inverseGammaPDFReal`), `p = ±1/2` inverse Gaussian reductions,
    and reciprocal law `1 / X ~ GIG(p, a, b)` for `X ~ GIG(-p, b, a)`.
  - Section 3: half-integer modified Bessel closed forms and three-term recurrence
    (`besselK_neg_one_half`, `besselK_add_one`, `besselK_neg_one_half_div_three_halves`).
  - Appendix B.1 (Section 3.1 in the authors' appendix roadmap): `(ω, η)` reparametrization
    `ω = √(a * b)`, `η = √(b / a)` and exact sampling by rescaling `Z ~ GIG(p, ω, η = 1)` to
    `η * Z ~ GIG(p, a, b)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_00749

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### GIG density form, inverse Gaussian special cases, and reciprocity -/

/-- Equivalent presentation of `ProbabilityTheory.gigPDFReal` using `(a / b) ^ (p / 2)` in the
numerator for `0 < a`, `0 < b`, and `0 < x`. -/
theorem gigPDFReal_eq_rpow_div {p a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ProbabilityTheory.gigPDFReal p a b x =
      (a / b) ^ (p / 2) / (2 * Real.besselK p (Real.sqrt (a * b))) *
        x ^ (p - 1) * Real.exp (-(a * x + b / x) / 2) := by
  rw [ProbabilityTheory.gigPDFReal_of_pos p ha hb hx,
    ProbabilityTheory.gigNormConst_eq_div_neg ha hb]
  have hneg : (a / b) ^ (-p / 2) = ((a / b) ^ (p / 2))⁻¹ := by
    rw [show -p / 2 = -(p / 2) by ring, Real.rpow_neg (div_pos ha hb).le]
  have hne2 : Real.besselK p (Real.sqrt (a * b)) ≠ 0 :=
    (Real.besselK_pos p (Real.sqrt_pos.mpr (mul_pos ha hb))).ne'
  rw [hneg]
  field_simp [hne2]

/-- Exact GIG normalizing constant at `p = -1 / 2`:
`gigNormConst (-1 / 2) a b = √(2 * π / b) * exp (-√(a * b))` for `0 < a` and `0 < b`. -/
theorem gigNormConst_neg_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.gigNormConst (-1 / 2) a b =
      Real.sqrt (2 * Real.pi / b) * Real.exp (-Real.sqrt (a * b)) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsqrt_ab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab
  have hK : Real.besselK (-1 / 2) (Real.sqrt (a * b)) =
      Real.sqrt (Real.pi / (2 * Real.sqrt (a * b))) * Real.exp (-Real.sqrt (a * b)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left,
      Real.besselK_one_half hsqrt_ab]
  have hpref : 2 * (b / a) ^ ((-1 / 2 : ℝ) / 2) * Real.sqrt (Real.pi / (2 * Real.sqrt (a * b))) =
      Real.sqrt (2 * Real.pi / b) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hpow : ((b / a) ^ ((-1 / 2 : ℝ) / 2)) ^ 2 = Real.sqrt (a / b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb ha).le,
        show ((-1 / 2 : ℝ) / 2) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (div_pos hb ha).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
    rw [mul_pow, mul_pow, hpow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
    exact (Real.sq_sqrt hb.le).symm
  rw [ProbabilityTheory.gigNormConst_def, hK]
  linear_combination Real.exp (-Real.sqrt (a * b)) * hpref

/-- Exact GIG normalizing constant at `p = 1 / 2`:
`gigNormConst (1 / 2) a b = √(2 * π / a) * exp (-√(a * b))` for `0 < a` and `0 < b`. -/
theorem gigNormConst_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.gigNormConst (1 / 2) a b =
      Real.sqrt (2 * Real.pi / a) * Real.exp (-Real.sqrt (a * b)) := by
  rw [← ProbabilityTheory.gigNormConst_neg_swap ha hb,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num, gigNormConst_neg_one_half hb ha, mul_comm b a]

/-- Pointwise identification of the `GIG(-1 / 2, a, b)` real density with the inverse Gaussian
density `InvGauss(√(b / a), b)` for `0 < a` and `0 < b`. -/
theorem gigPDFReal_neg_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ProbabilityTheory.gigPDFReal (-1 / 2) a b x =
      TauCeti.Probability.inverseGaussianPDFReal (Real.sqrt (b / a)) b x := by
  have hμ : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  rcases le_or_gt x 0 with hx | hx
  · rw [ProbabilityTheory.gigPDFReal_of_nonpos (-1 / 2) a b hx,
      TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hx]
  · rw [ProbabilityTheory.gigPDFReal_of_pos (-1 / 2) ha hb hx,
      gigNormConst_neg_one_half ha hb,
      TauCeti.Probability.inverseGaussianPDFReal_of_pos hμ hb hx]
    have hpref : x ^ (-1 / 2 - 1 : ℝ) / Real.sqrt (2 * Real.pi / b) =
        Real.sqrt (b / (2 * Real.pi * x ^ 3)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      have hxp : (x ^ (-1 / 2 - 1 : ℝ)) ^ 2 = (x ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
          show (-1 / 2 - 1 : ℝ) * (2 : ℕ) = -(3 : ℕ) by norm_num,
          Real.rpow_neg hx.le, Real.rpow_natCast]
      rw [div_pow, hxp, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hb.ne', Real.pi_ne_zero, hx.ne']
    have hexp : -(a * x + b / x) / 2 + Real.sqrt (a * b) =
        -(b * (x - Real.sqrt (b / a)) ^ 2) / (2 * (Real.sqrt (b / a)) ^ 2 * x) := by
      have hμsq : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
      have hmul : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
        nth_rw 1 [← Real.sqrt_sq ha.le]
        rw [← Real.sqrt_mul (sq_nonneg a)]
        congr 1; field_simp [ha.ne']
      rw [sub_sq, hμsq, ← hmul]
      field_simp [ha.ne', hb.ne', hx.ne']
      ring
    calc x ^ (-1 / 2 - 1 : ℝ) * Real.exp (-(a * x + b / x) / 2) /
          (Real.sqrt (2 * Real.pi / b) * Real.exp (-Real.sqrt (a * b)))
        = (x ^ (-1 / 2 - 1 : ℝ) / Real.sqrt (2 * Real.pi / b)) *
            (Real.exp (-(a * x + b / x) / 2) / Real.exp (-Real.sqrt (a * b))) := by ring
      _ = Real.sqrt (b / (2 * Real.pi * x ^ 3)) *
            Real.exp (-(a * x + b / x) / 2 + Real.sqrt (a * b)) := by
          rw [hpref, ← Real.exp_sub, sub_neg_eq_add]
      _ = Real.sqrt (b / (2 * Real.pi * x ^ 3)) *
            Real.exp (-(b * (x - Real.sqrt (b / a)) ^ 2) /
              (2 * (Real.sqrt (b / a)) ^ 2 * x)) := by
          rw [hexp]

/-- Measure-level identification of `GIG(-1 / 2, a, b)` with `InvGauss(√(b / a), b)` for
`0 < a` and `0 < b`. -/
theorem gigMeasure_neg_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.gigMeasure (-1 / 2) a b =
      TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (b / a)) b := by
  rw [ProbabilityTheory.gigMeasure_eq_withDensity,
    TauCeti.Probability.inverseGaussianMeasure_eq_withDensity]
  congr 1; funext x
  rw [ProbabilityTheory.gigPDF_eq_ofReal, TauCeti.Probability.inverseGaussianPDF_eq_ofReal,
    gigPDFReal_neg_one_half ha hb x]

/-- Random-variable identification for `p = -1 / 2`: a variable distributed as `GIG(-1 / 2, a, b)`
has law `InvGauss(√(b / a), b)` for `0 < a` and `0 < b`. -/
theorem hasLaw_gigMeasure_neg_one_half {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gigMeasure (-1 / 2) a b) P) :
    ProbabilityTheory.HasLaw X
      (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (b / a)) b) P := by
  rwa [gigMeasure_neg_one_half ha hb] at hX

/-- Reciprocal inverse Gaussian characterization of `GIG(1 / 2, a, b)`: for `0 < a` and `0 < b`,
`gigMeasure (1 / 2) a b` is the pushforward of `InvGauss(√(a / b), a)` under `Inv.inv`. -/
theorem gigMeasure_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.gigMeasure (1 / 2) a b =
      (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (a / b)) a).map Inv.inv := by
  rw [← gigMeasure_neg_one_half hb ha, ProbabilityTheory.map_inv_gigMeasure,
    show -(-1 / 2 : ℝ) = 1 / 2 by norm_num]

/-- Parameter reciprocity for random variables: if `X ~ GIG(-p, b, a)`, then
`X⁻¹ ~ GIG(p, a, b)`. -/
theorem hasLaw_inv_gigMeasure {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {X : Ω → ℝ} {p a b : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gigMeasure (-p) b a) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (X ω)⁻¹) (ProbabilityTheory.gigMeasure p a b) P := by
  have hmap : (ProbabilityTheory.gigMeasure (-p) b a).map Inv.inv =
      ProbabilityTheory.gigMeasure p a b := by
    rw [ProbabilityTheory.map_inv_gigMeasure, neg_neg]
  exact (ProbabilityTheory.HasLaw.mk measurable_inv.aemeasurable hmap).comp hX

/-- Random-variable characterization of `GIG(1 / 2, a, b)`: if `X ~ InvGauss(√(a / b), a)`, then
`X⁻¹ ~ GIG(1 / 2, a, b)` for `0 < a` and `0 < b`. -/
theorem hasLaw_gigMeasure_one_half {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : ProbabilityTheory.HasLaw X
      (TauCeti.Probability.inverseGaussianMeasure (Real.sqrt (a / b)) a) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (X ω)⁻¹)
      (ProbabilityTheory.gigMeasure (1 / 2) a b) P := by
  rw [← gigMeasure_neg_one_half hb ha] at hX
  exact hasLaw_inv_gigMeasure (by simpa only [neg_div, neg_neg] using hX)

/-! ### Gamma and inverse-gamma boundary kernels -/

/-- Gamma boundary case (`b = 0`): for `0 < p`, `0 < a`, and `x ≠ 0`, `gigKernel p a 0 x` equals
`(Γ(p) / (a / 2) ^ p) * gammaPDFReal p (a / 2) x`. The exclusion `x ≠ 0` is sharp when `p = 1`,
where `gigKernel 1 a 0 0 = 0` while `gammaPDFReal 1 (a / 2) 0 = a / 2`. -/
theorem gigKernel_zero_right_eq_mul_gammaPDFReal {p a : ℝ} (hp : 0 < p) (ha : 0 < a) {x : ℝ}
    (hx : x ≠ 0) :
    ProbabilityTheory.gigKernel p a 0 x =
      (Real.Gamma p / (a / 2) ^ p) * ProbabilityTheory.gammaPDFReal p (a / 2) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ProbabilityTheory.gigKernel_of_nonpos p a 0 hlt.le]
    have hpdf0 : ENNReal.ofReal (ProbabilityTheory.gammaPDFReal p (a / 2) x) = 0 :=
      ProbabilityTheory.gammaPDF_of_neg hlt
    have hle : ProbabilityTheory.gammaPDFReal p (a / 2) x ≤ 0 := ENNReal.ofReal_eq_zero.mp hpdf0
    have hge : 0 ≤ ProbabilityTheory.gammaPDFReal p (a / 2) x :=
      ProbabilityTheory.gammaPDFReal_nonneg hp (half_pos ha) x
    rw [le_antisymm hle hge, mul_zero]
  · rw [ProbabilityTheory.gigKernel_of_pos p a 0 hgt,
      TauCeti.Probability.gammaPDFReal_of_nonneg hgt.le]
    have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    have har : (a / 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos (half_pos ha) p).ne'
    rw [zero_div, add_zero, show -(a * x) / 2 = -(a / 2 * x) by ring]
    field_simp [hG, har]

/-- Inverse-gamma boundary case (`a = 0`): for `p < 0` and `0 < b`, `gigKernel p 0 b x` equals
`(Γ(-p) / (b / 2) ^ (-p)) * inverseGammaPDFReal (-p) (b / 2) x` everywhere on `ℝ`. -/
theorem gigKernel_zero_left_eq_mul_inverseGammaPDFReal {p b : ℝ} (hp : p < 0) (hb : 0 < b)
    (x : ℝ) :
    ProbabilityTheory.gigKernel p 0 b x =
      (Real.Gamma (-p) / (b / 2) ^ (-p)) *
        TauCeti.Probability.inverseGammaPDFReal (-p) (b / 2) x := by
  conv_lhs =>
    rw [show p = (p - 1) + 1 by ring, show b = 2 * (b / 2) by ring,
      ← ProbabilityTheory.giwDiagPowerExpKernel_eq_gigKernel]
  rw [ProbabilityTheory.giwDiagPowerExpKernel_eq_mul_inverseGammaPDFReal
    (by linarith : p - 1 < -1) (half_pos hb)]
  simp only [show -(p - 1) - 1 = -p by ring]

/-! ### Half-integer modified Bessel formulas and recurrence -/

/-- Closed form `K_{-1 / 2}(z) = √(π / (2 * z)) * exp (-z)` for `0 < z`. -/
theorem besselK_neg_one_half {z : ℝ} (hz : 0 < z) :
    Real.besselK (-1 / 2) z = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left, Real.besselK_one_half hz]

/-- Three-term contiguous order recurrence `K_{ν + 1}(z) = (2 * ν / z) * K_ν(z) + K_{ν - 1}(z)`
for `0 < z`. -/
theorem besselK_add_one (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    Real.besselK (ν + 1) z = 2 * ν / z * Real.besselK ν z + Real.besselK (ν - 1) z := by
  linarith [Real.besselK_add_one_sub_besselK_sub_one ν hz]

/-- Base-case mixing weight identity `K_{-1 / 2}(z) / K_{3 / 2}(z) = z / (1 + z)` for `0 < z`. -/
theorem besselK_neg_one_half_div_three_halves {z : ℝ} (hz : 0 < z) :
    Real.besselK (-1 / 2) z / Real.besselK (3 / 2) z = z / (1 + z) := by
  rw [besselK_neg_one_half hz, Real.besselK_three_halves hz]
  have hpos : Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _)
  field_simp [hpos, hz.ne']
  ring

/-! ### The `(ω, η)` reparametrization and scale invariance -/

/-- Concentration parameter `ω = √(a * b)` in the `(ω, η)` GIG parametrization. -/
def gigOmega (a b : ℝ) : ℝ := Real.sqrt (a * b)

/-- Unfolds `gigOmega` to `√(a * b)`. -/
theorem gigOmega_def (a b : ℝ) : gigOmega a b = Real.sqrt (a * b) := rfl

/-- Scale parameter `η = √(b / a)` in the `(ω, η)` GIG parametrization. -/
def gigEta (a b : ℝ) : ℝ := Real.sqrt (b / a)

/-- Unfolds `gigEta` to `√(b / a)`. -/
theorem gigEta_def (a b : ℝ) : gigEta a b = Real.sqrt (b / a) := rfl

/-- Inverse map recovering `a = ω / η` from `(ω, η)`. -/
def gigParamA (ω η : ℝ) : ℝ := ω / η

/-- Unfolds `gigParamA` to `ω / η`. -/
theorem gigParamA_def (ω η : ℝ) : gigParamA ω η = ω / η := rfl

/-- Inverse map recovering `b = ω * η` from `(ω, η)`. -/
def gigParamB (ω η : ℝ) : ℝ := ω * η

/-- Unfolds `gigParamB` to `ω * η`. -/
theorem gigParamB_def (ω η : ℝ) : gigParamB ω η = ω * η := rfl

/-- Strict positivity of `gigOmega a b` for `0 < a` and `0 < b`. -/
theorem gigOmega_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gigOmega a b := by
  rw [gigOmega_def]; exact Real.sqrt_pos.mpr (mul_pos ha hb)

/-- Strict positivity of `gigEta a b` for `0 < a` and `0 < b`. -/
theorem gigEta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gigEta a b := by
  rw [gigEta_def]; exact Real.sqrt_pos.mpr (div_pos hb ha)

/-- Round-trip recovery `a = gigParamA (gigOmega a b) (gigEta a b)` for `0 < a` and `0 < b`. -/
theorem gigParamA_gigOmega_gigEta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigParamA (gigOmega a b) (gigEta a b) = a := by
  rw [gigParamA_def, gigOmega_def, gigEta_def, Real.sqrt_mul ha.le, Real.sqrt_div hb.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
  exact Real.sq_sqrt ha.le

/-- Round-trip recovery `b = gigParamB (gigOmega a b) (gigEta a b)` for `0 < a` and `0 < b`. -/
theorem gigParamB_gigOmega_gigEta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigParamB (gigOmega a b) (gigEta a b) = b := by
  rw [gigParamB_def, gigOmega_def, gigEta_def,
    ← Real.sqrt_mul (mul_nonneg ha.le hb.le), show a * b * (b / a) = b ^ 2 by field_simp [ha.ne'],
    Real.sqrt_sq hb.le]

/-- Round-trip recovery `ω = gigOmega (gigParamA ω η) (gigParamB ω η)` for `0 < ω` and
`0 < η`. -/
theorem gigOmega_gigParamA_gigParamB {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    gigOmega (gigParamA ω η) (gigParamB ω η) = ω := by
  rw [gigOmega_def, gigParamA_def, gigParamB_def,
    show ω / η * (ω * η) = ω ^ 2 by field_simp [hη.ne'], Real.sqrt_sq hω.le]

/-- Round-trip recovery `η = gigEta (gigParamA ω η) (gigParamB ω η)` for `0 < ω` and
`0 < η`. -/
theorem gigEta_gigParamA_gigParamB {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    gigEta (gigParamA ω η) (gigParamB ω η) = η := by
  rw [gigEta_def, gigParamA_def, gigParamB_def,
    show ω * η / (ω / η) = η ^ 2 by field_simp [hω.ne', hη.ne'], Real.sqrt_sq hη.le]

/-- Real-valued PDF of the GIG distribution in the `(ω, η)` parametrization, defined by pullback
along `(ω / η, ω * η)`. -/
def gigAltPDFReal (p ω η x : ℝ) : ℝ := ProbabilityTheory.gigPDFReal p (ω / η) (ω * η) x

/-- Unfolds `gigAltPDFReal` to `ProbabilityTheory.gigPDFReal p (ω / η) (ω * η) x`. -/
theorem gigAltPDFReal_def (p ω η x : ℝ) :
    gigAltPDFReal p ω η x = ProbabilityTheory.gigPDFReal p (ω / η) (ω * η) x := rfl

/-- GIG measure in the `(ω, η)` parametrization, defined by pullback along `(ω / η, ω * η)`. -/
def gigAltMeasure (p ω η : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gigMeasure p (ω / η) (ω * η)

/-- Unfolds `gigAltMeasure` to `ProbabilityTheory.gigMeasure p (ω / η) (ω * η)`. -/
theorem gigAltMeasure_def (p ω η : ℝ) :
    gigAltMeasure p ω η = ProbabilityTheory.gigMeasure p (ω / η) (ω * η) := rfl

/-- In `(ω, η)` coordinates, `gigAltPDFReal` vanishes on `(-∞, 0]`. -/
@[simp]
theorem gigAltPDFReal_of_nonpos (p ω η : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gigAltPDFReal p ω η x = 0 := by
  rw [gigAltPDFReal_def, ProbabilityTheory.gigPDFReal_of_nonpos p (ω / η) (ω * η) hx]

/-- Under `(gigOmega a b, gigEta a b)`, `gigAltPDFReal` recovers `gigPDFReal` for `0 < a` and
`0 < b`. -/
theorem gigAltPDFReal_gigOmega_gigEta (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    gigAltPDFReal p (gigOmega a b) (gigEta a b) x = ProbabilityTheory.gigPDFReal p a b x := by
  rw [gigAltPDFReal_def, ← gigParamA_def, ← gigParamB_def,
    gigParamA_gigOmega_gigEta ha hb, gigParamB_gigOmega_gigEta ha hb]

/-- Under `(gigOmega a b, gigEta a b)`, `gigAltMeasure` recovers `gigMeasure` for `0 < a` and
`0 < b`. -/
theorem gigAltMeasure_gigOmega_gigEta (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigAltMeasure p (gigOmega a b) (gigEta a b) = ProbabilityTheory.gigMeasure p a b := by
  rw [gigAltMeasure_def, ← gigParamA_def, ← gigParamB_def,
    gigParamA_gigOmega_gigEta ha hb, gigParamB_gigOmega_gigEta ha hb]

/-- For `0 < ω` and `0 < η`, `gigAltMeasure p ω η` is a probability measure. -/
theorem isProbabilityMeasure_gigAltMeasure (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    MeasureTheory.IsProbabilityMeasure (gigAltMeasure p ω η) := by
  rw [gigAltMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gigMeasure p (div_pos hω hη) (mul_pos hω hη)

/-- Closed-form density in the `(ω, η)` parametrization:
`(1 / (2 * η ^ p * K_p(ω))) * x ^ (p - 1) * exp (-(ω / 2) * (x / η + η / x))` for `0 < ω`,
`0 < η`, and `0 < x`. -/
theorem gigAltPDFReal_of_pos {p ω η x : ℝ} (hω : 0 < ω) (hη : 0 < η) (hx : 0 < x) :
    gigAltPDFReal p ω η x =
      (1 / (2 * η ^ p * Real.besselK p ω)) * x ^ (p - 1) *
        Real.exp (-(ω / 2) * (x / η + η / x)) := by
  have hnorm : ProbabilityTheory.gigNormConst p (ω / η) (ω * η) =
      2 * η ^ p * Real.besselK p ω := by
    rw [ProbabilityTheory.gigNormConst_def,
      show ω * η / (ω / η) = η ^ 2 by field_simp [hω.ne', hη.ne'],
      show ω / η * (ω * η) = ω ^ 2 by field_simp [hη.ne'], Real.sqrt_sq hω.le,
      ← Real.rpow_natCast η 2, ← Real.rpow_mul hη.le,
      show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
  have hexp : -((ω / η) * x + ω * η / x) / 2 = -(ω / 2) * (x / η + η / x) := by
    field_simp [hη.ne', hx.ne']
  rw [gigAltPDFReal_def,
    ProbabilityTheory.gigPDFReal_of_pos p (div_pos hω hη) (mul_pos hω hη) hx, hnorm, hexp]
  ring

/-- Scale identity for the `(ω, η)` density:
`gigAltPDFReal p ω η x = η⁻¹ * gigAltPDFReal p ω 1 (x / η)` for `0 < ω` and `0 < η`. -/
theorem gigAltPDFReal_scale {p ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) (x : ℝ) :
    gigAltPDFReal p ω η x = η⁻¹ * gigAltPDFReal p ω 1 (x / η) := by
  rcases le_or_gt x 0 with hx | hx
  · have hxd : x / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hη.le
    rw [gigAltPDFReal_of_nonpos p ω η hx, gigAltPDFReal_of_nonpos p ω 1 hxd, mul_zero]
  · have hxd : 0 < x / η := div_pos hx hη
    rw [gigAltPDFReal_of_pos hω hη hx, gigAltPDFReal_of_pos hω one_pos hxd,
      Real.one_rpow, div_one, one_div_div, Real.div_rpow hx.le hη.le]
    have hpow : η * η ^ (p - 1) = η ^ p := by
      nth_rw 1 [← Real.rpow_one η]
      rw [← Real.rpow_add hη, show 1 + (p - 1) = p by ring]
    have hK : Real.besselK p ω ≠ 0 := (Real.besselK_pos p hω).ne'
    have hp1 : η ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    have hpp : η ^ p ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    rw [← hpow]
    field_simp [hη.ne', hK, hp1, hpp]

/-- Measure-level scale invariance: `gigAltMeasure p ω η` is the pushforward of the unit-scale law
`gigAltMeasure p ω 1` under `z ↦ η * z` for `0 < ω` and `0 < η`. -/
theorem gigAltMeasure_eq_map_mul {p ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    gigAltMeasure p ω η = (gigAltMeasure p ω 1).map (fun z ↦ η * z) := by
  have hfun : (fun z : ℝ ↦ η * z) = fun z ↦ 0 + η * z := funext fun z ↦ (zero_add _).symm
  rw [gigAltMeasure_def, gigAltMeasure_def, ProbabilityTheory.gigMeasure_eq_withDensity,
    ProbabilityTheory.gigMeasure_eq_withDensity, hfun,
    TauCeti.Probability.map_affine_withDensity_volume _ hη.ne']
  congr 1; funext x
  rw [TauCeti.Probability.affineDensity_apply, sub_zero, abs_of_pos hη,
    ProbabilityTheory.gigPDF_eq_ofReal, ProbabilityTheory.gigPDF_eq_ofReal,
    ← gigAltPDFReal_def, ← gigAltPDFReal_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le), ← gigAltPDFReal_scale hω hη x]

/-- Scale-normalized simulation law: if `Z ~ gigAltMeasure p (gigOmega a b) 1`, then
`gigEta a b * Z ~ gigMeasure p a b` for `0 < a` and `0 < b`. -/
theorem hasLaw_gigMeasure_of_scale {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {Z : Ω → ℝ} {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : ProbabilityTheory.HasLaw Z (gigAltMeasure p (gigOmega a b) 1) P) :
    ProbabilityTheory.HasLaw (fun ω₀ ↦ gigEta a b * Z ω₀)
      (ProbabilityTheory.gigMeasure p a b) P := by
  have hmap : (gigAltMeasure p (gigOmega a b) 1).map (fun z ↦ gigEta a b * z) =
      ProbabilityTheory.gigMeasure p a b := by
    rw [← gigAltMeasure_eq_map_mul (gigOmega_pos ha hb) (gigEta_pos ha hb),
      gigAltMeasure_gigOmega_gigEta p ha hb]
  exact (ProbabilityTheory.HasLaw.mk (measurable_const_mul (gigEta a b)).aemeasurable hmap).comp hZ

end Papers.arxiv_2401_00749

end
