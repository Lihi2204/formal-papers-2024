module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v3), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2401_00749.Basic
public import Papers.arxiv_2401_00749.HalfIntegerRecursion
public import Papers.arxiv_2401_00749.InverseGaussianMixture

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Reparametrized GIG Propositions in $(\omega, \eta)$ Coordinates

This module formalizes Appendix B.2 (Section 3.2 in the authors' appendix roadmap) of Peña and
Jauch (`arXiv:2401.00749v3`), restating
Propositions 1, 2, 4, and 5 in the $(\omega, \eta) = (\sqrt{ab}, \sqrt{b/a})$ parametrization
(with the corrected inverse Gaussian mean $\sqrt{\omega \eta^2 / (\omega + 2 \eta y)}$ for
$p < -1 / 2$), working under standard Lean axioms.

## Main declarations

* `gigAltMixWeight`, `gigAltMixWeight_def`, `gigAltMixWeight_eq_gigMixWeight`: mixture weight
  $\tau = K_{p - 2}(\omega) / K_p(\omega)$ in $(\omega, \eta)$ coordinates.
* `mixtAltNegConst`, `mixtAltNegPDFReal`, `mixtAltNegPDF`, `mixtAltNegMeasure`,
  `mixtAltPosConst`, `mixtAltPosPDFReal`, `mixtAltPosPDF`, `mixtAltPosMeasure`: mixing densities
  and probability measures on $(0, \infty)$ for $p < -1 / 2$ and $-1 / 2 < p$.
* `gigAltPDFReal_eq_integral_invGauss_neg`, `gigAltPDFReal_eq_integral_invGauss_pos`:
  reparametrized Proposition 1 (continuous inverse Gaussian mixture representation).
* `mixtAltNegCondXKernel`, `mixtAltPosCondXKernel`, `mixtAltNeg_compProd_swap_eq`,
  `condKernel_mixtAltNeg_ae_eq`, `mixtAltPos_compProd_swap_eq`, `condKernel_mixtAltPos_ae_eq`:
  reparametrized Proposition 2 (bivariate joint reversal and conditional kernel disintegration).
* `gigAltMixPDFReal`, `gigAltMixMeasure`, `gigAltMeasure_eq_map_add_expMeasure`,
  `hasLaw_add_exp_of_gigAltMix`: reparametrized Proposition 4 (convolution representation for
  $p > 1$).
* `gigAltCdfRecurrenceTerm`, `cdf_gigAltMeasure_recurrence`,
  `cdf_gigAltMeasure_halfInt_recurrence`: reparametrized Proposition 5 (CDF recurrence and
  half-integer specialization).

## Source correspondence

* `output.tex` (`arXiv:2401.00749v3`), Appendix B.2 (Section 3.2 in the authors' appendix roadmap,
  lines 727--824).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2401_00749

/-! ### Appendix B.2 (roadmap Section 3.2): Propositions in the `(ω, η)` parametrization -/

/-- Mixture weight `τ = K_{p - 2}(ω) / K_p(ω)` in `(ω, η)` coordinates. -/
def gigAltMixWeight (p ω : ℝ) : ℝ := Real.besselK (p - 2) ω / Real.besselK p ω

/-- Unfolds `gigAltMixWeight`. -/
theorem gigAltMixWeight_def (p ω : ℝ) :
    gigAltMixWeight p ω = Real.besselK (p - 2) ω / Real.besselK p ω := by rfl

private lemma gigParamA_mul_gigParamB {ω η : ℝ} (hη : η ≠ 0) :
    gigParamA ω η * gigParamB ω η = ω ^ 2 := by
  rw [gigParamA_def, gigParamB_def]; field_simp [hη]

private lemma sqrt_gigParamA_mul_gigParamB {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    Real.sqrt (gigParamA ω η * gigParamB ω η) = ω := by
  rw [gigParamA_mul_gigParamB hη.ne', Real.sqrt_sq hω.le]

/-- Equivalence between `gigAltMixWeight p ω` and `gigMixWeight p (ω / η) (ω * η)`. -/
theorem gigAltMixWeight_eq_gigMixWeight (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    gigAltMixWeight p ω = gigMixWeight p (gigParamA ω η) (gigParamB ω η) := by
  rw [gigAltMixWeight_def, gigMixWeight_def, sqrt_gigParamA_mul_gigParamB hω hη]

/-- Strict positivity of `gigAltMixWeight p ω` for `0 < ω`. -/
theorem gigAltMixWeight_pos {p ω : ℝ} (hω : 0 < ω) : 0 < gigAltMixWeight p ω := by
  rw [gigAltMixWeight_eq_gigMixWeight p hω one_pos]
  exact gigMixWeight_pos (div_pos hω one_pos) (mul_pos hω one_pos)

/-- For `1 < p` and `0 < ω`, `gigAltMixWeight p ω < 1`. -/
theorem gigAltMixWeight_lt_one {p ω : ℝ} (hp : 1 < p) (hω : 0 < ω) :
    gigAltMixWeight p ω < 1 := by
  rw [gigAltMixWeight_eq_gigMixWeight p hω one_pos]
  exact gigMixWeight_lt_one hp (div_pos hω one_pos) (mul_pos hω one_pos)

/-- Normalizing constant `Z₀` in `(ω, η)` coordinates for `p < -1 / 2`. -/
def mixtAltNegConst (p ω η : ℝ) : ℝ :=
  Real.sqrt 2 * Real.Gamma (-p - 1 / 2) * Real.besselK p ω *
    ω ^ (1 / 2 : ℝ) * η ^ (p + 1 / 2) / Real.sqrt Real.pi

/-- Unfolds `mixtAltNegConst`. -/
theorem mixtAltNegConst_def (p ω η : ℝ) :
    mixtAltNegConst p ω η =
      Real.sqrt 2 * Real.Gamma (-p - 1 / 2) * Real.besselK p ω *
        ω ^ (1 / 2 : ℝ) * η ^ (p + 1 / 2) / Real.sqrt Real.pi := by rfl

/-- Equivalence between `mixtAltNegConst` and `mixtNegConst` under `(ω / η, ω * η)`. -/
theorem mixtAltNegConst_eq_mixtNegConst (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    mixtAltNegConst p ω η = mixtNegConst p (gigParamA ω η) (gigParamB ω η) := by
  rw [mixtAltNegConst_def, mixtNegConst_def, sqrt_gigParamA_mul_gigParamB hω hη,
    gigParamA_def, gigParamB_def, Real.mul_rpow hω.le hη.le, Real.div_rpow hω.le hη.le]
  have hωp : ω ^ (1 / 2 : ℝ) = ω ^ ((p + 1) / 2) / ω ^ (p / 2) := by
    rw [← Real.rpow_sub hω]; congr 1; ring
  have hηp : η ^ (p + 1 / 2) = η ^ ((p + 1) / 2) * η ^ (p / 2) := by
    rw [← Real.rpow_add hη]; congr 1; ring
  rw [hωp, hηp]
  field_simp [(Real.rpow_pos_of_pos hω _).ne', (Real.rpow_pos_of_pos hη _).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Real-valued mixing density `f_Y(y)` in `(ω, η)` coordinates for `p < -1 / 2`. -/
def mixtAltNegPDFReal (p ω η y : ℝ) : ℝ :=
  if 0 < ω ∧ 0 < η ∧ p < -1 / 2 ∧ 0 < y then
    (1 / mixtAltNegConst p ω η) * y ^ (-(p + 3 / 2)) *
      Real.exp (-ω * Real.sqrt (1 + 2 * η * y / ω))
  else 0

/-- Unfolds `mixtAltNegPDFReal`. -/
theorem mixtAltNegPDFReal_def (p ω η y : ℝ) :
    mixtAltNegPDFReal p ω η y =
      if 0 < ω ∧ 0 < η ∧ p < -1 / 2 ∧ 0 < y then
        (1 / mixtAltNegConst p ω η) * y ^ (-(p + 3 / 2)) *
          Real.exp (-ω * Real.sqrt (1 + 2 * η * y / ω))
      else 0 := by rfl

/-- Pointwise agreement of `mixtAltNegPDFReal` with `mixtNegPDFReal p (ω / η) (ω * η)`. -/
theorem mixtAltNegPDFReal_eq_mixtNegPDFReal (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η)
    (y : ℝ) :
    mixtAltNegPDFReal p ω η y = mixtNegPDFReal p (gigParamA ω η) (gigParamB ω η) y := by
  have ha : 0 < gigParamA ω η := div_pos hω hη
  have hb : 0 < gigParamB ω η := mul_pos hω hη
  rcases le_or_gt y 0 with hy | hy
  · rw [mixtAltNegPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hy) h.2.2.2,
      mixtNegPDFReal_of_nonpos _ _ _ hy]
  · rcases lt_or_ge p (-1 / 2) with hp | hp
    · have hrad : gigParamB ω η * (gigParamA ω η + 2 * y) = ω ^ 2 * (1 + 2 * η * y / ω) := by
        rw [gigParamA_def, gigParamB_def]; field_simp [hω.ne', hη.ne']
      have hsqrt : Real.sqrt (gigParamB ω η * (gigParamA ω η + 2 * y)) =
          ω * Real.sqrt (1 + 2 * η * y / ω) := by
        rw [hrad, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
      rw [mixtAltNegPDFReal_def, ite_eq_left ⟨hω, hη, hp, hy⟩, mixtNegPDFReal_of_pos ha hb hp hy,
        mixtAltNegConst_eq_mixtNegConst p hω hη, hsqrt, neg_mul]
    · rw [mixtAltNegPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hp) h.2.2.1,
        mixtNegPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hp) h.2.2.1]

/-- Nonnegativity of `mixtAltNegPDFReal`. -/
theorem mixtAltNegPDFReal_nonneg (p ω η y : ℝ) : 0 ≤ mixtAltNegPDFReal p ω η y := by
  by_cases h : 0 < ω ∧ 0 < η
  · rw [mixtAltNegPDFReal_eq_mixtNegPDFReal p h.1 h.2]; exact mixtNegPDFReal_nonneg _ _ _ _
  · rw [mixtAltNegPDFReal_def, ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1⟩]

/-- Measurability of `mixtAltNegPDFReal p ω η`. -/
@[fun_prop]
theorem measurable_mixtAltNegPDFReal (p ω η : ℝ) : Measurable (mixtAltNegPDFReal p ω η) := by
  by_cases h : 0 < ω ∧ 0 < η
  · simpa only [funext (mixtAltNegPDFReal_eq_mixtNegPDFReal p h.1 h.2)] using
      measurable_mixtNegPDFReal p (gigParamA ω η) (gigParamB ω η)
  · have h0 : mixtAltNegPDFReal p ω η = fun _ ↦ 0 := funext fun y ↦ by
      rw [mixtAltNegPDFReal_def, ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1⟩]
    rw [h0]; exact measurable_const

/-- `ℝ≥0∞`-valued mixing density in `(ω, η)` coordinates for `p < -1 / 2`. -/
def mixtAltNegPDF (p ω η y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (mixtAltNegPDFReal p ω η y)

/-- Mixing probability measure on `(0, ∞)` in `(ω, η)` coordinates for `p < -1 / 2`. -/
def mixtAltNegMeasure (p ω η : ℝ) : Measure ℝ := volume.withDensity (mixtAltNegPDF p ω η)

/-- Unfolds `mixtAltNegMeasure`. -/
theorem mixtAltNegMeasure_eq_withDensity (p ω η : ℝ) :
    mixtAltNegMeasure p ω η = volume.withDensity (mixtAltNegPDF p ω η) := by rfl

/-- Measure-level agreement between `mixtAltNegMeasure` and `mixtNegMeasure`. -/
theorem mixtAltNegMeasure_eq_mixtNegMeasure (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    mixtAltNegMeasure p ω η = mixtNegMeasure p (gigParamA ω η) (gigParamB ω η) := by
  rw [mixtAltNegMeasure_eq_withDensity, mixtNegMeasure_eq_withDensity]
  congr 1; funext y
  rw [mixtAltNegPDF, mixtNegPDF_eq_ofReal, mixtAltNegPDFReal_eq_mixtNegPDFReal p hω hη y]

/-- For `0 < ω`, `0 < η`, and `p < -1 / 2`, `mixtAltNegMeasure p ω η` is a probability measure.
-/
theorem isProbabilityMeasure_mixtAltNegMeasure {p ω η : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hp : p < -1 / 2) :
    IsProbabilityMeasure (mixtAltNegMeasure p ω η) := by
  rw [mixtAltNegMeasure_eq_mixtNegMeasure p hω hη]
  exact isProbabilityMeasure_mixtNegMeasure (div_pos hω hη) (mul_pos hω hη) hp

/-- Normalizing constant `Z₁` in `(ω, η)` coordinates for `-1 / 2 < p`. -/
def mixtAltPosConst (p ω η : ℝ) : ℝ :=
  Real.sqrt 2 * Real.Gamma (p + 1 / 2) * Real.besselK p ω * η ^ p / Real.sqrt Real.pi

/-- Unfolds `mixtAltPosConst`. -/
theorem mixtAltPosConst_def (p ω η : ℝ) :
    mixtAltPosConst p ω η =
      Real.sqrt 2 * Real.Gamma (p + 1 / 2) * Real.besselK p ω * η ^ p / Real.sqrt Real.pi := by
  rfl

/-- Equivalence between `mixtAltPosConst` and `mixtPosConst` under `(ω / η, ω * η)`. -/
theorem mixtAltPosConst_eq_mixtPosConst (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    mixtAltPosConst p ω η = mixtPosConst p (gigParamA ω η) (gigParamB ω η) := by
  rw [mixtAltPosConst_def, mixtPosConst_def, sqrt_gigParamA_mul_gigParamB hω hη,
    gigParamA_def, gigParamB_def, Real.mul_rpow hω.le hη.le, Real.div_rpow hω.le hη.le]
  have hηp : η ^ p = η ^ (p / 2) * η ^ (p / 2) := by rw [← Real.rpow_add hη]; congr 1; ring
  rw [hηp]
  field_simp [(Real.rpow_pos_of_pos hω _).ne', (Real.rpow_pos_of_pos hη _).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Real-valued mixing density `f_Y(y)` in `(ω, η)` coordinates for `-1 / 2 < p`. -/
def mixtAltPosPDFReal (p ω η y : ℝ) : ℝ :=
  if 0 < ω ∧ 0 < η ∧ -1 / 2 < p ∧ 0 < y then
    (1 / mixtAltPosConst p ω η) * (y ^ (p - 1 / 2) / Real.sqrt (ω * η + 2 * y)) *
      Real.exp (-ω * Real.sqrt (1 + 2 * y / (ω * η)))
  else 0

/-- Unfolds `mixtAltPosPDFReal`. -/
theorem mixtAltPosPDFReal_def (p ω η y : ℝ) :
    mixtAltPosPDFReal p ω η y =
      if 0 < ω ∧ 0 < η ∧ -1 / 2 < p ∧ 0 < y then
        (1 / mixtAltPosConst p ω η) * (y ^ (p - 1 / 2) / Real.sqrt (ω * η + 2 * y)) *
          Real.exp (-ω * Real.sqrt (1 + 2 * y / (ω * η)))
      else 0 := by rfl

/-- Pointwise agreement of `mixtAltPosPDFReal` with `mixtPosPDFReal p (ω / η) (ω * η)`. -/
theorem mixtAltPosPDFReal_eq_mixtPosPDFReal (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η)
    (y : ℝ) :
    mixtAltPosPDFReal p ω η y = mixtPosPDFReal p (gigParamA ω η) (gigParamB ω η) y := by
  have ha : 0 < gigParamA ω η := div_pos hω hη
  have hb : 0 < gigParamB ω η := mul_pos hω hη
  rcases le_or_gt y 0 with hy | hy
  · rw [mixtAltPosPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hy) h.2.2.2,
      mixtPosPDFReal_of_nonpos _ _ _ hy]
  · rcases lt_or_ge (-1 / 2) p with hp | hp
    · have hrad : gigParamA ω η * (gigParamB ω η + 2 * y) = ω ^ 2 * (1 + 2 * y / (ω * η)) := by
        rw [gigParamA_def, gigParamB_def]; field_simp [hω.ne', hη.ne']
      have hsqrt : Real.sqrt (gigParamA ω η * (gigParamB ω η + 2 * y)) =
          ω * Real.sqrt (1 + 2 * y / (ω * η)) := by
        rw [hrad, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
      rw [mixtAltPosPDFReal_def, ite_eq_left ⟨hω, hη, hp, hy⟩, mixtPosPDFReal_of_pos ha hb hp hy,
        mixtAltPosConst_eq_mixtPosConst p hω hη, hsqrt, gigParamB_def, neg_mul]
    · rw [mixtAltPosPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hp) h.2.2.1,
        mixtPosPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hp) h.2.2.1]

/-- `ℝ≥0∞`-valued mixing density in `(ω, η)` coordinates for `-1 / 2 < p`. -/
def mixtAltPosPDF (p ω η y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (mixtAltPosPDFReal p ω η y)

/-- Mixing probability measure on `(0, ∞)` in `(ω, η)` coordinates for `-1 / 2 < p`. -/
def mixtAltPosMeasure (p ω η : ℝ) : Measure ℝ := volume.withDensity (mixtAltPosPDF p ω η)

/-- Unfolds `mixtAltPosMeasure`. -/
theorem mixtAltPosMeasure_eq_withDensity (p ω η : ℝ) :
    mixtAltPosMeasure p ω η = volume.withDensity (mixtAltPosPDF p ω η) := by rfl

/-- Measure-level agreement between `mixtAltPosMeasure` and `mixtPosMeasure`. -/
theorem mixtAltPosMeasure_eq_mixtPosMeasure (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    mixtAltPosMeasure p ω η = mixtPosMeasure p (gigParamA ω η) (gigParamB ω η) := by
  rw [mixtAltPosMeasure_eq_withDensity, mixtPosMeasure_eq_withDensity]
  congr 1; funext y
  rw [mixtAltPosPDF, mixtPosPDF_eq_ofReal, mixtAltPosPDFReal_eq_mixtPosPDFReal p hω hη y]

/-- For `0 < ω`, `0 < η`, and `-1 / 2 < p`, `mixtAltPosMeasure p ω η` is a probability measure.
-/
theorem isProbabilityMeasure_mixtAltPosMeasure {p ω η : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hp : -1 / 2 < p) :
    IsProbabilityMeasure (mixtAltPosMeasure p ω η) := by
  rw [mixtAltPosMeasure_eq_mixtPosMeasure p hω hη]
  exact isProbabilityMeasure_mixtPosMeasure (div_pos hω hη) (mul_pos hω hη) hp

private lemma gigParamB_div_gigParamA_add (ω : ℝ) {η : ℝ} (hη : η ≠ 0) (y : ℝ) :
    gigParamB ω η / (gigParamA ω η + 2 * y) = ω * η ^ 2 / (ω + 2 * η * y) := by
  rw [gigParamA_def, gigParamB_def]; field_simp [hη]

private lemma gigParamB_add_div_gigParamA {ω η : ℝ} (hω : ω ≠ 0) (hη : η ≠ 0) (y : ℝ) :
    (gigParamB ω η + 2 * y) / gigParamA ω η = η ^ 2 + 2 * η * y / ω := by
  rw [gigParamA_def, gigParamB_def]; field_simp [hω, hη]

/-- Reparametrized Proposition 1 (`p < -1 / 2`): continuous inverse Gaussian mixture
representation of `gigAltPDFReal p ω η` using the repaired mean `√(ω * η ^ 2 / (ω + 2 * η * y))`.
-/
theorem gigAltPDFReal_eq_integral_invGauss_neg {p ω η x : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hp : p < -1 / 2) (hx : 0 < x) :
    gigAltPDFReal p ω η x =
      ∫ y in Ioi (0 : ℝ),
        inverseGaussianPDFReal (Real.sqrt (ω * η ^ 2 / (ω + 2 * η * y))) (ω * η) x *
          mixtAltNegPDFReal p ω η y := by
  rw [gigAltPDFReal_def, ← gigParamA_def, ← gigParamB_def,
    gigPDFReal_eq_integral_invGauss_neg (a := gigParamA ω η) (b := gigParamB ω η)
      (div_pos hω hη) (mul_pos hω hη) hp hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [gigParamB_div_gigParamA_add ω hη.ne' y,
    mixtAltNegPDFReal_eq_mixtNegPDFReal p hω hη y, gigParamB_def]

/-- Reparametrized Proposition 1 (`-1 / 2 < p`): continuous inverse Gaussian mixture
representation of `gigAltPDFReal p ω η`. -/
theorem gigAltPDFReal_eq_integral_invGauss_pos {p ω η x : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hp : -1 / 2 < p) (hx : 0 < x) :
    gigAltPDFReal p ω η x =
      ∫ y in Ioi (0 : ℝ),
        inverseGaussianPDFReal (Real.sqrt (η ^ 2 + 2 * η * y / ω)) (ω * η + 2 * y) x *
          mixtAltPosPDFReal p ω η y := by
  rw [gigAltPDFReal_def, ← gigParamA_def, ← gigParamB_def,
    gigPDFReal_eq_integral_invGauss_pos (a := gigParamA ω η) (b := gigParamB ω η)
      (div_pos hω hη) (mul_pos hω hη) hp hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [gigParamB_add_div_gigParamA hω.ne' hη.ne' y,
    mixtAltPosPDFReal_eq_mixtPosPDFReal p hω hη y, gigParamB_def]

private lemma measurable_uncurry_mixtAltNegX (ω η : ℝ) :
    Measurable (Function.uncurry fun y x : ℝ ↦
      inverseGaussianPDF (Real.sqrt (ω * η ^ 2 / (ω + 2 * η * y))) (ω * η) x) :=
  measurable_uncurry_inverseGaussianPDF.comp
    (((by fun_prop : Measurable fun q : ℝ × ℝ ↦
        Real.sqrt (ω * η ^ 2 / (ω + 2 * η * q.1))).prodMk
      measurable_const).prodMk measurable_snd)

private lemma measurable_uncurry_mixtAltPosX (ω η : ℝ) :
    Measurable (Function.uncurry fun y x : ℝ ↦
      inverseGaussianPDF (Real.sqrt (η ^ 2 + 2 * η * y / ω)) (ω * η + 2 * y) x) :=
  measurable_uncurry_inverseGaussianPDF.comp
    (((by fun_prop : Measurable fun q : ℝ × ℝ ↦
        Real.sqrt (η ^ 2 + 2 * η * q.1 / ω)).prodMk
      (by fun_prop)).prodMk measurable_snd)

/-- Inverse Gaussian conditional kernel `Y ⇝ X` in `(ω, η)` coordinates for `p < -1 / 2`, using
the repaired mean `√(ω * η ^ 2 / (ω + 2 * η * y))`. -/
def mixtAltNegCondXKernel (_p ω η : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume)
    (fun y x ↦ inverseGaussianPDF (Real.sqrt (ω * η ^ 2 / (ω + 2 * η * y))) (ω * η) x)

/-- Evaluation of `mixtAltNegCondXKernel` at `y : ℝ`. -/
@[simp]
theorem mixtAltNegCondXKernel_apply (p ω η y : ℝ) :
    mixtAltNegCondXKernel p ω η y =
      inverseGaussianMeasure (Real.sqrt (ω * η ^ 2 / (ω + 2 * η * y))) (ω * η) := by
  rw [mixtAltNegCondXKernel, Kernel.withDensity_apply _ (measurable_uncurry_mixtAltNegX ω η),
    Kernel.const_apply, inverseGaussianMeasure_eq_withDensity]

/-- Inverse Gaussian conditional kernel `Y ⇝ X` in `(ω, η)` coordinates for `-1 / 2 < p`. -/
def mixtAltPosCondXKernel (_p ω η : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume)
    (fun y x ↦ inverseGaussianPDF (Real.sqrt (η ^ 2 + 2 * η * y / ω)) (ω * η + 2 * y) x)

/-- Evaluation of `mixtAltPosCondXKernel` at `y : ℝ`. -/
@[simp]
theorem mixtAltPosCondXKernel_apply (p ω η y : ℝ) :
    mixtAltPosCondXKernel p ω η y =
      inverseGaussianMeasure (Real.sqrt (η ^ 2 + 2 * η * y / ω)) (ω * η + 2 * y) := by
  rw [mixtAltPosCondXKernel, Kernel.withDensity_apply _ (measurable_uncurry_mixtAltPosX ω η),
    Kernel.const_apply, inverseGaussianMeasure_eq_withDensity]

private lemma mixtAltNegCondXKernel_eq (p ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    mixtAltNegCondXKernel p ω η = mixtNegCondXKernel p (gigParamA ω η) (gigParamB ω η) := by
  ext y s hs; rw [mixtAltNegCondXKernel_apply, mixtNegCondXKernel_apply,
    gigParamB_div_gigParamA_add ω hη y, gigParamB_def]

private lemma mixtAltPosCondXKernel_eq (p : ℝ) {ω η : ℝ} (hω : ω ≠ 0) (hη : η ≠ 0) :
    mixtAltPosCondXKernel p ω η = mixtPosCondXKernel p (gigParamA ω η) (gigParamB ω η) := by
  ext y s hs; rw [mixtAltPosCondXKernel_apply, mixtPosCondXKernel_apply,
    gigParamB_add_div_gigParamA hω hη y, gigParamB_def]

/-- `mixtAltNegMeasure p ω η` is a finite measure for all parameters. -/
instance (p ω η : ℝ) : IsFiniteMeasure (mixtAltNegMeasure p ω η) := by
  by_cases h : 0 < ω ∧ 0 < η ∧ p < -1 / 2
  · have _ := isProbabilityMeasure_mixtAltNegMeasure h.1 h.2.1 h.2.2; infer_instance
  · have h0 : mixtAltNegPDF p ω η = 0 := funext fun y ↦ by
      rw [mixtAltNegPDF, mixtAltNegPDFReal_def, ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩,
        ENNReal.ofReal_zero]; rfl
    rw [mixtAltNegMeasure_eq_withDensity, h0, withDensity_zero]; infer_instance

/-- `mixtAltPosMeasure p ω η` is a finite measure for all parameters. -/
instance (p ω η : ℝ) : IsFiniteMeasure (mixtAltPosMeasure p ω η) := by
  by_cases h : 0 < ω ∧ 0 < η ∧ -1 / 2 < p
  · have _ := isProbabilityMeasure_mixtAltPosMeasure h.1 h.2.1 h.2.2; infer_instance
  · have h0 : mixtAltPosPDF p ω η = 0 := funext fun y ↦ by
      rw [mixtAltPosPDF, mixtAltPosPDFReal_def, ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩,
        ENNReal.ofReal_zero]; rfl
    rw [mixtAltPosMeasure_eq_withDensity, h0, withDensity_zero]; infer_instance

private lemma inverseGaussianMeasure_univ_le_one (μ lam : ℝ) :
    inverseGaussianMeasure μ lam univ ≤ 1 := by
  by_cases h : 0 < μ ∧ 0 < lam
  · have := isProbabilityMeasure_inverseGaussianMeasure h.1 h.2; simp
  · simp [inverseGaussianMeasure_of_not_pos h]

/-- `mixtAltNegCondXKernel p ω η` is a finite kernel for all parameters. -/
instance (p ω η : ℝ) : IsFiniteKernel (mixtAltNegCondXKernel p ω η) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y ↦ by
    rw [mixtAltNegCondXKernel_apply]; exact inverseGaussianMeasure_univ_le_one _ _⟩⟩

/-- `mixtAltPosCondXKernel p ω η` is a finite kernel for all parameters. -/
instance (p ω η : ℝ) : IsFiniteKernel (mixtAltPosCondXKernel p ω η) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y ↦ by
    rw [mixtAltPosCondXKernel_apply]; exact inverseGaussianMeasure_univ_le_one _ _⟩⟩

private lemma condKernel_ae_eq_of_eq_compProd_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {κ : Kernel ℝ ℝ} [IsSFiniteKernel κ] (κ₀ : Measure ℝ) [IsProbabilityMeasure κ₀]
    (hprob : ∀ x ∈ Ioi (0 : ℝ), IsProbabilityMeasure (κ x))
    (hρ : ρ = μ ⊗ₘ κ) : ρ.condKernel =ᵐ[μ] κ := by
  let κ_mk : Kernel ℝ ℝ := Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ))) κ
    (Kernel.const ℝ κ₀)
  have _ : IsMarkovKernel κ_mk := ⟨fun x ↦ by
    rw [Kernel.piecewise_apply]; split_ifs with hx
    · exact hprob x hx
    · rw [Kernel.const_apply]; infer_instance⟩
  have hae : κ_mk =ᵐ[μ] κ := by
    filter_upwards [hpos] with x hx; rw [Kernel.piecewise_apply, ite_eq_left (mem_Ioi.mpr hx)]
  have h1 : ρ = μ ⊗ₘ κ_mk := hρ.trans (Measure.compProd_congr hae.symm)
  have hfst : ρ.fst = μ := by rw [h1, Measure.fst_compProd]
  have huniq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ_mk (by rwa [hfst])
  rw [hfst] at huniq
  filter_upwards [huniq, hae] with x hx1 hx2; exact hx1.symm.trans hx2

/-- Joint reversal identity in `(ω, η)` coordinates for `p < -1 / 2`. -/
theorem mixtAltNeg_compProd_swap_eq {p ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) (hp : p < -1 / 2) :
    ((mixtAltNegMeasure p ω η) ⊗ₘ (mixtAltNegCondXKernel p ω η)).map Prod.swap =
      (gigAltMeasure p ω η) ⊗ₘ (mixtNegCondYKernel p) := by
  rw [mixtAltNegMeasure_eq_mixtNegMeasure p hω hη, mixtAltNegCondXKernel_eq p ω hη.ne',
    gigAltMeasure_def, ← gigParamA_def, ← gigParamB_def]
  exact mixtNeg_compProd_swap_eq (div_pos hω hη) (mul_pos hω hη) hp

/-- Reparametrized Proposition 2 (`p < -1 / 2`): conditional kernel disintegration of `(X, Y)`
giving `Y | X = x ~ Gamma(-(p + 1 / 2), x)` and `X | Y = y ~ InvGauss`. -/
theorem condKernel_mixtAltNeg_ae_eq {p ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) (hp : p < -1 / 2) :
    ((mixtAltNegMeasure p ω η ⊗ₘ mixtAltNegCondXKernel p ω η).map Prod.swap).condKernel =ᵐ[
        gigAltMeasure p ω η]
      mixtNegCondYKernel p := by
  have _ := isProbabilityMeasure_mixtAltNegMeasure hω hη hp
  have _ : IsProbabilityMeasure (gigAltMeasure p ω η) := by
    rw [gigAltMeasure_def]; exact isProbabilityMeasure_gigMeasure p (div_pos hω hη) (mul_pos hω hη)
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith : 0 < -(p + 1 / 2))
    one_pos
  have hpos : ∀ᵐ x ∂gigAltMeasure p ω η, 0 < x := by
    rw [gigAltMeasure_def]; exact ae_pos_gigMeasure p (gigParamA ω η) (gigParamB ω η)
  exact condKernel_ae_eq_of_eq_compProd_Ioi hpos (gammaMeasure (-(p + 1 / 2)) 1)
    (fun x hx ↦ by
      rw [mixtNegCondYKernel_apply]
      exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) hx)
    (mixtAltNeg_compProd_swap_eq hω hη hp)

/-- Joint reversal identity in `(ω, η)` coordinates for `-1 / 2 < p`. -/
theorem mixtAltPos_compProd_swap_eq {p ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) (hp : -1 / 2 < p) :
    ((mixtAltPosMeasure p ω η) ⊗ₘ (mixtAltPosCondXKernel p ω η)).map Prod.swap =
      (gigAltMeasure p ω η) ⊗ₘ (mixtPosCondYKernel p) := by
  rw [mixtAltPosMeasure_eq_mixtPosMeasure p hω hη, mixtAltPosCondXKernel_eq p hω.ne' hη.ne',
    gigAltMeasure_def, ← gigParamA_def, ← gigParamB_def]
  exact mixtPos_compProd_swap_eq (div_pos hω hη) (mul_pos hω hη) hp

/-- Reparametrized Proposition 2 (`-1 / 2 < p`): conditional kernel disintegration of `(X, Y)`
giving `Y | X = x ~ Gamma(p + 1 / 2, x⁻¹)` and `X | Y = y ~ InvGauss`. -/
theorem condKernel_mixtAltPos_ae_eq {p ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) (hp : -1 / 2 < p) :
    ((mixtAltPosMeasure p ω η ⊗ₘ mixtAltPosCondXKernel p ω η).map Prod.swap).condKernel =ᵐ[
        gigAltMeasure p ω η]
      mixtPosCondYKernel p := by
  have _ := isProbabilityMeasure_mixtAltPosMeasure hω hη hp
  have _ : IsProbabilityMeasure (gigAltMeasure p ω η) := by
    rw [gigAltMeasure_def]; exact isProbabilityMeasure_gigMeasure p (div_pos hω hη) (mul_pos hω hη)
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith : 0 < p + 1 / 2)
    one_pos
  have hpos : ∀ᵐ x ∂gigAltMeasure p ω η, 0 < x := by
    rw [gigAltMeasure_def]; exact ae_pos_gigMeasure p (gigParamA ω η) (gigParamB ω η)
  exact condKernel_ae_eq_of_eq_compProd_Ioi hpos (gammaMeasure (p + 1 / 2) 1)
    (fun x hx ↦ by
      rw [mixtPosCondYKernel_apply]
      exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) (inv_pos.mpr hx))
    (mixtAltPos_compProd_swap_eq hω hη hp)

/-- Two-component GIG mixing density in `(ω, η)` coordinates. -/
def gigAltMixPDFReal (p ω η y : ℝ) : ℝ :=
  gigAltMixWeight p ω * gigAltPDFReal (p - 2) ω η y +
    (1 - gigAltMixWeight p ω) * gigAltPDFReal (p - 1) ω η y

/-- Equivalence between `gigAltMixPDFReal` and `gigMixPDFReal`. -/
theorem gigAltMixPDFReal_eq_gigMixPDFReal (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η)
    (y : ℝ) :
    gigAltMixPDFReal p ω η y = gigMixPDFReal p (gigParamA ω η) (gigParamB ω η) y := by
  rw [gigAltMixPDFReal, gigMixPDFReal_def, gigAltMixWeight_eq_gigMixWeight p hω hη,
    gigAltPDFReal_def, gigAltPDFReal_def, gigParamA_def, gigParamB_def]

/-- Two-component GIG mixing probability measure in `(ω, η)` coordinates. -/
def gigAltMixMeasure (p ω η : ℝ) : Measure ℝ :=
  ENNReal.ofReal (gigAltMixWeight p ω) • gigAltMeasure (p - 2) ω η +
    ENNReal.ofReal (1 - gigAltMixWeight p ω) • gigAltMeasure (p - 1) ω η

/-- Unfolds `gigAltMixMeasure`. -/
theorem gigAltMixMeasure_def (p ω η : ℝ) :
    gigAltMixMeasure p ω η =
      ENNReal.ofReal (gigAltMixWeight p ω) • gigAltMeasure (p - 2) ω η +
        ENNReal.ofReal (1 - gigAltMixWeight p ω) • gigAltMeasure (p - 1) ω η := by rfl

/-- Equivalence between `gigAltMixMeasure` and `gigMixMeasure`. -/
theorem gigAltMixMeasure_eq_gigMixMeasure (p : ℝ) {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    gigAltMixMeasure p ω η = gigMixMeasure p (gigParamA ω η) (gigParamB ω η) := by
  rw [gigAltMixMeasure_def, gigMixMeasure_def, gigAltMixWeight_eq_gigMixWeight p hω hη,
    gigAltMeasure_def, gigAltMeasure_def, gigParamA_def, gigParamB_def]

/-- For `1 < p`, `0 < ω`, and `0 < η`, `gigAltMixMeasure p ω η` is a probability measure. -/
theorem isProbabilityMeasure_gigAltMixMeasure {p ω η : ℝ}
    (hp : 1 < p) (hω : 0 < ω) (hη : 0 < η) :
    IsProbabilityMeasure (gigAltMixMeasure p ω η) := by
  rw [gigAltMixMeasure_eq_gigMixMeasure p hω hη]
  exact isProbabilityMeasure_gigMixMeasure hp (div_pos hω hη) (mul_pos hω hη)

/-- Reparametrized Proposition 4: for `1 < p`, `0 < ω`, and `0 < η`, `gigAltMeasure p ω η` is the
convolution of `gigAltMixMeasure p ω η` and `Exp(ω / (2 * η))`. -/
theorem gigAltMeasure_eq_map_add_expMeasure {p ω η : ℝ}
    (hp : 1 < p) (hω : 0 < ω) (hη : 0 < η) :
    gigAltMeasure p ω η =
      ((gigAltMixMeasure p ω η).prod (ProbabilityTheory.expMeasure (ω / (2 * η)))).map
        (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
  rw [gigAltMeasure_def, gigAltMixMeasure_eq_gigMixMeasure p hω hη, gigParamA_def, gigParamB_def,
    show ω / (2 * η) = (ω / η) / 2 by ring]
  exact gigMeasure_eq_map_add_expMeasure hp (div_pos hω hη) (mul_pos hω hη)

/-- Random-variable form of Reparametrized Proposition 4: if `Y ~ gigAltMixMeasure p ω η` and
`E ~ Exp(ω / (2 * η))` are independent, then `Y + E ~ gigAltMeasure p ω η`. -/
theorem hasLaw_add_exp_of_gigAltMix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y E : Ω → ℝ} {p ω η : ℝ} (hp : 1 < p) (hω : 0 < ω) (hη : 0 < η)
    (hY : ProbabilityTheory.HasLaw Y (gigAltMixMeasure p ω η) P)
    (hE : ProbabilityTheory.HasLaw E (ProbabilityTheory.expMeasure (ω / (2 * η))) P)
    (hIndep : ProbabilityTheory.IndepFun Y E P) :
    ProbabilityTheory.HasLaw (fun z ↦ Y z + E z) (gigAltMeasure p ω η) P := by
  rw [gigAltMeasure_def]
  rw [gigAltMixMeasure_eq_gigMixMeasure p hω hη, gigParamA_def, gigParamB_def] at hY
  have hE' : ProbabilityTheory.HasLaw E (ProbabilityTheory.expMeasure ((ω / η) / 2)) P := by
    simpa only [show ω / (2 * η) = (ω / η) / 2 by ring] using hE
  exact hasLaw_add_exp_of_gigMix hp (div_pos hω hη) (mul_pos hω hη) hY hE' hIndep

/-- Upper-incomplete-gamma correction term `I_p(x)` in `(ω, η)` coordinates. -/
def gigAltCdfRecurrenceTerm (p ω η x : ℝ) : ℝ :=
  let tau := gigAltMixWeight p ω
  (tau * ω ^ (p - 2) / (2 ^ (p - 1) * Real.besselK (p - 2) ω)) *
      Real.upperIncompleteGamma (2 - p) (ω * η / (2 * x)) +
    ((1 - tau) * ω ^ (p - 1) / (2 ^ p * Real.besselK (p - 1) ω)) *
      Real.upperIncompleteGamma (1 - p) (ω * η / (2 * x))

/-- Unfolds `gigAltCdfRecurrenceTerm`. -/
theorem gigAltCdfRecurrenceTerm_def (p ω η x : ℝ) :
    gigAltCdfRecurrenceTerm p ω η x =
      (gigAltMixWeight p ω * ω ^ (p - 2) / (2 ^ (p - 1) * Real.besselK (p - 2) ω)) *
          Real.upperIncompleteGamma (2 - p) (ω * η / (2 * x)) +
        ((1 - gigAltMixWeight p ω) * ω ^ (p - 1) / (2 ^ p * Real.besselK (p - 1) ω)) *
          Real.upperIncompleteGamma (1 - p) (ω * η / (2 * x)) := by rfl

/-- Equivalence between `gigAltCdfRecurrenceTerm` and `gigCdfRecurrenceTerm`. -/
theorem gigAltCdfRecurrenceTerm_eq_gigCdfRecurrenceTerm (p : ℝ) {ω η : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (x : ℝ) :
    gigAltCdfRecurrenceTerm p ω η x =
      gigCdfRecurrenceTerm p (gigParamA ω η) (gigParamB ω η) x := by
  have hab : gigParamA ω η * gigParamB ω η = ω ^ 2 := gigParamA_mul_gigParamB hη.ne'
  have hp2 : (ω ^ 2) ^ ((p - 2) / 2) = ω ^ (p - 2) := by
    rw [← Real.rpow_natCast ω 2, ← Real.rpow_mul hω.le]; congr 1; norm_num; ring
  have hp1 : (ω ^ 2) ^ ((p - 1) / 2) = ω ^ (p - 1) := by
    rw [← Real.rpow_natCast ω 2, ← Real.rpow_mul hω.le]; congr 1; norm_num; ring
  rw [gigAltCdfRecurrenceTerm_def, gigCdfRecurrenceTerm_def,
    gigAltMixWeight_eq_gigMixWeight p hω hη, sqrt_gigParamA_mul_gigParamB hω hη, hab, hp2, hp1,
    gigParamB_def]

/-- Reparametrized Proposition 5: exact CDF recurrence for `gigAltMeasure p ω η` for all `p : ℝ`,
`0 < ω`, `0 < η`, and `0 < x`. -/
theorem cdf_gigAltMeasure_recurrence {p ω η x : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hx : 0 < x) :
    ProbabilityTheory.cdf (gigAltMeasure p ω η) x =
      gigAltMixWeight p ω * ProbabilityTheory.cdf (gigAltMeasure (p - 2) ω η) x +
        (1 - gigAltMixWeight p ω) * ProbabilityTheory.cdf (gigAltMeasure (p - 1) ω η) x -
        Real.exp (-(ω * x / (2 * η))) * gigAltCdfRecurrenceTerm p ω η x := by
  rw [gigAltMeasure_def, gigAltMeasure_def, gigAltMeasure_def,
    gigAltMixWeight_eq_gigMixWeight p hω hη,
    gigAltCdfRecurrenceTerm_eq_gigCdfRecurrenceTerm p hω hη x,
    gigParamA_def, gigParamB_def, show -(ω * x / (2 * η)) = -(ω / η) * x / 2 by ring]
  exact cdf_gigMeasure_recurrence (div_pos hω hη) (mul_pos hω hη) hx

/-- Half-integer specialization of `cdf_gigAltMeasure_recurrence` at `p = (k : ℝ) + 1 / 2`. -/
theorem cdf_gigAltMeasure_halfInt_recurrence (k : ℤ) {ω η x : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hx : 0 < x) :
    ProbabilityTheory.cdf (gigAltMeasure ((k : ℝ) + 1 / 2) ω η) x =
      gigAltMixWeight ((k : ℝ) + 1 / 2) ω *
          ProbabilityTheory.cdf (gigAltMeasure (((k - 2 : ℤ) : ℝ) + 1 / 2) ω η) x +
        (1 - gigAltMixWeight ((k : ℝ) + 1 / 2) ω) *
          ProbabilityTheory.cdf (gigAltMeasure (((k - 1 : ℤ) : ℝ) + 1 / 2) ω η) x -
        Real.exp (-(ω * x / (2 * η))) *
          gigAltCdfRecurrenceTerm ((k : ℝ) + 1 / 2) ω η x := by
  have h := cdf_gigAltMeasure_recurrence (p := (k : ℝ) + 1 / 2) hω hη hx
  push_cast
  simpa only [show (k : ℝ) + 1 / 2 - 2 = (k : ℝ) - 2 + 1 / 2 by ring,
    show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 + 1 / 2 by ring] using h

end Papers.arxiv_2401_00749

end
