module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabin Poudel, Yasemin Sengul, L. Angela
   Mihai, "Deformation localisation in stretched liquid crystal elastomers", arXiv:2406.05476
   (v1), https://arxiv.org/abs/2406.05476v1, DOI: https://doi.org/10.1007/s42558-024-00063-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05476.UniaxialNecking
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Monotone.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Calibrated Order Parameter and Tensile Necking Instability

Formalization of the deformation-dependent nematic order calibration and tensile necking
instability analysis in Section 2 (`\label{sec:necking}`, equation `(9)`) of Poudel, Şengül, and
Mihai (`arXiv:2406.05476v1`) under standard Lean axioms:

- Calibrated uniaxial order parameter `Q(λ)` (eq. `(9)`), bounds `0 < Q(λ) < 3 / 4 < 1`, first
  derivative `Q'(λ) > 0`, and strict monotonicity on `ℝ`.
- Nondimensionalised strain-energy function `w(η, λ) = W^{(lce)} / μ⁽²⁾`, scaling relation
  `μ₂ * w(μ₁ / μ₂, λ) = W^{(lce)}`, `C^∞` smoothness on `(0, ∞)`, and exact first and second
  derivative formulas `nondimNeckingFirstDerivFormula` and `nondimNeckingSecondDerivFormula`.
- Interval-certified sign changes at `η = 3`: positive curvature at `λ = 11/10`, `127/100`,
  `137/100`, `3/2` and negative curvature at `λ = 128/100`, `33/25`, `136/100`, proving
  `exists_necking_critical_stretches` (`λ₁ ∈ (1.27, 1.28)` and `λ₂ ∈ (1.36, 1.37)`),
  documenting the `0.37` print typo (`necking_erratum_empty_interval`), and proving necking
  suppression at `λ = 33 / 25` for `η ≥ 5` (`no_necking_at_mid_large_eta`).

## Main declarations

- `Papers.arxiv_2406_05476.calibratedOrderParam`,
  `Papers.arxiv_2406_05476.calibratedOrderParam_pos`,
  `Papers.arxiv_2406_05476.calibratedOrderParam_lt_three_quarters`,
  `Papers.arxiv_2406_05476.calibratedOrderParam_lt_one`,
  `Papers.arxiv_2406_05476.hasDerivAt_calibratedOrderParam`,
  `Papers.arxiv_2406_05476.calibratedOrderParam_strictMono`.
- `Papers.arxiv_2406_05476.nondimNeckingEnergy`,
  `Papers.arxiv_2406_05476.mul_nondimNeckingEnergy_eq_lceStrainEnergy`,
  `Papers.arxiv_2406_05476.contDiff_nondimNeckingEnergy`,
  `Papers.arxiv_2406_05476.nondimNeckingSecondDerivFormula`,
  `Papers.arxiv_2406_05476.deriv_deriv_nondimNeckingEnergy_eq`.
- `Papers.arxiv_2406_05476.necking_second_deriv_neg_at_mid`,
  `Papers.arxiv_2406_05476.necking_second_deriv_pos_endpoints`,
  `Papers.arxiv_2406_05476.exists_necking_critical_stretches`,
  `Papers.arxiv_2406_05476.necking_erratum_empty_interval`,
  `Papers.arxiv_2406_05476.no_necking_at_mid_large_eta`.

## Source correspondence

- `LCE-localisation-2024.tex` (`arXiv:2406.05476v1`),
  Section 2, equation `(9)` and necking interval analysis (line 165).

## Formalization Notes

- In `LCE-localisation-2024.tex` (line 165), the necking interval for `η = 3` is printed as
  `1.28 < λ < 0.37` (empty); the true upper critical stretch is `λ^* ≈ 1.37`, proven by
  `necking_erratum_empty_interval` and `exists_necking_critical_stretches`.
-/

public section

namespace Papers.arxiv_2406_05476

open Matrix Elasticity Filter
open scoped Topology

/-! ### 1. Calibrated Order Parameter `Q(λ)` and Nondimensionalised Energy -/

/-- The calibrated deformation-dependent uniaxial nematic order parameter (equation `(9)`):
`Q(λ) = (7 / 20) * ((exp(16 * (λ - 29 / 20)) - 1) / (exp(16 * (λ - 29 / 20)) + 1) -`
`(exp 16 - 1) / (exp 16 + 1) + 2)`. -/
noncomputable def calibratedOrderParam (lam : ℝ) : ℝ :=
  (7 / 20 : ℝ) *
    ((Real.exp (16 * (lam - 29 / 20)) - 1) / (Real.exp (16 * (lam - 29 / 20)) + 1) -
      (Real.exp 16 - 1) / (Real.exp 16 + 1) + 2)

theorem calibratedOrderParam_def (lam : ℝ) :
    calibratedOrderParam lam =
      (7 / 20 : ℝ) *
        ((Real.exp (16 * (lam - 29 / 20)) - 1) / (Real.exp (16 * (lam - 29 / 20)) + 1) -
          (Real.exp 16 - 1) / (Real.exp 16 + 1) + 2) := by
  simp [calibratedOrderParam]

private lemma exp_sixteen_ge : (390625 : ℝ) ≤ Real.exp 16 := by
  have h2 : (5 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h16 : Real.exp 16 = (Real.exp 2) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  calc
    (390625 : ℝ) = 5 ^ 8 := by norm_num
    _ ≤ (Real.exp 2) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8

private lemma exp_sixteen_ratio_bounds :
    1 - 2 / (390626 : ℝ) ≤ (Real.exp 16 - 1) / (Real.exp 16 + 1) ∧
      (Real.exp 16 - 1) / (Real.exp 16 + 1) < 1 := by
  have he := exp_sixteen_ge
  have hpos : 0 < Real.exp 16 + 1 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_one hpos]
    linarith

/-- For every stretch `λ : ℝ`, the calibrated order parameter satisfies `0 < Q(λ)`. -/
theorem calibratedOrderParam_pos (lam : ℝ) : 0 < calibratedOrderParam lam := by
  rw [calibratedOrderParam_def]
  have he : 0 < Real.exp (16 * (lam - 29 / 20)) := Real.exp_pos _
  have h1 : -1 < (Real.exp (16 * (lam - 29 / 20)) - 1) / (Real.exp (16 * (lam - 29 / 20)) + 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h2 : (Real.exp 16 - 1) / (Real.exp 16 + 1) < 1 := exp_sixteen_ratio_bounds.2
  linarith

/-- Sharp upper bound `Q(λ) < 3 / 4` for all `λ : ℝ`. -/
theorem calibratedOrderParam_lt_three_quarters (lam : ℝ) : calibratedOrderParam lam < 3 / 4 := by
  rw [calibratedOrderParam_def]
  have he : 0 < Real.exp (16 * (lam - 29 / 20)) := Real.exp_pos _
  have h1 : (Real.exp (16 * (lam - 29 / 20)) - 1) / (Real.exp (16 * (lam - 29 / 20)) + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h2 : 1 - 2 / (390626 : ℝ) ≤ (Real.exp 16 - 1) / (Real.exp 16 + 1) :=
    exp_sixteen_ratio_bounds.1
  linarith

/-- For every stretch `λ : ℝ`, the calibrated order parameter satisfies `Q(λ) < 1`. -/
theorem calibratedOrderParam_lt_one (lam : ℝ) : calibratedOrderParam lam < 1 :=
  lt_trans (calibratedOrderParam_lt_three_quarters lam) (by norm_num)

private lemma hasDerivAt_exp_calibrated (lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (16 * (s - 29 / 20)))
      (16 * Real.exp (16 * (lam - 29 / 20))) lam := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 16 * (s - 29 / 20)) 16 lam := by
    simpa using (((hasDerivAt_id' lam).sub_const (29 / 20 : ℝ)).const_mul (16 : ℝ))
  have hcomp := (Real.hasDerivAt_exp (16 * (lam - 29 / 20))).comp lam hlin
  have hfun : (Real.exp ∘ fun s : ℝ ↦ 16 * (s - 29 / 20)) =
      fun s : ℝ ↦ Real.exp (16 * (s - 29 / 20)) := rfl
  rw [hfun] at hcomp
  exact hcomp.congr_deriv (by ring)

/-- First derivative of the calibrated order parameter:
`Q'(λ) = (56 / 5) * exp(16 * (λ - 29 / 20)) / (exp(16 * (lam - 29 / 20)) + 1)²`. -/
theorem hasDerivAt_calibratedOrderParam (lam : ℝ) :
    HasDerivAt calibratedOrderParam
      ((56 / 5 : ℝ) * Real.exp (16 * (lam - 29 / 20)) /
        (Real.exp (16 * (lam - 29 / 20)) + 1) ^ 2) lam := by
  have hexp := hasDerivAt_exp_calibrated lam
  have hne : Real.exp (16 * (lam - 29 / 20)) + 1 ≠ 0 :=
    (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have hdiv := (hexp.sub_const 1).fun_div (hexp.add_const 1) hne
  have htot := ((hdiv.sub_const ((Real.exp 16 - 1) / (Real.exp 16 + 1))).add_const 2).const_mul
    (7 / 20 : ℝ)
  have hfun : calibratedOrderParam = fun s : ℝ ↦
      (7 / 20 : ℝ) *
        ((Real.exp (16 * (s - 29 / 20)) - 1) / (Real.exp (16 * (s - 29 / 20)) + 1) -
          (Real.exp 16 - 1) / (Real.exp 16 + 1) + 2) := by
    funext s; exact calibratedOrderParam_def s
  rw [hfun]
  refine htot.congr_deriv ?_
  ring

/-- The calibrated order parameter `Q(λ)` is strictly increasing on `ℝ`. -/
theorem calibratedOrderParam_strictMono : StrictMono calibratedOrderParam := by
  refine strictMono_of_deriv_pos fun lam ↦ ?_
  rw [(hasDerivAt_calibratedOrderParam lam).deriv]
  have he : 0 < Real.exp (16 * (lam - 29 / 20)) := Real.exp_pos _
  positivity

/-- The nondimensionalised uniaxial strain-energy function `w(η, λ) = W^{(lce)} / μ⁽²⁾` with
modulus ratio `η = μ⁽¹⁾ / μ⁽²⁾` and calibrated order parameter `Q(λ)`. -/
noncomputable def nondimNeckingEnergy (η lam : ℝ) : ℝ :=
  (η / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
    (1 / 2) *
      ((lam * (naturalShapeParam (calibratedOrderParam lam)) ^ (-1 / 3 : ℝ)) ^ 2 +
        2 * (lam * (naturalShapeParam (calibratedOrderParam lam)) ^ (-1 / 3 : ℝ))⁻¹ - 3)

theorem nondimNeckingEnergy_def (η lam : ℝ) :
    nondimNeckingEnergy η lam =
      (η / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
        (1 / 2) *
          ((lam * (naturalShapeParam (calibratedOrderParam lam)) ^ (-1 / 3 : ℝ)) ^ 2 +
            2 * (lam * (naturalShapeParam (calibratedOrderParam lam)) ^ (-1 / 3 : ℝ))⁻¹ - 3) := by
  simp [nondimNeckingEnergy]

private lemma naturalShapeParam_calibrated_pos (s : ℝ) :
    0 < naturalShapeParam (calibratedOrderParam s) :=
  naturalShapeParam_pos (by have := calibratedOrderParam_pos s; linarith)
    (calibratedOrderParam_lt_one s)

/-- Scaling correspondence `μ₂ * w(μ₁ / μ₂, λ) = W^{(lce)}(F(λ), I, G(a(Q(λ)), e₁))` for
`μ₂ ≠ 0` and `λ > 0`. -/
theorem mul_nondimNeckingEnergy_eq_lceStrainEnergy {μ₁ μ₂ lam : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hlam : 0 < lam) :
    μ₂ * nondimNeckingEnergy (μ₁ / μ₂) lam =
      lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor lam) 1
        (naturalDeformationTensor (naturalShapeParam (calibratedOrderParam lam)) e1Director) := by
  rw [nondimNeckingEnergy_def,
    lceStrainEnergy_uniaxial (naturalShapeParam_calibrated_pos lam) hlam]
  field_simp [hμ₂]

/-! ### 2. Smoothness and Derivative Formulas for `w(η, λ)` -/

private lemma contDiff_calibratedOrderParam : ContDiff ℝ ⊤ calibratedOrderParam := by
  have hexp : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.exp (16 * (s - 29 / 20))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hdiv : ContDiff ℝ ⊤
      (fun s : ℝ ↦ (Real.exp (16 * (s - 29 / 20)) - 1) / (Real.exp (16 * (s - 29 / 20)) + 1)) :=
    (hexp.sub contDiff_const).div (hexp.add contDiff_const) fun s ↦
      (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have hfun : calibratedOrderParam = fun s : ℝ ↦
      (7 / 20 : ℝ) *
        ((Real.exp (16 * (s - 29 / 20)) - 1) / (Real.exp (16 * (s - 29 / 20)) + 1) -
          (Real.exp 16 - 1) / (Real.exp 16 + 1) + 2) := by
    funext s; exact calibratedOrderParam_def s
  rw [hfun]
  exact contDiff_const.mul ((hdiv.sub contDiff_const).add contDiff_const)

private lemma contDiff_naturalShapeParam_calibrated :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ naturalShapeParam (calibratedOrderParam s)) := by
  have hfun : (fun s : ℝ ↦ naturalShapeParam (calibratedOrderParam s)) =
      fun s : ℝ ↦ (1 + 2 * calibratedOrderParam s) / (1 - calibratedOrderParam s) := by
    funext s; exact naturalShapeParam_def _
  rw [hfun]
  refine (contDiff_const.add (contDiff_const.mul contDiff_calibratedOrderParam)).div
    (contDiff_const.sub contDiff_calibratedOrderParam) fun s ↦ ?_
  have hQ1 := calibratedOrderParam_lt_one s
  linarith

/-- The nondimensionalised necking strain-energy function `w(η, λ)` is smooth (`C^∞`) on
`(0, ∞)`. -/
theorem contDiff_nondimNeckingEnergy (η : ℝ) :
    ContDiffOn ℝ ⊤ (nondimNeckingEnergy η) (Set.Ioi 0) := by
  have hg : ContDiff ℝ ⊤
      (fun s : ℝ ↦ (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ)) :=
    contDiff_naturalShapeParam_calibrated.rpow_const_of_ne fun s ↦
      (naturalShapeParam_calibrated_pos s).ne'
  have hα : ContDiff ℝ ⊤
      (fun s : ℝ ↦ s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ)) :=
    contDiff_id.mul hg
  have hα_ne : ∀ s ∈ Set.Ioi (0 : ℝ),
      s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ) ≠ 0 := fun s hs ↦
    (mul_pos hs (Real.rpow_pos_of_pos (naturalShapeParam_calibrated_pos s) _)).ne'
  have hinv_lam : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ s⁻¹) (Set.Ioi 0) :=
    contDiffOn_id.inv fun _ hs ↦ ne_of_gt hs
  have hinv_α : ContDiffOn ℝ ⊤
      (fun s : ℝ ↦ (s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ))⁻¹)
      (Set.Ioi 0) :=
    hα.contDiffOn.inv hα_ne
  have h1 : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ (η / 2) * (s ^ 2 + 2 * s⁻¹ - 3)) (Set.Ioi 0) :=
    contDiffOn_const.mul (((contDiffOn_id.pow 2).add (contDiffOn_const.mul hinv_lam)).sub
      contDiffOn_const)
  have h2 : ContDiffOn ℝ ⊤
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ((s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ)) ^ 2 +
          2 * (s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ))⁻¹ - 3))
      (Set.Ioi 0) :=
    contDiffOn_const.mul (((hα.contDiffOn.pow 2).add (contDiffOn_const.mul hinv_α)).sub
      contDiffOn_const)
  have hfun : nondimNeckingEnergy η = fun s : ℝ ↦
      (η / 2) * (s ^ 2 + 2 * s⁻¹ - 3) +
        (1 / 2 : ℝ) *
          ((s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ)) ^ 2 +
            2 * (s * (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ))⁻¹ - 3) := by
    funext s; exact nondimNeckingEnergy_def η s
  rw [hfun]
  exact h1.add h2

private noncomputable def calibratedOrderDeriv (lam : ℝ) : ℝ :=
  (56 / 5 : ℝ) * Real.exp (16 * (lam - 29 / 20)) /
    (Real.exp (16 * (lam - 29 / 20)) + 1) ^ 2

private noncomputable def calibratedOrderSecondDeriv (lam : ℝ) : ℝ :=
  (896 / 5 : ℝ) * Real.exp (16 * (lam - 29 / 20)) * (1 - Real.exp (16 * (lam - 29 / 20))) /
    (Real.exp (16 * (lam - 29 / 20)) + 1) ^ 3

private noncomputable def nondimShapeFactor (lam : ℝ) : ℝ :=
  (naturalShapeParam (calibratedOrderParam lam)) ^ (-1 / 3 : ℝ)

private noncomputable def nondimShapeFactorDeriv (lam : ℝ) : ℝ :=
  -(nondimShapeFactor lam * calibratedOrderDeriv lam /
    ((1 - calibratedOrderParam lam) * (1 + 2 * calibratedOrderParam lam)))

private noncomputable def nondimShapeFactorSecondDeriv (lam : ℝ) : ℝ :=
  nondimShapeFactor lam *
    (((2 - 4 * calibratedOrderParam lam) * (calibratedOrderDeriv lam) ^ 2 -
        calibratedOrderSecondDeriv lam * (1 - calibratedOrderParam lam) *
          (1 + 2 * calibratedOrderParam lam)) /
      ((1 - calibratedOrderParam lam) * (1 + 2 * calibratedOrderParam lam)) ^ 2)

private noncomputable def nondimEffectiveStretch (lam : ℝ) : ℝ :=
  lam * nondimShapeFactor lam

private noncomputable def nondimEffectiveStretchDeriv (lam : ℝ) : ℝ :=
  nondimShapeFactor lam + lam * nondimShapeFactorDeriv lam

private noncomputable def nondimEffectiveStretchSecondDeriv (lam : ℝ) : ℝ :=
  2 * nondimShapeFactorDeriv lam + lam * nondimShapeFactorSecondDeriv lam

/-- Closed-form first derivative `w'(η, λ)` for `λ > 0`. -/
noncomputable def nondimNeckingFirstDerivFormula (η lam : ℝ) : ℝ :=
  η * (lam - lam ^ (-2 : ℝ)) +
    (nondimEffectiveStretch lam - (nondimEffectiveStretch lam) ^ (-2 : ℝ)) *
      nondimEffectiveStretchDeriv lam

/-- Closed-form second derivative `w''(η, λ)` for `λ > 0`. -/
noncomputable def nondimNeckingSecondDerivFormula (η lam : ℝ) : ℝ :=
  η * (1 + 2 * lam ^ (-3 : ℝ)) +
    (1 + 2 * (nondimEffectiveStretch lam) ^ (-3 : ℝ)) *
      (nondimEffectiveStretchDeriv lam) ^ 2 +
    (nondimEffectiveStretch lam - (nondimEffectiveStretch lam) ^ (-2 : ℝ)) *
      nondimEffectiveStretchSecondDeriv lam

private lemma nondimShapeFactor_pos (lam : ℝ) : 0 < nondimShapeFactor lam :=
  Real.rpow_pos_of_pos (naturalShapeParam_calibrated_pos lam) _

private lemma nondimEffectiveStretch_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < nondimEffectiveStretch lam :=
  mul_pos hlam (nondimShapeFactor_pos lam)

private lemma hasDerivAt_calibratedOrderSecondDeriv (lam : ℝ) :
    HasDerivAt calibratedOrderDeriv (calibratedOrderSecondDeriv lam) lam := by
  have hexp := hasDerivAt_exp_calibrated lam
  have hne1 : Real.exp (16 * (lam - 29 / 20)) + 1 ≠ 0 :=
    (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have hden := (hexp.add_const 1).fun_pow 2
  have hq := (hexp.const_mul (56 / 5 : ℝ)).fun_div hden (pow_ne_zero 2 hne1)
  have hfun : calibratedOrderDeriv = fun s : ℝ ↦
      (56 / 5 : ℝ) * Real.exp (16 * (s - 29 / 20)) /
        (Real.exp (16 * (s - 29 / 20)) + 1) ^ 2 := rfl
  rw [hfun, calibratedOrderSecondDeriv]
  refine hq.congr_deriv ?_
  field_simp [hne1]
  ring

private lemma hasDerivAt_nondimShapeFactor (lam : ℝ) :
    HasDerivAt nondimShapeFactor (nondimShapeFactorDeriv lam) lam := by
  have hQ := hasDerivAt_calibratedOrderParam lam
  have hQ1 : 1 - calibratedOrderParam lam ≠ 0 := by
    have := calibratedOrderParam_lt_one lam; linarith
  have hQ2 : 1 + 2 * calibratedOrderParam lam ≠ 0 := by
    have := calibratedOrderParam_pos lam; linarith
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - calibratedOrderParam s)
      (-calibratedOrderDeriv lam) lam := by
    convert (hasDerivAt_const lam (1 : ℝ)).fun_sub hQ using 1
    simp [calibratedOrderDeriv]
  have ha : HasDerivAt (fun s : ℝ ↦ naturalShapeParam (calibratedOrderParam s))
      ((2 * calibratedOrderDeriv lam * (1 - calibratedOrderParam lam) -
          (1 + 2 * calibratedOrderParam lam) * (-calibratedOrderDeriv lam)) /
        (1 - calibratedOrderParam lam) ^ 2) lam := by
    have hfun : (fun s : ℝ ↦ naturalShapeParam (calibratedOrderParam s)) =
        fun s : ℝ ↦ (1 + 2 * calibratedOrderParam s) / (1 - calibratedOrderParam s) := by
      funext s; exact naturalShapeParam_def _
    rw [hfun]
    exact ((hQ.const_mul 2).const_add 1).fun_div hsub hQ1
  have hrpow := (Real.hasDerivAt_rpow_const (p := (-1 / 3 : ℝ))
    (Or.inl (naturalShapeParam_calibrated_pos lam).ne')).comp lam ha
  have hfun : nondimShapeFactor =
      fun s : ℝ ↦ (naturalShapeParam (calibratedOrderParam s)) ^ (-1 / 3 : ℝ) := rfl
  rw [hfun, nondimShapeFactorDeriv]
  refine hrpow.congr_deriv ?_
  have hapos := naturalShapeParam_calibrated_pos lam
  have hpow_split : (naturalShapeParam (calibratedOrderParam lam)) ^ (-1 / 3 - 1 : ℝ) =
      nondimShapeFactor lam * (naturalShapeParam (calibratedOrderParam lam))⁻¹ := by
    have h1 : (-1 / 3 - 1 : ℝ) = -1 / 3 + (-1 : ℝ) := by norm_num
    rw [h1, Real.rpow_add hapos, Real.rpow_neg_one]
    rfl
  rw [hpow_split, naturalShapeParam_def]
  field_simp [hQ1, hQ2]
  ring

private lemma hasDerivAt_nondimShapeFactorDeriv (lam : ℝ) :
    HasDerivAt nondimShapeFactorDeriv (nondimShapeFactorSecondDeriv lam) lam := by
  have hQ := hasDerivAt_calibratedOrderParam lam
  have hQp := hasDerivAt_calibratedOrderSecondDeriv lam
  have hg := hasDerivAt_nondimShapeFactor lam
  have hQ1 : 1 - calibratedOrderParam lam ≠ 0 := by
    have := calibratedOrderParam_lt_one lam; linarith
  have hQ2 : 1 + 2 * calibratedOrderParam lam ≠ 0 := by
    have := calibratedOrderParam_pos lam; linarith
  have hden_ne : (1 - calibratedOrderParam lam) * (1 + 2 * calibratedOrderParam lam) ≠ 0 :=
    mul_ne_zero hQ1 hQ2
  have hsub :
      HasDerivAt (fun s : ℝ ↦ 1 - calibratedOrderParam s) (-calibratedOrderDeriv lam) lam := by
    convert (hasDerivAt_const lam (1 : ℝ)).fun_sub hQ using 1
    simp [calibratedOrderDeriv]
  have hadd :
      HasDerivAt (fun s : ℝ ↦ 1 + 2 * calibratedOrderParam s)
        (2 * calibratedOrderDeriv lam) lam := by
    convert (hQ.const_mul 2).const_add 1 using 1
    simp [calibratedOrderDeriv]
  have hden := hsub.fun_mul hadd
  have hnum := hg.fun_mul hQp
  have hdiv := (hnum.fun_div hden hden_ne).fun_neg
  rw [nondimShapeFactorSecondDeriv]
  change HasDerivAt (fun s : ℝ ↦
      -(nondimShapeFactor s * calibratedOrderDeriv s /
        ((1 - calibratedOrderParam s) * (1 + 2 * calibratedOrderParam s)))) _ lam
  have hQ2' : 1 + calibratedOrderParam lam * 2 ≠ 0 := by intro h; exact hQ2 (by linarith)
  have hcancel :
      nondimShapeFactorDeriv lam * calibratedOrderDeriv lam *
        ((1 - calibratedOrderParam lam) * (1 + 2 * calibratedOrderParam lam)) =
      -(nondimShapeFactor lam * (calibratedOrderDeriv lam) ^ 2) := by
    rw [nondimShapeFactorDeriv]
    field_simp [hQ1, hQ2']
  refine hdiv.congr_deriv ?_
  rw [add_mul, hcancel]
  field_simp [hQ1, hQ2']
  ring

private lemma hasDerivAt_nondimEffectiveStretch (lam : ℝ) :
    HasDerivAt nondimEffectiveStretch (nondimEffectiveStretchDeriv lam) lam := by
  have h := (hasDerivAt_id' lam).fun_mul (hasDerivAt_nondimShapeFactor lam)
  rw [nondimEffectiveStretchDeriv]
  refine h.congr_deriv ?_
  ring

private lemma hasDerivAt_nondimEffectiveStretchDeriv (lam : ℝ) :
    HasDerivAt nondimEffectiveStretchDeriv (nondimEffectiveStretchSecondDeriv lam) lam := by
  have h := (hasDerivAt_nondimShapeFactor lam).fun_add
    ((hasDerivAt_id' lam).fun_mul (hasDerivAt_nondimShapeFactorDeriv lam))
  rw [nondimEffectiveStretchSecondDeriv]
  refine h.congr_deriv ?_
  ring

/-- First-derivative `HasDerivAt` certificate for `nondimNeckingEnergy η` on `(0, ∞)`. -/
theorem hasDerivAt_nondimNeckingEnergy (η : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (nondimNeckingEnergy η) (nondimNeckingFirstDerivFormula η lam) lam := by
  have h1 := hasDerivAt_neoHookeanUniaxialEnergy η hlam
  have h2 := (hasDerivAt_neoHookeanUniaxialEnergy 1 (nondimEffectiveStretch_pos hlam)).comp lam
    (hasDerivAt_nondimEffectiveStretch lam)
  have hfun : nondimNeckingEnergy η =
      fun s : ℝ ↦ neoHookeanUniaxialEnergy η s +
        neoHookeanUniaxialEnergy 1 (nondimEffectiveStretch s) := by
    funext s
    rw [nondimNeckingEnergy_def, neoHookeanUniaxialEnergy_def, neoHookeanUniaxialEnergy_def]
    simp only [nondimEffectiveStretch, nondimShapeFactor]
  rw [hfun, nondimNeckingFirstDerivFormula]
  refine (h1.fun_add h2).congr_deriv ?_
  ring

/-- Second-derivative `HasDerivAt` certificate for `deriv (nondimNeckingEnergy η)` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_nondimNeckingEnergy (η : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (deriv (nondimNeckingEnergy η)) (nondimNeckingSecondDerivFormula η lam) lam := by
  have hev : deriv (nondimNeckingEnergy η) =ᶠ[nhds lam] nondimNeckingFirstDerivFormula η := by
    filter_upwards [eventually_gt_nhds hlam] with s hs
    exact (hasDerivAt_nondimNeckingEnergy η hs).deriv
  have h1 := hasDerivAt_deriv_neoHookeanUniaxialEnergy η hlam
  have h2 := ((hasDerivAt_deriv_neoHookeanUniaxialEnergy 1
    (nondimEffectiveStretch_pos hlam)).comp lam (hasDerivAt_nondimEffectiveStretch lam)).fun_mul
      (hasDerivAt_nondimEffectiveStretchDeriv lam)
  have hfun : nondimNeckingFirstDerivFormula η = fun s : ℝ ↦
      η * (s - s ^ (-2 : ℝ)) +
        (1 * (nondimEffectiveStretch s - (nondimEffectiveStretch s) ^ (-2 : ℝ))) *
          nondimEffectiveStretchDeriv s := by
    funext s
    simp only [nondimNeckingFirstDerivFormula, one_mul]
  have hsum : HasDerivAt (nondimNeckingFirstDerivFormula η)
      (nondimNeckingSecondDerivFormula η lam) lam := by
    rw [hfun, nondimNeckingSecondDerivFormula]
    refine (h1.fun_add h2).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  exact hsum.congr_of_eventuallyEq hev

/-- Second derivative identity `deriv (deriv (nondimNeckingEnergy η)) λ = w''(η, λ)` for `λ > 0`. -/
theorem deriv_deriv_nondimNeckingEnergy_eq (η : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (deriv (nondimNeckingEnergy η)) lam = nondimNeckingSecondDerivFormula η lam :=
  (hasDerivAt_deriv_nondimNeckingEnergy η hlam).deriv

private lemma continuousOn_deriv_deriv_nondimNeckingEnergy (η : ℝ) :
    ContinuousOn (deriv (deriv (nondimNeckingEnergy η))) (Set.Ioi 0) := by
  have hQ_cont : Continuous calibratedOrderParam := contDiff_calibratedOrderParam.continuous
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (16 * (s - 29 / 20))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hQp_cont : Continuous calibratedOrderDeriv :=
    (continuous_const.mul hexp_cont).div
      ((hexp_cont.add continuous_const).pow 2) fun s ↦
        pow_ne_zero 2 (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have hQpp_cont : Continuous calibratedOrderSecondDeriv :=
    ((continuous_const.mul hexp_cont).mul (continuous_const.sub hexp_cont)).div
      ((hexp_cont.add continuous_const).pow 3) fun s ↦
        pow_ne_zero 3 (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have hg_cont : Continuous nondimShapeFactor :=
    (contDiff_naturalShapeParam_calibrated.rpow_const_of_ne fun s ↦
      (naturalShapeParam_calibrated_pos s).ne').continuous
  have hden_ne : ∀ s : ℝ,
      (1 - calibratedOrderParam s) * (1 + 2 * calibratedOrderParam s) ≠ 0 := fun s ↦
    mul_ne_zero (by have := calibratedOrderParam_lt_one s; linarith)
      (by have := calibratedOrderParam_pos s; linarith)
  have hgp_cont : Continuous nondimShapeFactorDeriv :=
    ((hg_cont.mul hQp_cont).div
      ((continuous_const.sub hQ_cont).mul (continuous_const.add (continuous_const.mul hQ_cont)))
      hden_ne).neg
  have hgpp_cont : Continuous nondimShapeFactorSecondDeriv := by
    have hnum : Continuous fun s : ℝ ↦
        (2 - 4 * calibratedOrderParam s) * (calibratedOrderDeriv s) ^ 2 -
          calibratedOrderSecondDeriv s * (1 - calibratedOrderParam s) *
            (1 + 2 * calibratedOrderParam s) :=
      ((continuous_const.sub (continuous_const.mul hQ_cont)).mul (hQp_cont.pow 2)).sub
        ((hQpp_cont.mul (continuous_const.sub hQ_cont)).mul
          (continuous_const.add (continuous_const.mul hQ_cont)))
    have hden : Continuous fun s : ℝ ↦
        ((1 - calibratedOrderParam s) * (1 + 2 * calibratedOrderParam s)) ^ 2 :=
      ((continuous_const.sub hQ_cont).mul
        (continuous_const.add (continuous_const.mul hQ_cont))).pow 2
    exact hg_cont.mul (hnum.div hden fun s ↦ pow_ne_zero 2 (hden_ne s))
  have hα_cont : Continuous nondimEffectiveStretch := continuous_id.mul hg_cont
  have hαp_cont : Continuous nondimEffectiveStretchDeriv :=
    hg_cont.add (continuous_id.mul hgp_cont)
  have hαpp_cont : Continuous nondimEffectiveStretchSecondDeriv :=
    (continuous_const.mul hgp_cont).add (continuous_id.mul hgpp_cont)
  have hform : ContinuousOn (nondimNeckingSecondDerivFormula η) (Set.Ioi 0) := by
    have hlam3 : ContinuousOn (fun s : ℝ ↦ s ^ (-3 : ℝ)) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun _ hs ↦ Or.inl (ne_of_gt hs)
    have hα3 : ContinuousOn (fun s : ℝ ↦ (nondimEffectiveStretch s) ^ (-3 : ℝ)) (Set.Ioi 0) :=
      hα_cont.continuousOn.rpow_const fun _ hs ↦ Or.inl (nondimEffectiveStretch_pos hs).ne'
    have hα2 : ContinuousOn (fun s : ℝ ↦ (nondimEffectiveStretch s) ^ (-2 : ℝ)) (Set.Ioi 0) :=
      hα_cont.continuousOn.rpow_const fun _ hs ↦ Or.inl (nondimEffectiveStretch_pos hs).ne'
    have hαp2 : ContinuousOn (fun s : ℝ ↦ (nondimEffectiveStretchDeriv s) ^ 2) (Set.Ioi 0) :=
      (hαp_cont.pow 2).continuousOn
    unfold nondimNeckingSecondDerivFormula
    exact (((continuousOn_const (c := η)).fun_mul
      ((continuousOn_const (c := (1 : ℝ))).fun_add
        ((continuousOn_const (c := (2 : ℝ))).fun_mul hlam3))).fun_add
      (((continuousOn_const (c := (1 : ℝ))).fun_add
        ((continuousOn_const (c := (2 : ℝ))).fun_mul hα3)).fun_mul hαp2)).fun_add
      ((hα_cont.continuousOn.fun_sub hα2).fun_mul hαpp_cont.continuousOn)
  exact hform.congr fun _ hs ↦ deriv_deriv_nondimNeckingEnergy_eq η hs

/-! ### 3. Factored Interval Bounds and Necking Instability Theorems -/

private def imulQ (a b c d : ℚ) : ℚ × ℚ :=
  (min (min (a * c) (a * d)) (min (b * c) (b * d)),
    max (max (a * c) (a * d)) (max (b * c) (b * d)))

private def isqQ (a b : ℚ) : ℚ × ℚ :=
  (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2), max (a ^ 2) (b ^ 2))

private def secondDerivIccQ (η lam E_lo E_hi g_lo g_hi : ℚ) : ℚ × ℚ :=
  let q_lo : ℚ := (7 / 20) * ((E_lo - 1) / (E_lo + 1) + 1)
  let q_hi : ℚ := (7 / 20) * ((E_hi - 1) / (E_hi + 1) - (1 - 1 / 10000) + 2)
  let qp_lo : ℚ := (56 / 5) * E_lo / (E_hi + 1) ^ 2
  let qp_hi : ℚ := (56 / 5) * E_hi / (E_lo + 1) ^ 2
  let num := imulQ E_lo E_hi (1 - E_hi) (1 - E_lo)
  let qpp := imulQ ((896 / 5) * num.1) ((896 / 5) * num.2)
    ((E_hi + 1) ^ 3)⁻¹ ((E_lo + 1) ^ 3)⁻¹
  let den := imulQ (1 - q_hi) (1 - q_lo) (1 + 2 * q_lo) (1 + 2 * q_hi)
  let gqp := imulQ g_lo g_hi qp_lo qp_hi
  let gp_pos := imulQ gqp.1 gqp.2 den.2⁻¹ den.1⁻¹
  let gp_lo := -gp_pos.2
  let gp_hi := -gp_pos.1
  let qp2 := isqQ qp_lo qp_hi
  let tA := imulQ (2 - 4 * q_hi) (2 - 4 * q_lo) qp2.1 qp2.2
  let tB := imulQ qpp.1 qpp.2 den.1 den.2
  let den2 := isqQ den.1 den.2
  let rat := imulQ (tA.1 - tB.2) (tA.2 - tB.1) den2.2⁻¹ den2.1⁻¹
  let gpp := imulQ g_lo g_hi rat.1 rat.2
  let al_lo := lam * g_lo
  let al_hi := lam * g_hi
  let alp_lo := g_lo + lam * gp_lo
  let alp_hi := g_hi + lam * gp_hi
  let alpp_lo := 2 * gp_lo + lam * gpp.1
  let alpp_hi := 2 * gp_hi + lam * gpp.2
  let t1 := η * (1 + 2 * (lam ^ 3)⁻¹)
  let alp2 := isqQ alp_lo alp_hi
  let t2 := imulQ (1 + 2 * (al_hi ^ 3)⁻¹) (1 + 2 * (al_lo ^ 3)⁻¹) alp2.1 alp2.2
  let t3 := imulQ (al_lo - (al_lo ^ 2)⁻¹) (al_hi - (al_hi ^ 2)⁻¹) alpp_lo alpp_hi
  (t1 + t2.1 + t3.1, t1 + t2.2 + t3.2)

private def secondDerivChecksProp (E_lo E_hi g_lo g_hi : ℚ) : Prop :=
  let q_lo : ℚ := (7 / 20) * ((E_lo - 1) / (E_lo + 1) + 1)
  let q_hi : ℚ := (7 / 20) * ((E_hi - 1) / (E_hi + 1) - (1 - 1 / 10000) + 2)
  let aInv_lo : ℚ := (1 - q_hi) / (1 + 2 * q_hi)
  let aInv_hi : ℚ := (1 - q_lo) / (1 + 2 * q_lo)
  0 < E_lo ∧ E_lo ≤ E_hi ∧ 0 < q_lo ∧ q_hi < 1 ∧ 0 < g_lo ∧ g_lo ≤ g_hi ∧
    g_lo ^ 3 ≤ aInv_lo ∧ aInv_hi ≤ g_hi ^ 3

private lemma mul_const_mem_Icc {z y c d : ℝ} (hy : c ≤ y ∧ y ≤ d) :
    min (z * c) (z * d) ≤ z * y ∧ z * y ≤ max (z * c) (z * d) := by
  rcases le_total 0 z with hz | hz
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 hz),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hz)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 hz),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hz)⟩

private lemma imulQ_mem_Icc {x : ℝ} {a b : ℚ} {y : ℝ} {c d : ℚ}
    (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    ((imulQ a b c d).1 : ℝ) ≤ x * y ∧ x * y ≤ ((imulQ a b c d).2 : ℝ) := by
  have ha := mul_const_mem_Icc (z := (a : ℝ)) hy
  have hb := mul_const_mem_Icc (z := (b : ℝ)) hy
  have hxy : min ((a : ℝ) * y) ((b : ℝ) * y) ≤ x * y ∧
      x * y ≤ max ((a : ℝ) * y) ((b : ℝ) * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy0)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy0)⟩
  dsimp [imulQ]
  push_cast
  exact ⟨(min_le_min ha.1 hb.1).trans hxy.1, hxy.2.trans (max_le_max ha.2 hb.2)⟩

private lemma isqQ_mem_Icc {x : ℝ} {a b : ℚ} (hx : (a : ℝ) ≤ x ∧ x ≤ b) :
    ((isqQ a b).1 : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ ((isqQ a b).2 : ℝ) := by
  have hhi : x ^ 2 ≤ max ((a : ℝ) ^ 2) ((b : ℝ) ^ 2) := by
    rcases le_total 0 x with hx0 | hx0
    · exact le_max_of_le_right (pow_le_pow_left₀ hx0 hx.2 2)
    · have hxa : -x ≤ -(a : ℝ) := neg_le_neg hx.1
      have hsq : (-x) ^ 2 ≤ (-(a : ℝ)) ^ 2 := pow_le_pow_left₀ (neg_nonneg.mpr hx0) hxa 2
      exact le_max_of_le_left (by nlinarith)
  dsimp [isqQ]
  split_ifs with h
  · push_cast
    exact ⟨sq_nonneg x, hhi⟩
  · push_cast
    refine ⟨?_, hhi⟩
    rcases lt_or_ge 0 a with ha | ha
    · have haR : (0 : ℝ) < a := Rat.cast_pos.mpr ha
      exact min_le_of_left_le (pow_le_pow_left₀ haR.le hx.1 2)
    · have hb : b < 0 := by
        by_contra hb0
        exact h ⟨ha, not_lt.mp hb0⟩
      have hxb : (0 : ℝ) < -b := neg_pos.mpr (Rat.cast_lt_zero.mpr hb)
      have hsq : (-(b : ℝ)) ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ hxb.le (neg_le_neg hx.2) 2
      exact min_le_of_right_le (by nlinarith)

private lemma le_of_cube_le_cube {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 3 ≤ v ^ 3) :
    u ≤ v := by
  by_contra hlt
  push Not at hlt
  have hprod : 0 < (u - v) * (u ^ 2 + u * v + v ^ 2) :=
    mul_pos (sub_pos.mpr hlt) (by nlinarith)
  linarith [show (u - v) * (u ^ 2 + u * v + v ^ 2) = u ^ 3 - v ^ 3 by ring]

private lemma rpow_neg_third_bounds {a gmin gmax : ℝ} (ha : 0 < a) (hgmin0 : 0 ≤ gmin)
    (hgmax0 : 0 ≤ gmax) (hlo : gmin ^ 3 ≤ a⁻¹) (hhi : a⁻¹ ≤ gmax ^ 3) :
    gmin ≤ a ^ (-1 / 3 : ℝ) ∧ a ^ (-1 / 3 : ℝ) ≤ gmax := by
  have hgpos : 0 ≤ a ^ (-1 / 3 : ℝ) := Real.rpow_nonneg ha.le _
  have hcube : (a ^ (-1 / 3 : ℝ)) ^ 3 = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num [Real.rpow_neg_one]
  exact ⟨le_of_cube_le_cube hgmin0 hgpos (hcube ▸ hlo),
    le_of_cube_le_cube hgpos hgmax0 (hcube ▸ hhi)⟩

private lemma rpow_neg_two_eq_sq_inv {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_neg hx.le]

private lemma rpow_neg_three_eq_cube_inv {x : ℝ} (hx : 0 < x) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, ← Real.rpow_natCast, ← Real.rpow_neg hx.le]

private lemma secondDeriv_bounds_of_exp {ηQ lamQ E_lo E_hi g_lo g_hi : ℚ}
    {k n : ℕ} {neg : Bool} {y lo_y hi_y : ℝ}
    (hlam_pos : 0 < lamQ)
    (hx : 16 * ((lamQ : ℝ) - 29 / 20) = if neg then -((k : ℝ) * y) else (k : ℝ) * y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hn : 0 < n) (hlo_y0 : 0 < lo_y)
    (hlo : lo_y ≤ ∑ m ∈ Finset.range n, y ^ m / Nat.factorial m)
    (hhi : (∑ m ∈ Finset.range n, y ^ m / Nat.factorial m) +
      y ^ n * (n + 1) / (Nat.factorial n * n) ≤ hi_y)
    (hE_chk : if neg then (E_lo : ℝ) ≤ (hi_y ^ k)⁻¹ ∧ (lo_y ^ k)⁻¹ ≤ (E_hi : ℝ)
      else (E_lo : ℝ) ≤ lo_y ^ k ∧ hi_y ^ k ≤ (E_hi : ℝ))
    (hcheck : secondDerivChecksProp E_lo E_hi g_lo g_hi) :
    ((secondDerivIccQ ηQ lamQ E_lo E_hi g_lo g_hi).1 : ℝ) ≤
      deriv (deriv (nondimNeckingEnergy (ηQ : ℝ))) (lamQ : ℝ) ∧
    deriv (deriv (nondimNeckingEnergy (ηQ : ℝ))) (lamQ : ℝ) ≤
      ((secondDerivIccQ ηQ lamQ E_lo E_hi g_lo g_hi).2 : ℝ) := by
  have hchk := hcheck
  dsimp only [secondDerivChecksProp] at hchk
  have hlamR : (0 : ℝ) < (lamQ : ℝ) := Rat.cast_pos.mpr hlam_pos
  have hy_lo : lo_y ≤ Real.exp y := hlo.trans (Real.sum_le_exp_of_nonneg hy0 n)
  have hy_hi : Real.exp y ≤ hi_y := (Real.exp_bound' hy0 hy1 hn).trans hhi
  have hE_bounds : (E_lo : ℝ) ≤ Real.exp (16 * ((lamQ : ℝ) - 29 / 20)) ∧
      Real.exp (16 * ((lamQ : ℝ) - 29 / 20)) ≤ (E_hi : ℝ) := by
    have hpow_lo : lo_y ^ k ≤ Real.exp ((k : ℝ) * y) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hlo_y0.le hy_lo k
    have hpow_hi : Real.exp ((k : ℝ) * y) ≤ hi_y ^ k := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_nonneg _) hy_hi k
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx hE_chk
      rw [hx]
      exact ⟨hE_chk.1.trans hpow_lo, hpow_hi.trans hE_chk.2⟩
    · simp only [↓reduceIte] at hx hE_chk
      rw [hx, Real.exp_neg]
      exact ⟨hE_chk.1.trans (inv_anti₀ (Real.exp_pos _) hpow_hi),
        (inv_anti₀ (pow_pos hlo_y0 k) hpow_lo).trans hE_chk.2⟩
  set E := Real.exp (16 * ((lamQ : ℝ) - 29 / 20))
  set R16 := (Real.exp 16 - 1) / (Real.exp 16 + 1)
  set q := calibratedOrderParam (lamQ : ℝ)
  set a := naturalShapeParam q
  set g := nondimShapeFactor (lamQ : ℝ)
  set qp := calibratedOrderDeriv (lamQ : ℝ)
  set qpp := calibratedOrderSecondDeriv (lamQ : ℝ)
  set gp := nondimShapeFactorDeriv (lamQ : ℝ)
  set gpp := nondimShapeFactorSecondDeriv (lamQ : ℝ)
  set al := nondimEffectiveStretch (lamQ : ℝ)
  set alp := nondimEffectiveStretchDeriv (lamQ : ℝ)
  set alpp := nondimEffectiveStretchSecondDeriv (lamQ : ℝ)
  have hE_loR : (0 : ℝ) < (E_lo : ℝ) := Rat.cast_pos.mpr hchk.1
  have hE_lo1 : (0 : ℝ) < (E_lo : ℝ) + 1 := by linarith
  have hE_1 : (0 : ℝ) < E + 1 := by linarith [hE_bounds.1]
  have hE_hi1 : (0 : ℝ) < (E_hi : ℝ) + 1 := by linarith [hE_bounds.1, hE_bounds.2]
  have hEr_lo : (((E_lo - 1) / (E_lo + 1) : ℚ) : ℝ) ≤ (E - 1) / (E + 1) := by
    push_cast
    rw [div_le_div_iff₀ hE_lo1 hE_1]
    nlinarith [hE_bounds.1]
  have hEr_hi : (E - 1) / (E + 1) ≤ (((E_hi - 1) / (E_hi + 1) : ℚ) : ℝ) := by
    push_cast
    rw [div_le_div_iff₀ hE_1 hE_hi1]
    nlinarith [hE_bounds.2]
  have hR16 := exp_sixteen_ratio_bounds
  have hR16_lo : (1 - 1 / 10000 : ℝ) ≤ R16 := by linarith [hR16.1]
  obtain ⟨q_loQ, hq_loQ⟩ : ∃ x : ℚ, x = (7 / 20) * ((E_lo - 1) / (E_lo + 1) + 1) := ⟨_, rfl⟩
  obtain ⟨q_hiQ, hq_hiQ⟩ : ∃ x : ℚ,
      x = (7 / 20) * ((E_hi - 1) / (E_hi + 1) - (1 - 1 / 10000) + 2) := ⟨_, rfl⟩
  have hq_def : q = (7 / 20 : ℝ) * ((E - 1) / (E + 1) - R16 + 2) := calibratedOrderParam_def _
  have hq_mem : (q_loQ : ℝ) ≤ q ∧ q ≤ (q_hiQ : ℝ) := by
    rw [hq_loQ, hq_hiQ]
    push_cast at hEr_lo hEr_hi ⊢
    constructor <;> linarith [hEr_lo, hEr_hi, hR16_lo, hR16.2]
  have hq_lo_pos : (0 : ℝ) < (q_loQ : ℝ) := Rat.cast_pos.mpr (hq_loQ ▸ hchk.2.2.1)
  have hq_hi_lt1 : (q_hiQ : ℝ) < 1 := by
    have h1 : (q_hiQ : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr (hq_hiQ ▸ hchk.2.2.2.1)
    simpa using h1
  have ha_pos : 0 < a := naturalShapeParam_calibrated_pos _
  have ha_inv_eq : a⁻¹ = (1 - q) / (1 + 2 * q) := by
    dsimp [a]; rw [naturalShapeParam_def, inv_div]
  have ha_inv_lo : (((1 - q_hiQ) / (1 + 2 * q_hiQ) : ℚ) : ℝ) ≤ a⁻¹ := by
    push_cast
    rw [ha_inv_eq]
    exact div_le_div₀ (by linarith) (by linarith [hq_mem.2])
      (by linarith) (by linarith [hq_mem.2])
  have ha_inv_hi : a⁻¹ ≤ (((1 - q_loQ) / (1 + 2 * q_loQ) : ℚ) : ℝ) := by
    push_cast
    rw [ha_inv_eq]
    exact div_le_div₀ (by linarith [hq_mem.1]) (by linarith [hq_mem.1])
      (by linarith) (by linarith [hq_mem.1])
  have hg_lo0 : (0 : ℝ) < (g_lo : ℝ) := Rat.cast_pos.mpr hchk.2.2.2.2.1
  have hg_le : (g_lo : ℝ) ≤ (g_hi : ℝ) := Rat.cast_le.mpr hchk.2.2.2.2.2.1
  have hg_cube_lo : (g_lo : ℝ) ^ 3 ≤ a⁻¹ := by
    have h1 : ((g_lo ^ 3 : ℚ) : ℝ) ≤ (((1 - q_hiQ) / (1 + 2 * q_hiQ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hq_hiQ ▸ hchk.2.2.2.2.2.2.1)
    exact le_trans (by simpa using h1) ha_inv_lo
  have hg_cube_hi : a⁻¹ ≤ (g_hi : ℝ) ^ 3 := by
    have h1 : (((1 - q_loQ) / (1 + 2 * q_loQ) : ℚ) : ℝ) ≤ ((g_hi ^ 3 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hq_loQ ▸ hchk.2.2.2.2.2.2.2)
    exact le_trans ha_inv_hi (by simpa using h1)
  have hg_mem : (g_lo : ℝ) ≤ g ∧ g ≤ (g_hi : ℝ) :=
    rpow_neg_third_bounds ha_pos hg_lo0.le (hg_lo0.le.trans hg_le) hg_cube_lo hg_cube_hi
  obtain ⟨qp_loQ, hqp_loQ⟩ : ∃ x : ℚ, x = (56 / 5) * E_lo / (E_hi + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨qp_hiQ, hqp_hiQ⟩ : ∃ x : ℚ, x = (56 / 5) * E_hi / (E_lo + 1) ^ 2 := ⟨_, rfl⟩
  have hqp_mem : (qp_loQ : ℝ) ≤ qp ∧ qp ≤ (qp_hiQ : ℝ) := by
    rw [hqp_loQ, hqp_hiQ]
    dsimp [qp, calibratedOrderDeriv]
    push_cast
    refine ⟨div_le_div₀ (by linarith) (by linarith [hE_bounds.1])
      (pow_pos hE_1 2) (pow_le_pow_left₀ hE_1.le (by linarith [hE_bounds.2]) 2),
      div_le_div₀ (by linarith [hE_bounds.1]) (by linarith [hE_bounds.2])
        (pow_pos hE_lo1 2) (pow_le_pow_left₀ hE_lo1.le (by linarith [hE_bounds.1]) 2)⟩
  obtain ⟨numQ, hnumQ⟩ : ∃ x : ℚ × ℚ, x = imulQ E_lo E_hi (1 - E_hi) (1 - E_lo) := ⟨_, rfl⟩
  have hnum_mem : (numQ.1 : ℝ) ≤ E * (1 - E) ∧ E * (1 - E) ≤ (numQ.2 : ℝ) := by
    rw [hnumQ]
    exact imulQ_mem_Icc hE_bounds ⟨by push_cast; linarith [hE_bounds.2],
      by push_cast; linarith [hE_bounds.1]⟩
  have hE3_inv_mem : ((((E_hi + 1) ^ 3)⁻¹ : ℚ) : ℝ) ≤ ((E + 1) ^ 3)⁻¹ ∧
      ((E + 1) ^ 3)⁻¹ ≤ ((((E_lo + 1) ^ 3)⁻¹ : ℚ) : ℝ) := by
    push_cast
    exact ⟨inv_anti₀ (pow_pos hE_1 3) (pow_le_pow_left₀ hE_1.le (by linarith [hE_bounds.2]) 3),
      inv_anti₀ (pow_pos hE_lo1 3) (pow_le_pow_left₀ hE_lo1.le (by linarith [hE_bounds.1]) 3)⟩
  obtain ⟨qppQ, hqppQ⟩ : ∃ x : ℚ × ℚ,
      x = imulQ ((896 / 5) * numQ.1) ((896 / 5) * numQ.2)
        ((E_hi + 1) ^ 3)⁻¹ ((E_lo + 1) ^ 3)⁻¹ := ⟨_, rfl⟩
  have hqpp_eq : qpp = ((896 / 5 : ℝ) * (E * (1 - E))) * ((E + 1) ^ 3)⁻¹ := by
    dsimp [qpp, calibratedOrderSecondDeriv]; ring
  have hqpp_mem : (qppQ.1 : ℝ) ≤ qpp ∧ qpp ≤ (qppQ.2 : ℝ) := by
    rw [hqppQ, hqpp_eq]
    exact imulQ_mem_Icc ⟨by push_cast; linarith [hnum_mem.1], by push_cast; linarith [hnum_mem.2]⟩
      hE3_inv_mem
  obtain ⟨denQ, hdenQ⟩ : ∃ x : ℚ × ℚ,
      x = imulQ (1 - q_hiQ) (1 - q_loQ) (1 + 2 * q_loQ) (1 + 2 * q_hiQ) := ⟨_, rfl⟩
  have hden_mem : (denQ.1 : ℝ) ≤ (1 - q) * (1 + 2 * q) ∧
      (1 - q) * (1 + 2 * q) ≤ (denQ.2 : ℝ) := by
    rw [hdenQ]
    exact imulQ_mem_Icc ⟨by push_cast; linarith [hq_mem.2], by push_cast; linarith [hq_mem.1]⟩
      ⟨by push_cast; linarith [hq_mem.1], by push_cast; linarith [hq_mem.2]⟩
  have hden_lo_pos : (0 : ℝ) < (denQ.1 : ℝ) := by
    rw [hdenQ]
    dsimp [imulQ]
    push_cast
    have ha1 : (0 : ℝ) < 1 - (q_hiQ : ℝ) := by linarith
    have ha2 : (0 : ℝ) < 1 - (q_loQ : ℝ) := by linarith [hq_mem.1, hq_mem.2]
    have hb1 : (0 : ℝ) < 1 + 2 * (q_loQ : ℝ) := by linarith
    have hb2 : (0 : ℝ) < 1 + 2 * (q_hiQ : ℝ) := by linarith [hq_mem.1, hq_mem.2]
    exact lt_min (lt_min (mul_pos ha1 hb1) (mul_pos ha1 hb2))
      (lt_min (mul_pos ha2 hb1) (mul_pos ha2 hb2))
  have hden_hi_pos : (0 : ℝ) < (denQ.2 : ℝ) :=
    lt_of_lt_of_le hden_lo_pos (hden_mem.1.trans hden_mem.2)
  obtain ⟨gqpQ, hgqpQ⟩ : ∃ x : ℚ × ℚ, x = imulQ g_lo g_hi qp_loQ qp_hiQ := ⟨_, rfl⟩
  obtain ⟨gp_posQ, hgp_posQ⟩ : ∃ x : ℚ × ℚ,
      x = imulQ gqpQ.1 gqpQ.2 denQ.2⁻¹ denQ.1⁻¹ := ⟨_, rfl⟩
  have hgp_pos_mem : (gp_posQ.1 : ℝ) ≤ g * qp * ((1 - q) * (1 + 2 * q))⁻¹ ∧
      g * qp * ((1 - q) * (1 + 2 * q))⁻¹ ≤ (gp_posQ.2 : ℝ) := by
    rw [hgp_posQ]
    refine imulQ_mem_Icc ?_
      ⟨by push_cast; exact inv_anti₀ (by linarith [hden_mem.1]) hden_mem.2,
        by push_cast; exact inv_anti₀ hden_lo_pos hden_mem.1⟩
    rw [hgqpQ]
    exact imulQ_mem_Icc hg_mem hqp_mem
  have hgp_eq : gp = -(g * qp * ((1 - q) * (1 + 2 * q))⁻¹) := by
    dsimp [gp, nondimShapeFactorDeriv]; ring
  have hgp_mem : ((-gp_posQ.2 : ℚ) : ℝ) ≤ gp ∧ gp ≤ ((-gp_posQ.1 : ℚ) : ℝ) := by
    push_cast; rw [hgp_eq]; exact ⟨by linarith [hgp_pos_mem.2], by linarith [hgp_pos_mem.1]⟩
  obtain ⟨qp2Q, hqp2Q⟩ : ∃ x : ℚ × ℚ, x = isqQ qp_loQ qp_hiQ := ⟨_, rfl⟩
  obtain ⟨tAQ, htAQ⟩ : ∃ x : ℚ × ℚ,
      x = imulQ (2 - 4 * q_hiQ) (2 - 4 * q_loQ) qp2Q.1 qp2Q.2 := ⟨_, rfl⟩
  obtain ⟨tBQ, htBQ⟩ : ∃ x : ℚ × ℚ, x = imulQ qppQ.1 qppQ.2 denQ.1 denQ.2 := ⟨_, rfl⟩
  obtain ⟨den2Q, hden2Q⟩ : ∃ x : ℚ × ℚ, x = isqQ denQ.1 denQ.2 := ⟨_, rfl⟩
  have hden2_lo_pos : (0 : ℝ) < (den2Q.1 : ℝ) := by
    rw [hden2Q]
    dsimp [isqQ]
    have hnot : ¬(denQ.1 ≤ 0 ∧ 0 ≤ denQ.2) := fun h ↦ by
      have : (denQ.1 : ℝ) ≤ 0 := Rat.cast_nonpos.mpr h.1
      linarith
    rw [ite_eq_right]
    · push_cast
      exact lt_min (pow_pos hden_lo_pos 2) (pow_pos hden_hi_pos 2)
    · intro h
      exact False.elim (hnot h)
  obtain ⟨ratQ, hratQ⟩ : ∃ x : ℚ × ℚ,
      x = imulQ (tAQ.1 - tBQ.2) (tAQ.2 - tBQ.1) den2Q.2⁻¹ den2Q.1⁻¹ := ⟨_, rfl⟩
  obtain ⟨gppQ, hgppQ⟩ : ∃ x : ℚ × ℚ, x = imulQ g_lo g_hi ratQ.1 ratQ.2 := ⟨_, rfl⟩
  have htA_mem : (tAQ.1 : ℝ) ≤ (2 - 4 * q) * qp ^ 2 ∧
      (2 - 4 * q) * qp ^ 2 ≤ (tAQ.2 : ℝ) := by
    rw [htAQ]
    refine imulQ_mem_Icc
      ⟨by push_cast; linarith [hq_mem.2], by push_cast; linarith [hq_mem.1]⟩ ?_
    rw [hqp2Q]
    exact isqQ_mem_Icc hqp_mem
  have htB_mem : (tBQ.1 : ℝ) ≤ qpp * ((1 - q) * (1 + 2 * q)) ∧
      qpp * ((1 - q) * (1 + 2 * q)) ≤ (tBQ.2 : ℝ) := by
    rw [htBQ]
    exact imulQ_mem_Icc hqpp_mem hden_mem
  have hden2_mem : (den2Q.1 : ℝ) ≤ ((1 - q) * (1 + 2 * q)) ^ 2 ∧
      ((1 - q) * (1 + 2 * q)) ^ 2 ≤ (den2Q.2 : ℝ) := by
    rw [hden2Q]
    exact isqQ_mem_Icc hden_mem
  have hden2_inv_mem : ((den2Q.2⁻¹ : ℚ) : ℝ) ≤ (((1 - q) * (1 + 2 * q)) ^ 2)⁻¹ ∧
      (((1 - q) * (1 + 2 * q)) ^ 2)⁻¹ ≤ ((den2Q.1⁻¹ : ℚ) : ℝ) := by
    push_cast
    exact ⟨inv_anti₀ (lt_of_lt_of_le hden2_lo_pos hden2_mem.1) hden2_mem.2,
      inv_anti₀ hden2_lo_pos hden2_mem.1⟩
  have hrat_mem : (ratQ.1 : ℝ) ≤ ((2 - 4 * q) * qp ^ 2 - qpp * ((1 - q) * (1 + 2 * q))) *
      (((1 - q) * (1 + 2 * q)) ^ 2)⁻¹ ∧
      ((2 - 4 * q) * qp ^ 2 - qpp * ((1 - q) * (1 + 2 * q))) *
        (((1 - q) * (1 + 2 * q)) ^ 2)⁻¹ ≤ (ratQ.2 : ℝ) := by
    rw [hratQ]
    exact imulQ_mem_Icc
      ⟨by push_cast; linarith [htA_mem.1, htB_mem.2],
        by push_cast; linarith [htA_mem.2, htB_mem.1]⟩
      hden2_inv_mem
  have hgpp_eq : gpp = g * (((2 - 4 * q) * qp ^ 2 - qpp * ((1 - q) * (1 + 2 * q))) *
      (((1 - q) * (1 + 2 * q)) ^ 2)⁻¹) := by
    dsimp [gpp, nondimShapeFactorSecondDeriv]; ring
  have hgpp_mem : (gppQ.1 : ℝ) ≤ gpp ∧ gpp ≤ (gppQ.2 : ℝ) := by
    rw [hgpp_eq, hgppQ]
    exact imulQ_mem_Icc hg_mem hrat_mem
  have hal_mem : ((lamQ * g_lo : ℚ) : ℝ) ≤ al ∧ al ≤ ((lamQ * g_hi : ℚ) : ℝ) := by
    push_cast; exact ⟨mul_le_mul_of_nonneg_left hg_mem.1 hlamR.le,
      mul_le_mul_of_nonneg_left hg_mem.2 hlamR.le⟩
  have hal_lo_pos : (0 : ℝ) < (lamQ * g_lo : ℚ) := by push_cast; exact mul_pos hlamR hg_lo0
  push_cast at hgp_mem hal_mem hal_lo_pos
  have halp_mem : ((g_lo + lamQ * (-gp_posQ.2) : ℚ) : ℝ) ≤ alp ∧
      alp ≤ ((g_hi + lamQ * (-gp_posQ.1) : ℚ) : ℝ) := by
    dsimp [alp, nondimEffectiveStretchDeriv]; push_cast
    exact ⟨add_le_add hg_mem.1 (mul_le_mul_of_nonneg_left hgp_mem.1 hlamR.le),
      add_le_add hg_mem.2 (mul_le_mul_of_nonneg_left hgp_mem.2 hlamR.le)⟩
  have halpp_mem : ((2 * (-gp_posQ.2) + lamQ * gppQ.1 : ℚ) : ℝ) ≤ alpp ∧
      alpp ≤ ((2 * (-gp_posQ.1) + lamQ * gppQ.2 : ℚ) : ℝ) := by
    dsimp [alpp, nondimEffectiveStretchSecondDeriv]; push_cast
    exact ⟨add_le_add (by linarith only [hgp_mem.1])
        (mul_le_mul_of_nonneg_left hgpp_mem.1 hlamR.le),
      add_le_add (by linarith only [hgp_mem.2])
        (mul_le_mul_of_nonneg_left hgpp_mem.2 hlamR.le)⟩
  have hal_pos : 0 < al := nondimEffectiveStretch_pos hlamR
  have ht1_eq : (ηQ : ℝ) * (1 + 2 * (lamQ : ℝ) ^ (-3 : ℝ)) =
      ((ηQ * (1 + 2 * (lamQ ^ 3)⁻¹) : ℚ) : ℝ) := by
    rw [rpow_neg_three_eq_cube_inv hlamR]; push_cast; ring
  have hal3_inv_mem : ((1 + 2 * ((lamQ * g_hi) ^ 3)⁻¹ : ℚ) : ℝ) ≤ 1 + 2 * al ^ (-3 : ℝ) ∧
      1 + 2 * al ^ (-3 : ℝ) ≤ ((1 + 2 * ((lamQ * g_lo) ^ 3)⁻¹ : ℚ) : ℝ) := by
    rw [rpow_neg_three_eq_cube_inv hal_pos]; push_cast
    have h1 := inv_anti₀ (pow_pos hal_pos 3) (pow_le_pow_left₀ hal_pos.le hal_mem.2 3)
    have h2 := inv_anti₀ (pow_pos hal_lo_pos 3) (pow_le_pow_left₀ hal_lo_pos.le hal_mem.1 3)
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  obtain ⟨t2Q, ht2Q⟩ : ∃ x : ℚ × ℚ,
      x = imulQ (1 + 2 * ((lamQ * g_hi) ^ 3)⁻¹) (1 + 2 * ((lamQ * g_lo) ^ 3)⁻¹)
        (isqQ (g_lo + lamQ * (-gp_posQ.2)) (g_hi + lamQ * (-gp_posQ.1))).1
        (isqQ (g_lo + lamQ * (-gp_posQ.2)) (g_hi + lamQ * (-gp_posQ.1))).2 := ⟨_, rfl⟩
  have ht2_mem : (t2Q.1 : ℝ) ≤ (1 + 2 * al ^ (-3 : ℝ)) * alp ^ 2 ∧
      (1 + 2 * al ^ (-3 : ℝ)) * alp ^ 2 ≤ (t2Q.2 : ℝ) := by
    rw [ht2Q]
    exact imulQ_mem_Icc hal3_inv_mem (isqQ_mem_Icc halp_mem)
  have hdiff_mem : ((lamQ * g_lo - ((lamQ * g_lo) ^ 2)⁻¹ : ℚ) : ℝ) ≤ al - al ^ (-2 : ℝ) ∧
      al - al ^ (-2 : ℝ) ≤ ((lamQ * g_hi - ((lamQ * g_hi) ^ 2)⁻¹ : ℚ) : ℝ) := by
    rw [rpow_neg_two_eq_sq_inv hal_pos]; push_cast
    have h1 := inv_anti₀ (pow_pos hal_lo_pos 2) (pow_le_pow_left₀ hal_lo_pos.le hal_mem.1 2)
    have h2 := inv_anti₀ (pow_pos hal_pos 2) (pow_le_pow_left₀ hal_pos.le hal_mem.2 2)
    exact ⟨sub_le_sub hal_mem.1 h1, sub_le_sub hal_mem.2 h2⟩
  obtain ⟨t3Q, ht3Q⟩ : ∃ x : ℚ × ℚ,
      x = imulQ (lamQ * g_lo - ((lamQ * g_lo) ^ 2)⁻¹) (lamQ * g_hi - ((lamQ * g_hi) ^ 2)⁻¹)
        (2 * (-gp_posQ.2) + lamQ * gppQ.1) (2 * (-gp_posQ.1) + lamQ * gppQ.2) := ⟨_, rfl⟩
  have ht3_mem : (t3Q.1 : ℝ) ≤ (al - al ^ (-2 : ℝ)) * alpp ∧
      (al - al ^ (-2 : ℝ)) * alpp ≤ (t3Q.2 : ℝ) := by
    rw [ht3Q]
    exact imulQ_mem_Icc hdiff_mem halpp_mem
  rw [deriv_deriv_nondimNeckingEnergy_eq (ηQ : ℝ) hlamR]
  have hform : nondimNeckingSecondDerivFormula (ηQ : ℝ) (lamQ : ℝ) =
      (ηQ : ℝ) * (1 + 2 * (lamQ : ℝ) ^ (-3 : ℝ)) +
        (1 + 2 * al ^ (-3 : ℝ)) * alp ^ 2 + (al - al ^ (-2 : ℝ)) * alpp := rfl
  rw [hform, ht1_eq]
  have hicc1 : (secondDerivIccQ ηQ lamQ E_lo E_hi g_lo g_hi).1 =
      ηQ * (1 + 2 * (lamQ ^ 3)⁻¹) + t2Q.1 + t3Q.1 := by
    dsimp [secondDerivIccQ]
    rw [← hq_loQ, ← hq_hiQ, ← hqp_loQ, ← hqp_hiQ, ← hnumQ, ← hqppQ, ← hdenQ, ← hgqpQ,
      ← hgp_posQ, ← hqp2Q, ← htAQ, ← htBQ, ← hden2Q, ← hratQ, ← hgppQ, ← ht2Q, ← ht3Q]
  have hicc2 : (secondDerivIccQ ηQ lamQ E_lo E_hi g_lo g_hi).2 =
      ηQ * (1 + 2 * (lamQ ^ 3)⁻¹) + t2Q.2 + t3Q.2 := by
    dsimp [secondDerivIccQ]
    rw [← hq_loQ, ← hq_hiQ, ← hqp_loQ, ← hqp_hiQ, ← hnumQ, ← hqppQ, ← hdenQ, ← hgqpQ,
      ← hgp_posQ, ← hqp2Q, ← htAQ, ← htBQ, ← hden2Q, ← hratQ, ← hgppQ, ← ht2Q, ← ht3Q]
  rw [hicc1, hicc2]
  push_cast
  exact ⟨by linarith only [ht2_mem.1, ht3_mem.1], by linarith only [ht2_mem.2, ht3_mem.2]⟩

private lemma secondDeriv_pos_of_exp {ηQ lamQ E_lo E_hi g_lo g_hi : ℚ}
    {k n : ℕ} {neg : Bool} {y lo_y hi_y : ℝ}
    (hlam_pos : 0 < lamQ := by norm_num)
    (hx : 16 * ((lamQ : ℝ) - 29 / 20) = if neg then -((k : ℝ) * y) else (k : ℝ) * y := by norm_num)
    (hy0 : 0 ≤ y := by norm_num) (hy1 : y ≤ 1 := by norm_num)
    (hn : 0 < n := by decide) (hlo_y0 : 0 < lo_y := by norm_num)
    (hlo : lo_y ≤ ∑ m ∈ Finset.range n, y ^ m / Nat.factorial m := by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    (hhi : (∑ m ∈ Finset.range n, y ^ m / Nat.factorial m) +
      y ^ n * (n + 1) / (Nat.factorial n * n) ≤ hi_y := by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    (hE_chk : if neg then (E_lo : ℝ) ≤ (hi_y ^ k)⁻¹ ∧ (lo_y ^ k)⁻¹ ≤ (E_hi : ℝ)
      else (E_lo : ℝ) ≤ lo_y ^ k ∧ hi_y ^ k ≤ (E_hi : ℝ) := by norm_num)
    (hcheck : secondDerivChecksProp E_lo E_hi g_lo g_hi := by
      dsimp [secondDerivChecksProp]; norm_num)
    (hpos : (0 : ℝ) < ((secondDerivIccQ ηQ lamQ E_lo E_hi g_lo g_hi).1 : ℝ) := by
      dsimp [secondDerivIccQ, imulQ, isqQ]; norm_num) :
    0 < deriv (deriv (nondimNeckingEnergy (ηQ : ℝ))) (lamQ : ℝ) :=
  lt_of_lt_of_le hpos
    (secondDeriv_bounds_of_exp hlam_pos hx hy0 hy1 hn hlo_y0 hlo hhi hE_chk hcheck).1

private lemma necking_second_deriv_bounds_at_mid :
    (-3 : ℝ) ≤ deriv (deriv (nondimNeckingEnergy 3)) (33 / 25) ∧
      deriv (deriv (nondimNeckingEnergy 3)) (33 / 25) ≤ -1 := by
  have h := secondDeriv_bounds_of_exp (ηQ := 3) (lamQ := 33 / 25)
    (E_lo := 1249 / 10000) (E_hi := 1251 / 10000) (g_lo := 927 / 1000) (g_hi := 929 / 1000)
    (k := 4) (n := 5) (neg := true) (y := 13 / 25) (lo_y := 1051 / 625) (hi_y := 16821 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by dsimp [secondDerivChecksProp]; norm_num)
  refine ⟨le_trans ?_ (by simpa using h.1), le_trans (by simpa using h.2) ?_⟩
  · dsimp [secondDerivIccQ, imulQ, isqQ]; norm_num
  · dsimp [secondDerivIccQ, imulQ, isqQ]; norm_num

/-- At `η = 3` and `λ = 33 / 25 = 1.32`, the second derivative `w''(3, 33/25)` is strictly
negative (`≈ -2.792`), demonstrating tensile necking instability. -/
theorem necking_second_deriv_neg_at_mid :
    deriv (deriv (nondimNeckingEnergy 3)) (33 / 25) < 0 := by
  linarith [necking_second_deriv_bounds_at_mid.2]

private lemma necking_second_deriv_pos_left :
    0 < deriv (deriv (nondimNeckingEnergy 3)) (11 / 10) := by
  simpa using secondDeriv_pos_of_exp (ηQ := 3) (lamQ := 11 / 10)
    (E_lo := 36 / 10000) (E_hi := 38 / 10000) (g_lo := 99 / 100) (g_hi := 1)
    (k := 8) (n := 5) (neg := true) (y := 7 / 10) (lo_y := 20121 / 10000) (hi_y := 20139 / 10000)

private lemma necking_second_deriv_pos_right :
    0 < deriv (deriv (nondimNeckingEnergy 3)) (3 / 2) := by
  simpa using secondDeriv_pos_of_exp (ηQ := 3) (lamQ := 3 / 2)
    (E_lo := 220 / 100) (E_hi := 223 / 100) (g_lo := 63 / 100) (g_hi := 66 / 100)
    (k := 1) (n := 4) (neg := false) (y := 4 / 5) (lo_y := 22053 / 10000) (hi_y := 22267 / 10000)

/-- At `η = 3`, the second derivative `w''(3, λ)` is strictly positive at the two interval
endpoints `λ = 11 / 10 = 1.1` (`≈ +9.577`) and `λ = 3 / 2 = 1.5` (`≈ +12.011`). -/
theorem necking_second_deriv_pos_endpoints :
    0 < deriv (deriv (nondimNeckingEnergy 3)) (11 / 10) ∧
      0 < deriv (deriv (nondimNeckingEnergy 3)) (3 / 2) :=
  ⟨necking_second_deriv_pos_left, necking_second_deriv_pos_right⟩

/-- Sharp lower bracket at `η = 3`: `w''(3, 1.27) > 0`. -/
theorem necking_second_deriv_pos_127 :
    0 < deriv (deriv (nondimNeckingEnergy 3)) (127 / 100) := by
  simpa using secondDeriv_pos_of_exp (ηQ := 3) (lamQ := 127 / 100)
    (E_lo := 561 / 10000) (E_hi := 562 / 10000) (g_lo := 963 / 1000) (g_hi := 965 / 1000)
    (k := 4) (n := 6) (neg := true) (y := 18 / 25) (lo_y := 10271 / 5000) (hi_y := 4109 / 2000)

/-- Sharp lower bracket at `η = 3`: `w''(3, 1.28) < 0`. -/
theorem necking_second_deriv_neg_128 :
    deriv (deriv (nondimNeckingEnergy 3)) (128 / 100) < 0 := by
  have h := (secondDeriv_bounds_of_exp (ηQ := 3) (lamQ := 128 / 100)
    (E_lo := 658 / 10000) (E_hi := 659 / 10000) (g_lo := 958 / 1000) (g_hi := 959 / 1000)
    (k := 4) (n := 6) (neg := true) (y := 17 / 25) (lo_y := 19737 / 10000) (hi_y := 19739 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by dsimp [secondDerivChecksProp]; norm_num)).2
  refine lt_of_le_of_lt (by simpa using h) ?_
  dsimp [secondDerivIccQ, imulQ, isqQ]; norm_num

/-- Sharp upper bracket at `η = 3`: `w''(3, 1.36) < 0`. -/
theorem necking_second_deriv_neg_136 :
    deriv (deriv (nondimNeckingEnergy 3)) (136 / 100) < 0 := by
  have h := (secondDeriv_bounds_of_exp (ηQ := 3) (lamQ := 136 / 100)
    (E_lo := 2369 / 10000) (E_hi := 2370 / 10000) (g_lo := 880 / 1000) (g_hi := 882 / 1000)
    (k := 2) (n := 6) (neg := true) (y := 18 / 25) (lo_y := 10271 / 5000) (hi_y := 4109 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by dsimp [secondDerivChecksProp]; norm_num)).2
  refine lt_of_le_of_lt (by simpa using h) ?_
  dsimp [secondDerivIccQ, imulQ, isqQ]; norm_num

/-- Sharp upper bracket at `η = 3`: `w''(3, 1.37) > 0`. -/
theorem necking_second_deriv_pos_137 :
    0 < deriv (deriv (nondimNeckingEnergy 3)) (137 / 100) := by
  simpa using secondDeriv_pos_of_exp (ηQ := 3) (lamQ := 137 / 100)
    (E_lo := 2780 / 10000) (E_hi := 2781 / 10000) (g_lo := 865 / 1000) (g_hi := 867 / 1000)
    (k := 2) (n := 6) (neg := true) (y := 16 / 25) (lo_y := 18963 / 10000) (hi_y := 3793 / 2000)

/-- Existence of sharp critical inflection stretches `λ₁ ∈ (127 / 100, 128 / 100)` (`λ_* ≈ 1.28`)
and `λ₂ ∈ (136 / 100, 137 / 100)` (`λ^* ≈ 1.37`) where `w''(3, λ₁) = w''(3, λ₂) = 0`. -/
theorem exists_necking_critical_stretches :
    ∃ lam₁ ∈ Set.Ioo (127 / 100 : ℝ) (128 / 100),
      ∃ lam₂ ∈ Set.Ioo (136 / 100 : ℝ) (137 / 100),
        deriv (deriv (nondimNeckingEnergy 3)) lam₁ = 0 ∧
          deriv (deriv (nondimNeckingEnergy 3)) lam₂ = 0 := by
  have hcont := continuousOn_deriv_deriv_nondimNeckingEnergy 3
  have h127 := necking_second_deriv_pos_127
  have h128 := necking_second_deriv_neg_128
  have h136 := necking_second_deriv_neg_136
  have h137 := necking_second_deriv_pos_137
  have hsub₁ : Set.Icc (127 / 100 : ℝ) (128 / 100) ⊆ Set.Ioi 0 := fun _ hx ↦
    lt_of_lt_of_le (by norm_num) hx.1
  have hsub₂ : Set.Icc (136 / 100 : ℝ) (137 / 100) ⊆ Set.Ioi 0 := fun _ hx ↦
    lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨lam₁, hmem₁, hzero₁⟩ :=
    intermediate_value_Icc' (by norm_num : (127 / 100 : ℝ) ≤ 128 / 100)
      (hcont.mono hsub₁) ⟨h128.le, h127.le⟩
  obtain ⟨lam₂, hmem₂, hzero₂⟩ :=
    intermediate_value_Icc (by norm_num : (136 / 100 : ℝ) ≤ 137 / 100)
      (hcont.mono hsub₂) ⟨h136.le, h137.le⟩
  refine ⟨lam₁, ⟨lt_of_le_of_ne hmem₁.1 ?_, lt_of_le_of_ne hmem₁.2 ?_⟩,
    lam₂, ⟨lt_of_le_of_ne hmem₂.1 ?_, lt_of_le_of_ne hmem₂.2 ?_⟩, hzero₁, hzero₂⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- Documentation of the `0.37` vs `1.37` typographical error in `LCE-localisation-2024.tex:165`:
the printed interval `(1.28, 0.37)` is empty, whereas `1.32 = 33 / 25` lies in `(1.28, 1.37)`
with `w''(3, 33 / 25) < 0`. -/
theorem necking_erratum_empty_interval :
    Set.Ioo (128 / 100 : ℝ) (37 / 100) = ∅ ∧
      (33 / 25 : ℝ) ∈ Set.Ioo (128 / 100 : ℝ) (137 / 100) ∧
      deriv (deriv (nondimNeckingEnergy 3)) (33 / 25) < 0 := by
  refine ⟨Set.Ioo_eq_empty (by norm_num), ⟨by norm_num, by norm_num⟩,
    necking_second_deriv_neg_at_mid⟩

/-- Suppression of necking at sufficiently large crosslink ratio `η ≥ 5`: at `λ = 33 / 25`,
`w''(η, 33/25) > 0` because adding `(η - 3)(1 + 2 λ⁻³)` overcomes the negative director-order
curvature. -/
theorem no_necking_at_mid_large_eta {η : ℝ} (hη : 5 ≤ η) :
    0 < deriv (deriv (nondimNeckingEnergy η)) (33 / 25) := by
  have h3_lo := necking_second_deriv_bounds_at_mid.1
  rw [deriv_deriv_nondimNeckingEnergy_eq η (by norm_num)]
  rw [deriv_deriv_nondimNeckingEnergy_eq 3 (by norm_num)] at h3_lo
  have hdiff :
      nondimNeckingSecondDerivFormula η (33 / 25) -
        nondimNeckingSecondDerivFormula 3 (33 / 25) =
      (η - 3) * (1 + 2 * (33 / 25 : ℝ) ^ (-3 : ℝ)) := by
    dsimp only [nondimNeckingSecondDerivFormula]
    ring
  have hpow : (186 / 100 : ℝ) ≤ 1 + 2 * (33 / 25 : ℝ) ^ (-3 : ℝ) := by
    rw [rpow_neg_three_eq_cube_inv (by norm_num)]
    norm_num
  have hadd : (372 / 100 : ℝ) ≤ (η - 3) * (1 + 2 * (33 / 25 : ℝ) ^ (-3 : ℝ)) := by
    nlinarith
  linarith

end Papers.arxiv_2406_05476
