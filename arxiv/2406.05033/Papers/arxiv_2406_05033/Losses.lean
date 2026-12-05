/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2406_05033.Setup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Verification of Loss Assumptions for Logistic and Squareplus Losses

Formalizes the verification that both the logistic loss `ℓ_logistic(z) = log (1 + exp z)` and the
squareplus loss `ℓ_squareplus(z) = (sqrt (4 + z^2) + z) / 2` satisfy `IndividualLossAssumption`,
together with explicit first and second derivative formulas and non-vacuity sanity checks.

## Main declarations

* `Papers.arxiv_2406_05033.logisticLoss`: the logistic loss `z ↦ Real.log (1 + Real.exp z)`.
* `Papers.arxiv_2406_05033.squareplusLoss`: the squareplus loss
  `z ↦ 0.5 * (Real.sqrt (4 + z ^ 2) + z)`.
* `Papers.arxiv_2406_05033.logisticLoss_assumption`: proof that `logisticLoss` satisfies
  `IndividualLossAssumption`.
* `Papers.arxiv_2406_05033.squareplusLoss_assumption`: proof that `squareplusLoss` satisfies
  `IndividualLossAssumption`.
* `Papers.arxiv_2406_05033.nonSeparable1D_logistic_witness`: joint non-vacuity check on a
  concrete 1D non-separable logistic regression instance.

## Source correspondence

Read against `sections/setup.tex` (lines 60–68) and
`sections/appendix/app-misc.tex`
(`sec:assumptions-on-ell-verification`, lines 5–51, `arXiv:2406.05033v3`):
* `logisticLoss`, `logisticLoss_deriv`, `logisticLoss_deriv2`, `logisticLoss_assumption`:
  logistic loss verification (`app-misc.tex:14–34`).
* `squareplusLoss`, `squareplusLoss_deriv`, `squareplusLoss_deriv2`, `squareplusLoss_assumption`:
  squareplus loss verification (`app-misc.tex:36–50`).

## Formalization notes

None (note: in `app-misc.tex:49`, `sqrt((z / ε²) + 4)` in the informal display is a harmless
typo for `(ε⁻¹)² + 4 = (1/ε)² + 4`, matching line 43).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2406_05033

/-! ### 1. Logistic Loss -/

/-- The logistic classification loss `ℓ(z) = log (1 + exp z)`. -/
def logisticLoss (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp z)

theorem logisticLoss_def (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp z) := rfl

@[simp] theorem logisticLoss_apply (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp z) := rfl

theorem logisticLoss_nonneg (z : ℝ) : 0 ≤ logisticLoss z :=
  Real.log_nonneg (by linarith [Real.exp_pos z])

theorem logisticLoss_deriv : deriv logisticLoss = Real.sigmoid := by
  funext z
  exact (Real.hasDerivAt_log_one_add_exp z).deriv

@[simp] theorem logisticLoss_deriv_apply (z : ℝ) : deriv logisticLoss z = Real.sigmoid z :=
  congrFun logisticLoss_deriv z

theorem logisticLoss_deriv2 (z : ℝ) :
    deriv (deriv logisticLoss) z = Real.sigmoid z * (1 - Real.sigmoid z) := by
  rw [logisticLoss_deriv]
  exact (Real.hasDerivAt_sigmoid z).deriv

theorem logisticLoss_deriv2_apply (z : ℝ) :
    deriv (deriv logisticLoss) z = Real.exp (-z) / (1 + Real.exp (-z)) ^ 2 := by
  rw [logisticLoss_deriv2]
  exact Real.sigmoid_mul_one_sub_sigmoid z

private lemma logisticLoss_tendsto_inv_sq_mul_deriv2 :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * deriv (deriv logisticLoss) ε⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  simp_rw [logisticLoss_deriv2_apply]
  have hrexp : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hlim_pos :
      Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * (Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
    have hcomp : Tendsto (fun ε : ℝ ↦ (ε⁻¹) ^ 2 * Real.exp (-ε⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      hrexp.comp tendsto_inv_nhdsGT_zero
    have hinv_bot : Tendsto (fun ε : ℝ ↦ -ε⁻¹) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
    have hden : Tendsto (fun ε : ℝ ↦ (1 + Real.exp (-ε⁻¹)) ^ 2) (𝓝[>] 0) (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hinv_bot)).pow 2
    have hquot :
        Tendsto (fun ε : ℝ ↦ (ε⁻¹) ^ 2 * Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2)
          (𝓝[>] 0) (𝓝 (0 / (1 + 0) ^ 2)) :=
      hcomp.div hden (by norm_num)
    rw [zero_div] at hquot
    refine hquot.congr (fun ε ↦ ?_)
    rw [inv_pow]
    ring
  have hlim_neg :
      Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * (Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2))
        (𝓝[<] 0) (𝓝 0) := by
    have hneg_pos : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun ε : ℝ ↦ -ε) 0 := continuous_neg.continuousAt
        simpa using h0.continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
        exact neg_pos.2 hε
    have hinv_neg : Tendsto (fun ε : ℝ ↦ -ε⁻¹) (𝓝[<] 0) atTop := by
      have hpos : Tendsto (fun ε : ℝ ↦ (-ε)⁻¹) (𝓝[<] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp hneg_pos
      simpa [inv_neg] using hpos
    have hcomp : Tendsto (fun ε : ℝ ↦ (-ε⁻¹) ^ 2 * Real.exp (-(-ε⁻¹))) (𝓝[<] 0) (𝓝 0) :=
      hrexp.comp hinv_neg
    have hev : ∀ᶠ ε in 𝓝[<] 0,
        |(ε ^ 2)⁻¹ * (Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2)| ≤
          (-ε⁻¹) ^ 2 * Real.exp (-(-ε⁻¹)) := by
      filter_upwards [self_mem_nhdsWithin] with ε _
      have hpos_e : 0 < Real.exp (-ε⁻¹) := Real.exp_pos _
      have hle_exp : Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2 ≤ (Real.exp (-ε⁻¹))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : Real.exp (-ε⁻¹) * Real.exp (-ε⁻¹) ≤ (1 + Real.exp (-ε⁻¹)) ^ 2 := by nlinarith
        calc Real.exp (-ε⁻¹) =
            (Real.exp (-ε⁻¹))⁻¹ * (Real.exp (-ε⁻¹) * Real.exp (-ε⁻¹)) := by
              field_simp [hpos_e.ne']
          _ ≤ (Real.exp (-ε⁻¹))⁻¹ * (1 + Real.exp (-ε⁻¹)) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (inv_pos.2 hpos_e).le
      rw [abs_of_nonneg (by positivity)]
      calc (ε ^ 2)⁻¹ * (Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2)
          ≤ (ε ^ 2)⁻¹ * (Real.exp (-ε⁻¹))⁻¹ :=
            mul_le_mul_of_nonneg_left hle_exp (by positivity)
        _ = (-ε⁻¹) ^ 2 * Real.exp (-(-ε⁻¹)) := by
            rw [Real.exp_neg (-ε⁻¹), neg_sq, inv_pow]
    exact (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hev hcomp)
  have hu : (({(0 : ℝ)}ᶜ : Set ℝ)) = Set.Iio 0 ∪ Set.Ioi 0 := by
    ext x
    exact ne_iff_lt_or_gt
  have hsplit : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
    rw [hu, nhdsWithin_union]
  change Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * (Real.exp (-ε⁻¹) / (1 + Real.exp (-ε⁻¹)) ^ 2))
      (𝓝[≠] 0) (𝓝 0)
  rw [hsplit]
  exact hlim_neg.sup hlim_pos

/-- The logistic loss satisfies all conditions of `IndividualLossAssumption`. -/
theorem logisticLoss_assumption : IndividualLossAssumption logisticLoss where
  nonneg := logisticLoss_nonneg
  contDiff := by
    refine ContDiff.log (contDiff_const.add Real.contDiff_exp) (fun z ↦ ?_)
    linarith [Real.exp_pos z]
  strictConvex := by
    refine StrictMono.strictConvexOn_univ_of_deriv ?_ ?_
    · have hc : Continuous (fun z : ℝ ↦ 1 + Real.exp z) := continuous_const.add Real.continuous_exp
      exact hc.log (fun z ↦ (by positivity : (1 + Real.exp z : ℝ) ≠ 0))
    · rw [logisticLoss_deriv]
      exact Real.sigmoid_strictMono
  tendsto_atBot := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 + Real.exp z) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add Real.tendsto_exp_atBot
    rw [add_zero] at h1
    have hc : Tendsto (fun z : ℝ ↦ Real.log (1 + Real.exp z)) atBot (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at hc
    exact hc
  tendsto_deriv_atBot := by
    rw [logisticLoss_deriv]
    exact Real.tendsto_sigmoid_atBot
  tendsto_deriv_atTop := by
    rw [logisticLoss_deriv]
    exact Real.tendsto_sigmoid_atTop
  deriv2_monoOn_Iic := by
    rw [logisticLoss_deriv]
    intro a ha b hb hab
    simp only [(Real.hasDerivAt_sigmoid _).deriv]
    have ha_le : Real.sigmoid a ≤ 1 / 2 := by
      simpa [Real.sigmoid_zero] using Real.sigmoid_le (a := a) (b := 0) ha
    have hb_le : Real.sigmoid b ≤ 1 / 2 := by
      simpa [Real.sigmoid_zero] using Real.sigmoid_le (a := b) (b := 0) hb
    have hsig_le : Real.sigmoid a ≤ Real.sigmoid b := Real.sigmoid_le hab
    nlinarith [hsig_le, ha_le, hb_le]
  deriv2_antitoneOn_Ici := by
    rw [logisticLoss_deriv]
    intro a ha b hb hab
    simp only [(Real.hasDerivAt_sigmoid _).deriv]
    have ha_ge : 1 / 2 ≤ Real.sigmoid a := by
      simpa [Real.sigmoid_zero] using Real.sigmoid_le (a := 0) (b := a) ha
    have hb_ge : 1 / 2 ≤ Real.sigmoid b := by
      simpa [Real.sigmoid_zero] using Real.sigmoid_le (a := 0) (b := b) hb
    have hsig_le : Real.sigmoid a ≤ Real.sigmoid b := Real.sigmoid_le hab
    nlinarith [hsig_le, ha_ge, hb_ge]
  tendsto_inv_sq_mul_deriv2 := logisticLoss_tendsto_inv_sq_mul_deriv2

/-! ### 2. Squareplus Loss -/

/-- The squareplus loss `ℓ(z) = (sqrt (4 + z^2) + z) / 2` (`barron2021squareplus`). -/
def squareplusLoss (z : ℝ) : ℝ :=
  0.5 * (Real.sqrt (4 + z ^ 2) + z)

theorem squareplusLoss_def (z : ℝ) :
    squareplusLoss z = 0.5 * (Real.sqrt (4 + z ^ 2) + z) := rfl

@[simp] theorem squareplusLoss_apply (z : ℝ) :
    squareplusLoss z = 0.5 * (Real.sqrt (4 + z ^ 2) + z) := rfl

private lemma four_add_sq_pos (z : ℝ) : 0 < 4 + z ^ 2 := by positivity

private lemma abs_lt_sqrt_four_add_sq (z : ℝ) : |z| < Real.sqrt (4 + z ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)

theorem squareplusLoss_nonneg (z : ℝ) : 0 ≤ squareplusLoss z := by
  have hle : -z ≤ Real.sqrt (4 + z ^ 2) :=
    (neg_le_abs z).trans (abs_lt_sqrt_four_add_sq z).le
  rw [squareplusLoss_apply]
  linarith

theorem squareplusLoss_hasDerivAt (z : ℝ) :
    HasDerivAt squareplusLoss (0.5 * (z / Real.sqrt (4 + z ^ 2) + 1)) z := by
  have hsq : HasDerivAt (fun t : ℝ ↦ 4 + t ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).const_add 4)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 + t ^ 2))
      ((2 * z) / (2 * Real.sqrt (4 + z ^ 2))) z :=
    HasDerivAt.sqrt hsq (four_add_sq_pos z).ne'
  have hadd := hsqrt.add (hasDerivAt_id z)
  have hmul := hadd.const_mul (0.5 : ℝ)
  have hpos : 0 < Real.sqrt (4 + z ^ 2) := Real.sqrt_pos.2 (four_add_sq_pos z)
  have heq : 0.5 * (2 * z / (2 * Real.sqrt (4 + z ^ 2)) + 1) =
      0.5 * (z / Real.sqrt (4 + z ^ 2) + 1) := by
    field_simp [hpos.ne']
  rw [heq] at hmul
  exact hmul

theorem squareplusLoss_deriv (z : ℝ) :
    deriv squareplusLoss z = 0.5 * (z / Real.sqrt (4 + z ^ 2) + 1) :=
  (squareplusLoss_hasDerivAt z).deriv

theorem squareplusLoss_deriv_hasDerivAt (z : ℝ) :
    HasDerivAt (deriv squareplusLoss) (2 / (4 + z ^ 2) ^ (3 / 2 : ℝ)) z := by
  have heq : deriv squareplusLoss = fun t : ℝ ↦ 0.5 * (t * (4 + t ^ 2) ^ (-(1 / 2 : ℝ)) + 1) := by
    funext t
    rw [squareplusLoss_deriv, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg (four_add_sq_pos t).le]
  rw [heq]
  have hbase : HasDerivAt (fun t : ℝ ↦ 4 + t ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).const_add 4)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (4 + t ^ 2) ^ (-(1 / 2 : ℝ)))
      (2 * z * (-(1 / 2 : ℝ)) * (4 + z ^ 2) ^ (-(1 / 2 : ℝ) - 1)) z :=
    HasDerivAt.rpow_const hbase (Or.inl (four_add_sq_pos z).ne')
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (4 + t ^ 2) ^ (-(1 / 2 : ℝ)))
      (1 * (4 + z ^ 2) ^ (-(1 / 2 : ℝ)) +
        z * (2 * z * (-(1 / 2 : ℝ)) * (4 + z ^ 2) ^ (-(1 / 2 : ℝ) - 1))) z :=
    (hasDerivAt_id z).mul hrpow
  have hfull := (hmul.add (hasDerivAt_const z 1)).const_mul (0.5 : ℝ)
  have hpos : 0 < 4 + z ^ 2 := four_add_sq_pos z
  have hsplit : (4 + z ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (4 + z ^ 2) =
      (4 + z ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have : -(1 / 2 : ℝ) - 1 + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [← Real.rpow_add_one hpos.ne', this]
  have hinv32 : (4 + z ^ 2) ^ (-(1 / 2 : ℝ) - 1) = ((4 + z ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hpos.le]
    congr 1
    norm_num
  have hhalf : (4 + z ^ 2) ^ (-(1 / 2 : ℝ)) =
      (4 + z ^ 2) * (4 + z ^ 2) ^ (-(1 / 2 : ℝ) - 1) := by
    rw [mul_comm, hsplit]
  have hval : 0.5 * (1 * (4 + z ^ 2) ^ (-(1 / 2 : ℝ)) +
        z * (2 * z * (-(1 / 2 : ℝ)) * (4 + z ^ 2) ^ (-(1 / 2 : ℝ) - 1)) + 0) =
      2 / (4 + z ^ 2) ^ (3 / 2 : ℝ) := by
    rw [hhalf, hinv32]
    ring
  rw [hval] at hfull
  exact hfull

theorem squareplusLoss_deriv2 (z : ℝ) :
    deriv (deriv squareplusLoss) z = 2 / (4 + z ^ 2) ^ (3 / 2 : ℝ) :=
  (squareplusLoss_deriv_hasDerivAt z).deriv

private lemma squareplusLoss_tendsto_atBot : Tendsto squareplusLoss atBot (𝓝 0) := by
  have hlim : Tendsto (fun z : ℝ ↦ 2 / (Real.sqrt (4 + z ^ 2) - z)) atBot (𝓝 0) := by
    have hneg : Tendsto (fun z : ℝ ↦ -z) atBot atTop := tendsto_neg_atBot_atTop
    have hden : Tendsto (fun z : ℝ ↦ Real.sqrt (4 + z ^ 2) - z) atBot atTop := by
      refine tendsto_atTop_mono (fun z ↦ ?_) hneg
      linarith [Real.sqrt_nonneg (4 + z ^ 2)]
    exact tendsto_const_nhds.div_atTop hden
  refine hlim.congr (fun z ↦ ?_)
  have hpos' : 0 < Real.sqrt (4 + z ^ 2) - z := by
    have hz_lt : z < Real.sqrt (4 + z ^ 2) :=
      lt_of_le_of_lt (le_abs_self z) (abs_lt_sqrt_four_add_sq z)
    exact sub_pos.2 hz_lt
  have hmul : (Real.sqrt (4 + z ^ 2) + z) * (Real.sqrt (4 + z ^ 2) - z) = 4 := by
    calc (Real.sqrt (4 + z ^ 2) + z) * (Real.sqrt (4 + z ^ 2) - z)
        = (Real.sqrt (4 + z ^ 2)) ^ 2 - z ^ 2 := by ring
      _ = (4 + z ^ 2) - z ^ 2 := by rw [Real.sq_sqrt (four_add_sq_pos z).le]
      _ = 4 := by ring
  rw [squareplusLoss_apply]
  field_simp [hpos'.ne']
  linarith [hmul]

private lemma sqrt_div_tendsto_atBot :
    Tendsto (fun z : ℝ ↦ Real.sqrt (4 / z ^ 2 + 1)) atBot (𝓝 1) := by
  have hsq_top : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
    have hcomp : Tendsto (fun z : ℝ ↦ |z| ^ 2) atBot atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_abs_atBot_atTop
    simpa [sq_abs] using hcomp
  have hdiv : Tendsto (fun z : ℝ ↦ 4 / z ^ 2) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_top
  have h4 : Tendsto (fun z : ℝ ↦ 4 / z ^ 2 + 1) atBot (𝓝 (0 + 1)) :=
    hdiv.add tendsto_const_nhds
  rw [zero_add] at h4
  have hc : Tendsto (fun z : ℝ ↦ Real.sqrt (4 / z ^ 2 + 1)) atBot (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp h4
  rwa [Real.sqrt_one] at hc

private lemma sqrt_div_tendsto_atTop :
    Tendsto (fun z : ℝ ↦ Real.sqrt (4 / z ^ 2 + 1)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun z : ℝ ↦ 4 / z ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h4 : Tendsto (fun z : ℝ ↦ 4 / z ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
    hdiv.add tendsto_const_nhds
  rw [zero_add] at h4
  have hc : Tendsto (fun z : ℝ ↦ Real.sqrt (4 / z ^ 2 + 1)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp h4
  rwa [Real.sqrt_one] at hc

private lemma squareplusLoss_tendsto_deriv_atBot : Tendsto (deriv squareplusLoss) atBot (𝓝 0) := by
  have heq : deriv squareplusLoss = fun z : ℝ ↦ 0.5 * (z / Real.sqrt (4 + z ^ 2) + 1) :=
    funext squareplusLoss_deriv
  rw [heq]
  have hq : Tendsto (fun z : ℝ ↦ z / Real.sqrt (4 + z ^ 2)) atBot (𝓝 (-1)) := by
    have hneg1 : Tendsto (fun z : ℝ ↦ -(Real.sqrt (4 / z ^ 2 + 1))⁻¹) atBot (𝓝 (-(1 : ℝ)⁻¹)) :=
      (sqrt_div_tendsto_atBot.inv₀ one_ne_zero).neg
    rw [inv_one] at hneg1
    refine hneg1.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with z hz
    have hnz : 0 ≤ (-z) ^ 2 := sq_nonneg (-z)
    have hsq : Real.sqrt (4 + z ^ 2) = (-z) * Real.sqrt (4 / z ^ 2 + 1) := by
      calc Real.sqrt (4 + z ^ 2) = Real.sqrt ((-z) ^ 2 * (4 / z ^ 2 + 1)) := by
            congr 1; field_simp [hz.ne]
        _ = Real.sqrt ((-z) ^ 2) * Real.sqrt (4 / z ^ 2 + 1) := Real.sqrt_mul hnz _
        _ = (-z) * Real.sqrt (4 / z ^ 2 + 1) := by rw [Real.sqrt_sq (neg_pos.2 hz).le]
    rw [hsq]
    have hs_pos : 0 < Real.sqrt (4 / z ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    field_simp [hz.ne, hs_pos.ne']
  have hsum : Tendsto (fun z : ℝ ↦ z / Real.sqrt (4 + z ^ 2) + 1) atBot (𝓝 (-1 + 1)) :=
    hq.add tendsto_const_nhds
  have hmul : Tendsto (fun z : ℝ ↦ 0.5 * (z / Real.sqrt (4 + z ^ 2) + 1)) atBot
      (𝓝 (0.5 * (-1 + 1))) :=
    tendsto_const_nhds.mul hsum
  simpa using hmul

private lemma squareplusLoss_tendsto_deriv_atTop : Tendsto (deriv squareplusLoss) atTop (𝓝 1) := by
  have heq : deriv squareplusLoss = fun z : ℝ ↦ 0.5 * (z / Real.sqrt (4 + z ^ 2) + 1) :=
    funext squareplusLoss_deriv
  rw [heq]
  have hq : Tendsto (fun z : ℝ ↦ z / Real.sqrt (4 + z ^ 2)) atTop (𝓝 1) := by
    have hpos1 : Tendsto (fun z : ℝ ↦ (Real.sqrt (4 / z ^ 2 + 1))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      sqrt_div_tendsto_atTop.inv₀ one_ne_zero
    rw [inv_one] at hpos1
    refine hpos1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    have hsq : Real.sqrt (4 + z ^ 2) = z * Real.sqrt (4 / z ^ 2 + 1) := by
      calc Real.sqrt (4 + z ^ 2) = Real.sqrt (z ^ 2 * (4 / z ^ 2 + 1)) := by
            congr 1; field_simp [hz.ne']
        _ = Real.sqrt (z ^ 2) * Real.sqrt (4 / z ^ 2 + 1) := Real.sqrt_mul (sq_nonneg z) _
        _ = z * Real.sqrt (4 / z ^ 2 + 1) := by rw [Real.sqrt_sq hz.le]
    rw [hsq]
    have hs_pos : 0 < Real.sqrt (4 / z ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    field_simp [hz.ne', hs_pos.ne']
  have hsum : Tendsto (fun z : ℝ ↦ z / Real.sqrt (4 + z ^ 2) + 1) atTop (𝓝 (1 + 1)) :=
    hq.add tendsto_const_nhds
  have hmul : Tendsto (fun z : ℝ ↦ 0.5 * (z / Real.sqrt (4 + z ^ 2) + 1)) atTop
      (𝓝 (0.5 * (1 + 1))) :=
    tendsto_const_nhds.mul hsum
  have h1 : (0.5 : ℝ) * (1 + 1) = 1 := by norm_num
  rwa [h1] at hmul

private lemma squareplusLoss_tendsto_inv_sq_mul_deriv2 :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * deriv (deriv squareplusLoss) ε⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have heq : ∀ ε : ℝ, (ε ^ 2)⁻¹ * deriv (deriv squareplusLoss) ε⁻¹ =
      (ε ^ 2)⁻¹ * (2 / (4 + (ε⁻¹) ^ 2) ^ (3 / 2 : ℝ)) := fun ε ↦ by
    rw [squareplusLoss_deriv2]
  simp_rw [heq]
  have hzero : Tendsto (fun ε : ℝ ↦ (0 : ℝ)) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds
  have hpow : Tendsto (fun ε : ℝ ↦ 2 * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ 2 * |ε|) := continuous_const.mul continuous_abs
    have h0 : Tendsto (fun ε : ℝ ↦ 2 * |ε|) (𝓝[≠] 0) (𝓝 (2 * |(0 : ℝ)|)) :=
      hc.continuousWithinAt.tendsto
    simpa using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hpow
    (Eventually.of_forall fun ε ↦ by positivity) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  have habs : |ε|⁻¹ ≤ Real.sqrt (4 + (ε⁻¹) ^ 2) := by
    rw [← abs_inv, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrpow_sqrt : (4 + (ε⁻¹) ^ 2) ^ (3 / 2 : ℝ) = (Real.sqrt (4 + (ε⁻¹) ^ 2)) ^ 3 := by
    rw [Real.sqrt_eq_rpow]
    have hmul : (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = (3 / 2 : ℝ) := by norm_num
    rw [← hmul, Real.rpow_mul (four_add_sq_pos _).le, Real.rpow_natCast]
  have hpow3 : |ε|⁻¹ ^ 3 ≤ (4 + (ε⁻¹) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [hrpow_sqrt]
    exact pow_le_pow_left₀ (by positivity) habs 3
  have hinv3 : ((4 + (ε⁻¹) ^ 2) ^ (3 / 2 : ℝ))⁻¹ ≤ |ε| ^ 3 := by
    have hle := inv_anti₀ (by positivity : 0 < |ε|⁻¹ ^ 3) hpow3
    simpa [inv_pow, inv_inv] using hle
  have ha2 : |ε| ^ 2 ≠ 0 := (sq_pos_of_ne_zero (abs_ne_zero.2 hε)).ne'
  calc (ε ^ 2)⁻¹ * (2 / (4 + (ε⁻¹) ^ 2) ^ (3 / 2 : ℝ))
      = (2 * (|ε| ^ 2)⁻¹) * ((4 + (ε⁻¹) ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by rw [sq_abs]; ring
    _ ≤ (2 * (|ε| ^ 2)⁻¹) * |ε| ^ 3 :=
        mul_le_mul_of_nonneg_left hinv3 (by positivity)
    _ = 2 * |ε| := by
        calc (2 * (|ε| ^ 2)⁻¹) * |ε| ^ 3
            = 2 * ((|ε| ^ 2)⁻¹ * (|ε| ^ 2 * |ε|)) := by ring
          _ = 2 * |ε| := by rw [inv_mul_cancel_left₀ ha2]

/-- The squareplus loss satisfies all conditions of `IndividualLossAssumption`. -/
theorem squareplusLoss_assumption : IndividualLossAssumption squareplusLoss where
  nonneg := squareplusLoss_nonneg
  contDiff := by
    have hpoly : ContDiff ℝ 3 (fun z : ℝ ↦ (4 + z ^ 2 : ℝ)) :=
      contDiff_const.add (contDiff_id.pow 2)
    have hsqrt : ContDiff ℝ 3 (fun z : ℝ ↦ Real.sqrt (4 + z ^ 2)) :=
      ContDiff.sqrt hpoly (fun z ↦ (four_add_sq_pos z).ne')
    exact contDiff_const.mul (hsqrt.add contDiff_id)
  strictConvex := by
    refine strictConvexOn_univ_of_deriv2_pos ?_ ?_
    · exact ((continuous_const.add (continuous_pow 2)).sqrt.add continuous_id).const_mul 0.5
    · intro z
      change 0 < deriv (deriv squareplusLoss) z
      rw [squareplusLoss_deriv2]
      exact div_pos two_pos (Real.rpow_pos_of_pos (four_add_sq_pos z) _)
  tendsto_atBot := squareplusLoss_tendsto_atBot
  tendsto_deriv_atBot := squareplusLoss_tendsto_deriv_atBot
  tendsto_deriv_atTop := squareplusLoss_tendsto_deriv_atTop
  deriv2_monoOn_Iic := by
    intro a ha b hb hab
    rw [squareplusLoss_deriv2, squareplusLoss_deriv2]
    have hneg : 0 ≤ -b ∧ -b ≤ -a := ⟨neg_nonneg.2 hb, neg_le_neg hab⟩
    have hsq : b ^ 2 ≤ a ^ 2 := by
      calc b ^ 2 = (-b) ^ 2 := by ring
        _ ≤ (-a) ^ 2 := pow_le_pow_left₀ hneg.1 hneg.2 2
        _ = a ^ 2 := by ring
    have hbase : 4 + b ^ 2 ≤ 4 + a ^ 2 := by linarith
    have hrpow : (4 + b ^ 2) ^ (3 / 2 : ℝ) ≤ (4 + a ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (four_add_sq_pos b).le hbase (by norm_num)
    exact div_le_div_of_nonneg_left zero_le_two
      (Real.rpow_pos_of_pos (four_add_sq_pos b) _) hrpow
  deriv2_antitoneOn_Ici := by
    intro a ha b hb hab
    rw [squareplusLoss_deriv2, squareplusLoss_deriv2]
    have ha0 : 0 ≤ a := ha
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 hab 2
    have hbase : 4 + a ^ 2 ≤ 4 + b ^ 2 := by linarith
    have hrpow : (4 + a ^ 2) ^ (3 / 2 : ℝ) ≤ (4 + b ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (four_add_sq_pos a).le hbase (by norm_num)
    exact div_le_div_of_nonneg_left zero_le_two
      (Real.rpow_pos_of_pos (four_add_sq_pos a) _) hrpow
  tendsto_inv_sq_mul_deriv2 := squareplusLoss_tendsto_inv_sq_mul_deriv2

/-! ### 3. Joint Non-Vacuity Check -/

/-- Joint intended-domain non-vacuity check: the 1D dataset `x = ![1, -1, 1]` with `y = ![1, 1, 1]`
satisfies `IsBinaryLabels`, `IsNonSeparable1D`, and `IndividualLossAssumption logisticLoss`. -/
theorem nonSeparable1D_logistic_witness :
    IndividualLossAssumption logisticLoss ∧
      IsBinaryLabels (![1, 1, 1] : Fin 3 → ℝ) ∧
      IsNonSeparable1D (![1, -1, 1] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
  refine ⟨logisticLoss_assumption, fun i ↦ ?_, fun w ↦ ?_⟩
  · fin_cases i <;> left <;> rfl
  · rcases le_total w 0 with hw | hw
    · exact ⟨0, by simp; linarith⟩
    · exact ⟨1, by simp; linarith⟩

end Papers.arxiv_2406_05033
