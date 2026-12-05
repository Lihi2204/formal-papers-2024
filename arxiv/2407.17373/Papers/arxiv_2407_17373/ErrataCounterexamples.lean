module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17373.Mollifier
public import Papers.arxiv_2407_17373.Variance

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Lemma 3.1 and Proposition 3.3

Constructs compiling counterexamples on genuine `IsMinMaxLandscape` objectives and canonical
`EuclideanSpace ℝ (Fin 1)` probability laws under standard Lean axioms for the two literal
statement discrepancies documented in `Papers/arxiv-2407.17373/README.md`
(`## Formalization Notes`):

1. **Erratum 1 counterexample (Lemma 3.1, `lemV`, `CBO_for_MinMax_Problems.tex`, lines 528, 545,
   and 918)**: on the constructed `IsMinMaxLandscape` objective `sampleNonconvexObj`, the symmetric
   3-point law `erratum1Law` strictly violates both the literal $L^1$ Lemma 3.1 variance drift
   inequality (even with coefficient `2 * √2`, hence also with literal coefficient `2`) and the
   resulting differential inequality on `(0, δ)` for every `IsMeanFieldCBO` solution starting from
   `erratum1Law`.
2. **Erratum 2 counterexample (Proposition 3.3, `propositive`, `CBO_for_MinMax_Problems.tex`,
   lines 704--709 and Appendix lines 1089--1153)**: an asymmetric `IsMinMaxLandscape` objective
   `erratum2Obj` and 3-point probability laws `erratum2Law p` whose expected consensus error stays
   uniformly bounded by `11`, yet whose initial mollifier generator ratio at `t = 0` diverges to
   `-∞` as `p → 0⁺`, refuting any `(X₀, Y₀)`-independent decay rate `ϑ` in the Appendix Grönwall
   generator bound (line 1144).

## Main declarations

- **Erratum 1 (`lemV`)**: `Papers.«arxiv-2407.17373».erratum1Law`,
  `erratum1Law_def`, `isProbabilityMeasure_erratum1Law`, `erratum1_static_counterexample`,
  `erratum1_static_counterexample_literal`, `erratum1_dynamic_counterexample`,
  `erratum1_dynamic_counterexample_literal`.
- **Erratum 2 (`propositive`)**: `Papers.«arxiv-2407.17373».erratum2Obj`, `erratum2Obj_def`,
  `erratum2Obj_apply`, `isMinMaxLandscape_erratum2Obj`,
  `Papers.«arxiv-2407.17373».erratum2Law`, `erratum2Law_def`, `isProbabilityMeasure_erratum2Law`,
  `erratum2_unbounded_decay_rate`.

## Source correspondence

- `lemV` (`CBO_for_MinMax_Problems.tex`, Lemma 3.1, lines 528, 545, and 918): `erratum1Law`,
  `erratum1_static_counterexample`, `erratum1_static_counterexample_literal`,
  `erratum1_dynamic_counterexample`, `erratum1_dynamic_counterexample_literal`.
- `propositive` & Appendix (`CBO_for_MinMax_Problems.tex`, Proposition 3.3, lines 704--709 and
  1089--1153): `erratum2Obj`, `isMinMaxLandscape_erratum2Obj`, `erratum2Law`,
  `erratum2_unbounded_decay_rate`.

## Formalization notes

Documents counterexamples on genuine `IsMinMaxLandscape` objectives for two literal statement
discrepancies in `arXiv:2407.17373v1`: the $L^1$ inner-consensus cross term in Lemma 3.1
(`lemV`, lines 528 and 545) and the expectation-only hypothesis in Proposition 3.3
(`propositive`, lines 704--709 and Appendix lines 1089--1153).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_17373

/-! ### Private Analytic and Discrete-Measure Helpers -/

section Helpers

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma single_zero_apply (c : ℝ) :
    (PiLp.single 2 (0 : Fin 1) c : EuclideanSpace ℝ (Fin 1)) 0 = c := by simp

private lemma hasDerivAt_real_tanh (t : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t := by
  rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
  have hpos : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hpos using 1
  field_simp [hpos]; linarith [Real.cosh_sq_sub_sinh_sq t]

private lemma continuous_real_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_real_tanh t).continuousAt

private lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 Real.tanh :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_real_tanh t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_real_tanh t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh t])
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

private lemma strictMono_real_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_real_tanh t).deriv]; exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos t))

private lemma tanh_one_gt_three_fourths : (3 / 4 : ℝ) < Real.tanh 1 := by
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith [Real.exp_pos 1]

private lemma abs_tanh_ge_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (1 / 4 : ℝ) * |t| ≤ |Real.tanh t| := by
  wlog hnonneg : 0 ≤ t generalizing t
  · simpa [Real.tanh_neg, abs_neg] using this (t := -t) (by simpa using ht) (by linarith)
  have htan_nn : 0 ≤ Real.tanh t := by
    rw [← Real.tanh_zero]; exact strictMono_real_tanh.monotone hnonneg
  rw [abs_of_nonneg hnonneg, abs_of_nonneg htan_nn]
  rcases eq_or_lt_of_le hnonneg with rfl | hpos
  · simp [Real.tanh_zero]
  · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope Real.tanh hpos continuous_real_tanh.continuousOn
      fun s _ ↦ (hasDerivAt_real_tanh s).differentiableAt.differentiableWithinAt
    have hderiv : (1 / 4 : ℝ) ≤ deriv Real.tanh c := by
      rw [(hasDerivAt_real_tanh c).deriv, le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos c))]
      have hc_le : Real.cosh c ≤ (2.72 + 1) / 2 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hc.2.le.trans (abs_le.mp ht).2)
        have h2 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc.1])
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.cosh_pos c]
    rw [hmv, Real.tanh_zero, sub_zero, sub_zero, le_div_iff₀ hpos] at hderiv; linarith

private lemma ratSq_lip (u v : ℝ) : |u ^ 2 / (1 + u ^ 2) - v ^ 2 / (1 + v ^ 2)| ≤ |u - v| := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  rw [show u ^ 2 / (1 + u ^ 2) - v ^ 2 / (1 + v ^ 2) =
      (u - v) * ((u + v) / ((1 + u ^ 2) * (1 + v ^ 2))) by field_simp [hu.ne', hv.ne']; ring,
    abs_mul]
  have hbound : |(u + v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hu hv), div_le_one (mul_pos hu hv)]
    have h1 : |u| ≤ (1 + u ^ 2) / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have h2 : |v| ≤ (1 + v ^ 2) / 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    nlinarith [abs_add_le u v, sq_nonneg u, sq_nonneg v]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (mul_one _)

private lemma integral_eq_zero_of_map_neg_eq {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsym : ρ.map (fun v ↦ -v) = ρ) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hodd : ∀ v, f (-v) = -f v) : ∫ v, f v ∂ρ = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))) ρ ρ :=
    ⟨(MeasurableEquiv.neg _).measurable, hsym⟩
  have heq : ∫ v, f v ∂ρ = -(∫ v, f v ∂ρ) := by
    calc ∫ v, f v ∂ρ = ∫ v, f (-v) ∂ρ := (hmp.integral_comp' f).symm
      _ = ∫ v, -f v ∂ρ := integral_congr_ae (.of_forall hodd)
      _ = -(∫ v, f v ∂ρ) := integral_neg _
  exact (smul_eq_zero.mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heq :
    (2 : ℝ) • (∫ v, f v ∂ρ) = 0)).resolve_left two_ne_zero

private lemma threeDirac_prob {α : Type*} [MeasurableSpace α]
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (a₀ a₁ a₂ : α) :
    IsProbabilityMeasure (ENNReal.ofReal w₀ • Measure.dirac a₀ +
      ENNReal.ofReal w₁ • Measure.dirac a₁ + ENNReal.ofReal w₂ • Measure.dirac a₂) := by
  constructor
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hw₀ hw₁, ← ENNReal.ofReal_add (add_nonneg hw₀ hw₁) hw₂, hsum,
    ENNReal.ofReal_one]

private lemma map_threeDirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) (w₀ w₁ w₂ : ℝ≥0∞) (a₀ a₁ a₂ : α) :
    (w₀ • Measure.dirac a₀ + w₁ • Measure.dirac a₁ + w₂ • Measure.dirac a₂).map g =
      w₀ • Measure.dirac (g a₀) + w₁ • Measure.dirac (g a₁) + w₂ • Measure.dirac (g a₂) := by
  ext s hs
  simp only [Measure.map_apply hg hs, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hg hs), Measure.dirac_apply' _ hs]
  rfl

private lemma integral_threeDirac {α F : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (a₀ a₁ a₂ : α) (f : α → F) :
    ∫ x, f x ∂(ENNReal.ofReal w₀ • Measure.dirac a₀ + ENNReal.ofReal w₁ • Measure.dirac a₁ +
        ENNReal.ofReal w₂ • Measure.dirac a₂) = w₀ • f a₀ + w₁ • f a₁ + w₂ • f a₂ := by
  have hi (w : ℝ) (a : α) : Integrable f (ENNReal.ofReal w • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hi w₀ a₀).add_measure (hi w₁ a₁)) (hi w₂ a₂),
    integral_add_measure (hi w₀ a₀) (hi w₁ a₁), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

end Helpers

/-! ### Erratum 1 Counterexample (`lemV`) -/

section Erratum1Counterexample

/-- Symmetric 3-point probability law supported on `(0, 0)`, `(e₁, yBar(e₁))`, and
`(-e₁, -yBar(e₁))` with weights `1 - 10⁻⁴`, `5 × 10⁻⁵`, and `5 × 10⁻⁵`. -/
noncomputable def erratum1Law :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (1 - 1 / 10000) • Measure.dirac (0, 0) +
    ENNReal.ofReal (1 / 20000) • Measure.dirac (PiLp.single 2 (0 : Fin 1) 1,
      sampleNonconvexYBar (PiLp.single 2 (0 : Fin 1) 1)) +
    ENNReal.ofReal (1 / 20000) • Measure.dirac (-PiLp.single 2 (0 : Fin 1) 1,
      -sampleNonconvexYBar (PiLp.single 2 (0 : Fin 1) 1))

lemma erratum1Law_def :
    erratum1Law =
      ENNReal.ofReal (1 - 1 / 10000) • Measure.dirac (0, 0) +
        ENNReal.ofReal (1 / 20000) • Measure.dirac (PiLp.single 2 (0 : Fin 1) 1,
          sampleNonconvexYBar (PiLp.single 2 (0 : Fin 1) 1)) +
        ENNReal.ofReal (1 / 20000) • Measure.dirac (-PiLp.single 2 (0 : Fin 1) 1,
          -sampleNonconvexYBar (PiLp.single 2 (0 : Fin 1) 1)) := rfl

/-- `erratum1Law` is a probability measure. -/
theorem isProbabilityMeasure_erratum1Law : IsProbabilityMeasure erratum1Law :=
  threeDirac_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _

private lemma erratum1_sym_rhoY :
    (erratum1Law.map Prod.snd).map (fun v ↦ -v) = erratum1Law.map Prod.snd := by
  rw [erratum1Law_def, map_threeDirac measurable_snd, map_threeDirac measurable_neg]
  simp only [neg_zero, neg_neg]; abel

private lemma erratum1_inner_zero :
    innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) 0 = 0 := by
  rw [innerConsensus_apply]
  have h0 : ∫ y, cboWeight sampleNonconvexObj (-10000) 0 y • y ∂(erratum1Law.map Prod.snd) = 0 :=
    integral_eq_zero_of_map_neg_eq erratum1_sym_rhoY fun y ↦ by
      simp [cboWeight_apply, sampleNonconvexObj_apply, Real.tanh_zero]
  rw [h0, smul_zero]

private lemma erratum1_inner_neg_e1 :
    innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
      (-(PiLp.single 2 (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1))) =
      -innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
        (PiLp.single 2 (0 : Fin 1) 1) := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) 1
  rw [innerConsensus_apply, innerConsensus_apply, ← smul_neg]
  have hev (y : EuclideanSpace ℝ (Fin 1)) :
      sampleNonconvexObj (-e₁) (-y) = sampleNonconvexObj e₁ y := by
    simp only [sampleNonconvexObj_apply, PiLp.neg_apply, Real.tanh_neg, abs_neg]
    rw [show (-y 0 - (1 / 10 : ℝ) * -Real.tanh (e₁ 0)) ^ 2 =
        (y 0 - (1 / 10 : ℝ) * Real.tanh (e₁ 0)) ^ 2 by ring]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 1)))
      (erratum1Law.map Prod.snd) (erratum1Law.map Prod.snd) :=
    ⟨(MeasurableEquiv.neg _).measurable, erratum1_sym_rhoY⟩
  have hden : ∫ y, cboWeight sampleNonconvexObj (-10000) (-e₁) y ∂(erratum1Law.map Prod.snd) =
      ∫ y, cboWeight sampleNonconvexObj (-10000) e₁ y ∂(erratum1Law.map Prod.snd) := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [MeasurableEquiv.neg_apply, cboWeight_apply, hev y])
  have hnum : ∫ y, cboWeight sampleNonconvexObj (-10000) (-e₁) y • y ∂(erratum1Law.map Prod.snd) =
      -(∫ y, cboWeight sampleNonconvexObj (-10000) e₁ y • y ∂(erratum1Law.map Prod.snd)) := by
    rw [← hmp.integral_comp', ← integral_neg]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [MeasurableEquiv.neg_apply, cboWeight_apply, hev y, smul_neg])
  rw [hden, hnum]

private lemma erratum1_outer_eq_zero :
    outerConsensus sampleNonconvexObj 1 10000
      (erratum1Law.map Prod.fst) (erratum1Law.map Prod.snd) = 0 := by
  rw [outerConsensus_apply]
  have hnum : ∫ x, cboWeight sampleNonconvexObj 1 x
      (innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) x) • x
      ∂(erratum1Law.map Prod.fst) = 0 := by
    rw [erratum1Law_def, map_threeDirac measurable_fst,
      integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    have hE_eq :
        sampleNonconvexObj (-(PiLp.single 2 (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1)))
            (innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
              (-(PiLp.single 2 (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1)))) =
          sampleNonconvexObj (PiLp.single 2 (0 : Fin 1) 1)
            (innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
              (PiLp.single 2 (0 : Fin 1) 1)) := by
      rw [erratum1_inner_neg_e1]
      simp only [sampleNonconvexObj_apply, PiLp.neg_apply, Real.tanh_neg, abs_neg]
      rw [show (-innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
          (PiLp.single 2 (0 : Fin 1) 1) 0 -
          (1 / 10 : ℝ) * -Real.tanh ((PiLp.single 2 (0 : Fin 1) 1 :
            EuclideanSpace ℝ (Fin 1)) 0)) ^ 2 =
          (innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
            (PiLp.single 2 (0 : Fin 1) 1) 0 -
            (1 / 10 : ℝ) * Real.tanh ((PiLp.single 2 (0 : Fin 1) 1 :
              EuclideanSpace ℝ (Fin 1)) 0)) ^ 2 by ring]
    simp only [cboWeight_apply, smul_zero, zero_add, ← erratum1Law_def]
    rw [hE_eq]; module
  rw [hnum, smul_zero]

private lemma erratum1_inner_e1_bounds :
    (3 / 40 : ℝ) < (1 / 10 : ℝ) * Real.tanh 1 ∧ (1 / 10 : ℝ) * Real.tanh 1 < 1 / 10 ∧
      (99 / 100 : ℝ) * ((1 / 10 : ℝ) * Real.tanh 1) ≤
        innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
          (PiLp.single 2 (0 : Fin 1) 1) 0 ∧
      innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd)
          (PiLp.single 2 (0 : Fin 1) 1) 0 ≤ (1 / 10 : ℝ) * Real.tanh 1 := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) 1
  set b : ℝ := (1 / 10 : ℝ) * Real.tanh 1
  set m : ℝ := innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) e₁ 0
  have hb_lo : (3 / 40 : ℝ) < b := by dsimp [b]; linarith [tanh_one_gt_three_fourths]
  have hb_hi : b < 1 / 10 := by dsimp [b]; linarith [Real.tanh_lt_one 1]
  have hb_pos : 0 < b := by linarith
  set c := Real.exp (10000 * |Real.tanh 1|)
  set w0 := Real.exp (-10000 * (b ^ 2 / (1 + b ^ 2)))
  set w2 := Real.exp (-10000 * ((2 * b) ^ 2 / (1 + (2 * b) ^ 2)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hw0_pos : 0 < w0 := Real.exp_pos _; have hw2_pos : 0 < w2 := Real.exp_pos _
  have hwt0 : cboWeight sampleNonconvexObj (-10000) e₁ 0 = c * w0 := by
    rw [cboWeight_apply, sampleNonconvexObj_apply, single_zero_apply, PiLp.zero_apply,
      ← Real.exp_add]; congr 1; dsimp [b]; ring
  have hwt1 : cboWeight sampleNonconvexObj (-10000) e₁ (sampleNonconvexYBar e₁) = c := by
    rw [cboWeight_apply, sampleNonconvexObj_apply, sampleNonconvexYBar_apply_zero,
      single_zero_apply]; congr 1; ring
  have hwt2 : cboWeight sampleNonconvexObj (-10000) e₁ (-sampleNonconvexYBar e₁) = c * w2 := by
    rw [cboWeight_apply, sampleNonconvexObj_apply, PiLp.neg_apply, sampleNonconvexYBar_apply_zero,
      single_zero_apply, ← Real.exp_add]; congr 1; dsimp [b]; ring
  have hm_eq : m = b * ((1 / 20000 : ℝ) * (1 - w2)) /
      ((1 - 1 / 10000 : ℝ) * w0 + (1 / 20000 : ℝ) + (1 / 20000 : ℝ) * w2) := by
    dsimp only [m]
    rw [innerConsensus_apply, erratum1Law_def, map_threeDirac measurable_snd,
      integral_threeDirac (by norm_num) (by norm_num) (by norm_num),
      integral_threeDirac (by norm_num) (by norm_num) (by norm_num), hwt0, hwt1, hwt2]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply,
      sampleNonconvexYBar_apply_zero, single_zero_apply, smul_eq_mul, mul_zero, zero_add]
    have hden_ne : (1 - 1 / 10000 : ℝ) * w0 + (1 / 20000 : ℝ) + (1 / 20000 : ℝ) * w2 ≠ 0 := by
      positivity
    dsimp only [b]; field_simp [hc_pos.ne', hden_ne]; ring
  have hw0_lt : w0 < (1 : ℝ) / 10 ^ 7 := by
    have hdiv : (1 / 400 : ℝ) ≤ b ^ 2 / (1 + b ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hexp25 : (2 : ℝ) ^ 25 < Real.exp 25 := by
      calc (2 : ℝ) ^ 25 < (Real.exp 1) ^ 25 :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
        _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.exp_le_exp.mpr (by linarith : -10000 * (b ^ 2 / (1 + b ^ 2)) ≤ -25)).trans_lt (by
      rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 25) (by norm_num)]
      linarith [show (10 : ℝ) ^ 7 < (2 : ℝ) ^ 25 by norm_num, hexp25])
  have hw2_le : w2 ≤ w0 := Real.exp_le_exp.mpr (by
    have hsub : b ^ 2 / (1 + b ^ 2) ≤ (2 * b) ^ 2 / (1 + (2 * b) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith)
  have hden_pos : 0 < (1 - 1 / 10000 : ℝ) * w0 + (1 / 20000 : ℝ) + (1 / 20000 : ℝ) * w2 := by
    positivity
  exact ⟨hb_lo, hb_hi, by rw [hm_eq, le_div_iff₀ hden_pos]; nlinarith,
    by rw [hm_eq, div_le_iff₀ hden_pos]; nlinarith⟩

/-- Static counterexample to the literal $L^1$ inner-consensus variance drift inequality on
`sampleNonconvexObj`: under `erratum1Law`, the exact variance drift strictly exceeds the literal
$L^1$ bound (even with the larger `2 * √2` cross-term coefficient). -/
theorem erratum1_static_counterexample :
    let ρX := erratum1Law.map Prod.fst;
    let ρY := erratum1Law.map Prod.snd;
    let V := (∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law) +
      (∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law);
    -(2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2) * V +
      2 * Real.sqrt 2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt V *
        (‖(0 : EuclideanSpace ℝ (Fin 1)) - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ +
          ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ∂erratum1Law) +
      (1 / 10 : ℝ) ^ 2 *
        (‖(0 : EuclideanSpace ℝ (Fin 1)) - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ ^ 2 +
          ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ^ 2 ∂erratum1Law) <
    (∫ q, (-2 * (1 : ℝ) * inner ℝ (q.1 - 0)
          (q.1 - outerConsensus sampleNonconvexObj 1 10000 ρX ρY) +
        (1 / 10 : ℝ) ^ 2 *
          ‖q.1 - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ ^ 2) ∂erratum1Law) +
    (∫ q, (-2 * (1 : ℝ) * inner ℝ (q.2 - 0)
          (q.2 - innerConsensus sampleNonconvexObj 10000 ρY q.1) +
        (1 / 10 : ℝ) ^ 2 *
          ‖q.2 - innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ^ 2) ∂erratum1Law) := by
  dsimp only
  set ρX := erratum1Law.map Prod.fst; set ρY := erratum1Law.map Prod.snd
  set b : ℝ := (1 / 10 : ℝ) * Real.tanh 1
  set m : ℝ := innerConsensus sampleNonconvexObj 10000 ρY (PiLp.single 2 (0 : Fin 1) 1) 0
  obtain ⟨hb_lo, hb_hi, hm_lo0, hm_hi0⟩ := erratum1_inner_e1_bounds
  change (3 / 40 : ℝ) < b at hb_lo
  change b < 1 / 10 at hb_hi
  have hm_lo : (99 / 100 : ℝ) * b ≤ m := hm_lo0
  have hm_hi : m ≤ b := hm_hi0
  have hm_pos : 0 < m := by linarith
  have hout := erratum1_outer_eq_zero; have hin0 := erratum1_inner_zero
  have hinNeg := erratum1_inner_neg_e1
  have hVX : ∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law = 1 / 10000 := by
    rw [erratum1Law_def, integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    simp only [sub_zero, norm_fin1, PiLp.zero_apply, PiLp.neg_apply, single_zero_apply,
      smul_eq_mul]; norm_num
  have hVY : ∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law =
      (1 / 10000 : ℝ) * b ^ 2 := by
    rw [erratum1Law_def, integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    simp only [sub_zero, norm_fin1, PiLp.zero_apply, PiLp.neg_apply, sampleNonconvexYBar_apply_zero,
      single_zero_apply, smul_eq_mul, abs_neg, sq_abs]; dsimp [b]; ring
  have hL1 : ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
      innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ∂erratum1Law = (1 / 10000 : ℝ) * m := by
    rw [erratum1Law_def, integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    dsimp only [ρY]; rw [hin0, hinNeg]
    simp only [zero_sub, norm_neg, norm_fin1, PiLp.zero_apply, abs_zero, smul_eq_mul]
    rw [abs_of_pos hm_pos]; ring
  have hL2 : ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
      innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ^ 2 ∂erratum1Law =
      (1 / 10000 : ℝ) * m ^ 2 := by
    rw [erratum1Law_def, integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    dsimp only [ρY]; rw [hin0, hinNeg]
    simp only [zero_sub, norm_neg, norm_fin1, PiLp.zero_apply, abs_zero, zero_pow two_ne_zero,
      smul_eq_mul, sq_abs]; ring
  have hDX : ∫ q, (-2 * (1 : ℝ) * inner ℝ (q.1 - 0)
        (q.1 - outerConsensus sampleNonconvexObj 1 10000 ρX ρY) +
      (1 / 10 : ℝ) ^ 2 * ‖q.1 - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ ^ 2)
      ∂erratum1Law = -(2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2) * (1 / 10000 : ℝ) := by
    rw [hout, erratum1Law_def, integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    simp only [sub_zero, real_inner_self_eq_norm_sq, norm_fin1, PiLp.zero_apply, PiLp.neg_apply,
      single_zero_apply, smul_eq_mul]; norm_num
  have hDY : ∫ q, (-2 * (1 : ℝ) * inner ℝ (q.2 - 0)
        (q.2 - innerConsensus sampleNonconvexObj 10000 ρY q.1) +
      (1 / 10 : ℝ) ^ 2 * ‖q.2 - innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ^ 2)
      ∂erratum1Law = (1 / 10000 : ℝ) * (-2 * b * (b - m) + (1 / 10 : ℝ) ^ 2 * (b - m) ^ 2) := by
    rw [erratum1Law_def, integral_threeDirac (by norm_num) (by norm_num) (by norm_num)]
    dsimp only [ρY]; rw [hin0, hinNeg]
    simp only [sub_zero, PiLp.inner_apply, Fintype.sum_unique, Fin.default_eq_zero, norm_fin1,
      PiLp.sub_apply, PiLp.zero_apply, PiLp.neg_apply, sampleNonconvexYBar_apply_zero,
      single_zero_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, sq_abs]
    dsimp only [b, m]; ring
  rw [hVX, hVY, hL1, hL2, hDX, hDY, hout]
  simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_add]
  have hb_sq : b ^ 2 < 1 / 100 := by nlinarith [hb_lo, hb_hi]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrtV : Real.sqrt ((1 / 10000 : ℝ) + (1 / 10000 : ℝ) * b ^ 2) ≤ 2 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 100)]; exact Real.sqrt_le_sqrt (by linarith)
  have hcross : 2 * Real.sqrt 2 * (1 + (1 / 10 : ℝ) ^ 2) *
      Real.sqrt ((1 / 10000 : ℝ) + (1 / 10000 : ℝ) * b ^ 2) * ((1 / 10000 : ℝ) * m) ≤
      2 * (3 / 2) * (1 + (1 / 10 : ℝ) ^ 2) * (2 / 100) * ((1 / 10000 : ℝ) * b) := by
    have h1 := mul_le_mul hsqrt2 hsqrtV (Real.sqrt_nonneg _) (by norm_num)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤
        2 * (1 + (1 / 10 : ℝ) ^ 2))) (by linarith : (1 / 10000 : ℝ) * m ≤ (1 / 10000 : ℝ) * b)
      (by positivity) (by norm_num)
    linarith
  have hbm : b * (b - m) ≤ b ^ 2 / 100 := by nlinarith
  have hm2 : m ^ 2 ≤ b ^ 2 := by nlinarith
  have hmain : (606 / 10000 : ℝ) * b < (196 / 100 : ℝ) * b ^ 2 := by nlinarith
  linarith [hcross, hbm, hm2, hmain, sq_nonneg (b - m)]

/-- Static counterexample to the literal $L^1$ variance drift inequality with exact coefficient
`2` in the cross term on `sampleNonconvexObj` and `erratum1Law`. -/
theorem erratum1_static_counterexample_literal :
    let ρX := erratum1Law.map Prod.fst;
    let ρY := erratum1Law.map Prod.snd;
    let V := (∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law) +
      (∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law);
    -(2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2) * V +
      2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt V *
        (‖(0 : EuclideanSpace ℝ (Fin 1)) - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ +
          ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ∂erratum1Law) +
      (1 / 10 : ℝ) ^ 2 *
        (‖(0 : EuclideanSpace ℝ (Fin 1)) - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ ^ 2 +
          ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ^ 2 ∂erratum1Law) <
    (∫ q, (-2 * (1 : ℝ) * inner ℝ (q.1 - 0)
          (q.1 - outerConsensus sampleNonconvexObj 1 10000 ρX ρY) +
        (1 / 10 : ℝ) ^ 2 *
          ‖q.1 - outerConsensus sampleNonconvexObj 1 10000 ρX ρY‖ ^ 2) ∂erratum1Law) +
    (∫ q, (-2 * (1 : ℝ) * inner ℝ (q.2 - 0)
          (q.2 - innerConsensus sampleNonconvexObj 10000 ρY q.1) +
        (1 / 10 : ℝ) ^ 2 *
          ‖q.2 - innerConsensus sampleNonconvexObj 10000 ρY q.1‖ ^ 2) ∂erratum1Law) := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnonneg : 0 ≤ (1 + (1 / 10 : ℝ) ^ 2) *
      Real.sqrt ((∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law) +
        (∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law)) *
      (‖(0 : EuclideanSpace ℝ (Fin 1)) -
          outerConsensus sampleNonconvexObj 1 10000 (erratum1Law.map Prod.fst)
            (erratum1Law.map Prod.snd)‖ +
        ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) q.1‖
            ∂erratum1Law) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (add_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hle : 2 * (1 + (1 / 10 : ℝ) ^ 2) *
      Real.sqrt ((∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law) +
        (∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law)) *
      (‖(0 : EuclideanSpace ℝ (Fin 1)) -
          outerConsensus sampleNonconvexObj 1 10000 (erratum1Law.map Prod.fst)
            (erratum1Law.map Prod.snd)‖ +
        ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) q.1‖
            ∂erratum1Law) ≤
      2 * Real.sqrt 2 * (1 + (1 / 10 : ℝ) ^ 2) *
        Real.sqrt ((∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law) +
          (∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law)) *
        (‖(0 : EuclideanSpace ℝ (Fin 1)) -
            outerConsensus sampleNonconvexObj 1 10000 (erratum1Law.map Prod.fst)
              (erratum1Law.map Prod.snd)‖ +
          ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) q.1‖
              ∂erratum1Law) := by nlinarith
  exact lt_of_le_of_lt (by linarith) erratum1_static_counterexample

private lemma integral_comp_eq_integral_map {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} {g : Ω → α}
    (hg : Measurable g) (hmap : P.map g = μ) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ ω, f (g ω) ∂P = ∫ q, f q ∂μ := by
  rw [← hmap, integral_map hg.aemeasurable (hmap ▸ hf)]

private lemma continuous_varDrift_generic {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {lam sig : ℝ}
    {Z M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (zStar : EuclideanSpace ℝ (Fin d))
    (hZ_m : ∀ t, Measurable (Z t)) (hM_m : ∀ t, Measurable (M t))
    (hZ_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) (hM_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hZ4 : ∀ T, ∃ C, 0 ≤ C ∧ ∀ s ≤ T,
      Integrable (fun ω ↦ ‖Z s ω‖ ^ 4) P ∧ ∫ ω, ‖Z s ω‖ ^ 4 ∂P ≤ C)
    (hM_bdd : ∀ T, ∃ K, 0 ≤ K ∧ ∀ s ≤ T, ∀ ω, ‖M s ω‖ ≤ K) :
    Continuous (fun s ↦ ∫ ω, (-2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω) +
      sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2) ∂P) := by
  have hcF : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -2 * lam * inner ℝ (p.1 - zStar) (p.1 - p.2) + sig ^ 2 * ‖p.1 - p.2‖ ^ 2) :=
    (continuous_const.mul (Continuous.inner (continuous_fst.sub continuous_const)
      (continuous_fst.sub continuous_snd))).add
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨C, hC_nn, hC⟩ := hZ4 (t₀ + 1); obtain ⟨K, hK_nn, hK⟩ := hM_bdd (t₀ + 1)
  have hU : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_one t₀)
  let A : ℝ := (2 * |lam| + sig ^ 2) * (2 * (1 + ‖zStar‖ ^ 2) + 2 * (1 + K ^ 2))
  refine continuousAt_integral_of_fourthMoment (Φ := fun s ω ↦ ‖Z s ω‖) (C := A) (M := C)
    hU (by positivity) hC_nn
    (fun s _ ↦ (hcF.stronglyMeasurable.comp_measurable
      ((hZ_m s).prodMk (hM_m s))).aestronglyMeasurable)
    (by filter_upwards [hZ_c, hM_c] with _ hZω hMω; exact (hcF.comp (hZω.prodMk hMω)).continuousAt)
    (fun s hs ↦ (hC s hs.le).1) (fun s hs ↦ (hC s hs.le).2) fun s hs ω ↦ by
      rw [Real.norm_eq_abs]
      have hsub1 : ‖Z s ω - zStar‖ ^ 2 ≤ 2 * (1 + ‖zStar‖ ^ 2) * (1 + ‖Z s ω‖ ^ 2) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Z s ω) zStar) 2
        nlinarith [sq_nonneg (‖Z s ω‖ - ‖zStar‖), sq_nonneg ‖zStar‖, sq_nonneg ‖Z s ω‖]
      have hsub2 : ‖Z s ω - M s ω‖ ^ 2 ≤ 2 * (1 + K ^ 2) * (1 + ‖Z s ω‖ ^ 2) := by
        have h1 : ‖Z s ω - M s ω‖ ≤ ‖Z s ω‖ + K :=
          (norm_sub_le (Z s ω) (M s ω)).trans (by linarith [hK s hs.le ω])
        have h := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖Z s ω‖ - K), sq_nonneg K, sq_nonneg ‖Z s ω‖]
      have h1 : |-2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω)| ≤
          2 * |lam| * (‖Z s ω - zStar‖ ^ 2 + ‖Z s ω - M s ω‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hi := (abs_real_inner_le_norm (Z s ω - zStar) (Z s ω - M s ω)).trans
          (by nlinarith [sq_nonneg (‖Z s ω - zStar‖ - ‖Z s ω - M s ω‖)] :
            ‖Z s ω - zStar‖ * ‖Z s ω - M s ω‖ ≤ ‖Z s ω - zStar‖ ^ 2 + ‖Z s ω - M s ω‖ ^ 2)
        exact mul_le_mul_of_nonneg_left hi (by positivity)
      have htri : |-2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω) +
          sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2| ≤
          (2 * |lam| + sig ^ 2) * (‖Z s ω - zStar‖ ^ 2 + ‖Z s ω - M s ω‖ ^ 2) := by
        have h2 := abs_add_le (-2 * lam * inner ℝ (Z s ω - zStar) (Z s ω - M s ω))
          (sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2)
        rw [abs_of_nonneg (by positivity : 0 ≤ sig ^ 2 * ‖Z s ω - M s ω‖ ^ 2)] at h2
        nlinarith [sq_nonneg sig, sq_nonneg ‖Z s ω - zStar‖]
      exact htri.trans ((mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2)
        (by positivity)).trans_eq (by dsimp only [A]; ring))

private noncomputable def erratum1Drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (s : ℝ≥0) : ℝ :=
  (∫ ω, (-2 * (1 : ℝ) * inner ℝ (X s ω - 0)
      (X s ω - mfOuterConsensus P sampleNonconvexObj 1 10000 X Y s) +
    (1 / 10 : ℝ) ^ 2 * ‖X s ω - mfOuterConsensus P sampleNonconvexObj 1 10000 X Y s‖ ^ 2) ∂P) +
  (∫ ω, (-2 * (1 : ℝ) * inner ℝ (Y s ω - 0)
      (Y s ω - mfInnerConsensus P sampleNonconvexObj 10000 Y s (X s ω)) +
    (1 / 10 : ℝ) ^ 2 * ‖Y s ω - mfInnerConsensus P sampleNonconvexObj 10000 Y s (X s ω)‖ ^ 2) ∂P)

private noncomputable def erratum1LitRHS {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (s : ℝ≥0) : ℝ :=
  -(2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2) * variance P 0 0 X Y s +
    2 * Real.sqrt 2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt (variance P 0 0 X Y s) *
      (‖(0 : EuclideanSpace ℝ (Fin 1)) - mfOuterConsensus P sampleNonconvexObj 1 10000 X Y s‖ +
        ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          mfInnerConsensus P sampleNonconvexObj 10000 Y s (X s ω)‖ ∂P) +
    (1 / 10 : ℝ) ^ 2 * (‖(0 : EuclideanSpace ℝ (Fin 1)) -
        mfOuterConsensus P sampleNonconvexObj 1 10000 X Y s‖ ^ 2 +
      ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
        mfInnerConsensus P sampleNonconvexObj 10000 Y s (X s ω)‖ ^ 2 ∂P)

private lemma erratum1_gap_zero_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : (Fin 1 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hMF : IsMeanFieldCBO ℱ P B sampleNonconvexObj 1 (1 / 10) 1 10000 X Y)
    (hinit : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = erratum1Law) :
    0 < erratum1Drift P X Y 0 - erratum1LitRHS P X Y 0 := by
  have : IsProbabilityMeasure P := hMF.isIndepBrownian.isProbabilityMeasure
  have hL := isMinMaxLandscape_sampleNonconvexObj
  have hcI := hMF.continuous_mfInnerConsensus hL.continuous_E hL.cLow_le hL.le_cHigh (by norm_num)
  have hXY0 : Measurable (fun ω ↦ (X 0 ω, Y 0 ω)) :=
    (hMF.measurable_X 0).prodMk (hMF.measurable_Y 0)
  have hX0 : P.map (X 0) = erratum1Law.map Prod.fst := by
    rw [← hinit, Measure.map_map measurable_fst hXY0]; rfl
  have hY0 : P.map (Y 0) = erratum1Law.map Prod.snd := by
    rw [← hinit, Measure.map_map measurable_snd hXY0]; rfl
  have hout0 : mfOuterConsensus P sampleNonconvexObj 1 10000 X Y 0 =
      outerConsensus sampleNonconvexObj 1 10000 (erratum1Law.map Prod.fst)
        (erratum1Law.map Prod.snd) := by rw [mfOuterConsensus_apply, hX0, hY0]
  have hin0 (x : EuclideanSpace ℝ (Fin 1)) : mfInnerConsensus P sampleNonconvexObj 10000 Y 0 x =
      innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) x := by
    rw [mfInnerConsensus_apply, hY0]
  have hcI0 : Continuous (fun x ↦
      innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) x) :=
    (hcI.comp (Continuous.prodMk continuous_const continuous_id)).congr hin0
  have hI0 (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ) (hf : Continuous f) :
      ∫ ω, f (X 0 ω, Y 0 ω) ∂P = ∫ q, f q ∂erratum1Law :=
    integral_comp_eq_integral_map hXY0 hinit hf.aestronglyMeasurable
  have i1 : ∫ ω, ‖X 0 ω - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂P =
      ∫ q, ‖q.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law :=
    hI0 _ ((continuous_fst.sub continuous_const).norm.pow 2)
  have i2 : ∫ ω, ‖Y 0 ω - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂P =
      ∫ q, ‖q.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂erratum1Law :=
    hI0 _ ((continuous_snd.sub continuous_const).norm.pow 2)
  have i3 : ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
        innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) (X 0 ω)‖ ∂P =
      ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
        innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) q.1‖ ∂erratum1Law :=
    hI0 _ (continuous_const.sub (hcI0.comp continuous_fst)).norm
  have i4 : ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
        innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) (X 0 ω)‖ ^ 2 ∂P =
      ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
        innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) q.1‖ ^ 2
          ∂erratum1Law :=
    hI0 _ ((continuous_const.sub (hcI0.comp continuous_fst)).norm.pow 2)
  have i5 : ∫ ω, (-2 * (1 : ℝ) * inner ℝ (X 0 ω - 0)
          (X 0 ω - outerConsensus sampleNonconvexObj 1 10000 (erratum1Law.map Prod.fst)
            (erratum1Law.map Prod.snd)) +
        (1 / 10 : ℝ) ^ 2 * ‖X 0 ω - outerConsensus sampleNonconvexObj 1 10000
          (erratum1Law.map Prod.fst) (erratum1Law.map Prod.snd)‖ ^ 2) ∂P =
      ∫ q, (-2 * (1 : ℝ) * inner ℝ (q.1 - 0)
          (q.1 - outerConsensus sampleNonconvexObj 1 10000 (erratum1Law.map Prod.fst)
            (erratum1Law.map Prod.snd)) +
        (1 / 10 : ℝ) ^ 2 * ‖q.1 - outerConsensus sampleNonconvexObj 1 10000
          (erratum1Law.map Prod.fst) (erratum1Law.map Prod.snd)‖ ^ 2) ∂erratum1Law :=
    hI0 _ ((continuous_const.mul (Continuous.inner (continuous_fst.sub continuous_const)
      (continuous_fst.sub continuous_const))).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2)))
  have i6 : ∫ ω, (-2 * (1 : ℝ) * inner ℝ (Y 0 ω - 0)
          (Y 0 ω - innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) (X 0 ω)) +
        (1 / 10 : ℝ) ^ 2 * ‖Y 0 ω - innerConsensus sampleNonconvexObj 10000
          (erratum1Law.map Prod.snd) (X 0 ω)‖ ^ 2) ∂P =
      ∫ q, (-2 * (1 : ℝ) * inner ℝ (q.2 - 0)
          (q.2 - innerConsensus sampleNonconvexObj 10000 (erratum1Law.map Prod.snd) q.1) +
        (1 / 10 : ℝ) ^ 2 * ‖q.2 - innerConsensus sampleNonconvexObj 10000
          (erratum1Law.map Prod.snd) q.1‖ ^ 2) ∂erratum1Law :=
    hI0 _ ((continuous_const.mul (Continuous.inner (continuous_snd.sub continuous_const)
      (continuous_snd.sub (hcI0.comp continuous_fst)))).add
      (continuous_const.mul ((continuous_snd.sub (hcI0.comp continuous_fst)).norm.pow 2)))
  dsimp only [erratum1Drift, erratum1LitRHS]
  simp_rw [hout0, hin0, variance_apply, varianceX_apply, varianceY_apply]
  rw [i1, i2, i3, i4, i5, i6]
  exact sub_pos.mpr erratum1_static_counterexample

/-- Dynamic counterexample to the literal $L^1$ inner-consensus variance differential inequality:
for every `IsMeanFieldCBO` solution `(X, Y)` on `sampleNonconvexObj` starting from `erratum1Law`,
the exact derivative `d/dt V(t)` strictly exceeds the literal $L^1$ bound (even with factor
`2 * √2`) on an open interval `(0, δ)`. -/
theorem erratum1_dynamic_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : (Fin 1 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hMF : IsMeanFieldCBO ℱ P B sampleNonconvexObj 1 (1 / 10) 1 10000 X Y)
    (hinit : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = erratum1Law) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      -(2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2) * variance P 0 0 X Y t.toNNReal +
        2 * Real.sqrt 2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt (variance P 0 0 X Y t.toNNReal) *
          (‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ +
            ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ∂P) +
        (1 / 10 : ℝ) ^ 2 *
          (‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ ^ 2 +
            ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P) <
      deriv (fun r : ℝ ↦ variance P 0 0 X Y r.toNNReal) t := by
  have : IsProbabilityMeasure P := hMF.isIndepBrownian.isProbabilityMeasure
  have hL := isMinMaxLandscape_sampleNonconvexObj
  have hcI := hMF.continuous_mfInnerConsensus hL.continuous_E hL.cLow_le hL.le_cHigh (by norm_num)
  have hcO := hMF.continuous_mfOuterConsensus hL.continuous_E hL.cLow_le hL.le_cHigh
    (by norm_num) (by norm_num)
  have hcErr1 : Continuous (fun s ↦ ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
      mfInnerConsensus P sampleNonconvexObj 10000 Y s (X s ω)‖ ∂P) := by
    rw [continuous_iff_continuousAt]; intro t₀
    obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfInner hL.continuous_E hL.cLow_le hL.le_cHigh
      (by norm_num) (t₀ + 1)
    obtain ⟨M, hM_nn, hM⟩ := hMF.exists_fourthMoment_X (t₀ + 1)
    have hU : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_one t₀)
    exact continuousAt_integral_of_fourthMoment (Φ := fun s ω ↦ ‖X s ω‖) (C := K) (M := M)
      hU hK_nn hM_nn
      (fun s _ ↦ ((continuous_const.sub (hcI.comp (continuous_const.prodMk continuous_id))).norm
        |>.stronglyMeasurable.comp_measurable (hMF.measurable_X s)).aestronglyMeasurable)
      (hMF.ae_continuous_vec_X.mono fun _ hω ↦
        ((continuous_const.sub (hcI.comp (continuous_id.prodMk hω))).norm).continuousAt)
      (fun s hs ↦ (hM s hs.le).1) (fun s hs ↦ (hM s hs.le).2) fun s hs ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), zero_sub, norm_neg]
        exact (hK s hs.le (X s ω)).trans
          (le_mul_of_one_le_right hK_nn (by nlinarith [sq_nonneg ‖X s ω‖]))
  have hcDX := continuous_varDrift_generic (lam := 1) (sig := 1 / 10)
    (Z := X) (M := fun s _ ↦ mfOuterConsensus P sampleNonconvexObj 1 10000 X Y s)
    0 hMF.measurable_X (fun _ ↦ measurable_const) hMF.ae_continuous_vec_X (.of_forall fun _ ↦ hcO)
    hMF.exists_fourthMoment_X fun T ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfOuter hL.continuous_E hL.cLow_le hL.le_cHigh
        (by norm_num) (by norm_num) T
      exact ⟨K, hK_nn, fun s hs _ ↦ hK s hs⟩
  have hcDY := continuous_varDrift_generic (lam := 1) (sig := 1 / 10)
    (Z := Y) (M := fun s ω ↦ mfInnerConsensus P sampleNonconvexObj 10000 Y s (X s ω))
    0 hMF.measurable_Y (fun s ↦
      (hcI.comp (continuous_const.prodMk continuous_id)).measurable.comp (hMF.measurable_X s))
    hMF.ae_continuous_vec_Y (hMF.ae_continuous_vec_X.mono fun _ hω ↦
      hcI.comp (continuous_id.prodMk hω))
    hMF.exists_fourthMoment_Y fun T ↦ by
      obtain ⟨K, hK_nn, hK⟩ := hMF.exists_bound_mfInner hL.continuous_E hL.cLow_le hL.le_cHigh
        (by norm_num) T
      exact ⟨K, hK_nn, fun s hs ω ↦ hK s hs (X s ω)⟩
  have hcont_gap : Continuous (fun r : ℝ ↦
      erratum1Drift P X Y r.toNNReal - erratum1LitRHS P X Y r.toNNReal) := by
    have hcV := hMF.continuous_variance 0 0
    have hcErr2 := hMF.continuous_innerConsensus_err_sq hL.continuous_E hL.cLow_le hL.le_cHigh
      (by norm_num) 0
    have hcD : Continuous (erratum1Drift P X Y) := hcDX.add hcDY
    have hcR : Continuous (erratum1LitRHS P X Y) :=
      ((continuous_const.mul hcV).add
        ((continuous_const.mul (Real.continuous_sqrt.comp hcV)).mul
          ((continuous_const.sub hcO).norm.add hcErr1))).add
        (continuous_const.mul (((continuous_const.sub hcO).norm.pow 2).add hcErr2))
    exact (hcD.sub hcR).comp continuous_real_toNNReal
  have h0_mem : (0 : ℝ) ∈ {r : ℝ | (0 : ℝ) < erratum1Drift P X Y r.toNNReal -
      erratum1LitRHS P X Y r.toNNReal} := by
    change (0 : ℝ) < erratum1Drift P X Y (0 : ℝ).toNNReal -
      erratum1LitRHS P X Y (0 : ℝ).toNNReal
    rw [Real.toNNReal_zero]; exact erratum1_gap_zero_pos hMF hinit
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hcont_gap).mem_nhds h0_mem)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [(hMF.hasDerivAt_variance hL.continuous_E hL.cLow_le hL.le_cHigh
    (by norm_num) (by norm_num) 0 0 ht.1).deriv]
  change erratum1LitRHS P X Y t.toNNReal < erratum1Drift P X Y t.toNNReal
  exact sub_pos.mp (hδ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2))

/-- Dynamic counterexample to the literal $L^1$ variance differential inequality with exact
coefficient `2` in the cross term. -/
theorem erratum1_dynamic_counterexample_literal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : (Fin 1 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hMF : IsMeanFieldCBO ℱ P B sampleNonconvexObj 1 (1 / 10) 1 10000 X Y)
    (hinit : P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = erratum1Law) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      -(2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2) * variance P 0 0 X Y t.toNNReal +
        2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt (variance P 0 0 X Y t.toNNReal) *
          (‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ +
            ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ∂P) +
        (1 / 10 : ℝ) ^ 2 *
          (‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ ^ 2 +
            ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
              mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ^ 2 ∂P) <
      deriv (fun r : ℝ ↦ variance P 0 0 X Y r.toNNReal) t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := erratum1_dynamic_counterexample hMF hinit
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnonneg : 0 ≤ (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt (variance P 0 0 X Y t.toNNReal) *
      (‖(0 : EuclideanSpace ℝ (Fin 1)) -
          mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ +
        ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ∂P) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (add_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hle : 2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt (variance P 0 0 X Y t.toNNReal) *
      (‖(0 : EuclideanSpace ℝ (Fin 1)) -
          mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ +
        ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ∂P) ≤
      2 * Real.sqrt 2 * (1 + (1 / 10 : ℝ) ^ 2) * Real.sqrt (variance P 0 0 X Y t.toNNReal) *
        (‖(0 : EuclideanSpace ℝ (Fin 1)) -
            mfOuterConsensus P sampleNonconvexObj 1 10000 X Y t.toNNReal‖ +
          ∫ ω, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            mfInnerConsensus P sampleNonconvexObj 10000 Y t.toNNReal (X t.toNNReal ω)‖ ∂P) := by
    nlinarith
  exact lt_of_le_of_lt (by linarith) (hδ t ht)

end Erratum1Counterexample

/-! ### Erratum 2 Counterexample (`propositive`) -/

section Erratum2Counterexample

/-- Asymmetric continuous objective on `EuclideanSpace ℝ (Fin 1)` breaking symmetry near `x = 0`
while remaining even in `y` for `|x 0| ≥ 1`. -/
noncomputable def erratum2Obj (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(y 0) ^ 2 / (1 + (y 0) ^ 2) *
      (1 - (1 / 4 : ℝ) * max 0 (1 - |x 0|) * (if 0 ≤ y 0 then y 0 / (1 + y 0) else 0)) +
    |Real.tanh (x 0)|

lemma erratum2Obj_def (x y : EuclideanSpace ℝ (Fin 1)) :
    erratum2Obj x y =
      -(y 0) ^ 2 / (1 + (y 0) ^ 2) *
          (1 - (1 / 4 : ℝ) * max 0 (1 - |x 0|) * (if 0 ≤ y 0 then y 0 / (1 + y 0) else 0)) +
        |Real.tanh (x 0)| := rfl

@[simp, grind =]
lemma erratum2Obj_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    erratum2Obj x y =
      -(y 0) ^ 2 / (1 + (y 0) ^ 2) *
          (1 - (1 / 4 : ℝ) * max 0 (1 - |x 0|) * (if 0 ≤ y 0 then y 0 / (1 + y 0) else 0)) +
        |Real.tanh (x 0)| := rfl

private lemma posFrac_lip (s t : ℝ) :
    |(if 0 ≤ s then s / (1 + s) else 0) - (if 0 ≤ t then t / (1 + t) else 0)| ≤ |s - t| := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · simp only [hs, ht, ↓reduceIte]
    have hdiff : s / (1 + s) - t / (1 + t) = (s - t) / ((1 + s) * (1 + t)) := by
      field_simp [show (1 : ℝ) + s ≠ 0 by linarith, show (1 : ℝ) + t ≠ 0 by linarith]; ring
    rw [hdiff, abs_div, abs_of_pos (by nlinarith : (0 : ℝ) < (1 + s) * (1 + t))]
    exact div_le_self (abs_nonneg (s - t)) (by nlinarith)
  · push Not at ht
    simp only [hs, not_le.mpr ht, ↓reduceIte, sub_zero,
      abs_of_nonneg (div_nonneg hs (by linarith : (0 : ℝ) ≤ 1 + s))]
    exact (div_le_self hs (by linarith)).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  · push Not at hs
    simp only [not_le.mpr hs, ht, ↓reduceIte, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg ht (by linarith : (0 : ℝ) ≤ 1 + t))]
    exact (div_le_self ht (by linarith)).trans (by rw [abs_of_nonpos (by linarith)]; linarith)
  · simp [hs, ht]

/-- `erratum2Obj` satisfies all clauses of `IsMinMaxLandscape` with `(x*, y*) = (0, 0)`,
`yBar ≡ 0`, `L = 2`, `EInf = 3 / 8`, and `eta = 1 / 4`. -/
theorem isMinMaxLandscape_erratum2Obj :
    IsMinMaxLandscape erratum2Obj 0 0 (fun _ ↦ 0)
      (-1) 1 2 (1 / 1000) 1 (3 / 8) (1 / 4) (1 / 2) 1 (1 / 2) (1 / 2) := by
  let g (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    1 - (1 / 4 : ℝ) * max 0 (1 - |x 0|) * (if 0 ≤ y 0 then y 0 / (1 + y 0) else 0)
  have hpos_bnd (t : ℝ) :
      0 ≤ (if 0 ≤ t then t / (1 + t) else 0) ∧ (if 0 ≤ t then t / (1 + t) else 0) ≤ 1 := by
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      exact ⟨div_nonneg ht (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    · simp [ht]
  have hg_bnd (x y : EuclideanSpace ℝ (Fin 1)) : (3 / 4 : ℝ) ≤ g x y ∧ g x y ≤ 1 := by
    have ha0 : 0 ≤ max 0 (1 - |x 0|) := le_max_left _ _
    have ha1 : max 0 (1 - |x 0|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (x 0)])
    obtain ⟨hh0, hh1⟩ := hpos_bnd (y 0); dsimp only [g]; exact ⟨by nlinarith, by nlinarith⟩
  have hg_cont : Continuous (Function.uncurry g) := by
    have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have hy : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hpos : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        if 0 ≤ p.2 0 then p.2 0 / (1 + p.2 0) else 0) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          if 0 ≤ p.2 0 then p.2 0 / (1 + p.2 0) else 0) =
          fun p ↦ max 0 (p.2 0) / (1 + max 0 (p.2 0)) from funext fun p ↦ by
            by_cases ht : 0 ≤ p.2 0
            · simp [ht]
            · push Not at ht; simp [not_le.mpr ht, max_eq_left ht.le]]
      exact (continuous_const.max hy).div (continuous_const.add (continuous_const.max hy))
        fun p ↦ ne_of_gt (by linarith [le_max_left (0 : ℝ) (p.2 0)])
    exact continuous_const.sub
      ((continuous_const.mul (continuous_const.max (continuous_const.sub hx.abs))).mul hpos)
  have hg_lip (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 1)) :
      |g x₁ y₁ - g x₂ y₂| ≤ (1 / 4 : ℝ) * (|x₁ 0 - x₂ 0| + |y₁ 0 - y₂ 0|) := by
    set a₁ := max 0 (1 - |x₁ 0|); set a₂ := max 0 (1 - |x₂ 0|)
    set h₁ := if 0 ≤ y₁ 0 then y₁ 0 / (1 + y₁ 0) else 0
    set h₂ := if 0 ≤ y₂ 0 then y₂ 0 / (1 + y₂ 0) else 0
    have ha₂_abs : |a₂| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg (x₂ 0)])
    obtain ⟨hh₁0, hh₁1⟩ := hpos_bnd (y₁ 0)
    have hh₁_abs : |h₁| ≤ 1 := by rw [abs_of_nonneg hh₁0]; exact hh₁1
    have ha_lip : |a₁ - a₂| ≤ |x₁ 0 - x₂ 0| := by
      have hmax := abs_max_sub_max_le_abs (1 - |x₁ 0|) (1 - |x₂ 0|) 0
      rw [max_comm (1 - |x₁ 0|) 0, max_comm (1 - |x₂ 0|) 0] at hmax
      exact hmax.trans ((by rw [show (1 - |x₁ 0|) - (1 - |x₂ 0|) = -(|x₁ 0| - |x₂ 0|) by ring,
        abs_neg] : |(1 - |x₁ 0|) - (1 - |x₂ 0|)| = |(|x₁ 0| - |x₂ 0|)|).trans_le
        (abs_abs_sub_abs_le_abs_sub _ _))
    rw [show g x₁ y₁ - g x₂ y₂ = -(1 / 4 : ℝ) * ((a₁ - a₂) * h₁ + a₂ * (h₁ - h₂)) by
      dsimp [g, a₁, a₂, h₁, h₂]; ring, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 : |(a₁ - a₂) * h₁| ≤ |x₁ 0 - x₂ 0| := by
      rw [abs_mul]; nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg h₁]
    have h2 : |a₂ * (h₁ - h₂)| ≤ |y₁ 0 - y₂ 0| := by
      rw [abs_mul]; nlinarith [abs_nonneg a₂, abs_nonneg (h₁ - h₂), posFrac_lip (y₁ 0) (y₂ 0)]
    nlinarith [abs_add_le ((a₁ - a₂) * h₁) (a₂ * (h₁ - h₂))]
  have hE (x y : EuclideanSpace ℝ (Fin 1)) :
      erratum2Obj x y = -(y 0) ^ 2 / (1 + (y 0) ^ 2) * g x y + |Real.tanh (x 0)| := rfl
  have hE0 (x : EuclideanSpace ℝ (Fin 1)) : erratum2Obj x 0 = |Real.tanh (x 0)| := by simp
  have hsub (x y : EuclideanSpace ℝ (Fin 1)) :
      erratum2Obj x 0 - erratum2Obj x y = (y 0) ^ 2 / (1 + (y 0) ^ 2) * g x y := by
    rw [hE0, hE]; ring
  have hsub_nn (x y : EuclideanSpace ℝ (Fin 1)) :
      0 ≤ (y 0) ^ 2 / (1 + (y 0) ^ 2) * g x y :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (by linarith [(hg_bnd x y).1])
  exact
  { continuous_E := by
      rw [show Function.uncurry erratum2Obj = fun p ↦ -(p.2 0) ^ 2 / (1 + (p.2 0) ^ 2) *
          Function.uncurry g p + |Real.tanh (p.1 0)| by ext ⟨x, y⟩; exact hE x y]
      have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          p.1 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
      have hy : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          p.2 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
      exact (((hy.pow 2).neg.div (continuous_const.add (hy.pow 2))
        fun p ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.2 0) ^ 2)).mul hg_cont).add
        (continuous_real_tanh.comp hx).abs
    cLow_le := fun x y ↦ by
      rw [hE x y, neg_div]; obtain ⟨hg0, hg1⟩ := hg_bnd x y
      have hf1 : (y 0) ^ 2 / (1 + (y 0) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [div_nonneg (sq_nonneg (y 0)) (by positivity : (0 : ℝ) ≤ 1 + (y 0) ^ 2),
        abs_nonneg (Real.tanh (x 0))]
    le_cHigh := fun x y ↦ by
      rw [hE x y, neg_div]; obtain ⟨hg0, _⟩ := hg_bnd x y
      nlinarith [div_nonneg (sq_nonneg (y 0)) (by positivity : (0 : ℝ) ≤ 1 + (y 0) ^ 2),
        le_of_lt (Real.abs_tanh_lt_one (x 0))]
    L_pos := by norm_num
    lip_E := fun x₁ x₂ y₁ y₂ ↦ by
      rw [hE x₁ y₁, hE x₂ y₂]
      set f₁ := (y₁ 0) ^ 2 / (1 + (y₁ 0) ^ 2); set f₂ := (y₂ 0) ^ 2 / (1 + (y₂ 0) ^ 2)
      have hf₂ : |f₂| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hg₁ : |g x₁ y₁| ≤ 1 := by
        obtain ⟨h0, h1⟩ := hg_bnd x₁ y₁; rw [abs_of_nonneg (by linarith)]; exact h1
      have hfg : |f₁ * g x₁ y₁ - f₂ * g x₂ y₂| ≤
          |y₁ 0 - y₂ 0| + (1 / 4 : ℝ) * (|x₁ 0 - x₂ 0| + |y₁ 0 - y₂ 0|) := by
        rw [show f₁ * g x₁ y₁ - f₂ * g x₂ y₂ = (f₁ - f₂) * g x₁ y₁ + f₂ * (g x₁ y₁ - g x₂ y₂) by
          ring]
        have h1 : |(f₁ - f₂) * g x₁ y₁| ≤ |y₁ 0 - y₂ 0| := by
          rw [abs_mul]; nlinarith [ratSq_lip (y₁ 0) (y₂ 0), abs_nonneg (f₁ - f₂),
            abs_nonneg (g x₁ y₁)]
        have h2 : |f₂ * (g x₁ y₁ - g x₂ y₂)| ≤
            (1 / 4 : ℝ) * (|x₁ 0 - x₂ 0| + |y₁ 0 - y₂ 0|) := by
          rw [abs_mul]; nlinarith [hg_lip x₁ x₂ y₁ y₂, abs_nonneg f₂,
            abs_nonneg (g x₁ y₁ - g x₂ y₂)]
        linarith [abs_add_le ((f₁ - f₂) * g x₁ y₁) (f₂ * (g x₁ y₁ - g x₂ y₂))]
      have htanh : |(|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)| ≤ |x₁ 0 - x₂ 0| :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_tanh_sub_le (x₁ 0) (x₂ 0))
      have hnx : |x₁ 0 - x₂ 0| = ‖x₁ - x₂‖ := by rw [norm_fin1, PiLp.sub_apply]
      have hny : |y₁ 0 - y₂ 0| = ‖y₁ - y₂‖ := by rw [norm_fin1, PiLp.sub_apply]
      rw [hnx] at htanh; rw [hnx, hny] at hfg
      rw [show (-(y₁ 0) ^ 2 / (1 + (y₁ 0) ^ 2) * g x₁ y₁ + |Real.tanh (x₁ 0)|) -
          (-(y₂ 0) ^ 2 / (1 + (y₂ 0) ^ 2) * g x₂ y₂ + |Real.tanh (x₂ 0)|) =
          -(f₁ * g x₁ y₁ - f₂ * g x₂ y₂) + (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|) by
        dsimp [f₁, f₂]; ring]
      have htri := abs_add_le (-(f₁ * g x₁ y₁ - f₂ * g x₂ y₂))
        (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)
      rw [abs_neg] at htri
      have hsum : |-(f₁ * g x₁ y₁ - f₂ * g x₂ y₂) + (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)| ≤
          2 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
        linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
      have hL1 : (2 : ℝ) ≤ 2 * (1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖) := by
        nlinarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg y₁, norm_nonneg y₂]
      exact hsum.trans (mul_le_mul_of_nonneg_right hL1 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    isMax_yBar := fun x y ↦ by linarith [hsub x y, hsub_nn x y]
    yBar_xStar := rfl
    isMin_xStar := fun x ↦ by simp [Real.tanh_zero]
    cBar1_pos := by norm_num
    cBar2_pos := by norm_num
    lip_yBar := fun _ _ ↦ by simp [norm_nonneg]
    norm_yBar_le := fun _ ↦ by norm_num
    EInf_pos := by norm_num
    eta_pos := by norm_num
    nu_pos := by norm_num
    R0_pos := by norm_num
    invCont_y := fun x y hy ↦ by
      rw [← Real.sqrt_eq_rpow, norm_fin1, sub_zero, abs_sub_comm, hsub,
        abs_of_nonneg (hsub_nn x y)]
      have hy_le : |y 0| ≤ 1 := by simpa using hy 0
      have hy_sq : (y 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
      have hf : (y 0) ^ 2 / 2 ≤ (y 0) ^ 2 / (1 + (y 0) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg (y 0)) (by positivity) (by linarith)
      have hsq : ((1 / 4 : ℝ) * |y 0|) ^ 2 ≤ (y 0) ^ 2 / (1 + (y 0) ^ 2) * g x y := by
        nlinarith [(hg_bnd x y).1, sq_abs (y 0), sq_nonneg (y 0)]
      simpa [Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (abs_nonneg (y 0)))]
        using Real.sqrt_le_sqrt hsq
    farField_y := fun x y hy ↦ by
      rw [mem_linfClosedBall_iff] at hy; push Not at hy
      obtain ⟨k, hk⟩ := hy; obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [PiLp.zero_apply, sub_zero] at hk
      have hy_sq : 1 < (y 0) ^ 2 := by nlinarith [sq_abs (y 0), hk]
      have hf : (1 / 2 : ℝ) < (y 0) ^ 2 / (1 + (y 0) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      rw [hsub]; nlinarith [(hg_bnd x y).1]
    unifMod_y := fun q hq ↦ ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x y hy ↦ by
      rw [abs_sub_comm, hsub, abs_of_nonneg (hsub_nn x y)]
      have hy_le : |y 0| ≤ min 1 q := by simpa using hy 0
      have h1 : (y 0) ^ 2 / (1 + (y 0) ^ 2) * g x y ≤ (y 0) ^ 2 :=
        (mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by positivity)) (hg_bnd x y).2).trans
          (div_le_self (sq_nonneg _) (by linarith [sq_nonneg (y 0)]))
      calc (y 0) ^ 2 / (1 + (y 0) ^ 2) * g x y ≤ (y 0) ^ 2 := h1
        _ = |y 0| * |y 0| := by rw [← sq_abs, sq]
        _ ≤ 1 * q := mul_le_mul (hy_le.trans (min_le_left 1 q)) (hy_le.trans (min_le_right 1 q))
            (abs_nonneg _) zero_le_one
        _ = q := one_mul q⟩
    EInfStar_pos := by norm_num
    etaStar_pos := by norm_num
    invCont_x := fun x hx ↦ by
      rw [← Real.sqrt_eq_rpow, hE0, hE0, norm_fin1, sub_zero]
      simp only [PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero, abs_abs]
      have hx_le : |x 0| ≤ 1 := by simpa using hx 0
      have htan := abs_tanh_ge_of_abs_le_one hx_le
      have hsq : ((1 / 2 : ℝ) * |x 0|) ^ 2 ≤ |Real.tanh (x 0)| := by
        nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      simpa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * |x 0|)] using Real.sqrt_le_sqrt hsq
    farField_x := fun x hx ↦ by
      rw [mem_linfClosedBall_iff] at hx; push Not at hx
      obtain ⟨k, hk⟩ := hx; obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [PiLp.zero_apply, sub_zero] at hk
      rw [hE0, hE0]; simp only [PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero]
      have ht1 : (1 / 2 : ℝ) < Real.tanh 1 := by linarith [tanh_one_gt_three_fourths]
      rcases lt_or_gt_of_ne (show x 0 ≠ 0 by intro h0; rw [h0, abs_zero] at hk; linarith) with
        hneg | hpos
      · have h1 := strictMono_real_tanh (by rw [abs_of_neg hneg] at hk; linarith : x 0 < -1)
        rw [Real.tanh_neg] at h1; rw [abs_of_neg (by linarith)]; linarith
      · have h1 := strictMono_real_tanh (by rw [abs_of_pos hpos] at hk; linarith : 1 < x 0)
        rw [abs_of_pos (by linarith)]; linarith
    unifMod_x := fun q hq ↦ ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x hx ↦ by
      rw [hE0, hE0]; simp only [PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero, abs_abs]
      have hx_le : |x 0| ≤ min 1 q := by simpa using hx 0
      have htan : |Real.tanh (x 0)| ≤ |x 0| := by
        simpa [Real.tanh_zero] using abs_tanh_sub_le (x 0) 0
      exact htan.trans (hx_le.trans (min_le_right 1 q))⟩ }

/-- Family of 3-point probability laws `erratum2Law p` placing mass `p` at `(0, 0)` and
`(1 - p) / 2` at `(10 e₁, ±(1 / p) e₁)`. -/
noncomputable def erratum2Law (p : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal p • Measure.dirac (0, 0) +
    ENNReal.ofReal ((1 - p) / 2) • Measure.dirac
      ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1, (1 / p) • PiLp.single 2 (0 : Fin 1) 1) +
    ENNReal.ofReal ((1 - p) / 2) • Measure.dirac
      ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1, (-(1 / p)) • PiLp.single 2 (0 : Fin 1) 1)

lemma erratum2Law_def (p : ℝ) :
    erratum2Law p =
      ENNReal.ofReal p • Measure.dirac (0, 0) +
        ENNReal.ofReal ((1 - p) / 2) • Measure.dirac
          ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1, (1 / p) • PiLp.single 2 (0 : Fin 1) 1) +
        ENNReal.ofReal ((1 - p) / 2) • Measure.dirac
          ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1, (-(1 / p)) • PiLp.single 2 (0 : Fin 1) 1) := rfl

/-- `erratum2Law p` is a probability measure for every `p ∈ (0, 1 / 4)`. -/
theorem isProbabilityMeasure_erratum2Law {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    IsProbabilityMeasure (erratum2Law p) :=
  threeDirac_prob hp.1.le (by linarith [hp.2]) (by linarith [hp.2]) (by ring) _ _ _

/-- Refutation of an `(X₀, Y₀)`-independent exponential decay rate in the positive-mass generator
bound: for every proposed rate `ϑ : ℝ`, there exists `p ∈ (0, 1 / 4)` such that under
`erratum2Law p` the expected consensus error is bounded uniformly by `11`, the mollifier
expectation is strictly positive, and the exact initial mollifier generator expectation is strictly
smaller than `-ϑ` times the mollifier expectation. -/
theorem erratum2_unbounded_decay_rate (ϑ : ℝ) :
    ∃ p ∈ Set.Ioo (0 : ℝ) (1 / 4),
      let ρX := (erratum2Law p).map Prod.fst;
      let ρY := (erratum2Law p).map Prod.snd;
      (‖(0 : EuclideanSpace ℝ (Fin 1)) - outerConsensus erratum2Obj 1 1 ρX ρY‖ +
        ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          innerConsensus erratum2Obj 1 ρY q.1‖ ∂(erratum2Law p) ≤ 11) ∧
      (0 < ∫ q, mollifier 1 0 0 q.1 q.2 ∂(erratum2Law p)) ∧
      (∫ q, (mollifierGen1D 1 1 1 0 (q.1 0) (outerConsensus erratum2Obj 1 1 ρX ρY 0) *
          mollifier1D 1 0 (q.2 0) +
        mollifier1D 1 0 (q.1 0) *
          mollifierGen1D 1 1 1 0 (q.2 0) (innerConsensus erratum2Obj 1 ρY q.1 0))
        ∂(erratum2Law p) <
        -ϑ * ∫ q, mollifier 1 0 0 q.1 q.2 ∂(erratum2Law p)) := by
  let p : ℝ := 1 / (128 * (max 0 ϑ + 5))
  have hmax_ge : (5 : ℝ) ≤ max 0 ϑ + 5 := by linarith [le_max_left (0 : ℝ) ϑ]
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt : p < 1 / 4 := by
    dsimp [p]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨p, ⟨hp_pos, hp_lt⟩, ?_⟩
  dsimp only
  set ρX := (erratum2Law p).map Prod.fst; set ρY := (erratum2Law p).map Prod.snd
  set M : ℝ := 1 / p
  have hM_gt : (4 : ℝ) < M := by dsimp [M]; rw [lt_div_iff₀ hp_pos]; linarith
  have h1p : 0 ≤ (1 - p) / 2 := by linarith
  have hrhoX : ρX = ENNReal.ofReal p • Measure.dirac 0 +
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1) +
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1) := by
    dsimp [ρX]; rw [erratum2Law_def, map_threeDirac measurable_fst]
  have hrhoY : ρY = ENNReal.ofReal p • Measure.dirac 0 +
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (M • PiLp.single 2 (0 : Fin 1) 1) +
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac ((-M) • PiLp.single 2 (0 : Fin 1) 1) := by
    dsimp [ρY, M]; rw [erratum2Law_def, map_threeDirac measurable_snd]
  have hin10 : innerConsensus erratum2Obj 1 ρY ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1) = 0 := by
    rw [innerConsensus_apply]
    have hnum : ∫ y, cboWeight erratum2Obj (-1) ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1) y • y
        ∂ρY = 0 := by
      rw [hrhoY, integral_threeDirac hp_pos.le h1p h1p]
      have hE_even : erratum2Obj ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1)
          ((-M) • PiLp.single 2 (0 : Fin 1) 1) =
          erratum2Obj ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1)
            (M • PiLp.single 2 (0 : Fin 1) 1) := by
        simp only [erratum2Obj_apply, PiLp.smul_apply, single_zero_apply, smul_eq_mul, mul_one]
        rw [max_eq_left (by norm_num : (1 : ℝ) - |(10 : ℝ)| ≤ 0)]; ring
      simp only [cboWeight_apply, smul_zero, zero_add]
      rw [hE_even]; module
    rw [hnum, smul_zero]
  set m₀ : ℝ := innerConsensus erratum2Obj 1 ρY 0 0
  have hm₀_bounds : 1 / (128 * p) ≤ m₀ ∧ m₀ ≤ 1 / p := by
    set wp := cboWeight erratum2Obj (-1) 0 (M • PiLp.single 2 (0 : Fin 1) 1)
    set wm := cboWeight erratum2Obj (-1) 0 ((-M) • PiLp.single 2 (0 : Fin 1) 1)
    have hw0 : cboWeight erratum2Obj (-1) 0 0 = 1 := by
      simp [cboWeight_apply, erratum2Obj_apply, Real.tanh_zero]
    have hm_eq : m₀ = (((1 - p) / 2) * (wp - wm) * M) /
        (p * 1 + ((1 - p) / 2) * wp + ((1 - p) / 2) * wm) := by
      dsimp only [m₀]
      rw [innerConsensus_apply, hrhoY, integral_threeDirac hp_pos.le h1p h1p,
        integral_threeDirac hp_pos.le h1p h1p, hw0]
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, single_zero_apply, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      rw [div_eq_inv_mul]; ring
    have hEp : erratum2Obj 0 (M • PiLp.single 2 (0 : Fin 1) 1) =
        -(M ^ 2 / (1 + M ^ 2)) * (1 - (1 / 4 : ℝ) * (M / (1 + M))) := by
      have hM0 : 0 ≤ M := by linarith
      simp only [erratum2Obj_apply, PiLp.zero_apply, PiLp.smul_apply, single_zero_apply,
        smul_eq_mul, mul_one, abs_zero, sub_zero, max_eq_right zero_le_one, Real.tanh_zero,
        add_zero, hM0, ↓reduceIte]; ring
    have hEm : erratum2Obj 0 ((-M) • PiLp.single 2 (0 : Fin 1) 1) = -(M ^ 2 / (1 + M ^ 2)) := by
      have hMn : ¬ (0 : ℝ) ≤ -M := by linarith
      simp only [erratum2Obj_apply, PiLp.zero_apply, PiLp.smul_apply, single_zero_apply,
        smul_eq_mul, mul_one, abs_zero, sub_zero, max_eq_right zero_le_one, Real.tanh_zero,
        add_zero, hMn, ↓reduceIte]; ring
    have hwp_le : wp ≤ 1 := by
      dsimp only [wp]; rw [cboWeight_apply, neg_neg, one_mul, hEp]
      refine Real.exp_le_one_iff.mpr ?_
      have hfrac : M / (1 + M) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [div_nonneg (sq_nonneg M) (by positivity : (0 : ℝ) ≤ 1 + M ^ 2)]
    have hwm_le : wm ≤ 1 := by
      dsimp only [wm]; rw [cboWeight_apply, neg_neg, one_mul, hEm]
      exact Real.exp_le_one_iff.mpr (by
        linarith [div_nonneg (sq_nonneg M) (by positivity : (0 : ℝ) ≤ 1 + M ^ 2)])
    have hwm_ge : (1 / 3 : ℝ) ≤ wm := by
      dsimp only [wm]; rw [cboWeight_apply, neg_neg, one_mul, hEm]
      have h1 : (-1 : ℝ) ≤ -(M ^ 2 / (1 + M ^ 2)) := by
        linarith [(div_le_one (by positivity : (0 : ℝ) < 1 + M ^ 2)).mpr
          (by linarith : M ^ 2 ≤ 1 + M ^ 2)]
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      exact h2.trans (Real.exp_le_exp.mpr h1)
    have hgap : (1 / 16 : ℝ) ≤ erratum2Obj 0 (M • PiLp.single 2 (0 : Fin 1) 1) -
        erratum2Obj 0 ((-M) • PiLp.single 2 (0 : Fin 1) 1) := by
      rw [hEp, hEm]
      have h1 : (1 / 2 : ℝ) ≤ M ^ 2 / (1 + M ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have h2 : (1 / 2 : ℝ) ≤ M / (1 + M) := by rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hwp_sub : (1 / 48 : ℝ) ≤ wp - wm := by
      have hratio : wp = wm * Real.exp (erratum2Obj 0 (M • PiLp.single 2 (0 : Fin 1) 1) -
          erratum2Obj 0 ((-M) • PiLp.single 2 (0 : Fin 1) 1)) := by
        dsimp only [wp, wm]; rw [cboWeight_apply, cboWeight_apply, ← Real.exp_add]; congr 1; ring
      have hexp := (by linarith : 1 + (1 / 16 : ℝ) ≤
        erratum2Obj 0 (M • PiLp.single 2 (0 : Fin 1) 1) -
        erratum2Obj 0 ((-M) • PiLp.single 2 (0 : Fin 1) 1) + 1).trans (Real.add_one_le_exp _)
      rw [hratio]; nlinarith
    have hwm_pos : 0 < wm := Real.exp_pos _; have hwp_pos : 0 < wp := Real.exp_pos _
    have hden_pos : 0 < p * 1 + ((1 - p) / 2) * wp + ((1 - p) / 2) * wm := by positivity
    have hden_le : p * 1 + ((1 - p) / 2) * wp + ((1 - p) / 2) * wm ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [hm_eq, le_div_iff₀ hden_pos, show 1 / (128 * p) = (1 / 128 : ℝ) * M by dsimp [M]; ring]
      have hcoef : (1 / 128 : ℝ) ≤ ((1 - p) / 2) * (wp - wm) := by nlinarith
      have hmul1 : (1 / 128 : ℝ) * M * (p * 1 + ((1 - p) / 2) * wp + ((1 - p) / 2) * wm) ≤
          (1 / 128 : ℝ) * M := by nlinarith
      nlinarith
    · rw [hm_eq, div_le_iff₀ hden_pos]
      change ((1 - p) / 2) * (wp - wm) * M ≤ M * (p * 1 + ((1 - p) / 2) * wp + ((1 - p) / 2) * wm)
      have hcoef : ((1 - p) / 2) * (wp - wm) ≤
          p * 1 + ((1 - p) / 2) * wp + ((1 - p) / 2) * wm := by nlinarith
      nlinarith
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (by positivity) hm₀_bounds.1
  have hout_le : ‖(0 : EuclideanSpace ℝ (Fin 1)) - outerConsensus erratum2Obj 1 1 ρX ρY‖ ≤ 10 := by
    rw [zero_sub, norm_neg, norm_fin1, outerConsensus_apply, hrhoX,
      integral_threeDirac hp_pos.le h1p h1p, integral_threeDirac hp_pos.le h1p h1p]
    set a := cboWeight erratum2Obj 1 0 (innerConsensus erratum2Obj 1 ρY 0)
    set b := cboWeight erratum2Obj 1 ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1)
      (innerConsensus erratum2Obj 1 ρY ((10 : ℝ) • PiLp.single 2 (0 : Fin 1) 1))
    have ha_pos : 0 < a := cboWeight_pos _ _ _ _; have hb_pos : 0 < b := cboWeight_pos _ _ _ _
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, single_zero_apply, smul_eq_mul,
      mul_zero, zero_add, mul_one]
    have hden_pos : 0 < p * a + ((1 - p) / 2) * b + ((1 - p) / 2) * b := by positivity
    rw [abs_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hden_pos]; nlinarith
  have hinner_L1 : ∫ q, ‖(0 : EuclideanSpace ℝ (Fin 1)) -
      innerConsensus erratum2Obj 1 ρY q.1‖ ∂(erratum2Law p) ≤ 1 := by
    rw [erratum2Law_def, integral_threeDirac hp_pos.le h1p h1p, hin10]
    simp only [zero_sub, norm_neg, norm_zero, smul_eq_mul, mul_zero, add_zero, norm_fin1]
    rw [abs_of_pos hm₀_pos]
    exact (mul_le_mul_of_nonneg_left hm₀_bounds.2 hp_pos.le).trans_eq
      (mul_one_div_cancel hp_pos.ne')
  have hmol_int : ∫ q, mollifier 1 0 0 q.1 q.2 ∂(erratum2Law p) = p := by
    rw [erratum2Law_def, integral_threeDirac hp_pos.le h1p h1p]
    have h10 : mollifier1D 1 0 10 = 0 := mollifier1D_eq_zero_of_ge one_pos (by norm_num)
    simp only [mollifier_apply, Fintype.prod_unique, Fin.default_eq_zero, PiLp.zero_apply,
      PiLp.smul_apply, single_zero_apply, smul_eq_mul, mul_one, mollifier1D_center one_pos, h10,
      zero_mul, mul_zero, add_zero]
  have hgen_int : ∫ q, (mollifierGen1D 1 1 1 0 (q.1 0) (outerConsensus erratum2Obj 1 1 ρX ρY 0) *
        mollifier1D 1 0 (q.2 0) +
      mollifier1D 1 0 (q.1 0) *
        mollifierGen1D 1 1 1 0 (q.2 0) (innerConsensus erratum2Obj 1 ρY q.1 0))
      ∂(erratum2Law p) = p * (-(outerConsensus erratum2Obj 1 1 ρX ρY 0) ^ 2 - m₀ ^ 2) := by
    rw [erratum2Law_def, integral_threeDirac hp_pos.le h1p h1p]
    have h10 : mollifier1D 1 0 10 = 0 := mollifier1D_eq_zero_of_ge one_pos (by norm_num)
    have hd10 : deriv (mollifier1D 1 0) 10 = 0 :=
      deriv_mollifier1D_eq_zero_of_ge one_pos (by norm_num)
    have hdd10 : deriv (deriv (mollifier1D 1 0)) 10 = 0 :=
      deriv_deriv_mollifier1D_eq_zero_of_ge one_pos (by norm_num)
    have hd0 : deriv (mollifier1D 1 0) 0 = 0 := by
      rw [deriv_mollifier1D_eq one_pos (by norm_num)]; ring
    have hdd0 : deriv (deriv (mollifier1D 1 0)) 0 = -2 := by
      rw [deriv_deriv_mollifier1D_eq one_pos (by norm_num), mollifier1D_center one_pos]; norm_num
    simp only [PiLp.zero_apply, PiLp.smul_apply, single_zero_apply, smul_eq_mul, mul_one,
      mollifierGen1D_apply, mollifier1D_center one_pos, h10, hd10, hdd10, hd0, hdd0,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [m₀]; ring
  refine ⟨by linarith, by rw [hmol_int]; exact hp_pos, ?_⟩
  rw [hgen_int, hmol_int]
  have h128p : 1 / (128 * p) = max 0 ϑ + 5 := by
    dsimp [p]; field_simp [show max 0 ϑ + 5 ≠ 0 by linarith]
  have hm₀_sq : ϑ < m₀ ^ 2 := by
    have hge : max 0 ϑ + 5 ≤ m₀ := by linarith [hm₀_bounds.1, h128p]
    nlinarith [le_max_right (0 : ℝ) ϑ]
  nlinarith [sq_nonneg (outerConsensus erratum2Obj 1 1 ρX ρY 0)]

end Erratum2Counterexample

end Papers.arxiv_2407_17373

end
