module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Pareto.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.Decision.RiskMeasure
import TauCeti.Probability.Distributions.Pareto.Quantile

/-!
# Example 3 (Part 1): Shifted Pareto--Bernoulli Portfolio Model

This module formalizes the continuous two-asset Bernoulli-modulated shifted Pareto model from
Section 5, Example 3 of Lars Holden, *Some properties of Euler capital allocation*
(`arXiv:2405.00606v1`):
- the shifted Pareto density `f(y) = (γ / b) * (y / b + 1)^(-γ - 1)` for `y > 0`, its match with
  `ProbabilityTheory.paretoPDFReal b γ (y + b)`, its CDF `1 - (y / b + 1)^(-γ)`, and its mean
  `b / (γ - 1)`;
- the two-asset model `Xᵢ = 0.5 - Iᵢ Yᵢ` with `γ₁ = 5`, `b₁ = 12`, `γ₂ = 1.7`, `b₂ = 2.1`,
  verifying independence, calibration `b = 3 * (γ - 1)`, and equal expected return
  `E[X₁] = E[X₂] = E[u X₁ + (1 - u) X₂] = 0.2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_00606

/-! ### Continuous Shifted Pareto--Bernoulli Model -/

section ContinuousModel

/-- Shifted Pareto density `f(y) = (γ / b) * (y / b + 1)^(-γ - 1)` for `y > 0` in Example 3. -/
noncomputable def ex3ParetoPDF (b γ y : ℝ) : ℝ :=
  if 0 < y then γ / b * (y / b + 1) ^ (-γ - 1) else 0

/-- Definitional equality for `ex3ParetoPDF`. -/
lemma ex3ParetoPDF_def (b γ y : ℝ) :
    ex3ParetoPDF b γ y = if 0 < y then γ / b * (y / b + 1) ^ (-γ - 1) else 0 := by
  unfold ex3ParetoPDF; rfl

/-- Pointwise evaluation of `ex3ParetoPDF` for `0 < y`. -/
@[simp] lemma ex3ParetoPDF_of_pos {b γ y : ℝ} (hy : 0 < y) :
    ex3ParetoPDF b γ y = γ / b * (y / b + 1) ^ (-γ - 1) := by
  rw [ex3ParetoPDF_def, ite_eq_left hy]

/-- Pointwise evaluation of `ex3ParetoPDF` for `y ≤ 0`. -/
@[simp] lemma ex3ParetoPDF_of_nonpos {b γ y : ℝ} (hy : y ≤ 0) :
    ex3ParetoPDF b γ y = 0 := by
  rw [ex3ParetoPDF_def, ite_eq_right (not_lt.mpr hy)]

/-- The shifted Pareto density on `(0, ∞)` matches Mathlib's `paretoPDFReal b γ (y + b)`. -/
theorem ex3ParetoPDF_eq_paretoPDFReal_add {b γ y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    ex3ParetoPDF b γ y = ProbabilityTheory.paretoPDFReal b γ (y + b) := by
  rw [ex3ParetoPDF_of_pos hy, ProbabilityTheory.paretoPDFReal, ite_eq_left (by linarith)]
  have hyb_eq : y / b + 1 = (y + b) / b := by field_simp
  have hyb_pos : 0 < y + b := by linarith
  rw [hyb_eq, Real.div_rpow (le_of_lt hyb_pos) (le_of_lt hb)]
  have hexp : b ^ (-γ - 1) = (b ^ γ)⁻¹ * b⁻¹ := by
    have hsplit : (-γ - 1 : ℝ) = -γ + -1 := by ring
    rw [hsplit, Real.rpow_add hb, Real.rpow_neg (le_of_lt hb), Real.rpow_neg_one]
  rw [hexp]
  have hbγ_ne : b ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb γ)
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hneg : -(γ + 1) = -γ - 1 := by ring
  rw [hneg]
  field_simp

/-- Shifted Pareto distribution obtained by translating `paretoMeasure b γ` by `-b`. -/
noncomputable def ex3ParetoMeasure (b γ : ℝ) : Measure ℝ :=
  (ProbabilityTheory.paretoMeasure b γ).map (fun w ↦ w - b)

/-- Definitional equality for `ex3ParetoMeasure`. -/
lemma ex3ParetoMeasure_def (b γ : ℝ) :
    ex3ParetoMeasure b γ = (ProbabilityTheory.paretoMeasure b γ).map (fun w ↦ w - b) := by
  unfold ex3ParetoMeasure; rfl

/-- `ex3ParetoMeasure b γ` is a probability measure for `0 < b` and `0 < γ`. -/
theorem isProbabilityMeasure_ex3ParetoMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IsProbabilityMeasure (ex3ParetoMeasure b γ) := by
  rw [ex3ParetoMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Expected value of the shifted Pareto variable `Y ~ ex3ParetoMeasure b γ` is `b / (γ - 1)` for
`0 < b` and `1 < γ`. -/
theorem integral_id_ex3ParetoMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 1 < γ) :
    (∫ y, y ∂ex3ParetoMeasure b γ) = b / (γ - 1) := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb (by linarith)
  have hint_id : Integrable (fun w : ℝ ↦ w) (ProbabilityTheory.paretoMeasure b γ) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff hb (by linarith)).mpr hγ
  rw [ex3ParetoMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_sub hint_id (integrable_const b), integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_id_paretoMeasure hb hγ]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  field_simp
  ring

/-- Bernoulli indicator measure on `Bool` assigning probability `0.1` to `true` and `0.9` to
`false`. -/
noncomputable def ex3BernoulliMeasure : Measure Bool :=
  (9 / 10 : ℝ≥0∞) • Measure.dirac false + (1 / 10 : ℝ≥0∞) • Measure.dirac true

/-- Definitional equality for `ex3BernoulliMeasure`. -/
lemma ex3BernoulliMeasure_def :
    ex3BernoulliMeasure =
      (9 / 10 : ℝ≥0∞) • Measure.dirac false + (1 / 10 : ℝ≥0∞) • Measure.dirac true := by
  unfold ex3BernoulliMeasure; rfl

/-- `ex3BernoulliMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_ex3BernoulliMeasure :
    IsProbabilityMeasure ex3BernoulliMeasure where
  measure_univ := by
    rw [ex3BernoulliMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma integral_ex3Bernoulli (f : Bool → ℝ) :
    (∫ a, f a ∂ex3BernoulliMeasure) = (9 / 10) * f false + (1 / 10) * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have htrue : ex3BernoulliMeasure.real {true} = 1 / 10 := by
    rw [measureReal_def, ex3BernoulliMeasure_def]
    simp
  have hfalse : ex3BernoulliMeasure.real {false} = 9 / 10 := by
    rw [measureReal_def, ex3BernoulliMeasure_def]
    simp
  rw [htrue, hfalse]
  simp [smul_eq_mul, add_comm]

/-- Single-asset product measure on `Bool × ℝ` pairing the `0.1`-Bernoulli indicator with
`paretoMeasure b γ`. -/
noncomputable def ex3AssetMeasure (b γ : ℝ) : Measure (Bool × ℝ) :=
  ex3BernoulliMeasure.prod (ProbabilityTheory.paretoMeasure b γ)

/-- Definitional equality for `ex3AssetMeasure`. -/
lemma ex3AssetMeasure_def (b γ : ℝ) :
    ex3AssetMeasure b γ = ex3BernoulliMeasure.prod (ProbabilityTheory.paretoMeasure b γ) := by
  unfold ex3AssetMeasure; rfl

/-- Sample space `(Bool × ℝ) × (Bool × ℝ)` for the two independent assets in Example 3. -/
abbrev Ex3Omega := (Bool × ℝ) × (Bool × ℝ)

/-- Joint probability measure in Example 3 with `(b₁, γ₁) = (12, 5)` and
`(b₂, γ₂) = (21/10, 17/10)`. -/
noncomputable def ex3Measure : Measure Ex3Omega :=
  (ex3AssetMeasure 12 5).prod (ex3AssetMeasure (21 / 10) (17 / 10))

/-- Definitional equality for `ex3Measure`. -/
lemma ex3Measure_def :
    ex3Measure = (ex3AssetMeasure 12 5).prod (ex3AssetMeasure (21 / 10) (17 / 10)) := by
  unfold ex3Measure; rfl

/-- `ex3AssetMeasure 12 5` is a probability measure. -/
scoped instance isProbabilityMeasure_ex3Asset1 : IsProbabilityMeasure (ex3AssetMeasure 12 5) := by
  rw [ex3AssetMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 12 5) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  infer_instance

/-- `ex3AssetMeasure (21 / 10) (17 / 10)` is a probability measure. -/
scoped instance isProbabilityMeasure_ex3Asset2 :
    IsProbabilityMeasure (ex3AssetMeasure (21 / 10) (17 / 10)) := by
  rw [ex3AssetMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  infer_instance

/-- `ex3Measure` is a probability measure. -/
scoped instance isProbabilityMeasure_ex3Measure : IsProbabilityMeasure ex3Measure := by
  rw [ex3Measure_def]
  infer_instance

private noncomputable def ex3Payoff (b : ℝ) (p : Bool × ℝ) : ℝ :=
  if p.1 then 1 / 2 - (p.2 - b) else 1 / 2

private lemma measurable_ex3Payoff (b : ℝ) : Measurable (ex3Payoff b) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurable_const.sub (measurable_snd.sub measurable_const)) measurable_const

private lemma integrable_ex3Payoff {b γ : ℝ} (hb : 0 < b) (hγ : 1 < γ) :
    Integrable (ex3Payoff b) (ex3AssetMeasure b γ) := by
  rw [ex3AssetMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb (by linarith)
  have hint_id : Integrable id (ProbabilityTheory.paretoMeasure b γ) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff hb (by linarith)).mpr hγ
  have hdom : Integrable (fun p : Bool × ℝ ↦ |p.2| + (|b| + 1))
      (ex3BernoulliMeasure.prod (ProbabilityTheory.paretoMeasure b γ)) := by
    have h2 : Integrable (fun w : ℝ ↦ |w| + (|b| + 1)) (ProbabilityTheory.paretoMeasure b γ) :=
      hint_id.norm.add (integrable_const _)
    exact h2.comp_snd ex3BernoulliMeasure
  refine hdom.mono' (measurable_ex3Payoff b).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  simp only [ex3Payoff, Real.norm_eq_abs]
  split_ifs
  · have htri : |1 / 2 - (p.2 - b)| ≤ 1 / 2 + |p.2| + |b| := by
      calc |1 / 2 - (p.2 - b)| = |1 / 2 + (-p.2 + b)| := by ring_nf
        _ ≤ |1 / 2| + |-p.2 + b| := abs_add_le _ _
        _ ≤ |1 / 2| + (|-p.2| + |b|) := by gcongr; exact abs_add_le _ _
        _ = 1 / 2 + |p.2| + |b| := by
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          ring
    linarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hp2 : 0 ≤ |p.2| := abs_nonneg _
    have hb0 : 0 ≤ |b| := abs_nonneg _
    linarith

private lemma integral_ex3Payoff {b γ : ℝ} (hb : 0 < b) (hγ : 1 < γ) :
    (∫ p, ex3Payoff b p ∂ex3AssetMeasure b γ) = 1 / 2 - (1 / 10) * (b / (γ - 1)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb (by linarith)
  have hint := integrable_ex3Payoff hb hγ
  rw [ex3AssetMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ a : Bool,
      (∫ w, ex3Payoff b (a, w) ∂ProbabilityTheory.paretoMeasure b γ) =
        if a then 1 / 2 - b / (γ - 1) else 1 / 2 := by
    intro a
    cases a
    · simp [ex3Payoff, integral_const]
    · simp only [ex3Payoff, ↓reduceIte]
      have hint_id : Integrable (fun w : ℝ ↦ w) (ProbabilityTheory.paretoMeasure b γ) :=
        (TauCeti.Probability.integrable_id_paretoMeasure_iff hb (by linarith)).mpr hγ
      have hint_wb : Integrable (fun w : ℝ ↦ w - b) (ProbabilityTheory.paretoMeasure b γ) :=
        hint_id.sub (integrable_const b)
      have hwb_int :
          (∫ w, (w - b) ∂ProbabilityTheory.paretoMeasure b γ) = b / (γ - 1) := by
        rw [integral_sub hint_id (integrable_const b), integral_const, probReal_univ, one_smul,
          TauCeti.Probability.integral_id_paretoMeasure hb hγ]
        have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
        field_simp
        ring
      rw [integral_sub (integrable_const _) hint_wb, integral_const, probReal_univ, one_smul,
        hwb_int]
  simp_rw [hinner]
  rw [integral_ex3Bernoulli]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- First asset cash flow `X₁ = 0.5 - I₁ Y₁` in Example 3 (`γ₁ = 5`, `b₁ = 12`). -/
noncomputable def ex3X1 (ω : Ex3Omega) : ℝ := ex3Payoff 12 ω.1

/-- Definitional equality for `ex3X1`. -/
lemma ex3X1_def : ex3X1 = fun ω : Ex3Omega ↦ if ω.1.1 then 1 / 2 - (ω.1.2 - 12) else 1 / 2 := by
  unfold ex3X1 ex3Payoff; rfl

/-- Pointwise evaluation of `ex3X1`. -/
@[simp] lemma ex3X1_apply (ω : Ex3Omega) :
    ex3X1 ω = if ω.1.1 then 1 / 2 - (ω.1.2 - 12) else 1 / 2 := by
  unfold ex3X1 ex3Payoff; rfl

/-- Second asset cash flow `X₂ = 0.5 - I₂ Y₂` in Example 3 (`γ₂ = 1.7`, `b₂ = 2.1`). -/
noncomputable def ex3X2 (ω : Ex3Omega) : ℝ := ex3Payoff (21 / 10) ω.2

/-- Definitional equality for `ex3X2`. -/
lemma ex3X2_def :
    ex3X2 = fun ω : Ex3Omega ↦ if ω.2.1 then 1 / 2 - (ω.2.2 - 21 / 10) else 1 / 2 := by
  unfold ex3X2 ex3Payoff; rfl

/-- Pointwise evaluation of `ex3X2`. -/
@[simp] lemma ex3X2_apply (ω : Ex3Omega) :
    ex3X2 ω = if ω.2.1 then 1 / 2 - (ω.2.2 - 21 / 10) else 1 / 2 := by
  unfold ex3X2 ex3Payoff; rfl

/-- `ex3X1` and `ex3X2` are independent under `ex3Measure`. -/
theorem ex3_indep : ProbabilityTheory.IndepFun ex3X1 ex3X2 ex3Measure := by
  rw [ex3Measure_def]
  exact ProbabilityTheory.indepFun_prod
    (measurable_ex3Payoff 12) (measurable_ex3Payoff (21 / 10))

/-- `ex3X1` is integrable under `ex3Measure`. -/
theorem ex3_integrable_X1 : Integrable ex3X1 ex3Measure := by
  rw [ex3Measure_def]
  exact (integrable_ex3Payoff (b := 12) (γ := 5) (by norm_num) (by norm_num)).comp_fst
    (ex3AssetMeasure (21 / 10) (17 / 10))

/-- `ex3X2` is integrable under `ex3Measure`. -/
theorem ex3_integrable_X2 : Integrable ex3X2 ex3Measure := by
  rw [ex3Measure_def]
  exact (integrable_ex3Payoff (b := 21 / 10) (γ := 17 / 10) (by norm_num) (by norm_num)).comp_snd
    (ex3AssetMeasure 12 5)

/-- Expected return of `ex3X1` equals `0.2 = 1/5` in Example 3. -/
theorem ex3_integral_X1 : (∫ ω, ex3X1 ω ∂ex3Measure) = 1 / 5 := by
  have hint := ex3_integrable_X1
  rw [ex3Measure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp only [ex3X1, integral_const, probReal_univ, one_smul,
    integral_ex3Payoff (b := 12) (γ := 5) (by norm_num) (by norm_num)]
  norm_num

/-- Expected return of `ex3X2` equals `0.2 = 1/5` in Example 3. -/
theorem ex3_integral_X2 : (∫ ω, ex3X2 ω ∂ex3Measure) = 1 / 5 := by
  have hint := ex3_integrable_X2
  rw [ex3Measure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp only [ex3X2, integral_const, probReal_univ, one_smul,
    integral_ex3Payoff (b := 21 / 10) (γ := 17 / 10) (by norm_num) (by norm_num)]
  norm_num

/-- Every convex combination `u • X₁ + (1 - u) • X₂` in Example 3 has expected return
`0.2 = 1/5`. -/
theorem ex3_integral_convex_comb (u : ℝ) :
    (∫ ω, (u • ex3X1 + (1 - u) • ex3X2) ω ∂ex3Measure) = 1 / 5 := by
  rw [Pi.add_def, integral_add (ex3_integrable_X1.smul u) (ex3_integrable_X2.smul (1 - u))]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, ex3_integral_X1, ex3_integral_X2]
  ring

/-- Calibration identity in Example 3: for `0 < b` and `1 < γ`, requiring expected return
`E[0.5 - I Y] = 0.2` uniquely determines the Pareto scale `b = 3 * (γ - 1)` (yielding `b₁ = 12`
for `γ₁ = 5` and `b₂ = 2.1` for `γ₂ = 1.7`). -/
theorem ex3_b_eq_of_integral_eq {b γ : ℝ} (hb : 0 < b) (hγ : 1 < γ)
    (hint :
      (∫ p : Bool × ℝ, (if p.1 then 1 / 2 - (p.2 - b) else 1 / 2) ∂ex3AssetMeasure b γ) = 1 / 5) :
    b = 3 * (γ - 1) := by
  change (∫ p, ex3Payoff b p ∂ex3AssetMeasure b γ) = 1 / 5 at hint
  rw [integral_ex3Payoff hb hγ] at hint
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  field_simp at hint
  linarith

/-- Cumulative distribution function of the shifted Pareto distribution `ex3ParetoMeasure b γ`
for `y ≥ 0`: `F(y) = 1 - (y / b + 1)^(-γ)`. -/
theorem ex3ParetoMeasure_cdf_nonneg {b γ y : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hy : 0 ≤ y) :
    cdf (ex3ParetoMeasure b γ) y = 1 - (y / b + 1) ^ (-γ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  have : IsProbabilityMeasure (ex3ParetoMeasure b γ) :=
    isProbabilityMeasure_ex3ParetoMeasure hb hγ
  rw [cdf_eq_real, ex3ParetoMeasure_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : ((fun w : ℝ ↦ w - b) ⁻¹' Set.Iic y) = Set.Iic (y + b) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hpre, ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq hb hγ (y + b), ite_eq_right (not_lt.mpr (by linarith))]
  have hdiv : b / (y + b) = (y / b + 1)⁻¹ := by
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hyb_ne : y + b ≠ 0 := by linarith
    field_simp
  rw [hdiv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

end ContinuousModel

/-! ### Closed-Form Single-Asset VaR and ES Formulas for Example 3 -/

section VaRAndES

/-- Single-asset Bernoulli-modulated shifted Pareto cash flow `0.5 - I (Y - b)` on `Bool × ℝ`. -/
noncomputable def ex3SinglePayoff (b : ℝ) (p : Bool × ℝ) : ℝ :=
  if p.1 then 1 / 2 - (p.2 - b) else 1 / 2

/-- Definitional equality for `ex3SinglePayoff`. -/
lemma ex3SinglePayoff_def (b : ℝ) :
    ex3SinglePayoff b = fun p : Bool × ℝ ↦ if p.1 then 1 / 2 - (p.2 - b) else 1 / 2 := by
  unfold ex3SinglePayoff; rfl

/-- Pointwise evaluation of `ex3SinglePayoff`. -/
@[simp] lemma ex3SinglePayoff_apply (b : ℝ) (p : Bool × ℝ) :
    ex3SinglePayoff b p = if p.1 then 1 / 2 - (p.2 - b) else 1 / 2 := by
  unfold ex3SinglePayoff; rfl

private lemma measurable_ex3SinglePayoff (b : ℝ) : Measurable (ex3SinglePayoff b) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurable_const.sub (measurable_snd.sub measurable_const)) measurable_const

private lemma isProbabilityMeasure_ex3AssetMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IsProbabilityMeasure (ex3AssetMeasure b γ) := by
  rw [ex3AssetMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  infer_instance

private lemma ex3AssetMeasure_real_set {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {s : Set (Bool × ℝ)} (hs : MeasurableSet s) :
    (ex3AssetMeasure b γ).real s =
      (9 / 10 : ℝ) * (ProbabilityTheory.paretoMeasure b γ).real {w | (false, w) ∈ s} +
        (1 / 10 : ℝ) * (ProbabilityTheory.paretoMeasure b γ).real {w | (true, w) ∈ s} := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  rw [measureReal_def, ex3AssetMeasure_def, Measure.prod_apply hs, ex3BernoulliMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have htop1 : (9 / 10 : ℝ≥0∞) • (ProbabilityTheory.paretoMeasure b γ) (Prod.mk false ⁻¹' s) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _)
  have htop2 : (1 / 10 : ℝ≥0∞) • (ProbabilityTheory.paretoMeasure b γ) (Prod.mk true ⁻¹' s) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _)
  rw [ENNReal.toReal_add htop1 htop2]
  simp only [smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
  have h9 : (9 / 10 : ℝ≥0∞).toReal = 9 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ≥0∞).toReal = 1 / 10 := by norm_num
  rw [h9, h1]
  rfl

private lemma ex3Asset_cdf_neg_eq {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (z : ℝ) :
    cdf ((ex3AssetMeasure b γ).map (-ex3SinglePayoff b)) z =
      if z < -1 / 2 then 0 else 1 - (1 / 10 : ℝ) * (b / (z + b + 1 / 2)) ^ γ := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  have : IsProbabilityMeasure (ex3AssetMeasure b γ) :=
    isProbabilityMeasure_ex3AssetMeasure hb hγ
  rw [Measure.cdf_map (ex3AssetMeasure b γ) (-ex3SinglePayoff b)
    (measurable_ex3SinglePayoff b).neg.aemeasurable z]
  have hs : MeasurableSet {p : Bool × ℝ | (-ex3SinglePayoff b) p ≤ z} :=
    measurableSet_Iic.preimage (measurable_ex3SinglePayoff b).neg
  change (ex3AssetMeasure b γ).real {p : Bool × ℝ | (-ex3SinglePayoff b) p ≤ z} = _
  rw [ex3AssetMeasure_real_set hb hγ hs]
  have hfalse : {w : ℝ | (false, w) ∈ {p : Bool × ℝ | (-ex3SinglePayoff b) p ≤ z}} =
      {w : ℝ | -(1 / 2 : ℝ) ≤ z} := by
    ext w
    simp [ex3SinglePayoff_apply]
  have htrue : {w : ℝ | (true, w) ∈ {p : Bool × ℝ | (-ex3SinglePayoff b) p ≤ z}} =
      Set.Iic (z + b + 1 / 2) := by
    ext w
    simp only [mem_ofPred_eq, Pi.neg_apply, ex3SinglePayoff_apply, ↓reduceIte, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hfalse, htrue, ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq hb hγ (z + b + 1 / 2)]
  by_cases hz : z < -1 / 2
  · have hlt : z + b + 1 / 2 < b := by linarith
    have hempty : {w : ℝ | -(1 / 2 : ℝ) ≤ z} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      linarith
    rw [ite_eq_left hz, ite_eq_left hlt, hempty]
    simp
  · push Not at hz
    have hge : ¬ (z + b + 1 / 2 < b) := by linarith
    have huniv : {w : ℝ | -(1 / 2 : ℝ) ≤ z} = Set.univ := by
      ext w
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      linarith
    rw [ite_eq_right (not_lt.mpr hz), ite_eq_right hge, huniv, probReal_univ]
    ring

/-- Closed-form Value-at-Risk of `ex3SinglePayoff b` under `ex3AssetMeasure b γ` for
`α ∈ [9/10, 1)`. -/
theorem ex3Asset_var_eq {b γ α : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hα : α ∈ Set.Ico (9 / 10 : ℝ) 1) :
    cashFlowVaR (ex3AssetMeasure b γ) α (ex3SinglePayoff b) =
      b * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) - b - 1 / 2 := by
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply, Measure.quantile_def]
  set q := b * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) - b - 1 / 2
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hratio_ge : 1 ≤ (1 / 10 : ℝ) / (1 - α) := by
    rw [le_div_iff₀ h1α]
    linarith [hα.1]
  have hpow_ge : 1 ≤ ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) :=
    Real.one_le_rpow hratio_ge (by positivity)
  have hq_ge : -1 / 2 ≤ q := by
    have hbq : b ≤ b * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) :=
      le_mul_of_one_le_right hb.le hpow_ge
    dsimp [q]
    linarith
  have hset : {z : ℝ | α ≤ cdf ((ex3AssetMeasure b γ).map (-ex3SinglePayoff b)) z} = Set.Ici q := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, ex3Asset_cdf_neg_eq hb hγ z]
    by_cases hz : z < -1 / 2
    · rw [ite_eq_left hz]
      exact iff_of_false (by linarith [hα.1]) (by linarith)
    · push Not at hz
      rw [ite_eq_right (not_lt.mpr hz)]
      set t := z + b + 1 / 2
      have ht_pos : 0 < t := by dsimp [t]; linarith
      have hbt_pos : 0 < b / t := div_pos hb ht_pos
      have hr_pos : 0 < (1 - α) / (1 / 10 : ℝ) := by positivity
      have hstep1 : α ≤ 1 - (1 / 10 : ℝ) * (b / t) ^ γ ↔
          (b / t) ^ γ ≤ (1 - α) / (1 / 10 : ℝ) := by
        constructor <;> intro h <;> linarith
      have hstep2 : (b / t) ^ γ ≤ (1 - α) / (1 / 10 : ℝ) ↔
          b / t ≤ ((1 - α) / (1 / 10 : ℝ)) ^ (1 / γ) := by
        constructor
        · intro h
          have h' := Real.rpow_le_rpow (Real.rpow_nonneg hbt_pos.le γ) h (by positivity : 0 ≤ 1 / γ)
          rwa [← Real.rpow_mul hbt_pos.le, mul_one_div_cancel hγ.ne', Real.rpow_one] at h'
        · intro h
          have h' := Real.rpow_le_rpow hbt_pos.le h hγ.le
          rwa [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h'
      have hrpow_pos : 0 < ((1 - α) / (1 / 10 : ℝ)) ^ (1 / γ) := Real.rpow_pos_of_pos hr_pos _
      have hstep3 : b / t ≤ ((1 - α) / (1 / 10 : ℝ)) ^ (1 / γ) ↔
          b * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) ≤ t := by
        have hinv : (((1 - α) / (1 / 10 : ℝ)) ^ (1 / γ))⁻¹ =
            ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) := by
          rw [← Real.inv_rpow hr_pos.le, inv_div]
        rw [div_le_iff₀ ht_pos, ← div_le_iff₀' hrpow_pos, div_eq_mul_inv, hinv]
      have hstep4 : b * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) ≤ t ↔ q ≤ z := by
        dsimp [q, t]
        constructor <;> intro h <;> linarith
      exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  rw [hset, csInf_Ici]

/-- Closed-form Expected Shortfall of `ex3SinglePayoff b` under `ex3AssetMeasure b γ` for `1 < γ`
and `α ∈ [9/10, 1)`. -/
theorem ex3Asset_es_eq {b γ α : ℝ} (hb : 0 < b) (hγ : 1 < γ)
    (hα : α ∈ Set.Ico (9 / 10 : ℝ) 1) :
    cashFlowES (ex3AssetMeasure b γ) α (ex3SinglePayoff b) =
      b * (γ / (γ - 1)) * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) - b - 1 / 2 := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [cashFlowES_apply, rvExpectedShortfall_apply, expectedShortfall_apply]
  have hcongr : Set.EqOn (fun u ↦ ((ex3AssetMeasure b γ).map (-ex3SinglePayoff b)).quantile u)
      (fun u ↦ b * (1 / 10 : ℝ) ^ (1 / γ) * (1 - u) ^ (-1 / γ) - (b + 1 / 2)) (Ioo α 1) := by
    intro u hu
    dsimp only
    have hu_ico : u ∈ Set.Ico (9 / 10 : ℝ) 1 := ⟨hα.1.trans hu.1.le, hu.2⟩
    have hvar := ex3Asset_var_eq hb hγ_pos hu_ico
    rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply] at hvar
    rw [hvar]
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr h1u.le),
      Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le]
    have hneg : -(1 / γ) = -1 / γ := by ring
    rw [hneg]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα.2.le]
  have hexp : (-1 : ℝ) < -1 / γ := by
    rw [neg_div, neg_lt_neg_iff]
    exact div_lt_one hγ_pos |>.mpr hγ
  have hint_rpow : IntervalIntegrable (fun u ↦ (1 - u) ^ (-1 / γ)) volume α 1 := by
    have h0 :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - α) hexp).comp_sub_left 1
    simp only [sub_zero, sub_sub_cancel] at h0
    exact h0.symm
  have hint_mul : IntervalIntegrable (fun u ↦ b * (1 / 10 : ℝ) ^ (1 / γ) * (1 - u) ^ (-1 / γ))
      volume α 1 :=
    hint_rpow.const_mul _
  rw [intervalIntegral.integral_sub hint_mul intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (-1 / γ)) 1, sub_self,
    _root_.integral_rpow (Or.inl hexp)]
  have hexp_pos : 0 < -1 / γ + 1 := by linarith
  rw [Real.zero_rpow hexp_pos.ne', sub_zero, smul_eq_mul]
  have h_inv_mul : (1 - α)⁻¹ * (1 - α) ^ (-1 / γ + 1) = (1 - α) ^ (-1 / γ) := by
    rw [← Real.rpow_neg_one (1 - α), ← Real.rpow_add h1α]
    ring_nf
  have h_rpow_comb : (1 / 10 : ℝ) ^ (1 / γ) * (1 - α) ^ (-1 / γ) =
      ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) := by
    have hneg : (-1 / γ : ℝ) = -(1 / γ) := by ring
    rw [hneg, Real.rpow_neg h1α.le, ← Real.inv_rpow h1α.le,
      ← Real.mul_rpow (by norm_num) (inv_nonneg.mpr h1α.le), ← div_eq_mul_inv (1 / 10 : ℝ)]
  have hexp_inv : (-1 / γ + 1)⁻¹ = γ / (γ - 1) := by
    have h1 : -1 / γ + 1 = (γ - 1) / γ := by
      have hγ_ne : γ ≠ 0 := hγ_pos.ne'
      field_simp
      ring
    rw [h1, inv_div]
  calc (1 - α)⁻¹ * (b * (1 / 10 : ℝ) ^ (1 / γ) * ((1 - α) ^ (-1 / γ + 1) / (-1 / γ + 1)) -
        (1 - α) * (b + 1 / 2))
      = b * ((1 / 10 : ℝ) ^ (1 / γ) * ((1 - α)⁻¹ * (1 - α) ^ (-1 / γ + 1))) *
          (-1 / γ + 1)⁻¹ - (1 - α)⁻¹ * (1 - α) * (b + 1 / 2) := by ring
    _ = b * ((1 / 10 : ℝ) ^ (1 / γ) * (1 - α) ^ (-1 / γ)) * (γ / (γ - 1)) -
          1 * (b + 1 / 2) := by rw [h_inv_mul, hexp_inv, inv_mul_cancel₀ h1α.ne']
    _ = b * (γ / (γ - 1)) * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / γ) - b - 1 / 2 := by
        rw [h_rpow_comb]; ring

private lemma ex3Measure_map_neg_X1 :
    ex3Measure.map (-ex3X1) = (ex3AssetMeasure 12 5).map (-ex3SinglePayoff 12) := by
  have hcomp : -ex3X1 = (-ex3SinglePayoff 12) ∘ Prod.fst := by
    ext ω
    simp [ex3X1, ex3Payoff, ex3SinglePayoff]
  rw [hcomp, ← Measure.map_map (measurable_ex3SinglePayoff 12).neg measurable_fst,
    ex3Measure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma ex3Measure_map_neg_X2 :
    ex3Measure.map (-ex3X2) =
      (ex3AssetMeasure (21 / 10) (17 / 10)).map (-ex3SinglePayoff (21 / 10)) := by
  have hcomp : -ex3X2 = (-ex3SinglePayoff (21 / 10)) ∘ Prod.snd := by
    ext ω
    simp [ex3X2, ex3Payoff, ex3SinglePayoff]
  rw [hcomp, ← Measure.map_map (measurable_ex3SinglePayoff (21 / 10)).neg measurable_snd,
    ex3Measure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Closed-form Value-at-Risk of `ex3X1` under `ex3Measure` for `α ∈ [9/10, 1)`. -/
theorem ex3_var_X1 {α : ℝ} (hα : α ∈ Set.Ico (9 / 10 : ℝ) 1) :
    cashFlowVaR ex3Measure α ex3X1 = 12 * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / 5 : ℝ) - 25 / 2 := by
  have h := ex3Asset_var_eq (b := 12) (γ := 5) (by norm_num) (by norm_num) hα
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply] at h ⊢
  rw [ex3Measure_map_neg_X1, h]
  norm_num; ring

/-- Closed-form Value-at-Risk of `ex3X2` under `ex3Measure` for `α ∈ [9/10, 1)`. -/
theorem ex3_var_X2 {α : ℝ} (hα : α ∈ Set.Ico (9 / 10 : ℝ) 1) :
    cashFlowVaR ex3Measure α ex3X2 =
      (21 / 10) * ((1 / 10 : ℝ) / (1 - α)) ^ (10 / 17 : ℝ) - 26 / 10 := by
  have h := ex3Asset_var_eq (b := 21 / 10) (γ := 17 / 10) (by norm_num) (by norm_num) hα
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply] at h ⊢
  rw [ex3Measure_map_neg_X2, h]
  norm_num; ring

/-- Closed-form Expected Shortfall of `ex3X1` under `ex3Measure` for `α ∈ [9/10, 1)`. -/
theorem ex3_es_X1 {α : ℝ} (hα : α ∈ Set.Ico (9 / 10 : ℝ) 1) :
    cashFlowES ex3Measure α ex3X1 = 15 * ((1 / 10 : ℝ) / (1 - α)) ^ (1 / 5 : ℝ) - 25 / 2 := by
  have h := ex3Asset_es_eq (b := 12) (γ := 5) (by norm_num) (by norm_num) hα
  rw [cashFlowES_apply, rvExpectedShortfall_apply, expectedShortfall_apply] at h ⊢
  rw [ex3Measure_map_neg_X1, h]
  norm_num; ring

/-- Closed-form Expected Shortfall of `ex3X2` under `ex3Measure` for `α ∈ [9/10, 1)`. -/
theorem ex3_es_X2 {α : ℝ} (hα : α ∈ Set.Ico (9 / 10 : ℝ) 1) :
    cashFlowES ex3Measure α ex3X2 =
      (51 / 10) * ((1 / 10 : ℝ) / (1 - α)) ^ (10 / 17 : ℝ) - 26 / 10 := by
  have h := ex3Asset_es_eq (b := 21 / 10) (γ := 17 / 10) (by norm_num) (by norm_num) hα
  rw [cashFlowES_apply, rvExpectedShortfall_apply, expectedShortfall_apply] at h ⊢
  rw [ex3Measure_map_neg_X2, h]
  norm_num; ring

private lemma rpow_one_div_five_gt : (31 / 20 : ℝ) < (10 : ℝ) ^ (1 / 5 : ℝ) := by
  have h : (31 / 20 : ℝ) ^ (5 : ℝ) < 10 := by norm_num
  have hr := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 5)
  rwa [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at hr

private lemma rpow_one_div_five_lt : (10 : ℝ) ^ (1 / 5 : ℝ) < 8 / 5 := by
  have h : (10 : ℝ) < (8 / 5 : ℝ) ^ (5 : ℝ) := by norm_num
  have hr := Real.rpow_lt_rpow (by norm_num) h (by norm_num : (0 : ℝ) < 1 / 5)
  rwa [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at hr

private lemma rpow_ten_div_seventeen_lt : (10 : ℝ) ^ (10 / 17 : ℝ) < 4 := by
  have h : (10 : ℝ) ^ (10 : ℝ) < (4 : ℝ) ^ (17 : ℝ) := by norm_num
  have hr := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 17)
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    show (10 : ℝ) * (1 / 17) = 10 / 17 by norm_num,
    show (17 : ℝ) * (1 / 17) = 1 by norm_num, Real.rpow_one] at hr
  exact hr

private lemma rpow_ten_div_seventeen_gt : (7 / 2 : ℝ) < (10 : ℝ) ^ (10 / 17 : ℝ) := by
  have h : (7 / 2 : ℝ) ^ (17 : ℝ) < (10 : ℝ) ^ (10 : ℝ) := by norm_num
  have hr := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 17)
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    show (17 : ℝ) * (1 / 17) = 1 by norm_num,
    show (10 : ℝ) * (1 / 17) = 10 / 17 by norm_num, Real.rpow_one] at hr
  exact hr

/-- At confidence level `α = 0.99`, the lighter-tailed asset `ex3X1` has strictly larger VaR than
the heavier-tailed asset `ex3X2`: `VaR_{0.99}(X₂) < 5.8 < 6.1 < VaR_{0.99}(X₁)`. -/
theorem ex3_var_X2_lt_X1 :
    cashFlowVaR ex3Measure (99 / 100) ex3X2 < cashFlowVaR ex3Measure (99 / 100) ex3X1 := by
  have hα : (99 / 100 : ℝ) ∈ Set.Ico (9 / 10 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [ex3_var_X1 hα, ex3_var_X2 hα]
  have h10 : (1 / 10 : ℝ) / (1 - 99 / 100) = 10 := by norm_num
  rw [h10]
  have h1 := rpow_one_div_five_gt
  have h2 := rpow_ten_div_seventeen_lt
  linarith

/-- At confidence level `α = 0.99`, the heavier-tailed asset `ex3X2` has strictly larger Expected
Shortfall than `ex3X1`: `ES_{0.99}(X₁) < 11.5 < 15.25 < ES_{0.99}(X₂)`. -/
theorem ex3_es_X1_lt_X2 :
    cashFlowES ex3Measure (99 / 100) ex3X1 < cashFlowES ex3Measure (99 / 100) ex3X2 := by
  have hα : (99 / 100 : ℝ) ∈ Set.Ico (9 / 10 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [ex3_es_X1 hα, ex3_es_X2 hα]
  have h10 : (1 / 10 : ℝ) / (1 - 99 / 100) = 10 := by norm_num
  rw [h10]
  have h1 := rpow_one_div_five_lt
  have h2 := rpow_ten_div_seventeen_gt
  linarith

end VaRAndES

end Papers.arxiv_2405_00606
