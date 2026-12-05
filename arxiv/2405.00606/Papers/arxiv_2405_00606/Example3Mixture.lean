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

public import Papers.arxiv_2405_00606.Example3Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Example 3 (Part 2): Continuous Bernoulli--Pareto Mixture Survival & CDF

This module develops the continuous shifted Pareto--Bernoulli mixture survival analysis for
`X = u X₁ + (1 - u) X₂` (`u ∈ (0, 1)`) in Section 5, Example 3 of Lars Holden, *Some properties
of Euler capital allocation* (`arXiv:2405.00606v1`), directly on `(ex3Measure, ex3X1, ex3X2)` from
`Example3Model`:

- shifted Pareto tail survival `ex3ParetoSurv`, density `ex3ParetoDensity`, conditional tail first
  moment `ex3ParetoTailMom`, and convolution tail survival `ex3ConvSurv`;
- exact decomposition `ex3Measure_real_set`, mixture survival `ex3MixtureSurv`, no-atom property
  `ex3_mixture_no_atom` for every `t > 0`, cumulative distribution identities (`ex3_mixture_cdf_eq`,
  `ex3_mixture_cdf_le_of_nonpos`), and strict antitonicity `ex3MixtureSurv_strictAnti_t`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00606

open scoped Papers.arxiv_2405_00606

/-! ### Shifted Pareto Tail Integrals and Convolution Formula -/

section ParetoCalculus

/-- Shifted Pareto tail survival function `P(Y > y) = (y / b + 1)^(-γ)` for `y ≥ 0`. -/
noncomputable def ex3ParetoSurv (b γ y : ℝ) : ℝ :=
  (y / b + 1) ^ (-γ)

/-- Definitional equality for `ex3ParetoSurv`. -/
lemma ex3ParetoSurv_def (b γ y : ℝ) :
    ex3ParetoSurv b γ y = (y / b + 1) ^ (-γ) := by
  unfold ex3ParetoSurv; rfl

/-- Pointwise evaluation of `ex3ParetoSurv`. -/
@[simp] lemma ex3ParetoSurv_apply (b γ y : ℝ) :
    ex3ParetoSurv b γ y = (y / b + 1) ^ (-γ) := by
  unfold ex3ParetoSurv; rfl

/-- Shifted Pareto density formula `(γ / b) * (y / b + 1)^(-γ - 1)` on `[0, ∞)`. -/
noncomputable def ex3ParetoDensity (b γ y : ℝ) : ℝ :=
  (γ / b) * (y / b + 1) ^ (-γ - 1)

/-- Definitional equality for `ex3ParetoDensity`. -/
lemma ex3ParetoDensity_def (b γ y : ℝ) :
    ex3ParetoDensity b γ y = (γ / b) * (y / b + 1) ^ (-γ - 1) := by
  unfold ex3ParetoDensity; rfl

/-- Pointwise evaluation of `ex3ParetoDensity`. -/
@[simp] lemma ex3ParetoDensity_apply (b γ y : ℝ) :
    ex3ParetoDensity b γ y = (γ / b) * (y / b + 1) ^ (-γ - 1) := by
  unfold ex3ParetoDensity; rfl

/-- Shifted Pareto conditional tail first moment `E[Y 1_{Y > c}]` for `c ≥ 0` and `γ > 1`. -/
noncomputable def ex3ParetoTailMom (b γ c : ℝ) : ℝ :=
  (b / (γ - 1) + γ / (γ - 1) * c) * (c / b + 1) ^ (-γ)

/-- Definitional equality for `ex3ParetoTailMom`. -/
lemma ex3ParetoTailMom_def (b γ c : ℝ) :
    ex3ParetoTailMom b γ c = (b / (γ - 1) + γ / (γ - 1) * c) * (c / b + 1) ^ (-γ) := by
  unfold ex3ParetoTailMom; rfl

/-- Pointwise evaluation of `ex3ParetoTailMom`. -/
@[simp] lemma ex3ParetoTailMom_apply (b γ c : ℝ) :
    ex3ParetoTailMom b γ c = (b / (γ - 1) + γ / (γ - 1) * c) * (c / b + 1) ^ (-γ) := by
  unfold ex3ParetoTailMom; rfl

/-- Positivity of `ex3ParetoSurv b γ y` for `b > 0` and `y ≥ 0`. -/
lemma ex3ParetoSurv_pos {b γ y : ℝ} (_hb : 0 < b) (_hy : 0 ≤ y) :
    0 < ex3ParetoSurv b γ y :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Upper bound `ex3ParetoSurv b γ y ≤ 1` for `b > 0`, `γ ≥ 0`, `y ≥ 0`. -/
lemma ex3ParetoSurv_le_one {b γ y : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ) (hy : 0 ≤ y) :
    ex3ParetoSurv b γ y ≤ 1 := by
  rw [ex3ParetoSurv, Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [div_nonneg hy hb.le]) hγ)

/-- Antitonicity of `ex3ParetoSurv b γ` on `[0, ∞)` for `b > 0`, `γ > 0`. -/
lemma ex3ParetoSurv_antitone {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hle : y₁ ≤ y₂) :
    ex3ParetoSurv b γ y₂ ≤ ex3ParetoSurv b γ y₁ := by
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ hle
  rw [ex3ParetoSurv, ex3ParetoSurv, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have hp1 : 0 < y₁ / b + 1 := by positivity
  have h12 : y₁ / b + 1 ≤ y₂ / b + 1 := by gcongr
  exact inv_anti₀ (Real.rpow_pos_of_pos hp1 γ) (Real.rpow_le_rpow hp1.le h12 hγ.le)

/-- Strict antitonicity of `ex3ParetoSurv b γ` on `[0, ∞)` for `b > 0`, `γ > 0`. -/
lemma ex3ParetoSurv_strictAnti {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hlt : y₁ < y₂) :
    ex3ParetoSurv b γ y₂ < ex3ParetoSurv b γ y₁ := by
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ hlt.le
  rw [ex3ParetoSurv, ex3ParetoSurv, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have hp1 : 0 < y₁ / b + 1 := by positivity
  have h12 : y₁ / b + 1 < y₂ / b + 1 := by gcongr
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hp1 γ) (Real.rpow_lt_rpow hp1.le h12 hγ)

/-- Positivity of `ex3ParetoDensity b γ y` for `b, γ > 0` and `y ≥ 0`. -/
lemma ex3ParetoDensity_pos {b γ y : ℝ} (hb : 0 < b) (hγ : 0 < γ) (_hy : 0 ≤ y) :
    0 < ex3ParetoDensity b γ y :=
  mul_pos (div_pos hγ hb) (Real.rpow_pos_of_pos (by positivity) _)

/-- Upper bound `ex3ParetoDensity b γ y ≤ γ / b` for `b, γ > 0` and `y ≥ 0`. -/
lemma ex3ParetoDensity_le {b γ y : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hy : 0 ≤ y) :
    ex3ParetoDensity b γ y ≤ γ / b := by
  refine (mul_le_mul_of_nonneg_left ?_ (div_pos hγ hb).le).trans_eq (mul_one _)
  rw [show (-γ - 1 : ℝ) = -(γ + 1) by ring, Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀
    (Real.one_le_rpow (by linarith [div_nonneg hy hb.le]) (by linarith))

/-- Antitonicity of `ex3ParetoDensity b γ` on `[0, ∞)` for `b, γ > 0`. -/
lemma ex3ParetoDensity_antitone {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hle : y₁ ≤ y₂) :
    ex3ParetoDensity b γ y₂ ≤ ex3ParetoDensity b γ y₁ := by
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ hle
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hγ hb).le
  have hpos : 0 < y₁ / b + 1 := by positivity
  have h12 : y₁ / b + 1 ≤ y₂ / b + 1 := by gcongr
  rw [show (-γ - 1 : ℝ) = -(γ + 1) by ring, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow hpos.le h12 (by linarith))

/-- Uniform moment-density bound `y * ex3ParetoDensity b γ y ≤ γ / 4` for `y ≥ 0` and `γ ≥ 1`. -/
lemma mul_ex3ParetoDensity_le {b γ y : ℝ} (hb : 0 < b) (hγ : 1 ≤ γ) (hy : 0 ≤ y) :
    y * ex3ParetoDensity b γ y ≤ γ / 4 := by
  set x : ℝ := y / b
  have hx0 : 0 ≤ x := div_nonneg hy hb.le
  have hx4 : 4 * x ≤ (x + 1) ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have h1x : 0 < x + 1 := by linarith
  have hdiv : x / (x + 1) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1x) (by norm_num)]
    linarith
  have hpow : (x + 1) ^ (-(γ - 1)) ≤ 1 := by
    rw [Real.rpow_neg h1x.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by linarith))
  have hmul : y * ex3ParetoDensity b γ y = γ * (x / (x + 1) ^ 2) * (x + 1) ^ (-(γ - 1)) := by
    rw [ex3ParetoDensity]
    have hpow_split : (x + 1) ^ (-γ - 1) = (x + 1) ^ (-2 : ℝ) * (x + 1) ^ (-(γ - 1)) := by
      rw [← Real.rpow_add h1x]; congr 1; ring
    have h2 : (x + 1) ^ (-2 : ℝ) = ((x + 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1x.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hxb : y = b * x := by simp only [x]; field_simp
    rw [show y / b + 1 = x + 1 from rfl, hpow_split, h2]
    nth_rw 1 [hxb]
    field_simp [hb.ne']
  rw [hmul]
  have hnonneg : 0 ≤ γ * (x / (x + 1) ^ 2) := by positivity
  calc γ * (x / (x + 1) ^ 2) * (x + 1) ^ (-(γ - 1))
      ≤ γ * (x / (x + 1) ^ 2) * 1 := mul_le_mul_of_nonneg_left hpow hnonneg
    _ ≤ γ * (1 / 4) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = γ / 4 := by ring

/-- Derivative of the shifted Pareto survival function `ex3ParetoSurv b γ` on `(-b, ∞)`. -/
lemma hasDerivAt_ex3ParetoSurv {b γ y : ℝ} (hb : 0 < b) (hy : -b < y) :
    HasDerivAt (ex3ParetoSurv b γ) (-ex3ParetoDensity b γ y) y := by
  have hpos : 0 < y / b + 1 := by
    have h1 : 0 < (y + b) / b := div_pos (by linarith) hb
    rwa [add_div, div_self hb.ne'] at h1
  have hlin : HasDerivAt (fun x : ℝ ↦ x / b + 1) (1 / b) y := by
    simpa using ((hasDerivAt_id y).div_const b).add_const (1 : ℝ)
  have hrpow := HasDerivAt.comp y
    (Real.hasDerivAt_rpow_const (x := y / b + 1) (p := -γ) (Or.inl hpos.ne')) hlin
  change HasDerivAt (fun x ↦ (x / b + 1) ^ (-γ)) (-ex3ParetoDensity b γ y) y
  refine hrpow.congr_deriv ?_
  rw [ex3ParetoDensity]
  ring

/-- `ProbabilityTheory.paretoMeasure b γ` is atomless (zero singleton mass). -/
lemma paretoMeasure_singleton_zero (b γ x : ℝ) :
    ProbabilityTheory.paretoMeasure b γ {x} = 0 := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero {x} _ (by simp)

private lemma paretoMeasure_Ioi_sub {b γ c : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hc : 0 ≤ c) :
    (ProbabilityTheory.paretoMeasure b γ).real {w | c < w - b} = ex3ParetoSurv b γ c := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  have hset : {w : ℝ | c < w - b} = (Set.Iic (c + b))ᶜ := by
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Iic, not_le]
    constructor <;> intro h <;> linarith
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq hb hγ (c + b), ite_eq_right (not_lt.mpr (by linarith))]
  have hdiv : b / (c + b) = (c / b + 1)⁻¹ := by
    have hb_ne : b ≠ 0 := hb.ne'
    have hcb_ne : c + b ≠ 0 := by linarith
    field_simp
  rw [hdiv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ex3ParetoSurv]
  ring

private lemma paretoMeasure_eq_one_of_nonpos {b γ c : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hc : c ≤ 0) :
    (ProbabilityTheory.paretoMeasure b γ).real {w | c < w - b} = 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b γ) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb hγ
  by_cases hc0 : c < 0
  · have hae : {w : ℝ | c < w - b} =ᵐ[ProbabilityTheory.paretoMeasure b γ] Set.univ := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici b γ] with w hw
      simp only [mem_univ, iff_true]
      linarith
    rw [measureReal_congr hae, probReal_univ]
  · have hce : c = 0 := le_antisymm hc (not_lt.mp hc0)
    subst hce
    have hb0 : (ProbabilityTheory.paretoMeasure b γ) {b} = 0 :=
      paretoMeasure_singleton_zero b γ b
    have hne : ∀ᵐ w ∂ProbabilityTheory.paretoMeasure b γ, w ≠ b := by
      change ProbabilityTheory.paretoMeasure b γ {w | ¬ (w ≠ b)} = 0
      simpa using hb0
    have hae : {w : ℝ | (0 : ℝ) < w - b} =ᵐ[ProbabilityTheory.paretoMeasure b γ] Set.univ := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici b γ, hne] with w hw hwb
      simp only [mem_univ, iff_true]
      exact sub_pos.mpr (lt_of_le_of_ne hw hwb.symm)
    rw [measureReal_congr hae, probReal_univ]

private lemma integrable_paretoMeasure_shift_iff {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {φ : ℝ → ℝ} :
    Integrable (fun w ↦ φ (w - b)) (ProbabilityTheory.paretoMeasure b γ) ↔
      IntegrableOn (fun y ↦ ex3ParetoDensity b γ y * φ y) (Ioi 0) volume := by
  rw [TauCeti.Probability.integrable_paretoMeasure_iff hb.le hγ.le]
  simp only [smul_eq_mul]
  have hcomp : Integrable (fun w ↦ paretoPDFReal b γ w * φ (w - b)) volume ↔
      Integrable (fun y ↦ paretoPDFReal b γ (y + b) * φ y) volume := by
    have hmeas_b : MeasurePreserving (fun y : ℝ ↦ y + b) volume volume :=
      measurePreserving_add_right volume b
    have h := (hmeas_b.integrable_comp_emb (Homeomorph.addRight b).measurableEmbedding
      (g := fun w ↦ paretoPDFReal b γ w * φ (w - b))).symm
    simpa [Function.comp_def, add_sub_cancel_right] using h
  rw [hcomp, ← integrable_indicator_iff measurableSet_Ioi]
  have h0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff, show {a : ℝ | ¬ a ≠ 0} = {0} by ext; simp]
    exact Real.volume_singleton
  have hae : (fun y ↦ paretoPDFReal b γ (y + b) * φ y) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun y ↦ ex3ParetoDensity b γ y * φ y) := by
    refine h0.mono fun y hy ↦ ?_
    dsimp only
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le),
        ProbabilityTheory.paretoPDFReal, ite_eq_right (not_le.mpr (by linarith)), zero_mul]
    · rw [Set.indicator_of_mem hgt, ← ex3ParetoPDF_eq_paretoPDFReal_add hb hgt,
        ex3ParetoPDF_of_pos hgt, ex3ParetoDensity]
  exact integrable_congr hae

private lemma integral_paretoMeasure_shift {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (φ : ℝ → ℝ) :
    (∫ w, φ (w - b) ∂ProbabilityTheory.paretoMeasure b γ) =
      ∫ y in Ioi (0 : ℝ), ex3ParetoDensity b γ y * φ y := by
  rw [TauCeti.Probability.integral_paretoMeasure_eq hb.le hγ.le]
  simp only [smul_eq_mul]
  rw [← integral_add_right_eq_self (fun w ↦ paretoPDFReal b γ w * φ (w - b)) b,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff, show {a : ℝ | ¬ a ≠ 0} = {0} by ext; simp]
    exact Real.volume_singleton
  refine h0.mono fun y hy ↦ ?_
  dsimp only
  rw [add_sub_cancel_right]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le),
      ProbabilityTheory.paretoPDFReal, ite_eq_right (not_le.mpr (by linarith)), zero_mul]
  · rw [Set.indicator_of_mem hgt, ← ex3ParetoPDF_eq_paretoPDFReal_add hb hgt,
      ex3ParetoPDF_of_pos hgt, ex3ParetoDensity]

private lemma hasDerivAt_neg_paretoTailMom {b γ y : ℝ} (hb : 0 < b) (hγ : 1 < γ)
    (hy : -b < y) :
    HasDerivAt (fun x ↦ -ex3ParetoTailMom b γ x) (y * ex3ParetoDensity b γ y) y := by
  have hpos : 0 < y / b + 1 := by
    have h1 : 0 < (y + b) / b := div_pos (by linarith) hb
    rwa [add_div, div_self hb.ne'] at h1
  have hlin : HasDerivAt (fun x : ℝ ↦ x / b + 1) (1 / b) y := by
    simpa using ((hasDerivAt_id y).div_const b).add_const (1 : ℝ)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (x / b + 1) ^ (-γ))
      ((-γ) * (y / b + 1) ^ (-γ - 1) * (1 / b)) y := by
    have h := HasDerivAt.comp y
      (Real.hasDerivAt_rpow_const (x := y / b + 1) (p := -γ) (Or.inl hpos.ne')) hlin
    simpa [Function.comp_def] using h
  have hcoef : HasDerivAt (fun x ↦ -(b / (γ - 1) + γ / (γ - 1) * x)) (-(γ / (γ - 1))) y := by
    have h1 := ((hasDerivAt_id y).const_mul (γ / (γ - 1))).const_add (b / (γ - 1))
    exact h1.neg.congr_deriv (by ring)
  have hprod : HasDerivAt (fun x ↦ -(b / (γ - 1) + γ / (γ - 1) * x) * (x / b + 1) ^ (-γ))
      ((-(γ / (γ - 1))) * (y / b + 1) ^ (-γ) +
        (-(b / (γ - 1) + γ / (γ - 1) * y)) * ((-γ) * (y / b + 1) ^ (-γ - 1) * (1 / b))) y :=
    hcoef.mul hrpow
  have hfun : (fun x ↦ -(b / (γ - 1) + γ / (γ - 1) * x) * (x / b + 1) ^ (-γ)) =
      fun x ↦ -ex3ParetoTailMom b γ x := by
    ext x; simp only [ex3ParetoTailMom]; ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hpow_eq : (y / b + 1) ^ (-γ) = (y / b + 1) * (y / b + 1) ^ (-γ - 1) := by
    rw [← Real.rpow_one_add' hpos.le (by linarith)]
    ring_nf
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  rw [ex3ParetoDensity, hpow_eq]
  field_simp
  ring

private lemma tendsto_paretoTailMom_atTop {b γ : ℝ} (hb : 0 < b) (hγ : 1 < γ) :
    Tendsto (fun y ↦ -ex3ParetoTailMom b γ y) atTop (𝓝 (0 : ℝ)) := by
  have hpos : Tendsto (fun y ↦ ex3ParetoTailMom b γ y) atTop (𝓝 (0 : ℝ)) := by
    have hlim : Tendsto (fun y : ℝ ↦ (2 * γ / (γ - 1) * b ^ γ) * y ^ (-(γ - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).const_mul (2 * γ / (γ - 1) * b ^ γ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      rw [ex3ParetoTailMom]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    · filter_upwards [eventually_ge_atTop b] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hb hy
      have h1 : b / (γ - 1) + γ / (γ - 1) * y ≤ 2 * γ / (γ - 1) * y := by
        have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ
        have hby : b ≤ γ * y := le_trans hy (le_mul_of_one_le_left hy_pos.le hγ.le)
        have hle : b / (γ - 1) ≤ γ / (γ - 1) * y := by
          rw [div_le_iff₀ hγ1_pos]
          calc b ≤ γ * y := hby
            _ = γ / (γ - 1) * y * (γ - 1) := by field_simp
        rw [show 2 * γ / (γ - 1) * y = γ / (γ - 1) * y + γ / (γ - 1) * y by ring]
        linarith
      have h2 : (y / b + 1) ^ (-γ) ≤ (y / b) ^ (-γ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hy_pos hb) γ)
          (Real.rpow_le_rpow (div_nonneg hy_pos.le hb.le) (by linarith) (by linarith))
      have h3 : (y / b) ^ (-γ) = b ^ γ * y ^ (-γ) := by
        rw [Real.div_rpow hy_pos.le hb.le, Real.rpow_neg hy_pos.le,
          Real.rpow_neg hb.le, inv_div_inv, div_eq_mul_inv, mul_comm]
      have h4 : y * y ^ (-γ) = y ^ (-(γ - 1)) := by
        nth_rw 1 [← Real.rpow_one y]
        rw [← Real.rpow_add hy_pos]
        congr 1; ring
      rw [ex3ParetoTailMom]
      calc (b / (γ - 1) + γ / (γ - 1) * y) * (y / b + 1) ^ (-γ)
          ≤ (2 * γ / (γ - 1) * y) * (y / b) ^ (-γ) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = (2 * γ / (γ - 1) * b ^ γ) * (y * y ^ (-γ)) := by rw [h3]; ring
        _ = (2 * γ / (γ - 1) * b ^ γ) * y ^ (-(γ - 1)) := by rw [h4]
  simpa using hpos.neg

/-- Closed-form conditional tail first moment `∫_{c < w - b} (w - b) d(paretoMeasure b γ)` for
`b > 0`, `γ > 1`, and `c ≥ 0`. -/
lemma integral_paretoMeasure_tail_moment {b γ c : ℝ} (hb : 0 < b) (hγ : 1 < γ)
    (hc : 0 ≤ c) :
    (∫ w in {w | c < w - b}, (w - b) ∂ProbabilityTheory.paretoMeasure b γ) =
      ex3ParetoTailMom b γ c := by
  have hγ_pos : 0 < γ := by linarith
  have hmeas_set : MeasurableSet {w : ℝ | c < w - b} :=
    measurableSet_lt measurable_const (measurable_id.sub_const b)
  rw [← integral_indicator hmeas_set]
  let φ : ℝ → ℝ := fun y ↦ if c < y then y else 0
  have hcongr : (fun w ↦ {w : ℝ | c < w - b}.indicator (fun w ↦ w - b) w) =
      fun w ↦ φ (w - b) := by
    ext w
    rw [Set.indicator_apply]
    simp [φ]
  rw [hcongr, integral_paretoMeasure_shift hb hγ_pos]
  have hIoi_eq : (∫ y in Ioi (0 : ℝ), ex3ParetoDensity b γ y * φ y) =
      ∫ y in Ioi c, y * ex3ParetoDensity b γ y := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hy0 : 0 < y
    · by_cases hyc : c < y
      · simp [hy0, hyc, φ, mul_comm]
      · simp [hy0, hyc, φ]
    · have hnotc : ¬ c < y := fun h ↦ hy0 (lt_of_le_of_lt hc h)
      simp [hy0, hnotc]
  rw [hIoi_eq]
  have hderiv : ∀ y ∈ Ici c,
      HasDerivAt (fun x ↦ -ex3ParetoTailMom b γ x) (y * ex3ParetoDensity b γ y) y :=
    fun y hy ↦ hasDerivAt_neg_paretoTailMom hb hγ (by linarith [mem_Ici.mp hy])
  have hint : IntegrableOn (fun y ↦ y * ex3ParetoDensity b γ y) (Ioi c) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv c self_mem_Ici).continuousAt.continuousWithinAt
      (fun y hy ↦ hderiv y hy.out.le)
      (fun y hy ↦ mul_nonneg (by linarith [hy.out])
        (ex3ParetoDensity_pos hb hγ_pos (by linarith [hy.out])).le)
      (tendsto_paretoTailMom_atTop hb hγ)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint
    (tendsto_paretoTailMom_atTop hb hγ)
  simpa using hftc

/-- Exact convolution tail survival `P(a Y₁ + bw Y₂ > 1)` for independent shifted Pareto
variables `Y₁, Y₂` with parameters `(b₁, γ₁)` and `(b₂, γ₂)`, expressed as a `[0, 1]` integral. -/
noncomputable def ex3ConvSurv (b₁ γ₁ b₂ γ₂ a bw : ℝ) : ℝ :=
  ex3ParetoSurv b₁ γ₁ a⁻¹ +
    ∫ s in (0 : ℝ)..1,
      ex3ParetoSurv b₂ γ₂ ((1 - s) / bw) * ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹

/-- Definitional equality for `ex3ConvSurv`. -/
lemma ex3ConvSurv_def (b₁ γ₁ b₂ γ₂ a bw : ℝ) :
    ex3ConvSurv b₁ γ₁ b₂ γ₂ a bw =
      ex3ParetoSurv b₁ γ₁ a⁻¹ +
        ∫ s in (0 : ℝ)..1,
          ex3ParetoSurv b₂ γ₂ ((1 - s) / bw) * ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹ := by
  unfold ex3ConvSurv; rfl

/-- Pointwise evaluation of `ex3ConvSurv`. -/
@[simp] lemma ex3ConvSurv_apply (b₁ γ₁ b₂ γ₂ a bw : ℝ) :
    ex3ConvSurv b₁ γ₁ b₂ γ₂ a bw =
      ex3ParetoSurv b₁ γ₁ a⁻¹ +
        ∫ s in (0 : ℝ)..1,
          ex3ParetoSurv b₂ γ₂ ((1 - s) / bw) * ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹ := by
  unfold ex3ConvSurv; rfl

/-- Exact product-measure representation of `ex3ConvSurv` for positive scales `a, bw > 0`. -/
lemma pareto_prod_tail_eq {b₁ γ₁ b₂ γ₂ a bw : ℝ}
    (hb₁ : 0 < b₁) (hγ₁ : 0 < γ₁) (hb₂ : 0 < b₂) (hγ₂ : 0 < γ₂)
    (ha : 0 < a) (hbw : 0 < bw) :
    ((ProbabilityTheory.paretoMeasure b₁ γ₁).prod (ProbabilityTheory.paretoMeasure b₂ γ₂)).real
        {p : ℝ × ℝ | 1 < a * (p.1 - b₁) + bw * (p.2 - b₂)} =
      ex3ConvSurv b₁ γ₁ b₂ γ₂ a bw := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b₁ γ₁) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb₁ hγ₁
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure b₂ γ₂) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hb₂ hγ₂
  set P₁ := ProbabilityTheory.paretoMeasure b₁ γ₁
  set P₂ := ProbabilityTheory.paretoMeasure b₂ γ₂
  set S : Set (ℝ × ℝ) := {p | 1 < a * (p.1 - b₁) + bw * (p.2 - b₂)}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const
      ((measurable_const.mul (measurable_fst.sub_const b₁)).add
        (measurable_const.mul (measurable_snd.sub_const b₂)))
  have hS_int : Integrable (S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (P₁.prod P₂) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  change (P₁.prod P₂).real S = _
  rw [← integral_indicator_one hS_meas]
  change (∫ p : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) p ∂P₁.prod P₂) = _
  rw [integral_prod _ hS_int]
  let ψ : ℝ → ℝ := fun y₁ ↦
    if a⁻¹ ≤ y₁ then 1 else if 0 ≤ y₁ then ex3ParetoSurv b₂ γ₂ ((1 - a * y₁) / bw) else 0
  have hae_inner : (fun w₁ ↦ ∫ w₂, S.indicator (fun _ ↦ (1 : ℝ)) (w₁, w₂) ∂P₂) =ᵐ[P₁]
      fun w₁ ↦ ψ (w₁ - b₁) := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici b₁ γ₁] with w₁ hw₁
    have hmem : ∀ w₂, (w₁, w₂) ∈ S ↔ (1 - a * (w₁ - b₁)) / bw < w₂ - b₂ := fun w₂ ↦ by
      simp only [S, mem_ofPred_eq, div_lt_iff₀ hbw]
      constructor <;> intro h <;> linarith
    have hs_meas : MeasurableSet {w₂ : ℝ | (1 - a * (w₁ - b₁)) / bw < w₂ - b₂} :=
      measurableSet_lt measurable_const (measurable_id.sub_const b₂)
    have hind_eq : (fun w₂ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (w₁, w₂)) =
        {w₂ : ℝ | (1 - a * (w₁ - b₁)) / bw < w₂ - b₂}.indicator (fun _ ↦ 1) := by
      ext w₂
      rw [Set.indicator_apply, Set.indicator_apply]
      simp [hmem w₂]
    rw [hind_eq]
    change (∫ w₂, {w₂ : ℝ | (1 - a * (w₁ - b₁)) / bw < w₂ - b₂}.indicator (1 : ℝ → ℝ) w₂ ∂P₂) = _
    rw [integral_indicator_one hs_meas]
    have hy₁ : 0 ≤ w₁ - b₁ := sub_nonneg.mpr hw₁
    by_cases hge : a⁻¹ ≤ w₁ - b₁
    · simp only [ψ, hge, ↓reduceIte]
      have hc : (1 - a * (w₁ - b₁)) / bw ≤ 0 := by
        have hmul : 1 ≤ a * (w₁ - b₁) := by
          calc (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
            _ ≤ a * (w₁ - b₁) := mul_le_mul_of_nonneg_left hge ha.le
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hbw.le
      exact paretoMeasure_eq_one_of_nonpos hb₂ hγ₂ hc
    · push Not at hge
      simp only [ψ, not_le.mpr hge, ↓reduceIte, hy₁]
      have hc : 0 ≤ (1 - a * (w₁ - b₁)) / bw := by
        have hmul : a * (w₁ - b₁) < 1 :=
          (mul_lt_mul_of_pos_left hge ha).trans_eq (mul_inv_cancel₀ ha.ne')
        exact div_nonneg (by linarith) hbw.le
      exact paretoMeasure_Ioi_sub hb₂ hγ₂ hc
  rw [integral_congr_ae hae_inner, integral_paretoMeasure_shift hb₁ hγ₁]
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha
  let f₁ : ℝ → ℝ := fun y₁ ↦ ex3ParetoDensity b₁ γ₁ y₁
  let f₂ : ℝ → ℝ := fun y₁ ↦ ex3ParetoDensity b₁ γ₁ y₁ * ex3ParetoSurv b₂ γ₂ ((1 - a * y₁) / bw)
  have hf₁_int : IntegrableOn f₁ (Ioi a⁻¹) := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) P₁ := integrable_const 1
    have hshift := (integrable_paretoMeasure_shift_iff hb₁ hγ₁ (φ := fun _ ↦ 1)).mp hconst
    simp only [mul_one] at hshift
    exact hshift.mono_set (Ioi_subset_Ioi ha_inv_pos.le)
  have hf₂_int : IntegrableOn f₂ (Ioc 0 a⁻¹) := by
    have hcont : ContinuousOn f₂ (Icc 0 a⁻¹) := by
      refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_const.mul (ContinuousOn.rpow_const
          ((continuousOn_id.div_const b₁).add continuousOn_const)
          (fun y hy ↦ Or.inl (by
            have : 0 ≤ y / b₁ := div_nonneg hy.1 hb₁.le
            linarith)))
      · refine ContinuousOn.rpow_const ?_ (fun y hy ↦ Or.inl ?_)
        · exact (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div_const
            bw).div_const b₂).add continuousOn_const
        · have h1 : a * y ≤ 1 := by
            calc a * y ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left hy.2 ha.le
              _ = 1 := mul_inv_cancel₀ ha.ne'
          have h2 : 0 ≤ (1 - a * y) / bw := div_nonneg (by linarith) hbw.le
          have h3 : 0 ≤ (1 - a * y) / bw / b₂ := div_nonneg h2 hb₂.le
          linarith
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : (fun y₁ ↦ ex3ParetoDensity b₁ γ₁ y₁ * ψ y₁) =ᵐ[volume.restrict (Ioi 0)]
      ((Ioi a⁻¹).indicator f₁ + (Ioc 0 a⁻¹).indicator f₂) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    have ha_ne : ∀ᵐ y₁ : ℝ ∂volume, y₁ ≠ a⁻¹ := by
      rw [ae_iff, show {a_1 : ℝ | ¬ a_1 ≠ a⁻¹} = {a⁻¹} by ext; simp]
      exact Real.volume_singleton
    refine ha_ne.mono fun y₁ hy₁ hy0 ↦ ?_
    dsimp only [Pi.add_apply]
    by_cases hy_gt : a⁻¹ < y₁
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy_gt),
        Set.indicator_of_notMem (fun h ↦ not_le.mpr hy_gt (Set.mem_Ioc.mp h).2)]
      simp [ψ, f₁, hy_gt.le]
    · push Not at hy_gt
      have hy_lt : y₁ < a⁻¹ := lt_of_le_of_ne hy_gt hy₁
      rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hy_gt)),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨Set.mem_Ioi.mp hy0, hy_gt⟩)]
      simp [ψ, f₂, not_le.mpr hy_lt, (Set.mem_Ioi.mp hy0).le]
  rw [integral_congr_ae hsplit]
  simp only [Pi.add_apply]
  rw [integral_add (hf₁_int.integrable_indicator measurableSet_Ioi).integrableOn
      (hf₂_int.integrable_indicator measurableSet_Ioc).integrableOn]
  have hint_tail : (∫ y₁ in Ioi (0 : ℝ), (Ioi a⁻¹).indicator f₁ y₁) = ex3ParetoSurv b₁ γ₁ a⁻¹ := by
    have h_ind_eq : ∫ y₁ in Ioi (0 : ℝ), (Ioi a⁻¹).indicator f₁ y₁ =
        ∫ y₁ in Ioi (0 : ℝ), ex3ParetoDensity b₁ γ₁ y₁ * (if a⁻¹ < y₁ then 1 else 0) := by
      congr 1; ext y₁
      rw [Set.indicator_apply]
      by_cases hy : a⁻¹ < y₁ <;> simp [hy, f₁]
    rw [h_ind_eq, ← integral_paretoMeasure_shift hb₁ hγ₁ (fun y ↦ if a⁻¹ < y then 1 else 0)]
    have hs_m : MeasurableSet {w : ℝ | a⁻¹ < w - b₁} :=
      measurableSet_lt measurable_const (measurable_id.sub_const b₁)
    have hfun : (fun w ↦ if a⁻¹ < w - b₁ then (1 : ℝ) else 0) =
        {w : ℝ | a⁻¹ < w - b₁}.indicator (fun _ ↦ 1) := by
      ext w; rw [Set.indicator_apply]; rfl
    rw [hfun]
    change (∫ w, {w : ℝ | a⁻¹ < w - b₁}.indicator (1 : ℝ → ℝ) w
      ∂ProbabilityTheory.paretoMeasure b₁ γ₁) = _
    rw [integral_indicator_one hs_m]
    exact paretoMeasure_Ioi_sub hb₁ hγ₁ ha_inv_pos.le
  have hint_body : (∫ y₁ in Ioi (0 : ℝ), (Ioc 0 a⁻¹).indicator f₂ y₁) =
      ∫ s in (0 : ℝ)..1,
        ex3ParetoSurv b₂ γ₂ ((1 - s) / bw) * ex3ParetoDensity b₁ γ₁ (s / a) * a⁻¹ := by
    have h_ind_eq : (∫ y₁ in Ioi (0 : ℝ), (Ioc 0 a⁻¹).indicator f₂ y₁) =
        ∫ y₁ in Ioc 0 a⁻¹, f₂ y₁ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext y₁
      rw [Set.indicator_apply, Set.indicator_apply]
      by_cases hy_ioc : y₁ ∈ Ioc 0 a⁻¹
      · simp [hy_ioc, hy_ioc.1]
      · simp [hy_ioc]
    rw [h_ind_eq, ← intervalIntegral.integral_of_le ha_inv_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left f₂ ha_inv_pos.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    have h_inv : ∫ y₁ in (0 : ℝ)..a⁻¹, f₂ y₁ = a⁻¹ * ∫ s in (0 : ℝ)..1, f₂ (a⁻¹ * s) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha_inv_pos.ne', one_mul]
    rw [h_inv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [f₂]
    rw [show a * (a⁻¹ * s) = s by field_simp [ha.ne'],
      show a⁻¹ * s = s / a by ring]
    ring
  rw [hint_tail, hint_body, ex3ConvSurv]

end ParetoCalculus

/-! ### Exact Mixture Survival `ex3MixtureSurv` and Differentiability of VaR / ES -/

section MixtureSurvival

/-- Normalized bivariate Pareto convolution tail probability for Example 3 parameters
`(12, 5)` and `(21/10, 17/10)`. -/
noncomputable def ex3H (a b : ℝ) : ℝ :=
  ex3ConvSurv 12 5 (21 / 10) (17 / 10) a b

/-- Definitional equality for `ex3H`. -/
lemma ex3H_def (a b : ℝ) :
    ex3H a b = ex3ConvSurv 12 5 (21 / 10) (17 / 10) a b := by
  unfold ex3H; rfl

/-- Symmetry identity `ex3H a b = ex3ConvSurv (21/10) (17/10) 12 5 b a` for `a, b > 0`. -/
lemma ex3H_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ex3H a b = ex3ConvSurv (21 / 10) (17 / 10) 12 5 b a := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 12 5) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  rw [ex3H, ← pareto_prod_tail_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb,
    ← pareto_prod_tail_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb ha]
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  have hpre : {p : ℝ × ℝ | 1 < a * (p.1 - 12) + b * (p.2 - 21 / 10)} =
      Prod.swap ⁻¹' {q : ℝ × ℝ | 1 < b * (q.1 - 21 / 10) + a * (q.2 - 12)} := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_preimage, Prod.swap_prod_mk]
    constructor <;> intro h <;> linarith
  have hs_meas : MeasurableSet {q : ℝ × ℝ | 1 < b * (q.1 - 21 / 10) + a * (q.2 - 12)} :=
    measurableSet_lt measurable_const
      ((measurable_const.mul (measurable_fst.sub_const _)).add
        (measurable_const.mul (measurable_snd.sub_const _)))
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_swap hs_meas, Measure.prod_swap,
    measureReal_def]

/-- Reparameterized Example 3 mixture survival function in normalized weight ratios
`(a, b) = (w₀ / t, w₁ / t)`. -/
noncomputable def ex3g₀ (a b : ℝ) : ℝ :=
  (9 / 100) * ex3ParetoSurv 12 5 a⁻¹ +
    (9 / 100) * ex3ParetoSurv (21 / 10) (17 / 10) b⁻¹ +
    (1 / 100) * ex3H a b

/-- Definitional equality for `ex3g₀`. -/
lemma ex3g₀_def (a b : ℝ) :
    ex3g₀ a b =
      (9 / 100) * ex3ParetoSurv 12 5 a⁻¹ +
        (9 / 100) * ex3ParetoSurv (21 / 10) (17 / 10) b⁻¹ +
        (1 / 100) * ex3H a b := by
  unfold ex3g₀; rfl

/-- Exact tail survival function `P(w₀ X₁ + w₁ X₂ < (w₀ + w₁) / 2 - t)` of the Example 3
continuous Bernoulli--Pareto portfolio mixture for positive weights `w` and loss threshold
`t > 0`. -/
noncomputable def ex3MixtureSurv (w : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (9 / 100) * ex3ParetoSurv 12 5 (t / w 0) +
    (9 / 100) * ex3ParetoSurv (21 / 10) (17 / 10) (t / w 1) +
    (1 / 100) * ex3ConvSurv 12 5 (21 / 10) (17 / 10) (w 0 / t) (w 1 / t)

/-- Definitional equality for `ex3MixtureSurv`. -/
lemma ex3MixtureSurv_def (w : Fin 2 → ℝ) (t : ℝ) :
    ex3MixtureSurv w t =
      (9 / 100) * ex3ParetoSurv 12 5 (t / w 0) +
        (9 / 100) * ex3ParetoSurv (21 / 10) (17 / 10) (t / w 1) +
        (1 / 100) * ex3ConvSurv 12 5 (21 / 10) (17 / 10) (w 0 / t) (w 1 / t) := by
  unfold ex3MixtureSurv; rfl

/-- Pointwise evaluation of `ex3MixtureSurv`. -/
@[simp] lemma ex3MixtureSurv_apply (w : Fin 2 → ℝ) (t : ℝ) :
    ex3MixtureSurv w t =
      (9 / 100) * ex3ParetoSurv 12 5 (t / w 0) +
        (9 / 100) * ex3ParetoSurv (21 / 10) (17 / 10) (t / w 1) +
        (1 / 100) * ex3ConvSurv 12 5 (21 / 10) (17 / 10) (w 0 / t) (w 1 / t) := by
  unfold ex3MixtureSurv; rfl

/-- Expresses `ex3MixtureSurv w t` via `ex3g₀ (w 0 / t) (w 1 / t)`. -/
lemma ex3MixtureSurv_eq_ex3g₀ (w : Fin 2 → ℝ) (t : ℝ) :
    ex3MixtureSurv w t = ex3g₀ (w 0 / t) (w 1 / t) := by
  simp only [ex3MixtureSurv_apply, ex3g₀, ex3H, inv_div]

private lemma isProb_pareto1 : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 12 5) :=
  ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)

private lemma isProb_pareto2 :
    IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)) :=
  ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)

/-- Bernoulli mixture decomposition of `ex3Measure.real s` over the four indicator pairs. -/
lemma ex3Measure_real_set {s : Set Ex3Omega} (hs : MeasurableSet s) :
    ex3Measure.real s =
      (81 / 100 : ℝ) *
        ((ProbabilityTheory.paretoMeasure 12 5).prod
          (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10))).real
          {p | ((false, p.1), (false, p.2)) ∈ s} +
      (9 / 100 : ℝ) *
        ((ProbabilityTheory.paretoMeasure 12 5).prod
          (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10))).real
          {p | ((true, p.1), (false, p.2)) ∈ s} +
      (9 / 100 : ℝ) *
        ((ProbabilityTheory.paretoMeasure 12 5).prod
          (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10))).real
          {p | ((false, p.1), (true, p.2)) ∈ s} +
      (1 / 100 : ℝ) *
        ((ProbabilityTheory.paretoMeasure 12 5).prod
          (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10))).real
          {p | ((true, p.1), (true, p.2)) ∈ s} := by
  have := isProb_pareto1
  have := isProb_pareto2
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  rw [measureReal_def, ex3Measure_def, Measure.prod_apply hs]
  have h_outer : ∀ (a₁ : Bool × ℝ),
      (ex3AssetMeasure (21 / 10) (17 / 10)) (Prod.mk a₁ ⁻¹' s) =
        (9 / 10 : ℝ≥0∞) * P₂ {w₂ | (a₁, (false, w₂)) ∈ s} +
          (1 / 10 : ℝ≥0∞) * P₂ {w₂ | (a₁, (true, w₂)) ∈ s} := by
    intro a₁
    have hs1 : MeasurableSet (Prod.mk a₁ ⁻¹' s) := hs.preimage measurable_prodMk_left
    rw [ex3AssetMeasure_def, Measure.prod_apply hs1, ex3BernoulliMeasure_def,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    rfl
  simp_rw [h_outer]
  have hm_f : Measurable (fun a₁ : Bool × ℝ ↦ P₂ {w₂ | (a₁, (false, w₂)) ∈ s}) := by
    change Measurable (fun a₁ : Bool × ℝ ↦
      P₂ (Prod.mk a₁ ⁻¹' ((Prod.map id (Prod.mk false)) ⁻¹' s)))
    have hs' : MeasurableSet ((Prod.map (id : Bool × ℝ → Bool × ℝ) (Prod.mk false)) ⁻¹' s) :=
      hs.preimage (measurable_id.prodMap measurable_prodMk_left)
    exact measurable_measure_prodMk_left hs'
  have hm_t : Measurable (fun a₁ : Bool × ℝ ↦ P₂ {w₂ | (a₁, (true, w₂)) ∈ s}) := by
    change Measurable (fun a₁ : Bool × ℝ ↦
      P₂ (Prod.mk a₁ ⁻¹' ((Prod.map id (Prod.mk true)) ⁻¹' s)))
    have hs' : MeasurableSet ((Prod.map (id : Bool × ℝ → Bool × ℝ) (Prod.mk true)) ⁻¹' s) :=
      hs.preimage (measurable_id.prodMap measurable_prodMk_left)
    exact measurable_measure_prodMk_left hs'
  rw [lintegral_add_left (hm_f.const_mul _) _,
    lintegral_const_mul _ hm_f, lintegral_const_mul _ hm_t, ex3AssetMeasure_def]
  have hlin_b : ∀ b₂ : Bool,
      Measurable (fun a₁ : Bool × ℝ ↦ P₂ {w₂ | (a₁, (b₂, w₂)) ∈ s}) →
      (∫⁻ a₁ : Bool × ℝ, P₂ {w₂ | (a₁, (b₂, w₂)) ∈ s} ∂(ex3BernoulliMeasure.prod P₁)) =
        (9 / 10 : ℝ≥0∞) * (P₁.prod P₂) {p | ((false, p.1), (b₂, p.2)) ∈ s} +
          (1 / 10 : ℝ≥0∞) * (P₁.prod P₂) {p | ((true, p.1), (b₂, p.2)) ∈ s} := by
    intro b₂ hmb
    rw [lintegral_prod _ hmb.aemeasurable, ex3BernoulliMeasure_def, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [smul_eq_mul]
    have hsf : MeasurableSet {p : ℝ × ℝ | ((false, p.1), (b₂, p.2)) ∈ s} :=
      hs.preimage ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    have hst : MeasurableSet {p : ℝ × ℝ | ((true, p.1), (b₂, p.2)) ∈ s} :=
      hs.preimage ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    rw [Measure.prod_apply hsf, Measure.prod_apply hst]
    rfl
  rw [hlin_b false hm_f, hlin_b true hm_t]
  have hne : ∀ b₁ b₂ : Bool, (P₁.prod P₂) {p : ℝ × ℝ | ((b₁, p.1), (b₂, p.2)) ∈ s} ≠ ⊤ :=
    fun _ _ ↦ measure_ne_top _ _
  have htop_f : (9 / 10 : ℝ≥0∞) *
      ((9 / 10 : ℝ≥0∞) * (P₁.prod P₂) {p | ((false, p.1), (false, p.2)) ∈ s} +
        (1 / 10 : ℝ≥0∞) * (P₁.prod P₂) {p | ((true, p.1), (false, p.2)) ∈ s}) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hne false false),
       ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hne true false)⟩)
  have htop_t : (1 / 10 : ℝ≥0∞) *
      ((9 / 10 : ℝ≥0∞) * (P₁.prod P₂) {p | ((false, p.1), (true, p.2)) ∈ s} +
        (1 / 10 : ℝ≥0∞) * (P₁.prod P₂) {p | ((true, p.1), (true, p.2)) ∈ s}) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hne false true),
       ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hne true true)⟩)
  rw [ENNReal.toReal_add htop_f htop_t,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (hne false false))
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hne true false)),
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (hne false true))
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hne true true)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have h9 : (9 / 10 : ℝ≥0∞).toReal = 9 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ≥0∞).toReal = 1 / 10 := by norm_num
  simp only [h9, h1, ← measureReal_def]
  ring

/-- Measurability of the first asset cash flow `ex3X1`. -/
lemma measurable_ex3X1 : Measurable ex3X1 := by
  rw [ex3X1_def]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
    (measurable_const.sub (measurable_fst.snd.sub measurable_const)) measurable_const

/-- Measurability of the second asset cash flow `ex3X2`. -/
lemma measurable_ex3X2 : Measurable ex3X2 := by
  rw [ex3X2_def]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
    (measurable_const.sub (measurable_snd.snd.sub measurable_const)) measurable_const

/-- For any strictly positive portfolio weights `w₀, w₁ > 0` and positive loss threshold `t > 0`,
the Example 3 continuous Bernoulli--Pareto mixture `w₀ X₁ + w₁ X₂` has zero point-mass at
`(w₀ + w₁) / 2 - t`. -/
theorem ex3_mixture_no_atom {w₀ w₁ t : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (ht : 0 < t) :
    ex3Measure {ω | w₀ * ex3X1 ω + w₁ * ex3X2 ω = (w₀ + w₁) / 2 - t} = 0 := by
  have := isProb_pareto1
  have := isProb_pareto2
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  set s : Set Ex3Omega := {ω | w₀ * ex3X1 ω + w₁ * ex3X2 ω = (w₀ + w₁) / 2 - t}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun
      ((measurable_const.mul measurable_ex3X1).add (measurable_const.mul measurable_ex3X2))
      measurable_const
  have hreal : ex3Measure.real s = 0 := by
    rw [ex3Measure_real_set hs]
    have hff : {p : ℝ × ℝ | ((false, p.1), (false, p.2)) ∈ s} = ∅ := by
      ext p; simp only [s, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, Bool.false_eq_true, ↓reduceIte,
        mem_empty_iff_false, iff_false]
      linarith
    have htf : (P₁.prod P₂).real {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s} = 0 := by
      have heq : {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s} =
          ({t / w₀ + 12} : Set ℝ) ×ˢ Set.univ := by
        ext ⟨x, y⟩
        simp only [s, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, Bool.false_eq_true, ↓reduceIte,
          mem_prod, mem_singleton_iff, mem_univ, and_true]
        constructor <;> intro h
        · have hx : x - 12 = t / w₀ := eq_div_of_mul_eq hw₀.ne' (by linarith)
          linarith
        · rw [h, add_sub_cancel_right]
          field_simp [hw₀.ne']
          ring
      rw [heq, measureReal_def, Measure.prod_prod, paretoMeasure_singleton_zero 12 5 _,
        zero_mul, ENNReal.toReal_zero]
    have hft : (P₁.prod P₂).real {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s} = 0 := by
      have heq : {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s} =
          Set.univ ×ˢ ({t / w₁ + 21 / 10} : Set ℝ) := by
        ext ⟨x, y⟩
        simp only [s, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, Bool.false_eq_true, ↓reduceIte,
          mem_prod, mem_univ, mem_singleton_iff, true_and]
        constructor <;> intro h
        · have hy : y - 21 / 10 = t / w₁ := eq_div_of_mul_eq hw₁.ne' (by linarith)
          linarith
        · rw [h, add_sub_cancel_right]
          field_simp [hw₁.ne']
          ring
      rw [heq, measureReal_def, Measure.prod_prod,
        paretoMeasure_singleton_zero (21 / 10) (17 / 10) _, mul_zero, ENNReal.toReal_zero]
    have htt : (P₁.prod P₂).real {p : ℝ × ℝ | ((true, p.1), (true, p.2)) ∈ s} = 0 := by
      set s₁₁ : Set (ℝ × ℝ) := {p | ((true, p.1), (true, p.2)) ∈ s}
      have hs₁₁ : MeasurableSet s₁₁ :=
        hs.preimage ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))
      have h0 : (P₁.prod P₂) s₁₁ = 0 := by
        rw [Measure.prod_apply hs₁₁]
        have hsec : ∀ x : ℝ, P₂ (Prod.mk x ⁻¹' s₁₁) = 0 := fun x ↦ by
          have heq : Prod.mk x ⁻¹' s₁₁ =
              ({(t - w₀ * (x - 12)) / w₁ + 21 / 10} : Set ℝ) := by
            ext y
            simp only [s₁₁, s, mem_preimage, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, ↓reduceIte,
              mem_singleton_iff]
            constructor <;> intro h
            · have hy : y - 21 / 10 = (t - w₀ * (x - 12)) / w₁ :=
                eq_div_of_mul_eq hw₁.ne' (by linarith)
              linarith
            · rw [h, add_sub_cancel_right]
              field_simp [hw₁.ne']
              ring
          rw [heq]
          exact paretoMeasure_singleton_zero (21 / 10) (17 / 10) _
        simp_rw [hsec, lintegral_zero]
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [hff, measureReal_empty, htf, hft, htt]
    ring
  rw [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top ex3Measure s)

/-- Exact cumulative distribution function of the negated portfolio `- (w 0 * X₁ + w 1 * X₂)`
at `t - (w 0 + w 1) / 2` for `w 0, w 1, t > 0`. -/
lemma ex3_mixture_cdf_eq {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    {t : ℝ} (ht : 0 < t) :
    cdf (ex3Measure.map (-(fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω)))
        (t - (w 0 + w 1) / 2) = 1 - ex3MixtureSurv w t := by
  have := isProb_pareto1
  have := isProb_pareto2
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  let Z : Ex3Omega → ℝ := fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω
  have hZ_meas : Measurable Z :=
    (measurable_const.mul measurable_ex3X1).add (measurable_const.mul measurable_ex3X2)
  rw [Measure.cdf_map ex3Measure (-Z) hZ_meas.neg.aemeasurable]
  set s_le : Set Ex3Omega := {ω | -Z ω ≤ t - (w 0 + w 1) / 2}
  set s_gt : Set Ex3Omega := {ω | t - (w 0 + w 1) / 2 < -Z ω}
  have hs_gt : MeasurableSet s_gt := measurableSet_lt measurable_const hZ_meas.neg
  have hcompl : s_le = s_gtᶜ := by
    ext ω; simp [s_le, s_gt, not_lt]
  change ex3Measure.real s_le = 1 - ex3MixtureSurv w t
  rw [hcompl, probReal_compl_eq_one_sub hs_gt, ex3Measure_real_set hs_gt]
  have hff : {p : ℝ × ℝ | ((false, p.1), (false, p.2)) ∈ s_gt} = ∅ := by
    ext p
    simp only [s_gt, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply,
      Bool.false_eq_true, ↓reduceIte, mem_empty_iff_false, iff_false, not_lt]
    linarith
  have htf : (P₁.prod P₂).real {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s_gt} =
      ex3ParetoSurv 12 5 (t / w 0) := by
    have heq : {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s_gt} =
        {x : ℝ | t / w 0 < x - 12} ×ˢ Set.univ := by
      ext ⟨x, y⟩
      simp only [s_gt, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply,
        Bool.false_eq_true, ↓reduceIte, mem_prod, mem_univ, and_true, div_lt_iff₀ hw0]
      constructor <;> intro h <;> linarith
    rw [heq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    exact paretoMeasure_Ioi_sub (by norm_num) (by norm_num) (div_pos ht hw0).le
  have hft : (P₁.prod P₂).real {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s_gt} =
      ex3ParetoSurv (21 / 10) (17 / 10) (t / w 1) := by
    have heq : {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s_gt} =
        Set.univ ×ˢ {y : ℝ | t / w 1 < y - 21 / 10} := by
      ext ⟨x, y⟩
      simp only [s_gt, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply,
        Bool.false_eq_true, ↓reduceIte, mem_prod, mem_univ, true_and, div_lt_iff₀ hw1]
      constructor <;> intro h <;> linarith
    rw [heq, measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    exact paretoMeasure_Ioi_sub (by norm_num) (by norm_num) (div_pos ht hw1).le
  have htt : (P₁.prod P₂).real {p : ℝ × ℝ | ((true, p.1), (true, p.2)) ∈ s_gt} =
      ex3H (w 0 / t) (w 1 / t) := by
    have heq : {p : ℝ × ℝ | ((true, p.1), (true, p.2)) ∈ s_gt} =
        {p : ℝ × ℝ | 1 < (w 0 / t) * (p.1 - 12) + (w 1 / t) * (p.2 - 21 / 10)} := by
      ext ⟨x, y⟩
      simp only [s_gt, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, ↓reduceIte]
      have hdiv : (w 0 / t) * (x - 12) + (w 1 / t) * (y - 21 / 10) =
          (w 0 * (x - 12) + w 1 * (y - 21 / 10)) / t := by ring
      rw [hdiv, one_lt_div ht]
      constructor <;> intro h <;> linarith
    rw [heq, ex3H]
    exact pareto_prod_tail_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (div_pos hw0 ht) (div_pos hw1 ht)
  rw [hff, measureReal_empty, htf, hft, htt, ex3MixtureSurv_eq_ex3g₀]
  simp only [ex3g₀, inv_div]
  ring

/-- Below the base return `(w 0 + w 1) / 2`, the loss CDF is at most `81 / 100`. -/
lemma ex3_mixture_cdf_le_of_nonpos {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    {z : ℝ} (hz : z ≤ -(w 0 + w 1) / 2) :
    cdf (ex3Measure.map (-(fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω))) z ≤ 81 / 100 := by
  have := isProb_pareto1
  have := isProb_pareto2
  set P₁ := ProbabilityTheory.paretoMeasure 12 5
  set P₂ := ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)
  let Z : Ex3Omega → ℝ := fun ω ↦ w 0 * ex3X1 ω + w 1 * ex3X2 ω
  have hZ_meas : Measurable Z :=
    (measurable_const.mul measurable_ex3X1).add (measurable_const.mul measurable_ex3X2)
  rw [Measure.cdf_map ex3Measure (-Z) hZ_meas.neg.aemeasurable]
  set s_le : Set Ex3Omega := {ω | -Z ω ≤ z}
  have hs_le : MeasurableSet s_le := measurableSet_le hZ_meas.neg measurable_const
  change ex3Measure.real s_le ≤ 81 / 100
  rw [ex3Measure_real_set hs_le]
  have hff : ((P₁.prod P₂).real {p : ℝ × ℝ | ((false, p.1), (false, p.2)) ∈ s_le}) ≤ 1 :=
    measureReal_le_one
  have htf : (P₁.prod P₂).real {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s_le} = 0 := by
    have hsub : {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s_le} ⊆
        {p : ℝ × ℝ | p.1 ≤ 12} := by
      intro ⟨x, y⟩ h
      simp only [s_le, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      nlinarith
    have hae : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂), 12 < p.1 := by
      have hp1 : ∀ᵐ x : ℝ ∂P₁, 12 < x := by
        have h0 : P₁ {12} = 0 := paretoMeasure_singleton_zero 12 5 12
        have hne : ∀ᵐ x ∂P₁, x ≠ 12 := by
          change P₁ {x | ¬ (x ≠ 12)} = 0; simpa using h0
        filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 12 5, hne] with x hx hxn
        exact lt_of_le_of_ne hx hxn.symm
      exact TauCeti.ae_of_ae_fst hp1
    have hnull : (P₁.prod P₂) {p : ℝ × ℝ | ((true, p.1), (false, p.2)) ∈ s_le} = 0 := by
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hae
      simpa using hae
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hft : (P₁.prod P₂).real {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s_le} = 0 := by
    have hsub : {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s_le} ⊆
        {p : ℝ × ℝ | p.2 ≤ 21 / 10} := by
      intro ⟨x, y⟩ h
      simp only [s_le, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      nlinarith
    have hae : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂), 21 / 10 < p.2 := by
      have hp2 : ∀ᵐ y : ℝ ∂P₂, 21 / 10 < y := by
        have h0 : P₂ {21 / 10} = 0 := paretoMeasure_singleton_zero (21 / 10) (17 / 10) _
        have hne : ∀ᵐ y ∂P₂, y ≠ 21 / 10 := by
          change P₂ {y | ¬ (y ≠ 21 / 10)} = 0; simpa using h0
        filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici (21 / 10) (17 / 10), hne]
          with y hy hyn
        exact lt_of_le_of_ne hy hyn.symm
      exact TauCeti.ae_of_ae_snd hp2
    have hnull : (P₁.prod P₂) {p : ℝ × ℝ | ((false, p.1), (true, p.2)) ∈ s_le} = 0 := by
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hae
      simpa using hae
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have htt : (P₁.prod P₂).real {p : ℝ × ℝ | ((true, p.1), (true, p.2)) ∈ s_le} = 0 := by
    have hsub : {p : ℝ × ℝ | ((true, p.1), (true, p.2)) ∈ s_le} ⊆
        {p : ℝ × ℝ | ¬ (12 < p.1 ∧ 21 / 10 < p.2)} := by
      intro ⟨x, y⟩ h
      simp only [s_le, Z, mem_ofPred_eq, ex3X1_apply, ex3X2_apply, ↓reduceIte] at h ⊢
      rintro ⟨hx, hy⟩
      nlinarith
    have hae : ∀ᵐ p : ℝ × ℝ ∂(P₁.prod P₂), 12 < p.1 ∧ 21 / 10 < p.2 := by
      have hp1 : ∀ᵐ x : ℝ ∂P₁, 12 < x := by
        have h0 : P₁ {12} = 0 := paretoMeasure_singleton_zero 12 5 12
        have hne : ∀ᵐ x ∂P₁, x ≠ 12 := by change P₁ {x | ¬ (x ≠ 12)} = 0; simpa using h0
        filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 12 5, hne] with x hx hxn
        exact lt_of_le_of_ne hx hxn.symm
      have hp2 : ∀ᵐ y : ℝ ∂P₂, 21 / 10 < y := by
        have h0 : P₂ {21 / 10} = 0 := paretoMeasure_singleton_zero (21 / 10) (17 / 10) _
        have hne : ∀ᵐ y ∂P₂, y ≠ 21 / 10 := by change P₂ {y | ¬ (y ≠ 21 / 10)} = 0; simpa using h0
        filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici (21 / 10) (17 / 10), hne]
          with y hy hyn
        exact lt_of_le_of_ne hy hyn.symm
      exact (TauCeti.ae_of_ae_fst hp1).and (TauCeti.ae_of_ae_snd hp2)
    have hnull : (P₁.prod P₂) {p : ℝ × ℝ | ((true, p.1), (true, p.2)) ∈ s_le} = 0 := by
      refine measure_mono_null hsub ?_
      rw [ae_iff] at hae
      exact hae
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  rw [htf, hft, htt]
  linarith

/-- Strict monotonicity (antitonicity) of `ex3MixtureSurv w t` in `t > 0` for positive weights
`w 0, w 1 > 0`. -/
theorem ex3MixtureSurv_strictAnti_t {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    ex3MixtureSurv w t₂ < ex3MixtureSurv w t₁ := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
  have h1 : ex3ParetoSurv 12 5 (t₂ / w 0) < ex3ParetoSurv 12 5 (t₁ / w 0) :=
    ex3ParetoSurv_strictAnti (by norm_num) (by norm_num) (div_pos ht₁ hw0).le
      (div_lt_div_of_pos_right hlt hw0)
  have h2 : ex3ParetoSurv (21 / 10) (17 / 10) (t₂ / w 1) <
      ex3ParetoSurv (21 / 10) (17 / 10) (t₁ / w 1) :=
    ex3ParetoSurv_strictAnti (by norm_num) (by norm_num) (div_pos ht₁ hw1).le
      (div_lt_div_of_pos_right hlt hw1)
  have hH : ex3H (w 0 / t₂) (w 1 / t₂) ≤ ex3H (w 0 / t₁) (w 1 / t₁) := by
    have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 12 5) :=
      ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
    have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (21 / 10) (17 / 10)) :=
      ProbabilityTheory.isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
    simp only [ex3H]
    rw [← pareto_prod_tail_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (div_pos hw0 ht₂) (div_pos hw1 ht₂),
      ← pareto_prod_tail_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (div_pos hw0 ht₁) (div_pos hw1 ht₁)]
    refine measureReal_mono (fun ⟨x, y⟩ hx ↦ ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq] at hx ⊢
    have hdiv2 : (w 0 / t₂) * (x - 12) + (w 1 / t₂) * (y - 21 / 10) =
        (w 0 * (x - 12) + w 1 * (y - 21 / 10)) / t₂ := by ring
    have hdiv1 : (w 0 / t₁) * (x - 12) + (w 1 / t₁) * (y - 21 / 10) =
        (w 0 * (x - 12) + w 1 * (y - 21 / 10)) / t₁ := by ring
    rw [hdiv2, one_lt_div ht₂] at hx
    rw [hdiv1, one_lt_div ht₁]
    exact lt_trans hlt hx
  rw [ex3MixtureSurv_eq_ex3g₀, ex3MixtureSurv_eq_ex3g₀]
  simp only [ex3g₀, inv_div]
  linarith

end MixtureSurvival

end Papers.arxiv_2405_00606
