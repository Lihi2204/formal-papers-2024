module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_03254.RepresentationBounds

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Geometric Compression, Lossy Convolution KL Bounds, and Category-Dependent Gaussian Priors

Formalization under standard Lean axioms of the geometric compression example, additive
convolution relative-entropy subadditivity for Lossy CDVIB, and the category-dependent diagonal
Gaussian prior (`cdvibPrior`) on $\mathbb{R}^m$ with exact Type-III symmetry, finite expected
latent Kullback–Leibler complexity, and continuous $\mathbb{R}^m$ expectation and tail witnesses.

## Main declarations

* `Papers.arxiv_2402_03254.geomEncoder`, `Papers.arxiv_2402_03254.geomQuantized`,
  `Papers.arxiv_2402_03254.injOn_geomEncoder`,
  `Papers.arxiv_2402_03254.mutualInfoRV_geomEncoder_id_eq_top`,
  `Papers.arxiv_2402_03254.abs_geomEncoder_sub_geomQuantized_le`,
  `Papers.arxiv_2402_03254.integral_abs_geomEncoder_sub_geomQuantized`,
  `Papers.arxiv_2402_03254.mutualInfoRV_geomQuantized_id`: geometric two-cluster compression on
  $[0, 1]$ with $I(U; X) = \infty$, quantization distortion at most $0.05$ (average
  $0.025 < 0.05$), and quantized mutual information $\log 2$.
* `Papers.arxiv_2402_03254.klDiv_conv_le`, `Papers.arxiv_2402_03254.diagGaussianMeasure`,
  `Papers.arxiv_2402_03254.conv_diagGaussianMeasure`,
  `Papers.arxiv_2402_03254.klDiv_lossyCDVIB_le`,
  `Papers.arxiv_2402_03254.klDiv_lossyCDVIB_closed_form`: additive convolution relative-entropy
  subadditivity and diagonal Gaussian lossy regularizer decomposition on $\mathbb{R}^m$.
* `Papers.arxiv_2402_03254.cdvibCategoryMean`, `Papers.arxiv_2402_03254.cdvibPrior`,
  `Papers.arxiv_2402_03254.isTypeIIISymmetric_cdvibPrior`,
  `Papers.arxiv_2402_03254.diagGaussianEncoder`,
  `Papers.arxiv_2402_03254.klDiv_encVecKernel_cdvibPrior_ne_top`,
  `Papers.arxiv_2402_03254.expectedLatentKL_cdvibPrior_lt_top`,
  `Papers.arxiv_2402_03254.exists_continuous_cdvib_gen_and_tail_bounds`: category-dependent
  ($M = 1$) Gaussian conditional prior, exact Type-III symmetry, finiteness of expected latent KL,
  and continuous $\mathbb{R}^m$ intended-domain instantiation of the expectation and tail bounds.

## Source correspondence

* `\label{sec:geometric}` in `main.tex`: `geomEncoder`,
  `geomQuantized`, `mutualInfoRV_geomEncoder_id_eq_top`, `abs_geomEncoder_sub_geomQuantized_le`,
  `integral_abs_geomEncoder_sub_geomQuantized`, `mutualInfoRV_geomQuantized_id`.
* `\label{experiments:lossless}`, and `\label{eq:lossyRegI}` in
  `main.tex`: `klDiv_conv_le`, `diagGaussianMeasure`,
  `klDiv_lossyCDVIB_le`, `cdvibPrior`, `isTypeIIISymmetric_cdvibPrior`,
  `expectedLatentKL_cdvibPrior_lt_top`, `exists_continuous_cdvib_gen_and_tail_bounds`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_03254

/-! ### 1. Geometric Compression Example -/

section GeometricCompression

/-- Deterministic two-cluster geometric encoder mapping `x < 1 / 2` to `-1 + x / 5` and `x ≥ 1 / 2`
to `1 + x / 5`. -/
def geomEncoder (x : ℝ) : ℝ := if x < 1 / 2 then -1 + x / 5 else 1 + x / 5

theorem geomEncoder_def (x : ℝ) :
    geomEncoder x = if x < 1 / 2 then -1 + x / 5 else 1 + x / 5 := by rfl

/-- Two-center constellation quantization mapping `[0, 1 / 2)` to `-19 / 20` (`-0.95`) and
`[1 / 2, 1]` to `23 / 20` (`1.15`). -/
def geomQuantized (x : ℝ) : ℝ := if x < 1 / 2 then -19 / 20 else 23 / 20

theorem geomQuantized_def (x : ℝ) :
    geomQuantized x = if x < 1 / 2 then -19 / 20 else 23 / 20 := by rfl

/-- `geomEncoder` is injective on `Set.Icc (0 : ℝ) 1`. -/
theorem injOn_geomEncoder : Set.InjOn geomEncoder (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [geomEncoder_def, geomEncoder_def] at hxy
  rcases hx with ⟨_, _⟩; rcases hy with ⟨_, _⟩
  split_ifs at hxy <;> linarith

/-- Pointwise distortion between `geomEncoder` and `geomQuantized` on `[0, 1]` never exceeds
`1 / 20` (`0.05`). -/
theorem abs_geomEncoder_sub_geomQuantized_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |geomEncoder x - geomQuantized x| ≤ 1 / 20 := by
  rcases hx with ⟨_, _⟩
  rw [geomEncoder_def, geomQuantized_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Uniform probability measure on `[0, 1]`, realized as Lebesgue measure restricted to
`Set.Icc (0 : ℝ) 1`. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

instance : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by simp [unitIntervalMeasure, Real.volume_Icc]

private lemma intervalIntegral_affine (a b c m : ℝ) :
    (∫ x in a..b, (c + m * x)) = (c * b + m * b ^ 2 / 2) - (c * a + m * a ^ 2 / 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ c * x + m * x ^ 2 / 2) (fun x _ ↦ ?_)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b)
  convert ((hasDerivAt_id x).const_mul c).add
    (((hasDerivAt_pow 2 x).const_mul m).div_const 2) using 1
  · ext y; simp
  · simp; ring

/-- Average $L^1$ distortion between `geomEncoder` and `geomQuantized` under `unitIntervalMeasure`
equals `1 / 40` (`0.025 < 0.05`). -/
theorem integral_abs_geomEncoder_sub_geomQuantized :
    ∫ x, |geomEncoder x - geomQuantized x| ∂unitIntervalMeasure = 1 / 40 := by
  have hm_diff : Measurable (fun x ↦ |geomEncoder x - geomQuantized x|) := by
    have h1 : Measurable geomEncoder :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_const.add (measurable_id.div_const 5))
        (measurable_const.add (measurable_id.div_const 5))
    have h2 : Measurable geomQuantized :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    exact continuous_abs.measurable.comp (h1.sub h2)
  have hint_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable (fun x ↦ |geomEncoder x - geomQuantized x|) volume u v :=
    fun hu huv hv ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      exact Integrable.of_bound hm_diff.aestronglyMeasurable 1
        (ae_restrict_iff' measurableSet_Ioc |>.mpr (Filter.Eventually.of_forall fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_geomEncoder_sub_geomQuantized_le ⟨hu.trans hx.1.le, hx.2.trans hv⟩]))
  rw [unitIntervalMeasure_def,
    MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hint_sub le_rfl (by norm_num) (by norm_num)) (hint_sub (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 4)
      (hint_sub le_rfl (by norm_num) (by norm_num))
      (hint_sub (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4)
      (hint_sub (by norm_num) (by norm_num) (by norm_num))
      (hint_sub (by norm_num) (by norm_num) le_rfl)]
  have h1 : (∫ x in (0 : ℝ)..(1 / 4), |geomEncoder x - geomQuantized x|) =
      ∫ x in (0 : ℝ)..(1 / 4), ((1 / 20) + (-1 / 5) * x) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hlt : x < 1 / 2 := by linarith [hx.2]
      rw [geomEncoder_def, geomQuantized_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        show (-1 + x / 5) - (-19 / 20) = -(1 / 20 - x / 5) by ring, abs_neg,
        abs_of_nonneg (by linarith [hx.2])]; ring)
  have h2 : (∫ x in (1 / 4 : ℝ)..(1 / 2), |geomEncoder x - geomQuantized x|) =
      ∫ x in (1 / 4 : ℝ)..(1 / 2), ((-1 / 20) + (1 / 5) * x) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]; refine measure_mono_null (t := {(1 / 2 : ℝ)}) (fun x hx ↦ ?_)
      (Real.volume_singleton)
    by_contra hne
    simp only [Set.mem_ofPred_eq, not_imp] at hx; rw [Set.uIoc_of_le (by norm_num)] at hx
    have hlt : x < 1 / 2 := lt_of_le_of_ne hx.1.2 hne
    exact hx.2 (by
      rw [geomEncoder_def, geomQuantized_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        show (-1 + x / 5) - (-19 / 20) = x / 5 - 1 / 20 by ring,
        abs_of_nonneg (by linarith [hx.1.1])]; ring)
  have h3 : (∫ x in (1 / 2 : ℝ)..(3 / 4), |geomEncoder x - geomQuantized x|) =
      ∫ x in (1 / 2 : ℝ)..(3 / 4), ((3 / 20) + (-1 / 5) * x) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hge : ¬x < 1 / 2 := not_lt.mpr hx.1.le
      rw [geomEncoder_def, geomQuantized_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
        ite_eq_right_iff.mpr fun h ↦ absurd h hge,
        show (1 + x / 5) - (23 / 20) = -(3 / 20 - x / 5) by ring, abs_neg,
        abs_of_nonneg (by linarith [hx.2])]; ring)
  have h4 : (∫ x in (3 / 4 : ℝ)..1, |geomEncoder x - geomQuantized x|) =
      ∫ x in (3 / 4 : ℝ)..1, ((-3 / 20) + (1 / 5) * x) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hge : ¬x < 1 / 2 := not_lt.mpr (by linarith [hx.1])
      rw [geomEncoder_def, geomQuantized_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
        ite_eq_right_iff.mpr fun h ↦ absurd h hge,
        show (1 + x / 5) - (23 / 20) = x / 5 - 3 / 20 by ring,
        abs_of_nonneg (by linarith [hx.1])]; ring)
  rw [h1, h2, h3, h4, intervalIntegral_affine, intervalIntegral_affine, intervalIntegral_affine,
    intervalIntegral_affine]
  norm_num

/-- On `X ~ unitIntervalMeasure`, the lossless continuous geometric encoder `geomEncoder` has
infinite mutual information $I(U; X) = \infty$. -/
theorem mutualInfoRV_geomEncoder_id_eq_top :
    InformationTheory.mutualInfoRV geomEncoder id unitIntervalMeasure = ⊤ := by
  have hm_ge : Measurable geomEncoder :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.add (measurable_id.div_const 5))
      (measurable_const.add (measurable_id.div_const 5))
  let ρ : Measure (ℝ × ℝ) := unitIntervalMeasure.map (fun x ↦ (geomEncoder x, id x))
  let D : Set (ℝ × ℝ) := {p | p.1 = geomEncoder p.2}
  have hD_m : MeasurableSet D := measurableSet_eq_fun measurable_fst (hm_ge.comp measurable_snd)
  have hρD : ρ D = 1 := by
    rw [Measure.map_apply (hm_ge.prodMk measurable_id) hD_m,
      show (fun x ↦ (geomEncoder x, id x)) ⁻¹' D = Set.univ by ext x; simp [D], measure_univ]
  have hsnd : ρ.snd = unitIntervalMeasure :=
    (Measure.snd_map_prodMk hm_ge measurable_id).trans Measure.map_id
  have hfst_prob : IsProbabilityMeasure ρ.fst :=
    ⟨by rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsnd_prob : IsProbabilityMeasure ρ.snd := hsnd ▸ inferInstance
  have hνD : (ρ.fst.prod ρ.snd) D = 0 := by
    rw [Measure.prod_apply hD_m,
      show (fun u ↦ ρ.snd (Prod.mk u ⁻¹' D)) = fun _ ↦ 0 from funext fun u ↦ ?_]
    · simp
    · rw [hsnd, unitIntervalMeasure_def, Measure.restrict_apply (measurable_prodMk_left hD_m)]
      by_cases hu : ∃ x ∈ Set.Icc (0 : ℝ) 1, geomEncoder x = u
      · obtain ⟨x₀, hx₀, rfl⟩ := hu
        exact measure_mono_null (t := {x₀})
          (fun x ⟨hx_eq, hx_icc⟩ ↦
            injOn_geomEncoder hx_icc hx₀ (by simpa [D] using hx_eq.symm))
          Real.volume_singleton
      · have hem : (Prod.mk u ⁻¹' D) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and, D]
          intro h1 h2; exact hu ⟨x, h2, h1.symm⟩
        rw [hem, measure_empty]
  have hnot_ac : ¬ ρ ≪ ρ.fst.prod ρ.snd := fun hac ↦
    one_ne_zero (hρD.symm.trans (hac hνD))
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
  exact InformationTheory.klDiv_of_not_ac hnot_ac

private def isUpperHalf (x : ℝ) : Bool := decide (1 / 2 ≤ x)

private lemma measurable_isUpperHalf : Measurable isUpperHalf := by
  rw [show isUpperHalf = fun x : ℝ ↦ if 1 / 2 ≤ x then true else false from
    funext fun x ↦ by simp [isUpperHalf]]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

private lemma map_isUpperHalf_unitIntervalMeasure :
    unitIntervalMeasure.map isUpperHalf = InformationTheory.uniformBoolMeasure := by
  classical
  have hinv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hsing_false : (unitIntervalMeasure.map isUpperHalf) {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply measurable_isUpperHalf (measurableSet_singleton false),
      unitIntervalMeasure_def,
      Measure.restrict_apply (measurable_isUpperHalf (measurableSet_singleton false)),
      show isUpperHalf ⁻¹' {false} ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (1 / 2) by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Icc,
          Set.mem_Ico, isUpperHalf, decide_eq_false_iff_not, not_le]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩,
      Real.volume_Ico, sub_zero, hinv]
  have hsing_true : (unitIntervalMeasure.map isUpperHalf) {true} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply measurable_isUpperHalf (measurableSet_singleton true),
      unitIntervalMeasure_def,
      Measure.restrict_apply (measurable_isUpperHalf (measurableSet_singleton true)),
      show isUpperHalf ⁻¹' {true} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2) 1 by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Icc,
          isUpperHalf, decide_eq_true_eq]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
      Real.volume_Icc, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hinv]
  ext s _
  have hs : s = (if false ∈ s then {false} else ∅) ∪ (if true ∈ s then {true} else ∅) := by
    ext b; cases b <;> simp
  have hd : Disjoint (if false ∈ s then ({false} : Set Bool) else ∅)
      (if true ∈ s then {true} else ∅) := by split_ifs <;> simp
  have hm : MeasurableSet (if true ∈ s then ({true} : Set Bool) else ∅) := by split_ifs <;> simp
  rw [hs, measure_union hd hm, measure_union hd hm]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht, hsing_false, hsing_true]

/-- On `X ~ unitIntervalMeasure`, the mutual information $I(\hat{U}; X)$ between `geomQuantized`
and `id` equals `ENNReal.ofReal (Real.log 2)` (one bit, i.e., $\ln 2$ nats). -/
theorem mutualInfoRV_geomQuantized_id :
    InformationTheory.mutualInfoRV geomQuantized id unitIntervalMeasure =
      ENNReal.ofReal (Real.log 2) := by
  let valBool : Bool → ℝ := fun b ↦ if b then 23 / 20 else -19 / 20
  let unvalBool : ℝ → Bool := fun u ↦ decide (0 ≤ u)
  have hval_m : Measurable valBool := measurable_of_countable _
  have hunval_m : Measurable unvalBool := by
    rw [show unvalBool = fun u : ℝ ↦ if 0 ≤ u then true else false from
      funext fun u ↦ by simp [unvalBool]]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have hc1 : geomQuantized = valBool ∘ isUpperHalf := by
    ext x; simp only [Function.comp_apply, geomQuantized, valBool, isUpperHalf, one_div]
    by_cases h : x < 2⁻¹
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), decide_eq_false (not_le.mpr h)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_true (not_lt.mp h)]; rfl
  have hc2 : isUpperHalf = unvalBool ∘ geomQuantized := by
    ext x; simp only [Function.comp_apply, geomQuantized, unvalBool, isUpperHalf, one_div]
    by_cases h : x < 2⁻¹
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), decide_eq_false (not_le.mpr h),
        decide_eq_false (by norm_num)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_true (not_lt.mp h),
        decide_eq_true (by norm_num)]
  have hm_gq : Measurable geomQuantized := hc1 ▸ hval_m.comp measurable_isUpperHalf
  have hmi_eq : InformationTheory.mutualInfoRV geomQuantized id unitIntervalMeasure =
      InformationTheory.mutualInfoRV isUpperHalf id unitIntervalMeasure :=
    le_antisymm
      (hc1 ▸ InformationTheory.mutualInfoRV_comp_le (g := id) measurable_isUpperHalf.aemeasurable
        measurable_id.aemeasurable hval_m measurable_id)
      (by conv_lhs => rw [hc2]
          exact InformationTheory.mutualInfoRV_comp_le (g := id) hm_gq.aemeasurable
            measurable_id.aemeasurable hunval_m measurable_id)
  rw [hmi_eq, InformationTheory.mutualInfoRV_def]
  let ρ := unitIntervalMeasure.map (fun x ↦ (isUpperHalf x, id x))
  let ν := InformationTheory.uniformBoolMeasure.prod unitIntervalMeasure
  have hfst : ρ.fst = InformationTheory.uniformBoolMeasure :=
    (Measure.fst_map_prodMk measurable_isUpperHalf measurable_id).trans
      map_isUpperHalf_unitIntervalMeasure
  have hsnd : ρ.snd = unitIntervalMeasure :=
    (Measure.snd_map_prodMk measurable_isUpperHalf measurable_id).trans Measure.map_id
  rw [InformationTheory.mutualInfo_def]
  change klDiv ρ (ρ.fst.prod ρ.snd) = ENNReal.ofReal (Real.log 2)
  rw [hfst, hsnd]
  let g : Bool × ℝ → ℝ≥0∞ := fun p ↦ if p.1 = isUpperHalf p.2 then 2 else 0
  have hg_m : Measurable g := Measurable.ite
    (measurableSet_eq_fun measurable_fst (measurable_isUpperHalf.comp measurable_snd))
    measurable_const measurable_const
  have hρ_eq : ρ = ν.withDensity g := by
    ext S hS
    have hSd : S = ({false} ×ˢ (Prod.mk false ⁻¹' S)) ∪ ({true} ×ˢ (Prod.mk true ⁻¹' S)) := by
      ext ⟨b, _⟩; cases b <;> simp
    have hd : Disjoint ({false} ×ˢ (Prod.mk false ⁻¹' S)) ({true} ×ˢ (Prod.mk true ⁻¹' S)) :=
      Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by rcases h1 with ⟨rfl, _⟩; simp at h2
    have hmT : MeasurableSet ({true} ×ˢ (Prod.mk true ⁻¹' S)) :=
      (measurableSet_singleton true).prod (measurable_prodMk_left hS)
    have hslice (b : Bool) : ρ ({b} ×ˢ (Prod.mk b ⁻¹' S)) =
        (ν.withDensity g) ({b} ×ˢ (Prod.mk b ⁻¹' S)) := by
      have hbS : MeasurableSet (Prod.mk b ⁻¹' S) := measurable_prodMk_left hS
      rw [Measure.map_apply (measurable_isUpperHalf.prodMk measurable_id)
          ((measurableSet_singleton b).prod hbS),
        withDensity_apply _ ((measurableSet_singleton b).prod hbS),
        ← Measure.prod_restrict {b} (Prod.mk b ⁻¹' S), lintegral_prod _ hg_m.aemeasurable]
      have hpre : (fun x : ℝ ↦ (isUpperHalf x, id x)) ⁻¹' ({b} ×ˢ (Prod.mk b ⁻¹' S)) =
          (Prod.mk b ⁻¹' S) ∩ (isUpperHalf ⁻¹' {b}) := by ext x; simp [and_comm]
      have hin (b' : Bool) : (∫⁻ y in Prod.mk b ⁻¹' S, g (b', y) ∂unitIntervalMeasure) =
          2 * unitIntervalMeasure ((Prod.mk b ⁻¹' S) ∩ (isUpperHalf ⁻¹' {b'})) := by
        rw [show (fun y : ℝ ↦ g (b', y)) = (isUpperHalf ⁻¹' {b'}).indicator (fun _ ↦ (2 : ℝ≥0∞))
            by ext y; simp [g, Set.indicator, eq_comm],
          lintegral_indicator (measurable_isUpperHalf (measurableSet_singleton b')),
          lintegral_const, Measure.restrict_restrict
            (measurable_isUpperHalf (measurableSet_singleton b')),
          Measure.restrict_apply_univ, Set.inter_comm]
      rw [hpre, lintegral_fintype, Fintype.sum_bool]
      cases b
      · simp only [hin, Measure.restrict_singleton,
          InformationTheory.uniformBoolMeasure_singleton, smul_apply,
          MeasurableSpace.measurableSet_top, Measure.dirac_apply', mem_singleton_iff,
          Bool.false_eq_true, not_false_eq_true, indicator_of_notMem, smul_eq_mul, mul_zero,
          indicator_of_mem, Pi.one_apply, mul_one, zero_add]
        rw [mul_right_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      · simp only [hin, Measure.restrict_singleton,
          InformationTheory.uniformBoolMeasure_singleton, smul_apply,
          MeasurableSpace.measurableSet_top, Measure.dirac_apply', mem_singleton_iff,
          indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, Bool.true_eq_false,
          not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
        rw [mul_right_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [hSd, measure_union hd hmT, measure_union hd hmT, hslice false, hslice true]
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac
    (hρ_eq ▸ withDensity_absolutelyContinuous ν g)]
  have hcongr : ∫⁻ p, ENNReal.ofReal (klFun (ρ.rnDeriv ν p).toReal) ∂ν =
      ∫⁻ p, ENNReal.ofReal (klFun (g p).toReal) ∂ν :=
    lintegral_congr_ae ((hρ_eq ▸ Measure.rnDeriv_withDensity ν hg_m).mono fun _ hp ↦ by
      dsimp only; rw [hp])
  let D : Set (Bool × ℝ) := {p | p.1 = isUpperHalf p.2}
  have hD_m : MeasurableSet D :=
    measurableSet_eq_fun measurable_fst (measurable_isUpperHalf.comp measurable_snd)
  have hslice_D (b : Bool) : unitIntervalMeasure (Prod.mk b ⁻¹' D) = (2 : ℝ≥0∞)⁻¹ := by
    have h := congrArg (· {b}) map_isUpperHalf_unitIntervalMeasure
    rw [Measure.map_apply measurable_isUpperHalf (measurableSet_singleton b),
      InformationTheory.uniformBoolMeasure_singleton] at h
    rw [show Prod.mk b ⁻¹' D = isUpperHalf ⁻¹' {b} by ext x; simp [D, eq_comm]]
    exact h
  have hνD : ν D = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_apply hD_m, lintegral_fintype, Fintype.sum_bool, hslice_D false,
      hslice_D true, InformationTheory.uniformBoolMeasure_singleton,
      InformationTheory.uniformBoolMeasure_singleton, ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hνDc : ν Dᶜ = (2 : ℝ≥0∞)⁻¹ := by
    rw [prob_compl_eq_one_sub hD_m, hνD]
    exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
      ENNReal.inv_two_add_inv_two.symm
  rw [hcongr, show (fun p ↦ ENNReal.ofReal (klFun (g p).toReal)) = fun p ↦
      D.indicator (fun _ ↦ ENNReal.ofReal (klFun 2)) p +
        Dᶜ.indicator (fun _ ↦ ENNReal.ofReal (klFun 0)) p by
        ext p; by_cases hp : p ∈ D
        · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
          simp [g, show p.1 = isUpperHalf p.2 from hp]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp)]
          simp [g, show p.1 ≠ isUpperHalf p.2 from hp],
    lintegral_add_left (measurable_const.indicator hD_m), lintegral_indicator hD_m,
    lintegral_indicator hD_m.compl, lintegral_const, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, hνD, hνDc, klFun_apply, klFun_zero,
    ENNReal.ofReal_one, one_mul]
  have hkl2_nn : 0 ≤ 2 * Real.log 2 + 1 - 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div],
    ← ENNReal.ofReal_mul hkl2_nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end GeometricCompression

/-! ### 2. Lossy Convolution KL Bounds and Category-Dependent Gaussian Priors -/

section LossyConvolutionAndCDVIB

/-- Relative entropy is subadditive under independent additive convolution: for probability measures
`P₁, P₂, Q₁, Q₂` on a measurable additive magma,
`D_KL((P₁ * P₂) ‖ (Q₁ * Q₂)) ≤ D_KL(P₁ ‖ Q₁) + D_KL(P₂ ‖ Q₂)`. -/
theorem klDiv_conv_le {G : Type*} [Add G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (P₁ P₂ Q₁ Q₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    klDiv ((P₁.prod P₂).map (fun uv ↦ uv.1 + uv.2))
        ((Q₁.prod Q₂).map (fun uv ↦ uv.1 + uv.2)) ≤
      klDiv P₁ Q₁ + klDiv P₂ Q₂ :=
  (InformationTheory.klDiv_map_le (P₁.prod P₂) (Q₁.prod Q₂) measurable_add).trans_eq
    (TauCeti.klDiv_prod_prod (μ := P₁) (ν := Q₁) (μ' := P₂) (ν' := Q₂))

/-- Diagonal multivariate Gaussian measure $\mathcal{N}(\mu, \mathrm{diag}(v))$ on `Fin m → ℝ`. -/
def diagGaussianMeasure {m : ℕ} (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) : Measure (Fin m → ℝ) :=
  Measure.pi fun j : Fin m ↦ gaussianReal (μ j) (v j)

theorem diagGaussianMeasure_def {m : ℕ} (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) :
    diagGaussianMeasure μ v = Measure.pi fun j : Fin m ↦ gaussianReal (μ j) (v j) := by rfl

instance {m : ℕ} (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) :
    IsProbabilityMeasure (diagGaussianMeasure μ v) := by
  dsimp [diagGaussianMeasure]; infer_instance

/-- Additive convolution of two independent diagonal Gaussian measures on `Fin m → ℝ` adds their
means and variances coordinatewise. -/
theorem conv_diagGaussianMeasure {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) (v₁ v₂ : Fin m → ℝ≥0) :
    ((diagGaussianMeasure μ₁ v₁).prod (diagGaussianMeasure μ₂ v₂)).map (fun uv ↦ uv.1 + uv.2) =
      diagGaussianMeasure (μ₁ + μ₂) (v₁ + v₂) := by
  let e : ((Fin m → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin m → ℝ × ℝ) :=
    { toFun := fun uv j ↦ (uv.1 j, uv.2 j)
      invFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun j ↦
        measurable_fst.comp (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)) }
  have hzip : ((diagGaussianMeasure μ₁ v₁).prod (diagGaussianMeasure μ₂ v₂)) =
      (Measure.pi fun j : Fin m ↦ (gaussianReal (μ₁ j) (v₁ j)).prod
        (gaussianReal (μ₂ j) (v₂ j))).map e.symm := by
    refine Measure.ext_prod_pi fun S hS s₂ hs₂ ↦ ?_
    let M₁ := (diagGaussianMeasure μ₁ v₁).prod (diagGaussianMeasure μ₂ v₂)
    let M₂ := (Measure.pi fun j : Fin m ↦ (gaussianReal (μ₁ j) (v₁ j)).prod
      (gaussianReal (μ₂ j) (v₂ j))).map e.symm
    have hbox : ((M₁.restrict (Set.univ ×ˢ Set.univ.pi s₂)).map Prod.fst) =
        ((M₂.restrict (Set.univ ×ˢ Set.univ.pi s₂)).map Prod.fst) := by
      refine Measure.ext_pi fun s₁ hs₁ ↦ ?_
      have hm1 : MeasurableSet (Set.univ.pi s₁) := MeasurableSet.univ_pi hs₁
      have hm2 : MeasurableSet (Set.univ.pi s₂) := MeasurableSet.univ_pi hs₂
      rw [Measure.map_apply measurable_fst hm1, Measure.map_apply measurable_fst hm1,
        Measure.restrict_apply (measurable_fst hm1), Measure.restrict_apply (measurable_fst hm1),
        show Prod.fst ⁻¹' Set.univ.pi s₁ ∩ (Set.univ ×ˢ Set.univ.pi s₂) =
          Set.univ.pi s₁ ×ˢ Set.univ.pi s₂ by ext ⟨u, v⟩; simp,
        Measure.prod_prod, diagGaussianMeasure_def, diagGaussianMeasure_def,
        Measure.pi_pi, Measure.pi_pi,
        Measure.map_apply e.symm.measurable (hm1.prod hm2),
        show e.symm ⁻¹' (Set.univ.pi s₁ ×ˢ Set.univ.pi s₂) =
          Set.univ.pi (fun j ↦ s₁ j ×ˢ s₂ j) by ext f; simp [e, forall_and],
        Measure.pi_pi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (Measure.prod_prod (s₁ j) (s₂ j)).symm
    have heval := congrArg (· S) hbox
    rw [Measure.map_apply measurable_fst hS, Measure.map_apply measurable_fst hS,
      Measure.restrict_apply (measurable_fst hS), Measure.restrict_apply (measurable_fst hS),
      show Prod.fst ⁻¹' S ∩ (Set.univ ×ˢ Set.univ.pi s₂) = S ×ˢ Set.univ.pi s₂ by
        ext ⟨u, v⟩; simp] at heval
    exact heval
  rw [hzip, Measure.map_map measurable_add e.symm.measurable,
    show ((fun uv : (Fin m → ℝ) × (Fin m → ℝ) ↦ uv.1 + uv.2) ∘ e.symm) =
      fun f : Fin m → ℝ × ℝ ↦ fun j : Fin m ↦ (f j).1 + (f j).2 from rfl,
    Measure.pi_map_pi fun _ ↦ measurable_add.aemeasurable, diagGaussianMeasure_def]
  congr 1; funext j
  change (gaussianReal (μ₁ j) (v₁ j)) ∗ (gaussianReal (μ₂ j) (v₂ j)) =
    gaussianReal ((μ₁ + μ₂) j) ((v₁ + v₂) j)
  exact gaussianReal_conv_gaussianReal

/-- Lossy CDVIB regularizer upper bound: decomposing $\hat{U} = \hat{U}_1 + \hat{U}_2$ with
independent $\hat{U}_1 \sim \mathcal{N}(\mu_x, I_m)$ and
$\hat{U}_2 \sim \mathcal{N}(0, \mathrm{diag}(v_x))$ bounds the perturbed latent KL divergence
against $Q_1 * Q_2$ by the sum of the mean-channel and variance-channel KL divergences. -/
theorem klDiv_lossyCDVIB_le {m : ℕ} (μx : Fin m → ℝ) (vx : Fin m → ℝ≥0)
    (Q₁ Q₂ : Measure (Fin m → ℝ)) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    klDiv (diagGaussianMeasure μx (1 + vx))
        ((Q₁.prod Q₂).map (fun uv ↦ uv.1 + uv.2)) ≤
      klDiv (diagGaussianMeasure μx 1) Q₁ + klDiv (diagGaussianMeasure 0 vx) Q₂ := by
  have hconv : ((diagGaussianMeasure μx 1).prod (diagGaussianMeasure 0 vx)).map
      (fun uv ↦ uv.1 + uv.2) = diagGaussianMeasure μx (1 + vx) := by
    simpa using conv_diagGaussianMeasure μx 0 (1 : Fin m → ℝ≥0) vx
  rw [← hconv]
  exact klDiv_conv_le _ _ Q₁ Q₂

/-- Closed-form evaluation of the two-channel Lossy CDVIB upper bound against category-center priors
$Q_1 = \mathcal{N}(\bar{\mu}, I_m)$ and $Q_2 = \mathcal{N}(0, \mathrm{diag}(\bar{v}))$. -/
theorem klDiv_lossyCDVIB_closed_form {m : ℕ} (μx μbar : Fin m → ℝ) {vx vbar : Fin m → ℝ≥0}
    (hvx : ∀ j, vx j ≠ 0) (hvbar : ∀ j, vbar j ≠ 0) :
    klDiv (diagGaussianMeasure μx 1) (diagGaussianMeasure μbar 1) +
        klDiv (diagGaussianMeasure 0 vx) (diagGaussianMeasure 0 vbar) =
      ENNReal.ofReal (2⁻¹ * ∑ j : Fin m, (μx j - μbar j) ^ 2) +
        ENNReal.ofReal (2⁻¹ * ∑ j : Fin m,
          (Real.log ((vbar j : ℝ) / vx j) + (vx j : ℝ) / vbar j - 1)) := by
  have h1 : ∀ j : Fin m, (1 : Fin m → ℝ≥0) j ≠ 0 := fun _ ↦ one_ne_zero
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def, diagGaussianMeasure_def,
    diagGaussianMeasure_def, InformationTheory.klDiv_pi_gaussianReal μx μbar h1 h1,
    InformationTheory.klDiv_pi_gaussianReal 0 0 hvx hvbar]
  congr 2
  · simp
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp

/-- Empirical category-`k` mean $\bar{\mu}_k \in \mathbb{R}^m$ of encoder mean vectors
`φ (x2n r) we` across all indices `r : Fin (2 * n)` with label `y2n r = k`. -/
def cdvibCategoryMean {X We : Type*} {n K m : ℕ} (φ : X → We → Fin m → ℝ)
    (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We) (k : Fin K) (j : Fin m) : ℝ :=
  ((Finset.univ.filter (fun r : Fin (2 * n) ↦ y2n r = k)).card : ℝ)⁻¹ *
    ∑ r : Fin (2 * n), if y2n r = k then φ (x2n r) we j else 0

theorem cdvibCategoryMean_def {X We : Type*} {n K m : ℕ} (φ : X → We → Fin m → ℝ)
    (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We) (k : Fin K) (j : Fin m) :
    cdvibCategoryMean φ y2n x2n we k j =
      ((Finset.univ.filter (fun r : Fin (2 * n) ↦ y2n r = k)).card : ℝ)⁻¹ *
        ∑ r : Fin (2 * n), if y2n r = k then φ (x2n r) we j else 0 := by rfl

private lemma measurable_diagGaussianMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Ω → Fin m → ℝ} (hf : Measurable f) (v : Fin m → ℝ≥0) :
    Measurable fun ω ↦ diagGaussianMeasure (f ω) v := by
  let ν : Fin m → Ω → ProbabilityMeasure ℝ :=
    fun j ω ↦ ⟨gaussianReal (f ω j) (v j), inferInstance⟩
  have hm := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν fun j ↦
    (measurable_gaussianReal.comp (((measurable_pi_apply j).comp hf).prodMk
      measurable_const)).subtype_mk
  rwa [show (fun ω ↦ (ProbabilityMeasure.pi fun j ↦ ν j ω).toMeasure) =
    fun ω ↦ diagGaussianMeasure (f ω) v from funext fun _ ↦ ProbabilityMeasure.toMeasure_pi _] at hm

private lemma measurable_cdvibCategoryMean {X We : Type*} [MeasurableSpace X] [MeasurableSpace We]
    {n K m : ℕ} {φ : X → We → Fin m → ℝ} (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (k : Fin K) :
    Measurable fun p : (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We) ↦
      cdvibCategoryMean φ p.1 p.2.1 p.2.2 k := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hm_card : Measurable fun p : (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We) ↦
      ((Finset.univ.filter (fun r : Fin (2 * n) ↦ p.1 r = k)).card : ℝ)⁻¹ :=
    (measurable_of_countable fun y2n : Fin (2 * n) → Fin K ↦
      ((Finset.univ.filter (fun r : Fin (2 * n) ↦ y2n r = k)).card : ℝ)⁻¹).comp measurable_fst
  refine hm_card.mul (Finset.measurable_sum _ fun r _ ↦ ?_)
  have harg : Measurable fun p : (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We) ↦
      ((p.2.1 r, p.2.2) : X × We) :=
    ((measurable_pi_apply r).comp measurable_snd.fst).prodMk measurable_snd.snd
  exact Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_fst) measurable_const)
    ((measurable_pi_apply j).comp (hφ.comp harg))
    measurable_const

/-- Category-dependent ($M = 1$) diagonal Gaussian conditional prior
$\mathbf{Q}(U^{2n} \mid Y^{2n}, X^{2n}, W_e) = \bigotimes_{i = 1}^{2n}
\mathcal{N}(\bar{\mu}_{Y_i}, \mathrm{diag}(v))$ on `Fin (2 * n) → Fin m → ℝ`. -/
def cdvibPrior {X We : Type*} [MeasurableSpace X] [MeasurableSpace We] {n K m : ℕ}
    (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (v : Fin m → ℝ≥0) :
    Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) (Fin (2 * n) → Fin m → ℝ) where
  toFun p := Measure.pi fun i : Fin (2 * n) ↦
    diagGaussianMeasure (cdvibCategoryMean φ p.1 p.2.1 p.2.2 (p.1 i)) v
  measurable' := by
    let ν : Fin (2 * n) → ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We)) →
        ProbabilityMeasure (Fin m → ℝ) :=
      fun i p ↦ ⟨diagGaussianMeasure (cdvibCategoryMean φ p.1 p.2.1 p.2.2 (p.1 i)) v,
        inferInstance⟩
    have hm_coord : ∀ i : Fin (2 * n), Measurable fun p :
        (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We) ↦
          cdvibCategoryMean φ p.1 p.2.1 p.2.2 (p.1 i) := fun i ↦ by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      have heq : (fun p : (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We) ↦
          cdvibCategoryMean φ p.1 p.2.1 p.2.2 (p.1 i) j) =
          fun p ↦ ∑ k : Fin K,
            if p.1 i = k then cdvibCategoryMean φ p.1 p.2.1 p.2.2 k j else 0 := by
        ext p; simp
      rw [heq]
      refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
        ((measurable_pi_apply j).comp (measurable_cdvibCategoryMean hφ k)) measurable_const
    have hm := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν fun i ↦
      (measurable_diagGaussianMeasure (hm_coord i) v).subtype_mk
    rwa [show (fun p ↦ (ProbabilityMeasure.pi fun i ↦ ν i p).toMeasure) =
      fun p : (Fin (2 * n) → Fin K) × ((Fin (2 * n) → X) × We) ↦
        Measure.pi fun i : Fin (2 * n) ↦
          diagGaussianMeasure (cdvibCategoryMean φ p.1 p.2.1 p.2.2 (p.1 i)) v from
      funext fun _ ↦ ProbabilityMeasure.toMeasure_pi _] at hm

@[simp, grind =] theorem cdvibPrior_apply {X We : Type*} [MeasurableSpace X] [MeasurableSpace We]
    {n K m : ℕ} (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (v : Fin m → ℝ≥0) (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We) :
    cdvibPrior φ hφ v (y2n, (x2n, we)) =
      Measure.pi fun i : Fin (2 * n) ↦
        diagGaussianMeasure (cdvibCategoryMean φ y2n x2n we (y2n i)) v := by rfl

instance {X We : Type*} [MeasurableSpace X] [MeasurableSpace We] {n K m : ℕ}
    (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (v : Fin m → ℝ≥0) : IsMarkovKernel (cdvibPrior (n := n) (K := K) φ hφ v) :=
  ⟨fun p ↦ by rcases p with ⟨_, _, _⟩; rw [cdvibPrior_apply]; infer_instance⟩

/-- `cdvibPrior` is unconditionally Type-III symmetric for every measurable feature map `φ` and
variance vector `v`. -/
theorem isTypeIIISymmetric_cdvibPrior {X We : Type*} [MeasurableSpace X] [MeasurableSpace We]
    {n K m : ℕ} (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (v : Fin m → ℝ≥0) : IsTypeIIISymmetric (cdvibPrior (n := n) (K := K) φ hφ v) := by
  rw [isTypeIIISymmetric_def]
  intro σ y2n ⟨x2n, we⟩ hσ
  rw [cdvibPrior_apply, map_permuteVec_pi]
  congr 1; funext i; simp only [permuteVec_apply]; rw [← hσ i]

/-- Diagonal Gaussian encoder kernel $(x, w_e) \mapsto
\mathcal{N}(\varphi(x, w_e), \mathrm{diag}(v))$ on `Fin m → ℝ`. -/
def diagGaussianEncoder {X We : Type*} [MeasurableSpace X] [MeasurableSpace We] {m : ℕ}
    (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (v : Fin m → ℝ≥0) : Kernel (X × We) (Fin m → ℝ) where
  toFun p := diagGaussianMeasure (φ p.1 p.2) v
  measurable' := measurable_diagGaussianMeasure hφ v

@[simp, grind =] theorem diagGaussianEncoder_apply {X We : Type*} [MeasurableSpace X]
    [MeasurableSpace We] {m : ℕ} (φ : X → We → Fin m → ℝ)
    (hφ : Measurable fun p : X × We ↦ φ p.1 p.2) (v : Fin m → ℝ≥0) (x : X) (we : We) :
    diagGaussianEncoder φ hφ v (x, we) = diagGaussianMeasure (φ x we) v := by rfl

instance {X We : Type*} [MeasurableSpace X] [MeasurableSpace We] {m : ℕ}
    (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    (v : Fin m → ℝ≥0) : IsMarkovKernel (diagGaussianEncoder φ hφ v) :=
  ⟨fun p ↦ by rcases p with ⟨_, _⟩; rw [diagGaussianEncoder_apply]; infer_instance⟩

private lemma klDiv_encVecKernel_cdvibPrior_eq {X We : Type*} [MeasurableSpace X]
    [MeasurableSpace We] {n K m : ℕ} (φ : X → We → Fin m → ℝ)
    (hφ : Measurable fun p : X × We ↦ φ p.1 p.2) {v : Fin m → ℝ≥0} (hv : ∀ j, v j ≠ 0)
    (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We) :
    klDiv (encVecKernel (diagGaussianEncoder φ hφ v) (x2n, we))
        (cdvibPrior φ hφ v (y2n, (x2n, we))) =
      ∑ i : Fin (2 * n), ENNReal.ofReal
        (2⁻¹ * ∑ j : Fin m,
          (φ (x2n i) we j - cdvibCategoryMean φ y2n x2n we (y2n i) j) ^ 2 / v j) := by
  rw [encVecKernel_apply, cdvibPrior_apply, InformationTheory.klDiv_pi_eq_multiInfo_add_sum,
    InformationTheory.multiInfo_pi, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval (fun r ↦ diagGaussianEncoder φ hφ v (x2n r, we)) i).map_eq,
    diagGaussianEncoder_apply, diagGaussianMeasure_def, diagGaussianMeasure_def,
    InformationTheory.klDiv_pi_gaussianReal _ _ hv hv]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvj : (v j : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hv j)
  rw [div_self hvj, Real.log_one, zero_add]; field_simp [hvj]; ring

/-- Pointwise latent KL divergence between `diagGaussianEncoder φ hφ v` and `cdvibPrior φ hφ v` is
finite whenever every coordinate variance `v j` is nonzero. -/
theorem klDiv_encVecKernel_cdvibPrior_ne_top {X We : Type*} [MeasurableSpace X]
    [MeasurableSpace We] {n K m : ℕ} (φ : X → We → Fin m → ℝ)
    (hφ : Measurable fun p : X × We ↦ φ p.1 p.2) {v : Fin m → ℝ≥0} (hv : ∀ j, v j ≠ 0)
    (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We) :
    klDiv (encVecKernel (diagGaussianEncoder φ hφ v) (x2n, we))
      (cdvibPrior φ hφ v (y2n, (x2n, we))) ≠ ⊤ := by
  rw [klDiv_encVecKernel_cdvibPrior_eq φ hφ hv]
  exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne

/-- When `φ` is bounded (`|φ x we j| ≤ M`) and `∀ j, v j ≠ 0`, the expected latent KL divergence
`expectedLatentKL μ alghat (diagGaussianEncoder φ hφ v) (cdvibPrior φ hφ v)` is strictly finite. -/
theorem expectedLatentKL_cdvibPrior_lt_top {X We : Type*} [MeasurableSpace X] [MeasurableSpace We]
    {n K m : ℕ} (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alghat : Kernel (Fin n → X × Fin K) We) [IsMarkovKernel alghat]
    (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    {M : ℝ} (hM0 : 0 ≤ M) (hφ_bdd : ∀ x we j, |φ x we j| ≤ M)
    {v : Fin m → ℝ≥0} (hv : ∀ j, v j ≠ 0) :
    expectedLatentKL μ alghat (diagGaussianEncoder φ hφ v) (cdvibPrior φ hφ v) < ⊤ := by
  have hmean_bdd : ∀ (y2n : Fin (2 * n) → Fin K) (x2n : Fin (2 * n) → X) (we : We)
      (k : Fin K) (j : Fin m), |cdvibCategoryMean φ y2n x2n we k j| ≤ M := fun y2n x2n we k j ↦ by
    rw [cdvibCategoryMean_def]
    let S := Finset.univ.filter (fun r : Fin (2 * n) ↦ y2n r = k)
    rcases eq_or_ne S.card 0 with h0 | hpos
    · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
      have hsum0 : (∑ r : Fin (2 * n), if y2n r = k then φ (x2n r) we j else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have : y2n r ≠ k := fun hr ↦ Finset.notMem_empty r (hemp ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, hr⟩)
          simp [this]
      change |(S.card : ℝ)⁻¹ * _| ≤ M; rw [h0, hsum0]; simpa using hM0
    · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)
      have hsum_eq : (∑ r : Fin (2 * n), if y2n r = k then φ (x2n r) we j else 0) =
          ∑ r ∈ S, φ (x2n r) we j := by
        rw [← Finset.sum_filter]
      change |(S.card : ℝ)⁻¹ * _| ≤ M
      rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos), inv_mul_le_iff₀ hcard_pos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun r _ ↦ hφ_bdd (x2n r) we j).trans_eq (by simp [nsmul_eq_mul]))
  let C : ℝ≥0∞ := ∑ _i : Fin (2 * n),
    ENNReal.ofReal (2⁻¹ * ∑ j : Fin m, (2 * M) ^ 2 / v j)
  have hC_lt : C < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  refine (le_trans ?_ (by simp [C] :
      (∫⁻ _, C ∂(ghostTrainModelMeasure μ alghat)) ≤ C)).trans_lt hC_lt
  rw [expectedLatentKL_def]
  refine lintegral_mono fun q ↦ ?_
  rw [klDiv_encVecKernel_cdvibPrior_eq φ hφ hv]
  refine Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
  refine div_le_div_of_nonneg_right ?_ (NNReal.coe_nonneg _)
  let x2n : Fin (2 * n) → X := concatVec (fun r ↦ (q.2.1 r).1) (fun r ↦ (q.1 r).1)
  let y2n : Fin (2 * n) → Fin K := concatVec (fun r ↦ (q.2.1 r).2) (fun r ↦ (q.1 r).2)
  have habs : |φ (x2n i) q.2.2 j - cdvibCategoryMean φ y2n x2n q.2.2 (y2n i) j| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hφ_bdd (x2n i) q.2.2 j, hmean_bdd y2n x2n q.2.2 (y2n i) j])
  exact sq_le_sq.mpr (by
    change |φ (x2n i) q.2.2 j - cdvibCategoryMean φ y2n x2n q.2.2 (y2n i) j| ≤ |2 * M|
    exact habs.trans (le_abs_self _))

private lemma measurable_cdvibCategoryMean_eval {Ω X We : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace We] {n K m : ℕ}
    {φ : X → We → Fin m → ℝ} (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    {fy : Ω → Fin (2 * n) → Fin K} (hy : Measurable fy)
    {fx : Ω → Fin (2 * n) → X} (hx : Measurable fx)
    {fwe : Ω → We} (hwe : Measurable fwe)
    {fk : Ω → Fin K} (hk : Measurable fk) (j : Fin m) :
    Measurable fun ω ↦ cdvibCategoryMean φ (fy ω) (fx ω) (fwe ω) (fk ω) j := by
  have heq : (fun ω ↦ cdvibCategoryMean φ (fy ω) (fx ω) (fwe ω) (fk ω) j) =
      fun ω ↦ ∑ k : Fin K, if fk ω = k then
        cdvibCategoryMean φ (fy ω) (fx ω) (fwe ω) k j else 0 := by ext ω; simp
  rw [heq]
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite
    (measurableSet_eq_fun hk measurable_const)
    ((measurable_pi_apply j).comp ((measurable_cdvibCategoryMean hφ k).comp
      (hy.prodMk (hx.prodMk hwe))))
    measurable_const

private lemma measurable_klDiv_cdvibPrior {X We : Type*} [MeasurableSpace X] [MeasurableSpace We]
    {n K m : ℕ} (φ : X → We → Fin m → ℝ) (hφ : Measurable fun p : X × We ↦ φ p.1 p.2)
    {v : Fin m → ℝ≥0} (hv : ∀ j, v j ≠ 0) :
    Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      klDiv (encVecKernel (diagGaussianEncoder φ hφ v)
          (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2))
        (cdvibPrior φ hφ v (concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2),
          (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2))) := by
  let fx2n : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) → Fin (2 * n) → X :=
    fun q ↦ concatVec (fun r ↦ (q.2.1 r).1) (fun r ↦ (q.1 r).1)
  let fy2n : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) → Fin (2 * n) → Fin K :=
    fun q ↦ concatVec (fun r ↦ (q.2.1 r).2) (fun r ↦ (q.1 r).2)
  have heq : (fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      klDiv (encVecKernel (diagGaussianEncoder φ hφ v) (fx2n q, q.2.2))
        (cdvibPrior φ hφ v (fy2n q, (fx2n q, q.2.2)))) =
      fun q ↦ ∑ i : Fin (2 * n), ENNReal.ofReal (2⁻¹ * ∑ j : Fin m,
        (φ (fx2n q i) q.2.2 j -
          cdvibCategoryMean φ (fy2n q) (fx2n q) q.2.2 (fy2n q i) j) ^ 2 / v j) :=
    funext fun q ↦ klDiv_encVecKernel_cdvibPrior_eq φ hφ hv _ _ _
  change Measurable fun q ↦
    klDiv (encVecKernel (diagGaussianEncoder φ hφ v) (fx2n q, q.2.2))
      (cdvibPrior φ hφ v (fy2n q, (fx2n q, q.2.2)))
  rw [heq]
  have hfx1 : Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      fun r : Fin n ↦ (q.2.1 r).1 :=
    measurable_pi_iff.mpr fun r ↦
      measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd.fst)
  have hfx2 : Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      fun r : Fin n ↦ (q.1 r).1 :=
    measurable_pi_iff.mpr fun r ↦ measurable_fst.comp ((measurable_pi_apply r).comp measurable_fst)
  have hfy1 : Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      fun r : Fin n ↦ (q.2.1 r).2 :=
    measurable_pi_iff.mpr fun r ↦
      measurable_snd.comp ((measurable_pi_apply r).comp measurable_snd.fst)
  have hfy2 : Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      fun r : Fin n ↦ (q.1 r).2 :=
    measurable_pi_iff.mpr fun r ↦ measurable_snd.comp ((measurable_pi_apply r).comp measurable_fst)
  have hx2n : Measurable fx2n := measurable_concatVec.comp (hfx1.prodMk hfx2)
  have hy2n : Measurable fy2n := measurable_concatVec.comp (hfy1.prodMk hfy2)
  refine Finset.measurable_sum _ fun i _ ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
  have hm1 : Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      φ (fx2n q i) q.2.2 j :=
    (measurable_pi_apply j).comp (hφ.comp (((measurable_pi_apply i).comp hx2n).prodMk
      measurable_snd.snd))
  have hm2 : Measurable fun q : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × We) ↦
      cdvibCategoryMean φ (fy2n q) (fx2n q) q.2.2 (fy2n q i) j :=
    measurable_cdvibCategoryMean_eval hφ hy2n hx2n measurable_snd.snd
      ((measurable_pi_apply i).comp hy2n) j
  exact ((hm1.sub hm2).pow_const 2).div_const _

/-- Intended-domain continuous $\mathbb{R}^m$ witness: for any input dimension `d ≥ 1`, latent
dimension `m ≥ 1`, class count `K ≥ 2`, and sample size `n ≥ 1`, there exist a nontrivial data
distribution `μ` on `(Fin d → ℝ) × Fin K`, a nontrivial stochastic learning algorithm `alg` on
`ℝ × ℝ`, a continuous diagonal Gaussian encoder `enc` into `Fin m → ℝ`, a threshold decoder `dec`,
and the Type-III symmetric category-dependent Gaussian prior `Q = cdvibPrior` such that
`expectedLatentKL < ⊤` and both the real-valued in-expectation generalization bound and the
real-valued high-probability tail bound hold simultaneously. -/
theorem exists_continuous_cdvib_gen_and_tail_bounds {d m K n : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hK : 2 ≤ K) (hn : 0 < n) :
    ∃ (μ : Measure ((Fin d → ℝ) × Fin K))
      (alg : Kernel (Fin n → (Fin d → ℝ) × Fin K) (ℝ × ℝ))
      (enc : Kernel ((Fin d → ℝ) × ℝ) (Fin m → ℝ))
      (dec : Kernel ((Fin m → ℝ) × ℝ) (Fin K))
      (Q : Kernel ((Fin (2 * n) → Fin K) × ((Fin (2 * n) → Fin d → ℝ) × ℝ))
        (Fin (2 * n) → Fin m → ℝ)),
      ∃ (_ : IsProbabilityMeasure μ) (_ : IsMarkovKernel alg)
        (_ : IsMarkovKernel enc) (_ : IsMarkovKernel dec) (_ : IsMarkovKernel Q),
      IsTypeIIISymmetric Q ∧
      expectedLatentKL μ (alg.map Prod.fst) enc Q < ⊤ ∧
      (∫ sw, twoStepGenError μ enc dec sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
        2 * √((2 * (expectedLatentKL μ (alg.map Prod.fst) enc Q).toReal + ((K : ℝ) + 2)) /
          (n : ℝ))) ∧
      (∀ {lam δ : ℝ}, 0 < lam → 0 < δ →
        1 - δ ≤ (ghostTrainModelMeasure μ alg).real
          {p | twoStepGenError μ enc dec p.2.1 p.2.2 ≤
            ((klDiv (encVecKernel enc
                (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
              (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
                (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))).toReal +
              (((K : ℝ) + 2) / 2 + Real.log (2 / δ))) / lam +
              (2 * lam / (n : ℝ) + √(Real.log (2 / δ) / (n : ℝ)))}) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let j₀ : Fin m := ⟨0, hm⟩
  let c₀ : Fin K := ⟨0, by omega⟩
  let c₁ : Fin K := ⟨1, by omega⟩
  let μY : Measure (Fin K) := (2⁻¹ : ℝ≥0) • Measure.dirac c₀ + (2⁻¹ : ℝ≥0) • Measure.dirac c₁
  have hμY_prob : IsProbabilityMeasure μY := ⟨by
    simp [μY, ENNReal.smul_def, ENNReal.inv_two_add_inv_two]⟩
  let μ : Measure ((Fin d → ℝ) × Fin K) :=
    (diagGaussianMeasure (m := d) 0 1).prod μY
  let fAlg : (Fin n → (Fin d → ℝ) × Fin K) → ℝ := fun s ↦ (s ⟨0, hn⟩).1 i₀
  have hfAlg : Measurable fAlg := (measurable_pi_apply i₀).comp
    (measurable_fst.comp (measurable_pi_apply (⟨0, hn⟩ : Fin n)))
  let κ₁ : Kernel (Fin n → (Fin d → ℝ) × Fin K) ℝ :=
    ⟨fun s ↦ gaussianReal (fAlg s) 1, measurable_gaussianReal.comp (hfAlg.prodMk measurable_const)⟩
  have hκ₁ : IsMarkovKernel κ₁ :=
    ⟨fun s ↦ by change IsProbabilityMeasure (gaussianReal (fAlg s) 1); infer_instance⟩
  let κ₂ : Kernel (Fin n → (Fin d → ℝ) × Fin K) ℝ := Kernel.const _ (gaussianReal 0 1)
  let alg : Kernel (Fin n → (Fin d → ℝ) × Fin K) (ℝ × ℝ) := κ₁ ×ₖ κ₂
  have halg : IsMarkovKernel alg := inferInstance
  let φ : (Fin d → ℝ) → ℝ → Fin m → ℝ := fun x we _ ↦ max (-1) (min 1 (x i₀ + we))
  have hφ : Measurable fun p : (Fin d → ℝ) × ℝ ↦ φ p.1 p.2 :=
    measurable_pi_iff.mpr fun _ ↦ measurable_const.max
      (measurable_const.min (((measurable_pi_apply i₀).comp measurable_fst).add measurable_snd))
  have hφ_bdd : ∀ x we j, |φ x we j| ≤ 1 := fun x we _ ↦ abs_le.mpr
    ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩
  let v : Fin m → ℝ≥0 := fun _ ↦ 1
  have hv : ∀ j : Fin m, v j ≠ 0 := fun _ ↦ one_ne_zero
  let enc := diagGaussianEncoder φ hφ v
  let dec : Kernel ((Fin m → ℝ) × ℝ) (Fin K) :=
    Kernel.deterministic (fun uw ↦ if uw.1 j₀ + uw.2 < 0 then c₀ else c₁)
      (Measurable.ite (measurableSet_lt
        (((measurable_pi_apply j₀).comp measurable_fst).add measurable_snd) measurable_const)
        measurable_const measurable_const)
  let Q := cdvibPrior (n := n) (K := K) φ hφ v
  have hQ_sym : IsTypeIIISymmetric Q := isTypeIIISymmetric_cdvibPrior φ hφ v
  let alghat := alg.map Prod.fst
  have halghat : IsMarkovKernel alghat := Kernel.IsMarkovKernel.map alg measurable_fst
  have hkl_lt : expectedLatentKL μ alghat enc Q < ⊤ :=
    expectedLatentKL_cdvibPrior_lt_top μ alghat φ hφ zero_le_one hφ_bdd hv
  refine ⟨μ, alg, enc, dec, Q, inferInstance, halg, inferInstance, inferInstance, inferInstance,
    hQ_sym, hkl_lt, ?_, fun hlam hδ ↦
      representation_tail_bound_part_ii_real μ alg enc dec hQ_sym hn hlam hδ
        (fun s s' we ↦ klDiv_encVecKernel_cdvibPrior_ne_top φ hφ hv _ _ we)⟩
  have hkl_eq : (∫⁻ p, klDiv
        (encVecKernel enc (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1))
        (Q (concatVec (fun i ↦ (p.2.1 i).2) (fun i ↦ (p.1 i).2),
          (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2.1)))
        ∂(ghostTrainModelMeasure μ alg)) = expectedLatentKL μ alghat enc Q := by
    have hmap_ghost : (ghostTrainModelMeasure μ alg).map
        (fun p ↦ (p.1, (p.2.1, p.2.2.1))) = ghostTrainModelMeasure μ alghat := by
      have hmap_tm : (trainModelMeasure μ alg).map (Prod.map id Prod.fst) =
          trainModelMeasure μ alghat := by
        rw [trainModelMeasure_def, trainModelMeasure_def]
        ext S hS
        rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hS,
          Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hS),
          Measure.compProd_apply hS]
        refine lintegral_congr fun s ↦ ?_
        rw [Kernel.map_apply _ measurable_fst, Measure.map_apply measurable_fst
          (measurable_prodMk_left hS)]
        rfl
      have hfn : (fun p : (Fin n → (Fin d → ℝ) × Fin K) ×
            ((Fin n → (Fin d → ℝ) × Fin K) × (ℝ × ℝ)) ↦ (p.1, (p.2.1, p.2.2.1))) =
          Prod.map id (Prod.map id Prod.fst) := rfl
      rw [ghostTrainModelMeasure_def, ghostTrainModelMeasure_def, ← hmap_tm, hfn,
        ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap measurable_fst),
        Measure.map_id]
    have hm_map : Measurable (fun p : (Fin n → (Fin d → ℝ) × Fin K) ×
        ((Fin n → (Fin d → ℝ) × Fin K) × (ℝ × ℝ)) ↦ (p.1, (p.2.1, p.2.2.1))) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
    rw [expectedLatentKL_def, ← hmap_ghost, lintegral_map (measurable_klDiv_cdvibPrior φ hφ hv)
      hm_map]
  have hle := twoStepGenError_expectation_le μ alg enc dec hQ_sym hn
  rw [hkl_eq] at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := (expectedLatentKL μ alghat enc Q).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hrhs : (2 : EReal) * (((2 * expectedLatentKL μ alghat enc Q + ENNReal.ofReal ((K : ℝ) + 2)) /
        ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) : ℝ≥0∞) =
      ((2 * √((2 * b + ((K : ℝ) + 2)) / (n : ℝ)) : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_toReal hkl_lt.ne, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_div_of_pos hn_pos,
      ENNReal.ofReal_rpow_of_pos (div_pos (by positivity) hn_pos),
      ← Real.sqrt_eq_rpow, EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
      show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.mp (hle.trans_eq hrhs)

end LossyConvolutionAndCDVIB

end Papers.arxiv_2402_03254
