module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Papers.arxiv_2405_18341.StepAndRDS

import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Lebesgue-Stieltjes Measures, Discontinuity Sets, and Alpha-Measure Zero

This module constructs the canonical Borel Lebesgue-Stieltjes measure `stieltjesMeasureMono` and
signed measure `stieltjesVectorMeasure` on `[a, b] ⊆ ℝ`, proves agreement with `rdsStepIntegral`
on step functions, defines `discontSet` and `HasAlphaMeasureZero`, and proves the common-jump
counterexample `heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero`, following Sections 1,
7, and 9 of David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.stieltjesMeasureMono`,
  `Papers.arxiv_2405_18341.stieltjesVectorMeasure`: canonical Borel Lebesgue-Stieltjes measure
  and signed measure on `[a, b]`, interval formulas, Jordan decomposition, and step-integral
  agreement `Papers.arxiv_2405_18341.rdsStepIntegral_eq_setIntegral_stieltjesMeasureMono`.
* `Papers.arxiv_2405_18341.discontSet`, `Papers.arxiv_2405_18341.HasAlphaMeasureZero`,
  `Papers.arxiv_2405_18341.hasAlphaMeasureZero_iff_stieltjesMeasureMono_eq_zero`,
  `Papers.arxiv_2405_18341.heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero`:
  discontinuity set, `α`-measure zero, measure characterization, and common-jump counterexample.

## Source correspondence

* Section 1, Theorem 1.5 preview (lines 173–175):
  `heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero`.
* Section 7, Definition 7.11: `discontSet`, `HasAlphaMeasureZero`,
  `hasAlphaMeasureZero_iff_stieltjesMeasureMono_eq_zero`.
* Section 9, Theorem 9.16: `stieltjesMeasureMono`,
  `stieltjesVectorMeasure`, `stieltjesVectorMeasure_eq_pos_sub_neg`,
  `rdsStepIntegral_eq_setIntegral_stieltjesMeasureMono`.

## Formalization Notes

* Section 1 (lines 173–175) previews the RDS-Lebesgue criterion in terms of raw `α`-measure `0`,
  whereas Section 7 Theorem 7.13 uses `G(Pα)`- and `G(Nα)`-measure
  `0`; `heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero` witnesses the discrepancy on
  `H_1` over `[-1, 1]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open MeasureTheory Filter Set
open scoped MeasureTheory Topology ENNReal NNReal

private lemma bvOn_of_monoOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩
    · exact ((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
        (hα (Set.left_mem_Icc.mpr hab) hx hx.1)
    · exact (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans
        ((le_abs_self (α b)).trans (le_max_right _ _))
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

private lemma alphaLengthIoo_nonneg_of_lt {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {c d : ℝ} (hcd : c < d) :
    0 ≤ alphaLengthIoo a b α c d := by
  rw [alphaLengthIoo_def]
  exact sub_nonneg.mpr ((monotone_iccExtendFun hab hα).rightLim_le_leftLim hcd)

/-! ### Canonical Lebesgue-Stieltjes measure and signed measure on `[a, b]` -/

/-- The canonical Borel Lebesgue-Stieltjes measure `μ^α` on `ℝ` associated to a monotone
integrator `α` on `[a, b]` (`a ≤ b`), constructed from `iccExtendFun a b α`. -/
def stieltjesMeasureMono {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : Measure ℝ :=
  (monotone_iccExtendFun hab hα).stieltjesFunction.measure
theorem stieltjesMeasureMono_def {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) :
    stieltjesMeasureMono hab hα = (monotone_iccExtendFun hab hα).stieltjesFunction.measure := rfl
private lemma stieltjesFunction_iccExtendFun_apply {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (x : ℝ) :
    (monotone_iccExtendFun hab hα).stieltjesFunction x = rightLimIcc a b α x := by
  rw [Monotone.stieltjesFunction_eq, rightLimIcc_def]
private lemma leftLim_stieltjesFunction_iccExtendFun {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (x : ℝ) :
    Function.leftLim (monotone_iccExtendFun hab hα).stieltjesFunction x = leftLimIcc a b α x := by
  have hfn : ((monotone_iccExtendFun hab hα).stieltjesFunction : ℝ → ℝ) =
      Function.rightLim (iccExtendFun a b α) := rfl
  rw [hfn, leftLimIcc_def]
  exact leftLim_rightLim
    ((boundedVariationOn_iccExtendFun hab (bvOn_of_monoOn_Icc hα)).tendsto_leftLim x)
private lemma tendsto_stieltjesFunction_iccExtendFun_atBot {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) :
    Filter.Tendsto (monotone_iccExtendFun hab hα).stieltjesFunction Filter.atBot (nhds (α a)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Iio_mem_atBot a] with x (hx : x < a)
  rw [stieltjesFunction_iccExtendFun_apply hab hα x, rightLimIcc_def]
  refine (rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy using (iccExtendFun_of_lt_left α hy.2).symm
private lemma tendsto_stieltjesFunction_iccExtendFun_atTop {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) :
    Filter.Tendsto (monotone_iccExtendFun hab hα).stieltjesFunction Filter.atTop (nhds (α b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop b] with x (hx : b < x)
  rw [stieltjesFunction_iccExtendFun_apply hab hα x, rightLimIcc_def]
  refine (rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y) using
    (iccExtendFun_of_gt_right hab α (hx.trans hy)).symm

/-- `stieltjesMeasureMono hab hα` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureStieltjesMeasureMono {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : IsFiniteMeasure (stieltjesMeasureMono hab hα) :=
  StieltjesFunction.isFiniteMeasure _
    (tendsto_stieltjesFunction_iccExtendFun_atBot hab hα)
    (tendsto_stieltjesFunction_iccExtendFun_atTop hab hα)

/-- `stieltjesMeasureMono hab hα` vanishes outside `[a, b]`. -/
@[simp] theorem stieltjesMeasureMono_compl_Icc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) :
    stieltjesMeasureMono hab hα (Set.Icc a b)ᶜ = 0 := by
  have hcompl : (Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    grind
  rw [hcompl, stieltjesMeasureMono_def]
  refine measure_union_null ?_ ?_
  · rw [StieltjesFunction.measure_Iio _ (tendsto_stieltjesFunction_iccExtendFun_atBot hab hα) a,
      leftLim_stieltjesFunction_iccExtendFun hab hα a, leftLimIcc_left hab α, sub_self,
      ENNReal.ofReal_zero]
  · rw [StieltjesFunction.measure_Ioi _ (tendsto_stieltjesFunction_iccExtendFun_atTop hab hα) b,
      stieltjesFunction_iccExtendFun_apply hab hα b, rightLimIcc_right hab α, sub_self,
      ENNReal.ofReal_zero]
@[simp] theorem stieltjesMeasureMono_Ioo {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (c d : ℝ) :
    stieltjesMeasureMono hab hα (Set.Ioo c d) = ENNReal.ofReal (alphaLengthIoo a b α c d) := by
  rw [stieltjesMeasureMono_def, StieltjesFunction.measure_Ioo,
    leftLim_stieltjesFunction_iccExtendFun hab hα d,
    stieltjesFunction_iccExtendFun_apply hab hα c, alphaLengthIoo_def]
@[simp] theorem stieltjesMeasureMono_Icc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (c d : ℝ) :
    stieltjesMeasureMono hab hα (Set.Icc c d) = ENNReal.ofReal (alphaLengthIcc a b α c d) := by
  rw [stieltjesMeasureMono_def, StieltjesFunction.measure_Icc,
    stieltjesFunction_iccExtendFun_apply hab hα d,
    leftLim_stieltjesFunction_iccExtendFun hab hα c, alphaLengthIcc_def]
@[simp] theorem stieltjesMeasureMono_singleton {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (c : ℝ) :
    stieltjesMeasureMono hab hα {c} = ENNReal.ofReal (alphaLengthSingleton a b α c) := by
  rw [stieltjesMeasureMono_def, StieltjesFunction.measure_singleton,
    stieltjesFunction_iccExtendFun_apply hab hα c,
    leftLim_stieltjesFunction_iccExtendFun hab hα c, alphaLengthSingleton_def]
@[simp] theorem stieltjesMeasureMono_Ioc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (c d : ℝ) :
    stieltjesMeasureMono hab hα (Set.Ioc c d) = ENNReal.ofReal (alphaLengthIoc a b α c d) := by
  rw [stieltjesMeasureMono_def, StieltjesFunction.measure_Ioc,
    stieltjesFunction_iccExtendFun_apply hab hα d,
    stieltjesFunction_iccExtendFun_apply hab hα c, alphaLengthIoc_def]
@[simp] theorem stieltjesMeasureMono_Ico {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (c d : ℝ) :
    stieltjesMeasureMono hab hα (Set.Ico c d) = ENNReal.ofReal (alphaLengthIco a b α c d) := by
  rw [stieltjesMeasureMono_def, StieltjesFunction.measure_Ico,
    leftLim_stieltjesFunction_iccExtendFun hab hα d,
    leftLim_stieltjesFunction_iccExtendFun hab hα c, alphaLengthIco_def]

/-- The canonical signed Lebesgue-Stieltjes measure `μ^α` on `ℝ` associated to an integrator `α`
of bounded variation on `[a, b]` (`a ≤ b`), constructed from `iccExtendFun a b α`. -/
def stieltjesVectorMeasure {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) : SignedMeasure ℝ :=
  (boundedVariationOn_iccExtendFun hab hα).vectorMeasure
theorem stieltjesVectorMeasure_def {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    stieltjesVectorMeasure hab hα = (boundedVariationOn_iccExtendFun hab hα).vectorMeasure := rfl
@[simp] theorem stieltjesVectorMeasure_Icc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {c d : ℝ} (hcd : c ≤ d) :
    stieltjesVectorMeasure hab hα (Set.Icc c d) = alphaLengthIcc a b α c d := by
  rw [stieltjesVectorMeasure_def, BoundedVariationOn.vectorMeasure_Icc _ hcd,
    alphaLengthIcc_def, rightLimIcc_def, leftLimIcc_def]
@[simp] theorem stieltjesVectorMeasure_Ioo {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {c d : ℝ} (hcd : c < d) :
    stieltjesVectorMeasure hab hα (Set.Ioo c d) = alphaLengthIoo a b α c d := by
  rw [stieltjesVectorMeasure_def, BoundedVariationOn.vectorMeasure_Ioo _ hcd,
    alphaLengthIoo_def, leftLimIcc_def, rightLimIcc_def]
@[simp] theorem stieltjesVectorMeasure_singleton {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c : ℝ) :
    stieltjesVectorMeasure hab hα {c} = alphaLengthSingleton a b α c := by
  rw [stieltjesVectorMeasure_def, BoundedVariationOn.vectorMeasure_singleton,
    alphaLengthSingleton_def, rightLimIcc_def, leftLimIcc_def]
@[simp] theorem stieltjesVectorMeasure_Ioc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {c d : ℝ} (hcd : c ≤ d) :
    stieltjesVectorMeasure hab hα (Set.Ioc c d) = alphaLengthIoc a b α c d := by
  rw [stieltjesVectorMeasure_def, BoundedVariationOn.vectorMeasure_Ioc _ hcd,
    alphaLengthIoc_def, rightLimIcc_def, rightLimIcc_def]
@[simp] theorem stieltjesVectorMeasure_Ico {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {c d : ℝ} (hcd : c ≤ d) :
    stieltjesVectorMeasure hab hα (Set.Ico c d) = alphaLengthIco a b α c d := by
  rw [stieltjesVectorMeasure_def, BoundedVariationOn.vectorMeasure_Ico _ hcd,
    alphaLengthIco_def, leftLimIcc_def, leftLimIcc_def]

/-- For a monotone integrator `α` on `[a, b]` (`a ≤ b`), `stieltjesVectorMeasure` coincides with
`(stieltjesMeasureMono hab hα).toSignedMeasure`. -/
theorem stieltjesVectorMeasure_eq_toSignedMeasure {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {hbv : BoundedVariationOn α (Set.Icc a b)} :
    stieltjesVectorMeasure hab hbv = (stieltjesMeasureMono hab hα).toSignedMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun c d hcd ↦ ?_
  rw [stieltjesVectorMeasure_Icc hab hbv hcd,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc, measureReal_def,
    stieltjesMeasureMono_Icc hab hα c d,
    ENNReal.toReal_ofReal (alphaLengthIcc_nonneg hab hα hcd)]

/-- Jordan decomposition of `stieltjesVectorMeasure` as the difference of the signed measures
associated to `posVariationFun a b α` and `negVariationFun a b α`. -/
theorem stieltjesVectorMeasure_eq_pos_sub_neg {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    stieltjesVectorMeasure hab hα =
      (stieltjesMeasureMono hab (monotoneOn_posVariationFun hab hα)).toSignedMeasure -
        (stieltjesMeasureMono hab (monotoneOn_negVariationFun hab hα)).toSignedMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun c d hcd ↦ ?_
  have hP := monotoneOn_posVariationFun hab hα; have hN := monotoneOn_negVariationFun hab hα
  have hbvP := boundedVariationOn_posVariationFun hα
  have hbvN := boundedVariationOn_negVariationFun hα
  have hbvC : BoundedVariationOn (fun _ : ℝ ↦ α a) (Set.Icc a b) :=
    bvOn_of_monoOn_Icc monotoneOn_const
  have hj : α = (posVariationFun a b α - negVariationFun a b α) + fun _ ↦ α a := by
    ext x; exact jordan_decomposition_eq a b α x
  rw [sub_apply, stieltjesVectorMeasure_Icc hab hα hcd,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc, measureReal_def, measureReal_def,
    stieltjesMeasureMono_Icc hab hP c d, stieltjesMeasureMono_Icc hab hN c d,
    ENNReal.toReal_ofReal (alphaLengthIcc_nonneg hab hP hcd),
    ENNReal.toReal_ofReal (alphaLengthIcc_nonneg hab hN hcd)]
  conv_lhs => rw [hj]
  rw [alphaLengthIcc_add hab (hbvP.sub hbvN) hbvC c d,
    alphaLengthIcc_sub hab hbvP hbvN c d, alphaLengthIcc_const, add_zero]

private lemma indicator_Icc_eq_sum_of_isStepOnPartition {a b : ℝ} (P : IntervalPartition a b)
    {f : ℝ → ℝ} (hf : IsStepOnPartition P f) :
    (Set.Icc a b).indicator f =
      (fun x ↦ ∑ i : Fin (P.n + 1), ({P.pts i} : Set ℝ).indicator (fun _ ↦ f (P.pts i)) x) +
        fun x ↦ ∑ j : Fin P.n, (P.openCell j).indicator (fun _ ↦ P.cellVal f j) x := by
  ext x; simp only [Pi.add_apply]
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx]
    rcases P.mem_pointSet_or_existsUnique_mem_openCell hx with hxP | ⟨j₀, hj₀, _⟩
    · obtain ⟨i₀, rfl⟩ := P.mem_pointSet.mp hxP
      have hpts : (∑ i : Fin (P.n + 1),
          ({P.pts i} : Set ℝ).indicator (fun _ ↦ f (P.pts i)) (P.pts i₀)) = f (P.pts i₀) := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · exact fun i _ hne ↦ Set.indicator_of_notMem
            (fun h ↦ hne (P.strictMono.injective (Set.mem_singleton_iff.mp h).symm)) _
        · simp
      have hcells : (∑ j : Fin P.n,
          (P.openCell j).indicator (fun _ ↦ P.cellVal f j) (P.pts i₀)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (P.pts_notMem_openCell i₀ j) _
      rw [hpts, hcells, add_zero]
    · have hpts : (∑ i : Fin (P.n + 1),
          ({P.pts i} : Set ℝ).indicator (fun _ ↦ f (P.pts i)) x) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun h ↦ by
          rw [Set.mem_singleton_iff] at h; subst h; exact P.pts_notMem_openCell i j₀ hj₀) _
      have hcells : (∑ j : Fin P.n,
          (P.openCell j).indicator (fun _ ↦ P.cellVal f j) x) = P.cellVal f j₀ := by
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀ _
        · exact fun j _ hne ↦ Set.indicator_of_notMem (fun hj ↦ Set.disjoint_left.mp
            (P.pairwiseDisjoint_openCell (Set.mem_univ j) (Set.mem_univ j₀) hne) hj hj₀) _
        · simp
      rw [hpts, hcells, zero_add, hf j₀ x hj₀]
  · rw [Set.indicator_of_notMem hx]
    have hpts : (∑ i : Fin (P.n + 1),
        ({P.pts i} : Set ℝ).indicator (fun _ ↦ f (P.pts i)) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun h ↦ by rw [Set.mem_singleton_iff] at h; subst h; exact hx (P.pts_mem_Icc i)) _
    have hcells : (∑ j : Fin P.n,
        (P.openCell j).indicator (fun _ ↦ P.cellVal f j) x) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (fun h ↦ hx (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j h))) _
    rw [hpts, hcells, add_zero]

/-- The indicator of a step function on `[a, b]` is Borel measurable. -/
theorem measurable_indicator_Icc_of_isStepFun {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsStepFun a b f) : Measurable ((Set.Icc a b).indicator f) := by
  rcases isStepFun_iff_exists_partition.mp hf with ⟨P, hPf⟩
  rw [indicator_Icc_eq_sum_of_isStepOnPartition P hPf]
  refine Measurable.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    (Finset.measurable_sum _ fun j _ ↦ ?_)
  · exact measurable_const.indicator (measurableSet_singleton (P.pts i))
  · rw [P.openCell_def]; exact measurable_const.indicator isOpen_Ioo.measurableSet

/-- Every step function `f` on `[a, b]` is integrable on `[a, b]` with respect to
`stieltjesMeasureMono hf.lt_endpoints.le hα`. -/
theorem IsStepFun.integrableOn_stieltjesMeasureMono {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    IntegrableOn f (Set.Icc a b) (stieltjesMeasureMono hf.lt_endpoints.le hα) := by
  rw [← integrable_indicator_iff measurableSet_Icc]
  rcases isStepFun_iff_exists_partition.mp hf with ⟨P, hPf⟩
  rw [indicator_Icc_eq_sum_of_isStepOnPartition P hPf]
  refine Integrable.add (integrable_finsetSum _ fun i _ ↦ ?_)
    (integrable_finsetSum _ fun j _ ↦ ?_)
  · exact (integrable_indicator_iff (measurableSet_singleton _)).mpr integrableOn_const
  · rw [P.openCell_def]; exact (integrable_indicator_iff isOpen_Ioo.measurableSet).mpr
      integrableOn_const

/-- For any step function `f` on `[a, b]` and monotone integrator `α` on `[a, b]`, the RDS
step-function integral agrees with the Lebesgue-Stieltjes integral over `[a, b]`. -/
theorem rdsStepIntegral_eq_setIntegral_stieltjesMeasureMono {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    rdsStepIntegral a b f α =
      ∫ x in Set.Icc a b, f x ∂(stieltjesMeasureMono hf.lt_endpoints.le hα) := by
  have hab := hf.lt_endpoints.le; let μ := stieltjesMeasureMono hab hα
  rcases isStepFun_iff_exists_partition.mp hf with ⟨P, hPf⟩
  rw [rdsStepIntegral_eq_with (bvOn_of_monoOn_Icc hα) hPf, rdsStepIntegralWith_def,
    ← integral_indicator measurableSet_Icc, indicator_Icc_eq_sum_of_isStepOnPartition P hPf]
  have hint₁ : ∀ i ∈ (Finset.univ : Finset (Fin (P.n + 1))),
      Integrable (({P.pts i} : Set ℝ).indicator (fun _ ↦ f (P.pts i))) μ := fun i _ ↦
    (integrable_indicator_iff (measurableSet_singleton _)).mpr integrableOn_const
  have hint₂ : ∀ j ∈ (Finset.univ : Finset (Fin P.n)),
      Integrable ((P.openCell j).indicator (fun _ ↦ P.cellVal f j)) μ := fun j _ ↦ by
    rw [P.openCell_def]
    exact (integrable_indicator_iff isOpen_Ioo.measurableSet).mpr integrableOn_const
  change _ = ∫ x, ((fun y ↦ ∑ i, ({P.pts i} : Set ℝ).indicator (fun _ ↦ f (P.pts i)) y) x +
      (fun y ↦ ∑ j, (P.openCell j).indicator (fun _ ↦ P.cellVal f j) y) x) ∂μ
  rw [integral_add (integrable_finsetSum _ hint₁) (integrable_finsetSum _ hint₂),
    integral_finsetSum _ hint₁, integral_finsetSum _ hint₂]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_comm,
      measureReal_def, stieltjesMeasureMono_singleton hab hα,
      ENNReal.toReal_ofReal (alphaLengthSingleton_nonneg hab hα _)]
  · rw [P.openCell_def, integral_indicator_const _ isOpen_Ioo.measurableSet, smul_eq_mul,
      mul_comm, measureReal_def, stieltjesMeasureMono_Ioo hab hα,
      ENNReal.toReal_ofReal (alphaLengthIoo_nonneg hα (P.pts_mem_Icc _) (P.pts_mem_Icc _)
        (P.pts_castSucc_lt_succ j))]

/-! ### Discontinuity set and `α`-measure zero -/

/-- The subset of `[a, b]` at which `f` is discontinuous within `[a, b]`. -/
def discontSet (a b : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {x ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) x}
theorem discontSet_def (a b : ℝ) (f : ℝ → ℝ) :
    discontSet a b f = {x ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) x} := rfl
@[simp, grind =] theorem mem_discontSet {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    x ∈ discontSet a b f ↔ x ∈ Set.Icc a b ∧ ¬ ContinuousWithinAt f (Set.Icc a b) x := Iff.rfl
/-- `discontSet a b f` is always contained in `[a, b]`. -/
theorem discontSet_subset_Icc (a b : ℝ) (f : ℝ → ℝ) : discontSet a b f ⊆ Set.Icc a b :=
  fun _ hx ↦ hx.1
/-- `discontSet a b f` is empty if and only if `f` is continuous on `[a, b]`. -/
@[simp] theorem discontSet_eq_empty_iff_continuousOn {a b : ℝ} {f : ℝ → ℝ} :
    discontSet a b f = ∅ ↔ ContinuousOn f (Set.Icc a b) := by
  rw [Set.eq_empty_iff_forall_notMem, ContinuousOn]
  exact ⟨fun h x hx ↦ Classical.byContradiction fun hc ↦ h x ⟨hx, hc⟩,
    fun h x ⟨hx, hc⟩ ↦ hc (h x hx)⟩

/-- A subset `E ⊆ [a, b]` has `α`-measure zero if for every `ε > 0` there is a countable cover of
`E` by nonempty open intervals `(c i, d i)` whose Ross `α`-lengths are summable with sum `< ε`. -/
def HasAlphaMeasureZero (a b : ℝ) (α : ℝ → ℝ) (E : Set ℝ) : Prop :=
  E ⊆ Set.Icc a b ∧ ∀ ε > 0, ∃ c d : ℕ → ℝ,
    (∀ i, c i < d i) ∧ E ⊆ ⋃ i, Set.Ioo (c i) (d i) ∧
    Summable (fun i ↦ alphaLengthIoo a b α (c i) (d i)) ∧
    (∑' i, alphaLengthIoo a b α (c i) (d i)) < ε
theorem hasAlphaMeasureZero_def (a b : ℝ) (α : ℝ → ℝ) (E : Set ℝ) :
    HasAlphaMeasureZero a b α E = (E ⊆ Set.Icc a b ∧ ∀ ε > 0, ∃ c d : ℕ → ℝ,
      (∀ i, c i < d i) ∧ E ⊆ ⋃ i, Set.Ioo (c i) (d i) ∧
      Summable (fun i ↦ alphaLengthIoo a b α (c i) (d i)) ∧
      (∑' i, alphaLengthIoo a b α (c i) (d i)) < ε) := rfl
/-- Subset monotonicity of `HasAlphaMeasureZero`. -/
theorem HasAlphaMeasureZero.mono {a b : ℝ} {α : ℝ → ℝ} {E F : Set ℝ}
    (hF : HasAlphaMeasureZero a b α F) (hEF : E ⊆ F) : HasAlphaMeasureZero a b α E :=
  ⟨hEF.trans hF.1, fun ε hε ↦ by
    obtain ⟨c, d, hcd, hcov, hsum, hlt⟩ := hF.2 ε hε
    exact ⟨c, d, hcd, hEF.trans hcov, hsum, hlt⟩⟩

private lemma isOpen_ordConnectedComponent_of_isOpen {U : Set ℝ} (hU : IsOpen U) (x : ℝ) :
    IsOpen (Set.ordConnectedComponent U x) :=
  isOpen_iff_mem_nhds.mpr fun y hy ↦ by
    rw [Set.ordConnectedComponent_eq hy, Set.ordConnectedComponent_mem_nhds]
    exact hU.mem_nhds (Set.ordConnectedComponent_subset hy)
private lemma sub_add_half_mem_ball {y r : ℝ} (hr : 0 < r) :
    y - r / 2 ∈ Metric.ball y r ∧ y + r / 2 ∈ Metric.ball y r :=
  ⟨by rw [Metric.mem_ball, Real.dist_eq, show y - r / 2 - y = -(r / 2) by ring, abs_neg,
      abs_of_pos (half_pos hr)]; linarith,
    by rw [Metric.mem_ball, Real.dist_eq, show y + r / 2 - y = r / 2 by ring,
      abs_of_pos (half_pos hr)]; linarith⟩
private lemma ordConnectedComponent_eq_Ioo_of_isOpen_bdd {A B : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUB : U ⊆ Set.Ioo A B) {x : ℝ} (hx : x ∈ U) :
    let C := Set.ordConnectedComponent U x
    sInf C < sSup C ∧ C = Set.Ioo (sInf C) (sSup C) := by
  intro C
  have hCo : IsOpen C := isOpen_ordConnectedComponent_of_isOpen hU x
  have hxC : x ∈ C := Set.self_mem_ordConnectedComponent.mpr hx
  have hCB : C ⊆ Set.Ioo A B := Set.ordConnectedComponent_subset.trans hUB
  have hlo : BddBelow C := ⟨A, fun y hy ↦ (hCB hy).1.le⟩
  have hhi : BddAbove C := ⟨B, fun y hy ↦ (hCB hy).2.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hCo x hxC
  refine ⟨by linarith [csInf_le hlo (hball (sub_add_half_mem_ball hδ).1),
      le_csSup hhi (hball (sub_add_half_mem_ball hδ).2)],
    Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
  · obtain ⟨r, hr, hyr⟩ := Metric.isOpen_iff.mp hCo y hy
    exact ⟨by linarith [csInf_le hlo (hyr (sub_add_half_mem_ball hr).1)],
      by linarith [le_csSup hhi (hyr (sub_add_half_mem_ball hr).2)]⟩
  · obtain ⟨p, hpC, hpy⟩ := exists_lt_of_csInf_lt ⟨x, hxC⟩ hy.1
    obtain ⟨q, hqC, hyq⟩ := exists_lt_of_lt_csSup ⟨x, hxC⟩ hy.2
    exact Set.OrdConnected.out inferInstance hpC hqC ⟨hpy.le, hyq.le⟩
private lemma exists_Ioo_cover_of_isOpen_subset_Ioo {A B : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUB : U ⊆ Set.Ioo A B) (y₀ : ℝ) :
    ∃ c d : ℕ → ℝ, (∀ i, c i < d i) ∧ U ⊆ ⋃ i, Set.Ioo (c i) (d i) ∧
      ∃ T : Set ℕ, T.PairwiseDisjoint (fun i ↦ Set.Ioo (c i) (d i)) ∧
        (⋃ i ∈ T, Set.Ioo (c i) (d i)) = U ∧ (∀ i, i ∉ T → c i = y₀ ∧ d i = y₀ + 1) := by
  classical
  let S := Set.ordConnectedSection U
  have hdisjS : S.PairwiseDisjoint (Set.ordConnectedComponent U) := fun x hx y hy hxy ↦
    Set.disjoint_left.mpr fun z hzx hzy ↦ hxy <|
      Set.eq_of_mem_ordConnectedSection_of_uIcc_subset hx hy
        (Set.mem_ordConnectedComponent_trans hzx (Set.mem_ordConnectedComponent_comm.mp hzy))
  have : Countable S := (hdisjS.countable_of_isOpen
    (fun x _ ↦ isOpen_ordConnectedComponent_of_isOpen hU x) fun x hx ↦
      ⟨x, Set.self_mem_ordConnectedComponent.mpr (Set.ordConnectedSection_subset hx)⟩).to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S
  let T : Set ℕ := Set.range e
  let c : ℕ → ℝ := fun i ↦
    if hi : i ∈ T then sInf (Set.ordConnectedComponent U hi.choose.1) else y₀
  let d : ℕ → ℝ := fun i ↦
    if hi : i ∈ T then sSup (Set.ordConnectedComponent U hi.choose.1) else y₀ + 1
  have hcd_T : ∀ i (hi : i ∈ T), c i < d i ∧
      Set.Ioo (c i) (d i) = Set.ordConnectedComponent U hi.choose.1 := fun i hi ↦ by
    obtain ⟨hlt, heq⟩ := ordConnectedComponent_eq_Ioo_of_isOpen_bdd hU hUB
      (Set.ordConnectedSection_subset hi.choose.2)
    simp only [c, d, hi, ↓reduceDIte]; exact ⟨hlt, heq.symm⟩
  have hcd : ∀ i, c i < d i := fun i ↦ by
    by_cases hi : i ∈ T
    · exact (hcd_T i hi).1
    · simp only [c, d, hi, ↓reduceDIte]; linarith
  have hunionT : (⋃ i ∈ T, Set.Ioo (c i) (d i)) = U := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun i hi ↦ ?_) (fun y hy ↦ ?_)
    · rw [(hcd_T i hi).2]; exact Set.ordConnectedComponent_subset
    · let p : S := ⟨Set.ordConnectedProj U ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩
      have hep : e p ∈ T := ⟨p, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨e p, hep, ?_⟩
      rw [(hcd_T (e p) hep).2, he hep.choose_spec]
      exact Set.mem_ordConnectedComponent_ordConnectedProj U ⟨y, hy⟩
  have hdisjT : T.PairwiseDisjoint (fun i ↦ Set.Ioo (c i) (d i)) := fun i hi j hj hij ↦ by
    rw [Function.onFun, (hcd_T i hi).2, (hcd_T j hj).2]
    exact hdisjS hi.choose.2 hj.choose.2 fun hval ↦ hij <| by
      rw [← hi.choose_spec, ← hj.choose_spec, Subtype.ext hval]
  have hcovU : U ⊆ ⋃ i, Set.Ioo (c i) (d i) := fun y hy ↦ by
    rw [← hunionT] at hy; obtain ⟨i, _, hyi⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion.mpr ⟨i, hyi⟩
  exact ⟨c, d, hcd, hcovU, T, hdisjT, hunionT, fun i hi ↦ by simp [c, d, hi]⟩
private lemma alphaLengthIoo_eq_zero_of_gt_right {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ)
    {c d : ℝ} (hbc : b < c) (hcd : c < d) : alphaLengthIoo a b α c d = 0 := by
  have hrc : rightLimIcc a b α c = α b := by
    rw [rightLimIcc_def]; refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : c < y) using
      (iccExtendFun_of_gt_right hab α (hbc.trans hy)).symm
  have hld : leftLimIcc a b α d = α b := by
    rw [leftLimIcc_def]; refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (hbc.trans hcd)] with y hy using
      (iccExtendFun_of_gt_right hab α hy.1).symm
  rw [alphaLengthIoo_def, hld, hrc, sub_self]

/-- For `a ≤ b`, `α` monotone on `[a, b]`, and `E ⊆ [a, b]`, `E` has `α`-measure zero if and only
if `stieltjesMeasureMono hab hα E = 0`. -/
theorem hasAlphaMeasureZero_iff_stieltjesMeasureMono_eq_zero {a b : ℝ} (hab : a ≤ b)
    {α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) {E : Set ℝ} (hE : E ⊆ Set.Icc a b) :
    HasAlphaMeasureZero a b α E ↔ stieltjesMeasureMono hab hα E = 0 := by
  let μ := stieltjesMeasureMono hab hα
  refine ⟨fun h ↦ ?_, fun hμ0 ↦ ⟨hE, fun ε hε ↦ ?_⟩⟩
  · by_contra hne
    have hpos : 0 < (μ E).toReal := ENNReal.toReal_pos hne (measure_ne_top μ E)
    obtain ⟨c, d, hcd, hcov, hsum, hlt⟩ := h.2 ((μ E).toReal / 2) (half_pos hpos)
    have hnn : ∀ i, 0 ≤ alphaLengthIoo a b α (c i) (d i) :=
      fun i ↦ alphaLengthIoo_nonneg_of_lt hab hα (hcd i)
    have hle : μ E ≤ ENNReal.ofReal ((μ E).toReal / 2) := calc
      μ E ≤ μ (⋃ i, Set.Ioo (c i) (d i)) := measure_mono hcov
      _ ≤ ∑' i, μ (Set.Ioo (c i) (d i)) := measure_iUnion_le _
      _ = ∑' i, ENNReal.ofReal (alphaLengthIoo a b α (c i) (d i)) :=
            tsum_congr fun i ↦ stieltjesMeasureMono_Ioo hab hα (c i) (d i)
      _ = ENNReal.ofReal (∑' i, alphaLengthIoo a b α (c i) (d i)) :=
            (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm
      _ ≤ ENNReal.ofReal ((μ E).toReal / 2) := ENNReal.ofReal_le_ofReal hlt.le
    linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (half_pos hpos).le)]
  · obtain ⟨U₀, hEU₀, hU₀_open, hμU₀⟩ := E.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
      (by rw [show μ E = 0 from hμ0]; exact ENNReal.ofReal_pos.mpr hε)
    let U := U₀ ∩ Set.Ioo (a - 1) (b + 1)
    have hEU : E ⊆ U := fun x hx ↦ ⟨hEU₀ hx, by linarith [(hE hx).1], by linarith [(hE hx).2]⟩
    have hμU : μ U < ENNReal.ofReal ε := (measure_mono Set.inter_subset_left).trans_lt hμU₀
    obtain ⟨c, d, hcd, hUcov, T, hdisjT, hunionT, hcomplT⟩ :=
      exists_Ioo_cover_of_isOpen_subset_Ioo (hU₀_open.inter isOpen_Ioo)
        (Set.inter_subset_right : U ⊆ Set.Ioo (a - 1) (b + 1)) (b + 1)
    let g : ℕ → ℝ := fun i ↦ alphaLengthIoo a b α (c i) (d i)
    have hnn : ∀ i, 0 ≤ g i := fun i ↦ alphaLengthIoo_nonneg_of_lt hab hα (hcd i)
    have hg_compl : ∀ i, i ∉ T → g i = 0 := fun i hi ↦ by
      obtain ⟨hci, hdi⟩ := hcomplT i hi; dsimp only [g]; rw [hci, hdi]
      exact alphaLengthIoo_eq_zero_of_gt_right hab α (by linarith) (by linarith)
    have htsum_enn : (∑' i, ENNReal.ofReal (g i)) = μ U := by
      have hsupp : Function.support (fun i ↦ ENNReal.ofReal (g i)) ⊆ T := fun i hi ↦
        Classical.byContradiction fun hnot ↦
          hi (by dsimp only; rw [hg_compl i hnot, ENNReal.ofReal_zero])
      have : Countable T := Set.to_countable T
      dsimp only [U]
      rw [← tsum_subtype_eq_of_support_subset hsupp, ← hunionT, Set.biUnion_eq_iUnion,
        measure_iUnion (hdisjT.on_injective Subtype.val_injective fun p ↦ p.2)
          (fun p ↦ isOpen_Ioo.measurableSet)]
      exact tsum_congr fun p ↦ (stieltjesMeasureMono_Ioo hab hα (c p.1) (d p.1)).symm
    have hsum_bdd : ∀ F : Finset ℕ, ∑ i ∈ F, g i ≤ ε := fun F ↦
      (ENNReal.ofReal_le_ofReal_iff hε.le).mp <| calc
        ENNReal.ofReal (∑ i ∈ F, g i) = ∑ i ∈ F, ENNReal.ofReal (g i) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i
        _ ≤ ∑' i, ENNReal.ofReal (g i) := sum_le_tsum F
        _ ≤ ENNReal.ofReal ε := htsum_enn.trans_le hμU.le
    have hsummable : Summable g := summable_of_sum_le hnn hsum_bdd
    refine ⟨c, d, hcd, hEU.trans hUcov, hsummable, ?_⟩
    rwa [← ENNReal.ofReal_lt_ofReal_iff hε, ENNReal.ofReal_tsum_of_nonneg hnn hsummable, htsum_enn]

/-- On `[-1, 1]`, the Heaviside function `H_1` is RDS-integrable with respect to itself, whereas
its discontinuity set does not have `H_1`-measure zero because `0` carries unit jump mass. -/
theorem heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero :
    RDSIntegrableOn (heavisideFun 1) (heavisideFun 1) (-1) 1 ∧
      ¬ HasAlphaMeasureZero (-1) 1 (heavisideFun 1) (discontSet (-1) 1 (heavisideFun 1)) := by
  have hsub : (fun y ↦ heavisideFun 1 (y - 0)) = heavisideFun 1 := by ext y; simp
  have hbv : BoundedVariationOn (heavisideFun 1) (Set.Icc (-1) 1) :=
    hsub ▸ boundedVariationOn_heavisideFun_sub 1 0 (-1) 1
  have hmono : MonotoneOn (heavisideFun 1) (Set.Icc (-1) 1) :=
    (monotone_heavisideFun zero_le_one le_rfl).monotoneOn _
  refine ⟨(isStepFun_heavisideFun (by norm_num) 1).rdsIntegrableOn hbv, fun hz ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ discontSet (-1) 1 (heavisideFun 1) := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun hcont ↦ ?_⟩
    have hl := ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hbv
      ⟨by norm_num, by norm_num⟩).mp hcont).1
    have hl0 : leftLimIcc (-1) 1 (heavisideFun 1) 0 = 0 :=
      hsub ▸ leftLimIcc_heavisideFun_sub_self_of_mem_Ioo (c := 1) ⟨by norm_num, by norm_num⟩
    rw [hl0, heavisideFun_zero] at hl; norm_num at hl
  have hμ0 := (hasAlphaMeasureZero_iff_stieltjesMeasureMono_eq_zero (by norm_num) hmono
    (Set.singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩)).mp
    (hz.mono (Set.singleton_subset_iff.mpr h0_mem))
  rw [stieltjesMeasureMono_singleton, alphaLengthSingleton_def, ← hsub,
    rightLimIcc_heavisideFun_sub_self_of_mem_Ico (c := 1) ⟨by norm_num, by norm_num⟩,
    leftLimIcc_heavisideFun_sub_self_of_mem_Ioo (c := 1) ⟨by norm_num, by norm_num⟩] at hμ0
  norm_num at hμ0


end Papers.arxiv_2405_18341
