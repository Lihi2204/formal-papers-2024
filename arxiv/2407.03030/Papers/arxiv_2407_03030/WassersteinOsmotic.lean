module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03030.MeasurableMapSpace
public import Papers.arxiv_2407_03030.WassersteinDuality

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Topology and Completeness of $1$-Wasserstein Spaces and Osmotic Constructions

This module completes the theory of $1$-Wasserstein spaces on arbitrary (possibly non-separable,
possibly incomplete) metrizable spaces and develops the abstract framework of osmotic constructions
of metric spaces:

1. **`MetricPlusConst` (`\yodbddsp{Z}{d}`)**: functions bounded in absolute value by
   `A * d(x, p) + B` (`MemMetricPlusConst`, `MetricPlusConst`), basepoint independence
   (`memMetricPlusConst_iff_forall_point`), Lipschitz inclusion
   (`MemMetricPlusConst.of_lipschitzWith`), invariance across a finite-distance class `ℭ`
   (`memMetricPlusConst_iff_of_mem_finiteDistClass`), and Radon integrability against elements of
   `WassersteinSpace1 Z ℭ` (`MemMetricPlusConst.integrable_of_measurable`,
   `MemMetricPlusConst.integrable`).
2. **Closed Polish subspace reduction and convergence on complete spaces**: factoring countable
   families in `WassersteinSpace1 R ℭ` on a complete metric space `(R, w)` through a closed
   separable subspace `Y ⊆ R` isometric to `TauCeti.WassersteinSpace 1 Y`, yielding the
   characterization of $1$-Wasserstein convergence on complete spaces
   (`tendsto_wasserstein1Dist_iff_of_isComplete`).
3. **McShane–Whitney Lipschitz approximation on the completion**: `whitneyUpperApprox`,
   `mcshaneLowerApprox`, and two-sided Lipschitz approximation in `L¹(μ)` on `MetricCompletion d`
   (`exists_lipschitz_metricPlusConst_approx`).
4. **Portmanteau-type characterization on incomplete spaces, topology independence, metric-space
   isometry, and completeness**: `tendsto_wasserstein1Dist_iff`,
   `wasserstein1MetricSpace_eq_topologicalSpace`, canonical `TopologicalSpace` and `MetrizableSpace`
   instances on `WassersteinSpace1 Z ℭ`, `wasserstein1CompatibleMetric`,
   `isEmbedding_wasserstein1Emb`, `edist_wasserstein1CompatibleMetric`,
   `isometry_wasserstein1CompatibleMetric`, the counterexample
   `exists_compatibleMetric_wasserstein1EDist_eq_top_nat` for metrics outside `ℭ`, and
   `isComplete_wasserstein1CompatibleMetric`.
5. **Osmotic constructions of metric spaces**: `MetricConstruction`, `MetricConstruction.IsOsmotic`,
   composition (`MetricConstruction.comp`, `MetricConstruction.IsOsmotic.comp`), and proofs that
   the $\ell^1$-product (`isOsmotic_ell1Construction`), $1$-Wasserstein
   (`isOsmotic_wasserstein1Construction`), Polish measurable-map
   (`isOsmotic_measurableMapConstruction`), dyadic sequence (`isOsmotic_dyadicSeqConstruction`),
   and composite constructions (`isOsmotic_measurableEll1WassersteinConstruction`,
   `isOsmotic_dyadicEll1WassersteinConstruction`) are osmotic.

## Main declarations

- `MemMetricPlusConst`, `MetricPlusConst`, `memMetricPlusConst_iff_forall_point`,
  `memMetricPlusConst_iff_of_mem_finiteDistClass`, `MemMetricPlusConst.integrable`
- `tendsto_wasserstein1Dist_iff_of_isComplete`
- `whitneyUpperApprox`, `mcshaneLowerApprox`, `exists_lipschitz_metricPlusConst_approx`
- `tendsto_wasserstein1Dist_iff`, `wasserstein1MetricSpace_eq_topologicalSpace`,
  `wasserstein1CompatibleMetric`, `isEmbedding_wasserstein1Emb`,
  `edist_wasserstein1CompatibleMetric`, `isometry_wasserstein1CompatibleMetric`,
  `exists_compatibleMetric_wasserstein1EDist_eq_top_nat`,
  `isComplete_wasserstein1CompatibleMetric`
- `MetricConstruction`, `MetricConstruction.IsOsmotic`, `MetricConstruction.comp`,
  `MetricConstruction.IsOsmotic.comp`, `ell1Construction`, `wasserstein1Construction`,
  `measurableMapConstruction`, `dyadicSeqConstruction`, `isOsmotic_ell1Construction`,
  `isOsmotic_wasserstein1Construction`, `isOsmotic_measurableMapConstruction`,
  `isOsmotic_dyadicSeqConstruction`

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v4`
  (`extmet.tex`, shared `[thm]` counter in Section 2):
  - Subsection 2.4.2: `\yodbddsp{Z}{d}` (`MemMetricPlusConst`, `MetricPlusConst`),
    Theorem 2.6 (`\label{thm:wastop}`: `tendsto_wasserstein1Dist_iff_of_isComplete`),
    Proposition 2.9 (`\label{item:pointapproxlip}`: `exists_lipschitz_metricPlusConst_approx`),
    Theorem 2.10 (`\label{thm:wastop20240918}`: `tendsto_wasserstein1Dist_iff`),
    Corollary 2.11 (`\label{cor:wassametop}`: `wasserstein1MetricSpace_eq_topologicalSpace`),
    Proposition 2.12 (`\label{prop:wasisom}`: `edist_wasserstein1CompatibleMetric`,
    `isometry_wasserstein1CompatibleMetric`, `isComplete_wasserstein1CompatibleMetric`).
  - Subsection 2.5: Osmotic constructions (`(A1)`–`(A3)`, `(O1)`–`(O3)`: `MetricConstruction`,
    `MetricConstruction.IsOsmotic`) and Theorem 2.16 (`\label{thm:osmotic}`:
    `isOsmotic_ell1Construction`, `isOsmotic_wasserstein1Construction`,
    `isOsmotic_measurableMapConstruction`, `isOsmotic_dyadicSeqConstruction`).

## Formalization Notes

- In Proposition 2.12(1) of `extmet.tex`, the
  domain of the $1$-Wasserstein operator is written as all of `Met(Z)` rather than the fixed
  finite-distance class `ℭ` (compare Subsection 2.5 `(O2)`–`(O3)`, where osmotic constructions are
  defined on `ℭ`). When `e ∈ Met(Z) \ ℭ`, `W₁(e)` need not take finite values on `W₁(Z, ℭ)`:
  `exists_compatibleMetric_wasserstein1EDist_eq_top_nat` exhibits `Z = ℕ` with the class `ℭ` of the
  standard metric `|m - n|`, the compatible metric `e(m, n) = |2^m - 2^n| ∉ ℭ`, and the dyadic
  probability measure `μ = ∑_{k ≥ 0} 2^{-(k+1)} δ_k ∈ W₁(ℕ, ℭ)`, for which
  `wasserstein1EDist e μ.1 (δ_0).1 = ⊤`. Restricting to `d, e ∈ ℭ` yields the isometric embedding
  `edist_wasserstein1CompatibleMetric` / `isometry_wasserstein1CompatibleMetric`.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_03030

universe u v w

/-! ### 1. Metric-Plus-Constant Function Spaces (`MetricPlusConst`) -/

section MetricPlusConst

/-- Predicate `f ∈ Me+C(Z, d)` stating that `|f x| ≤ A * d x p + B` for some constants `A > 0`,
`B > 0`, and basepoint `p : Z`. Continuity of `f` is not imposed. -/
def MemMetricPlusConst {Z : Type*} (d : Z → Z → ℝ) (f : Z → ℝ) : Prop :=
  ∃ A > 0, ∃ B > 0, ∃ p : Z, ∀ x : Z, |f x| ≤ A * d x p + B

/-- Definitional unfolding of `MemMetricPlusConst`. -/
lemma memMetricPlusConst_def {Z : Type*} (d : Z → Z → ℝ) (f : Z → ℝ) :
    MemMetricPlusConst d f = (∃ A > 0, ∃ B > 0, ∃ p : Z, ∀ x : Z, |f x| ≤ A * d x p + B) := rfl

/-- The set `Me+C(Z, d)` of real-valued functions on `Z` bounded in absolute value by a positive
multiple of `d(·, p)` plus a positive constant. -/
def MetricPlusConst {Z : Type*} (d : Z → Z → ℝ) : Set (Z → ℝ) := {f | MemMetricPlusConst d f}

/-- Definitional unfolding of `MetricPlusConst`. -/
lemma metricPlusConst_def {Z : Type*} (d : Z → Z → ℝ) :
    MetricPlusConst d = {f | MemMetricPlusConst d f} := rfl

/-- Membership in `MetricPlusConst d` unfolds to `MemMetricPlusConst d`. -/
@[simp, grind =]
lemma mem_metricPlusConst_iff {Z : Type*} {d : Z → Z → ℝ} {f : Z → ℝ} :
    f ∈ MetricPlusConst d ↔ MemMetricPlusConst d f := Iff.rfl

/-- Negation preserves `MemMetricPlusConst`. -/
lemma MemMetricPlusConst.neg {Z : Type*} {d : Z → Z → ℝ} {f : Z → ℝ}
    (hf : MemMetricPlusConst d f) : MemMetricPlusConst d (-f) := by
  obtain ⟨A, hA, B, hB, p, hbound⟩ := hf
  exact ⟨A, hA, B, hB, p, fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hbound x⟩

/-- Basepoint-independent characterization of `MemMetricPlusConst` on a nonempty space: `f` belongs
to `MetricPlusConst d` if and only if a linear growth bound holds around every `q : Z`. -/
theorem memMetricPlusConst_iff_forall_point {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    (d : CompatibleMetric Z) (f : Z → ℝ) :
    MemMetricPlusConst d f ↔ ∀ q : Z, ∃ A > 0, ∃ B > 0, ∀ x : Z, |f x| ≤ A * d x q + B := by
  refine ⟨fun ⟨A, hA, B, hB, p, hbound⟩ q ↦ ?_, fun h ↦ ?_⟩
  · have hB' : 0 < A * d q p + B :=
      add_pos_of_nonneg_of_pos (mul_nonneg hA.le (d.dist_nonneg q p)) hB
    refine ⟨A, hA, A * d q p + B, hB', fun x ↦ ?_⟩
    nlinarith [hbound x, d.dist_triangle x q p]
  · obtain ⟨q⟩ := ‹Nonempty Z›
    obtain ⟨A, hA, B, hB, hbound⟩ := h q
    exact ⟨A, hA, B, hB, q, hbound⟩

/-- Every Lipschitz function on a nonempty space `(Z, d)` belongs to `MetricPlusConst d`. -/
theorem MemMetricPlusConst.of_lipschitzWith {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    (d : CompatibleMetric Z) {K : ℝ≥0} {f : Z → ℝ}
    (hf : @LipschitzWith Z ℝ d.toMetricSpace.toPseudoEMetricSpace _ K f) :
    MemMetricPlusConst d f := by
  let _ : MetricSpace Z := d.toMetricSpace
  obtain ⟨p⟩ := ‹Nonempty Z›
  refine ⟨(K : ℝ) + 1, add_pos_of_nonneg_of_pos K.coe_nonneg one_pos,
    |f p| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos, p, fun x ↦ ?_⟩
  have hlip := hf.dist_le_mul x p
  rw [Real.dist_eq, d.toMetricSpace_dist] at hlip
  linarith [abs_sub_abs_le_abs_sub (f x) (f p), d.dist_nonneg x p]

private lemma memMetricPlusConst_of_edist_lt_top {Z : Type*} [TopologicalSpace Z]
    {d e : CompatibleMetric Z} (hde : edist d e < ⊤) {f : Z → ℝ} (hf : MemMetricPlusConst d f) :
    MemMetricPlusConst e f := by
  obtain ⟨A, hA, B, hB, p, hbound⟩ := hf
  have hC : ∀ x : Z, d x p ≤ e x p + (edist d e).toReal := fun x ↦ by
    have hle : ENNReal.ofReal |d x p - e x p| ≤ edist d e := by
      rw [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
      exact le_iSup (fun q : Z × Z ↦ ENNReal.ofReal |d q.1 q.2 - e q.1 q.2|) (x, p)
    rw [← ENNReal.ofReal_toReal hde.ne] at hle
    linarith [le_abs_self (d x p - e x p),
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]
  have hB' : 0 < A * (edist d e).toReal + B :=
    add_pos_of_nonneg_of_pos (mul_nonneg hA.le ENNReal.toReal_nonneg) hB
  exact ⟨A, hA, A * (edist d e).toReal + B, hB', p, fun x ↦ by nlinarith [hbound x, hC x]⟩

/-- Compatible metrics in the same finite-distance class `ℭ` determine identical
`MetricPlusConst` spaces. -/
theorem memMetricPlusConst_iff_of_mem_finiteDistClass {Z : Type*} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) (f : Z → ℝ) :
    MemMetricPlusConst d f ↔ MemMetricPlusConst e f :=
  ⟨memMetricPlusConst_of_edist_lt_top (CompatibleMetric.FiniteDistClass.edist_lt_top hd he),
   memMetricPlusConst_of_edist_lt_top (CompatibleMetric.FiniteDistClass.edist_lt_top he hd)⟩

/-- Any Borel-measurable function `f ∈ MetricPlusConst d` (`d ∈ ℭ`) is integrable with respect to
every `μ : WassersteinSpace1 Z ℭ`. -/
theorem MemMetricPlusConst.integrable_of_measurable {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (μ : WassersteinSpace1 Z ℭ) {f : Z → ℝ} (hf_meas : @Measurable Z ℝ (borel Z) _ f)
    (hf : MemMetricPlusConst d f) :
    μ.1.Integrable f := by
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  rw [RadonProbMeasure.integrable_def]
  obtain ⟨A, hA, B, hB, p, hbound⟩ := hf
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hpt : ∀ x : Z, ‖f x‖ₑ ≤
      ENNReal.ofReal A * ENNReal.ofReal (d x p) + ENNReal.ofReal B := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_add (mul_nonneg hA.le (d.dist_nonneg x p)) hB.le]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  have hfin : μ.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) < ⊤ := by
    have _ : T2Space Z := t2Space_of_finiteDistClass ℭ
    simpa only [wasserstein1EDist_dirac_right] using μ.2 d hd p
  have hd_meas : Measurable (fun x : Z ↦ ENNReal.ofReal (d x p)) :=
    (ENNReal.continuous_ofReal.comp (continuous_dist.comp
      (continuous_id.prodMk continuous_const))).measurable
  have hlint : (∫⁻ x, ‖f x‖ₑ ∂μ.1.toMeasure) ≤
      ENNReal.ofReal A * μ.1.lintegral (fun x ↦ ENNReal.ofReal (d x p)) + ENNReal.ofReal B := by
    refine (MeasureTheory.lintegral_mono hpt).trans_eq ?_
    rw [MeasureTheory.lintegral_add_right _ measurable_const,
      MeasureTheory.lintegral_const_mul _ hd_meas, MeasureTheory.lintegral_const,
      μ.1.measure_univ, mul_one, RadonProbMeasure.lintegral_def]
  exact hlint.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, ENNReal.ofReal_lt_top⟩)

/-- Every continuous function `f ∈ MetricPlusConst d` (`d ∈ ℭ`) is integrable with respect to
every `μ : WassersteinSpace1 Z ℭ`. -/
theorem MemMetricPlusConst.integrable {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (μ : WassersteinSpace1 Z ℭ) {f : Z → ℝ} (hf_cont : Continuous f)
    (hf : MemMetricPlusConst d f) :
    μ.1.Integrable f := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  exact hf.integrable_of_measurable hd μ hf_cont.measurable

end MetricPlusConst

/-! ### 2. Closed Polish Subspace Bridge and $1$-Wasserstein Convergence on Complete Spaces -/

section CompleteSpaceBridge

private lemma isComplete_ofSelf (Y : Type*) [instM : MetricSpace Y] [instC : CompleteSpace Y] :
    (CompatibleMetric.ofSelf Y).IsComplete := by
  rw [CompatibleMetric.isComplete_iff]
  let m : MetricSpace Y := (CompatibleMetric.ofSelf Y).toMetricSpace
  have heq : m.toUniformSpace = instM.toUniformSpace :=
    UniformSpace.ext ((@PseudoMetricSpace.uniformity_dist Y m.toPseudoMetricSpace).trans
      (@PseudoMetricSpace.uniformity_dist Y instM.toPseudoMetricSpace).symm)
  change @CompleteSpace Y m.toUniformSpace
  rw [heq]
  exact instC

private lemma nonempty_of_wassersteinSpace1 {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} (μ : WassersteinSpace1 Z ℭ) : Nonempty Z := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : μ.1.toMeasure Set.univ = 0 := by
    rw [Set.univ_eq_empty_iff.mpr hempty]; exact MeasureTheory.measure_empty
  exact zero_ne_one (h0 ▸ μ.1.measure_univ)

/-- On a Polish metric space `(Y, borel Y)`, convert any `TauCeti.WassersteinSpace 1 Y` element to
`WassersteinSpace1 Y (FiniteDistClass.mk (ofSelf Y))` without changing the underlying measure. -/
private noncomputable def toRadonWasserstein1OfPolish {Y : Type u} [MetricSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y]
    (ν : @TauCeti.WassersteinSpace 1 Y (borel Y) inferInstance) :
    WassersteinSpace1 Y (CompatibleMetric.FiniteDistClass.mk (CompatibleMetric.ofSelf Y)) := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  let μY : Measure Y := ((ν : ProbabilityMeasure Y) : Measure Y)
  let α : RadonProbMeasure Y := RadonProbMeasure.ofInnerRegular μY inferInstance
  refine ⟨α, ?_⟩
  have hne : Nonempty Y := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : μY Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr hempty]; exact MeasureTheory.measure_empty
    exact zero_ne_one (h0 ▸ measure_univ (μ := μY))
  obtain ⟨y₀⟩ := hne
  refine (memWasserstein1_iff_of_mem
    (CompatibleMetric.FiniteDistClass.self_mem_mk (CompatibleMetric.ofSelf Y)) y₀ α).mpr ?_
  rw [wasserstein1EDist_dirac_right]
  have hmom := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    one_ne_zero ENNReal.one_ne_top y₀ μY).mp ν.hasFiniteMoment
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmom
  have heq : α.lintegral (fun y ↦ ENNReal.ofReal (CompatibleMetric.ofSelf Y y y₀)) =
      ∫⁻ y : Y, edist y₀ y ∂μY := by
    rw [RadonProbMeasure.lintegral_def]
    refine MeasureTheory.lintegral_congr fun y ↦ ?_
    rw [CompatibleMetric.ofSelf_apply, dist_comm, ← edist_dist]
  rw [heq]; exact hmom.lt_top

/-- On a Polish metric space `(Y, borel Y)`, `wasserstein1EDist` on `toRadonWasserstein1OfPolish`
agrees with `edist` in `TauCeti.WassersteinSpace 1 Y`. -/
private lemma wasserstein1EDist_toRadonWasserstein1OfPolish_eq {Y : Type u} [MetricSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y]
    (ν₁ ν₂ : @TauCeti.WassersteinSpace 1 Y (borel Y) inferInstance) :
    wasserstein1EDist (CompatibleMetric.ofSelf Y)
      (toRadonWasserstein1OfPolish ν₁).1 (toRadonWasserstein1OfPolish ν₂).1 =
    (let _ : MeasurableSpace Y := borel Y
     have _ : BorelSpace Y := ⟨rfl⟩
     have _ : PolishSpace Y := ⟨⟩
     have _ : StandardBorelSpace Y := inferInstance
     have _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
     edist ν₁ ν₂) := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have _ : PolishSpace Y := ⟨⟩
  have _ : StandardBorelSpace Y := inferInstance
  have _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let dY := CompatibleMetric.ofSelf Y
  have hdY : dY ∈ CompatibleMetric.FiniteDistClass.mk dY :=
    CompatibleMetric.FiniteDistClass.self_mem_mk dY
  rw [wasserstein1EDist_eq_iSup_lipschitz hdY
      (toRadonWasserstein1OfPolish ν₁) (toRadonWasserstein1OfPolish ν₂),
    TauCeti.WassersteinSpace.edist_def,
    TauCeti.wassersteinEDist_one_eq_iSup ν₁.hasFiniteMoment ν₂.hasFiniteMoment]
  have hlip_iff : ∀ f : Y → ℝ,
      @LipschitzWith Y ℝ dY.toMetricSpace.toPseudoEMetricSpace _ 1 f ↔ LipschitzWith 1 f :=
    fun f ↦ by
      rw [@lipschitzWith_iff_dist_le_mul Y ℝ dY.toMetricSpace.toPseudoMetricSpace _ 1 f,
        lipschitzWith_iff_dist_le_mul]
      rfl
  refine le_antisymm (iSup₂_le fun f hf ↦ le_iSup₂_of_le f ((hlip_iff f).mp hf) le_rfl)
    (iSup₂_le fun f hf ↦ le_iSup₂_of_le f ((hlip_iff f).mpr hf) le_rfl)

/-- Push `WassersteinSpace1 Y ℭY` forward along an isometric embedding `f : Y → R`. -/
private noncomputable def mapIsometricWasserstein1 {Y : Type u} {R : Type v}
    [TopologicalSpace Y] [TopologicalSpace R]
    {ℭY : CompatibleMetric.FiniteDistClass Y} {dY : CompatibleMetric Y} (hdY : dY ∈ ℭY)
    {ℭ : CompatibleMetric.FiniteDistClass R} {w : CompatibleMetric R} (hw : w ∈ ℭ)
    {f : Y → R} (hf : Topology.IsEmbedding f) (hiso : ∀ x y : Y, w (f x) (f y) = dY x y)
    (α : WassersteinSpace1 Y ℭY) : WassersteinSpace1 R ℭ := by
  have _ : T2Space Y := t2Space_of_finiteDistClass ℭY
  have _ : T2Space R := t2Space_of_finiteDistClass ℭ
  refine ⟨extRadonProb hf α.1, ?_⟩
  obtain ⟨y₀⟩ := nonempty_of_wassersteinSpace1 α
  refine (memWasserstein1_iff_of_mem hw (f y₀) (extRadonProb hf α.1)).mpr ?_
  have hd_meas : @Measurable R _ (borel R) _ (fun x : R ↦ ENNReal.ofReal (w x (f y₀))) := by
    let _ : MetricSpace R := w.toMetricSpace
    let _ : MeasurableSpace R := borel R
    have _ : BorelSpace R := ⟨rfl⟩
    exact (ENNReal.continuous_ofReal.comp (continuous_dist.comp
      (continuous_id.prodMk continuous_const))).measurable
  rw [wasserstein1EDist_dirac_right, extRadonProb_lintegral hf α.1 hd_meas]
  have heq : α.1.lintegral (fun y ↦ ENNReal.ofReal (w (f y) (f y₀))) =
      α.1.lintegral (fun y ↦ ENNReal.ofReal (dY y y₀)) := by simp_rw [hiso]
  rw [heq, ← wasserstein1EDist_dirac_right]
  exact α.2 dY hdY y₀

/-- Factoring a countable sequence `seq : ℕ → WassersteinSpace1 R ℭ` on a metric space `R` through
the closure `Yset ⊆ R` of a countable union of $\sigma$-compact supports. -/
private structure CountablePolishReduction {R : Type u} [MetricSpace R]
    {ℭ : CompatibleMetric.FiniteDistClass R} {w : CompatibleMetric R}
    (hw : w ∈ ℭ) (seq : ℕ → WassersteinSpace1 R ℭ) : Type u where
  /-- Closed separable carrier set `Yset ⊆ R`. -/
  Yset : Set R
  /-- Closedness of `Yset` in `R`. -/
  isClosed_Yset : IsClosed Yset
  /-- Separability of `Yset` in `R`. -/
  isSeparable_Yset : TopologicalSpace.IsSeparable Yset
  /-- Basepoint in `Yset`. -/
  y₀ : Yset
  /-- Pullback sequence in `TauCeti.WassersteinSpace 1 Yset`. -/
  pullSeq : ℕ → @TauCeti.WassersteinSpace 1 Yset (borel Yset) inferInstance
  /-- Pushing `(pullSeq n)` forward to `R` recovers `(seq n).1.toMeasure`. -/
  map_pullSeq_eq : ∀ n : ℕ,
    (let _ : MeasurableSpace Yset := borel Yset
     @Measure.map Yset R (borel Yset) (borel R) Subtype.val
       (((pullSeq n : ProbabilityMeasure Yset) : Measure Yset))) =
      (seq n).1.toMeasure

private noncomputable def mkCountablePolishReduction {R : Type u} [TopologicalSpace R]
    {ℭ : CompatibleMetric.FiniteDistClass R} {w : CompatibleMetric R} (hw : w ∈ ℭ)
    (seq : ℕ → WassersteinSpace1 R ℭ) :
    @CountablePolishReduction R w.toMetricSpace ℭ w hw seq := by
  let _ : MetricSpace R := w.toMetricSpace
  let _ : MeasurableSpace R := borel R
  have _ : BorelSpace R := ⟨rfl⟩
  choose S hS_sc hS_one using fun n : ℕ ↦ (seq n).1.exists_isSigmaCompact_measure_eq_one
  let U : Set R := ⋃ n : ℕ, S n
  have hU_sc : IsSigmaCompact U := isSigmaCompact_iUnion S hS_sc
  have hU_sep : TopologicalSpace.IsSeparable U := by
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp hU_sc
    let _ : SecondCountableTopology U := inferInstance
    simpa [Subtype.range_coe] using
      TopologicalSpace.isSeparable_range (continuous_subtype_val : Continuous (Subtype.val : U → R))
  let Yset : Set R := closure U
  have hY_closed : IsClosed Yset := isClosed_closure
  have hY_sep : TopologicalSpace.IsSeparable Yset := hU_sep.closure
  have hU_ne : U.Nonempty := by
    have hS0_ne : (S 0).Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 := hS_one 0; rw [hne, MeasureTheory.measure_empty] at h0; exact zero_ne_one h0
    exact ⟨hS0_ne.some, Set.mem_iUnion.mpr ⟨0, hS0_ne.some_mem⟩⟩
  let x₀ : R := hU_ne.some
  let y₀ : Yset := ⟨x₀, subset_closure hU_ne.some_mem⟩
  let _ : MeasurableSpace Yset := borel Yset
  have _ : BorelSpace Yset := ⟨rfl⟩
  have hemb : MeasurableEmbedding (Subtype.val : Yset → R) :=
    hY_closed.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hseq_Y : ∀ n : ℕ, (seq n).1.toMeasure Yset = 1 := fun n ↦
    le_antisymm (by rw [← (seq n).1.measure_univ]; exact measure_mono (Set.subset_univ _))
      (hS_one n ▸ measure_mono ((Set.subset_iUnion S n).trans subset_closure))
  let μY : ℕ → Measure Yset := fun n ↦ (seq n).1.toMeasure.comap Subtype.val
  have hμY_prob : ∀ n : ℕ, IsProbabilityMeasure (μY n) := fun n ↦ ⟨by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]; exact hseq_Y n⟩
  have hμY_map : ∀ n : ℕ, (μY n).map Subtype.val = (seq n).1.toMeasure := fun n ↦ by
    rw [hemb.map_comap, Subtype.range_coe]
    have hc := measure_compl hY_closed.measurableSet (measure_ne_top (seq n).1.toMeasure _)
    rw [(seq n).1.measure_univ, hseq_Y n, tsub_self] at hc
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc)
  let pY : ℕ → ProbabilityMeasure Yset := fun n ↦ ⟨μY n, hμY_prob n⟩
  have hμY_mom : ∀ n : ℕ, TauCeti.HasFiniteMoment 1 (pY n : Measure Yset) := fun n ↦ by
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top y₀ (pY n : Measure Yset)).mpr ?_
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have heq : (∫⁻ y : Yset, edist y₀ y ∂μY n) =
        (seq n).1.lintegral (fun x ↦ ENNReal.ofReal (w x x₀)) := by
      have h1 : (∫⁻ y : Yset, edist y₀ y ∂μY n) =
          ∫⁻ x : R, edist x₀ x ∂(seq n).1.toMeasure := by
        rw [← hμY_map n, MeasureTheory.lintegral_map (by fun_prop) hemb.measurable]; rfl
      rw [h1, RadonProbMeasure.lintegral_def]
      refine MeasureTheory.lintegral_congr fun x ↦ ?_
      rw [edist_dist, dist_comm, w.toMetricSpace_dist]
    change (∫⁻ y : Yset, edist y₀ y ∂μY n) ≠ ⊤
    rw [heq, ← wasserstein1EDist_dirac_right]; exact ((seq n).2 w hw x₀).ne
  exact ⟨Yset, hY_closed, hY_sep, y₀, fun n ↦ TauCeti.WassersteinSpace.mk (pY n) (hμY_mom n),
    fun n ↦ (congrArg (fun q : ProbabilityMeasure Yset ↦ (q : Measure Yset).map Subtype.val)
      (TauCeti.WassersteinSpace.coe_mk (pY n) (hμY_mom n))).trans (hμY_map n)⟩

/-- Convergence characterization on a complete metric space `(R, w)`: a sequence `μs` in
`WassersteinSpace1 R ℭ` converges to `μ` in `wasserstein1Dist hw` if and only if
`(μs i).1.integral f → μ.1.integral f` for every continuous `f ∈ MetricPlusConst w`. -/
theorem tendsto_wasserstein1Dist_iff_of_isComplete {R : Type u} [TopologicalSpace R]
    {ℭ : CompatibleMetric.FiniteDistClass R} {w : CompatibleMetric R} (hw : w ∈ ℭ)
    (hwc : w.IsComplete) {μs : ℕ → WassersteinSpace1 R ℭ} {μ : WassersteinSpace1 R ℭ} :
    Tendsto (fun i ↦ wasserstein1Dist hw (μs i) μ) atTop (𝓝 0) ↔
      ∀ f : R → ℝ, Continuous f → MemMetricPlusConst w f →
        Tendsto (fun i ↦ (μs i).1.integral f) atTop (𝓝 (μ.1.integral f)) := by
  let _ : MetricSpace R := w.toMetricSpace
  have _ : CompleteSpace R := hwc
  let seq : ℕ → WassersteinSpace1 R ℭ := fun n ↦ Nat.casesOn n μ μs
  let red := mkCountablePolishReduction hw seq
  let Y := ↥red.Yset
  have _ : CompleteSpace Y := red.isClosed_Yset.completeSpace_coe
  have _ : SeparableSpace Y := red.isSeparable_Yset.separableSpace
  have _ : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have _ : PolishSpace Y := ⟨⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have _ : StandardBorelSpace Y := inferInstance
  have _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let ν : TauCeti.WassersteinSpace 1 Y := red.pullSeq 0
  let νs : ℕ → TauCeti.WassersteinSpace 1 Y := fun i ↦ red.pullSeq (i + 1)
  let dY := CompatibleMetric.ofSelf Y
  have hdY : dY ∈ CompatibleMetric.FiniteDistClass.mk dY :=
    CompatibleMetric.FiniteDistClass.self_mem_mk dY
  have hj_emb : Topology.IsEmbedding (Subtype.val : Y → R) := Topology.IsEmbedding.subtypeVal
  have hj_iso : ∀ a b : Y, w a.1 b.1 = dY a b := fun _ _ ↦ rfl
  have hext_eq : ∀ n : ℕ,
      extRadonProb hj_emb (toRadonWasserstein1OfPolish (red.pullSeq n)).1 = (seq n).1 :=
    fun n ↦ RadonProbMeasure.ext (red.map_pullSeq_eq n)
  have hdist_eq : ∀ i : ℕ, wasserstein1Dist hw (μs i) μ = dist (νs i) ν := fun i ↦ by
    have h1 := wasserstein1EDist_extRadonProb_eq hdY hw hj_emb hj_iso
      (toRadonWasserstein1OfPolish (νs i)) (toRadonWasserstein1OfPolish ν)
    rw [hext_eq (i + 1), hext_eq 0] at h1
    have hed : wasserstein1EDist w (μs i).1 μ.1 = edist (νs i) ν :=
      h1.trans (wasserstein1EDist_toRadonWasserstein1OfPolish_eq (νs i) ν)
    change (wasserstein1EDist w (μs i).1 μ.1).toReal = dist (νs i) ν
    rw [hed, dist_edist]
  have hint_eq : ∀ (n : ℕ) (f : R → ℝ), Continuous f →
      ∫ y : Y, f y.1 ∂(((red.pullSeq n : ProbabilityMeasure Y) : Measure Y)) =
        (seq n).1.integral f := fun n f hf ↦ by
    have h1 := (extRadonProb_integral_of_continuous hj_emb
      (toRadonWasserstein1OfPolish (red.pullSeq n)).1 hf).symm
    rwa [hext_eq n] at h1
  have hconv_iff : Tendsto (fun i ↦ wasserstein1Dist hw (μs i) μ) atTop (𝓝 0) ↔
      Tendsto νs atTop (𝓝 ν) := by simp_rw [hdist_eq]; exact tendsto_iff_dist_tendsto_zero.symm
  rw [hconv_iff, MeasureTheory.tendsto_wassersteinSpace_iff_forall_tendsto_integral_p_growth
    (p := 1) ENNReal.one_ne_top red.y₀]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine ⟨fun h f hfc hfm ↦ ?_, fun h g hgc ⟨C, hgC⟩ ↦ ?_⟩
  · obtain ⟨A, hA, B, hB, p, hbound⟩ := hfm
    let C : ℝ := max A (A * w red.y₀.1 p + B)
    have hgrowth : ∀ y : Y, |f y.1| ≤ C * (1 + dist y red.y₀) := fun y ↦ by
      have htri : w y.1 p ≤ dist y red.y₀ + w red.y₀.1 p := w.dist_triangle y.1 red.y₀.1 p
      nlinarith [hbound y.1, le_max_left A (A * w red.y₀.1 p + B),
        le_max_right A (A * w red.y₀.1 p + B), (dist_nonneg : 0 ≤ dist y red.y₀)]
    have hlim := h (fun y : Y ↦ f y.1) (hfc.comp continuous_subtype_val) ⟨C, hgrowth⟩
    have h0 : ∫ y : Y, f y.1 ∂(((ν : ProbabilityMeasure Y) : Measure Y)) = μ.1.integral f :=
      hint_eq 0 f hfc
    rw [← h0]
    exact hlim.congr fun i ↦ hint_eq (i + 1) f hfc
  · let C' : ℝ := max C 1
    have hC'0 : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
    let denom : R → ℝ := fun x ↦ C' * (1 + w x red.y₀.1)
    have hdenom_cont : Continuous denom :=
      continuous_const.mul (continuous_const.add (continuous_id.dist continuous_const))
    have hdenom_pos : ∀ x : R, 0 < denom x := fun x ↦
      mul_pos hC'0 (add_pos_of_pos_of_nonneg one_pos (w.dist_nonneg x red.y₀.1))
    let hfun : C(Y, ℝ) := ⟨fun y ↦ g y / denom y.1,
      hgc.div (hdenom_cont.comp continuous_subtype_val) fun y ↦ (hdenom_pos y.1).ne'⟩
    have hh_mem : ∀ y : Y, hfun y ∈ Set.Icc (-1 : ℝ) 1 := fun y ↦ by
      rw [Set.mem_Icc, ← abs_le]
      change |g y / denom y.1| ≤ 1
      rw [abs_div, abs_of_pos (hdenom_pos y.1), div_le_one (hdenom_pos y.1)]
      have hwy : w y.1 red.y₀.1 = dist y red.y₀ := rfl
      exact (hgC y).trans (by
        dsimp [denom]; rw [hwy]
        exact mul_le_mul_of_nonneg_right (le_max_left C 1) (add_nonneg zero_le_one dist_nonneg))
    obtain ⟨H, hH_mem, hH_rest⟩ :=
      ContinuousMap.exists_restrict_eq_forall_mem_of_closed hfun hh_mem
        ⟨0, by norm_num⟩ red.isClosed_Yset
    let F : R → ℝ := fun x ↦ H x * denom x
    have hF_cont : Continuous F := H.continuous.mul hdenom_cont
    have hF_mem : MemMetricPlusConst w F := by
      refine ⟨C', hC'0, C', hC'0, red.y₀.1, fun x ↦ ?_⟩
      rw [abs_mul, abs_of_pos (hdenom_pos x)]
      calc
        |H x| * denom x ≤ 1 * denom x :=
          mul_le_mul_of_nonneg_right (abs_le.mpr (hH_mem x)) (hdenom_pos x).le
        _ = C' * w x red.y₀.1 + C' := by dsimp [denom]; ring
    have hFY : ∀ y : Y, F y.1 = g y := fun y ↦ by
      have hHy : H y.1 = g y / denom y.1 := congrArg (fun φ : C(Y, ℝ) ↦ φ y) hH_rest
      dsimp [F]; rw [hHy, div_mul_cancel₀ _ (hdenom_pos y.1).ne']
    have hlim := h F hF_cont hF_mem
    have h0 : ∫ y : Y, F y.1 ∂(((ν : ProbabilityMeasure Y) : Measure Y)) = μ.1.integral F :=
      hint_eq 0 F hF_cont
    have heq_0 : μ.1.integral F = ∫ y : Y, g y ∂(((ν : ProbabilityMeasure Y) : Measure Y)) := by
      rw [← h0]; exact MeasureTheory.integral_congr_ae (.of_forall hFY)
    rw [← heq_0]
    refine hlim.congr fun i ↦ ?_
    have hi : ∫ y : Y, F y.1 ∂(((νs i : ProbabilityMeasure Y) : Measure Y)) =
        (μs i).1.integral F := hint_eq (i + 1) F hF_cont
    rw [← hi]; exact MeasureTheory.integral_congr_ae (.of_forall hFY)

end CompleteSpaceBridge

/-! ### 3. McShane–Whitney Lipschitz Approximations on the Completion -/

section McShaneWhitneyApprox

/-- Upper Whitney-type envelope `W_{f, r}(x) = ⨆ q : Z, (f q - r * dist x (coe d q))` on
`MetricCompletion d`. -/
noncomputable def whitneyUpperApprox {Z : Type u} [TopologicalSpace Z] (d : CompatibleMetric Z)
    (f : Z → ℝ) (r : ℝ) (x : MetricCompletion d) : ℝ :=
  ⨆ q : Z, (f q - r * dist x (MetricCompletion.coe d q))

/-- Definitional unfolding of `whitneyUpperApprox`. -/
lemma whitneyUpperApprox_def {Z : Type u} [TopologicalSpace Z] (d : CompatibleMetric Z)
    (f : Z → ℝ) (r : ℝ) (x : MetricCompletion d) :
    whitneyUpperApprox d f r x = ⨆ q : Z, (f q - r * dist x (MetricCompletion.coe d q)) := rfl

/-- Lower McShane-type envelope `M_{f, r}(x) = ⨅ q : Z, (f q + r * dist x (coe d q))` on
`MetricCompletion d`. -/
noncomputable def mcshaneLowerApprox {Z : Type u} [TopologicalSpace Z] (d : CompatibleMetric Z)
    (f : Z → ℝ) (r : ℝ) (x : MetricCompletion d) : ℝ :=
  ⨅ q : Z, (f q + r * dist x (MetricCompletion.coe d q))

/-- Definitional unfolding of `mcshaneLowerApprox`. -/
lemma mcshaneLowerApprox_def {Z : Type u} [TopologicalSpace Z] (d : CompatibleMetric Z)
    (f : Z → ℝ) (r : ℝ) (x : MetricCompletion d) :
    mcshaneLowerApprox d f r x = ⨅ q : Z, (f q + r * dist x (MetricCompletion.coe d q)) := rfl

private lemma bddAbove_whitneyUpperApprox_range {Z : Type u} [TopologicalSpace Z]
    (d : CompatibleMetric Z) {f : Z → ℝ} {A B r : ℝ} {p : Z} (hA : 0 < A)
    (hbound : ∀ q : Z, |f q| ≤ A * d q p + B) (hr : A ≤ r) (x : MetricCompletion d) :
    BddAbove (Set.range fun q : Z ↦ f q - r * dist x (MetricCompletion.coe d q)) := by
  refine ⟨A * dist x (MetricCompletion.coe d p) + B, ?_⟩
  rintro _ ⟨q, rfl⟩
  have htri : d q p ≤ dist x (MetricCompletion.coe d q) + dist x (MetricCompletion.coe d p) := by
    rw [← MetricCompletion.dist_coe d q p, dist_comm x (MetricCompletion.coe d q)]
    exact dist_triangle (MetricCompletion.coe d q) x (MetricCompletion.coe d p)
  nlinarith [(le_abs_self (f q)).trans (hbound q),
    mul_le_mul_of_nonneg_right hr (dist_nonneg : 0 ≤ dist x (MetricCompletion.coe d q))]

private lemma whitneyUpperApprox_le_linear {Z : Type u} [TopologicalSpace Z]
    (d : CompatibleMetric Z) {f : Z → ℝ} {A B r : ℝ} {p : Z} (hA : 0 < A)
    (hbound : ∀ q : Z, |f q| ≤ A * d q p + B) (hr : A ≤ r) (x : MetricCompletion d) :
    whitneyUpperApprox d f r x ≤ A * dist x (MetricCompletion.coe d p) + B := by
  have _ : Nonempty Z := ⟨p⟩
  rw [whitneyUpperApprox_def]
  refine ciSup_le fun q ↦ ?_
  have htri : d q p ≤ dist x (MetricCompletion.coe d q) + dist x (MetricCompletion.coe d p) := by
    rw [← MetricCompletion.dist_coe d q p, dist_comm x (MetricCompletion.coe d q)]
    exact dist_triangle (MetricCompletion.coe d q) x (MetricCompletion.coe d p)
  nlinarith [(le_abs_self (f q)).trans (hbound q),
    mul_le_mul_of_nonneg_right hr (dist_nonneg : 0 ≤ dist x (MetricCompletion.coe d q))]

private lemma le_whitneyUpperApprox_coe {Z : Type u} [TopologicalSpace Z]
    (d : CompatibleMetric Z) {f : Z → ℝ} {A B r : ℝ} {p : Z} (hA : 0 < A)
    (hbound : ∀ q : Z, |f q| ≤ A * d q p + B) (hr : A ≤ r) (x : Z) :
    f x ≤ whitneyUpperApprox d f r (MetricCompletion.coe d x) := by
  rw [whitneyUpperApprox_def]
  have hle : f x - r * dist (MetricCompletion.coe d x) (MetricCompletion.coe d x) ≤
      ⨆ q : Z, (f q - r * dist (MetricCompletion.coe d x) (MetricCompletion.coe d q)) :=
    le_ciSup (bddAbove_whitneyUpperApprox_range d hA hbound hr (MetricCompletion.coe d x)) x
  rwa [dist_self, mul_zero, sub_zero] at hle

private lemma lipschitzWith_whitneyUpperApprox {Z : Type u} [TopologicalSpace Z]
    (d : CompatibleMetric Z) {f : Z → ℝ} {A B r : ℝ} {p : Z} (hA : 0 < A)
    (hbound : ∀ q : Z, |f q| ≤ A * d q p + B) (hr : A ≤ r) :
    LipschitzWith (Real.toNNReal r) (whitneyUpperApprox d f r) := by
  have _ : Nonempty Z := ⟨p⟩
  have hr0 : 0 ≤ r := hA.le.trans hr
  have hone : ∀ x y : MetricCompletion d,
      whitneyUpperApprox d f r x ≤ whitneyUpperApprox d f r y + r * dist x y := fun x y ↦ by
    rw [whitneyUpperApprox_def]
    refine ciSup_le fun q ↦ ?_
    have hqy : f q - r * dist y (MetricCompletion.coe d q) ≤ whitneyUpperApprox d f r y :=
      le_ciSup (bddAbove_whitneyUpperApprox_range d hA hbound hr y) q
    have htri : dist y (MetricCompletion.coe d q) ≤
        dist x y + dist x (MetricCompletion.coe d q) := by
      rw [dist_comm x y]; exact dist_triangle y x (MetricCompletion.coe d q)
    nlinarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal r hr0]
  exact abs_sub_le_iff.mpr ⟨by linarith [hone x y], by rw [dist_comm]; linarith [hone y x]⟩

/-- Duality identity `mcshaneLowerApprox d f r x = - whitneyUpperApprox d (-f) r x` whenever the
defining family is bounded by a linear growth condition and `A ≤ r`. -/
theorem mcshaneLowerApprox_eq_neg_whitneyUpperApprox_neg {Z : Type u} [TopologicalSpace Z]
    (d : CompatibleMetric Z) {f : Z → ℝ} {A B r : ℝ} {p : Z} (hA : 0 < A)
    (hbound : ∀ q : Z, |f q| ≤ A * d q p + B) (hr : A ≤ r) (x : MetricCompletion d) :
    mcshaneLowerApprox d f r x = -whitneyUpperApprox d (-f) r x := by
  have _ : Nonempty Z := ⟨p⟩
  have hbound_neg : ∀ q : Z, |(-f) q| ≤ A * d q p + B := fun q ↦ by
    simpa only [Pi.neg_apply, abs_neg] using hbound q
  have hbdd_sup := bddAbove_whitneyUpperApprox_range d hA hbound_neg hr x
  have hbdd_inf : BddBelow (Set.range fun q : Z ↦ f q + r * dist x (MetricCompletion.coe d q)) := by
    obtain ⟨M, hM⟩ := hbdd_sup
    exact ⟨-M, by rintro _ ⟨q, rfl⟩; linarith [show -f q - r * _ ≤ M from hM ⟨q, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · rw [le_neg, whitneyUpperApprox_def]
    refine ciSup_le fun q ↦ ?_
    have hq : mcshaneLowerApprox d f r x ≤ f q + r * dist x (MetricCompletion.coe d q) :=
      ciInf_le hbdd_inf q
    change -f q - r * dist x (MetricCompletion.coe d q) ≤ -mcshaneLowerApprox d f r x
    linarith
  · rw [mcshaneLowerApprox_def]
    refine le_ciInf fun q ↦ ?_
    have hq : -f q - r * dist x (MetricCompletion.coe d q) ≤ whitneyUpperApprox d (-f) r x :=
      le_ciSup hbdd_sup q
    linarith

private lemma tendsto_whitneyUpperApprox_coe {Z : Type u} [TopologicalSpace Z]
    (d : CompatibleMetric Z) {f : Z → ℝ} (hf_cont : Continuous f) {A B : ℝ} {p : Z}
    (hA : 0 < A) (hbound : ∀ q : Z, |f q| ≤ A * d q p + B) (x : Z) :
    Tendsto (fun r : ℝ ↦ whitneyUpperApprox d f r (MetricCompletion.coe d x)) atTop (𝓝 (f x)) := by
  let _ : MetricSpace Z := d.toMetricSpace
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x)) (ε / 2)
    (half_pos hε)
  let Bx : ℝ := A * d x p + B
  have hlin_x : ∀ q : Z, f q - A * d x q ≤ Bx := fun q ↦ by
    have htri : d q p ≤ d x q + d x p := by rw [d.dist_comm x q]; exact d.dist_triangle q x p
    nlinarith [(le_abs_self (f q)).trans (hbound q)]
  have hfx_le : f x ≤ Bx := by simpa only [d.dist_self x, mul_zero, sub_zero] using hlin_x x
  let k : ℝ := (Bx - f x + 1) / δ
  have hk_pos : 0 < k := div_pos (by linarith) hδ
  filter_upwards [Filter.eventually_ge_atTop (A + k)] with r hr
  have hrA : A ≤ r := by linarith
  have hlow := le_whitneyUpperApprox_coe d hA hbound hrA x
  have hhigh : whitneyUpperApprox d f r (MetricCompletion.coe d x) ≤ f x + ε / 2 := by
    have _ : Nonempty Z := ⟨p⟩
    rw [whitneyUpperApprox_def]
    refine ciSup_le fun q ↦ ?_
    rw [MetricCompletion.dist_coe d x q]
    by_cases hqδ : d x q < δ
    · have hq' : dist q x < δ := by rwa [d.toMetricSpace_dist, d.dist_comm]
      have hclose : |f q - f x| < ε / 2 := by simpa only [Real.dist_eq] using hcont_δ hq'
      linarith [(le_abs_self (f q - f x)).trans hclose.le,
        mul_nonneg (hA.le.trans hrA) (d.dist_nonneg x q)]
    · push Not at hqδ
      have hkd : Bx - f x + 1 ≤ k * d x q := by
        have h1 := mul_le_mul_of_nonneg_left hqδ hk_pos.le
        have h2 : k * δ = Bx - f x + 1 := div_mul_cancel₀ _ hδ.ne'
        linarith
      linarith [mul_le_mul_of_nonneg_right hr (d.dist_nonneg x q), hlin_x q]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Two-sided McShane–Whitney Lipschitz approximation on `MetricCompletion d`: for any `d, e ∈ ℭ`,
`μ : WassersteinSpace1 Z ℭ`, continuous `f ∈ MetricPlusConst e`, and `ε > 0`, there exist `r > 0`
and `r`-Lipschitz functions `M, W : MetricCompletion d → ℝ` in `MetricPlusConst d^◇` sandwiching `f`
on `Z` with `∫ (W - f) dμ < ε` and `∫ (f - M) dμ < ε`. -/
theorem exists_lipschitz_metricPlusConst_approx {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) (μ : WassersteinSpace1 Z ℭ) {f : Z → ℝ}
    (hf_cont : Continuous f) (hf_mem : MemMetricPlusConst e f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ M W : MetricCompletion d → ℝ,
      LipschitzWith (Real.toNNReal r) M ∧
      LipschitzWith (Real.toNNReal r) W ∧
      MemMetricPlusConst (MetricCompletion.compatibleMetric d) M ∧
      MemMetricPlusConst (MetricCompletion.compatibleMetric d) W ∧
      (∀ x : Z, M (MetricCompletion.coe d x) ≤ f x ∧ f x ≤ W (MetricCompletion.coe d x)) ∧
      μ.1.integral (fun x ↦ W (MetricCompletion.coe d x) - f x) < ε ∧
      μ.1.integral (fun x ↦ f x - M (MetricCompletion.coe d x)) < ε := by
  obtain ⟨A, hA, B, hB, p, hbound⟩ :=
    (memMetricPlusConst_iff_of_mem_finiteDistClass hd he f).mpr hf_mem
  have hbound_neg : ∀ q : Z, |(-f) q| ≤ A * d q p + B := fun q ↦ by
    simpa only [Pi.neg_apply, abs_neg] using hbound q
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  let dom : Z → ℝ := fun x ↦ (2 * A) * d x p + 2 * B
  have hdom_cont : Continuous dom := by
    let _ : MetricSpace Z := d.toMetricSpace
    exact (continuous_const.mul (continuous_id.dist continuous_const)).add continuous_const
  have hdom_mem : MemMetricPlusConst d dom := ⟨2 * A, by positivity, 2 * B, by positivity, p,
    fun x ↦ by rw [abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (d.dist_nonneg x p))
      (by positivity))]⟩
  have hdom_int : Integrable dom μ.1.toMeasure := hdom_mem.integrable hd μ hdom_cont
  let rn : ℕ → ℝ := fun n ↦ A + (n : ℝ) + 1
  have hrn_ge : ∀ n : ℕ, A ≤ rn n := fun n ↦ by dsimp [rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n ↦ hA.trans_le (hrn_ge n)
  have hrn_top : Tendsto rn atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := A + 1))).congr
      fun n ↦ by dsimp [rn]; ring
  have hupper_lim : ∀ g : Z → ℝ, Continuous g → (∀ q : Z, |g q| ≤ A * d q p + B) →
      Tendsto (fun n : ℕ ↦ μ.1.integral
        (fun x ↦ whitneyUpperApprox d g (rn n) (MetricCompletion.coe d x) - g x))
        atTop (𝓝 0) := fun g hg_cont hg_bdd ↦ by
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun x ↦ whitneyUpperApprox d g (rn n) (MetricCompletion.coe d x) - g x)
        μ.1.toMeasure := fun n ↦
      (((lipschitzWith_whitneyUpperApprox d hA hg_bdd (hrn_ge n)).continuous.comp
        (MetricCompletion.isEmbedding_coe d).continuous).sub hg_cont).aestronglyMeasurable
    have hnorm : ∀ n : ℕ, ∀ᵐ x ∂μ.1.toMeasure,
        ‖whitneyUpperApprox d g (rn n) (MetricCompletion.coe d x) - g x‖ ≤ dom x := fun n ↦
      .of_forall fun x ↦ by
        have hlow := le_whitneyUpperApprox_coe d hA hg_bdd (hrn_ge n) x
        have hup := whitneyUpperApprox_le_linear d hA hg_bdd (hrn_ge n) (MetricCompletion.coe d x)
        rw [MetricCompletion.dist_coe d x p] at hup
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlow)]
        dsimp [dom]; linarith [(neg_le_abs (g x)).trans (hg_bdd x)]
    have hpt : ∀ᵐ x ∂μ.1.toMeasure, Tendsto
        (fun n : ℕ ↦ whitneyUpperApprox d g (rn n) (MetricCompletion.coe d x) - g x)
        atTop (𝓝 0) := .of_forall fun x ↦ by
      simpa only [Function.comp_def, sub_self] using
        ((tendsto_whitneyUpperApprox_coe d hg_cont hA hg_bdd x).comp hrn_top).sub_const (g x)
    simpa only [MeasureTheory.integral_zero, RadonProbMeasure.integral_def] using
      MeasureTheory.tendsto_integral_of_dominated_convergence dom hmeas hdom_int hnorm hpt
  obtain ⟨N, hNW, hNM⟩ := (((hupper_lim f hf_cont hbound).eventually (gt_mem_nhds hε)).and
    ((hupper_lim (-f) hf_cont.neg hbound_neg).eventually (gt_mem_nhds hε))).exists
  let r := rn N; let M := mcshaneLowerApprox d f r; let W := whitneyUpperApprox d f r
  have _ : Nonempty (MetricCompletion d) := ⟨MetricCompletion.coe d p⟩
  have hW_lip : LipschitzWith (Real.toNNReal r) W :=
    lipschitzWith_whitneyUpperApprox d hA hbound (hrn_ge N)
  have hM_eq : M = fun z ↦ -whitneyUpperApprox d (-f) r z :=
    funext fun z ↦ mcshaneLowerApprox_eq_neg_whitneyUpperApprox_neg d hA hbound (hrn_ge N) z
  have hM_lip : LipschitzWith (Real.toNNReal r) M := by
    rw [hM_eq]; exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using
        (lipschitzWith_whitneyUpperApprox d hA hbound_neg (hrn_ge N)).dist_le_mul x y
  have hW_lip_cm : @LipschitzWith (MetricCompletion d) ℝ
      (MetricCompletion.compatibleMetric d).toMetricSpace.toPseudoEMetricSpace _
      (Real.toNNReal r) W := fun x y ↦ by
    change edist (W x) (W y) ≤ Real.toNNReal r * edist x y; exact hW_lip x y
  have hM_lip_cm : @LipschitzWith (MetricCompletion d) ℝ
      (MetricCompletion.compatibleMetric d).toMetricSpace.toPseudoEMetricSpace _
      (Real.toNNReal r) M := fun x y ↦ by
    change edist (M x) (M y) ≤ Real.toNNReal r * edist x y; exact hM_lip x y
  refine ⟨r, hrn_pos N, M, W, hM_lip, hW_lip,
    MemMetricPlusConst.of_lipschitzWith (MetricCompletion.compatibleMetric d) hM_lip_cm,
    MemMetricPlusConst.of_lipschitzWith (MetricCompletion.compatibleMetric d) hW_lip_cm,
    fun x ↦ ⟨?_, le_whitneyUpperApprox_coe d hA hbound (hrn_ge N) x⟩, hNW, ?_⟩
  · rw [hM_eq]
    have h := le_whitneyUpperApprox_coe d hA hbound_neg (hrn_ge N) x
    change -whitneyUpperApprox d (-f) r (MetricCompletion.coe d x) ≤ f x
    change -f x ≤ whitneyUpperApprox d (-f) r (MetricCompletion.coe d x) at h; linarith
  · have hcongr : (fun x ↦ f x - M (MetricCompletion.coe d x)) =
        (fun x ↦ whitneyUpperApprox d (-f) r (MetricCompletion.coe d x) - (-f) x) := by
      ext x; rw [hM_eq]; dsimp; ring
    rwa [hcongr]

end McShaneWhitneyApprox

/-! ### 4. Convergence on Incomplete Spaces, Topology Independence, Isometry, and Completeness -/

section WassersteinTopologyAndCompleteness

private noncomputable def completionLiftWasserstein1 {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (μ : WassersteinSpace1 Z ℭ) :
    WassersteinSpace1 (MetricCompletion d) (MetricCompletion.finiteDistClass d) :=
  mapIsometricWasserstein1 hd
    (CompatibleMetric.FiniteDistClass.self_mem_mk (MetricCompletion.compatibleMetric d))
    (MetricCompletion.isEmbedding_coe d) (MetricCompletion.dist_coe d) μ

private lemma completionLiftWasserstein1_integral_of_continuous {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (μ : WassersteinSpace1 Z ℭ) {F : MetricCompletion d → ℝ} (hF : Continuous F) :
    (completionLiftWasserstein1 hd μ).1.integral F =
      μ.1.integral (fun x ↦ F (MetricCompletion.coe d x)) :=
  extRadonProb_integral_of_continuous (MetricCompletion.isEmbedding_coe d) μ.1 hF

private lemma memMetricPlusConst_comp_coe {Z : Type u} [TopologicalSpace Z] [Nonempty Z]
    (d : CompatibleMetric Z) {F : MetricCompletion d → ℝ}
    (hF : MemMetricPlusConst (MetricCompletion.compatibleMetric d) F) :
    MemMetricPlusConst d (fun x ↦ F (MetricCompletion.coe d x)) := by
  obtain ⟨x₀⟩ := ‹Nonempty Z›
  obtain ⟨A, hA, B, hB, q, hbound⟩ := hF
  refine ⟨A, hA, A * dist (MetricCompletion.coe d x₀) q + B,
    add_pos_of_nonneg_of_pos (mul_nonneg hA.le dist_nonneg) hB, x₀, fun x ↦ ?_⟩
  have htri : dist (MetricCompletion.coe d x) q ≤
      d x x₀ + dist (MetricCompletion.coe d x₀) q := by
    rw [← MetricCompletion.dist_coe d x x₀]
    exact dist_triangle (MetricCompletion.coe d x) (MetricCompletion.coe d x₀) q
  have hFx : |F (MetricCompletion.coe d x)| ≤ A * dist (MetricCompletion.coe d x) q + B :=
    hbound (MetricCompletion.coe d x)
  nlinarith

/-- Portmanteau-type characterization of $1$-Wasserstein convergence on an arbitrary (not
necessarily complete) metrizable space `(Z, d)`: `wasserstein1Dist hd (μs i) μ → 0` if and only if
`(μs i).1.integral f → μ.1.integral f` for every continuous `f ∈ MetricPlusConst d`. -/
theorem tendsto_wasserstein1Dist_iff {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {μs : ℕ → WassersteinSpace1 Z ℭ} {μ : WassersteinSpace1 Z ℭ} :
    Tendsto (fun i ↦ wasserstein1Dist hd (μs i) μ) atTop (𝓝 0) ↔
      ∀ f : Z → ℝ, Continuous f → MemMetricPlusConst d f →
        Tendsto (fun i ↦ (μs i).1.integral f) atTop (𝓝 (μ.1.integral f)) := by
  have _ : Nonempty Z := nonempty_of_wassersteinSpace1 μ
  have hd_comp : MetricCompletion.compatibleMetric d ∈ MetricCompletion.finiteDistClass d :=
    CompatibleMetric.FiniteDistClass.self_mem_mk (MetricCompletion.compatibleMetric d)
  have hcomp : (MetricCompletion.compatibleMetric d).IsComplete :=
    isComplete_ofSelf (MetricCompletion d)
  let μs' := fun i ↦ completionLiftWasserstein1 hd (μs i)
  let μ' := completionLiftWasserstein1 hd μ
  have hdist_eq : (fun i ↦ wasserstein1Dist hd (μs i) μ) =
      (fun i ↦ wasserstein1Dist hd_comp (μs' i) μ') :=
    funext fun i ↦ (wasserstein1Dist_completion_eq hd (μs i) μ).symm
  rw [hdist_eq, tendsto_wasserstein1Dist_iff_of_isComplete hd_comp hcomp]
  refine ⟨fun hcomp_int f hf_cont hf_mem ↦ ?_, fun hint F hF_cont hF_mem ↦ ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r, -, M, W, hM_lip, hW_lip, hM_mem, hW_mem, hMW_le, hW_err, hM_err⟩ :=
      exists_lipschitz_metricPlusConst_approx hd hd μ hf_cont hf_mem (half_pos hε)
    let Mz : Z → ℝ := fun x ↦ M (MetricCompletion.coe d x)
    let Wz : Z → ℝ := fun x ↦ W (MetricCompletion.coe d x)
    have hMz_cont : Continuous Mz :=
      hM_lip.continuous.comp (MetricCompletion.isEmbedding_coe d).continuous
    have hWz_cont : Continuous Wz :=
      hW_lip.continuous.comp (MetricCompletion.isEmbedding_coe d).continuous
    have hMz_mem : MemMetricPlusConst d Mz := memMetricPlusConst_comp_coe d hM_mem
    have hWz_mem : MemMetricPlusConst d Wz := memMetricPlusConst_comp_coe d hW_mem
    have hM_conv : Tendsto (fun i ↦ (μs i).1.integral Mz) atTop (𝓝 (μ.1.integral Mz)) := by
      rw [← completionLiftWasserstein1_integral_of_continuous hd μ hM_lip.continuous]
      exact (hcomp_int M hM_lip.continuous hM_mem).congr fun i ↦
        completionLiftWasserstein1_integral_of_continuous hd (μs i) hM_lip.continuous
    have hW_conv : Tendsto (fun i ↦ (μs i).1.integral Wz) atTop (𝓝 (μ.1.integral Wz)) := by
      rw [← completionLiftWasserstein1_integral_of_continuous hd μ hW_lip.continuous]
      exact (hcomp_int W hW_lip.continuous hW_mem).congr fun i ↦
        completionLiftWasserstein1_integral_of_continuous hd (μs i) hW_lip.continuous
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hM_conv (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hW_conv (ε / 2) (half_pos hε)
    let _ : MeasurableSpace Z := borel Z
    have hsub_W : μ.1.integral Wz - μ.1.integral f < ε / 2 := by
      rwa [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def,
        ← MeasureTheory.integral_sub (hWz_mem.integrable hd μ hWz_cont)
          (hf_mem.integrable hd μ hf_cont)]
    have hsub_M : μ.1.integral f - μ.1.integral Mz < ε / 2 := by
      rwa [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def,
        ← MeasureTheory.integral_sub (hf_mem.integrable hd μ hf_cont)
          (hMz_mem.integrable hd μ hMz_cont)]
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    have hle_Mf : (μs i).1.integral Mz ≤ (μs i).1.integral f :=
      MeasureTheory.integral_mono (hMz_mem.integrable hd (μs i) hMz_cont)
        (hf_mem.integrable hd (μs i) hf_cont) fun x ↦ (hMW_le x).1
    have hle_fW : (μs i).1.integral f ≤ (μs i).1.integral Wz :=
      MeasureTheory.integral_mono (hf_mem.integrable hd (μs i) hf_cont)
        (hWz_mem.integrable hd (μs i) hWz_cont) fun x ↦ (hMW_le x).2
    have hMi := hN₁ i ((le_max_left N₁ N₂).trans hi)
    have hWi := hN₂ i ((le_max_right N₁ N₂).trans hi)
    rw [Real.dist_eq, abs_lt] at hMi hWi ⊢; exact ⟨by linarith, by linarith⟩
  · let f : Z → ℝ := fun x ↦ F (MetricCompletion.coe d x)
    have hf_cont : Continuous f := hF_cont.comp (MetricCompletion.isEmbedding_coe d).continuous
    rw [completionLiftWasserstein1_integral_of_continuous hd μ hF_cont]
    exact (hint f hf_cont (memMetricPlusConst_comp_coe d hF_mem)).congr fun i ↦
      (completionLiftWasserstein1_integral_of_continuous hd (μs i) hF_cont).symm

private lemma topologicalSpace_le_wasserstein1MetricSpace {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    (wasserstein1MetricSpace hd).toUniformSpace.toTopologicalSpace ≤
      (wasserstein1MetricSpace he).toUniformSpace.toTopologicalSpace := by
  rw [TopologicalSpace.le_def]; intro U hU
  rw [@Metric.isOpen_iff _ (wasserstein1MetricSpace he).toPseudoMetricSpace] at hU
  rw [@Metric.isOpen_iff _ (wasserstein1MetricSpace hd).toPseudoMetricSpace]
  intro μ hμU; by_contra hnot; push Not at hnot
  have hex : ∀ n : ℕ, ∃ ν : WassersteinSpace1 Z ℭ,
      wasserstein1Dist hd ν μ < 1 / ((n : ℝ) + 1) ∧ ν ∉ U := fun n ↦ by
    obtain ⟨ν, hνd, hνU⟩ := Set.not_subset.mp (hnot (1 / ((n : ℝ) + 1)) (by positivity))
    exact ⟨ν, (@Metric.mem_ball (WassersteinSpace1 Z ℭ)
      (wasserstein1MetricSpace hd).toPseudoMetricSpace μ ν _).mp hνd, hνU⟩
  choose νs hνs_dist hνs_notU using hex
  have htend_d : Tendsto (fun n ↦ wasserstein1Dist hd (νs n) μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ wasserstein1Dist_nonneg hd (νs n) μ)
      (fun n ↦ (hνs_dist n).le)
  have htend_e : Tendsto (fun n ↦ wasserstein1Dist he (νs n) μ) atTop (𝓝 0) :=
    (tendsto_wasserstein1Dist_iff he).mpr fun f hf_cont hf_mem ↦
      (tendsto_wasserstein1Dist_iff hd).mp htend_d f hf_cont
        ((memMetricPlusConst_iff_of_mem_finiteDistClass hd he f).mpr hf_mem)
  obtain ⟨ε, hε, hball⟩ := hU μ hμU
  obtain ⟨N, hN⟩ := (htend_e.eventually (gt_mem_nhds hε)).exists
  exact hνs_notU N (hball ((@Metric.mem_ball (WassersteinSpace1 Z ℭ)
    (wasserstein1MetricSpace he).toPseudoMetricSpace μ (νs N) ε).mpr hN))

/-- Any two compatible metrics `d, e ∈ ℭ` generate the exact same topology on
`WassersteinSpace1 Z ℭ`. -/
theorem wasserstein1MetricSpace_eq_topologicalSpace {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    (wasserstein1MetricSpace hd).toUniformSpace.toTopologicalSpace =
      (wasserstein1MetricSpace he).toUniformSpace.toTopologicalSpace :=
  le_antisymm (topologicalSpace_le_wasserstein1MetricSpace hd he)
    (topologicalSpace_le_wasserstein1MetricSpace he hd)

/-- Canonical topology on `WassersteinSpace1 Z ℭ`, independent of the representative `d ∈ ℭ`. -/
noncomputable instance instTopologicalSpaceWassersteinSpace1 {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : TopologicalSpace (WassersteinSpace1 Z ℭ) :=
  (wasserstein1MetricSpace ℭ.nonempty.some_mem).toUniformSpace.toTopologicalSpace

/-- Metrizability of `WassersteinSpace1 Z ℭ`. -/
instance instMetrizableSpaceWassersteinSpace1 {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : MetrizableSpace (WassersteinSpace1 Z ℭ) :=
  let _ : MetricSpace (WassersteinSpace1 Z ℭ) := wasserstein1MetricSpace ℭ.nonempty.some_mem
  inferInstance

/-- Compatible metric `W₁(d) ∈ Met(WassersteinSpace1 Z ℭ)` induced by `d ∈ ℭ`. -/
noncomputable def wasserstein1CompatibleMetric {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ) :
    CompatibleMetric (WassersteinSpace1 Z ℭ) :=
  CompatibleMetric.ofMetricSpace (wasserstein1MetricSpace hd)
    (wasserstein1MetricSpace_eq_topologicalSpace hd ℭ.nonempty.some_mem)

/-- Pointwise evaluation of `wasserstein1CompatibleMetric`. -/
@[simp, grind =]
lemma wasserstein1CompatibleMetric_apply {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (α β : WassersteinSpace1 Z ℭ) :
    wasserstein1CompatibleMetric hd α β = wasserstein1Dist hd α β := rfl

/-- Filter convergence in `WassersteinSpace1 Z ℭ` is equivalent to `wasserstein1Dist hd → 0` for
any representative `d ∈ ℭ`. -/
theorem tendsto_wasserstein1Space_iff {γ : Type*} {L : Filter γ} {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {μs : γ → WassersteinSpace1 Z ℭ} {μ : WassersteinSpace1 Z ℭ} :
    Tendsto μs L (𝓝 μ) ↔ Tendsto (fun i ↦ wasserstein1Dist hd (μs i) μ) L (𝓝 0) := by
  let _ : MetricSpace (WassersteinSpace1 Z ℭ) := (wasserstein1CompatibleMetric hd).toMetricSpace
  exact tendsto_iff_dist_tendsto_zero

/-- The Dirac map `wasserstein1Emb Z ℭ : Z → WassersteinSpace1 Z ℭ` is a topological embedding. -/
theorem isEmbedding_wasserstein1Emb (Z : Type u) [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : Topology.IsEmbedding (wasserstein1Emb Z ℭ) := by
  obtain ⟨d, hd⟩ := ℭ.nonempty
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MetricSpace (WassersteinSpace1 Z ℭ) := (wasserstein1CompatibleMetric hd).toMetricSpace
  exact (Isometry.of_dist_eq fun x y ↦ wasserstein1Dist_emb_eq hd x y).isEmbedding

/-- Supremum extended distance identity `D_{W₁(Z, ℭ)}(W₁(d), W₁(e)) = D_Z(d, e)` for all
`d, e ∈ ℭ`. -/
theorem edist_wasserstein1CompatibleMetric {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (wasserstein1CompatibleMetric hd) (wasserstein1CompatibleMetric he) = edist d e := by
  have hde : edist d e < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd he
  simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun q ↦ ?_)
  · exact (ENNReal.ofReal_le_ofReal (wasserstein1Dist_finiteDistClass hd he p.1 p.2)).trans_eq
      (ENNReal.ofReal_toReal hde.ne)
  · refine le_iSup_of_le (wasserstein1Emb Z ℭ q.1, wasserstein1Emb Z ℭ q.2) (le_of_eq ?_)
    simp only [wasserstein1CompatibleMetric_apply, wasserstein1Dist_emb_eq]

/-- The $1$-Wasserstein metric operator `d ↦ wasserstein1CompatibleMetric d.2` on `ℭ` is an
isometry of extended metric spaces. -/
theorem isometry_wasserstein1CompatibleMetric {Z : Type u} [TopologicalSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) :
    Isometry (fun d : ℭ ↦ wasserstein1CompatibleMetric d.2) :=
  fun d e ↦ edist_wasserstein1CompatibleMetric d.2 e.2

/-- Counterexample showing that for a compatible metric `e ∉ ℭ`, the extended $1$-Wasserstein
distance `wasserstein1EDist e` need not be finite on `WassersteinSpace1 ℕ ℭ`: for `ℭ` generated by
the standard metric `|m - n|` on `ℕ`, `e(m, n) = |2^m - 2^n|`, and the dyadic probability measure
`μ = ∑_{k ≥ 0} 2^{-(k+1)} δ_k ∈ WassersteinSpace1 ℕ ℭ`, one has
`wasserstein1EDist e μ.1 (wasserstein1Emb ℕ ℭ 0).1 = ⊤`. -/
theorem exists_compatibleMetric_wasserstein1EDist_eq_top_nat :
    let ℭ := CompatibleMetric.FiniteDistClass.mk (CompatibleMetric.ofSelf ℕ)
    ∃ (e : CompatibleMetric ℕ) (μ : WassersteinSpace1 ℕ ℭ),
      e ∉ ℭ ∧ wasserstein1EDist e μ.1 (wasserstein1Emb ℕ ℭ 0).1 = ⊤ := by
  intro ℭ; let d₀ := CompatibleMetric.ofSelf ℕ
  have hd₀ : d₀ ∈ ℭ := CompatibleMetric.FiniteDistClass.self_mem_mk d₀
  let e : CompatibleMetric ℕ :=
    CompatibleMetric.ofDiscrete (fun m n : ℕ ↦ |(2 : ℝ) ^ m - (2 : ℝ) ^ n|) (fun m ↦ by simp)
      (fun m n h ↦ pow_right_injective₀ (by norm_num) (by norm_num)
        (sub_eq_zero.mp (abs_eq_zero.mp h)))
      (fun m n ↦ abs_sub_comm _ _) (fun m n k ↦ abs_sub_le _ _ _)
      (fun m ↦ ⟨1, one_pos, fun n hnm ↦ by
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · have hle := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.succ_le_of_lt hlt)
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ'] at hle
          exact (show (1 : ℝ) ≤ (2 : ℝ) ^ m - (2 : ℝ) ^ n by linarith).trans (le_abs_self _)
        · have hle := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.succ_le_of_lt hgt)
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          rw [pow_succ'] at hle; rw [abs_sub_comm]
          exact (show (1 : ℝ) ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ m by linarith).trans (le_abs_self _)⟩)
  let _ : MeasurableSpace ℕ := borel ℕ; have _ : BorelSpace ℕ := ⟨rfl⟩
  let ψ : Measure ℕ := Measure.sum fun s : ℕ ↦ ((1 : ℝ≥0∞) / 2 ^ (s + 1)) • Measure.dirac s
  have hψ_lint : ∀ g : ℕ → ℝ≥0∞, ∫⁻ k, g k ∂ψ = ∑' k : ℕ, g k / 2 ^ (k + 1) := fun g ↦ by
    rw [lintegral_sum_measure]; refine tsum_congr fun k ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' k (measurable_of_countable g), smul_eq_mul,
      div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm]
  have hψ_prob : IsProbabilityMeasure ψ := ⟨by
    rw [← lintegral_one, hψ_lint, ← lintegral_dyadicProbMeasure, lintegral_one, measure_univ]⟩
  let α : RadonProbMeasure ℕ := RadonProbMeasure.ofInnerRegular ψ inferInstance
  have hα_lint : ∀ g : ℕ → ℝ≥0∞, α.lintegral g = ∑' k : ℕ, g k / 2 ^ (k + 1) := hψ_lint
  have hd₀_apply : ∀ k : ℕ, d₀ k 0 = (k : ℝ) := fun k ↦ by
    change |(k : ℝ) - ((0 : ℕ) : ℝ)| = (k : ℝ); simp
  have hα_mem : MemWasserstein1 ℭ α := by
    refine (memWasserstein1_iff_of_mem hd₀ 0 α).mpr ?_
    rw [wasserstein1EDist_dirac_right, hα_lint]
    have hsum_raw : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
    have hsum_real : Summable (fun k : ℕ ↦ (k : ℝ) / 2 ^ (k + 1)) :=
      (hsum_raw.mul_left (1 / 2 : ℝ)).congr fun k ↦ by
        rw [pow_one, pow_succ', one_div, inv_pow]; ring
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (d₀ k 0) / 2 ^ (k + 1) = ENNReal.ofReal ((k : ℝ) / 2 ^ (k + 1)) := fun k ↦ by
      rw [hd₀_apply k, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
    simp_rw [hterm]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  let μ : WassersteinSpace1 ℕ ℭ := ⟨α, hα_mem⟩
  have he_notMem : e ∉ ℭ := by
    rw [CompatibleMetric.FiniteDistClass.mem_mk_iff, not_lt, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun M : ℝ≥0 ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (M : ℝ)
    have h4m : (1 : ℝ) + (m : ℝ) * 3 ≤ (2 : ℝ) ^ (2 * m) := by
      have h := one_add_mul_sub_le_pow (a := (4 : ℝ)) (by norm_num) m
      have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      linarith
    have hem0 : e (2 * m) 0 = (2 : ℝ) ^ (2 * m) - 1 := by
      simp only [e, CompatibleMetric.ofDiscrete_apply, pow_zero]
      exact abs_of_nonneg (by linarith [one_le_pow₀ (a := (2 : ℝ)) (n := 2 * m) (by norm_num)])
    have hdiff : (M : ℝ) ≤ |e (2 * m) 0 - d₀ (2 * m) 0| := by
      rw [hem0, hd₀_apply (2 * m), Nat.cast_mul, Nat.cast_ofNat]
      exact (show (M : ℝ) ≤ (2 : ℝ) ^ (2 * m) - 1 - 2 * (m : ℝ) by linarith).trans (le_abs_self _)
    rw [← ENNReal.ofReal_coe_nnreal, CompatibleMetric.edist_eq_supEDist,
      CompatibleMetric.supEDist_def]
    exact (ENNReal.ofReal_le_ofReal hdiff).trans
      (le_iSup (fun p : ℕ × ℕ ↦ ENNReal.ofReal |e p.1 p.2 - d₀ p.1 p.2|) (2 * m, 0))
  have htop : wasserstein1EDist e μ.1 (wasserstein1Emb ℕ ℭ 0).1 = ⊤ := by
    change wasserstein1EDist e α (diracRadonProb 0) = ⊤
    rw [wasserstein1EDist_dirac_right, hα_lint]
    refine ENNReal.eq_top_of_forall_nnreal_le fun M : ℝ≥0 ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (M : ℝ))
    have hterm_ge : ∀ k ∈ Finset.Ico 1 (N + 1),
        (1 / 4 : ℝ≥0∞) ≤ ENNReal.ofReal (e k 0) / 2 ^ (k + 1) := fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hk).1
      rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (by norm_num)))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
      have hek : (2 : ℝ) ^ j ≤ e (1 + j) 0 := by
        simp only [e, CompatibleMetric.ofDiscrete_apply, pow_zero]
        have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hpow : (2 : ℝ) ^ (1 + j) = 2 * (2 : ℝ) ^ j := by rw [pow_add, pow_one]
        rw [abs_of_nonneg (by linarith)]; linarith
      have hpow : (2 : ℝ≥0∞) ^ (1 + j + 1) = 4 * (2 : ℝ≥0∞) ^ j := by
        rw [show 1 + j + 1 = 2 + j by omega, pow_add]; norm_num
      have hlhs : (1 / 4 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (1 + j + 1) = (2 : ℝ≥0∞) ^ j := by
        rw [hpow, one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top,
          one_mul]
      rw [hlhs, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow two_pos.le]
      exact ENNReal.ofReal_le_ofReal hek
    have hsum_ge : (N : ℝ≥0∞) * (1 / 4) ≤
        ∑ k ∈ Finset.Ico 1 (N + 1), ENNReal.ofReal (e k 0) / 2 ^ (k + 1) := by
      simpa using Finset.sum_le_sum hterm_ge
    have hM_le : (M : ℝ≥0∞) ≤ (N : ℝ≥0∞) * (1 / 4) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_le_ofReal (show (M : ℝ) ≤ (N : ℝ) * (1 / 4) by linarith)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact hM_le.trans (hsum_ge.trans (_root_.sum_le_tsum (Finset.Ico 1 (N + 1))))
  exact ⟨e, μ, he_notMem, htop⟩

/-- If `d ∈ ℭ` is a complete compatible metric on `Z`, then `wasserstein1CompatibleMetric hd` is
complete on `WassersteinSpace1 Z ℭ`. -/
theorem isComplete_wasserstein1CompatibleMetric {Z : Type u} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z}
    (hd : d ∈ ℭ) (hdc : d.IsComplete) :
    (wasserstein1CompatibleMetric hd).IsComplete := by
  rw [CompatibleMetric.isComplete_iff]
  let _ : MetricSpace (WassersteinSpace1 Z ℭ) := (wasserstein1CompatibleMetric hd).toMetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun μs hμs ↦ ?_
  let _ : MetricSpace Z := d.toMetricSpace
  have _ : CompleteSpace Z := hdc
  let red := mkCountablePolishReduction hd μs
  let Y := ↥red.Yset
  have _ : CompleteSpace Y := red.isClosed_Yset.completeSpace_coe
  have _ : SeparableSpace Y := red.isSeparable_Yset.separableSpace
  have _ : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have _ : PolishSpace Y := ⟨⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have _ : StandardBorelSpace Y := inferInstance
  have _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let dY := CompatibleMetric.ofSelf Y
  have hdY : dY ∈ CompatibleMetric.FiniteDistClass.mk dY :=
    CompatibleMetric.FiniteDistClass.self_mem_mk dY
  have hj_emb : Topology.IsEmbedding (Subtype.val : Y → Z) := Topology.IsEmbedding.subtypeVal
  have hj_iso : ∀ a b : Y, d a.1 b.1 = dY a b := fun _ _ ↦ rfl
  have hext_eq : ∀ n : ℕ,
      extRadonProb hj_emb (toRadonWasserstein1OfPolish (red.pullSeq n)).1 = (μs n).1 := fun n ↦
    RadonProbMeasure.ext (red.map_pullSeq_eq n)
  have hdist_νs : ∀ m n : ℕ,
      dist (red.pullSeq m) (red.pullSeq n) = wasserstein1Dist hd (μs m) (μs n) := fun m n ↦ by
    have h1 := wasserstein1EDist_extRadonProb_eq hdY hd hj_emb hj_iso
      (toRadonWasserstein1OfPolish (red.pullSeq m)) (toRadonWasserstein1OfPolish (red.pullSeq n))
    rw [hext_eq m, hext_eq n] at h1
    have hed : edist (red.pullSeq m) (red.pullSeq n) = wasserstein1EDist d (μs m).1 (μs n).1 :=
      (wasserstein1EDist_toRadonWasserstein1OfPolish_eq _ _).symm.trans h1.symm
    rw [dist_edist]; exact congrArg ENNReal.toReal hed
  have hcauchy_Y : CauchySeq red.pullSeq := by
    rw [Metric.cauchySeq_iff] at hμs ⊢
    exact fun ε hε ↦ let ⟨N, hN⟩ := hμs ε hε
      ⟨N, fun m hm n hn ↦ by rw [hdist_νs m n]; exact hN m hm n hn⟩
  obtain ⟨ν_lim, hν_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_Y
  let μ_lim : WassersteinSpace1 Z ℭ :=
    mapIsometricWasserstein1 hdY hd hj_emb hj_iso (toRadonWasserstein1OfPolish ν_lim)
  refine ⟨μ_lim, (tendsto_wasserstein1Space_iff hd).mpr ?_⟩
  have hdist_lim : ∀ n : ℕ, wasserstein1Dist hd (μs n) μ_lim = dist (red.pullSeq n) ν_lim :=
    fun n ↦ by
      have h1 := wasserstein1EDist_extRadonProb_eq hdY hd hj_emb hj_iso
        (toRadonWasserstein1OfPolish (red.pullSeq n)) (toRadonWasserstein1OfPolish ν_lim)
      rw [hext_eq n] at h1
      have hed : wasserstein1EDist d (μs n).1 μ_lim.1 = edist (red.pullSeq n) ν_lim :=
        h1.trans (wasserstein1EDist_toRadonWasserstein1OfPolish_eq (red.pullSeq n) ν_lim)
      change (wasserstein1EDist d (μs n).1 μ_lim.1).toReal = dist (red.pullSeq n) ν_lim
      rw [hed, dist_edist]
  simp_rw [hdist_lim]
  exact tendsto_iff_dist_tendsto_zero.mp hν_lim

end WassersteinTopologyAndCompleteness

/-! ### 5. Osmotic Constructions of Metric Spaces -/

section OsmoticConstructions

/-- A construction of metric spaces (`(A1)`–`(A3)`), assigning to every metrizable space `Z` and
every finite-distance class `ℭ : CompatibleMetric.FiniteDistClass Z`:
- `(A1)` a metrizable extension space `space Z ℭ`,
- `(A2)` a topological embedding `emb Z ℭ : Z → space Z ℭ`, and
- `(A3)` a family of metrics `metricSpace hd` on `space Z ℭ` indexed by `d ∈ ℭ`. -/
structure MetricConstruction : Type (max (u + 1) (v + 1)) where
  /-- `(A1)` The underlying extension carrier `F(Z, ℭ)`. -/
  space : (Z : Type u) → [TopologicalSpace Z] → [MetrizableSpace Z] →
    CompatibleMetric.FiniteDistClass Z → Type v
  /-- `(A1)` Topology on `space Z ℭ`. -/
  topSpace : ∀ (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z), TopologicalSpace (space Z ℭ)
  /-- `(A1)` Metrizability of `(space Z ℭ, topSpace Z ℭ)`. -/
  metrizable : ∀ (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z), @MetrizableSpace (space Z ℭ) (topSpace Z ℭ)
  /-- `(A2)` Canonical map `I_{F, Z} : Z → space Z ℭ`. -/
  emb : ∀ (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z), Z → space Z ℭ
  /-- `(A2)` `emb Z ℭ` is a topological embedding. -/
  isEmbedding_emb : ∀ (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z),
    @Topology.IsEmbedding Z (space Z ℭ) _ (topSpace Z ℭ) (emb Z ℭ)
  /-- `(A3)` Metric space structure `F(d)` on `space Z ℭ` assigned to each `d ∈ ℭ`. -/
  metricSpace : ∀ {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z},
    d ∈ ℭ → MetricSpace (space Z ℭ)

namespace MetricConstruction

instance instTopologicalSpace (F : MetricConstruction.{u, v}) (Z : Type u) [TopologicalSpace Z]
    [MetrizableSpace Z] (ℭ : CompatibleMetric.FiniteDistClass Z) :
    TopologicalSpace (F.space Z ℭ) := F.topSpace Z ℭ

instance instMetrizableSpace (F : MetricConstruction.{u, v}) (Z : Type u) [TopologicalSpace Z]
    [MetrizableSpace Z] (ℭ : CompatibleMetric.FiniteDistClass Z) :
    MetrizableSpace (F.space Z ℭ) := F.metrizable Z ℭ

/-- Distance function `F(d)` on `F.space Z ℭ` associated with `hd : d ∈ ℭ`. -/
def dist (F : MetricConstruction.{u, v}) {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (x y : F.space Z ℭ) : ℝ :=
  @Dist.dist (F.space Z ℭ) (F.metricSpace hd).toDist x y

/-- Definitional unfolding of `MetricConstruction.dist`. -/
lemma dist_def (F : MetricConstruction.{u, v}) {Z : Type u} [TopologicalSpace Z]
    [MetrizableSpace Z] {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z}
    (hd : d ∈ ℭ) (x y : F.space Z ℭ) :
    F.dist hd x y = @Dist.dist (F.space Z ℭ) (F.metricSpace hd).toDist x y := rfl

/-- Osmotic property `(O1)`–`(O3)` for a `MetricConstruction`:
- `(O1)` `emb Z ℭ` is isometric with respect to `d` and `F.dist hd` for every `d ∈ ℭ`,
- `(O2)` every `F.metricSpace hd` induces `F.topSpace Z ℭ` (hence `F(d) ∈ Met(F(Z, ℭ))`), and
- `(O3)` the induced map `ℭ → CompatibleMetric (F.space Z ℭ)` preserves `edist`. -/
structure IsOsmotic (F : MetricConstruction.{u, v}) : Prop where
  /-- `(O1)` Isometric extension along `F.emb Z ℭ`. -/
  dist_emb : ∀ {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ) (x y : Z),
    F.dist hd (F.emb Z ℭ x) (F.emb Z ℭ y) = d x y
  /-- `(O2)` Compatibility of `F.metricSpace hd` with `F.topSpace Z ℭ`. -/
  toTopologicalSpace_eq : ∀ {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ),
    (F.metricSpace hd).toUniformSpace.toTopologicalSpace = F.topSpace Z ℭ
  /-- `(O3)` Preservation of the supremum extended distance on `ℭ`. -/
  edist_eq : ∀ {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z}
    (hd : d ∈ ℭ) (he : e ∈ ℭ),
    edist (CompatibleMetric.ofMetricSpace (F.metricSpace hd) (toTopologicalSpace_eq hd))
      (CompatibleMetric.ofMetricSpace (F.metricSpace he) (toTopologicalSpace_eq he)) =
      edist d e

namespace IsOsmotic

variable {F : MetricConstruction.{u, v}} {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]

/-- Pairwise topology coincidence `(O2)` for any `d, e ∈ ℭ` under an osmotic construction. -/
theorem metricSpace_toTopologicalSpace_eq (hF : F.IsOsmotic)
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    (F.metricSpace hd).toUniformSpace.toTopologicalSpace =
      (F.metricSpace he).toUniformSpace.toTopologicalSpace :=
  (hF.toTopologicalSpace_eq hd).trans (hF.toTopologicalSpace_eq he).symm

/-- Compatible metric `F(d) : CompatibleMetric (F.space Z ℭ)` induced by an osmotic construction. -/
def compatibleMetric (hF : F.IsOsmotic) {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) : CompatibleMetric (F.space Z ℭ) :=
  CompatibleMetric.ofMetricSpace (F.metricSpace hd) (hF.toTopologicalSpace_eq hd)

/-- Pointwise evaluation of `IsOsmotic.compatibleMetric`. -/
@[simp, grind =]
lemma compatibleMetric_apply (hF : F.IsOsmotic) {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (x y : F.space Z ℭ) :
    hF.compatibleMetric hd x y = F.dist hd x y := rfl

/-- `(O1)` expressed via `IsOsmotic.compatibleMetric`. -/
theorem compatibleMetric_emb (hF : F.IsOsmotic) {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (x y : Z) :
    hF.compatibleMetric hd (F.emb Z ℭ x) (F.emb Z ℭ y) = d x y := hF.dist_emb hd x y

/-- `(O3)` expressed via `IsOsmotic.compatibleMetric`. -/
theorem edist_compatibleMetric (hF : F.IsOsmotic) {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (hF.compatibleMetric hd) (hF.compatibleMetric he) = edist d e := hF.edist_eq hd he

/-- The metric operator `d ↦ hF.compatibleMetric d.2` on `ℭ` is an isometry. -/
theorem isometry_compatibleMetric (hF : F.IsOsmotic) (ℭ : CompatibleMetric.FiniteDistClass Z) :
    Isometry (fun d : ℭ ↦ hF.compatibleMetric d.2) :=
  fun d e ↦ hF.edist_compatibleMetric d.2 e.2

/-- Image finite-distance class in `CompatibleMetric (F.space Z ℭ)` determined by `ℭ` under an
osmotic construction `F`. -/
noncomputable def imageClass (hF : F.IsOsmotic) (ℭ : CompatibleMetric.FiniteDistClass Z) :
    CompatibleMetric.FiniteDistClass (F.space Z ℭ) :=
  CompatibleMetric.FiniteDistClass.mk (hF.compatibleMetric ℭ.nonempty.some_mem)

/-- Every `d ∈ ℭ` is sent by `hF.compatibleMetric` into `hF.imageClass ℭ`. -/
theorem mem_imageClass (hF : F.IsOsmotic) {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) : hF.compatibleMetric hd ∈ hF.imageClass ℭ := by
  rw [imageClass, CompatibleMetric.FiniteDistClass.mem_mk_iff, hF.edist_compatibleMetric]
  exact CompatibleMetric.FiniteDistClass.edist_lt_top hd ℭ.nonempty.some_mem

/-- Independence of `hF.imageClass ℭ` from the chosen representative `d ∈ ℭ`. -/
theorem imageClass_eq_mk (hF : F.IsOsmotic) {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) :
    hF.imageClass ℭ = CompatibleMetric.FiniteDistClass.mk (hF.compatibleMetric hd) :=
  CompatibleMetric.FiniteDistClass.eq_of_mem (hF.mem_imageClass hd)
    (CompatibleMetric.FiniteDistClass.self_mem_mk _)

end IsOsmotic

/-- Composition `G ∘ F` of a metric construction `G` with an osmotic construction `(F, hF)`. -/
noncomputable def comp (G : MetricConstruction.{v, w}) (F : MetricConstruction.{u, v})
    (hF : F.IsOsmotic) : MetricConstruction.{u, w} where
  space Z _ _ ℭ := G.space (F.space Z ℭ) (hF.imageClass ℭ)
  topSpace Z _ _ ℭ := G.topSpace (F.space Z ℭ) (hF.imageClass ℭ)
  metrizable Z _ _ ℭ := by exact G.metrizable (F.space Z ℭ) (hF.imageClass ℭ)
  emb Z _ _ ℭ := G.emb (F.space Z ℭ) (hF.imageClass ℭ) ∘ F.emb Z ℭ
  isEmbedding_emb Z _ _ ℭ := by
    exact (G.isEmbedding_emb (F.space Z ℭ) (hF.imageClass ℭ)).comp (F.isEmbedding_emb Z ℭ)
  metricSpace hd := G.metricSpace (hF.mem_imageClass hd)

/-- Pointwise evaluation of `(G.comp F hF).emb`. -/
@[simp]
lemma comp_emb_apply (G : MetricConstruction.{v, w}) (F : MetricConstruction.{u, v})
    (hF : F.IsOsmotic) (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (x : Z) :
    (G.comp F hF).emb Z ℭ x = G.emb (F.space Z ℭ) (hF.imageClass ℭ) (F.emb Z ℭ x) := rfl

/-- Pointwise evaluation of `(G.comp F hF).dist`. -/
@[simp]
lemma comp_dist_apply (G : MetricConstruction.{v, w}) (F : MetricConstruction.{u, v})
    (hF : F.IsOsmotic) {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (x y : (G.comp F hF).space Z ℭ) :
    (G.comp F hF).dist hd x y = G.dist (hF.mem_imageClass hd) x y := rfl

/-- The composition of two osmotic constructions is osmotic. -/
theorem IsOsmotic.comp {G : MetricConstruction.{v, w}} {F : MetricConstruction.{u, v}}
    (hG : G.IsOsmotic) (hF : F.IsOsmotic) : (G.comp F hF).IsOsmotic where
  dist_emb hd x y := by
    rw [comp_dist_apply, comp_emb_apply, comp_emb_apply, hG.dist_emb (hF.mem_imageClass hd),
      hF.compatibleMetric_emb hd]
  toTopologicalSpace_eq hd := by exact hG.toTopologicalSpace_eq (hF.mem_imageClass hd)
  edist_eq hd he := by
    exact (hG.edist_eq (hF.mem_imageClass hd) (hF.mem_imageClass he)).trans (hF.edist_eq hd he)

end MetricConstruction

/-- The $\ell^1$-product metric construction `Z ↦ Z × S` with slice basepoint `s₀ : S`. -/
noncomputable def ell1Construction (S : Type v) [MetricSpace S] (s₀ : S) :
    MetricConstruction.{u, max u v} where
  space Z _ _ _ := Z × S
  topSpace _ _ _ _ := inferInstance
  metrizable _ _ _ _ := by infer_instance
  emb _ _ _ _ := ell1Emb s₀
  isEmbedding_emb _ _ _ _ := by exact isEmbedding_ell1Emb s₀
  metricSpace {_ _ _ _ d} _ := (ell1CompatibleMetric S d).toMetricSpace

/-- The $1$-Wasserstein metric construction `Z, ℭ ↦ WassersteinSpace1 Z ℭ`. -/
noncomputable def wasserstein1Construction : MetricConstruction.{u, u} where
  space Z _ _ ℭ := WassersteinSpace1 Z ℭ
  topSpace _ _ _ ℭ := instTopologicalSpaceWassersteinSpace1 ℭ
  metrizable _ _ _ ℭ := by exact instMetrizableSpaceWassersteinSpace1 ℭ
  emb Z _ _ ℭ := wasserstein1Emb Z ℭ
  isEmbedding_emb Z _ _ ℭ := by exact isEmbedding_wasserstein1Emb Z ℭ
  metricSpace hd := wasserstein1MetricSpace hd

/-- The measurable-map metric construction `Z, ℭ ↦ MeasurableMapSpace Q μ Z ℭ` over a Polish
probability space `(Q, μ)`. -/
noncomputable def measurableMapConstruction (Q : Type v) [TopologicalSpace Q] [PolishSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ] :
    MetricConstruction.{u, max v u} where
  space Z _ _ ℭ := MeasurableMapSpace Q μ Z ℭ
  topSpace _ _ _ ℭ := instTopologicalSpaceMeasurableMapSpace μ ℭ
  metrizable _ _ _ ℭ := by exact instMetrizableSpaceMeasurableMapSpace μ ℭ
  emb _ _ _ ℭ := measurableMapEmb Q μ ℭ
  isEmbedding_emb _ _ _ ℭ := by exact isEmbedding_measurableMapEmb μ ℭ
  metricSpace hd := (measurableMapCompatibleMetric μ hd).toMetricSpace

/-- The concrete dyadic-sequence metric construction `Z, ℭ ↦ DyadicSeqSpace Z ℭ` over
`(ℕ, dyadicProbMeasure)`. -/
noncomputable def dyadicSeqConstruction : MetricConstruction.{u, u} where
  space Z _ _ ℭ := DyadicSeqSpace Z ℭ
  topSpace _ _ _ ℭ := instTopologicalSpaceDyadicSeqSpace ℭ
  metrizable _ _ _ ℭ := by exact instMetrizableSpaceDyadicSeqSpace ℭ
  emb _ _ _ ℭ := dyadicSeqEmb ℭ
  isEmbedding_emb _ _ _ ℭ := by exact isEmbedding_dyadicSeqEmb ℭ
  metricSpace hd := (dyadicSeqCompatibleMetric hd).toMetricSpace

private lemma edist_ofMetricSpace_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {m₁ m₂ : MetricSpace X} {h₁ h₂} {c₁ c₂ : CompatibleMetric Y} (e : X ≃ Y)
    (hc₁ : ∀ a b : X, @Dist.dist X m₁.toDist a b = c₁ (e a) (e b))
    (hc₂ : ∀ a b : X, @Dist.dist X m₂.toDist a b = c₂ (e a) (e b)) :
    edist (CompatibleMetric.ofMetricSpace m₁ h₁) (CompatibleMetric.ofMetricSpace m₂ h₂) =
      edist c₁ c₂ := by
  simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def,
    CompatibleMetric.ofMetricSpace_apply, hc₁, hc₂]
  exact (Equiv.prodCongr e e).iSup_congr fun _ ↦ rfl

/-- The $\ell^1$-product construction `ell1Construction S s₀` is osmotic. -/
theorem isOsmotic_ell1Construction (S : Type v) [MetricSpace S] (s₀ : S) :
    (ell1Construction.{u, v} S s₀).IsOsmotic where
  dist_emb {_ _ _ _ d} _ x y := by exact ell1CompatibleMetric_emb_eq S d s₀ x y
  toTopologicalSpace_eq {_ _ _ _ d} _ := by exact ell1CompatibleMetric_toTopologicalSpace S d
  edist_eq {_ _ _ _ d e} _ _ := by
    have _ : Nonempty S := ⟨s₀⟩
    exact (edist_ofMetricSpace_eq (Equiv.refl _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
      ((isometry_ell1CompatibleMetric S) d e)

/-- The $1$-Wasserstein construction `wasserstein1Construction` is osmotic. -/
theorem isOsmotic_wasserstein1Construction :
    wasserstein1Construction.{u}.IsOsmotic where
  dist_emb hd x y := by exact wasserstein1Dist_emb_eq hd x y
  toTopologicalSpace_eq {_ _ _ ℭ _} hd := by
    exact wasserstein1MetricSpace_eq_topologicalSpace hd ℭ.nonempty.some_mem
  edist_eq hd he := by exact edist_wasserstein1CompatibleMetric hd he

/-- The measurable-map construction `measurableMapConstruction Q μ` over a Polish probability space
is osmotic. -/
theorem isOsmotic_measurableMapConstruction (Q : Type v) [TopologicalSpace Q] [PolishSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ] :
    (measurableMapConstruction.{u, v} Q μ).IsOsmotic where
  dist_emb {_ _ _ ℭ d} hd x y := by
    change measurableMapCompatibleMetric μ hd (measurableMapEmb Q μ ℭ x)
        (measurableMapEmb Q μ ℭ y) = d x y
    rw [measurableMapCompatibleMetric_apply, measurableMapDist_emb]
  toTopologicalSpace_eq _ := by rfl
  edist_eq hd he := by
    exact (edist_ofMetricSpace_eq (Equiv.refl _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
      (edist_measurableMapCompatibleMetric μ hd he)

/-- The dyadic-sequence construction `dyadicSeqConstruction` is osmotic. -/
theorem isOsmotic_dyadicSeqConstruction :
    dyadicSeqConstruction.{u}.IsOsmotic where
  dist_emb hd x y := by exact dyadicSeqCompatibleMetric_emb hd x y
  toTopologicalSpace_eq _ := by rfl
  edist_eq hd he := by
    exact (edist_ofMetricSpace_eq (Equiv.refl _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
      (edist_dyadicSeqCompatibleMetric hd he)

/-- Three-fold composite construction `L_{Q, μ} ∘ ($ S) ∘ W₁` used in the metric extensor
architecture. -/
noncomputable def measurableEll1WassersteinConstruction (Q : Type w) [TopologicalSpace Q]
    [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ]
    (S : Type v) [MetricSpace S] (s₀ : S) : MetricConstruction.{u, max w (max u v)} :=
  (measurableMapConstruction Q μ).comp
    ((ell1Construction S s₀).comp wasserstein1Construction isOsmotic_wasserstein1Construction)
    ((isOsmotic_ell1Construction S s₀).comp isOsmotic_wasserstein1Construction)

/-- The three-fold composite construction `measurableEll1WassersteinConstruction` is osmotic. -/
theorem isOsmotic_measurableEll1WassersteinConstruction (Q : Type w) [TopologicalSpace Q]
    [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ]
    (S : Type v) [MetricSpace S] (s₀ : S) :
    (measurableEll1WassersteinConstruction.{u, v, w} Q μ S s₀).IsOsmotic :=
  (isOsmotic_measurableMapConstruction Q μ).comp
    ((isOsmotic_ell1Construction S s₀).comp isOsmotic_wasserstein1Construction)

/-- Three-fold dyadic composite construction `L_{ℕ, Ψ} ∘ ($ S) ∘ W₁` modeled concretely on
`DyadicSeqSpace`. -/
noncomputable def dyadicEll1WassersteinConstruction (S : Type v) [MetricSpace S] (s₀ : S) :
    MetricConstruction.{u, max u v} :=
  dyadicSeqConstruction.comp
    ((ell1Construction S s₀).comp wasserstein1Construction isOsmotic_wasserstein1Construction)
    ((isOsmotic_ell1Construction S s₀).comp isOsmotic_wasserstein1Construction)

/-- The three-fold dyadic composite construction `dyadicEll1WassersteinConstruction` is osmotic. -/
theorem isOsmotic_dyadicEll1WassersteinConstruction (S : Type v) [MetricSpace S] (s₀ : S) :
    (dyadicEll1WassersteinConstruction.{u, v} S s₀).IsOsmotic :=
  isOsmotic_dyadicSeqConstruction.comp
    ((isOsmotic_ell1Construction S s₀).comp isOsmotic_wasserstein1Construction)

end OsmoticConstructions

end Papers.arxiv_2407_03030
