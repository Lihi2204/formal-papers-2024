module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.FlowErgodicOpt
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2408_00285.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zhou's Characterization of Minimal Attracting Centers for Continuous Flows

This module formalizes Zhou's measure-theoretic characterization of the minimal attracting center of
a continuous flow on a compact metric space under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), adapted from `arXiv:2408.00285` inside
`Papers.«arxiv-2408.00285»`:

1. **Closure of ergodic measure supports (`ergodicSupportClosure`)**: definition of
   $C_\varphi = \overline{\bigcup_{\mu \in \mathcal{M}_{\mathrm{erg},\varphi}} \mathrm{supp}(\mu)}$,
   closedness, compactness on compact spaces, flow invariance of individual invariant-measure
   supports, and flow invariance of `ergodicSupportClosure`.
2. **Krein–Milman extreme-point ergodicity and conullness**: every extreme point of the weak-$*$
   compact convex image of flow-invariant Borel probability measures in
   `WeakDual ℝ (M →ᵇ ℝ)` is ergodic; on any compact metric space `M`, every flow-invariant Borel
   probability measure assigns measure zero to `(ergodicSupportClosure ϕ)ᶜ` and has topological
   support contained in `ergodicSupportClosure ϕ`.
3. **Attracting-center and closed-minimality properties**: `ergodicSupportClosure ϕ` is an
   attracting center via continuous-time ergodic optimization applied to Lipschitz distance test
   functions `y ↦ max 0 (1 - δ⁻¹ * infDist y C)`, while Fubini time-averaging and dominated
   convergence show that every closed attracting center `C` satisfies `μ Cᶜ = 0` for all
   invariant probability measures `μ` and hence contains `ergodicSupportClosure ϕ`.
4. **Zhou's minimal attracting center theorem and singleton equilibrium consequences**:
   `IsMinimalAttractingCenter ϕ C ↔ C = ergodicSupportClosure ϕ`, bidirectional equivalence between
   singleton attracting centers `{p}` (`p ∈ ϕ.stationarySet`) and statistical triviality
   `ergodicFlowMeasures ϕ = {Measure.dirac p}`, and `[Nontrivial]` rotation witnesses on
   `UnitAddCircle`.

## Main declarations

* `ergodicSupportClosure`, `ergodicSupportClosure_def`, `isClosed_ergodicSupportClosure`,
  `isCompact_ergodicSupportClosure`, `subset_ergodicSupportClosure_of_mem_ergodicFlowMeasures`,
  `isInvariant_measureSupport_of_isInvariantProbMeasure`, `isInvariant_ergodicSupportClosure`:
  closure of the union of ergodic supports and its topological/dynamical invariance.
* `isInvariantProbMeasure_coe_iff_mem_flowInvariantProbSet`,
  `isErgodicProbMeasure_of_mem_extremePoints_toWeakDualBCF`, `nonempty_ergodicFlowMeasures`,
  `nonempty_ergodicSupportClosure`,
  `measure_compl_ergodicSupportClosure_eq_zero_of_isInvariantProbMeasure`,
  `support_subset_ergodicSupportClosure_of_isInvariantProbMeasure`: Krein–Milman extreme-point
  ergodicity, nonemptiness, and conullness of `ergodicSupportClosure`.
* `isAttractingCenter_ergodicSupportClosure`,
  `measure_compl_eq_zero_of_isClosed_isAttractingCenter`,
  `support_subset_of_isClosed_isAttractingCenter`,
  `ergodicSupportClosure_subset_of_isClosed_isAttractingCenter`: attracting-center property of
  `ergodicSupportClosure` and inclusion in every closed attracting center.
* `isMinimalAttractingCenter_ergodicSupportClosure`,
  `isMinimalAttractingCenter_iff_eq_ergodicSupportClosure`,
  `ergodicFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton`,
  `invariantFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton`,
  `ergodicSupportClosure_eq_singleton_of_ergodicFlowMeasures_eq_singleton_dirac`,
  `isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac`,
  `tendsto_empiricalThickeningAvg_singleton_of_ergodicFlowMeasures_eq_singleton_dirac`,
  `IsTopChaoticStatTrivial.isMinimalAttractingCenter_singleton`,
  `not_isLiteralMinimalAttractingCenter_univ_unitAddCircleRotFlow`,
  `ergodicSupportClosure_unitAddCircleRotFlow`: Zhou's minimal attracting center characterization,
  singleton Dirac characterizations, and `UnitAddCircle` witnesses.

## Source correspondence

* Source file: `main.tex`
* Section 2.1, `\label{lem.zhou}` (lines 347–350): `ergodicSupportClosure`,
  `isMinimalAttractingCenter_ergodicSupportClosure`,
  `isMinimalAttractingCenter_iff_eq_ergodicSupportClosure`.
* Section 2.1, lines 331–342 (minimal attracting center erratum separation on `UnitAddCircle`):
  `not_isLiteralMinimalAttractingCenter_univ_unitAddCircleRotFlow`,
  `ergodicSupportClosure_unitAddCircleRotFlow`.
* Section 3, Step 2, lines 715–718 (`\label{est1}`):
  `isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac`,
  `tendsto_empiricalThickeningAvg_singleton_of_ergodicFlowMeasures_eq_singleton_dirac`,
  `IsTopChaoticStatTrivial.isMinimalAttractingCenter_singleton`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_00285

open Filter Flow Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Closure of ergodic supports and topological invariance -/

section ErgodicSupportClosure

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- The closure $\overline{\bigcup_{\mu \in \mathcal{M}_{\mathrm{erg},\varphi}} \mathrm{supp}(\mu)}$
of the union of topological supports of all $\varphi$-ergodic probability measures on $M$. -/
def ergodicSupportClosure (ϕ : Flow ℝ M) : Set M :=
  closure (⋃ μ ∈ ergodicFlowMeasures ϕ, μ.support)

lemma ergodicSupportClosure_def (ϕ : Flow ℝ M) :
    ergodicSupportClosure ϕ = closure (⋃ μ ∈ ergodicFlowMeasures ϕ, μ.support) := by rfl

/-- `ergodicSupportClosure ϕ` is closed in $M$. -/
theorem isClosed_ergodicSupportClosure (ϕ : Flow ℝ M) : IsClosed (ergodicSupportClosure ϕ) := by
  rw [ergodicSupportClosure_def]
  exact isClosed_closure

/-- On a compact space $M$, `ergodicSupportClosure ϕ` is compact. -/
theorem isCompact_ergodicSupportClosure [CompactSpace M] (ϕ : Flow ℝ M) :
    IsCompact (ergodicSupportClosure ϕ) :=
  (isClosed_ergodicSupportClosure ϕ).isCompact

/-- Every $\varphi$-ergodic measure $\mu$ has topological support contained in
`ergodicSupportClosure ϕ`. -/
theorem subset_ergodicSupportClosure_of_mem_ergodicFlowMeasures {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : μ ∈ ergodicFlowMeasures ϕ) : μ.support ⊆ ergodicSupportClosure ϕ := by
  rw [ergodicSupportClosure_def]
  exact (subset_biUnion_of_mem hμ).trans subset_closure

/-- If $\mu$ is a $\varphi$-invariant probability measure on a space with measurable open sets, then
its topological support $\mathrm{supp}(\mu)$ is $\varphi$-invariant. -/
theorem isInvariant_measureSupport_of_isInvariantProbMeasure [OpensMeasurableSpace M]
    {ϕ : Flow ℝ M} {μ : Measure M} (hμ : IsInvariantProbMeasure ϕ μ) :
    IsInvariant ϕ μ.support := by
  intro t x hx
  rw [(nhds_basis_opens x).mem_measureSupport] at hx
  rw [(nhds_basis_opens (ϕ t x)).mem_measureSupport]
  rintro U ⟨hxU, hUopen⟩
  have hpre_open : IsOpen (ϕ t ⁻¹' U) := hUopen.preimage (ϕ.continuous_toFun t)
  have hpos : 0 < μ (ϕ t ⁻¹' U) := hx (ϕ t ⁻¹' U) ⟨hxU, hpre_open⟩
  rwa [hμ.measure_preimage_eq t hUopen.measurableSet] at hpos

/-- On a space with measurable open sets, `ergodicSupportClosure ϕ` is $\varphi$-invariant. -/
theorem isInvariant_ergodicSupportClosure [OpensMeasurableSpace M] (ϕ : Flow ℝ M) :
    IsInvariant ϕ (ergodicSupportClosure ϕ) := by
  rw [ergodicSupportClosure_def]
  refine IsInvariant.closure fun t x hx ↦ ?_
  rcases mem_iUnion₂.mp hx with ⟨μ, hμ, hxμ⟩
  exact mem_iUnion₂.mpr
    ⟨μ, hμ, isInvariant_measureSupport_of_isInvariantProbMeasure hμ.isInvariantProbMeasure t hxμ⟩

end ErgodicSupportClosure

/-! ### 2. Extreme points, Krein–Milman, and conullness of `ergodicSupportClosure` -/

section KreinMilmanSupport

private def condProbMeasure {M : Type*} [MeasurableSpace M]
    (μ : ProbabilityMeasure M) {B : Set M} (hB0 : (μ : Measure M) B ≠ 0) :
    ProbabilityMeasure M :=
  ⟨((μ : Measure M) B)⁻¹ • (μ : Measure M).restrict B, ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hB0 (measure_ne_top (μ : Measure M) B)⟩⟩

private lemma condProbMeasure_coe {M : Type*} [MeasurableSpace M]
    (μ : ProbabilityMeasure M) {B : Set M} (hB0 : (μ : Measure M) B ≠ 0) :
    (condProbMeasure μ hB0 : Measure M) = ((μ : Measure M) B)⁻¹ • (μ : Measure M).restrict B := rfl

section Borel

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- On a Borel space $M$, a `ProbabilityMeasure` $\mu$ satisfies `IsInvariantProbMeasure` as a
`Measure` if and only if $\mu \in \mathrm{flowInvariantProbSet}(\varphi)$. -/
theorem isInvariantProbMeasure_coe_iff_mem_flowInvariantProbSet
    {ϕ : Flow ℝ M} {μ : ProbabilityMeasure M} :
    IsInvariantProbMeasure ϕ (μ : Measure M) ↔
      μ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x) := by
  rw [isInvariantProbMeasure_iff_measurePreserving, Dynamics.mem_flowInvariantProbSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨μ.prop, h⟩⟩

private lemma condProbMeasure_mem_flowInvariantProbSet {ϕ : Flow ℝ M} {μ : ProbabilityMeasure M}
    (hμ : μ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x)) {B : Set M} (hB : MeasurableSet B)
    (hinv : IsInvariant ϕ B) (hB0 : (μ : Measure M) B ≠ 0) :
    condProbMeasure μ hB0 ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x) := by
  intro t
  have hmeas : Measurable (ϕ t) := (ϕ.continuous_toFun t).measurable
  refine ⟨hmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hmeas hE, condProbMeasure_coe]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (hE.preimage hmeas),
    Measure.restrict_apply hE]
  rw [show ϕ t ⁻¹' E ∩ B = ϕ t ⁻¹' (E ∩ B) by
      rw [preimage_inter, isInvariant_iff_forall_preimage_eq.mp hinv t],
    (hμ t).measure_preimage (hE.inter hB).nullMeasurableSet]

/-- Every extreme point of the weak-$*$ image of $\varphi$-invariant probability measures in
`WeakDual ℝ (M →ᵇ ℝ)` is $\varphi$-ergodic. -/
theorem isErgodicProbMeasure_of_mem_extremePoints_toWeakDualBCF [HasOuterApproxClosed M]
    {ϕ : Flow ℝ M} {μ : ProbabilityMeasure M}
    (hμ : μ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x))
    (hext : μ.toWeakDualBCF ∈
      (ProbabilityMeasure.toWeakDualBCF ''
        Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x)).extremePoints ℝ) :
    IsErgodicProbMeasure ϕ (μ : Measure M) := by
  refine ⟨isInvariantProbMeasure_coe_iff_mem_flowInvariantProbSet.mpr hμ, fun B hB hinv ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hB0, hB1⟩
  have hB_top : (μ : Measure M) B ≠ ⊤ := measure_ne_top (μ : Measure M) B
  have hsum : (μ : Measure M) B + (μ : Measure M) Bᶜ = 1 := by
    simpa [measure_univ] using measure_add_measure_compl hB (μ := (μ : Measure M))
  have hBc0 : (μ : Measure M) Bᶜ ≠ 0 := fun h0 ↦ hB1 (by simpa [h0] using hsum)
  have hBc_top : (μ : Measure M) Bᶜ ≠ ⊤ := measure_ne_top (μ : Measure M) Bᶜ
  let μ₁ := condProbMeasure μ hB0
  let μ₂ := condProbMeasure μ hBc0
  have hμ₁ : μ₁ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x) :=
    condProbMeasure_mem_flowInvariantProbSet hμ hB hinv hB0
  have hμ₂ : μ₂ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x) :=
    condProbMeasure_mem_flowInvariantProbSet hμ hB.compl (isInvariant_compl_iff.mpr hinv) hBc0
  let a : ℝ≥0 := ((μ : Measure M) B).toNNReal
  let b : ℝ≥0 := ((μ : Measure M) Bᶜ).toNNReal
  have hab : (a : ℝ) + (b : ℝ) = 1 := by
    change ((μ : Measure M) B).toReal + ((μ : Measure M) Bᶜ).toReal = 1
    rw [← ENNReal.toReal_add hB_top hBc_top, hsum, ENNReal.toReal_one]
  have hmeas_decomp : (μ : Measure M) = a • (μ₁ : Measure M) + b • (μ₂ : Measure M) := by
    refine Measure.ext fun E hE ↦ ?_
    simp only [add_apply, a, b, μ₁, μ₂, condProbMeasure_coe, smul_apply, ENNReal.smul_def,
      smul_eq_mul, Measure.restrict_apply hE, ENNReal.coe_toNNReal hB_top,
      ENNReal.coe_toNNReal hBc_top, ← mul_assoc, ENNReal.mul_inv_cancel hB0 hB_top,
      ENNReal.mul_inv_cancel hBc0 hBc_top, one_mul, ← sdiff_eq]
    exact (measure_inter_add_sdiff E hB).symm
  have hdual : (a : ℝ) • μ₁.toWeakDualBCF + (b : ℝ) • μ₂.toWeakDualBCF = μ.toWeakDualBCF := by
    refine WeakDual.toStrongDual.injective ?_
    ext f
    simp only [_root_.map_add, map_smul, add_apply, smul_apply,
      WeakDual.toStrongDual_apply, ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    conv_rhs => rw [hmeas_decomp]
    have hint₁ : Integrable f (a • (μ₁ : Measure M)) :=
      (BoundedContinuousFunction.integrable (μ₁ : Measure M) f).smul_measure ENNReal.coe_ne_top
    have hint₂ : Integrable f (b • (μ₂ : Measure M)) :=
      (BoundedContinuousFunction.integrable (μ₂ : Measure M) f).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  have hseg : μ.toWeakDualBCF ∈ openSegment ℝ μ₁.toWeakDualBCF μ₂.toWeakDualBCF :=
    ⟨(a : ℝ), (b : ℝ), ENNReal.toReal_pos hB0 hB_top, ENNReal.toReal_pos hBc0 hBc_top, hab, hdual⟩
  have heq_prob : μ₁ = μ := injective_toWeakDualBCF <|
    (mem_extremePoints_iff_left.mp hext).2 μ₁.toWeakDualBCF ⟨μ₁, hμ₁, rfl⟩ μ₂.toWeakDualBCF
      ⟨μ₂, hμ₂, rfl⟩ hseg
  have hμ₁B : (μ₁ : Measure M) B = 1 := by
    simp only [μ₁, condProbMeasure_coe, smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      inter_self]
    exact ENNReal.inv_mul_cancel hB0 hB_top
  exact hB1 (heq_prob ▸ hμ₁B)

end Borel

section CompactMetric

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- On any nonempty compact metric space $M$, every continuous flow $\varphi$ admits at least one
$\varphi$-ergodic Borel probability measure. -/
theorem nonempty_ergodicFlowMeasures [Nonempty M] (ϕ : Flow ℝ M) :
    (ergodicFlowMeasures ϕ).Nonempty := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (M →ᵇ ℝ)) := weakDual_locallyConvexSpace (M →ᵇ ℝ)
  let S : Set (WeakDual ℝ (M →ᵇ ℝ)) :=
    ProbabilityMeasure.toWeakDualBCF '' Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x)
  have hS_compact : IsCompact S :=
    (Dynamics.isCompact_flowInvariantProbSet ϕ.continuous_toFun).image continuous_toWeakDualBCF
  have hS_nonempty : S.Nonempty :=
    (Dynamics.nonempty_flowInvariantProbSet (fun s t y ↦ ϕ.map_add s t y) ϕ.continuous_toFun
      (fun y ↦ ϕ.continuous continuous_id continuous_const)).image _
  obtain ⟨Λ, hΛ⟩ := hS_compact.extremePoints_nonempty hS_nonempty
  rcases extremePoints_subset hΛ with ⟨μ, hμ, rfl⟩
  exact ⟨(μ : Measure M), isErgodicProbMeasure_of_mem_extremePoints_toWeakDualBCF hμ hΛ⟩

/-- On any nonempty compact metric space $M$, `ergodicSupportClosure ϕ` is nonempty. -/
theorem nonempty_ergodicSupportClosure [Nonempty M] (ϕ : Flow ℝ M) :
    (ergodicSupportClosure ϕ).Nonempty := by
  obtain ⟨μ, hμ⟩ := nonempty_ergodicFlowMeasures ϕ
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)).mono
    (subset_ergodicSupportClosure_of_mem_ergodicFlowMeasures hμ)

/-- On any compact metric space $M$, every $\varphi$-invariant Borel probability measure $\mu$
assigns measure zero to `(ergodicSupportClosure ϕ)ᶜ`. -/
theorem measure_compl_ergodicSupportClosure_eq_zero_of_isInvariantProbMeasure
    {ϕ : Flow ℝ M} {μ : Measure M} (hμ : IsInvariantProbMeasure ϕ μ) :
    μ (ergodicSupportClosure ϕ)ᶜ = 0 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : Nonempty M := nonempty_of_isProbabilityMeasure μ
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (M →ᵇ ℝ)) := weakDual_locallyConvexSpace (M →ᵇ ℝ)
  let μ₀ : ProbabilityMeasure M := ⟨μ, hμ.isProbabilityMeasure⟩
  have hμ₀ : μ₀ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x) :=
    isInvariantProbMeasure_coe_iff_mem_flowInvariantProbSet.mp hμ
  let S : Set (WeakDual ℝ (M →ᵇ ℝ)) :=
    ProbabilityMeasure.toWeakDualBCF '' Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x)
  have hKM : closure (convexHull ℝ (S.extremePoints ℝ)) = S :=
    closure_convexHull_extremePoints
      ((Dynamics.isCompact_flowInvariantProbSet ϕ.continuous_toFun).image continuous_toWeakDualBCF)
      (Dynamics.convex_toWeakDualBCF_image_flowInvariantProbSet (fun t x ↦ ϕ t x))
  have hzero_of_vanish :
      ∀ f : M →ᵇ ℝ, (∀ x ∈ ergodicSupportClosure ϕ, f x = 0) → ∫ x, f x ∂μ = 0 := by
    intro f hf
    let Z : Set (WeakDual ℝ (M →ᵇ ℝ)) := {Λ | Λ f = 0}
    have hZ_closed : IsClosed Z := isClosed_eq (WeakDual.eval_continuous f) continuous_const
    have hZ_conv : Convex ℝ Z := fun Λ₁ h₁ Λ₂ h₂ a b _ _ _ ↦ by
      rw [mem_ofPred_eq] at h₁ h₂ ⊢
      rw [← WeakDual.toStrongDual_apply]
      simp only [_root_.map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
        smul_eq_mul, h₁, h₂, mul_zero, add_zero]
    have hext_sub : S.extremePoints ℝ ⊆ Z := by
      intro Λ hΛ
      rcases extremePoints_subset hΛ with ⟨ν, hν, rfl⟩
      have hsupp := subset_ergodicSupportClosure_of_mem_ergodicFlowMeasures
        (isErgodicProbMeasure_of_mem_extremePoints_toWeakDualBCF hν hΛ)
      have hae : f =ᵐ[(ν : Measure M)] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_)
          (Measure.measure_compl_support (μ := (ν : Measure M)))
        exact fun hx_supp ↦ hx (hf x (hsupp hx_supp))
      exact integral_eq_zero_of_ae hae
    exact (hKM ▸ closure_minimal (convexHull_min hext_sub hZ_conv) hZ_closed) ⟨μ₀, hμ₀, rfl⟩
  have hne_C : (ergodicSupportClosure ϕ).Nonempty := nonempty_ergodicSupportClosure ϕ
  let A : ℕ → Set M :=
    fun n ↦ {x : M | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x (ergodicSupportClosure ϕ)}
  have hA_null : ∀ n : ℕ, μ (A n) = 0 := fun n ↦ by
    let f : M →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ min 1 (((n : ℝ) + 1) * Metric.infDist x (ergodicSupportClosure ϕ)),
        continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))⟩
    have hint_zero : ∫ x, f x ∂μ = 0 := hzero_of_vanish f fun x hx ↦ by
      simp only [f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Metric.infDist_zero_of_mem hx, mul_zero, min_eq_right zero_le_one]
    have hA_meas : MeasurableSet (A n) :=
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _)).measurableSet
    have hle : ∀ x : M, (A n).indicator (1 : M → ℝ) x ≤ f x := fun x ↦ by
      by_cases hx : x ∈ A n
      · simp only [hx, indicator_of_mem, Pi.one_apply, f,
          BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, le_min_iff, le_rfl,
          true_and]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact (mul_inv_cancel₀ hn_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hx hn_pos.le)
      · simp only [hx, not_false_eq_true, indicator_of_notMem, f,
          BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, le_min_iff]
        exact ⟨zero_le_one, mul_nonneg (by positivity) Metric.infDist_nonneg⟩
    have hreal_le : μ.real (A n) ≤ 0 := by
      rw [← integral_indicator_one hA_meas, ← hint_zero]
      exact integral_mono ((integrable_const (1 : ℝ)).indicator hA_meas)
        (BoundedContinuousFunction.integrable μ f) hle
    exact (ENNReal.toReal_eq_zero_iff (μ (A n))).mp (le_antisymm hreal_le ENNReal.toReal_nonneg)
      |>.resolve_right (measure_ne_top μ (A n))
  have hcover : (ergodicSupportClosure ϕ)ᶜ ⊆ ⋃ n : ℕ, A n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (((isClosed_ergodicSupportClosure ϕ).notMem_iff_infDist_pos hne_C).mp hx)
    exact mem_iUnion.mpr ⟨n, by simpa only [A, mem_ofPred_eq, one_div] using hn.le⟩
  exact measure_mono_null hcover (measure_iUnion_null hA_null)

/-- On any compact metric space $M$, every $\varphi$-invariant Borel probability measure has
topological support contained in `ergodicSupportClosure ϕ`. -/
theorem support_subset_ergodicSupportClosure_of_isInvariantProbMeasure
    {ϕ : Flow ℝ M} {μ : Measure M} (hμ : IsInvariantProbMeasure ϕ μ) :
    μ.support ⊆ ergodicSupportClosure ϕ :=
  Measure.support_subset_of_isClosed (isClosed_ergodicSupportClosure ϕ)
    (measure_compl_ergodicSupportClosure_eq_zero_of_isInvariantProbMeasure hμ)

end CompactMetric

end KreinMilmanSupport

/-! ### 3. Attracting-center property and closed-center minimality -/

section AttractingAndMinimality

/-- On any compact metric space $M$ with its Borel $\sigma$-algebra, `ergodicSupportClosure ϕ` is
an attracting center for $\varphi$. -/
theorem isAttractingCenter_ergodicSupportClosure
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (ϕ : Flow ℝ M) : IsAttractingCenter ϕ (ergodicSupportClosure ϕ) := by
  by_cases hM : Nonempty M
  · rw [isAttractingCenter_iff_forall_pos_tendsto]
    intro x δ hδ
    let C : Set M := ergodicSupportClosure ϕ
    have hneC : C.Nonempty := nonempty_ergodicSupportClosure ϕ
    let g : ℝ → M → M := fun t y ↦ ϕ t y
    have hg : Continuous (Function.uncurry g) := ϕ.continuous continuous_fst continuous_snd
    have hadd : ∀ s t y, g (s + t) y = g s (g t y) := fun s t y ↦ ϕ.map_add s t y
    have hinv_univ : IsForwardInvariant g Set.univ := fun _ _ _ _ ↦ mem_univ _
    let φ : M → ℝ := fun y ↦ max 0 (1 - δ⁻¹ * Metric.infDist y C)
    have hφ : Continuous φ :=
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt C)))
    have hφ_le_ind : ∀ y : M, φ y ≤ (openThickening C δ).indicator (1 : M → ℝ) y := fun y ↦ by
      by_cases hy : y ∈ openThickening C δ
      · simp only [hy, indicator_of_mem, Pi.one_apply, φ, max_le_iff, zero_le_one, true_and]
        linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (Metric.infDist_nonneg (x := y) (s := C))]
      · simp only [hy, not_false_eq_true, indicator_of_notMem, φ, max_le_iff, le_rfl, true_and]
        have hge : δ ≤ Metric.infDist y C := not_lt.mp fun hlt ↦ by
          rcases (Metric.infDist_lt_iff hneC).mp hlt with ⟨z, hz, hdist⟩
          exact hy ⟨z, hz, by rwa [dist_comm]⟩
        linarith [(inv_mul_cancel₀ hδ.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hδ.le))]
    obtain ⟨μ₀, hμ₀, hmin_eq⟩ :=
      Dynamics.exists_mem_flowInvariantProbOn_eq_ergodicMin hg hadd isCompact_univ
        Set.univ_nonempty hinv_univ hφ
    have hμ₀_compl : (μ₀ : Measure M) Cᶜ = 0 :=
      measure_compl_ergodicSupportClosure_eq_zero_of_isInvariantProbMeasure
        (isInvariantProbMeasure_coe_iff_mem_flowInvariantProbSet.mpr hμ₀.1)
    have hφ_ae : φ =ᵐ[(μ₀ : Measure M)] (fun _ ↦ (1 : ℝ)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_) hμ₀_compl
      intro hyC
      exact hy (by simp [φ, Metric.infDist_zero_of_mem hyC])
    have hergMin_one : Dynamics.ergodicMin g Set.univ φ = 1 := by
      rw [← hmin_eq, integral_congr_ae hφ_ae, integral_const, probReal_univ, one_smul]
    have htend_min : Tendsto (fun T ↦ Dynamics.minBirkhoffAvg g Set.univ φ T / T) atTop (𝓝 1) := by
      simpa [hergMin_one] using
        Dynamics.tendsto_minBirkhoffAvg_div_ergodicMin hg hadd isCompact_univ Set.univ_nonempty
          hinv_univ hφ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_min tendsto_const_nhds ?_
      (eventually_atTop.mpr ⟨0, fun t ht ↦ empiricalThickeningAvg_le_one ϕ C δ x ht⟩)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hmin_le : Dynamics.minBirkhoffAvg g Set.univ φ t ≤
        Dynamics.flowBirkhoffIntegral g φ t x := by
      rw [Dynamics.minBirkhoffAvg_def]
      exact csInf_le
        (isCompact_univ.image (Dynamics.continuous_flowBirkhoffIntegral hg hφ t)).bddBelow
        ⟨x, mem_univ x, rfl⟩
    have hint_le : Dynamics.flowBirkhoffIntegral g φ t x ≤
        ∫ s in (0 : ℝ)..t, (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x) := by
      rw [Dynamics.flowBirkhoffIntegral_def]
      exact intervalIntegral.integral_mono_on ht.le
        ((hφ.comp (ϕ.continuous continuous_id continuous_const)).intervalIntegrable 0 t)
        (intervalIntegrable_indicator_openThickening ϕ C δ x 0 t)
        (fun s _ ↦ hφ_le_ind (ϕ s x))
    rw [div_eq_inv_mul, empiricalThickeningAvg_def]
    exact mul_le_mul_of_nonneg_left (hmin_le.trans hint_le) (inv_nonneg.mpr ht.le)
  · rw [not_nonempty_iff] at hM
    exact fun x ↦ isEmptyElim x

section ClosedAttractingCenter

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- On any pseudometric Borel space $M$, if $C \subseteq M$ is a closed attracting center for
$\varphi$, then every $\varphi$-invariant Borel probability measure $\mu$ satisfies
$\mu(C^c) = 0$. -/
theorem measure_compl_eq_zero_of_isClosed_isAttractingCenter
    {ϕ : Flow ℝ M} {C : Set M} (hC : IsClosed C) (hattr : IsAttractingCenter ϕ C)
    {μ : Measure M} (hμ : IsInvariantProbMeasure ϕ μ) : μ Cᶜ = 0 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let μ₀ : ProbabilityMeasure M := ⟨μ, hμ.isProbabilityMeasure⟩
  have hμ₀ : μ₀ ∈ Dynamics.flowInvariantProbSet (fun t x ↦ ϕ t x) :=
    isInvariantProbMeasure_coe_iff_mem_flowInvariantProbSet.mp hμ
  have hthick_null : ∀ {δ : ℝ}, 0 < δ → μ (openThickening C δ)ᶜ = 0 := fun {δ} hδ ↦ by
    let U : Set M := openThickening C δ
    have hU_meas : MeasurableSet U := (isOpen_openThickening C δ).measurableSet
    let indU : M → ℝ := U.indicator 1
    have hindU_meas : Measurable indU := measurable_const.indicator hU_meas
    have hmeas_uncurry : Measurable (fun p : ℝ × M ↦ indU (ϕ p.1 p.2)) :=
      hindU_meas.comp (ϕ.continuous continuous_fst continuous_snd).measurable
    have hprod_int : ∀ T : ℝ, 0 < T →
        Integrable (fun p : ℝ × M ↦ indU (ϕ p.1 p.2))
          ((volume.restrict (Ioc 0 T)).prod μ) := fun T _ ↦
      Integrable.of_bound hmeas_uncurry.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by by_cases hp : ϕ p.1 p.2 ∈ U <;> simp [indU, hp])
    have havg_int_eq : ∀ T : ℝ, 0 < T →
        ∫ x, empiricalThickeningAvg ϕ C δ x T ∂μ = μ.real U := fun T hT ↦ by
      have hheq : (fun x : M ↦ empiricalThickeningAvg ϕ C δ x T) =
          fun x : M ↦ T⁻¹ * Dynamics.flowBirkhoffIntegral (fun t y ↦ ϕ t y) indU T x := by
        ext x; rw [empiricalThickeningAvg_def, Dynamics.flowBirkhoffIntegral_def]
      have hfub : ∫ x, Dynamics.flowBirkhoffIntegral (fun t y ↦ ϕ t y) indU T x ∂μ =
          T * ∫ x, indU x ∂μ :=
        Dynamics.integral_flowBirkhoffIntegral_eq_mul_of_integrable (μ := μ₀) hμ₀
          hindU_meas.aestronglyMeasurable hT.le (hprod_int T hT)
      rw [hheq, integral_const_mul, hfub, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul,
        integral_indicator_one hU_meas]
    let F : ℕ → M → ℝ := fun n x ↦ empiricalThickeningAvg ϕ C δ x ((n : ℝ) + 1)
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have heq : F n = fun x : M ↦
          ((n : ℝ) + 1)⁻¹ * ∫ s in Ioc 0 ((n : ℝ) + 1), indU (ϕ s x) := by
        ext x
        simp only [F, empiricalThickeningAvg_def, intervalIntegral.integral_of_le hn.le, indU, U]
      rw [heq]
      exact (hmeas_uncurry.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ioc 0 ((n : ℝ) + 1)))).const_mul _ |>.aestronglyMeasurable
    have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ (1 : ℝ) := fun n ↦
      Filter.Eventually.of_forall fun x ↦ by
        have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (empiricalThickeningAvg_nonneg ϕ C δ x hn)]
        exact empiricalThickeningAvg_le_one ϕ C δ x hn
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (1 : ℝ)) :=
      Filter.Eventually.of_forall fun x ↦
        ((isAttractingCenter_iff_forall_pos_tendsto.mp hattr) x hδ).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_int : Tendsto (fun n : ℕ ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : M, (1 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas (integrable_const 1)
        hF_bound hF_lim
    have hconst_int : (fun n : ℕ ↦ ∫ x, F n x ∂μ) = fun _ ↦ μ.real U :=
      funext fun n ↦ havg_int_eq ((n : ℝ) + 1) (by positivity)
    rw [hconst_int, integral_const, probReal_univ, one_smul] at htend_int
    have hreal_one : μ.real U = 1 := tendsto_nhds_unique tendsto_const_nhds htend_int
    have hU_one : μ U = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ U)]
      change ENNReal.ofReal (μ.real U) = 1
      rw [hreal_one, ENNReal.ofReal_one]
    exact (prob_compl_eq_zero_iff hU_meas).mpr hU_one
  have hcover : Cᶜ ⊆ ⋃ n : ℕ, (openThickening C (1 / ((n : ℝ) + 1)))ᶜ := fun x hx ↦ by
    have hx_not_cl : x ∉ closure C := by rwa [hC.closure_eq]
    rw [closure_eq_iInter_openThickening C, mem_iInter₂] at hx_not_cl
    push Not at hx_not_cl
    rcases hx_not_cl with ⟨δ, hδ, hxδ⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨n, fun hmem ↦ hxδ (openThickening_mono Subset.rfl hn.le hmem)⟩
  exact measure_mono_null hcover
    (measure_iUnion_null fun n ↦ hthick_null (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))

/-- On any pseudometric Borel space $M$, if $C \subseteq M$ is a closed attracting center for
$\varphi$, then every $\varphi$-invariant Borel probability measure $\mu$ satisfies
$\mathrm{supp}(\mu) \subseteq C$. -/
theorem support_subset_of_isClosed_isAttractingCenter
    {ϕ : Flow ℝ M} {C : Set M} (hC : IsClosed C) (hattr : IsAttractingCenter ϕ C)
    {μ : Measure M} (hμ : IsInvariantProbMeasure ϕ μ) : μ.support ⊆ C :=
  Measure.support_subset_of_isClosed hC
    (measure_compl_eq_zero_of_isClosed_isAttractingCenter hC hattr hμ)

/-- On any pseudometric Borel space $M$, every closed attracting center $C \subseteq M$ contains
`ergodicSupportClosure ϕ`. -/
theorem ergodicSupportClosure_subset_of_isClosed_isAttractingCenter
    {ϕ : Flow ℝ M} {C : Set M} (hC : IsClosed C) (hattr : IsAttractingCenter ϕ C) :
    ergodicSupportClosure ϕ ⊆ C :=
  closure_minimal
    (iUnion₂_subset fun _ hμ ↦
      support_subset_of_isClosed_isAttractingCenter hC hattr hμ.isInvariantProbMeasure)
    hC

end ClosedAttractingCenter

end AttractingAndMinimality

/-! ### 4. Zhou's minimal attracting center characterization and singleton equilibria -/

section ZhouCharacterization

private lemma support_dirac_eq_singleton
    {M : Type*} [TopologicalSpace M] [T1Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (p : M) : (Measure.dirac p).support = {p} := by
  ext x
  rw [(nhds_basis_opens x).mem_measureSupport, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h U ⟨hxU, hUopen⟩ ↦ ?_⟩
  · by_contra hne
    have hpos := hx {p}ᶜ ⟨hne, isClosed_singleton.isOpen_compl⟩
    rw [Measure.dirac_apply' p isClosed_singleton.isOpen_compl.measurableSet] at hpos
    simp at hpos
  · rw [h] at hxU
    rw [Measure.dirac_apply' p hUopen.measurableSet]
    simp [hxU]

private lemma eq_dirac_of_isProbabilityMeasure_of_compl_singleton_eq_zero
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    {μ : Measure M} [IsProbabilityMeasure μ] {p : M} (hcompl : μ ({p} : Set M)ᶜ = 0) :
    μ = Measure.dirac p := by
  have hp_one : μ {p} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton p)).mp hcompl
  refine Measure.ext fun B hB ↦ ?_
  have hB_eq : μ B = μ (B ∩ {p}) := by
    rw [← measure_inter_add_sdiff B (measurableSet_singleton p),
      measure_mono_null (sdiff_subset_compl B {p}) hcompl, add_zero]
  rw [hB_eq, Measure.dirac_apply' p hB]
  by_cases hpB : p ∈ B
  · simp [hpB, hp_one]
  · have hinter : B ∩ {p} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hpB (mem_singleton_iff.mp hx.2 ▸ hx.1)
    simp [hpB, hinter]

/-- If $p \in \mathrm{Fix}(\varphi)$ and $\{p\}$ is an attracting center on a pseudometric $T_1$
Borel space, then every $\varphi$-invariant Borel probability measure equals $\delta_p$. -/
theorem invariantFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton
    {M : Type*} [PseudoMetricSpace M] [T1Space M] [MeasurableSpace M] [BorelSpace M]
    {ϕ : Flow ℝ M} {p : M} (hp : p ∈ ϕ.stationarySet) (hattr : IsAttractingCenter ϕ {p}) :
    invariantFlowMeasures ϕ = {Measure.dirac p} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_)
    (singleton_subset_iff.mpr (dirac_mem_invariantFlowMeasures_iff.mpr hp))
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact mem_singleton_iff.mpr (eq_dirac_of_isProbabilityMeasure_of_compl_singleton_eq_zero
    (measure_compl_eq_zero_of_isClosed_isAttractingCenter isClosed_singleton hattr hμ))

/-- If $\mathcal{M}_{\mathrm{erg},\varphi} = \{\delta_p\}$ on a $T_1$ space with measurable open
sets, then `ergodicSupportClosure ϕ = {p}`. -/
theorem ergodicSupportClosure_eq_singleton_of_ergodicFlowMeasures_eq_singleton_dirac
    {M : Type*} [TopologicalSpace M] [T1Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ϕ : Flow ℝ M} {p : M} (herg : ergodicFlowMeasures ϕ = {Measure.dirac p}) :
    ergodicSupportClosure ϕ = {p} := by
  rw [ergodicSupportClosure_def, herg, biUnion_singleton, support_dirac_eq_singleton,
    isClosed_singleton.closure_eq]

section CompactMetric

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- On any compact metric space $M$ with its Borel $\sigma$-algebra, `ergodicSupportClosure ϕ` is a
minimal attracting center for $\varphi$. -/
theorem isMinimalAttractingCenter_ergodicSupportClosure (ϕ : Flow ℝ M) :
    IsMinimalAttractingCenter ϕ (ergodicSupportClosure ϕ) := by
  refine ⟨isAttractingCenter_ergodicSupportClosure ϕ, isCompact_ergodicSupportClosure ϕ,
    isInvariant_iff_forall_image_eq.mp (isInvariant_ergodicSupportClosure ϕ), ?_⟩
  rintro ⟨C', hss, hattr, hcpt, _⟩
  exact not_subset_of_ssubset hss
    (ergodicSupportClosure_subset_of_isClosed_isAttractingCenter hcpt.isClosed hattr)

/-- **Zhou's characterization of the minimal attracting center**: on any compact metric space $M$
with its Borel $\sigma$-algebra, a subset $C \subseteq M$ is a minimal attracting center for a
continuous flow $\varphi$ if and only if $C$ equals the closure of the union of topological supports
of all $\varphi$-ergodic probability measures. -/
theorem isMinimalAttractingCenter_iff_eq_ergodicSupportClosure {ϕ : Flow ℝ M} {C : Set M} :
    IsMinimalAttractingCenter ϕ C ↔ C = ergodicSupportClosure ϕ := by
  refine ⟨fun hC ↦ ?_, fun h ↦ h ▸ isMinimalAttractingCenter_ergodicSupportClosure ϕ⟩
  exact (hC.eq_of_subset
    (ergodicSupportClosure_subset_of_isClosed_isAttractingCenter hC.isCompact.isClosed
      hC.isAttractingCenter)
    (isAttractingCenter_ergodicSupportClosure ϕ)
    (isCompact_ergodicSupportClosure ϕ)
    (isInvariant_ergodicSupportClosure ϕ)).symm

/-- If $p \in \mathrm{Fix}(\varphi)$ and $\{p\}$ is an attracting center on a compact metric Borel
space, then $\{p\}$ is the minimal attracting center and $\delta_p$ is the unique $\varphi$-ergodic
probability measure. -/
theorem ergodicFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton
    {ϕ : Flow ℝ M} {p : M} (hp : p ∈ ϕ.stationarySet) (hattr : IsAttractingCenter ϕ {p}) :
    IsMinimalAttractingCenter ϕ {p} ∧ ergodicFlowMeasures ϕ = {Measure.dirac p} := by
  have herg : ergodicFlowMeasures ϕ = {Measure.dirac p} :=
    Subset.antisymm
      ((ergodicFlowMeasures_subset_invariantFlowMeasures ϕ).trans_eq
        (invariantFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton hp hattr))
      (singleton_subset_iff.mpr (dirac_mem_ergodicFlowMeasures_iff.mpr hp))
  exact ⟨isMinimalAttractingCenter_iff_eq_ergodicSupportClosure.mpr
    (ergodicSupportClosure_eq_singleton_of_ergodicFlowMeasures_eq_singleton_dirac herg).symm, herg⟩

/-- Conversely, if $\mathcal{M}_{\mathrm{erg},\varphi} = \{\delta_p\}$ on a compact metric Borel
space, then $\{p\}$ is the minimal attracting center (and in particular an attracting center) for
$\varphi$. -/
theorem isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac
    {ϕ : Flow ℝ M} {p : M} (herg : ergodicFlowMeasures ϕ = {Measure.dirac p}) :
    IsMinimalAttractingCenter ϕ {p} ∧ IsAttractingCenter ϕ {p} := by
  have hmin : IsMinimalAttractingCenter ϕ {p} :=
    isMinimalAttractingCenter_iff_eq_ergodicSupportClosure.mpr
      (ergodicSupportClosure_eq_singleton_of_ergodicFlowMeasures_eq_singleton_dirac herg).symm
  exact ⟨hmin, hmin.isAttractingCenter⟩

/-- Under statistical triviality $\mathcal{M}_{\mathrm{erg},\varphi} = \{\delta_p\}$ on a compact
metric Borel space, the empirical occupation average in $B(p, \delta)$ converges to $1$ as
$t \to +\infty$ for every $x \in M$ and $\delta > 0$. -/
theorem tendsto_empiricalThickeningAvg_singleton_of_ergodicFlowMeasures_eq_singleton_dirac
    {ϕ : Flow ℝ M} {p : M} (herg : ergodicFlowMeasures ϕ = {Measure.dirac p})
    (x : M) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (empiricalThickeningAvg ϕ {p} δ x) atTop (𝓝 1) :=
  (isAttractingCenter_iff_forall_pos_tendsto.mp
    (isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac herg).2) x hδ

/-- For any topologically chaotic and statistically trivial flow $\varphi$ on a compact metric
Borel space, there exists a unique stationary point $p$ and $\{p\}$ is the minimal attracting center
of $\varphi$. -/
theorem IsTopChaoticStatTrivial.isMinimalAttractingCenter_singleton
    {ϕ : Flow ℝ M} (h : IsTopChaoticStatTrivial ϕ) :
    ∃ p : M, ϕ.stationarySet = {p} ∧ IsMinimalAttractingCenter ϕ {p} := by
  rcases h.2 with ⟨p, hp, herg⟩
  exact ⟨p, hp, (isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac herg).1⟩

end CompactMetric

end ZhouCharacterization

/-! ### 5. Benchmark witnesses on `UnitAddCircle` -/

section UnitAddCircleWitnesses

/-- On `UnitAddCircle`, `Set.univ` fails the literal minimal attracting-center predicate for
`Flow.unitAddCircleRotFlow` (whereas `isMinimalAttractingCenter_univ_unitAddCircleRotFlow`
holds). -/
theorem not_isLiteralMinimalAttractingCenter_univ_unitAddCircleRotFlow :
    ¬ IsLiteralMinimalAttractingCenter unitAddCircleRotFlow Set.univ :=
  not_isLiteralMinimalAttractingCenter_of_nonempty unitAddCircleRotFlow Set.univ

/-- On `UnitAddCircle`, the closure of the union of supports of ergodic measures of
`Flow.unitAddCircleRotFlow` equals `Set.univ`. -/
theorem ergodicSupportClosure_unitAddCircleRotFlow :
    ergodicSupportClosure unitAddCircleRotFlow = Set.univ :=
  (isMinimalAttractingCenter_iff_eq_ergodicSupportClosure.mp
    isMinimalAttractingCenter_univ_unitAddCircleRotFlow).symm

end UnitAddCircleWitnesses

end Papers.arxiv_2408_00285

end
