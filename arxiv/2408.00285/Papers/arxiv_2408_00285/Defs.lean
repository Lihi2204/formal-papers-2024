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

public import PaperLib.Dynamics.Flow.MinimalSet
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover

/-!
# Foundations for Topological Chaos, Statistical Triviality, and Time-Changed Flows

This module develops the foundational definitions, structural characterizations, canonical section
topology, and `[Nontrivial]` benchmark witnesses for topological chaos, statistical triviality,
attracting centers, and smooth time-changed flows of $C^r$ vector fields on manifolds, adapted
from `arXiv:2408.00285` inside `Papers.«arxiv-2408.00285»`:

1. **Continuous and $C^r$ flows, invariant sets, and stationary sets**: bidirectional image and
   preimage characterizations of `Flow.IsInvariant` for group-indexed flows, complement invariance,
   equivariance of `Flow.stationarySet` and `(Flow.stationarySet)ᶜ`, and the $C^r$ regularity
   predicate `IsCrFlow` on `ChartedSpace` manifolds.
2. **Flow-invariant and flow-ergodic Borel probability measures**: the image-measure invariance
   predicate `IsInvariantProbMeasure` and invariant-measure locus `invariantFlowMeasures`,
   equivalence with pointwise `MeasureTheory.MeasurePreserving` on Borel spaces, the ergodicity
   predicate `IsErgodicProbMeasure` and ergodic-measure locus `ergodicFlowMeasures`, and
   characterization of invariant/ergodic Dirac measures via `Flow.stationarySet`.
3. **Topologically chaotic and statistically trivial flows (`IsTopChaoticStatTrivial`)**:
   transitivity (existence of a dense orbit) combined with a unique stationary point carrying the
   unique ergodic Borel probability measure, together with `[Nontrivial]` separation witnesses
   (`Flow.expScalingFlow` on $\mathbb{R}$ and `Flow.unitAddCircleRotFlow` on `UnitAddCircle`).
4. **Global flows of $C^r$ vector fields and canonical $C^r$ section topology**: the global flow
   `toFlow` of a $C^r$ ($1 \le r$) vector field on a compact boundaryless manifold, its $C^r$
   regularity and zero-locus stationary-set identity, the subset `chaoticStatTrivialSet`
   ($\mathcal{T}^r(M)$), and the parameter-free compact derivative topology `canonicalTopology`
   on $C^n$ vector-bundle sections with cover-independence, locally convex topological vector
   space properties, Hausdorffness, and continuity of point evaluation.
5. **Open metric thickenings, empirical occupation averages, and attracting centers**: the open
   $\delta$-thickening `openThickening`, empirical occupation time averages
   `empiricalThickeningAvg`, unconditional integrability and $[0, 1]$ boundedness/coboundedness
   along `Filter.atTop`, `IsAttractingCenter` and its sharp equivalence with convergence to $1$
   at every fixed radius $\delta > 0$ (`isAttractingCenter_iff_forall_pos_tendsto`), and both
   the literal (`IsLiteralMinimalAttractingCenter`) and repaired (`IsMinimalAttractingCenter`)
   minimal attracting-center predicates together with their separation on `UnitAddCircle`.
6. **Time-reparameterization cocycles and natural time-changed flows**: continuous strictly
   increasing additive cocycles `IsReparamCocycle` off `Flow.stationarySet`, time-changed
   continuous flows `IsTimeChangedFlow` (preserving `Flow.stationarySet`), and $C^r$ natural
   time-changed vector-field flows `IsNaturalTimeChangedFlow`.

## Main declarations

* `isInvariant_iff_forall_image_eq`, `isInvariant_iff_forall_preimage_eq`,
  `isInvariant_compl_iff`, `mem_stationarySet_apply_iff`,
  `isInvariant_compl_stationarySet`, `IsCrFlow`, `isCrFlow_iff_contMDiff_uncurry`,
  `IsCrFlow.of_le`: invariant-set equivalences, stationary-complement invariance, and $C^r$
  flow regularity.
* `IsInvariantProbMeasure`, `isInvariantProbMeasure_iff_measurePreserving`,
  `invariantFlowMeasures`, `IsErgodicProbMeasure`, `ergodicFlowMeasures`,
  `dirac_mem_invariantFlowMeasures_iff`, `dirac_mem_ergodicFlowMeasures_iff`:
  flow-invariant and flow-ergodic probability measures and Dirac equilibrium characterizations.
* `IsTopChaoticStatTrivial`, `IsTopChaoticStatTrivial.exists_dense_orbit`,
  `IsTopChaoticStatTrivial.exists_unique_stationaryPt`,
  `ergodicFlowMeasures_expScalingFlow`, `not_isTopChaoticStatTrivial_expScalingFlow`,
  `not_isTopChaoticStatTrivial_unitAddCircleRotFlow`: topological chaos with statistical
  triviality and `[Nontrivial]` separation witnesses.
* `toFlow`, `toFlow_apply`, `isMIntegralCurve_toFlow`, `isCrFlow_toFlow`,
  `stationarySet_toFlow`, `chaoticStatTrivialSet`, `canonicalTopology`,
  `canonicalTopology_eq_frameTopology_of_cover`,
  `isTopologicalAddGroup_canonicalTopology`, `continuousSMul_canonicalTopology`,
  `locallyConvexSpace_canonicalTopology`, `t2Space_canonicalTopology`,
  `continuous_eval_const_canonicalTopology`: global flows of $C^r$ vector fields,
  $\mathcal{T}^r(M)$, and the canonical parameter-free $C^n$ section topology.
* `openThickening`, `openThickening_eq_biUnion_ball`,
  `openThickening_eq_thickening`, `empiricalThickeningAvg`,
  `intervalIntegrable_indicator_openThickening`, `IsAttractingCenter`,
  `isAttractingCenter_iff_forall_pos_tendsto`, `IsLiteralMinimalAttractingCenter`,
  `IsMinimalAttractingCenter`: open thickenings, occupation time averages, attracting centers,
  and minimal attracting centers.
* `IsReparamCocycle`, `IsTimeChangedFlow`, `IsTimeChangedFlow.stationarySet_eq`,
  `IsNaturalTimeChangedFlow`: continuous reparameterization cocycles, time-changed
  flows, and $C^r$ natural time-changed vector-field flows.

## Source correspondence

* Source file: `main.tex`
* Section 1, lines 228–236: `IsCrFlow`, `IsInvariantProbMeasure`,
  `invariantFlowMeasures`, `IsErgodicProbMeasure`, `ergodicFlowMeasures`,
  `dirac_mem_invariantFlowMeasures_iff`, `dirac_mem_ergodicFlowMeasures_iff`.
* `\label{def.top chaos and stat trivial}` (lines 238–241): `IsTopChaoticStatTrivial`.
* Section 1, lines 253–254 and `\label{Main thm}` (lines 304–311): `toFlow`,
  `chaoticStatTrivialSet`, `canonicalTopology`.
* Section 2.1, lines 325–342: `openThickening`, `empiricalThickeningAvg`,
  `IsAttractingCenter`, `isAttractingCenter_iff_forall_pos_tendsto`,
  `IsLiteralMinimalAttractingCenter`, `IsMinimalAttractingCenter`.
* Section 2.2, lines 382–409: `IsReparamCocycle`, `IsTimeChangedFlow`,
  `IsNaturalTimeChangedFlow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_00285

open Bundle ContMDiffSection Filter Flow Function MeasureTheory Metric Set Topology
  TopologicalSpace
open scoped ContDiff Manifold

/-! ### 1. Continuous and $C^r$ flows, invariant sets, and stationary sets -/

section GroupInvariance

variable {τ M : Type*} [TopologicalSpace τ] [TopologicalSpace M]

section AddGroup

variable [AddGroup τ]

/-- A subset $B \subseteq M$ is $\varphi$-invariant under a group-indexed flow $\varphi$ if and only
if $\varphi_t(B) = B$ for every time $t \in \tau$. -/
theorem isInvariant_iff_forall_image_eq {ϕ : Flow τ M} {B : Set M} :
    IsInvariant ϕ B ↔ ∀ t : τ, ϕ t '' B = B :=
  ϕ.isInvariant_iff_image_eq B

/-- A subset $B \subseteq M$ is $\varphi$-invariant under a group-indexed flow $\varphi$ if and only
if $\varphi_t^{-1}(B) = B$ for every time $t \in \tau$. -/
theorem isInvariant_iff_forall_preimage_eq {ϕ : Flow τ M} {B : Set M} :
    IsInvariant ϕ B ↔ ∀ t : τ, ϕ t ⁻¹' B = B := by
  rw [isInvariant_iff_forall_image_eq]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have himg := ϕ.image_eq_preimage_symm (-t) B
    rw [neg_neg] at himg
    rw [← himg, h (-t)]
  · rw [ϕ.image_eq_preimage_symm t B, h (-t)]

/-- Under a group-indexed flow $\varphi$, $B^c$ is $\varphi$-invariant iff $B$ is
$\varphi$-invariant. -/
theorem isInvariant_compl_iff {ϕ : Flow τ M} {B : Set M} :
    IsInvariant ϕ Bᶜ ↔ IsInvariant ϕ B := by
  simp only [isInvariant_iff_forall_preimage_eq, preimage_compl, compl_inj_iff]

end AddGroup

section AddCommGroup

variable [AddCommGroup τ]

/-- Under a flow $\varphi$ of a commutative additive group $\tau$, $\varphi_t(x)$ belongs to
$\mathrm{Fix}(\varphi)$ if and only if $x \in \mathrm{Fix}(\varphi)$. -/
theorem mem_stationarySet_apply_iff {ϕ : Flow τ M} {t : τ} {x : M} :
    ϕ t x ∈ ϕ.stationarySet ↔ x ∈ ϕ.stationarySet := by
  refine ⟨fun h ↦ ?_, fun h ↦ ϕ.isInvariant_stationarySet t h⟩
  have hneg := ϕ.isInvariant_stationarySet (-t) h
  rwa [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply] at hneg

/-- Under a flow $\varphi$ of a commutative additive group $\tau$, $\varphi_t(x)$ is a stationary
point if and only if $x$ is a stationary point. -/
theorem isStationaryPt_apply_iff {ϕ : Flow τ M} {t : τ} {x : M} :
    ϕ.IsStationaryPt (ϕ t x) ↔ ϕ.IsStationaryPt x :=
  mem_stationarySet_apply_iff

/-- Under a flow $\varphi$ of a commutative additive group $\tau$, the regular locus
$(\mathrm{Fix}(\varphi))^c$ is $\varphi$-invariant. -/
theorem isInvariant_compl_stationarySet (ϕ : Flow τ M) :
    IsInvariant ϕ (ϕ.stationarySet)ᶜ :=
  isInvariant_compl_iff.mpr ϕ.isInvariant_stationarySet

/-- Under a flow $\varphi$ of a commutative additive group $\tau$, $\varphi_t(x)$ belongs to
$(\mathrm{Fix}(\varphi))^c$ if and only if $x \in (\mathrm{Fix}(\varphi))^c$. -/
theorem mem_compl_stationarySet_apply_iff {ϕ : Flow τ M} {t : τ} {x : M} :
    ϕ t x ∈ (ϕ.stationarySet)ᶜ ↔ x ∈ (ϕ.stationarySet)ᶜ :=
  not_congr mem_stationarySet_apply_iff

end AddCommGroup

end GroupInvariance

section CrFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous $\mathbb{R}$-flow $\varphi$ on a charted space $M$ is a $C^r$ flow with respect to
model with corners $I$ if $(x, t) \mapsto \varphi_t(x)$ is $C^r$ on $M \times \mathbb{R}$. -/
@[expose] def IsCrFlow (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (ϕ : Flow ℝ M) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ)) I r (fun p : M × ℝ ↦ ϕ p.2 p.1)

lemma isCrFlow_def (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (ϕ : Flow ℝ M) :
    IsCrFlow I r ϕ = ContMDiff (I.prod 𝓘(ℝ)) I r (fun p : M × ℝ ↦ ϕ p.2 p.1) := rfl

@[simp, grind =]
lemma isCrFlow_iff {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {ϕ : Flow ℝ M} :
    IsCrFlow I r ϕ ↔ ContMDiff (I.prod 𝓘(ℝ)) I r (fun p : M × ℝ ↦ ϕ p.2 p.1) := Iff.rfl

/-- A flow $\varphi$ is $C^r$ on $M \times \mathbb{R}$ iff `Function.uncurry ϕ` is $C^r$ on
$\mathbb{R} \times M$. -/
theorem isCrFlow_iff_contMDiff_uncurry {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {ϕ : Flow ℝ M} :
    IsCrFlow I r ϕ ↔ ContMDiff (𝓘(ℝ).prod I) I r (Function.uncurry ϕ) :=
  ⟨fun h ↦ h.comp (contMDiff_snd.prodMk contMDiff_fst),
    fun h ↦ h.comp (contMDiff_snd.prodMk contMDiff_fst)⟩

/-- Monotonicity of `IsCrFlow` in the differentiability order $r$. -/
theorem IsCrFlow.of_le {I : ModelWithCorners ℝ E H} {r s : ℕ∞ω} {ϕ : Flow ℝ M}
    (h : IsCrFlow I s ϕ) (hrs : r ≤ s) : IsCrFlow I r ϕ :=
  ContMDiff.of_le h hrs

/-- Every time-$t$ map $\varphi_t \colon M \to M$ of a $C^r$ flow $\varphi$ is $C^r$. -/
theorem IsCrFlow.contMDiff_apply {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {ϕ : Flow ℝ M}
    (h : IsCrFlow I r ϕ) (t : ℝ) : ContMDiff I I r (ϕ t) :=
  h.comp (contMDiff_id.prodMk contMDiff_const)

end CrFlow

/-! ### 2. Flow-invariant and flow-ergodic Borel probability measures -/

section Measures

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- A probability measure $\mu$ on $M$ is $\varphi$-invariant if $\mu(\varphi_t(B)) = \mu(B)$ for
every $t \in \mathbb{R}$ and every measurable set $B \subseteq M$. -/
@[expose] def IsInvariantProbMeasure (ϕ : Flow ℝ M) (μ : Measure M) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (t : ℝ) ⦃B : Set M⦄, MeasurableSet B → μ (ϕ t '' B) = μ B

lemma isInvariantProbMeasure_def (ϕ : Flow ℝ M) (μ : Measure M) :
    IsInvariantProbMeasure ϕ μ =
      (IsProbabilityMeasure μ ∧ ∀ (t : ℝ) ⦃B : Set M⦄, MeasurableSet B → μ (ϕ t '' B) = μ B) :=
  rfl

@[simp, grind =]
lemma isInvariantProbMeasure_iff {ϕ : Flow ℝ M} {μ : Measure M} :
    IsInvariantProbMeasure ϕ μ ↔
      IsProbabilityMeasure μ ∧ ∀ (t : ℝ) ⦃B : Set M⦄, MeasurableSet B → μ (ϕ t '' B) = μ B :=
  Iff.rfl

/-- Every $\varphi$-invariant probability measure is a probability measure. -/
theorem IsInvariantProbMeasure.isProbabilityMeasure {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : IsInvariantProbMeasure ϕ μ) : IsProbabilityMeasure μ := hμ.1

/-- Image-measure invariance of a $\varphi$-invariant probability measure on measurable sets. -/
theorem IsInvariantProbMeasure.measure_image_eq {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : IsInvariantProbMeasure ϕ μ) (t : ℝ) {B : Set M} (hB : MeasurableSet B) :
    μ (ϕ t '' B) = μ B := hμ.2 t hB

/-- Preimage-measure invariance of a $\varphi$-invariant probability measure on measurable sets. -/
theorem IsInvariantProbMeasure.measure_preimage_eq {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : IsInvariantProbMeasure ϕ μ) (t : ℝ) {B : Set M} (hB : MeasurableSet B) :
    μ (ϕ t ⁻¹' B) = μ B := by
  have himg := ϕ.image_eq_preimage_symm (-t) B
  rw [neg_neg] at himg
  rw [← himg]
  exact hμ.measure_image_eq (-t) hB

/-- The set $\mathcal{M}_{\mathrm{inv},\varphi}$ of $\varphi$-invariant probability measures on
$M$. -/
@[expose] def invariantFlowMeasures (ϕ : Flow ℝ M) : Set (Measure M) :=
  {μ | IsInvariantProbMeasure ϕ μ}

lemma invariantFlowMeasures_def (ϕ : Flow ℝ M) :
    invariantFlowMeasures ϕ = {μ | IsInvariantProbMeasure ϕ μ} := rfl

@[simp, grind =]
lemma mem_invariantFlowMeasures_iff {ϕ : Flow ℝ M} {μ : Measure M} :
    μ ∈ invariantFlowMeasures ϕ ↔ IsInvariantProbMeasure ϕ μ := Iff.rfl

/-- A probability measure $\mu$ on $M$ is $\varphi$-ergodic if $\mu$ is $\varphi$-invariant and
every $\varphi$-invariant measurable subset $B \subseteq M$ has measure $0$ or $1$. -/
@[expose] def IsErgodicProbMeasure (ϕ : Flow ℝ M) (μ : Measure M) : Prop :=
  IsInvariantProbMeasure ϕ μ ∧
    ∀ ⦃B : Set M⦄, MeasurableSet B → IsInvariant ϕ B → μ B = 0 ∨ μ B = 1

lemma isErgodicProbMeasure_def (ϕ : Flow ℝ M) (μ : Measure M) :
    IsErgodicProbMeasure ϕ μ =
      (IsInvariantProbMeasure ϕ μ ∧
        ∀ ⦃B : Set M⦄, MeasurableSet B → IsInvariant ϕ B → μ B = 0 ∨ μ B = 1) := rfl

@[simp, grind =]
lemma isErgodicProbMeasure_iff {ϕ : Flow ℝ M} {μ : Measure M} :
    IsErgodicProbMeasure ϕ μ ↔
      IsInvariantProbMeasure ϕ μ ∧
        ∀ ⦃B : Set M⦄, MeasurableSet B → IsInvariant ϕ B → μ B = 0 ∨ μ B = 1 := Iff.rfl

/-- Every $\varphi$-ergodic probability measure is $\varphi$-invariant. -/
theorem IsErgodicProbMeasure.isInvariantProbMeasure {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : IsErgodicProbMeasure ϕ μ) : IsInvariantProbMeasure ϕ μ := hμ.1

/-- Every $\varphi$-ergodic probability measure is a probability measure. -/
theorem IsErgodicProbMeasure.isProbabilityMeasure {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : IsErgodicProbMeasure ϕ μ) : IsProbabilityMeasure μ := hμ.1.1

/-- Zero-one law for $\varphi$-invariant measurable sets under a $\varphi$-ergodic measure. -/
theorem IsErgodicProbMeasure.eq_zero_or_one {ϕ : Flow ℝ M} {μ : Measure M}
    (hμ : IsErgodicProbMeasure ϕ μ) {B : Set M} (hB : MeasurableSet B) (hinv : IsInvariant ϕ B) :
    μ B = 0 ∨ μ B = 1 := hμ.2 hB hinv

/-- The set $\mathcal{M}_{\mathrm{erg},\varphi}$ of $\varphi$-ergodic probability measures on
$M$. -/
@[expose] def ergodicFlowMeasures (ϕ : Flow ℝ M) : Set (Measure M) :=
  {μ | IsErgodicProbMeasure ϕ μ}

lemma ergodicFlowMeasures_def (ϕ : Flow ℝ M) :
    ergodicFlowMeasures ϕ = {μ | IsErgodicProbMeasure ϕ μ} := rfl

@[simp, grind =]
lemma mem_ergodicFlowMeasures_iff {ϕ : Flow ℝ M} {μ : Measure M} :
    μ ∈ ergodicFlowMeasures ϕ ↔ IsErgodicProbMeasure ϕ μ := Iff.rfl

/-- Every $\varphi$-ergodic probability measure belongs to `invariantFlowMeasures`. -/
theorem ergodicFlowMeasures_subset_invariantFlowMeasures (ϕ : Flow ℝ M) :
    ergodicFlowMeasures ϕ ⊆ invariantFlowMeasures ϕ := fun _ hμ ↦ hμ.1

section Borel

variable [BorelSpace M]

/-- On a Borel space $M$, $\mu$ is a $\varphi$-invariant probability measure iff $\mu$ is a
probability measure and $\varphi_t$ preserves $\mu$ for every $t \in \mathbb{R}$. -/
theorem isInvariantProbMeasure_iff_measurePreserving {ϕ : Flow ℝ M} {μ : Measure M} :
    IsInvariantProbMeasure ϕ μ ↔
      IsProbabilityMeasure μ ∧ ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ := by
  refine ⟨fun h ↦ ⟨h.1, fun t ↦ ?_⟩, fun ⟨hprob, hmp⟩ ↦ ⟨hprob, fun t B hB ↦ ?_⟩⟩
  · have hmeas : Measurable (ϕ t) := (ϕ.continuous_toFun t).measurable
    refine ⟨hmeas, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hmeas hB]
    exact h.measure_preimage_eq t hB
  · rw [ϕ.image_eq_preimage_symm t B, ← Measure.map_apply (hmp (-t)).measurable hB,
      (hmp (-t)).map_eq]

/-- On a $T_1$ Borel space $M$, $\delta_p$ is $\varphi$-invariant iff $p \in
\mathrm{Fix}(\varphi)$. -/
@[grind =]
theorem dirac_mem_invariantFlowMeasures_iff [T1Space M] {ϕ : Flow ℝ M} {p : M} :
    Measure.dirac p ∈ invariantFlowMeasures ϕ ↔ p ∈ ϕ.stationarySet := by
  rw [mem_invariantFlowMeasures_iff, isInvariantProbMeasure_iff_measurePreserving,
    mem_stationarySet_iff, isStationaryPt_iff]
  refine ⟨fun ⟨_, hmp⟩ t ↦ ?_, fun hp ↦ ⟨inferInstance, fun t ↦ ?_⟩⟩
  · have hmap : Measure.dirac (ϕ t p) = Measure.dirac p := by
      rw [← Measure.map_dirac' (hmp t).measurable, (hmp t).map_eq]
    have heval := congrArg (fun ν : Measure M ↦ ν ({p} : Set M)) hmap
    rw [Measure.dirac_apply' (ϕ t p) (measurableSet_singleton p),
      Measure.dirac_apply' p (measurableSet_singleton p)] at heval
    by_contra hne
    simp [hne] at heval
  · have hmeas : Measurable (ϕ t) := (ϕ.continuous_toFun t).measurable
    exact ⟨hmeas, by rw [Measure.map_dirac' hmeas, hp t]⟩

/-- On a $T_1$ Borel space $M$, $\delta_p$ is $\varphi$-ergodic iff $p \in
\mathrm{Fix}(\varphi)$. -/
@[grind =]
theorem dirac_mem_ergodicFlowMeasures_iff [T1Space M] {ϕ : Flow ℝ M} {p : M} :
    Measure.dirac p ∈ ergodicFlowMeasures ϕ ↔ p ∈ ϕ.stationarySet := by
  refine ⟨fun h ↦ dirac_mem_invariantFlowMeasures_iff.mp h.1, fun hp ↦ ?_⟩
  refine ⟨dirac_mem_invariantFlowMeasures_iff.mpr hp, fun B hB _ ↦ ?_⟩
  rw [Measure.dirac_apply' p hB]
  by_cases hpB : p ∈ B <;> simp [hpB]

end Borel

/-! ### 3. Topological chaos and statistical triviality -/

/-- A continuous flow $\varphi$ on $M$ is **topologically chaotic but statistically trivial** if
$\varphi$ admits a dense orbit and possesses a single stationary point $p$ whose Dirac mass
$\delta_p$ is the unique $\varphi$-ergodic probability measure. -/
@[expose] def IsTopChaoticStatTrivial (ϕ : Flow ℝ M) : Prop :=
  (∃ x : M, Dense (ϕ.orbit x)) ∧
    ∃ p : M, ϕ.stationarySet = {p} ∧ ergodicFlowMeasures ϕ = {Measure.dirac p}

lemma isTopChaoticStatTrivial_def (ϕ : Flow ℝ M) :
    IsTopChaoticStatTrivial ϕ =
      ((∃ x : M, Dense (ϕ.orbit x)) ∧
        ∃ p : M, ϕ.stationarySet = {p} ∧ ergodicFlowMeasures ϕ = {Measure.dirac p}) := rfl

@[simp, grind =]
lemma isTopChaoticStatTrivial_iff {ϕ : Flow ℝ M} :
    IsTopChaoticStatTrivial ϕ ↔
      (∃ x : M, Dense (ϕ.orbit x)) ∧
        ∃ p : M, ϕ.stationarySet = {p} ∧ ergodicFlowMeasures ϕ = {Measure.dirac p} := Iff.rfl

/-- Every topologically chaotic and statistically trivial flow admits a dense orbit. -/
theorem IsTopChaoticStatTrivial.exists_dense_orbit {ϕ : Flow ℝ M}
    (h : IsTopChaoticStatTrivial ϕ) : ∃ x : M, Dense (ϕ.orbit x) := h.1

/-- Every topologically chaotic and statistically trivial flow has a unique stationary point. -/
theorem IsTopChaoticStatTrivial.exists_unique_stationaryPt {ϕ : Flow ℝ M}
    (h : IsTopChaoticStatTrivial ϕ) : ∃! p : M, ϕ.IsStationaryPt p := by
  rcases h.2 with ⟨p, hp, _⟩
  refine ⟨p, ?_, fun q hq ↦ ?_⟩
  · dsimp only
    rw [← mem_stationarySet_iff, hp]
    exact mem_singleton p
  · have hq' : q ∈ ϕ.stationarySet := hq
    rwa [hp, mem_singleton_iff] at hq'

end Measures

section MeasureWitnesses

/-- The stationary set of `Flow.expScalingFlow` on $\mathbb{R}$ is the singleton $\{0\}$. -/
theorem stationarySet_expScalingFlow : expScalingFlow.stationarySet = {(0 : ℝ)} := by
  ext x
  simp only [mem_stationarySet_iff, isStationaryPt_iff, expScalingFlow_apply, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ fun t ↦ mul_zero (Real.exp t)⟩
  have hexp : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hsub : (Real.exp 1 - 1) * x = 0 := by linarith [h 1]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hexp)

private lemma measure_Ioi_zero_eq_zero_of_invariant {μ : Measure ℝ}
    (hμ : IsInvariantProbMeasure expScalingFlow μ) : μ (Ioi (0 : ℝ)) = 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  let A : ℕ → Set ℝ := fun n ↦ Ioc (Real.exp n) (Real.exp ((n : ℝ) + 1))
  have hA_pre : ∀ k : ℤ, expScalingFlow (-k : ℝ) ⁻¹' Ioc 1 (Real.exp 1) =
      Ioc (Real.exp k) (Real.exp ((k : ℝ) + 1)) := by
    intro k
    ext y
    simp only [mem_preimage, expScalingFlow_apply, mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · have hlt := mul_lt_mul_of_pos_left h1 (Real.exp_pos (k : ℝ))
      rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hlt
    · have hle := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (k : ℝ)).le
      rwa [← Real.exp_add (k : ℝ) 1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul] at hle
    · have hlt := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-(k : ℝ)))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hlt
    · have hle := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(k : ℝ))).le
      rwa [← Real.exp_add, ← add_assoc, neg_add_cancel, zero_add] at hle
  have hconst : ∀ k : ℤ, μ (Ioc (Real.exp k) (Real.exp ((k : ℝ) + 1))) = μ (Ioc 1 (Real.exp 1)) :=
    fun k ↦ by rw [← hA_pre k, hμ.measure_preimage_eq (-(k : ℝ)) measurableSet_Ioc]
  have hIoc_zero : μ (Ioc 1 (Real.exp 1)) = 0 := by
    have hdisj : Pairwise (Disjoint on A) := by
      intro m n hmn
      wlog hlt : m < n generalizing m n
      · exact (this hmn.symm (Nat.lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact not_lt_of_ge (hx1.2.trans (Real.exp_le_exp.mpr hmn1)) hx2.1
    have htsum : (∑' n : ℕ, μ (A n)) ≤ 1 := by
      rw [← measure_iUnion hdisj (fun _ ↦ measurableSet_Ioc)]
      exact prob_le_one
    by_contra hne
    have htop : (∑' n : ℕ, μ (A n)) = ⊤ := by
      have hAn : ∀ n : ℕ, μ (A n) = μ (Ioc 1 (Real.exp 1)) := fun n ↦ by simpa [A] using hconst n
      simp_rw [hAn]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    exact ENNReal.one_ne_top (top_unique (htop ▸ htsum))
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ k : ℤ, Ioc (Real.exp k) (Real.exp ((k : ℝ) + 1)) := by
    intro y hy
    by_cases heq : (⌊Real.log y⌋ : ℝ) = Real.log y
    · refine mem_iUnion.mpr ⟨⌊Real.log y⌋ - 1, ?_, ?_⟩
      · exact (Real.exp_lt_exp.mpr (by push_cast; linarith)).trans_eq (Real.exp_log hy)
      · exact (Real.exp_log hy).symm.trans_le (Real.exp_le_exp.mpr (by push_cast; linarith))
    · refine mem_iUnion.mpr ⟨⌊Real.log y⌋, ?_, ?_⟩
      · exact (Real.exp_lt_exp.mpr (lt_of_le_of_ne (Int.floor_le _) heq)).trans_eq (Real.exp_log hy)
      · exact (Real.exp_log hy).symm.trans_le
          (Real.exp_le_exp.mpr (Int.lt_floor_add_one (Real.log y)).le)
  exact measure_mono_null hcover (measure_iUnion_null fun k ↦ (hconst k).trans hIoc_zero)

/-- On $\mathbb{R}$, the unique probability measure invariant under `Flow.expScalingFlow` is the
Dirac mass at $0$. -/
theorem invariantFlowMeasures_expScalingFlow :
    invariantFlowMeasures expScalingFlow = {Measure.dirac 0} := by
  ext μ
  simp only [mem_invariantFlowMeasures_iff, mem_singleton_iff]
  refine ⟨fun hμ ↦ ?_, fun h ↦ ?_⟩
  · have : IsProbabilityMeasure μ := hμ.1
    have hpos : μ (Ioi (0 : ℝ)) = 0 := measure_Ioi_zero_eq_zero_of_invariant hμ
    have hneg : μ (Iio (0 : ℝ)) = 0 := by
      let ν : Measure ℝ := Measure.map Neg.neg μ
      have hν_prob : IsProbabilityMeasure ν :=
        ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have hν : IsInvariantProbMeasure expScalingFlow ν := by
        rw [isInvariantProbMeasure_iff_measurePreserving] at hμ ⊢
        refine ⟨hν_prob, fun t ↦ ?_⟩
        have hmeas : Measurable (expScalingFlow t) := (expScalingFlow.continuous_toFun t).measurable
        refine ⟨hmeas, ?_⟩
        have hcomm : expScalingFlow t ∘ Neg.neg = Neg.neg ∘ expScalingFlow t := by
          ext x; simp [expScalingFlow_apply]
        rw [Measure.map_map hmeas measurable_neg, hcomm, ← Measure.map_map measurable_neg hmeas,
          (hμ.2 t).map_eq]
      have hνpos : ν (Ioi (0 : ℝ)) = 0 := measure_Ioi_zero_eq_zero_of_invariant hν
      rw [Measure.map_apply measurable_neg measurableSet_Ioi] at hνpos
      convert hνpos using 2
      ext x; simp
    have hcompl_zero : μ ({(0 : ℝ)} : Set ℝ)ᶜ = 0 := by
      have hcompl : ({(0 : ℝ)} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 := by
        ext x
        simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]
      rw [hcompl]
      exact measure_union_null hneg hpos
    have hzero_one : μ {(0 : ℝ)} = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_singleton (0 : ℝ))).mp hcompl_zero
    exact Measure.ext fun B hB ↦ by
      have hdiff_zero : μ (B \ {(0 : ℝ)}) = 0 :=
        measure_mono_null (sdiff_subset_compl B {(0 : ℝ)}) hcompl_zero
      have hB_eq : μ B = μ (B ∩ {(0 : ℝ)}) := by
        rw [← measure_inter_add_sdiff B (measurableSet_singleton (0 : ℝ)), hdiff_zero, add_zero]
      rw [hB_eq, Measure.dirac_apply' 0 hB]
      by_cases h0 : (0 : ℝ) ∈ B
      · simp [h0, hzero_one]
      · have hinter : B ∩ {(0 : ℝ)} = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ h0 (mem_singleton_iff.mp hx.2 ▸ hx.1)
        simp [h0, hinter]
  · rw [h, ← mem_invariantFlowMeasures_iff, dirac_mem_invariantFlowMeasures_iff,
      stationarySet_expScalingFlow]
    exact mem_singleton 0

/-- On $\mathbb{R}$, the unique ergodic probability measure of `Flow.expScalingFlow` is
$\delta_0$. -/
theorem ergodicFlowMeasures_expScalingFlow :
    ergodicFlowMeasures expScalingFlow = {Measure.dirac 0} := by
  refine Subset.antisymm (invariantFlowMeasures_expScalingFlow ▸
    ergodicFlowMeasures_subset_invariantFlowMeasures expScalingFlow) ?_
  rw [singleton_subset_iff, dirac_mem_ergodicFlowMeasures_iff, stationarySet_expScalingFlow]
  exact mem_singleton 0

/-- Despite having unique stationary point $0$ and unique ergodic measure $\delta_0$,
`Flow.expScalingFlow` on $\mathbb{R}$ fails `IsTopChaoticStatTrivial` because no orbit is
dense. -/
theorem not_isTopChaoticStatTrivial_expScalingFlow :
    ¬ IsTopChaoticStatTrivial expScalingFlow := by
  rintro ⟨⟨x, hdense⟩, _⟩
  rcases le_or_gt x 0 with hx | hx
  · have hsub : expScalingFlow.orbit x ⊆ Iic 0 := by
      rintro _ ⟨t, rfl⟩; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hx
    have hmem : (1 : ℝ) ∈ closure (Iic (0 : ℝ)) := closure_mono hsub (hdense 1)
    rw [isClosed_Iic.closure_eq, mem_Iic] at hmem; linarith
  · have hsub : expScalingFlow.orbit x ⊆ Ici 0 := by
      rintro _ ⟨t, rfl⟩; exact mul_nonneg (Real.exp_pos t).le hx.le
    have hmem : (-1 : ℝ) ∈ closure (Ici (0 : ℝ)) := closure_mono hsub (hdense (-1))
    rw [isClosed_Ici.closure_eq, mem_Ici] at hmem; linarith

/-- The rotation flow `Flow.unitAddCircleRotFlow` on `UnitAddCircle` has empty stationary set. -/
theorem stationarySet_unitAddCircleRotFlow : unitAddCircleRotFlow.stationarySet = ∅ := by
  ext y
  simp only [mem_stationarySet_iff, isStationaryPt_iff, unitAddCircleRotFlow_apply,
    mem_empty_iff_false, iff_false]
  intro h
  have hzero : ((2⁻¹ : ℝ) : UnitAddCircle) = 0 := by simpa using h 2⁻¹
  have hhalf_zero : (2⁻¹ : ℝ) = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (2⁻¹ : ℝ) ∈ Ico 0 1)).mp hzero
  norm_num at hhalf_zero

/-- Although every orbit of `Flow.unitAddCircleRotFlow` is dense, it fails
`IsTopChaoticStatTrivial` because it has no stationary point. -/
theorem not_isTopChaoticStatTrivial_unitAddCircleRotFlow :
    ¬ IsTopChaoticStatTrivial unitAddCircleRotFlow := by
  rintro ⟨_, p, hp, _⟩
  rw [stationarySet_unitAddCircleRotFlow] at hp
  exact singleton_ne_empty p hp.symm

end MeasureWitnesses

/-! ### 4. Complete $C^r$ vector fields and canonical $C^r$ section topology -/

section GlobalVectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]

/-- The global continuous $\mathbb{R}$-flow induced by a $C^r$ ($1 \le r$) vector field $X$ on a
compact boundaryless manifold $M$. -/
@[expose] def toFlow (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) :
    Flow ℝ M :=
  TauCeti.globalFlow X (X.contMDiff.of_le (by exact_mod_cast hr))
    (TauCeti.isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by exact_mod_cast hr)))

lemma toFlow_def (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) :
    toFlow X hr =
      TauCeti.globalFlow X (X.contMDiff.of_le (by exact_mod_cast hr))
        (TauCeti.isCompleteVectorField_of_compactSpace
          (X.contMDiff.of_le (by exact_mod_cast hr))) := rfl

/-- Evaluation of `toFlow` agrees with `maximalIntegralCurve`. -/
theorem toFlow_apply (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (t : ℝ) (x : M) : toFlow X hr t x = maximalIntegralCurve X x t :=
  TauCeti.globalFlow_apply _ _ t x

/-- Every trajectory of `toFlow` is an integral curve of $X$. -/
theorem isMIntegralCurve_toFlow (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hr : 1 ≤ r) (x : M) : IsMIntegralCurve (fun t ↦ toFlow X hr t x) X :=
  TauCeti.isMIntegralCurve_globalFlow _ _ x

/-- Uniqueness of trajectories: any global integral curve $\gamma$ of $X$ coincides with
$t \mapsto (\mathrm{toFlow}\;X\;hr)_t(\gamma(0))$. -/
theorem toFlow_eq_of_isMIntegralCurve (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hr : 1 ≤ r) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    toFlow X hr t (γ 0) = γ t :=
  TauCeti.globalFlow_eq_of_isMIntegralCurve _ _ hγ t

/-- The global flow `toFlow X hr` of a $C^r$ ($1 \le r$) vector field $X$ on a $C^r$ manifold is a
$C^r$ flow. -/
theorem isCrFlow_toFlow [IsManifold I r M] (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hr : 1 ≤ r) : IsCrFlow I r (toFlow X hr) := by
  rw [isCrFlow_iff_contMDiff_uncurry]
  exact TauCeti.contMDiff_globalFlow_uncurry
    (TauCeti.isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by exact_mod_cast hr)))
    hr X.contMDiff

/-- A point $x \in M$ is stationary for `toFlow X hr` if and only if $X(x) = 0$. -/
@[grind =]
theorem isStationaryPt_toFlow_iff (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hr : 1 ≤ r) {x : M} : (toFlow X hr).IsStationaryPt x ↔ X x = 0 :=
  TauCeti.forall_globalFlow_eq_self_iff _ _ x

/-- The stationary set of `toFlow X hr` coincides with $\{x \in M \mid X(x) = 0\}$. -/
@[simp, grind =]
theorem stationarySet_toFlow (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) :
    (toFlow X hr).stationarySet = {x : M | X x = 0} := by
  ext x
  exact isStationaryPt_toFlow_iff X hr

/-- The subset $\mathcal{T}^r(M)$ of $C^r$ vector fields on $M$ whose induced global flows are
topologically chaotic and statistically trivial. -/
@[expose] def chaoticStatTrivialSet [MeasurableSpace M] (hr : 1 ≤ r) :
    Set Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  {X | IsTopChaoticStatTrivial (toFlow X hr)}

lemma chaoticStatTrivialSet_def [MeasurableSpace M] (hr : 1 ≤ r) :
    chaoticStatTrivialSet (I := I) (M := M) hr =
      {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ |
        IsTopChaoticStatTrivial (toFlow X hr)} := rfl

@[simp, grind =]
lemma mem_chaoticStatTrivialSet_iff [MeasurableSpace M] {hr : 1 ≤ r}
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} :
    X ∈ chaoticStatTrivialSet hr ↔ IsTopChaoticStatTrivial (toFlow X hr) := Iff.rfl

end GlobalVectorFieldFlow

section CanonicalTopology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]

/-- The canonical parameter-free compact derivative $C^n$ topology on `Cₛ^n⟮I; F, V⟯`, defined via
the atlas-canonical trivializations `x ↦ trivializationAt F V x` over their open base sets. -/
@[expose, instance_reducible]
def canonicalTopology : TopologicalSpace Cₛ^n⟮I; F, V⟯ :=
  frameTopology (I := I) (n := n)
    (fun x : M ↦ trivializationAt F V x)
    (fun x : M ↦ ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩)
    (fun _ ↦ Subset.rfl)

lemma canonicalTopology_def :
    canonicalTopology (I := I) (F := F) (V := V) (n := n) =
      frameTopology (I := I) (n := n)
        (fun x : M ↦ trivializationAt F V x)
        (fun x : M ↦ ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩)
        (fun _ ↦ Subset.rfl) := rfl

/-- Over a locally compact model space $E$, `canonicalTopology` coincides with
`ContMDiffSection.frameTopology` for any smooth frame system whose open domains cover $M$. -/
theorem canonicalTopology_eq_frameTopology_of_cover [LocallyCompactSpace E]
    {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ U i) :
    canonicalTopology (I := I) (F := F) (V := V) (n := n) =
      frameTopology (I := I) (n := n) e U hU :=
  frameTopology_eq_of_covers
    (fun x : M ↦ trivializationAt F V x)
    (fun x : M ↦ ⟨(trivializationAt F V x).baseSet, (trivializationAt F V x).open_baseSet⟩)
    (fun _ ↦ Subset.rfl)
    (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) e U hU hcover

/-- Addition and negation are continuous under `canonicalTopology`. -/
theorem isTopologicalAddGroup_canonicalTopology :
    let _ := canonicalTopology (I := I) (F := F) (V := V) (n := n)
    IsTopologicalAddGroup Cₛ^n⟮I; F, V⟯ :=
  isTopologicalAddGroup_frameTopology _ _ _

/-- Scalar multiplication by `𝕜` is continuous under `canonicalTopology`. -/
theorem continuousSMul_canonicalTopology :
    let _ := canonicalTopology (I := I) (F := F) (V := V) (n := n)
    ContinuousSMul 𝕜 Cₛ^n⟮I; F, V⟯ :=
  continuousSMul_frameTopology _ _ _

/-- The canonical $C^n$ section topology on `Cₛ^n⟮I; F, V⟯` is Hausdorff ($T_2$). -/
theorem t2Space_canonicalTopology :
    let _ := canonicalTopology (I := I) (F := F) (V := V) (n := n)
    T2Space Cₛ^n⟮I; F, V⟯ :=
  t2Space_frameTopology _ _ _ (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩)

/-- Pointwise evaluation `s ↦ s x` is continuous under `canonicalTopology`. -/
theorem continuous_eval_const_canonicalTopology (x : M) :
    let _ := canonicalTopology (I := I) (F := F) (V := V) (n := n)
    Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦ s x) :=
  continuous_eval_const _ _ _ (fun y ↦ ⟨y, mem_baseSet_trivializationAt F V y⟩) x

end CanonicalTopology

section RealCanonicalTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]

/-- Over $\mathbb{R}$, `canonicalTopology` makes `Cₛ^n⟮I; F, V⟯` locally convex. -/
theorem locallyConvexSpace_canonicalTopology :
    let _ := canonicalTopology (I := I) (F := F) (V := V) (n := n)
    LocallyConvexSpace ℝ Cₛ^n⟮I; F, V⟯ :=
  locallyConvexSpace_frameTopology _ _ _

end RealCanonicalTopology

/-! ### 5. Open metric thickenings, empirical occupation averages, and attracting centers -/

section OpenThickening

variable {M : Type*} [PseudoMetricSpace M]

/-- The open $\delta$-thickening
$B(C, \delta) = \{y \in M \mid \exists x \in C,\; d(x, y) < \delta\}$ of $C \subseteq M$. -/
@[expose] def openThickening (C : Set M) (δ : ℝ) : Set M := {y : M | ∃ x ∈ C, dist x y < δ}

lemma openThickening_def (C : Set M) (δ : ℝ) :
    openThickening C δ = {y : M | ∃ x ∈ C, dist x y < δ} := rfl

@[simp, grind =]
lemma mem_openThickening_iff {C : Set M} {δ : ℝ} {y : M} :
    y ∈ openThickening C δ ↔ ∃ x ∈ C, dist x y < δ := Iff.rfl

/-- `openThickening C δ` equals $\bigcup_{x \in C} B(x, \delta)$. -/
theorem openThickening_eq_biUnion_ball (C : Set M) (δ : ℝ) :
    openThickening C δ = ⋃ x ∈ C, Metric.ball x δ := by
  ext y; simp [mem_openThickening_iff, Metric.mem_ball, dist_comm]

/-- `openThickening C δ` agrees with `Metric.thickening δ C`. -/
theorem openThickening_eq_thickening (C : Set M) (δ : ℝ) :
    openThickening C δ = Metric.thickening δ C := by
  ext y; simp [mem_openThickening_iff, Metric.mem_thickening_iff, dist_comm]

/-- For every $C \subseteq M$ and $\delta \in \mathbb{R}$, `openThickening C δ` is open. -/
theorem isOpen_openThickening (C : Set M) (δ : ℝ) : IsOpen (openThickening C δ) := by
  rw [openThickening_eq_biUnion_ball]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- Every $C \subseteq M$ is contained in `openThickening C δ` whenever $0 < \delta$. -/
theorem subset_openThickening {C : Set M} {δ : ℝ} (hδ : 0 < δ) : C ⊆ openThickening C δ :=
  fun x hx ↦ ⟨x, hx, by simpa using hδ⟩

/-- Joint monotonicity of `openThickening` in both $C$ and $\delta$. -/
theorem openThickening_mono {C₁ C₂ : Set M} {δ₁ δ₂ : ℝ} (hC : C₁ ⊆ C₂) (hδ : δ₁ ≤ δ₂) :
    openThickening C₁ δ₁ ⊆ openThickening C₂ δ₂ :=
  fun _ ⟨x, hx, hdist⟩ ↦ ⟨x, hC hx, lt_of_lt_of_le hdist hδ⟩

@[simp, grind =]
theorem openThickening_empty (δ : ℝ) : openThickening (∅ : Set M) δ = ∅ := by
  ext y; simp

/-- For nonpositive radius $\delta \le 0$, `openThickening C δ` is empty. -/
theorem openThickening_of_nonpos (C : Set M) {δ : ℝ} (hδ : δ ≤ 0) : openThickening C δ = ∅ := by
  rw [openThickening_eq_thickening]
  exact Metric.thickening_of_nonpos hδ C

@[simp, grind =]
theorem openThickening_singleton (p : M) (δ : ℝ) :
    openThickening ({p} : Set M) δ = Metric.ball p δ := by
  rw [openThickening_eq_biUnion_ball, biUnion_singleton]

/-- For $\delta > 0$, the open $\delta$-thickening of `Set.univ` is `Set.univ`. -/
theorem openThickening_univ_of_pos {δ : ℝ} (hδ : 0 < δ) :
    openThickening (Set.univ : Set M) δ = Set.univ :=
  Subset.antisymm (subset_univ _) (subset_openThickening hδ)

/-- The closure $\overline{C}$ equals $\bigcap_{\delta > 0} B(C, \delta)$. -/
theorem closure_eq_iInter_openThickening (C : Set M) :
    closure C = ⋂ (δ : ℝ) (_ : 0 < δ), openThickening C δ := by
  simp_rw [openThickening_eq_thickening]
  exact Metric.closure_eq_iInter_thickening C

end OpenThickening

section AttractingCenter

variable {M : Type*} [PseudoMetricSpace M]

/-- The empirical occupation time average
$\frac{1}{t} \int_0^t \mathbf{1}_{B(C, \delta)}(\varphi_s(x))\,\mathrm{d}s$ spent by the trajectory
of $x$ in $B(C, \delta)$ over $[0, t]$. -/
@[expose] def empiricalThickeningAvg (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x)

lemma empiricalThickeningAvg_def (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) (t : ℝ) :
    empiricalThickeningAvg ϕ C δ x t =
      t⁻¹ * ∫ s in (0 : ℝ)..t, (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x) := rfl

@[simp, grind =]
lemma empiricalThickeningAvg_zero (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) :
    empiricalThickeningAvg ϕ C δ x 0 = 0 := by
  rw [empiricalThickeningAvg_def]; simp

@[simp, grind =]
lemma empiricalThickeningAvg_empty (ϕ : Flow ℝ M) (δ : ℝ) (x : M) (t : ℝ) :
    empiricalThickeningAvg ϕ ∅ δ x t = 0 := by
  rw [empiricalThickeningAvg_def]; simp

/-- Interval integrability of $s \mapsto \mathbf{1}_{B(C, \delta)}(\varphi_s(x))$ on $[a, b]$. -/
theorem intervalIntegrable_indicator_openThickening (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M)
    (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x)) volume a b := by
  have hopen : IsOpen ((fun s : ℝ ↦ ϕ s x) ⁻¹' openThickening C δ) :=
    (isOpen_openThickening C δ).preimage (ϕ.continuous continuous_id continuous_const)
  have heq : (fun s : ℝ ↦ (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x)) =
      ((fun s : ℝ ↦ ϕ s x) ⁻¹' openThickening C δ).indicator (1 : ℝ → ℝ) := by
    ext s; by_cases hs : ϕ s x ∈ openThickening C δ <;> simp [hs]
  rw [heq, intervalIntegrable_iff]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hopen.measurableSet

/-- For $0 \le t$, `empiricalThickeningAvg` is nonnegative. -/
theorem empiricalThickeningAvg_nonneg (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ empiricalThickeningAvg ϕ C δ x t :=
  mul_nonneg (inv_nonneg.mpr ht)
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- For $0 \le t$, `empiricalThickeningAvg` is at most $1$. -/
theorem empiricalThickeningAvg_le_one (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) {t : ℝ}
    (ht : 0 ≤ t) : empiricalThickeningAvg ϕ C δ x t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [empiricalThickeningAvg_def]
    have hint : ∫ s in (0 : ℝ)..t,
        (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x) ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht
        (intervalIntegrable_indicator_openThickening ϕ C δ x 0 t) intervalIntegrable_const
        (fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    calc t⁻¹ * ∫ s in (0 : ℝ)..t, (openThickening C δ).indicator (1 : M → ℝ) (ϕ s x)
        ≤ t⁻¹ * ∫ _ in (0 : ℝ)..t, (1 : ℝ) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr ht)
      _ = 1 := by simp [inv_mul_cancel₀ hpos.ne']

/-- Monotonicity of `empiricalThickeningAvg` in $\delta$ for $0 \le t$. -/
theorem empiricalThickeningAvg_mono_delta (ϕ : Flow ℝ M) (C : Set M) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (x : M) {t : ℝ} (ht : 0 ≤ t) :
    empiricalThickeningAvg ϕ C δ₁ x t ≤ empiricalThickeningAvg ϕ C δ₂ x t :=
  mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on ht
      (intervalIntegrable_indicator_openThickening ϕ C δ₁ x 0 t)
      (intervalIntegrable_indicator_openThickening ϕ C δ₂ x 0 t) fun _ _ ↦
        indicator_le_indicator_of_subset (openThickening_mono Subset.rfl hδ)
          (fun _ ↦ zero_le_one) _)
    (inv_nonneg.mpr ht)

/-- Monotonicity of `empiricalThickeningAvg` in $C$ for $0 \le t$. -/
theorem empiricalThickeningAvg_mono_set (ϕ : Flow ℝ M) {C₁ C₂ : Set M} (hC : C₁ ⊆ C₂) (δ : ℝ)
    (x : M) {t : ℝ} (ht : 0 ≤ t) :
    empiricalThickeningAvg ϕ C₁ δ x t ≤ empiricalThickeningAvg ϕ C₂ δ x t :=
  mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on ht
      (intervalIntegrable_indicator_openThickening ϕ C₁ δ x 0 t)
      (intervalIntegrable_indicator_openThickening ϕ C₂ δ x 0 t) fun _ _ ↦
        indicator_le_indicator_of_subset (openThickening_mono hC le_rfl)
          (fun _ ↦ zero_le_one) _)
    (inv_nonneg.mpr ht)

/-- `empiricalThickeningAvg` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_empiricalThickeningAvg (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) :
    IsBoundedUnder (· ≤ ·) atTop (empiricalThickeningAvg ϕ C δ x) :=
  ⟨1, eventually_atTop.mpr ⟨0, fun _ ht ↦ empiricalThickeningAvg_le_one ϕ C δ x ht⟩⟩

/-- `empiricalThickeningAvg` is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_empiricalThickeningAvg (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) :
    IsBoundedUnder (· ≥ ·) atTop (empiricalThickeningAvg ϕ C δ x) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun _ ht ↦ empiricalThickeningAvg_nonneg ϕ C δ x ht⟩⟩

/-- `empiricalThickeningAvg` is cobounded under `(· ≤ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_le_empiricalThickeningAvg (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) :
    IsCoboundedUnder (· ≤ ·) atTop (empiricalThickeningAvg ϕ C δ x) :=
  (isBoundedUnder_ge_empiricalThickeningAvg ϕ C δ x).isCobounded_le

/-- `empiricalThickeningAvg` is cobounded under `(· ≥ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_empiricalThickeningAvg (ϕ : Flow ℝ M) (C : Set M) (δ : ℝ) (x : M) :
    IsCoboundedUnder (· ≥ ·) atTop (empiricalThickeningAvg ϕ C δ x) :=
  (isBoundedUnder_le_empiricalThickeningAvg ϕ C δ x).isCobounded_ge

/-- A subset $C \subseteq M$ is an **attracting center** for $\varphi$ if
$\lim_{\delta \to 0^+} \liminf_{t \to +\infty} \frac{1}{t} \int_0^t
\mathbf{1}_{B(C, \delta)}(\varphi_s(x))\,\mathrm{d}s = 1$ for every $x \in M$. -/
@[expose] def IsAttractingCenter (ϕ : Flow ℝ M) (C : Set M) : Prop :=
  ∀ x : M, Tendsto (fun δ : ℝ ↦ liminf (empiricalThickeningAvg ϕ C δ x) atTop) (𝓝[>] 0) (𝓝 1)

lemma isAttractingCenter_def (ϕ : Flow ℝ M) (C : Set M) :
    IsAttractingCenter ϕ C =
      ∀ x : M,
        Tendsto (fun δ : ℝ ↦ liminf (empiricalThickeningAvg ϕ C δ x) atTop) (𝓝[>] 0) (𝓝 1) := rfl

@[simp, grind =]
lemma isAttractingCenter_iff {ϕ : Flow ℝ M} {C : Set M} :
    IsAttractingCenter ϕ C ↔
      ∀ x : M,
        Tendsto (fun δ : ℝ ↦ liminf (empiricalThickeningAvg ϕ C δ x) atTop) (𝓝[>] 0) (𝓝 1) :=
  Iff.rfl

/-- $C \subseteq M$ is an attracting center for $\varphi$ iff for every $x \in M$ and every fixed
radius $\delta > 0$, `empiricalThickeningAvg ϕ C δ x t` converges to $1$ as $t \to +\infty$. -/
theorem isAttractingCenter_iff_forall_pos_tendsto {ϕ : Flow ℝ M} {C : Set M} :
    IsAttractingCenter ϕ C ↔
      ∀ (x : M) {δ : ℝ}, 0 < δ → Tendsto (empiricalThickeningAvg ϕ C δ x) atTop (𝓝 1) := by
  refine ⟨fun h x δ hδ ↦ ?_, fun h x ↦ ?_⟩
  · have hsup : limsup (empiricalThickeningAvg ϕ C δ x) atTop ≤ 1 :=
      limsup_le_of_le (isCoboundedUnder_le_empiricalThickeningAvg ϕ C δ x)
        (eventually_atTop.mpr ⟨0, fun _ ht ↦ empiricalThickeningAvg_le_one ϕ C δ x ht⟩)
    have hinf : 1 ≤ liminf (empiricalThickeningAvg ϕ C δ x) atTop := by
      refine le_of_tendsto (h x) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
      exact liminf_le_liminf
        (eventually_atTop.mpr ⟨0, fun t ht ↦ empiricalThickeningAvg_mono_delta ϕ C hδ'.2.le x ht⟩)
        (isBoundedUnder_ge_empiricalThickeningAvg ϕ C δ' x)
        (isCoboundedUnder_ge_empiricalThickeningAvg ϕ C δ x)
    exact tendsto_of_le_liminf_of_limsup_le hinf hsup
      (isBoundedUnder_le_empiricalThickeningAvg ϕ C δ x)
      (isBoundedUnder_ge_empiricalThickeningAvg ϕ C δ x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((h x hδ).liminf_eq).symm

/-- Any superset of an attracting center is an attracting center. -/
theorem IsAttractingCenter.mono {ϕ : Flow ℝ M} {C₁ C₂ : Set M}
    (hC₁ : IsAttractingCenter ϕ C₁) (hsub : C₁ ⊆ C₂) : IsAttractingCenter ϕ C₂ := by
  rw [isAttractingCenter_iff_forall_pos_tendsto] at hC₁ ⊢
  intro x δ hδ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hC₁ x hδ) tendsto_const_nhds
    (eventually_atTop.mpr ⟨0, fun _ ht ↦ empiricalThickeningAvg_mono_set ϕ hsub δ x ht⟩)
    (eventually_atTop.mpr ⟨0, fun _ ht ↦ empiricalThickeningAvg_le_one ϕ C₂ δ x ht⟩)

/-- On any nonempty pseudometric space $M$, $\emptyset$ is not an attracting center. -/
theorem not_isAttractingCenter_empty [Nonempty M] (ϕ : Flow ℝ M) : ¬ IsAttractingCenter ϕ ∅ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have htend : Tendsto (fun t ↦ empiricalThickeningAvg ϕ ∅ 1 x t) atTop (𝓝 1) :=
    (isAttractingCenter_iff_forall_pos_tendsto.mp h) x zero_lt_one
  simp only [empiricalThickeningAvg_empty] at htend
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)

/-- On any pseudometric space $M$, `Set.univ` is an attracting center for every flow $\varphi$. -/
theorem isAttractingCenter_univ (ϕ : Flow ℝ M) : IsAttractingCenter ϕ Set.univ := by
  rw [isAttractingCenter_iff_forall_pos_tendsto]
  intro x δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [empiricalThickeningAvg_def, openThickening_univ_of_pos hδ]
  simp [inv_mul_cancel₀ ht.ne']

/-- Literal minimal attracting-center predicate requiring $C$ to be a compact $\varphi$-invariant
attracting center with no proper compact $\varphi$-invariant subset $C' \subsetneq C$ (omitting the
attracting-center requirement on $C'$). -/
@[expose] def IsLiteralMinimalAttractingCenter (ϕ : Flow ℝ M) (C : Set M) : Prop :=
  IsAttractingCenter ϕ C ∧ IsCompact C ∧ (∀ t : ℝ, ϕ t '' C = C) ∧
    ¬ ∃ C' : Set M, C' ⊂ C ∧ IsCompact C' ∧ ∀ t : ℝ, ϕ t '' C' = C'

lemma isLiteralMinimalAttractingCenter_def (ϕ : Flow ℝ M) (C : Set M) :
    IsLiteralMinimalAttractingCenter ϕ C =
      (IsAttractingCenter ϕ C ∧ IsCompact C ∧ (∀ t : ℝ, ϕ t '' C = C) ∧
        ¬ ∃ C' : Set M, C' ⊂ C ∧ IsCompact C' ∧ ∀ t : ℝ, ϕ t '' C' = C') := rfl

@[simp, grind =]
lemma isLiteralMinimalAttractingCenter_iff {ϕ : Flow ℝ M} {C : Set M} :
    IsLiteralMinimalAttractingCenter ϕ C ↔
      IsAttractingCenter ϕ C ∧ IsCompact C ∧ (∀ t : ℝ, ϕ t '' C = C) ∧
        ¬ ∃ C' : Set M, C' ⊂ C ∧ IsCompact C' ∧ ∀ t : ℝ, ϕ t '' C' = C' := Iff.rfl

/-- Minimal attracting-center predicate: $C \subseteq M$ is a compact $\varphi$-invariant attracting
center with no proper subset $C' \subsetneq C$ that is also a compact $\varphi$-invariant attracting
center. -/
@[expose] def IsMinimalAttractingCenter (ϕ : Flow ℝ M) (C : Set M) : Prop :=
  IsAttractingCenter ϕ C ∧ IsCompact C ∧ (∀ t : ℝ, ϕ t '' C = C) ∧
    ¬ ∃ C' : Set M, C' ⊂ C ∧ IsAttractingCenter ϕ C' ∧ IsCompact C' ∧ ∀ t : ℝ, ϕ t '' C' = C'

lemma isMinimalAttractingCenter_def (ϕ : Flow ℝ M) (C : Set M) :
    IsMinimalAttractingCenter ϕ C =
      (IsAttractingCenter ϕ C ∧ IsCompact C ∧ (∀ t : ℝ, ϕ t '' C = C) ∧
        ¬ ∃ C' : Set M, C' ⊂ C ∧ IsAttractingCenter ϕ C' ∧
          IsCompact C' ∧ ∀ t : ℝ, ϕ t '' C' = C') := rfl

@[simp, grind =]
lemma isMinimalAttractingCenter_iff {ϕ : Flow ℝ M} {C : Set M} :
    IsMinimalAttractingCenter ϕ C ↔
      IsAttractingCenter ϕ C ∧ IsCompact C ∧ (∀ t : ℝ, ϕ t '' C = C) ∧
        ¬ ∃ C' : Set M, C' ⊂ C ∧ IsAttractingCenter ϕ C' ∧
          IsCompact C' ∧ ∀ t : ℝ, ϕ t '' C' = C' := Iff.rfl

/-- Every literal minimal attracting center satisfies `IsMinimalAttractingCenter`. -/
theorem IsLiteralMinimalAttractingCenter.isMinimalAttractingCenter {ϕ : Flow ℝ M} {C : Set M}
    (h : IsLiteralMinimalAttractingCenter ϕ C) : IsMinimalAttractingCenter ϕ C :=
  ⟨h.1, h.2.1, h.2.2.1, fun ⟨C', hss, _, hcpt, hinv⟩ ↦ h.2.2.2 ⟨C', hss, hcpt, hinv⟩⟩

/-- Every minimal attracting center is an attracting center. -/
theorem IsMinimalAttractingCenter.isAttractingCenter {ϕ : Flow ℝ M} {C : Set M}
    (h : IsMinimalAttractingCenter ϕ C) : IsAttractingCenter ϕ C := h.1

/-- Every minimal attracting center is compact. -/
theorem IsMinimalAttractingCenter.isCompact {ϕ : Flow ℝ M} {C : Set M}
    (h : IsMinimalAttractingCenter ϕ C) : IsCompact C := h.2.1

/-- Every minimal attracting center is $\varphi$-invariant. -/
theorem IsMinimalAttractingCenter.isInvariant {ϕ : Flow ℝ M} {C : Set M}
    (h : IsMinimalAttractingCenter ϕ C) : IsInvariant ϕ C :=
  isInvariant_iff_forall_image_eq.mpr h.2.2.1

/-- Any compact $\varphi$-invariant attracting center $C' \subseteq C$ inside a minimal attracting
center $C$ equals $C$. -/
theorem IsMinimalAttractingCenter.eq_of_subset {ϕ : Flow ℝ M} {C C' : Set M}
    (hC : IsMinimalAttractingCenter ϕ C) (hsub : C' ⊆ C) (hattr : IsAttractingCenter ϕ C')
    (hcpt : IsCompact C') (hinv : IsInvariant ϕ C') : C' = C := by
  by_contra hne
  exact hC.2.2.2 ⟨C', ssubset_of_subset_of_ne hsub hne, hattr, hcpt,
    isInvariant_iff_forall_image_eq.mp hinv⟩

/-- On any nonempty pseudometric space $M$, `IsLiteralMinimalAttractingCenter` fails for every
subset $C \subseteq M$. -/
theorem not_isLiteralMinimalAttractingCenter_of_nonempty [Nonempty M] (ϕ : Flow ℝ M) (C : Set M) :
    ¬ IsLiteralMinimalAttractingCenter ϕ C := by
  rintro ⟨hattr, _, _, hmin⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact not_isAttractingCenter_empty ϕ hattr
  · exact hmin ⟨∅, empty_ssubset.mpr hne, isCompact_empty, fun _ ↦ image_empty _⟩

/-- On `UnitAddCircle`, `Set.univ` satisfies `IsMinimalAttractingCenter` for
`Flow.unitAddCircleRotFlow`. -/
theorem isMinimalAttractingCenter_univ_unitAddCircleRotFlow :
    IsMinimalAttractingCenter unitAddCircleRotFlow Set.univ := by
  refine ⟨isAttractingCenter_univ unitAddCircleRotFlow, isCompact_univ,
    isInvariant_iff_forall_image_eq.mp fun _ _ _ ↦ trivial, ?_⟩
  rintro ⟨C', hss, hattr, hcpt, hinv⟩
  have hne : C'.Nonempty := by
    rcases C'.eq_empty_or_nonempty with rfl | hne
    · exact (not_isAttractingCenter_empty unitAddCircleRotFlow hattr).elim
    · exact hne
  have hmin_univ : unitAddCircleRotFlow.IsMinimalSet Set.univ :=
    (isMinimalSet_unitAddCircleRotFlow_iff_eq_univ Set.univ).mpr rfl
  exact hss.ne (hmin_univ.eq_of_subset (subset_univ _) hcpt.isClosed hne
    (isInvariant_iff_forall_image_eq.mpr hinv))

end AttractingCenter

/-! ### 6. Time-reparameterization cocycles and time-changed flows -/

section TimeChange

variable {M : Type*} [TopologicalSpace M]

/-- A function $\theta \colon (\mathrm{Fix}(\varphi))^c \times \mathbb{R} \to \mathbb{R}$ is a
**reparameterized time cocycle** for $\varphi$ if $\theta$ is continuous, satisfies
$\theta(x, 0) = 0$ and is strictly increasing in $t \in \mathbb{R}$ for every
$x \in (\mathrm{Fix}(\varphi))^c$, and satisfies
$\theta(x, s + t) = \theta(x, s) + \theta(\varphi_s(x), t)$. -/
@[expose] def IsReparamCocycle (ϕ : Flow ℝ M) (θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ) : Prop :=
  Continuous θ ∧
    (∀ x : ↥(ϕ.stationarySet)ᶜ, θ (x, 0) = 0 ∧ StrictMono (fun t : ℝ ↦ θ (x, t))) ∧
    ∀ (x : ↥(ϕ.stationarySet)ᶜ) (s t : ℝ),
      θ (x, s + t) = θ (x, s) + θ (⟨ϕ s x.1, isInvariant_compl_stationarySet ϕ s x.2⟩, t)

lemma isReparamCocycle_def (ϕ : Flow ℝ M) (θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ) :
    IsReparamCocycle ϕ θ =
      (Continuous θ ∧
        (∀ x : ↥(ϕ.stationarySet)ᶜ, θ (x, 0) = 0 ∧ StrictMono (fun t : ℝ ↦ θ (x, t))) ∧
        ∀ (x : ↥(ϕ.stationarySet)ᶜ) (s t : ℝ),
          θ (x, s + t) = θ (x, s) + θ (⟨ϕ s x.1, isInvariant_compl_stationarySet ϕ s x.2⟩, t)) :=
  rfl

@[simp, grind =]
lemma isReparamCocycle_iff {ϕ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ} :
    IsReparamCocycle ϕ θ ↔
      Continuous θ ∧
        (∀ x : ↥(ϕ.stationarySet)ᶜ, θ (x, 0) = 0 ∧ StrictMono (fun t : ℝ ↦ θ (x, t))) ∧
        ∀ (x : ↥(ϕ.stationarySet)ᶜ) (s t : ℝ),
          θ (x, s + t) = θ (x, s) + θ (⟨ϕ s x.1, isInvariant_compl_stationarySet ϕ s x.2⟩, t) :=
  Iff.rfl

/-- Continuity of a reparameterization cocycle $\theta$. -/
theorem IsReparamCocycle.continuous {ϕ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (hθ : IsReparamCocycle ϕ θ) : Continuous θ := hθ.1

/-- Normalization $\theta(x, 0) = 0$ of a reparameterization cocycle. -/
theorem IsReparamCocycle.map_zero {ϕ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (hθ : IsReparamCocycle ϕ θ) (x : ↥(ϕ.stationarySet)ᶜ) : θ (x, 0) = 0 := (hθ.2.1 x).1

/-- Strict monotonicity of $t \mapsto \theta(x, t)$ for a reparameterization cocycle. -/
theorem IsReparamCocycle.strictMono {ϕ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (hθ : IsReparamCocycle ϕ θ) (x : ↥(ϕ.stationarySet)ᶜ) :
    StrictMono (fun t : ℝ ↦ θ (x, t)) := (hθ.2.1 x).2

/-- Additive cocycle identity $\theta(x, s + t) = \theta(x, s) + \theta(\varphi_s(x), t)$. -/
theorem IsReparamCocycle.map_add {ϕ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (hθ : IsReparamCocycle ϕ θ) (x : ↥(ϕ.stationarySet)ᶜ) (s t : ℝ) :
    θ (x, s + t) = θ (x, s) + θ (⟨ϕ s x.1, isInvariant_compl_stationarySet ϕ s x.2⟩, t) :=
  hθ.2.2 x s t

/-- Positivity of $\theta(x, t)$ for $t > 0$ under a reparameterization cocycle. -/
theorem IsReparamCocycle.pos_of_pos {ϕ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (hθ : IsReparamCocycle ϕ θ) (x : ↥(ϕ.stationarySet)ᶜ) {t : ℝ} (ht : 0 < t) :
    0 < θ (x, t) := by simpa [hθ.map_zero x] using hθ.strictMono x ht

/-- The identity time projection `Prod.snd` is a reparameterization cocycle for any flow. -/
theorem isReparamCocycle_snd (ϕ : Flow ℝ M) : IsReparamCocycle ϕ Prod.snd :=
  ⟨continuous_snd, fun _ ↦ ⟨rfl, strictMono_id⟩, fun _ _ _ ↦ rfl⟩

/-- A continuous flow $\psi$ on $M$ is a **time-changed flow** from $\varphi$ by $\theta$ if
$\theta$ is a reparameterization cocycle for $\varphi$, $\psi_{\theta(x, t)}(x) = \varphi_t(x)$ off
$\mathrm{Fix}(\varphi)$, and every point of $\mathrm{Fix}(\varphi)$ is stationary for $\psi$. -/
@[expose] def IsTimeChangedFlow (ϕ ψ : Flow ℝ M) (θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ) : Prop :=
  IsReparamCocycle ϕ θ ∧
    (∀ (x : ↥(ϕ.stationarySet)ᶜ) (t : ℝ), ψ (θ (x, t)) x.1 = ϕ t x.1) ∧
    ∀ x ∈ ϕ.stationarySet, ∀ t : ℝ, ψ t x = x

lemma isTimeChangedFlow_def (ϕ ψ : Flow ℝ M) (θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ) :
    IsTimeChangedFlow ϕ ψ θ =
      (IsReparamCocycle ϕ θ ∧
        (∀ (x : ↥(ϕ.stationarySet)ᶜ) (t : ℝ), ψ (θ (x, t)) x.1 = ϕ t x.1) ∧
        ∀ x ∈ ϕ.stationarySet, ∀ t : ℝ, ψ t x = x) := rfl

@[simp, grind =]
lemma isTimeChangedFlow_iff {ϕ ψ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ} :
    IsTimeChangedFlow ϕ ψ θ ↔
      IsReparamCocycle ϕ θ ∧
        (∀ (x : ↥(ϕ.stationarySet)ᶜ) (t : ℝ), ψ (θ (x, t)) x.1 = ϕ t x.1) ∧
        ∀ x ∈ ϕ.stationarySet, ∀ t : ℝ, ψ t x = x := Iff.rfl

/-- Extraction of `IsReparamCocycle` from `IsTimeChangedFlow`. -/
theorem IsTimeChangedFlow.isReparamCocycle {ϕ ψ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (h : IsTimeChangedFlow ϕ ψ θ) : IsReparamCocycle ϕ θ := h.1

/-- Reparameterization relation $\psi_{\theta(x, t)}(x) = \varphi_t(x)$ off
$\mathrm{Fix}(\varphi)$. -/
theorem IsTimeChangedFlow.apply_reparam {ϕ ψ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (h : IsTimeChangedFlow ϕ ψ θ) (x : ↥(ϕ.stationarySet)ᶜ) (t : ℝ) :
    ψ (θ (x, t)) x.1 = ϕ t x.1 := h.2.1 x t

/-- Preservation of stationary points of $\varphi$ under $\psi$. -/
theorem IsTimeChangedFlow.apply_of_mem_stationarySet {ϕ ψ : Flow ℝ M}
    {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ} (h : IsTimeChangedFlow ϕ ψ θ)
    {x : M} (hx : x ∈ ϕ.stationarySet) (t : ℝ) : ψ t x = x := h.2.2 x hx t

/-- Any time-changed flow $\psi$ from $\varphi$ satisfies $\mathrm{Fix}(\psi) =
\mathrm{Fix}(\varphi)$. -/
theorem IsTimeChangedFlow.stationarySet_eq {ϕ ψ : Flow ℝ M} {θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ}
    (h : IsTimeChangedFlow ϕ ψ θ) : ψ.stationarySet = ϕ.stationarySet := by
  ext x
  refine ⟨fun hxψ ↦ ?_, fun hxϕ t ↦ h.apply_of_mem_stationarySet hxϕ t⟩
  by_contra hxϕ
  exact hxϕ fun t ↦ by rw [← h.apply_reparam ⟨x, hxϕ⟩ t, hxψ (θ (⟨x, hxϕ⟩, t))]

/-- Every continuous flow $\varphi$ is a time-changed flow of itself via `Prod.snd`. -/
theorem isTimeChangedFlow_refl (ϕ : Flow ℝ M) : IsTimeChangedFlow ϕ ϕ Prod.snd :=
  ⟨isReparamCocycle_snd ϕ, fun _ _ ↦ rfl, fun _ hx t ↦ hx t⟩

end TimeChange

section NaturalTimeChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]

/-- For $C^r$ ($1 \le r$) vector fields $X, Y$ on a compact boundaryless manifold $M$, the flow of
$Y$ is a **natural time-changed flow** from the flow of $X$ by $\theta$ if `toFlow Y hr` is a
time-changed flow from `toFlow X hr` by $\theta$ and $\theta$ is $C^r$ jointly on the open regular
submanifold $U \times \mathbb{R}$, where $U = M \setminus \mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$. -/
@[expose] def IsNaturalTimeChangedFlow
    (X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hr : 1 ≤ r) (θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ) : Prop :=
  let U : Opens M :=
    ⟨((toFlow X hr).stationarySet)ᶜ, (toFlow X hr).isClosed_stationarySet.isOpen_compl⟩
  IsTimeChangedFlow (toFlow X hr) (toFlow Y hr) θ ∧
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) r (fun p : U × ℝ ↦ θ (⟨p.1.1, p.1.2⟩, p.2))

lemma isNaturalTimeChangedFlow_def (X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hr : 1 ≤ r) (θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ) :
    IsNaturalTimeChangedFlow X Y hr θ =
      (let U : Opens M :=
        ⟨((toFlow X hr).stationarySet)ᶜ, (toFlow X hr).isClosed_stationarySet.isOpen_compl⟩
      IsTimeChangedFlow (toFlow X hr) (toFlow Y hr) θ ∧
        ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) r (fun p : U × ℝ ↦ θ (⟨p.1.1, p.1.2⟩, p.2))) := rfl

@[simp, grind =]
lemma isNaturalTimeChangedFlow_iff {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    {hr : 1 ≤ r} {θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ} :
    IsNaturalTimeChangedFlow X Y hr θ ↔
      let U : Opens M :=
        ⟨((toFlow X hr).stationarySet)ᶜ, (toFlow X hr).isClosed_stationarySet.isOpen_compl⟩
      IsTimeChangedFlow (toFlow X hr) (toFlow Y hr) θ ∧
        ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) r (fun p : U × ℝ ↦ θ (⟨p.1.1, p.1.2⟩, p.2)) := Iff.rfl

/-- Extraction of `IsTimeChangedFlow` from `IsNaturalTimeChangedFlow`. -/
theorem IsNaturalTimeChangedFlow.isTimeChangedFlow
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} {hr : 1 ≤ r}
    {θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ}
    (h : IsNaturalTimeChangedFlow X Y hr θ) :
    IsTimeChangedFlow (toFlow X hr) (toFlow Y hr) θ := h.1

/-- Joint $C^r$ regularity of $\theta$ on $U \times \mathbb{R}$ for a natural time-changed flow. -/
theorem IsNaturalTimeChangedFlow.contMDiff
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} {hr : 1 ≤ r}
    {θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ}
    (h : IsNaturalTimeChangedFlow X Y hr θ) :
    let U : Opens M :=
      ⟨((toFlow X hr).stationarySet)ᶜ, (toFlow X hr).isClosed_stationarySet.isOpen_compl⟩
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) r (fun p : U × ℝ ↦ θ (⟨p.1.1, p.1.2⟩, p.2)) := h.2

/-- If `Y` induces a natural time-changed flow of `X`, then $\{x \mid Y(x) = 0\} =
\{x \mid X(x) = 0\}$. -/
theorem IsNaturalTimeChangedFlow.zero_set_eq
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} {hr : 1 ≤ r}
    {θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ}
    (h : IsNaturalTimeChangedFlow X Y hr θ) :
    {x : M | Y x = 0} = {x : M | X x = 0} := by
  rw [← stationarySet_toFlow Y hr, ← stationarySet_toFlow X hr]
  exact h.1.stationarySet_eq

/-- Every $C^r$ ($1 \le r$) vector field $X$ induces a natural time-changed flow of itself via
`Prod.snd`. -/
theorem isNaturalTimeChangedFlow_refl
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) :
    IsNaturalTimeChangedFlow X X hr Prod.snd :=
  ⟨isTimeChangedFlow_refl (toFlow X hr), contMDiff_snd⟩

end NaturalTimeChange

end Papers.arxiv_2408_00285

end
