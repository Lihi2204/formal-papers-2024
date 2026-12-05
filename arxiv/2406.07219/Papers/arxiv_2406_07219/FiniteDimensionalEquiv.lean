module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Karina Behera, Tron Omland,
   Nicole Wu, "On the Bures metric, C*-norm, and the quantum metric", arXiv:2406.07219,
   https://arxiv.org/abs/2406.07219v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07219.CStarBuresTopology

/-!
# Topological Equivalence of Bures, $C^*$-Norm, and Quantum Metrics in Finite Dimensions

This module formalizes Section 3 of Aguilar, Behera, Omland, and
Wu (`arXiv:2406.07219`):

* `densityStateMap` and `densityStateMap_injective`: for a unital
  $C^*$-algebra `A` and faithful trace `τ`, the map `Φ_τ : D_τ(A) → S(A)` sending `a` to
  `φ_a^τ(b) = τ(ab)` is well-defined and injective.
* `quantumDensityDist` and `quantumDensityMetric`: for a
  compact quantum metric space `(A, L)`, pulling back `mk_L` along `Φ_τ` defines a metric `d_L^τ`
  on `D_τ(A)`.
* `compactSpace_densitySpace_of_finiteDimensional`: when `A` is
  finite-dimensional, `(D_τ(A), d_A)` is a compact metric space.
* `topologicalEquivalent_quantumDensity_cstar`: when `A` is
  finite-dimensional, `d_L^τ` and `d_A` are topologically equivalent.
* `topologicalEquivalent_cstar_bures`: when `A` is
  finite-dimensional, `d_A` and `d_B^τ` are topologically equivalent.
* `topologicalEquivalent_bures_quantumDensity`: when `A` is
  finite-dimensional, `d_B^τ` and `d_L^τ` are topologically equivalent.

## Main declarations

* `Papers.arxiv_2406_07219.densityStateMap`
* `Papers.arxiv_2406_07219.densityStateMap_injective`
* `Papers.arxiv_2406_07219.quantumDensityDist`
* `Papers.arxiv_2406_07219.quantumDensityMetric`
* `Papers.arxiv_2406_07219.compactSpace_densitySpace_of_finiteDimensional`
* `Papers.arxiv_2406_07219.topologicalEquivalent_quantumDensity_cstar`
* `Papers.arxiv_2406_07219.topologicalEquivalent_cstar_bures`
* `Papers.arxiv_2406_07219.topologicalEquivalent_bures_quantumDensity`

## Source correspondence

* `main.tex`: `\label{s:top-c*-bures-quantum}`,
  `\label{c:bures-quantum-equiv}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder NNReal Topology
open PaperLib CStarAlgebra PositiveLinearMap PaperLib.CStarAlgebra PaperLib.PositiveLinearMap

namespace Papers.arxiv_2406_07219

section DensityStateEmbedding

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The canonical map `Φ_τ : D_τ(A) → S(A)` sending `a ∈ D_τ(A)` to the state
`φ_a^τ(b) = τ(a * b)`. -/
noncomputable def densityStateMap {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracial) :
    densitySpace A τ → TauCeti.stateSpace A :=
  stateOfDensity hτ

/-- Pointwise evaluation formula `Φ_τ(a)(b) = τ(a * b)`. -/
@[simp]
lemma densityStateMap_apply {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracial)
    (a : densitySpace A τ) (b : A) :
    (densityStateMap hτ a : A → ℂ) b = τ (a.1 * b) :=
  stateOfDensity_apply hτ a b

/-- Well-definedness and injectivity of `Φ_τ : D_τ(A) → S(A)`. -/
theorem densityStateMap_injective {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracial) (hfaith : τ.IsFaithful) :
    Function.Injective (densityStateMap hτ) :=
  stateOfDensity_injective hτ hfaith

/-- The density-induced quantum distance `d_L^τ(x, y) = mk_L(Φ_τ(x), Φ_τ(y))` on `D_τ(A)`. -/
noncomputable def quantumDensityDist (L : ExtendedLipSeminorm A) {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracial) (x y : densitySpace A τ) : ℝ :=
  L.quantumDensityDist hτ x y

/-- Definitional unfolding of `quantumDensityDist`. -/
lemma quantumDensityDist_def (L : ExtendedLipSeminorm A) {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracial) (x y : densitySpace A τ) :
    quantumDensityDist L hτ x y =
      L.mongeKantorovichDist (densityStateMap hτ x) (densityStateMap hτ y) :=
  L.quantumDensityDist_def hτ x y

/-- The density-induced quantum metric `d_L^τ` on `D_τ(A)`. -/
@[instance_reducible]
noncomputable def quantumDensityMetric (L : ExtendedLipSeminorm A) (hL : L.IsLSeminorm)
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracial) (hfaith : τ.IsFaithful) :
    MetricSpace (densitySpace A τ) :=
  L.quantumDensityMetricSpace hL hτ hfaith

end DensityStateEmbedding

section FiniteDimensionalEquivalences

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- Compactness of `(D_τ(A), d_A)` in finite dimensions. -/
theorem compactSpace_densitySpace_of_finiteDimensional {τ : A →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful) :
    CompactSpace (densitySpace A τ) :=
  isCompact_iff_compactSpace.mp (isCompact_densitySpace hfaith)

private lemma t2Space_of_metricSpace {X : Type*} (m : MetricSpace X) :
    @T2Space X m.toUniformSpace.toTopologicalSpace := by
  rw [@t2Space_iff_disjoint_nhds X m.toUniformSpace.toTopologicalSpace]
  intro x y hxy
  have hd : 0 < @dist X m.toDist x y := @dist_pos X m x y |>.mpr hxy
  refine Filter.disjoint_iff.mpr
    ⟨@Metric.ball X m.toPseudoMetricSpace x (@dist X m.toDist x y / 2),
      @Metric.ball_mem_nhds X m.toPseudoMetricSpace x (@dist X m.toDist x y / 2) (half_pos hd),
      @Metric.ball X m.toPseudoMetricSpace y (@dist X m.toDist x y / 2),
      @Metric.ball_mem_nhds X m.toPseudoMetricSpace y (@dist X m.toDist x y / 2) (half_pos hd), ?_⟩
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [@Metric.mem_ball X m.toPseudoMetricSpace] at hzx hzy
  have htri := @dist_triangle X m.toPseudoMetricSpace x z y
  rw [@dist_comm X m.toPseudoMetricSpace z x] at hzx
  linarith

/-- Topological equivalence of `d_L^τ` and `d_A` in finite dimensions: in a finite-dimensional
unital $C^*$-algebra `A` with an $L$-seminorm `L` and a faithful trace `τ`, the density-induced
quantum metric `d_L^τ` and the $C^*$-norm metric `d_A` induce the same topology on `D_τ(A)`. -/
theorem topologicalEquivalent_quantumDensity_cstar {L : ExtendedLipSeminorm A}
    (hL : L.IsLSeminorm) {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracial) (hfaith : τ.IsFaithful) :
    Metric.TopologicalEquivalent
      (quantumDensityMetric L hL hτ hfaith).toPseudoMetricSpace
      (Subtype.metricSpace
        (p := fun a : A ↦ a ∈ densitySpace A τ)).toPseudoMetricSpace := by
  have : CompactSpace (densitySpace A τ) :=
    compactSpace_densitySpace_of_finiteDimensional hfaith
  let mState : MetricSpace (TauCeti.stateSpace A) := hL.metricSpace
  have hcont_wstar :
      @Continuous (densitySpace A τ) (TauCeti.stateSpace A)
        (inferInstance : TopologicalSpace (densitySpace A τ))
        (inferInstance : TopologicalSpace (TauCeti.stateSpace A))
        (densityStateMap hτ) :=
    continuous_stateOfDensity hτ
  have htop_state :
      mState.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) :=
    L.stateSpaceMetricSpace_topologicalSpace_eq hL.isCompactQuantumMetric
      hL.dense_lipschitzSubmodule
  have hcont_mk :
      @Continuous (densitySpace A τ) (TauCeti.stateSpace A)
        (inferInstance : TopologicalSpace (densitySpace A τ))
        mState.toUniformSpace.toTopologicalSpace
        (densityStateMap hτ) := by
    rw [htop_state]
    exact hcont_wstar
  have hemb :
      @Topology.IsEmbedding (densitySpace A τ) (TauCeti.stateSpace A)
        (inferInstance : TopologicalSpace (densitySpace A τ))
        mState.toUniformSpace.toTopologicalSpace
        (densityStateMap hτ) :=
    (@Continuous.isClosedEmbedding (densitySpace A τ) (TauCeti.stateSpace A)
      (inferInstance : TopologicalSpace (densitySpace A τ))
      mState.toUniformSpace.toTopologicalSpace
      _ (t2Space_of_metricSpace mState)
      (densityStateMap hτ) hcont_mk (densityStateMap_injective hτ hfaith)).isEmbedding
  have hsub_eq :
      (Subtype.metricSpace (p := fun a : A ↦
        a ∈ densitySpace A τ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (densitySpace A τ)) :=
    rfl
  rw [Metric.topologicalEquivalent_iff, hsub_eq]
  exact hemb.eq_induced.symm

/-- Topological equivalence of `d_A` and `d_B^τ` in finite dimensions:
in a finite-dimensional unital $C^*$-algebra `A` equipped with a faithful trace `τ`, the
$C^*$-norm metric `d_A` and the Bures metric `d_B^τ` induce the same topology on `D_τ(A)`. -/
theorem topologicalEquivalent_cstar_bures {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracial) (hfaith : τ.IsFaithful) :
    Metric.TopologicalEquivalent
      (Subtype.metricSpace (p := fun a : A ↦ a ∈ densitySpace A τ)).toPseudoMetricSpace
      (buresMetricSpace hτ hfaith).toPseudoMetricSpace := by
  have : CompactSpace (densitySpace A τ) :=
    compactSpace_densitySpace_of_finiteDimensional hfaith
  let mBures : MetricSpace (densitySpace A τ) := buresMetricSpace hτ hfaith
  have hcont :
      @Continuous (densitySpace A τ) (densitySpace A τ)
        (inferInstance : TopologicalSpace (densitySpace A τ))
        mBures.toUniformSpace.toTopologicalSpace
        id :=
    continuous_id_cstar_to_bures_of_isTracial hτ hfaith
  let hhomeo :
      @Homeomorph (densitySpace A τ) (densitySpace A τ)
        (inferInstance : TopologicalSpace (densitySpace A τ))
        mBures.toUniformSpace.toTopologicalSpace :=
    @Continuous.homeoOfEquivCompactToT2 (densitySpace A τ) (densitySpace A τ)
      (inferInstance : TopologicalSpace (densitySpace A τ))
      mBures.toUniformSpace.toTopologicalSpace
      _ (t2Space_of_metricSpace mBures)
      (Equiv.refl (densitySpace A τ)) hcont
  have hsub_eq :
      (Subtype.metricSpace (p := fun a : A ↦
        a ∈ densitySpace A τ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (densitySpace A τ)) :=
    rfl
  rw [Metric.topologicalEquivalent_iff, hsub_eq]
  change (inferInstance : TopologicalSpace (densitySpace A τ)) =
    mBures.toUniformSpace.toTopologicalSpace
  have hinv :
      @Continuous (densitySpace A τ) (densitySpace A τ)
        mBures.toUniformSpace.toTopologicalSpace
        (inferInstance : TopologicalSpace (densitySpace A τ)) id := by
    convert @Homeomorph.continuous_invFun (densitySpace A τ) (densitySpace A τ)
      (inferInstance : TopologicalSpace (densitySpace A τ))
      mBures.toUniformSpace.toTopologicalSpace hhomeo
    ext x
    rfl
  exact le_antisymm
    ((@continuous_id_iff_le (densitySpace A τ)
      (inferInstance : TopologicalSpace (densitySpace A τ))
      mBures.toUniformSpace.toTopologicalSpace).mp hcont)
    ((@continuous_id_iff_le (densitySpace A τ)
      mBures.toUniformSpace.toTopologicalSpace
      (inferInstance : TopologicalSpace (densitySpace A τ))).mp hinv)

/-- Topological equivalence of `d_B^τ` and `d_L^τ` in finite dimensions: in a finite-dimensional
unital $C^*$-algebra `A` equipped with an $L$-seminorm `L` and a faithful trace `τ`, the Bures
metric `d_B^τ` and the density-induced quantum metric `d_L^τ` induce the same topology on
`D_τ(A)`. -/
theorem topologicalEquivalent_bures_quantumDensity {L : ExtendedLipSeminorm A}
    (hL : L.IsLSeminorm) {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracial) (hfaith : τ.IsFaithful) :
    Metric.TopologicalEquivalent
      (buresMetricSpace hτ hfaith).toPseudoMetricSpace
      (quantumDensityMetric L hL hτ hfaith).toPseudoMetricSpace :=
  (topologicalEquivalent_cstar_bures hτ hfaith).symm.trans
    (topologicalEquivalent_quantumDensity_cstar hL hτ hfaith).symm

end FiniteDimensionalEquivalences

end Papers.arxiv_2406_07219
