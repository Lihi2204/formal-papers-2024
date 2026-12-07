module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.AsymptoticNSA
public import Papers.arxiv_2412_10201.ExpansivitySup
public import Papers.arxiv_2412_10201.SelfSimilarMetric

import Papers.arxiv_2412_10201.FathiMetric
import Papers.arxiv_2412_10201.HyperbolicConverseDecay
import Papers.arxiv_2412_10201.HyperbolicDirectDecay

/-!
# Exponential Decay Characterization of Doubly Asymptotic Points (Theorem 1.1)

This module formalizes the main characterization theorem (Theorem 1.1) from Section 1 and Section 6
of Alfonso Artigue, Luis Ferrari, and Jorge Groisman, *Nonstandard analysis of asymptotic points of
expansive systems* (`arXiv:2412.10201v1`, CC0 1.0):

- `IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_starExpansivitySup_lt`:
  for any fixed self-similar metric `dist` with expanding factor `lam > 1` on a nontrivial compact
  metric space, `f` admits doubly asymptotic points iff there exist standard `C > 0` and infinite
  `N : StarNat` such that
  `starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)`.
- `IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_forall_starExpansivitySup_lt`:
  the universal-`N` version for a fixed self-similar metric.
- `hasDoublyAsymptoticPts_iff_exists_selfSimilar_starExpansivitySup_lt`:
  every two-sided expansive homeomorphism on a nontrivial compact metric space admits doubly
  asymptotic points iff it admits a compatible self-similar metric exhibiting nonstandard
  exponential decay of `starExpansivitySup f N`.
- `exists_selfSimilar_starExpansivitySup_lt_twoSidedShift_bool`:
  non-vacuity witness instantiating the main characterization on `twoSidedShift Bool`.

Note: on the converse direction for an arbitrary `IsSelfSimilarMetric`, the local self-similarity
equality along pairs at distance `≤ c` already suffices inside
`hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt`, so no global
`IsBiLipschitzMetric` assumption is needed in Theorem 1.1.

## Main declarations

- `IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_starExpansivitySup_lt`,
  `IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_forall_starExpansivitySup_lt`,
  `hasDoublyAsymptoticPts_iff_exists_selfSimilar_starExpansivitySup_lt`:
  main characterizations of doubly asymptotic points (Theorem 1.1).
- `exists_selfSimilar_starExpansivitySup_lt_twoSidedShift_bool`:
  non-vacuity witness on `twoSidedShift Bool`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §1 Theorem 1.1 (lines 182–185) and §6 proof of Theorem 1.1 (lines 954–966):
  `IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_starExpansivitySup_lt`,
  `IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_forall_starExpansivitySup_lt`,
  `hasDoublyAsymptoticPts_iff_exists_selfSimilar_starExpansivitySup_lt`, and
  `exists_selfSimilar_starExpansivitySup_lt_twoSidedShift_bool`.
-/

public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric
open scoped Topology

/-! ### Main characterization (Theorem 1.1) and non-vacuity witness -/

section MainTheorem

private lemma tendsto_dist_zero_of_topologicalSpace_eq {X : Type*} (m₁ m₂ : MetricSpace X)
    (hm : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) {u v : ℕ → X}
    (htend : Tendsto (fun n : ℕ ↦ @dist X m₁.toDist (u n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ @dist X m₂.toDist (u n) (v n)) atTop (𝓝 0) := by
  have hcont : @Continuous X X m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id := by
    rw [hm]; exact @continuous_id X m₂.toUniformSpace.toTopologicalSpace
  have huc : @UniformContinuous X X m₁.toUniformSpace m₂.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous X X m₁.toUniformSpace m₂.toUniformSpace hcomp
      id hcont
  rw [@Metric.tendsto_atTop] at htend ⊢
  intro tol htol
  have hV : {p : X × X | @dist X m₂.toDist p.1 p.2 < tol} ∈ @uniformity X m₂.toUniformSpace :=
    (@Metric.mem_uniformity_dist X m₂.toPseudoMetricSpace _).mpr ⟨tol, htol, fun {_ _} h ↦ h⟩
  obtain ⟨δ, hδ, hsub⟩ := (@Metric.mem_uniformity_dist X m₁.toPseudoMetricSpace _).mp (huc hV)
  obtain ⟨N, hN⟩ := htend δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (@dist_nonneg X m₁.toPseudoMetricSpace _ _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (@dist_nonneg X m₂.toPseudoMetricSpace _ _)]
  exact hsub h1

private lemma hasDoublyAsymptoticPts_iff_of_topologicalSpace_eq {X : Type*}
    [m₀ : MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace) :
    @HasDoublyAsymptoticPts X m₀.toPseudoMetricSpace f ↔
      @HasDoublyAsymptoticPts X
        (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m
          hm.symm).toPseudoMetricSpace f := by
  let m' : MetricSpace X :=
    @MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m hm.symm
  have hm' : m'.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace := rfl
  have hcomp' : @CompactSpace X m'.toUniformSpace.toTopologicalSpace := inferInstance
  have hst : ∀ (m₁ m₂ : MetricSpace X),
      m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace →
      @CompactSpace X m₁.toUniformSpace.toTopologicalSpace →
      ∀ (g : @Homeomorph X X m₀.toUniformSpace.toTopologicalSpace
        m₀.toUniformSpace.toTopologicalSpace), ∀ x y : X,
      @Tendsto ℕ ℝ (fun n : ℕ ↦ @dist X m₁.toDist ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) y))
        atTop (𝓝 0) →
      @Tendsto ℕ ℝ (fun n : ℕ ↦ @dist X m₂.toDist ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) y))
        atTop (𝓝 0) :=
    fun m₁ m₂ heq hc _ _ _ ht ↦ tendsto_dist_zero_of_topologicalSpace_eq m₁ m₂ heq hc ht
  constructor
  · intro h
    obtain ⟨x, y, hne, hs, hu⟩ := (@hasDoublyAsymptoticPts_iff X m₀.toPseudoMetricSpace f).mp h
    rw [@mem_stableSet_iff X m₀.toPseudoMetricSpace] at hs
    rw [@mem_unstableSet_iff X m₀.toPseudoMetricSpace] at hu
    refine (@hasDoublyAsymptoticPts_iff X m'.toPseudoMetricSpace f).mpr ⟨x, y, hne, ?_, ?_⟩
    · rw [@mem_stableSet_iff X m'.toPseudoMetricSpace]
      exact hst m₀ m' hm'.symm inferInstance f x y hs
    · rw [@mem_unstableSet_iff X m'.toPseudoMetricSpace]
      simpa only [homeomorph_symm_zpow_apply] using hst m₀ m' hm'.symm inferInstance f.symm x y
        (by simpa only [homeomorph_symm_zpow_apply] using hu)
  · intro h
    obtain ⟨x, y, hne, hs, hu⟩ := (@hasDoublyAsymptoticPts_iff X m'.toPseudoMetricSpace f).mp h
    rw [@mem_stableSet_iff X m'.toPseudoMetricSpace] at hs
    rw [@mem_unstableSet_iff X m'.toPseudoMetricSpace] at hu
    refine (@hasDoublyAsymptoticPts_iff X m₀.toPseudoMetricSpace f).mpr ⟨x, y, hne, ?_, ?_⟩
    · rw [@mem_stableSet_iff X m₀.toPseudoMetricSpace]
      exact hst m' m₀ hm' hcomp' f x y hs
    · rw [@mem_unstableSet_iff X m₀.toPseudoMetricSpace]
      simpa only [homeomorph_symm_zpow_apply] using hst m' m₀ hm' hcomp' f.symm x y
        (by simpa only [homeomorph_symm_zpow_apply] using hu)

/-- **Main characterization (fixed self-similar metric, existential `N`)**: on a nontrivial
compact metric space, if `f` has a self-similar metric with constants `c, lam`, then `f` admits
doubly asymptotic points iff there exist standard `C > 0` and infinite `N : StarNat` such that
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)`. -/
theorem IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_starExpansivitySup_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X] {c lam : ℝ} {f : X ≃ₜ X}
    (hss : IsSelfSimilarMetric c lam f) :
    HasDoublyAsymptoticPts f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ N : StarNat, IsInfiniteNat N ∧
        starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) := by
  constructor
  · intro h
    obtain ⟨C, hC, hforall⟩ :=
      exists_const_forall_starExpansivitySup_lt hss.isExpansiveHyperbolicMetric h
    exact ⟨C, hC, StarNat.omega, isInfiniteNat_omega, hforall StarNat.omega isInfiniteNat_omega⟩
  · rintro ⟨C, hC, N, hN, hgamma⟩
    exact hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt
      (isSelfSimilarMetric_iff.mp hss).2.1
      (fun u v huv ↦ ((isSelfSimilarMetric_iff.mp hss).2.2 u v huv).le)
      (isSelfSimilarMetric_iff.mp hss).1 hC hN hgamma

/-- **Main characterization (fixed self-similar metric, universal `N`)**: under the same
hypotheses, `f` admits doubly asymptotic points iff there exists standard `C > 0` such that
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` for every
infinite `N : StarNat`. -/
theorem IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_forall_starExpansivitySup_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X] {c lam : ℝ} {f : X ≃ₜ X}
    (hss : IsSelfSimilarMetric c lam f) :
    HasDoublyAsymptoticPts f ↔
      ∃ C : ℝ, 0 < C ∧ ∀ N : StarNat, IsInfiniteNat N →
        starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) := by
  constructor
  · exact exists_const_forall_starExpansivitySup_lt hss.isExpansiveHyperbolicMetric
  · rintro ⟨C, hC, hforall⟩
    exact hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt
      (isSelfSimilarMetric_iff.mp hss).2.1
      (fun u v huv ↦ ((isSelfSimilarMetric_iff.mp hss).2.2 u v huv).le)
      (isSelfSimilarMetric_iff.mp hss).1 hC isInfiniteNat_omega
      (hforall StarNat.omega isInfiniteNat_omega)

/-- **Main characterization (Theorem 1.1)**: a two-sided expansive homeomorphism `f` on a
nontrivial compact metric space admits doubly asymptotic points iff there exists a
topology-compatible self-similar metric with constants `c > 0`, `lam > 1`, a standard `C > 0`, and
an infinite `N : StarNat` such that
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` with respect to
that metric. -/
theorem hasDoublyAsymptoticPts_iff_exists_selfSimilar_starExpansivitySup_lt
    {X : Type*} [m₀ : MetricSpace X] [CompactSpace X] [Nontrivial X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    HasDoublyAsymptoticPts f ↔
      ∃ (m : MetricSpace X)
        (hm : m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace)
        (c lam : ℝ), 0 < c ∧ 1 < lam ∧
          @IsSelfSimilarMetric X
            (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m hm.symm)
            c lam f ∧
          ∃ C : ℝ, 0 < C ∧ ∃ N : StarNat, IsInfiniteNat N ∧
            @starExpansivitySup X
              (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m
                hm.symm).toPseudoMetricSpace f N <
              (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) := by
  constructor
  · intro h
    obtain ⟨m, hm, c, _, lam, _, hss, _⟩ := exists_compatible_selfSimilar_biLipschitz_metric hf
    have h' : @HasDoublyAsymptoticPts X
        (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m
          hm.symm).toPseudoMetricSpace f :=
      (@hasDoublyAsymptoticPts_iff_of_topologicalSpace_eq X m₀ inferInstance f m hm).mp h
    let m' : MetricSpace X :=
      @MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m hm.symm
    obtain ⟨C, hC, N, hN, hgamma⟩ :=
      (@IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_starExpansivitySup_lt X m'
        inferInstance inferInstance c lam f hss).mp h'
    exact ⟨m, hm, c, lam, (isTwoSidedExpansiveWith_iff.mp (isSelfSimilarMetric_iff.mp hss).2.1).1,
      (isSelfSimilarMetric_iff.mp hss).1, hss, C, hC, N, hN, hgamma⟩
  · rintro ⟨m, hm, c, lam, _, _, hss, C, hC, N, hN, hgamma⟩
    have h' : @HasDoublyAsymptoticPts X
        (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m
          hm.symm).toPseudoMetricSpace f :=
      (@IsSelfSimilarMetric.hasDoublyAsymptoticPts_iff_exists_starExpansivitySup_lt X
        (@MetricSpace.replaceTopology X m₀.toUniformSpace.toTopologicalSpace m hm.symm)
        inferInstance inferInstance c lam f hss).mpr ⟨C, hC, N, hN, hgamma⟩
    exact (@hasDoublyAsymptoticPts_iff_of_topologicalSpace_eq X m₀ inferInstance f m hm).mpr h'

/-- Non-vacuity witness: `twoSidedShift Bool` admits a compatible self-similar metric exhibiting
exponential decay of `starExpansivitySup` along an infinite nonstandard natural number. -/
theorem exists_selfSimilar_starExpansivitySup_lt_twoSidedShift_bool :
    let m₀ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
    ∃ (m : MetricSpace (ℤ → Bool))
      (hm : m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace)
      (c lam : ℝ), 0 < c ∧ 1 < lam ∧
        @IsSelfSimilarMetric (ℤ → Bool)
          (@MetricSpace.replaceTopology (ℤ → Bool) m₀.toUniformSpace.toTopologicalSpace m
            hm.symm) c lam (twoSidedShift Bool) ∧
        ∃ C : ℝ, 0 < C ∧ ∃ N : StarNat, IsInfiniteNat N ∧
          @starExpansivitySup (ℤ → Bool)
            (@MetricSpace.replaceTopology (ℤ → Bool) m₀.toUniformSpace.toTopologicalSpace m
              hm.symm).toPseudoMetricSpace (twoSidedShift Bool) N <
            (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) := by
  let m₀ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  have hf : @IsTwoSidedExpansive (ℤ → Bool) m₀.toPseudoMetricSpace (twoSidedShift Bool) :=
    isTwoSidedExpansive_twoSidedShift Bool
  have hnt : Nontrivial (ℤ → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  have hd : @HasDoublyAsymptoticPts (ℤ → Bool) m₀.toPseudoMetricSpace (twoSidedShift Bool) :=
    hasDoublyAsymptoticPts_twoSidedShift_bool
  exact (@hasDoublyAsymptoticPts_iff_exists_selfSimilar_starExpansivitySup_lt
    (ℤ → Bool) m₀ inferInstance hnt (twoSidedShift Bool) hf).mp hd

end MainTheorem

end Papers.arxiv_2412_10201
