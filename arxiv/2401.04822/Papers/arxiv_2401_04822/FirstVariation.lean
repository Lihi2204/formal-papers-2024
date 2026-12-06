module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otis Chodosh, Ian Ruohoniemi, "On
   minimizers in the liquid drop model", arXiv:2401.04822, https://arxiv.org/abs/2401.04822.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SmoothBoundary.Stationarity
public import Papers.arxiv_2401_04822.CoulombVariation

import PaperLib.Analysis.Calculus.LiquidDrop.RegularityExistence
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First Variation of Liquid-Drop Energy, Euler–Lagrange Multiplier, and Mean-Convexity

Complete formalization (under standard Lean axioms) of Section 5 (`\section{The first variation of
energy}`
`\label{sec:first-var}`, lines 559–603) of O. Chodosh and I. Ruohoniemi, *On minimizers in the
liquid drop model* (`arXiv:2401.04822`), establishing the first-variation calculus of Gamow's
three-dimensional liquid-drop energy `PaperLib.LiquidDrop.liquidDropEnergyReal`, its
volume-constrained
Euler–Lagrange equation and integrated virial-boundary identity, and strict mean-convexity and
boundary connectedness below `(4 / 3) * (10 / 3) ^ (1 / 2) ≈ 2.43`:

1. **First variation of `PaperLib.LiquidDrop.liquidDropEnergyReal`
   (`hasDerivAt_liquidDropEnergyReal_deformation`, `deriv_liquidDropEnergyReal_deformation`,
   `hasDerivAt_liquidDropEnergyReal_volume_rescaled`)**:
   combining the `C²` De Giorgi perimeter variation
   (`hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature`) with the three-dimensional Coulomb
   variation (`hasDerivAt_coulombEnergyReal_deformation`) yields
   `(d/dt)|_{t=0} ℰ(Φ_t '' Ω) = ∫_{∂Ω} (H_{∂Ω} + v_Ω) ⟪X, ν_out⟫ dσ` together with the exact
   derivative along volume-fixing rescaled flows `t ↦ (|Ω| / |Φ_t '' Ω|) ^ (1 / 3) • (Φ_t '' Ω)`.
2. **Volume-constrained stationarity and minimizer stationarity
   (`IsVolumeConstrainedLiquidDropStationary`,
   `isVolumeConstrainedLiquidDropStationary_iff_volume_rescaled`,
   `isVolumeConstrainedLiquidDropStationary_of_isLiquidDropMinimizer`)**:
   stationarity under zero-flux smooth variations, equivalence on nonempty domains with
   stationarity under exact volume-rescaled competitors, and derivation for every smooth
   volume-`V` minimizer `PaperLib.LiquidDrop.IsLiquidDropMinimizer V Ω`, accompanied by empty,
   closed-ball, and
   spherical-shell witnesses.
3. **Euler–Lagrange multiplier and integrated boundary identity (`Lemma \ref{lemm:first-var}`:
   `boundaryMeanCurvature_add_newtonianPotential_eq`,
   `isVolumeConstrainedLiquidDropStationary_iff_eulerLagrange`,
   `integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq_of_stationary`,
   `integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq`)**:
   every volume-constrained stationary smooth domain satisfies
   `H_{∂Ω} + v_Ω = 2 P(Ω) / (3 |Ω|) + 5 D(Ω) / (3 |Ω|)` identically on `frontier Ω`, and
   integrating over `∂Ω` yields
   `∫_{∂Ω} H_{∂Ω} dσ + D^∂(Ω) = 2 P(Ω)² / (3 |Ω|) + 5 P(Ω) D(Ω) / (3 |Ω|)`.
4. **Strict mean-convexity and boundary connectedness (`Proposition \ref{prop:mean-convex}`:
   `isStrictlyMeanConvex_of_stationary_le`, `isConnected_compl_of_stationary_le`,
   `isConnected_frontier_iff_isConnected_of_stationary_le`,
   `isConnected_frontier_and_isStrictlyMeanConvex_of_stationary_le`)**:
   every stationary smooth domain of volume `|Ω| ≤ (4 / 3) * (10 / 3) ^ (1 / 2)` (`∈ (2.43, 2.44)`)
   satisfies `H_{∂Ω} > 0` unconditionally on `frontier Ω` and has connected exterior `Ωᶜ`, so
   `frontier Ω` is connected if and only if `Ω` is connected.

## Main declarations

* `Papers.arxiv_2401_04822.hasDerivAt_liquidDropEnergyReal_deformation`,
  `Papers.arxiv_2401_04822.deriv_liquidDropEnergyReal_deformation`,
  `Papers.arxiv_2401_04822.hasDerivAt_liquidDropEnergyReal_volume_rescaled`
* `Papers.arxiv_2401_04822.IsVolumeConstrainedLiquidDropStationary`,
  `Papers.arxiv_2401_04822.isVolumeConstrainedLiquidDropStationary_iff_volume_rescaled`,
  `Papers.arxiv_2401_04822.isVolumeConstrainedLiquidDropStationary_of_isLiquidDropMinimizer`
* `Papers.arxiv_2401_04822.volume_real_pos_of_mem_frontier`,
  `Papers.arxiv_2401_04822.boundaryMeanCurvature_add_newtonianPotential_eq`,
  `Papers.arxiv_2401_04822.isVolumeConstrainedLiquidDropStationary_iff_eulerLagrange`,
  and in `Papers.arxiv_2401_04822`:
  `integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq_of_stationary`,
  `integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq`
* `Papers.arxiv_2401_04822.isVolumeConstrainedLiquidDropStationary_empty`,
  `Papers.arxiv_2401_04822.isVolumeConstrainedLiquidDropStationary_closedBall`,
  `Papers.arxiv_2401_04822.not_isVolumeConstrainedLiquidDropStationary_annulus_of_le`,
  `Papers.arxiv_2401_04822.not_isVolumeConstrainedLiquidDropStationary_annulus`
* `Papers.arxiv_2401_04822.meanConvexThreshold_mem_Ioo`,
  `Papers.arxiv_2401_04822.isStrictlyMeanConvex_of_stationary_le`,
  `Papers.arxiv_2401_04822.isConnected_compl_of_stationary_le`,
  `Papers.arxiv_2401_04822.isConnected_frontier_iff_isConnected_of_stationary_le`,
  `Papers.arxiv_2401_04822.isConnected_frontier_and_isStrictlyMeanConvex_of_stationary_le`,
  `Papers.arxiv_2401_04822.not_isConnected_frontier_empty_stationary`,
  `Papers.arxiv_2401_04822.exists_disconnected_frontier_of_strictlyMeanConvex_small_volume`

## Source correspondence

* `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`:
  - Section `\ref{sec:first-var}` (lines 559–603), Lemma `\ref{lemm:first-var}` (lines 565–586):
    `hasDerivAt_liquidDropEnergyReal_deformation`,
    `hasDerivAt_liquidDropEnergyReal_volume_rescaled`, `IsVolumeConstrainedLiquidDropStationary`,
    `isVolumeConstrainedLiquidDropStationary_iff_volume_rescaled`,
    `isVolumeConstrainedLiquidDropStationary_of_isLiquidDropMinimizer`,
    `boundaryMeanCurvature_add_newtonianPotential_eq`,
    `isVolumeConstrainedLiquidDropStationary_iff_eulerLagrange`,
    `integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq_of_stationary`,
    `integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq`
  - Proposition `\ref{prop:mean-convex}` (lines 590–602):
    `meanConvexThreshold_mem_Ioo`, `isStrictlyMeanConvex_of_stationary_le`,
    `isConnected_compl_of_stationary_le`, `isConnected_frontier_iff_isConnected_of_stationary_le`,
    `isConnected_frontier_and_isStrictlyMeanConvex_of_stationary_le`,
    `not_isConnected_frontier_empty_stationary`,
    `exists_disconnected_frontier_of_strictlyMeanConvex_small_volume`

## Formalization notes

* **Missing connectedness hypothesis `IsConnected Ω` for boundary connectedness in Proposition
  `\ref{prop:mean-convex}`** (`Chodosh_Ruohoniemi_-_Liquid_Drop.tex`,
  lines 590–602):
  1. While the strict curvature inequality `H_{∂Ω} > 0` on `frontier Ω` (lines 594–599) and
     connectedness of the exterior complement `ℝ³ \ Ω` hold unconditionally for every compact
     smooth-boundary stationary set `Ω ⊆ ℝ³` with `|Ω| ≤ (4 / 3) * (10 / 3) ^ (1 / 2)`
     (`isStrictlyMeanConvex_of_stationary_le`, `isConnected_compl_of_stationary_le`), the empty set
     `Ω = ∅` satisfies `IsVolumeConstrainedLiquidDropStationary ∅` and `|∅| = 0 ≤ 2.43`, yet
     `frontier ∅ = ∅` is not connected (`not_isConnected_frontier_empty_stationary`).
  2. Line 601 claims purely topologically/geometrically that if `∂Ω` has more than one connected
     component then some component `Σ` bounds a bounded open component `Γ` of `ℝ³ \ Ω` (forcing a
     point of negative mean curvature on `Σ`). That deduction requires `Ω` itself to be connected:
     a union `Ω = B₁ ∪ B₂` of two strictly separated small closed balls in `ℝ³` has
     `0 < |Ω| ≤ (4 / 3) * (10 / 3) ^ (1 / 2)`, `H_{∂Ω} > 0` everywhere on `∂Ω`, and connected
     exterior `ℝ³ \ Ω` (zero bounded open components `Γ` of `ℝ³ \ Ω`), yet disconnected two-sphere
     boundary `∂Ω` (`exists_disconnected_frontier_of_strictlyMeanConvex_small_volume`). We
     therefore formalize both the unconditional equivalence
     `IsConnected (frontier Ω) ↔ IsConnected Ω`
     (`isConnected_frontier_iff_isConnected_of_stationary_le`) and the connected-droplet statement
     (`isConnected_frontier_and_isStrictlyMeanConvex_of_stationary_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04822

open Bornology Filter Function MeasureTheory Metric Module PaperLib.LiquidDrop Set TauCeti
  TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### 1. First Variation of `PaperLib.LiquidDrop.liquidDropEnergyReal` -/

section FirstVariationEnergy

private lemma volume_real_pos_of_nonempty
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    0 < volume.real Ω := by
  have hint_ne : (interior Ω).Nonempty := by
    by_contra hemp
    rw [← hΩ.closure_interior, not_nonempty_iff_eq_empty.mp hemp, closure_empty] at hne
    exact not_nonempty_empty hne
  have hpos : 0 < volume Ω :=
    (isOpen_interior.measure_pos volume hint_ne).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hΩ.isBounded.measure_lt_top.ne

/-- Every compact smooth-boundary domain `Ω ⊆ ℝ³` containing a boundary point `x ∈ frontier Ω` has
strictly positive enclosed Lebesgue volume `0 < volume.real Ω`. -/
theorem volume_real_pos_of_mem_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier Ω) :
    0 < volume.real Ω :=
  volume_real_pos_of_nonempty hΩ ⟨x, hΩ.frontier_subset hx⟩

private lemma perimeter_toReal_pos_of_nonempty
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty) :
    0 < (TauCeti.perimeter volume ⊤ Ω).toReal := by
  have hV_pos : 0 < volume.real Ω := volume_real_pos_of_nonempty hΩ hne
  have hBP_pos : 0 < ballPerimeterOfVolume (volume.real Ω) := by
    rw [ballPerimeterOfVolume_def, max_eq_left hV_pos.le]
    positivity
  have hP_fin : TauCeti.perimeter volume ⊤ Ω ≠ ⊤ := by
    rw [perimeter_eq_surfaceMeasure (by decide) hΩ]
    exact (surfaceMeasure_lt_top (by decide) hΩ.isSmoothBoundedDomain_interior).ne
  have hP_le := ballPerimeterOfVolume_le_perimeter
    hΩ.isClosed.measurableSet.nullMeasurableSet hΩ.isBounded.measure_lt_top.ne
  exact hBP_pos.trans_le ((ENNReal.ofReal_le_iff_le_toReal hP_fin).mp hP_le)

private lemma eventually_perimeter_deformation_ne_top
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 2 X) :
    ∀ᶠ t : ℝ in 𝓝 0, TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω) ≠ ⊤ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ ↦ by simp
  · have hd := hasDerivAt_perimeter_toReal_deformation (by decide) hΩ hX
    have h0_pos : 0 < (TauCeti.perimeter volume ⊤ ((fun x ↦ x + (0 : ℝ) • X x) '' Ω)).toReal := by
      simpa using perimeter_toReal_pos_of_nonempty hΩ hne
    filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds h0_pos)] with t ht_pos htop
    have ht_pos' : 0 < (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal := ht_pos
    rw [htop, ENNReal.toReal_top] at ht_pos'
    exact lt_irrefl 0 ht_pos'

private lemma coulombEnergy_deformation_ne_top
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : Continuous X) (t : ℝ) :
    coulombEnergy ((fun x ↦ x + t • X x) '' Ω) ≠ ⊤ := by
  have hcpt : IsCompact ((fun x ↦ x + t • X x) '' Ω) :=
    hΩ.isCompact.image (continuous_id'.add (hX.const_smul t))
  exact coulombEnergy_ne_top hcpt.isClosed.measurableSet.nullMeasurableSet
    hcpt.isBounded.measure_lt_top.ne

private lemma integrable_boundaryMeanCurvature_mul_inner_three
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : Continuous X) :
    Integrable (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure (interior Ω)) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension (by decide) hΩ.isSmoothBoundedDomain_interior
  have hcont : Continuous (fun x ↦ ⟪X x, N x⟫_ℝ) := hX.inner hN_cd.continuous
  have hcpt : IsCompact (frontier (interior Ω)) := by
    rw [hΩ.frontier_interior]
    exact hΩ.isCompact.of_isClosed_subset isClosed_frontier hΩ.frontier_subset
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  have haesm : AEStronglyMeasurable (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, N x⟫_ℝ)
      (surfaceMeasure (interior Ω)) :=
    (integrable_boundaryMeanCurvature (by decide) hΩ).aestronglyMeasurable.mul
      hcont.aestronglyMeasurable
  refine (((integrable_boundaryMeanCurvature (by decide) hΩ).norm.mul_const (max C 0)).mono'
    haesm ?_).congr ?_
  · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (abs_nonneg _)
  · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [hN_eq x hx]

/-- **First Variation of the Three-Dimensional Gamow Liquid-Drop Energy**: for any compact
smooth-boundary domain `Ω ⊆ ℝ³` and any `C²` ambient vector field `X : ℝ³ → ℝ³`,
`t ↦ liquidDropEnergyReal ((fun x ↦ x + t • X x) '' Ω)` has derivative
`∫ x, (boundaryMeanCurvature Ω x + newtonianPotential Ω x) * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ`
`∂surfaceMeasure (interior Ω)` at `t = 0`. -/
theorem hasDerivAt_liquidDropEnergyReal_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 2 X) :
    HasDerivAt (fun t : ℝ ↦ liquidDropEnergyReal ((fun x ↦ x + t • X x) '' Ω))
      (∫ x, (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) 0 := by
  have hd_P := hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature (by decide) hΩ hX
  have hd_D := hasDerivAt_coulombEnergyReal_deformation hΩ (hX.of_le (by norm_num))
  have hint_H := integrable_boundaryMeanCurvature_mul_inner_three hΩ hX.continuous
  have hint_V :=
    integrable_newtonianPotential_mul_inner_surfaceMeasure hΩ hX.continuous.continuousOn
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal +
        coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω))
      (∫ x, (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) 0 := by
    refine (hd_P.add hd_D).congr_deriv ?_
    rw [← integral_add hint_H hint_V]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (add_mul _ _ _).symm)
  refine hd_sum.congr_of_eventuallyEq ?_
  filter_upwards [eventually_perimeter_deformation_ne_top hΩ hX] with t hP_t
  exact liquidDropEnergyReal_eq_add hP_t (coulombEnergy_deformation_ne_top hΩ hX.continuous t)

/-- Derivative form of `hasDerivAt_liquidDropEnergyReal_deformation`. -/
theorem deriv_liquidDropEnergyReal_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 2 X) :
    deriv (fun t : ℝ ↦ liquidDropEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0 =
      ∫ x, (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) :=
  (hasDerivAt_liquidDropEnergyReal_deformation hΩ hX).deriv

/-- **First Variation of `liquidDropEnergyReal` Along Volume-Fixing Rescaled Deformations**: for any
nonempty compact smooth-boundary domain `Ω ⊆ ℝ³` and `C²` vector field `X : ℝ³ → ℝ³`, the exact
volume-preserving rescaled family
`t ↦ (|Ω| / |(x ↦ x + t • X x) '' Ω|) ^ (1 / 3) • ((x ↦ x + t • X x) '' Ω)`
is differentiable at `t = 0` with explicit boundary-integral derivative. -/
theorem hasDerivAt_liquidDropEnergyReal_volume_rescaled
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) (hne : Ω.Nonempty)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 2 X) :
    HasDerivAt
      (fun t : ℝ ↦ liquidDropEnergyReal
        ((volume.real Ω / volume.real ((fun x ↦ x + t • X x) '' Ω)) ^ (1 / 3 : ℝ) •
          ((fun x ↦ x + t • X x) '' Ω)))
      (-((2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
            5 * coulombEnergyReal Ω / (3 * volume.real Ω)) *
          ∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) +
        ∫ x, (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
          ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) 0 := by
  let V₀ : ℝ := volume.real Ω
  have hV₀_pos : 0 < V₀ := volume_real_pos_of_nonempty hΩ hne
  let Φ_X : ℝ := ∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)
  let v : ℝ → ℝ := fun t ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)
  have hv0 : v 0 = V₀ := by simp [v, V₀]
  have hv_hd : HasDerivAt v Φ_X 0 :=
    hasDerivAt_volume_real_deformation_eq_boundary_integral (by decide) hΩ (hX.of_le (by norm_num))
  let q : ℝ → ℝ := fun t ↦ V₀ / v t
  have hq0 : q 0 = 1 := by simp [q, hv0, hV₀_pos.ne']
  have hq_hd : HasDerivAt q (-Φ_X / V₀) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) V₀).div hv_hd (hv0 ▸ hV₀_pos.ne')).congr_deriv ?_
    rw [hv0]
    field_simp [hV₀_pos.ne']
    ring
  let η : ℝ → ℝ := fun t ↦ q t ^ (1 / 3 : ℝ)
  have hη0 : η 0 = 1 := by simp [η, hq0]
  have hη_hd : HasDerivAt η (-Φ_X / (3 * V₀)) 0 := by
    refine (hq_hd.rpow_const (Or.inl (hq0 ▸ one_ne_zero))).congr_deriv ?_
    rw [hq0]
    norm_num
    ring
  have hη2_hd : HasDerivAt (fun t ↦ η t ^ 2) (2 * (-Φ_X / (3 * V₀))) 0 := by
    refine (hη_hd.pow 2).congr_deriv ?_
    rw [hη0]
    ring
  have hd_P := hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature (by decide) hΩ hX
  have hd_P_scaled := hη2_hd.fun_mul hd_P
  have h0_img : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x + (0 : ℝ) • X x) '' Ω) = Ω := by simp
  rw [h0_img, hη0, one_pow, one_mul] at hd_P_scaled
  have hd_D_scaled := hasDerivAt_coulombEnergyReal_smul_deformation hΩ (hX.of_le (by norm_num))
    hη0 hη_hd
  have hint_H := integrable_boundaryMeanCurvature_mul_inner_three hΩ hX.continuous
  have hint_V :=
    integrable_newtonianPotential_mul_inner_surfaceMeasure hΩ hX.continuous.continuousOn
  have hη_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < η t :=
    hη_hd.continuousAt.eventually (Ioi_mem_nhds (by rw [hη0]; exact zero_lt_one))
  refine ((hd_P_scaled.add hd_D_scaled).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hsplit :
        (∫ x, (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
          ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) =
        (∫ x, boundaryMeanCurvature Ω x *
          ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) +
        ∫ x, newtonianPotential Ω x *
          ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
      rw [← integral_add hint_H hint_V]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ add_mul _ _ _)
    rw [hsplit]
    dsimp only [V₀, Φ_X]
    ring
  · filter_upwards [hη_pos, eventually_perimeter_deformation_ne_top hΩ hX] with t ht_pos hP_t
    have hsmul := liquidDropEnergyReal_smul (E := EuclideanSpace ℝ (Fin 3)) ht_pos hP_t
      (coulombEnergy_deformation_ne_top hΩ hX.continuous t)
    rw [finrank_euclideanSpace_fin] at hsmul
    norm_num at hsmul
    rw [Pi.add_apply, hsmul, coulombEnergyReal_smul (E := EuclideanSpace ℝ (Fin 3)) ht_pos,
      finrank_euclideanSpace_fin]

end FirstVariationEnergy

/-! ### 2. Volume-Constrained Stationarity, Euler–Lagrange Equation, and Minimizer Theorem -/

section StationarityAndEulerLagrange

/-- A subset `Ω ⊆ ℝ³` is **volume-constrained liquid-drop stationary** if `Ω` is a compact
smooth-boundary domain (`IsCompactSmoothDomain Ω`) whose Gamow liquid-drop energy
`liquidDropEnergyReal` has vanishing first variation along every smooth ambient deformation
`X ∈ C^∞(ℝ³, ℝ³)` that preserves enclosed volume to first order. -/
def IsVolumeConstrainedLiquidDropStationary
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  TauCeti.PDE.IsCompactSmoothDomain Ω ∧
    ∀ X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ X →
      deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 →
      deriv (fun t : ℝ ↦
        liquidDropEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0 = 0

/-- Definitional unfolding of `IsVolumeConstrainedLiquidDropStationary`. -/
theorem isVolumeConstrainedLiquidDropStationary_def
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsVolumeConstrainedLiquidDropStationary Ω ↔
      TauCeti.PDE.IsCompactSmoothDomain Ω ∧
        ∀ X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ X →
          deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 →
          deriv (fun t : ℝ ↦
            liquidDropEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 := by
  rw [IsVolumeConstrainedLiquidDropStationary]

/-- Equivalence unfolding `IsVolumeConstrainedLiquidDropStationary`. -/
@[simp, grind =]
theorem isVolumeConstrainedLiquidDropStationary_iff
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsVolumeConstrainedLiquidDropStationary Ω ↔
      TauCeti.PDE.IsCompactSmoothDomain Ω ∧
        ∀ X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ X →
          deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 →
          deriv (fun t : ℝ ↦
            liquidDropEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 :=
  isVolumeConstrainedLiquidDropStationary_def Ω

private lemma integral_inner_self_boundaryOutwardUnitNormal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ x, ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) =
      3 * volume.real Ω := by
  have hgg := gaussGreen_outward (by decide) hΩ isOpen_univ (subset_univ _)
    (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (id : EuclideanSpace ℝ (Fin 3) → _) univ)
  rw [← hΩ.surfaceMeasure_interior] at hgg
  have hdiv_id : ∀ x : EuclideanSpace ℝ (Fin 3), divVec id x = 3 := fun x ↦ by
    rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three,
      fderiv_id]
    simp only [ContinuousLinearMap.coe_id', id_eq, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1, one_pow]
    norm_num
  simp only [id_eq] at hgg
  rw [← hgg]
  simp_rw [hdiv_id]
  rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Volume-Constrained Euler–Lagrange Equation**: if `Ω ⊆ ℝ³` is a
compact smooth-boundary domain that is stationary for `liquidDropEnergyReal` under
volume-preserving variations (`IsVolumeConstrainedLiquidDropStationary Ω`), then
`boundaryMeanCurvature Ω x + newtonianPotential Ω x =`
`2 * (perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +`
`5 * coulombEnergyReal Ω / (3 * volume.real Ω)`
for every `x ∈ frontier Ω`. -/
theorem boundaryMeanCurvature_add_newtonianPotential_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsVolumeConstrainedLiquidDropStationary Ω) :
    ∀ x ∈ frontier Ω,
      TauCeti.PDE.boundaryMeanCurvature Ω x + newtonianPotential Ω x =
        2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
          5 * coulombEnergyReal Ω / (3 * volume.real Ω) := by
  rcases hΩ with ⟨hΩ_dom, hstat⟩
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ boundaryMeanCurvature Ω x + newtonianPotential Ω x
  have hg_cont : ContinuousOn g (frontier Ω) :=
    (continuousOn_boundaryMeanCurvature (by decide) hΩ_dom).add
      (continuous_newtonianPotential hΩ_dom.isBounded.measure_lt_top.ne).continuousOn
  have hg_int : Integrable g (surfaceMeasure (interior Ω)) :=
    (integrable_boundaryMeanCurvature (by decide) hΩ_dom).add
      (integrable_newtonianPotential_surfaceMeasure hΩ_dom)
  obtain ⟨c, hc⟩ := exists_const_on_frontier_of_integral_mul_inner_eq_zero (by decide) hΩ_dom
    hg_cont hg_int fun X hX hflux ↦ by
      have hvol0 : deriv (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) 0 = 0 := by
        rw [(hasDerivAt_volume_real_deformation_eq_boundary_integral (by decide) hΩ_dom
          (hX.of_le (by simp))).deriv, hflux]
      have hE0 := hstat X hX hvol0
      rwa [deriv_liquidDropEnergyReal_deformation hΩ_dom (hX.of_le (by simp))] at hE0
  intro x hx
  have hV_pos : 0 < volume.real Ω := volume_real_pos_of_mem_frontier hΩ_dom hx
  have hint_H := integrable_boundaryMeanCurvature_mul_inner_three hΩ_dom continuous_id'
  have hint_V :=
    integrable_newtonianPotential_mul_inner_surfaceMeasure hΩ_dom continuous_id'.continuousOn
  have hlhs : (∫ y, g y * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure (interior Ω)) =
      2 * (TauCeti.perimeter volume ⊤ Ω).toReal + 5 * coulombEnergyReal Ω := by
    have hsplit : (fun y ↦ g y * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ) =
        fun y ↦ boundaryMeanCurvature Ω y * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ +
          newtonianPotential Ω y * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ :=
      funext fun y ↦ add_mul _ _ _
    rw [hsplit, integral_add hint_H hint_V,
      integral_boundaryMeanCurvature_mul_inner_self (by decide) hΩ_dom,
      integral_newtonianPotential_mul_inner_self hΩ_dom,
      perimeter_eq_surfaceMeasure (by decide) hΩ_dom, Measure.real_def]
    norm_num
  have hrhs : (∫ y, g y * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ ∂surfaceMeasure (interior Ω)) =
      c * (3 * volume.real Ω) := by
    have hae : (fun y ↦ g y * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ)
        =ᵐ[surfaceMeasure (interior Ω)] fun y ↦ c * ⟪y, boundaryOutwardUnitNormal Ω y⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with y hy
      rw [hc y (hΩ_dom.frontier_interior ▸ hy)]
    rw [integral_congr_ae hae, integral_const_mul,
      integral_inner_self_boundaryOutwardUnitNormal hΩ_dom]
  have hc_val : c = 2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
      5 * coulombEnergyReal Ω / (3 * volume.real Ω) := by
    have heq := hlhs.symm.trans hrhs
    field_simp [hV_pos.ne'] at heq ⊢
    linarith
  exact (hc x hx).trans hc_val

/-- **Two-Way Euler–Lagrange Characterization of Volume-Constrained Liquid-Drop Stationarity**:
`Ω ⊆ ℝ³` satisfies `IsVolumeConstrainedLiquidDropStationary Ω` if and only if `Ω` is a compact
smooth-boundary domain satisfying
`boundaryMeanCurvature Ω x + newtonianPotential Ω x =`
`2 * (perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +`
`5 * coulombEnergyReal Ω / (3 * volume.real Ω)`
everywhere on `frontier Ω`. -/
theorem isVolumeConstrainedLiquidDropStationary_iff_eulerLagrange
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsVolumeConstrainedLiquidDropStationary Ω ↔
      TauCeti.PDE.IsCompactSmoothDomain Ω ∧
        ∀ x ∈ frontier Ω,
          TauCeti.PDE.boundaryMeanCurvature Ω x + newtonianPotential Ω x =
            2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
              5 * coulombEnergyReal Ω / (3 * volume.real Ω) := by
  refine ⟨fun h ↦ ⟨h.1, boundaryMeanCurvature_add_newtonianPotential_eq h⟩,
    fun ⟨hΩ, hEL⟩ ↦ ⟨hΩ, fun X hX hvol0 ↦ ?_⟩⟩
  rw [(hasDerivAt_volume_real_deformation_eq_boundary_integral (by decide) hΩ
    (hX.of_le (by simp))).deriv] at hvol0
  let c : ℝ := 2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
    5 * coulombEnergyReal Ω / (3 * volume.real Ω)
  have hae : (fun x ↦ (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
      ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
      fun x ↦ c * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [hEL x (hΩ.frontier_interior ▸ hx)]
  rw [deriv_liquidDropEnergyReal_deformation hΩ (hX.of_le (by simp)),
    integral_congr_ae hae, integral_const_mul, hvol0, mul_zero]

/-- **Equivalence with Exact Volume-Fixing Rescaled Ambient Variations**: on any nonempty subset
`Ω ⊆ ℝ³`, `IsVolumeConstrainedLiquidDropStationary Ω` holds if and only if `Ω` is a compact
smooth-boundary domain and every smooth vector field `X ∈ C^∞(ℝ³, ℝ³)` has zero first variation
along the volume-fixing rescaled family
`t ↦ (|Ω| / |(x ↦ x + t • X x) '' Ω|) ^ (1 / 3) • ((x ↦ x + t • X x) '' Ω)`. -/
theorem isVolumeConstrainedLiquidDropStationary_iff_volume_rescaled
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hne : Ω.Nonempty) :
    IsVolumeConstrainedLiquidDropStationary Ω ↔
      TauCeti.PDE.IsCompactSmoothDomain Ω ∧
        ∀ X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ X →
          deriv (fun t : ℝ ↦ liquidDropEnergyReal
            ((volume.real Ω / volume.real ((fun x ↦ x + t • X x) '' Ω)) ^ (1 / 3 : ℝ) •
              ((fun x ↦ x + t • X x) '' Ω))) 0 = 0 := by
  refine ⟨fun hstat ↦ ⟨hstat.1, fun X hX ↦ ?_⟩, fun ⟨hΩ, hresc⟩ ↦ ⟨hΩ, fun X hX hvol0 ↦ ?_⟩⟩
  · have hEL := boundaryMeanCurvature_add_newtonianPotential_eq hstat
    let c : ℝ := 2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
      5 * coulombEnergyReal Ω / (3 * volume.real Ω)
    have hae : (fun x ↦ (boundaryMeanCurvature Ω x + newtonianPotential Ω x) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
        fun x ↦ c * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ := by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      rw [hEL x (hstat.1.frontier_interior ▸ hx)]
    rw [(hasDerivAt_liquidDropEnergyReal_volume_rescaled hstat.1 hne (hX.of_le (by simp))).deriv,
      integral_congr_ae hae, integral_const_mul]
    dsimp only [c]
    ring
  · have hd := (hasDerivAt_liquidDropEnergyReal_volume_rescaled hΩ hne (hX.of_le (by simp))).deriv
    rw [hresc X hX] at hd
    rw [(hasDerivAt_volume_real_deformation_eq_boundary_integral (by decide) hΩ
      (hX.of_le (by simp))).deriv] at hvol0
    rw [hvol0, mul_zero, neg_zero, zero_add] at hd
    rw [deriv_liquidDropEnergyReal_deformation hΩ (hX.of_le (by simp))]
    exact hd.symm

/-- **Stationarity of Smooth Liquid-Drop Minimizers**: every compact smooth-boundary domain
`Ω ⊆ ℝ³` minimizing `liquidDropEnergy` at volume `V` (`IsLiquidDropMinimizer V Ω`)
is volume-constrained liquid-drop stationary (`IsVolumeConstrainedLiquidDropStationary Ω`). -/
theorem isVolumeConstrainedLiquidDropStationary_of_isLiquidDropMinimizer
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hmin : IsLiquidDropMinimizer V Ω) :
    IsVolumeConstrainedLiquidDropStationary Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨hΩ, fun _ _ _ ↦ by simp⟩
  · rw [isVolumeConstrainedLiquidDropStationary_iff_volume_rescaled hne]
    refine ⟨hΩ, fun X hX ↦ ?_⟩
    let V₀ : ℝ := volume.real Ω
    have hV₀_pos : 0 < V₀ := volume_real_pos_of_nonempty hΩ hne
    have hΩ_vol_fin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
    have hofReal_V₀ : ENNReal.ofReal V₀ = volume Ω := ENNReal.ofReal_toReal hΩ_vol_fin
    let Ω_t : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun t ↦ (fun x ↦ x + t • X x) '' Ω
    let η : ℝ → ℝ := fun t ↦ (V₀ / volume.real (Ω_t t)) ^ (1 / 3 : ℝ)
    let f : ℝ → ℝ := fun t ↦ liquidDropEnergyReal (η t • Ω_t t)
    have hf0 : f 0 = liquidDropEnergyReal Ω := by
      dsimp only [f, η, Ω_t]
      simp [V₀, hV₀_pos.ne']
    have hv_cont : ContinuousAt (fun t ↦ volume.real (Ω_t t)) 0 :=
      (hasDerivAt_volume_real_deformation hΩ (hX.of_le (by simp))).continuousAt
    have hv_pos_ev : ∀ᶠ t : ℝ in 𝓝 0, 0 < volume.real (Ω_t t) :=
      hv_cont.eventually (Ioi_mem_nhds (by simpa [Ω_t, V₀] using hV₀_pos))
    have hE_Ω_fin : liquidDropEnergy Ω ≠ ⊤ := (isLiquidDropMinimizer_iff_real.mp hmin).2.2.1
    have hmin_loc : IsLocalMin f 0 := by
      filter_upwards [hv_pos_ev,
        eventually_perimeter_deformation_ne_top hΩ (hX.of_le (by simp))] with t hvt_pos hP_t
      have hη_pos : 0 < η t := Real.rpow_pos_of_pos (div_pos hV₀_pos hvt_pos) _
      have hcpt_t : IsCompact (Ω_t t) :=
        hΩ.isCompact.image (continuous_id'.add (hX.continuous.const_smul t))
      have hm_resc : MeasurableSet (η t • Ω_t t) :=
        measurableSet_smul_of_pos hη_pos hcpt_t.isClosed.measurableSet
      have hη_cube : η t ^ 3 = V₀ / volume.real (Ω_t t) := by
        dsimp only [η]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hV₀_pos.le hvt_pos.le)]
        norm_num
      have hvol_resc : volume (η t • Ω_t t) = ENNReal.ofReal V := by
        rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hη_pos.le,
          finrank_euclideanSpace_fin, hη_cube,
          ← ENNReal.ofReal_toReal hcpt_t.isBounded.measure_lt_top.ne, ← measureReal_def,
          ← ENNReal.ofReal_mul (div_nonneg hV₀_pos.le hvt_pos.le), div_mul_cancel₀ _ hvt_pos.ne',
          hofReal_V₀, hmin.2.1]
      have hE_t_fin : liquidDropEnergy (η t • Ω_t t) ≠ ⊤ := by
        rw [liquidDropEnergy_smul hη_pos]
        exact ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_t,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (coulombEnergy_deformation_ne_top hΩ hX.continuous t)⟩
      have hle_enn := hmin.le_liquidDropEnergy hm_resc.nullMeasurableSet hvol_resc
      rw [hf0]
      exact (ENNReal.toReal_le_toReal hE_Ω_fin hE_t_fin).mpr hle_enn
    exact hmin_loc.deriv_eq_zero

/-- **Integrated Boundary Euler–Lagrange Identity for Stationary Domains**: for any nonempty
volume-constrained liquid-drop stationary domain `Ω ⊆ ℝ³`,
`∫_{∂Ω} H_{∂Ω} dσ + D^∂(Ω) = 2 P(Ω)² / (3 |Ω|) + 5 P(Ω) D(Ω) / (3 |Ω|)`. -/
theorem integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq_of_stationary
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsVolumeConstrainedLiquidDropStationary Ω) (hne : Ω.Nonempty) :
    ∫ x, TauCeti.PDE.boundaryMeanCurvature Ω x ∂TauCeti.PDE.surfaceMeasure (interior Ω) +
        boundaryCoulombInteraction Ω =
      2 * (TauCeti.perimeter volume ⊤ Ω).toReal ^ 2 / (3 * volume.real Ω) +
        5 * (TauCeti.perimeter volume ⊤ Ω).toReal * coulombEnergyReal Ω /
          (3 * volume.real Ω) := by
  let σ := surfaceMeasure (interior Ω)
  have : IsFiniteMeasure σ :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.1.isSmoothBoundedDomain_interior
  have hV_pos : 0 < volume.real Ω := volume_real_pos_of_nonempty hΩ.1 hne
  have hv_int : Integrable (newtonianPotential Ω) σ :=
    integrable_newtonianPotential_surfaceMeasure hΩ.1
  have hH_int := integrable_boundaryMeanCurvature (by decide) hΩ.1
  let c : ℝ := 2 * (TauCeti.perimeter volume ⊤ Ω).toReal / (3 * volume.real Ω) +
    5 * coulombEnergyReal Ω / (3 * volume.real Ω)
  have hae : (fun x ↦ boundaryMeanCurvature Ω x + newtonianPotential Ω x) =ᵐ[σ] fun _ ↦ c := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    exact boundaryMeanCurvature_add_newtonianPotential_eq hΩ x (hΩ.1.frontier_interior ▸ hx)
  rw [boundaryCoulombInteraction_def, ← integral_add hH_int hv_int, integral_congr_ae hae,
    integral_const, smul_eq_mul, Measure.real_def,
    ← perimeter_eq_surfaceMeasure (by decide) hΩ.1]
  dsimp only [c]
  field_simp [hV_pos.ne']

/-- **Integrated Boundary Euler–Lagrange Identity for Smooth Liquid-Drop Minimizers**: for any
nonempty compact smooth-boundary domain `Ω ⊆ ℝ³` minimizing `liquidDropEnergy` at volume
`V`, `∫_{∂Ω} H_{∂Ω} dσ + D^∂(Ω) = 2 P(Ω)² / (3 |Ω|) + 5 P(Ω) D(Ω) / (3 |Ω|)`. -/
theorem integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq
    {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hne : Ω.Nonempty)
    (hmin : IsLiquidDropMinimizer V Ω) :
    ∫ x, TauCeti.PDE.boundaryMeanCurvature Ω x ∂TauCeti.PDE.surfaceMeasure (interior Ω) +
        boundaryCoulombInteraction Ω =
      2 * (TauCeti.perimeter volume ⊤ Ω).toReal ^ 2 / (3 * volume.real Ω) +
        5 * (TauCeti.perimeter volume ⊤ Ω).toReal * coulombEnergyReal Ω /
          (3 * volume.real Ω) :=
  integral_boundaryMeanCurvature_add_boundaryCoulombInteraction_eq_of_stationary
    (isVolumeConstrainedLiquidDropStationary_of_isLiquidDropMinimizer hΩ hmin) hne

end StationarityAndEulerLagrange

/-! ### 3. Positive and Negative Stationarity Witnesses -/

section StationarityWitnesses

/-- Empty-set witness: `∅ ⊆ ℝ³` satisfies `IsVolumeConstrainedLiquidDropStationary ∅`. -/
theorem isVolumeConstrainedLiquidDropStationary_empty :
    IsVolumeConstrainedLiquidDropStationary (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  ⟨isCompactSmoothDomain_empty, fun _ _ _ ↦ by simp⟩

/-- **Positive Witness for `IsVolumeConstrainedLiquidDropStationary`**: every positive-radius
closed Euclidean ball `closedBall c R` in `ℝ³` (`0 < R`) satisfies the volume-constrained
liquid-drop Euler–Lagrange equation `2 / R + 4 * π / 3 * R ^ 2 = 2 * P / (3 * V) + 5 * D / (3 * V)`,
and hence is volume-constrained liquid-drop stationary. -/
theorem isVolumeConstrainedLiquidDropStationary_closedBall
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    IsVolumeConstrainedLiquidDropStationary (closedBall c R) := by
  rw [isVolumeConstrainedLiquidDropStationary_iff_eulerLagrange]
  refine ⟨isCompactSmoothDomain_closedBall c hR, fun x hx ↦ ?_⟩
  rw [frontier_closedBall_eq_sphere (by decide) c hR] at hx
  have hnorm : ‖x - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx
  have hH : boundaryMeanCurvature (closedBall c R) x = 2 / R := by
    rw [boundaryMeanCurvature_closedBall (by decide) c hR hx]
    norm_num
  have hv : newtonianPotential (closedBall c R) x = 4 * Real.pi / 3 * R ^ 2 := by
    rw [newtonianPotential_closedBall_of_le hR.le hnorm.le, hnorm]
    ring
  have hvol : volume.real (closedBall c R) = 4 * Real.pi / 3 * R ^ 3 := by
    rw [measureReal_def, measure_congr (closedBall_ae_eq_ball_fin_three c R),
      volume_ball_fin_three_of_nonneg c hR.le, ENNReal.toReal_ofReal (by positivity)]
  have hP : (TauCeti.perimeter volume ⊤ (closedBall c R)).toReal = 4 * Real.pi * R ^ 2 := by
    rw [perimeter_closedBall_fin_three c hR.le, ENNReal.toReal_ofReal (by positivity)]
  have hD : coulombEnergyReal (closedBall c R) = 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
    rw [coulombEnergyReal_def, coulombEnergy_closedBall c hR.le,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hH, hv, hvol, hP, hD]
  field_simp [hR.ne', Real.pi_ne_zero]
  ring

/-- **Negative Witness Family for `IsVolumeConstrainedLiquidDropStationary`**: any concentric
spherical shell `closedBall c r₂ \ ball c r₁` (`0 < r₁ < r₂`) in `ℝ³` with `π * r₁ * r₂ ^ 2 ≤ 1`
fails `IsVolumeConstrainedLiquidDropStationary` because `H_{∂Ω} + v_Ω < 0` on the inner sphere
`sphere c r₁` while `H_{∂Ω} + v_Ω > 0` on the outer sphere `sphere c r₂`. -/
theorem not_isVolumeConstrainedLiquidDropStationary_annulus_of_le
    (c : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hsmall : Real.pi * r₁ * r₂ ^ 2 ≤ 1) :
    ¬ IsVolumeConstrainedLiquidDropStationary (closedBall c r₂ \ ball c r₁) := by
  rw [isVolumeConstrainedLiquidDropStationary_iff_eulerLagrange]
  rintro ⟨-, hEL⟩
  let Ω := closedBall c r₂ \ ball c r₁
  have hr₂ : 0 < r₂ := hr₁.trans hr
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₁ : EuclideanSpace ℝ (Fin 3) := c + r₁ • e₀
  let x₂ : EuclideanSpace ℝ (Fin 3) := c + r₂ • e₀
  have hx₁_sph : x₁ ∈ sphere c r₁ := by
    simp [x₁, norm_smul, Real.norm_of_nonneg hr₁.le, he₀]
  have hx₂_sph : x₂ ∈ sphere c r₂ := by
    simp [x₂, norm_smul, Real.norm_of_nonneg hr₂.le, he₀]
  have h1 := hEL x₁ (by rw [frontier_annulus c hr₁ hr]; exact Or.inr hx₁_sph)
  have h2 := hEL x₂ (by rw [frontier_annulus c hr₁ hr]; exact Or.inl hx₂_sph)
  have hH₁ : boundaryMeanCurvature Ω x₁ = -2 / r₁ := by
    rw [boundaryMeanCurvature_annulus_inner (by decide) c hr₁ hr hx₁_sph]
    norm_num
  have hH₂ : boundaryMeanCurvature Ω x₂ = 2 / r₂ := by
    rw [boundaryMeanCurvature_annulus_outer (by decide) c hr₁ hr hx₂_sph]
    norm_num
  have hv₁_le : newtonianPotential Ω x₁ < 2 * Real.pi * r₂ ^ 2 := by
    have hmono : newtonianPotential Ω x₁ ≤ newtonianPotential (closedBall c r₂) x₁ := by
      rw [newtonianPotential_def, newtonianPotential_def]
      exact setIntegral_mono_set
        (integrableOn_inv_norm_sub_of_volume_ne_top
          isClosed_closedBall.measurableSet.nullMeasurableSet
          isBounded_closedBall.measure_lt_top.ne x₁)
        (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
        (Eventually.of_forall sdiff_subset)
    have hnorm₁ : ‖x₁ - c‖ = r₁ := by simpa [mem_sphere, dist_eq_norm] using hx₁_sph
    have hball_val : newtonianPotential (closedBall c r₂) x₁ =
        2 * Real.pi * r₂ ^ 2 - 2 * Real.pi / 3 * r₁ ^ 2 := by
      rw [newtonianPotential_closedBall_of_le hr₂.le (hnorm₁ ▸ hr.le), hnorm₁]
    have hsub_pos : 0 < 2 * Real.pi / 3 * r₁ ^ 2 := by positivity
    linarith
  have hsum₁_neg : boundaryMeanCurvature Ω x₁ + newtonianPotential Ω x₁ < 0 := by
    have hle_div : 2 * Real.pi * r₂ ^ 2 ≤ 2 / r₁ := (le_div_iff₀ hr₁).mpr (by linarith)
    rw [hH₁, neg_div]
    linarith
  have hsum₂_pos : 0 < boundaryMeanCurvature Ω x₂ + newtonianPotential Ω x₂ := by
    have h2pos : 0 < 2 / r₂ := div_pos zero_lt_two hr₂
    linarith [newtonianPotential_nonneg Ω x₂]
  dsimp only [Ω] at hsum₁_neg hsum₂_pos
  linarith [h1.trans h2.symm]

/-- Explicit parameter-free negative witness: `closedBall 0 1 \ ball 0 (1 / 4) ⊆ ℝ³` is a nonempty
compact smooth-boundary domain failing `IsVolumeConstrainedLiquidDropStationary`. -/
theorem not_isVolumeConstrainedLiquidDropStationary_annulus :
    ¬ IsVolumeConstrainedLiquidDropStationary
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ball 0 (1 / 4)) := by
  refine not_isVolumeConstrainedLiquidDropStationary_annulus_of_le 0
    (by norm_num) (by norm_num) ?_
  linarith [Real.pi_lt_four]

end StationarityWitnesses

/-! ### 4. Strict Mean-Convexity and Boundary Connectedness -/

section StrictMeanConvexity

private lemma rpow_ten_thirds_sq : ((10 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 10 / 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10 / 3)]
  norm_num

/-- Numerical enclosure `(4 / 3) * (10 / 3) ^ (1 / 2) ∈ (2.43, 2.44)` for the small-volume
mean-convexity threshold. -/
theorem meanConvexThreshold_mem_Ioo :
    (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ) ∈ Set.Ioo (2.43 : ℝ) 2.44 := by
  have hpos : 0 < (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hsq : ((4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 160 / 27 := by
    rw [mul_pow, rpow_ten_thirds_sq]
    norm_num
  refine ⟨?_, ?_⟩
  · exact (sq_lt_sq₀ (by norm_num) hpos.le).mp (by rw [hsq]; norm_num)
  · exact (sq_lt_sq₀ hpos.le (by norm_num)).mp (by rw [hsq]; norm_num)

/-- **Unconditional Strict Mean-Convexity below the Small-Volume Threshold**: every
volume-constrained liquid-drop stationary smooth domain `Ω ⊆ ℝ³` of volume
`volume.real Ω ≤ (4 / 3) * (10 / 3) ^ (1 / 2)` satisfies `IsStrictlyMeanConvex Ω`
(`0 < boundaryMeanCurvature Ω x` for every `x ∈ frontier Ω`). -/
theorem isStrictlyMeanConvex_of_stationary_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsVolumeConstrainedLiquidDropStationary Ω)
    (hV : volume.real Ω ≤ (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ)) :
    TauCeti.PDE.IsStrictlyMeanConvex Ω := by
  rw [isStrictlyMeanConvex_iff]
  intro x hx
  have hne : Ω.Nonempty := ⟨x, hΩ.1.frontier_subset hx⟩
  let V : ℝ := volume.real Ω
  let P : ℝ := (TauCeti.perimeter volume ⊤ Ω).toReal
  let D : ℝ := coulombEnergyReal Ω
  let R : ℝ := ballRadiusOfVolume V
  have hV_pos : 0 < V := volume_real_pos_of_mem_frontier hΩ.1 hx
  have hP_pos : 0 < P := perimeter_toReal_pos_of_nonempty hΩ.1 hne
  have hR_nn : 0 ≤ R := ballRadiusOfVolume_nonneg V
  have hEL : boundaryMeanCurvature Ω x + newtonianPotential Ω x =
      2 * P / (3 * V) + 5 * D / (3 * V) :=
    boundaryMeanCurvature_add_newtonianPotential_eq hΩ x hx
  have hv_le : newtonianPotential Ω x ≤ 2 * Real.pi * R ^ 2 :=
    newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq
      hΩ.1.isClosed.measurableSet.nullMeasurableSet hΩ.1.isBounded.measure_lt_top.ne x
  have hPD := volume_real_pow_three_lt_mul_perimeter_sq_coulombEnergyReal hΩ.1 hne
  have hD_lower : 80 * Real.pi * V ^ 2 / (9 * P ^ 2) < 5 * D / (3 * V) := by
    have hfac : 0 < 80 * Real.pi / (9 * V * P ^ 2) := by positivity
    have hmul := mul_lt_mul_of_pos_left hPD hfac
    have hl : 80 * Real.pi / (9 * V * P ^ 2) * V ^ 3 = 80 * Real.pi * V ^ 2 / (9 * P ^ 2) := by
      field_simp [hV_pos.ne', hP_pos.ne']
    have hr : 80 * Real.pi / (9 * V * P ^ 2) * (3 / (16 * Real.pi) * P ^ 2 * D) =
        5 * D / (3 * V) := by
      field_simp [hV_pos.ne', hP_pos.ne', Real.pi_ne_zero]; ring
    dsimp only [V, P, D] at hl hr ⊢; linarith
  let a : ℝ := P / (3 * V)
  let b : ℝ := 80 * Real.pi * V ^ 2 / (9 * P ^ 2)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hA_lt_B : 2 * a + b < boundaryMeanCurvature Ω x + 2 * Real.pi * R ^ 2 := by
    have h2a : 2 * P / (3 * V) = 2 * a := by dsimp only [a]; ring
    linarith
  have hamgm : 80 * Real.pi / 3 ≤ (2 * a + b) ^ 3 := by
    have hid : (2 * a + b) ^ 3 - 27 * a ^ 2 * b = (a - b) ^ 2 * (8 * a + b) := by ring
    have hprod : 27 * a ^ 2 * b = 80 * Real.pi / 3 := by
      dsimp only [a, b]; field_simp [hV_pos.ne', hP_pos.ne']; ring
    linarith [mul_nonneg (sq_nonneg (a - b)) (by positivity : 0 ≤ 8 * a + b)]
  have hR_cube_le : (2 * Real.pi * R ^ 2) ^ 3 ≤ 80 * Real.pi / 3 := by
    have hR3 : R ^ 3 = 3 * V / (4 * Real.pi) := by
      rw [ballRadiusOfVolume_pow_three V, max_eq_left hV_pos.le]
    have hcube_eq : (2 * Real.pi * R ^ 2) ^ 3 = 9 * Real.pi / 2 * V ^ 2 := by
      calc (2 * Real.pi * R ^ 2) ^ 3 = 8 * Real.pi ^ 3 * (R ^ 3) ^ 2 := by ring
        _ = 8 * Real.pi ^ 3 * (3 * V / (4 * Real.pi)) ^ 2 := by rw [hR3]
        _ = 9 * Real.pi / 2 * V ^ 2 := by field_simp [Real.pi_ne_zero]; ring
    have hV_sq : V ^ 2 ≤ 160 / 27 := by
      have hsq_le := pow_le_pow_left₀ hV_pos.le hV 2
      rw [mul_pow, rpow_ten_thirds_sq] at hsq_le; linarith
    rw [hcube_eq]
    linarith [mul_le_mul_of_nonneg_left hV_sq (by positivity : 0 ≤ 9 * Real.pi / 2)]
  have hcube_lt : (2 * Real.pi * R ^ 2) ^ 3 <
      (boundaryMeanCurvature Ω x + 2 * Real.pi * R ^ 2) ^ 3 :=
    (hR_cube_le.trans hamgm).trans_lt
      (pow_lt_pow_left₀ hA_lt_B (by positivity) (by norm_num : 3 ≠ 0))
  by_contra hle0; push Not at hle0
  have hsum_le : boundaryMeanCurvature Ω x + 2 * Real.pi * R ^ 2 ≤ 2 * Real.pi * R ^ 2 := by
    linarith
  rcases le_or_gt (boundaryMeanCurvature Ω x + 2 * Real.pi * R ^ 2) 0 with hnp | hpos
  · have h3_np : (boundaryMeanCurvature Ω x + 2 * Real.pi * R ^ 2) ^ 3 ≤ 0 := by
      nlinarith [sq_nonneg (boundaryMeanCurvature Ω x + 2 * Real.pi * R ^ 2)]
    linarith [show 0 ≤ (2 * Real.pi * R ^ 2) ^ 3 by positivity]
  · exact hcube_lt.not_ge (pow_le_pow_left₀ hpos.le hsum_le 3)

/-- **Unconditional Exterior Connectedness below the Mean-Convexity Volume Threshold**: every
volume-constrained liquid-drop stationary smooth domain `Ω ⊆ ℝ³` of volume
`volume.real Ω ≤ (4 / 3) * (10 / 3) ^ (1 / 2)` has connected exterior complement `Ωᶜ`. -/
theorem isConnected_compl_of_stationary_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsVolumeConstrainedLiquidDropStationary Ω)
    (hV : volume.real Ω ≤ (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ)) : IsConnected Ωᶜ :=
  isConnected_compl_of_isMeanConvex (by decide) hΩ.1
    (isStrictlyMeanConvex_of_stationary_le hΩ hV).isMeanConvex

/-- **Unconditional Two-Way Frontier Connectedness below the Mean-Convexity Threshold**: for any
volume-constrained liquid-drop stationary smooth domain `Ω ⊆ ℝ³` with
`volume.real Ω ≤ (4 / 3) * (10 / 3) ^ (1 / 2)`, `frontier Ω` is connected if and only if `Ω` is
connected. -/
theorem isConnected_frontier_iff_isConnected_of_stationary_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsVolumeConstrainedLiquidDropStationary Ω)
    (hV : volume.real Ω ≤ (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ)) :
    IsConnected (frontier Ω) ↔ IsConnected Ω :=
  hΩ.1.isConnected_frontier_iff_isConnected_of_isMeanConvex (by decide)
    (isStrictlyMeanConvex_of_stationary_le hΩ hV).isMeanConvex

/-- **Connected Stationary Droplets below the Small-Volume Threshold**: if `Ω ⊆ ℝ³` is a
connected volume-constrained liquid-drop stationary smooth domain of volume
`volume.real Ω ≤ (4 / 3) * (10 / 3) ^ (1 / 2)`, then `frontier Ω` is connected and `Ω` has
strictly positive boundary mean curvature (`IsStrictlyMeanConvex Ω`). -/
theorem isConnected_frontier_and_isStrictlyMeanConvex_of_stationary_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsVolumeConstrainedLiquidDropStationary Ω) (hconn : IsConnected Ω)
    (hV : volume.real Ω ≤ (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ)) :
    IsConnected (frontier Ω) ∧ TauCeti.PDE.IsStrictlyMeanConvex Ω :=
  ⟨(isConnected_frontier_iff_isConnected_of_stationary_le hΩ hV).mpr hconn,
    isStrictlyMeanConvex_of_stationary_le hΩ hV⟩

/-- **Empty-Set Counterexample for Boundary Connectedness**: the empty set
`∅ ⊆ ℝ³` satisfies `IsVolumeConstrainedLiquidDropStationary ∅` and
`volume.real ∅ ≤ (4 / 3) * (10 / 3) ^ (1 / 2)`, yet `frontier ∅` is not connected. -/
theorem not_isConnected_frontier_empty_stationary :
    IsVolumeConstrainedLiquidDropStationary (∅ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      volume.real (∅ : Set (EuclideanSpace ℝ (Fin 3))) ≤
        (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ) ∧
      ¬ IsConnected (frontier (∅ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨isVolumeConstrainedLiquidDropStationary_empty, by rw [measureReal_empty]; positivity,
    fun h ↦ not_nonempty_empty
      ((frontier_empty : frontier (∅ : Set (EuclideanSpace ℝ (Fin 3))) = ∅) ▸ h.nonempty)⟩

/-- **Disconnected Two-Ball Counterexample for Boundary Connectedness**: there exists a nonempty
compact smooth-boundary domain `Ω ⊆ ℝ³` with `0 < volume.real Ω ≤ (4 / 3) * (10 / 3) ^ (1 / 2)`,
strictly positive boundary mean curvature `IsStrictlyMeanConvex Ω`, and connected exterior
complement `IsConnected Ωᶜ` (hence zero bounded open cavity components `Γ` of `ℝ³ \ Ω`), whose
boundary `frontier Ω` is nevertheless disconnected because `Ω` is disconnected. -/
theorem exists_disconnected_frontier_of_strictlyMeanConvex_small_volume :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompactSmoothDomain Ω ∧ 0 < volume.real Ω ∧
      volume.real Ω ≤ (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ) ∧
      IsStrictlyMeanConvex Ω ∧ IsConnected Ωᶜ ∧ ¬ IsConnected Ω ∧ ¬ IsConnected (frontier Ω) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (1 / 2)
  let B₂ : Set (EuclideanSpace ℝ (Fin 3)) := closedBall ((2 : ℝ) • e₀) (1 / 2)
  have hdist : (1 / 2 : ℝ) + 1 / 2 < dist (0 : EuclideanSpace ℝ (Fin 3)) ((2 : ℝ) • e₀) := by
    rw [dist_zero_left, norm_smul, show ‖e₀‖ = 1 by simp [e₀]]; norm_num
  obtain ⟨hΩ, hne, hsmc, hcompl, hnot_Ω, hnot_fr⟩ :=
    not_isConnected_frontier_union_closedBalls (by decide)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hdist
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 3)) x ((2 : ℝ) • e₀)
    rw [dist_comm 0 x] at htri
    linarith [mem_closedBall.mp hx₁, mem_closedBall.mp hx₂]
  have hvol_one : ∀ c : EuclideanSpace ℝ (Fin 3),
      volume.real (closedBall c (1 / 2)) = Real.pi / 6 := fun c ↦ by
    rw [measureReal_def, measure_congr (closedBall_ae_eq_ball_fin_three c (1 / 2)),
      volume_ball_fin_three_of_nonneg c (by norm_num), ENNReal.toReal_ofReal (by positivity)]; ring
  have hvol_union : volume.real (B₁ ∪ B₂) = Real.pi / 3 := by
    rw [measureReal_union hdisj isClosed_closedBall.measurableSet
        (h₁ := isBounded_closedBall.measure_lt_top.ne)
        (h₂ := isBounded_closedBall.measure_lt_top.ne),
      hvol_one 0, hvol_one ((2 : ℝ) • e₀)]; ring
  have hvol_le : volume.real (B₁ ∪ B₂) ≤ (4 / 3 : ℝ) * (10 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hvol_union]; linarith [Real.pi_lt_four, meanConvexThreshold_mem_Ioo.1]
  exact ⟨B₁ ∪ B₂, hΩ, volume_real_pos_of_nonempty hΩ hne, hvol_le, hsmc, hcompl, hnot_Ω, hnot_fr⟩

end StrictMeanConvexity

end Papers.arxiv_2401_04822
