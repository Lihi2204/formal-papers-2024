module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2412_01544.AmplitudeAndOperator
public import Papers.arxiv_2412_01544.SteadyStateRegularity
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Existence of Fixed Points and Spherically Symmetric Vlasov-Poisson Steady States

This module completes Section 5 of Håkan Andréasson, Markus Kunze, and Gerhard Rein, *Steady states
of the spherically symmetric Vlasov-Poisson system as fixed points of a mass-preserving algorithm*
(`arXiv:2412.01544v1`), under standard Lean axioms:

1. **Truncated closed convex domain `D_r` and fixed point for `3/2 < p < 3 / (k + 3/2)`**:
   defining `polytropeRangeRadius` (`r = sup { ‖T(ρ)‖_p : ρ ∈ D }`) and
   `truncatedPolytropeSpace p r = D ∩ { ρ ∈ L^p(B) : ‖ρ‖_p ≤ r }`, verifying that `D_r` is
   nonempty, closed, bounded, convex, and `T`-invariant, and applying Darbo's theorem for compact
   operators (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) to obtain a fixed point on
   `D_r` (`exists_fixedPt_polytropicOperator_truncatedPolytropeSpace`).
2. **Continuous radial realization and unrestricted `p > 3/2` fixed-point existence**:
   every fixed point of `polytropicOperator` in `D_{p₀}` (`p₀ > 3/2`, `k > -1`) has a continuous,
   bounded, radially decreasing representative on `ℝ³` supported in `closedBall 0 1`; choosing
   `p₀ = (3/2 + 3 / (k + 3/2)) / 2` yields a fixed point of `polytropicOperator hp hk` in
   `polytropeSpace p` for **all** `-1 < k < 1/2` and **all** `p > 3/2`
   (`exists_fixedPt_polytropicOperator`), with zero upper restriction on `p`.
3. **Spherically symmetric Vlasov-Poisson steady states & unconditional Section 2 counterexample**:
   for every `-1 < k < 1/2`, constructing a genuine steady state `(f*, ρ*, U*)` satisfying
   `IsVlasovPoissonSteadyState 1 f* ρ* U*` (`exists_polytropic_vlasovPoissonSteadyState`),
   instantiating the critical waterbag case `k = 0, p = 2`, and exhibiting an unconditional
   counterexample (`exists_section2_prefactor_counterexample`) on a genuine steady-state density
   showing that the Section 2 prefactors `A(ρ*)⁻¹` and `A(ρ̃*)⁻¹` do not recover `ρ*`.

## Main declarations

* `Papers.«arxiv-2412.01544».polytropeRangeRadius`, `truncatedPolytropeSpace`,
  `exists_fixedPt_polytropicOperator_truncatedPolytropeSpace`
* `Papers.«arxiv-2412.01544».gravPotential_extendZeroLp_eq_of_norm_eq`,
  `gravPotential_extendZeroLp_mono_norm`, `gravPotential_extendZeroLp_gt_neg_one_of_one_lt`,
  `continuous_polytropicInducedDensity_gravPotential`
* `Papers.«arxiv-2412.01544».exists_fixedPt_polytropicOperator`
* `Papers.«arxiv-2412.01544».exists_polytropic_vlasovPoissonSteadyState`
* `Papers.«arxiv-2412.01544».exists_fixedPt_polytropicOperator_zero_two`
* `Papers.«arxiv-2412.01544».exists_section2_prefactor_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 2 (lines 188–193): `exists_section2_prefactor_counterexample`.
  * Section 3 (`\label{sect_T}`, lines 238–256): `gravPotential_extendZeroLp_eq_of_norm_eq`,
    `gravPotential_extendZeroLp_mono_norm`, `gravPotential_extendZeroLp_gt_neg_one_of_one_lt`,
    `continuous_polytropicInducedDensity_gravPotential`.
  * Section 5, Theorem 5.2 (`\label{main_thm}`, lines 427–438):
    `polytropeRangeRadius`, `truncatedPolytropeSpace`,
    `exists_fixedPt_polytropicOperator_truncatedPolytropeSpace`,
    `exists_fixedPt_polytropicOperator`, `exists_polytropic_vlasovPoissonSteadyState`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Truncated Domain `D_r` and Fixed Point for `3/2 < p < 3 / (k + 3/2)` -/

section TruncatedDomainFixedPoint

/-- Supremum `r = sup { ‖T(ρ)‖_p : ρ ∈ D }` of the `L^p(B)` norm over the range `T(D)`. -/
def polytropeRangeRadius {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k) : ℝ :=
  sSup ((fun ρ ↦ ‖polytropicOperator hp hk ρ‖) '' polytropeSpace p)

theorem polytropeRangeRadius_def {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k) :
    polytropeRangeRadius hp hk =
      sSup ((fun ρ ↦ ‖polytropicOperator hp hk ρ‖) '' polytropeSpace p) := by
  rfl

/-- Boundedness of `{ ‖T(ρ)‖_p : ρ ∈ D }` when `-1 < k < 1/2` and `3/2 < p < 3 / (k + 3/2)`. -/
private theorem bddAbove_norm_image_polytropicOperator {k : ℝ} (hk : -1 < k) (hk_half : k < 1 / 2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2))) :
    BddAbove ((fun ρ ↦ ‖polytropicOperator hp hk ρ‖) '' polytropeSpace p) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_polytropicOperator hk hk_half hp hp_upper)
  refine ⟨M, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact hM (polytropicOperator hp hk ρ) ⟨ρ, hρ, rfl⟩

/-- Every `ρ ∈ polytropeSpace p` satisfies `‖T(ρ)‖_p ≤ polytropeRangeRadius hp hk` when
`-1 < k < 1/2` and `3/2 < p < 3 / (k + 3/2)`. -/
theorem norm_polytropicOperator_le_polytropeRangeRadius {k : ℝ} (hk : -1 < k)
    (hk_half : k < 1 / 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2)))
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) :
    ‖polytropicOperator hp hk ρ‖ ≤ polytropeRangeRadius hp hk :=
  le_csSup (bddAbove_norm_image_polytropicOperator hk hk_half hp hp_upper) ⟨ρ, hρ, rfl⟩

/-- Nonnegativity of `polytropeRangeRadius hp hk` when `-1 < k < 1/2` and
`3/2 < p < 3 / (k + 3/2)`. -/
theorem polytropeRangeRadius_nonneg {k : ℝ} (hk : -1 < k) (hk_half : k < 1 / 2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2))) :
    0 ≤ polytropeRangeRadius hp hk := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_polytropeSpace p
  exact (norm_nonneg _).trans
    (norm_polytropicOperator_le_polytropeRangeRadius hk hk_half hp hp_upper hρ₀)

/-- Truncated domain `D_r = D ∩ { ρ ∈ L^p(B) : ‖ρ‖_p ≤ r }`. -/
def truncatedPolytropeSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    Set (Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  polytropeSpace p ∩
    Metric.closedBall (0 : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1))) r

theorem truncatedPolytropeSpace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    truncatedPolytropeSpace p r =
      polytropeSpace p ∩
        Metric.closedBall
          (0 : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) r := by
  rfl

@[simp]
theorem mem_truncatedPolytropeSpace_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))} :
    ρ ∈ truncatedPolytropeSpace p r ↔ ρ ∈ polytropeSpace p ∧ ‖ρ‖ ≤ r := by
  rw [truncatedPolytropeSpace_def, Set.mem_inter_iff, mem_closedBall_zero_iff]

/-- `truncatedPolytropeSpace p r` is closed in `L^p(B)` for `1 ≤ p`. -/
theorem isClosed_truncatedPolytropeSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : ℝ) :
    IsClosed (truncatedPolytropeSpace p r) :=
  isClosed_polytropeSpace.inter isClosed_closedBall

/-- `truncatedPolytropeSpace p r` is bounded in `L^p(B)` for `1 ≤ p`. -/
theorem isBounded_truncatedPolytropeSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    Bornology.IsBounded (truncatedPolytropeSpace p r) :=
  isBounded_closedBall.subset Set.inter_subset_right

/-- `truncatedPolytropeSpace p r` is convex in `L^p(B)` for `1 ≤ p`. -/
theorem convex_truncatedPolytropeSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : ℝ) :
    Convex ℝ (truncatedPolytropeSpace p r) :=
  (convex_polytropeSpace p).inter
    (convex_closedBall (0 : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1))) r)

/-- For `-1 < k < 1/2` and `3/2 < p < 3 / (k + 3/2)`, `polytropicOperator hp hk` maps all of
`polytropeSpace p` into `truncatedPolytropeSpace p (polytropeRangeRadius hp hk)`. -/
theorem mapsTo_polytropicOperator_truncatedPolytropeSpace {k : ℝ} (hk : -1 < k)
    (hk_half : k < 1 / 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2))) :
    MapsTo (polytropicOperator hp hk) (polytropeSpace p)
      (truncatedPolytropeSpace p (polytropeRangeRadius hp hk)) :=
  fun _ hρ ↦ mem_truncatedPolytropeSpace_iff.mpr
    ⟨mapsTo_polytropicOperator_polytropeSpace hp hk hρ,
      norm_polytropicOperator_le_polytropeRangeRadius hk hk_half hp hp_upper hρ⟩

/-- Nonemptiness of `truncatedPolytropeSpace p (polytropeRangeRadius hp hk)` when `-1 < k < 1/2`
and `3/2 < p < 3 / (k + 3/2)`. -/
theorem nonempty_truncatedPolytropeSpace_polytropeRangeRadius {k : ℝ} (hk : -1 < k)
    (hk_half : k < 1 / 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2))) :
    (truncatedPolytropeSpace p (polytropeRangeRadius hp hk)).Nonempty := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_polytropeSpace p
  exact ⟨polytropicOperator hp hk ρ₀,
    mapsTo_polytropicOperator_truncatedPolytropeSpace hk hk_half hp hp_upper hρ₀⟩

/-- Existence of a fixed point of `polytropicOperator hp hk` in the bounded closed convex domain
`truncatedPolytropeSpace p (polytropeRangeRadius hp hk)` for `-1 < k < 1/2` and
`3/2 < p < 3 / (k + 3/2)`. -/
theorem exists_fixedPt_polytropicOperator_truncatedPolytropeSpace {k : ℝ} (hk : -1 < k)
    (hk_half : k < 1 / 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2))) :
    ∃ ρ ∈ truncatedPolytropeSpace p (polytropeRangeRadius hp hk),
      Function.IsFixedPt (polytropicOperator hp hk) ρ := by
  set r := polytropeRangeRadius hp hk
  exact TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_truncatedPolytropeSpace r)
    (convex_truncatedPolytropeSpace r)
    (nonempty_truncatedPolytropeSpace_polytropeRangeRadius hk hk_half hp hp_upper)
    ((continuousOn_polytropicOperator hp hk).mono Set.inter_subset_left)
    ((mapsTo_polytropicOperator_truncatedPolytropeSpace hk hk_half hp hp_upper).mono_left
      Set.inter_subset_left)
    (isCompact_closure_image_polytropicOperator hp hk Set.inter_subset_left
      (isBounded_truncatedPolytropeSpace p r))

end TruncatedDomainFixedPoint

/-! ### 2. Continuous Radial Realization, Unrestricted Fixed Point, and Steady States -/

section SteadyStateExistence

private def fixedPtRadialProfile {p₀ : ℝ≥0∞} (k : ℝ)
    (ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))) (r : ℝ) : ℝ :=
  polytropicAmplitude k ρ₀ *
    polytropicInducedDensity k (gravPotential (extendZeroLp ρ₀))
      (r • EuclideanSpace.single 0 1)

private lemma gravPotential_extendZeroLp_rotational {p₀ : ℝ≥0∞} (hp₀ : (3 / 2 : ℝ≥0∞) < p₀)
    {ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))} (hρ₀ : ρ₀ ∈ polytropeSpace p₀)
    (x : E3) :
    gravPotential (extendZeroLp ρ₀) x =
      gravPotential (extendZeroLp ρ₀) (‖x‖ • EuclideanSpace.single 0 1) := by
  obtain ⟨g, _, _, _, _, _, _, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp₀ hρ₀
  let e₁ : E3 := EuclideanSpace.single 0 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hnorm : ‖x‖ = ‖‖x‖ • e₁‖ := by
    rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_map_eq hnorm
  rw [gravPotential_congr_ae hae x, gravPotential_congr_ae hae (‖x‖ • e₁),
    gravPotential_def, gravPotential_def, neg_inj]
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    e.measurePreserving
  rw [← hmp.integral_comp' (g := fun y : E3 ↦ radialExtendZero g ‖y‖ / ‖‖x‖ • e₁ - y‖)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change radialExtendZero g ‖y‖ / ‖x - y‖ = radialExtendZero g ‖e y‖ / ‖‖x‖ • e₁ - e y‖
  rw [← he, ← map_sub e x y, e.norm_map, e.norm_map]

/-- Rotational invariance of `gravPotential (extendZeroLp ρ)` on `ℝ³` for `ρ ∈ polytropeSpace p`
(`p > 3/2`). -/
theorem gravPotential_extendZeroLp_eq_of_norm_eq {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hnorm : ‖x₁‖ = ‖x₂‖) :
    gravPotential (extendZeroLp ρ) x₁ = gravPotential (extendZeroLp ρ) x₂ := by
  rw [gravPotential_extendZeroLp_rotational hp hρ x₁,
    gravPotential_extendZeroLp_rotational hp hρ x₂, hnorm]

/-- Radial monotonicity of `gravPotential (extendZeroLp ρ)` across all of `ℝ³` (including `x₁ = 0`)
for `ρ ∈ polytropeSpace p` (`p > 3/2`). -/
theorem gravPotential_extendZeroLp_mono_norm {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hle : ‖x₁‖ ≤ ‖x₂‖) :
    gravPotential (extendZeroLp ρ) x₁ ≤ gravPotential (extendZeroLp ρ) x₂ := by
  obtain ⟨g, hg_meas, hg_nn, _, _, hrad_int_Ioi, _, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  let e₁ : E3 := EuclideanSpace.single 0 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  rw [gravPotential_extendZeroLp_rotational hp hρ x₁,
    gravPotential_extendZeroLp_rotational hp hρ x₂]
  have hpos : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ →
      gravPotential (extendZeroLp ρ) (s₁ • e₁) ≤
        gravPotential (extendZeroLp ρ) (s₂ • e₁) := by
    intro s₁ s₂ hs₁ hs₁₂
    have hn1 : ‖s₁ • e₁‖ = s₁ := by rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hs₁.le]
    have hn2 : ‖s₂ • e₁‖ = s₂ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg (hs₁.le.trans hs₁₂)]
    rw [gravPotential_congr_ae hae (s₁ • e₁), gravPotential_congr_ae hae (s₂ • e₁)]
    exact gravPotential_radial_mono hg_meas hg_nn hrad_int_Ioi (by rw [hn1]; exact hs₁)
      (by rw [hn1, hn2]; exact hs₁₂)
  rcases eq_or_lt_of_le (norm_nonneg x₁) with h0 | hx₁_pos
  · rw [← h0] at hle ⊢
    rcases eq_or_lt_of_le hle with h02 | hx₂_pos
    · rw [← h02]
    · have hcont := continuous_gravPotential_extendZeroLp hp ρ
      let seq : ℕ → E3 := fun n ↦ (‖x₂‖ / ((n : ℝ) + 1)) • e₁
      have hlim : Tendsto seq atTop (𝓝 ((0 : ℝ) • e₁)) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul tendsto_const_nhds
      refine le_of_tendsto' ((hcont.tendsto _).comp hlim) fun n ↦ ?_
      exact hpos (by positivity)
        (div_le_self hx₂_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · exact hpos hx₁_pos hle

/-- Strict lower bound `gravPotential (extendZeroLp ρ) x > -1` outside `closedBall 0 1`
for `ρ ∈ polytropeSpace p` (`p > 3/2`). -/
theorem gravPotential_extendZeroLp_gt_neg_one_of_one_lt {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) :
    -1 < gravPotential (extendZeroLp ρ) x := by
  obtain ⟨g, hg_meas, hg_nn, _, hrad_int, _, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  rw [gravPotential_congr_ae hae x]
  exact gravPotential_radial_gt_neg_one_of_one_lt hg_meas hg_nn hrad_int hrad_mass hx

/-- Global continuity of `polytropicInducedDensity k (gravPotential (extendZeroLp ρ))` on `ℝ³`
for `k > -1` and `p > 3/2`. -/
theorem continuous_polytropicInducedDensity_gravPotential {k : ℝ} (hk : -1 < k)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    Continuous (polytropicInducedDensity k (gravPotential (extendZeroLp ρ))) := by
  rw [show polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) =
    fun x ↦ polytropicConst k * posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x)
      from funext (polytropicInducedDensity_def k _)]
  exact continuous_const.mul <| (continuous_posPartRpow (by linarith)).comp <|
    continuous_const.sub (continuous_gravPotential_extendZeroLp hp ρ)

private lemma fixedPtRadialProfile_norm_eq {p₀ : ℝ≥0∞} (hp₀ : (3 / 2 : ℝ≥0∞) < p₀)
    {ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))} (hρ₀ : ρ₀ ∈ polytropeSpace p₀)
    (k : ℝ) (x : E3) :
    fixedPtRadialProfile k ρ₀ ‖x‖ =
      polytropicAmplitude k ρ₀ *
        polytropicInducedDensity k (gravPotential (extendZeroLp ρ₀)) x := by
  dsimp only [fixedPtRadialProfile]
  rw [polytropicInducedDensity_def, polytropicInducedDensity_def,
    ← gravPotential_extendZeroLp_rotational hp₀ hρ₀ x]

private lemma continuous_fixedPtRadialProfile {p₀ : ℝ≥0∞} (hp₀ : (3 / 2 : ℝ≥0∞) < p₀)
    {k : ℝ} (hk : -1 < k)
    (ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))) :
    Continuous (fixedPtRadialProfile k ρ₀) := by
  have hk32 : 0 < k + 3 / 2 := by linarith
  have hU_cont := continuous_gravPotential_extendZeroLp hp₀ ρ₀
  have heq : fixedPtRadialProfile k ρ₀ = fun r : ℝ ↦
      polytropicAmplitude k ρ₀ *
        (polytropicConst k *
          posPartRpow (k + 3 / 2)
            (-1 - gravPotential (extendZeroLp ρ₀) (r • EuclideanSpace.single 0 1))) :=
    funext fun r ↦ by rw [fixedPtRadialProfile, polytropicInducedDensity_def]
  rw [heq]
  exact continuous_const.mul <| continuous_const.mul <|
    (continuous_posPartRpow hk32).comp <|
      continuous_const.sub (hU_cont.comp (continuous_id.smul continuous_const))

private lemma fixedPtRadialProfile_nonneg {p₀ : ℝ≥0∞} {k : ℝ} (hk : -1 < k)
    (ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))) (r : ℝ) :
    0 ≤ fixedPtRadialProfile k ρ₀ r :=
  mul_nonneg (polytropicAmplitude_nonneg hk ρ₀) (polytropicInducedDensity_nonneg hk _ _)

private lemma fixedPtRadialProfile_eq_zero_of_one_le {p₀ : ℝ≥0∞} (hp₀ : (3 / 2 : ℝ≥0∞) < p₀)
    {ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))} (hρ₀ : ρ₀ ∈ polytropeSpace p₀)
    (k : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    fixedPtRadialProfile k ρ₀ r = 0 := by
  obtain ⟨g, hg_meas, hg_nn, _, hrad_int, _, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp₀ hρ₀
  let e₁ : E3 := EuclideanSpace.single 0 1
  have hr_nn : 0 ≤ r := zero_le_one.trans hr
  have hnorm : ‖r • e₁‖ = r := by
    rw [norm_smul, show ‖e₁‖ = 1 by simp [e₁], mul_one, Real.norm_of_nonneg hr_nn]
  have hU : gravPotential (extendZeroLp ρ₀) (r • e₁) = -(1 / r) := by
    rw [gravPotential_congr_ae hae (r • e₁),
      gravPotential_radial_eq_neg_inv_norm_of_one_le hg_meas hg_nn hrad_int hrad_mass
        (by rw [hnorm]; exact hr),
      hnorm]
  have hinv_le : 1 / r ≤ 1 := div_le_one_of_le₀ hr hr_nn
  dsimp only [fixedPtRadialProfile]
  rw [polytropicInducedDensity_def, hU, posPartRpow_of_nonpos (by linarith), mul_zero, mul_zero]

private lemma antitoneOn_fixedPtRadialProfile {p₀ : ℝ≥0∞} (hp₀ : (3 / 2 : ℝ≥0∞) < p₀)
    {ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))} (hρ₀ : ρ₀ ∈ polytropeSpace p₀)
    {k : ℝ} (hk : -1 < k) :
    AntitoneOn (fixedPtRadialProfile k ρ₀) (Set.Ici 0) := by
  obtain ⟨g, hg_meas, hg_nn, _, _, hrad_int_Ioi, _, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp₀ hρ₀
  let e₁ : E3 := EuclideanSpace.single 0 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hU_mono_pos : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ →
      gravPotential (extendZeroLp ρ₀) (s₁ • e₁) ≤
        gravPotential (extendZeroLp ρ₀) (s₂ • e₁) := by
    intro s₁ s₂ hs₁ hs₁₂
    have hn1 : ‖s₁ • e₁‖ = s₁ := by rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hs₁.le]
    have hn2 : ‖s₂ • e₁‖ = s₂ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg (hs₁.le.trans hs₁₂)]
    rw [gravPotential_congr_ae hae (s₁ • e₁), gravPotential_congr_ae hae (s₂ • e₁)]
    exact gravPotential_radial_mono hg_meas hg_nn hrad_int_Ioi (by rw [hn1]; exact hs₁)
      (by rw [hn1, hn2]; exact hs₁₂)
  have hU_mono : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ →
      gravPotential (extendZeroLp ρ₀) (s₁ • e₁) ≤
        gravPotential (extendZeroLp ρ₀) (s₂ • e₁) := by
    intro s₁ s₂ hs₁ hs₁₂
    rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
    · rcases eq_or_lt_of_le hs₁₂ with rfl | hs₂_pos
      · exact le_rfl
      · have hcont := continuous_gravPotential_extendZeroLp hp₀ ρ₀
        let seq : ℕ → E3 := fun n ↦ (s₂ / ((n : ℝ) + 1)) • e₁
        have hlim : Tendsto seq atTop (𝓝 ((0 : ℝ) • e₁)) := by
          have h0 : Tendsto (fun n : ℕ ↦ s₂ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h0.smul tendsto_const_nhds
        refine le_of_tendsto' ((hcont.tendsto _).comp hlim) fun n ↦ ?_
        exact hU_mono_pos (by positivity)
          (div_le_self hs₂_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · exact hU_mono_pos hs₁_pos hs₁₂
  intro r₁ hr₁ r₂ _ hr₁₂
  dsimp only [fixedPtRadialProfile]
  rw [polytropicInducedDensity_def, polytropicInducedDensity_def]
  have hle := hU_mono hr₁ hr₁₂
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (monotone_posPartRpow (by linarith : 0 ≤ k + 3 / 2) (by linarith))
      (polytropicConst_pos hk).le)
    (polytropicAmplitude_nonneg hk ρ₀)

private lemma extendZeroLp_ae_eq_fixedPtRadialProfile {p₀ : ℝ≥0∞} (hp₀ : (3 / 2 : ℝ≥0∞) < p₀)
    {k : ℝ} (hk : -1 < k)
    {ρ₀ : Lp ℝ p₀ (volume.restrict (Metric.ball (0 : E3) 1))}
    (hρ₀ : ρ₀ ∈ polytropeSpace p₀)
    (hfix₀ : Function.IsFixedPt (polytropicOperator hp₀ hk) ρ₀) :
    extendZeroLp ρ₀ =ᵐ[volume] fun x : E3 ↦ fixedPtRadialProfile k ρ₀ ‖x‖ := by
  have hae_ball : (ρ₀ : E3 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E3) 1)]
      fun x ↦ fixedPtRadialProfile k ρ₀ ‖x‖ := by
    have h1 : (ρ₀ : E3 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E3) 1)]
        (polytropicOperator hp₀ hk ρ₀ : E3 → ℝ) := by
      rw [hfix₀.eq]
    filter_upwards [h1, polytropicOperator_coeFn_ae_eq hp₀ hk ρ₀] with x hx1 hx2
    rw [hx1, hx2, fixedPtRadialProfile_norm_eq hp₀ hρ₀ k x]
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hae_ball] with x hxb
  by_cases hx : x ∈ Metric.ball (0 : E3) 1
  · rw [extendZeroLp_of_mem_ball ρ₀ hx, hxb hx]
  · have hx1 : 1 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx)
    rw [extendZeroLp_of_notMem_ball ρ₀ hx, fixedPtRadialProfile_eq_zero_of_one_le hp₀ hρ₀ k hx1]

/-- Auxiliary construction choosing a canonical exponent `p₀ ∈ (3/2, 3 / (k + 3/2))` and
producing a fixed point in `polytropeSpace p₀` whenever `-1 < k < 1/2`. -/
private theorem exists_aux_fixedPt_polytropicOperator {k : ℝ} (hk : -1 < k) (hk_half : k < 1 / 2) :
    ∃ (p₀ : ℝ≥0∞) (hp₀ : (3 / 2 : ℝ≥0∞) < p₀),
      ∃ ρ₀ ∈ polytropeSpace p₀, Function.IsFixedPt (polytropicOperator hp₀ hk) ρ₀ := by
  have hk32_pos : 0 < k + 3 / 2 := by linarith
  have hk32_lt2 : k + 3 / 2 < 2 := by linarith
  have hupper_gt : (3 / 2 : ℝ) < 3 / (k + 3 / 2) := by
    rw [div_lt_div_iff₀ zero_lt_two hk32_pos]; linarith
  let p₀_real : ℝ := ((3 / 2 : ℝ) + 3 / (k + 3 / 2)) / 2
  let p₀ : ℝ≥0∞ := ENNReal.ofReal p₀_real
  have hp₀_gt_real : (3 / 2 : ℝ) < p₀_real := by dsimp [p₀_real]; linarith
  have hp₀_lt_real : p₀_real < 3 / (k + 3 / 2) := by dsimp [p₀_real]; linarith
  have h32_eq : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hp₀ : (3 / 2 : ℝ≥0∞) < p₀ := by
    rw [h32_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hp₀_gt_real
  have hp₀_upper : p₀ < ENNReal.ofReal (3 / (k + 3 / 2)) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hp₀_lt_real
  have : Fact (1 ≤ p₀) := ⟨one_le_of_three_halves_lt hp₀⟩
  obtain ⟨ρ₀, hρ₀_trunc, hfix₀⟩ :=
    exists_fixedPt_polytropicOperator_truncatedPolytropeSpace hk hk_half hp₀ hp₀_upper
  exact ⟨p₀, hp₀, ρ₀, (mem_truncatedPolytropeSpace_iff.mp hρ₀_trunc).1, hfix₀⟩

/-- Existence of a fixed point of `polytropicOperator hp hk` in `polytropeSpace p` for every
`-1 < k < 1/2` and every `p > 3/2` (without any upper bound on `p`). -/
theorem exists_fixedPt_polytropicOperator {k : ℝ} (hk : -1 < k) (hk_half : k < 1 / 2)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) :
    ∃ ρ ∈ polytropeSpace p, Function.IsFixedPt (polytropicOperator hp hk) ρ := by
  obtain ⟨p₀, hp₀, ρ₀, hρ₀, hfix₀⟩ := exists_aux_fixedPt_polytropicOperator hk hk_half
  let gStar : ℝ → ℝ := fixedPtRadialProfile k ρ₀
  let ρCont : E3 → ℝ := fun x ↦ gStar ‖x‖
  have hg_cont : Continuous gStar := continuous_fixedPtRadialProfile hp₀ hk ρ₀
  have hρ_cont : Continuous ρCont := hg_cont.comp continuous_norm
  have : Fact (volume (Metric.ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    hρ_cont.continuousOn
  have hmemLp : MemLp ρCont p (volume.restrict (Metric.ball (0 : E3) 1)) :=
    MemLp.of_bound hρ_cont.aestronglyMeasurable M <|
      (ae_restrict_iff' measurableSet_ball).mpr <|
        ae_of_all _ fun x hx ↦ hM x (Metric.ball_subset_closedBall hx)
  let ρp : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1)) := hmemLp.toLp ρCont
  have hcoe_p : (ρp : E3 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E3) 1)] ρCont :=
    hmemLp.coeFn_toLp
  have hae_ext₀ : extendZeroLp ρ₀ =ᵐ[volume] ρCont :=
    extendZeroLp_ae_eq_fixedPtRadialProfile hp₀ hk hρ₀ hfix₀
  have hae_ext_p : extendZeroLp ρp =ᵐ[volume] ρCont := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hcoe_p] with x hxb
    by_cases hx : x ∈ Metric.ball (0 : E3) 1
    · rw [extendZeroLp_of_mem_ball ρp hx, hxb hx]
    · have hx1 : 1 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx)
      rw [extendZeroLp_of_notMem_ball ρp hx]
      exact (fixedPtRadialProfile_eq_zero_of_one_le hp₀ hρ₀ k hx1).symm
  have hU_eq : ∀ x : E3,
      gravPotential (extendZeroLp ρp) x = gravPotential (extendZeroLp ρ₀) x :=
    fun x ↦ gravPotential_congr_ae (hae_ext_p.trans hae_ext₀.symm) x
  have hρp_mem : ρp ∈ polytropeSpace p := by
    rw [mem_polytropeSpace_iff]
    refine ⟨⟨gStar, fun r _ ↦ fixedPtRadialProfile_nonneg hk ρ₀ r,
      (antitoneOn_fixedPtRadialProfile hp₀ hρ₀ hk).mono
        (fun _ hr ↦ mem_Ici.mpr hr.1.le), hcoe_p⟩, ?_⟩
    rw [← integral_extendZeroLp ρp, integral_congr_ae (hae_ext_p.trans hae_ext₀.symm),
      integral_extendZeroLp ρ₀, ((mem_polytropeSpace_iff ρ₀).mp hρ₀).2]
  have hamp_eq : polytropicAmplitude k ρp = polytropicAmplitude k ρ₀ := by
    rw [polytropicAmplitude_def, polytropicAmplitude_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [polytropicInducedDensity_def, polytropicInducedDensity_def, hU_eq x]
  have hpot_eq : potentialContinuousMap hp ρp = potentialContinuousMap hp₀ ρ₀ := by
    ext x
    simp [hU_eq x.1]
  refine ⟨ρp, hρp_mem, ?_⟩
  change polytropicOperator hp hk ρp = ρp
  rw [Lp.ext_iff]
  refine (polytropicOperator_coeFn_ae_eq hp hk ρp).trans ?_
  refine (EventuallyEq.of_eq ?_).trans hcoe_p.symm
  ext x
  rw [hamp_eq, polytropicInducedDensity_def, hU_eq x, ← polytropicInducedDensity_def,
    ← fixedPtRadialProfile_norm_eq hp₀ hρ₀ k x]

/-- Existence of a spherically symmetric Vlasov-Poisson steady state of unit mass supported in
the unit ball for the polytropic ansatz `(-1 - E)_+^k` whenever `-1 < k < 1/2`. -/
theorem exists_polytropic_vlasovPoissonSteadyState {k : ℝ} (hk : -1 < k) (hk_half : k < 1 / 2)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous ρ ∧
      (∀ x, 0 ≤ ρ x) ∧
      (∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) ∧
      (∀ x, 1 ≤ ‖x‖ → ρ x = 0) ∧
      ∫ x, ρ x = 1 ∧
      0 < amplitudeGen 1 (inducedDensityGen (fun E _ ↦ posPartRpow k (-1 - E)) L
        (gravPotential ρ)) ∧
      (∀ x, massPreservingOpGen 1 (fun E _ ↦ posPartRpow k (-1 - E)) L ρ x = ρ x) ∧
      IsVlasovPoissonSteadyState 1
        (fun x v ↦
          amplitudeGen 1
            (inducedDensityGen (fun E _ ↦ posPartRpow k (-1 - E)) L (gravPotential ρ)) *
            polytropicAnsatz (-1) k (gravPotential ρ) x v)
        ρ (gravPotential ρ) := by
  obtain ⟨p₀, hp₀, ρ₀, hρ₀, hfix₀⟩ := exists_aux_fixedPt_polytropicOperator hk hk_half
  let gStar : ℝ → ℝ := fixedPtRadialProfile k ρ₀
  let ρ : E3 → ℝ := fun x ↦ gStar ‖x‖
  have hg_cont : Continuous gStar := continuous_fixedPtRadialProfile hp₀ hk ρ₀
  have hg_nn : ∀ r : ℝ, 0 ≤ gStar r := fixedPtRadialProfile_nonneg hk ρ₀
  have hg_supp : ∀ r : ℝ, 1 ≤ r → gStar r = 0 :=
    fun _ hr ↦ fixedPtRadialProfile_eq_zero_of_one_le hp₀ hρ₀ k hr
  have hg_anti : AntitoneOn gStar (Set.Ici 0) := antitoneOn_fixedPtRadialProfile hp₀ hρ₀ hk
  have hae_ext₀ : extendZeroLp ρ₀ =ᵐ[volume] ρ :=
    extendZeroLp_ae_eq_fixedPtRadialProfile hp₀ hk hρ₀ hfix₀
  have hU_eq : gravPotential ρ = gravPotential (extendZeroLp ρ₀) :=
    funext fun x ↦ gravPotential_congr_ae hae_ext₀.symm x
  have hmass : ∫ x : E3, ρ x = 1 := by
    rw [← integral_congr_ae hae_ext₀, integral_extendZeroLp ρ₀,
      ((mem_polytropeSpace_iff ρ₀).mp hρ₀).2]
  let Φ : ℝ → ℝ → ℝ := fun E _ ↦ posPartRpow k (-1 - E)
  have hamp_eq : amplitudeGen 1 (inducedDensityGen Φ L (gravPotential ρ)) =
      polytropicAmplitude k ρ₀ := by
    rw [hU_eq, ← polytropicAmplitude_eq_amplitudeGen hk hp₀ hρ₀ L]
  have hamp_pos : 0 < amplitudeGen 1 (inducedDensityGen Φ L (gravPotential ρ)) := by
    rw [hamp_eq]
    exact polytropicAmplitude_pos hk hp₀ hρ₀
  have hfix_pt : ∀ x : E3, massPreservingOpGen 1 Φ L ρ x = ρ x := fun x ↦ by
    rw [massPreservingOpGen_def, hamp_eq, hU_eq,
      polytropicInducedDensity_eq_inducedDensityGen hk L,
      ← fixedPtRadialProfile_norm_eq hp₀ hρ₀ k x]
  have hρtilde_pos : 0 < ∫ x : E3, inducedDensityGen Φ L (gravPotential ρ) x := by
    have hinv_pos : 0 < (∫ x : E3, inducedDensityGen Φ L (gravPotential ρ) x)⁻¹ := by
      simpa [amplitudeGen_def] using hamp_pos
    exact inv_pos.mp hinv_pos
  have hU_cd2 : ContDiff ℝ 2 (gravPotential ρ) :=
    contDiff_two_gravPotential_radial_of_continuous hg_cont (fun r _ ↦ hg_nn r) hg_supp
  have hΔ : ∀ x : E3, Δ (gravPotential ρ) x = 4 * Real.pi * ρ x :=
    laplacian_gravPotential_radial_of_continuous hg_cont (fun r _ ↦ hg_nn r) hg_supp
  have hU_lim : Tendsto (gravPotential ρ) (cocompact E3) (𝓝 0) :=
    tendsto_gravPotential_radial_cocompact hg_cont (fun r _ ↦ hg_nn r) hg_supp
  have hU_ge_neg1 : ∀ x : E3, 1 ≤ ‖x‖ → -1 ≤ gravPotential ρ x := by
    intro x hx1
    obtain ⟨g, hg_meas, hg0_nn, _, hrad_int, _, hrad_mass, _, hae⟩ :=
      exists_measurable_radial_profile_of_mem_polytropeSpace hp₀ hρ₀
    rw [hU_eq, gravPotential_congr_ae hae x,
      gravPotential_radial_eq_neg_inv_norm_of_one_le hg_meas hg0_nn hrad_int hrad_mass hx1]
    have hinv_le : 1 / ‖x‖ ≤ 1 := div_le_one_of_le₀ hx1 (norm_nonneg x)
    linarith
  have hf_base_int : Integrable (Function.uncurry (polytropicAnsatz (-1) k (gravPotential ρ)))
      (volume.prod volume) :=
    integrable_uncurry_polytropicAnsatz (-1) hk hU_cd2.continuous hU_ge_neg1
  have hf_int : Integrable (Function.uncurry fun x v ↦
      amplitudeGen 1 (inducedDensityGen Φ L (gravPotential ρ)) *
        Φ (particleEnergy (gravPotential ρ) x v) (L x v)) (volume.prod volume) := by
    simpa only [Φ, polytropicAnsatz_def, Function.uncurry_def] using
      hf_base_int.const_mul (amplitudeGen 1 (inducedDensityGen Φ L (gravPotential ρ)))
  have hvlasov : IsDistributionalVlasovSol
      (fun x v ↦ Φ (particleEnergy (gravPotential ρ) x v) (L x v)) (gravPotential ρ) := by
    rw [show (fun x v ↦ Φ (particleEnergy (gravPotential ρ) x v) (L x v)) =
      polytropicAnsatz (-1) k (gravPotential ρ) from
        funext fun x ↦ funext fun v ↦ (polytropicAnsatz_def (-1) k (gravPotential ρ) x v).symm]
    exact isDistributionalVlasovSol_polytropicAnsatz (-1) hk hU_cd2
  have hsteady := isVlasovPoissonSteadyState_of_fixedPt hfix_pt
    (fun e _ ↦ posPartRpow_nonneg k (-1 - e)) zero_lt_one hρtilde_pos hf_int hU_cd2 hΔ hU_lim
    hvlasov
  refine ⟨ρ, hg_cont.comp continuous_norm, fun x ↦ hg_nn ‖x‖,
    fun x y hxy ↦ congrArg gStar hxy,
    fun x y hxy ↦ hg_anti (norm_nonneg x) (norm_nonneg y) hxy,
    fun x hx1 ↦ hg_supp ‖x‖ hx1,
    hmass, hamp_pos, hfix_pt, ?_⟩
  simpa only [Φ, polytropicAnsatz_def] using hsteady

/-! ### 3. Concrete Intended-Domain Benchmarks and Unconditional Section 2 Counterexample -/

/-- At the waterbag exponent `k = 0` and critical exponent `p = 2` (where `T(D)` is unbounded in
`L^2(B)`), `polytropicOperator` nevertheless admits a fixed point in `polytropeSpace 2`. -/
theorem exists_fixedPt_polytropicOperator_zero_two :
    ∃ ρ ∈ polytropeSpace 2,
      Function.IsFixedPt
        (polytropicOperator (p := 2)
          (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
          (k := 0) (by norm_num)) ρ :=
  exists_fixedPt_polytropicOperator (by norm_num) (by norm_num)
    (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)

/-- Unconditional prefactor counterexample on an actual continuous, spherically symmetric,
compactly supported Vlasov-Poisson steady-state density of mass `1` on `ℝ³`:
`ρ` is a fixed point of `massPreservingOpGen 1 Φ sphericalAngMomSq`, and `A(ρ̃) Φ(E, L)` forms a
unit-mass Vlasov-Poisson steady state, whereas neither `A(ρ)⁻¹ ρ̃` nor `A(ρ̃)⁻¹ ρ̃` recovers `ρ`. -/
theorem exists_section2_prefactor_counterexample :
    ∃ (Φ : ℝ → ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ e l, 0 ≤ Φ e l) ∧
      Continuous ρ ∧
      (∀ x, 0 ≤ ρ x) ∧
      (∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) ∧
      (∀ x, 1 ≤ ‖x‖ → ρ x = 0) ∧
      ∫ x, ρ x = 1 ∧
      (∀ x, massPreservingOpGen 1 Φ sphericalAngMomSq ρ x = ρ x) ∧
      IsVlasovPoissonSteadyState 1
        (fun x v ↦
          amplitudeGen 1 (inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ)) *
            Φ (particleEnergy (gravPotential ρ) x v) (sphericalAngMomSq x v))
        ρ (gravPotential ρ) ∧
      (∃ x, (amplitudeGen 1 ρ)⁻¹ *
        inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ) x ≠ ρ x) ∧
      (∃ x, (amplitudeGen 1 (inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ)))⁻¹ *
        inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ) x ≠ ρ x) := by
  obtain ⟨ρ, hρ_cont, hρ_nn, hρ_rot, _, hρ_supp, hρ_mass, hamp0_pos, hfix0, hsteady0⟩ :=
    exists_polytropic_vlasovPoissonSteadyState (k := 0) (by norm_num) (by norm_num)
      sphericalAngMomSq
  let Φ₀ : ℝ → ℝ → ℝ := fun E _ ↦ posPartRpow 0 (-1 - E)
  let A₀ : ℝ := amplitudeGen 1 (inducedDensityGen Φ₀ sphericalAngMomSq (gravPotential ρ))
  have hA₀_pos : 0 < A₀ := hamp0_pos
  let c : ℝ := 2 * A₀
  have hc_pos : 0 < c := by positivity
  let Φ : ℝ → ℝ → ℝ := fun E l ↦ c * Φ₀ E l
  have hρtilde_eq : ∀ x : E3,
      inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ) x = 2 * ρ x := fun x ↦ by
    calc inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ) x
        = c * inducedDensityGen Φ₀ sphericalAngMomSq (gravPotential ρ) x := by
          rw [inducedDensityGen_def, inducedDensityGen_def, ← integral_const_mul]
      _ = 2 * (A₀ * inducedDensityGen Φ₀ sphericalAngMomSq (gravPotential ρ) x) := by
          dsimp [c]; ring
      _ = 2 * massPreservingOpGen 1 Φ₀ sphericalAngMomSq ρ x := by
          rw [massPreservingOpGen_def]
      _ = 2 * ρ x := by rw [hfix0 x]
  have hρ_ne : ∃ x : E3, ρ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ x : E3, ρ x = 0 := by simp [hall]
    linarith [hρ_mass, hzero]
  obtain ⟨hfix_Φ, hbad1, hbad2⟩ := section2_prefactor_counterexample hρ_mass hρ_ne hρtilde_eq
  have hint_tilde : ∫ x : E3, inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ) x = 2 := by
    simp_rw [hρtilde_eq]
    rw [integral_const_mul, hρ_mass, mul_one]
  have hfun_eq :
      (fun x v ↦
        amplitudeGen 1 (inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ)) *
          Φ (particleEnergy (gravPotential ρ) x v) (sphericalAngMomSq x v)) =
      (fun x v ↦ A₀ * polytropicAnsatz (-1) 0 (gravPotential ρ) x v) := by
    ext x v
    rw [amplitudeGen_def, hint_tilde, polytropicAnsatz_def]
    dsimp [Φ, Φ₀, c]
    ring
  have hsteady : IsVlasovPoissonSteadyState 1
      (fun x v ↦
        amplitudeGen 1 (inducedDensityGen Φ sphericalAngMomSq (gravPotential ρ)) *
          Φ (particleEnergy (gravPotential ρ) x v) (sphericalAngMomSq x v))
      ρ (gravPotential ρ) := by
    rw [hfun_eq]
    exact hsteady0
  exact ⟨Φ, ρ, fun e _ ↦ mul_nonneg hc_pos.le (posPartRpow_nonneg 0 (-1 - e)),
    hρ_cont, hρ_nn, hρ_rot, hρ_supp, hρ_mass, hfix_Φ, hsteady, hbad1, hbad2⟩

end SteadyStateExistence

end Papers.arxiv_2412_01544
