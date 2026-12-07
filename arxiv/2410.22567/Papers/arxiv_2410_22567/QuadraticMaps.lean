module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_22567.DenselyScattered
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Quadratic Optimal Transport Maps on Locally-Uniformly Non-Branching Spaces

This module formalizes the main theorems of Section 3 of Shucheng Li, Mattia Magnabosco, and
Timo Schultz,
*Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*
(`arXiv:2410.22567`, 2024):

- Theorems `thm:NonBranch+ DenselyScattered -> !OTM` and `thm:main2`: on a Polish geodesic
  locally-uniformly non-branching metric space `(X, d)`, for every densely scattered probability
  measure `μ` (`IsDenselyScattered μ`) and every probability measure `ν` with
  `HasOptimalTransportPlan sqDistCost μ ν` (or `HasFiniteMoment 2 μ` and `HasFiniteMoment 2 ν`),
  there exists a unique optimal transport plan and a `μ`-a.e. unique Monge optimal transport map
  for `c(x, y) = d(x, y)²` (`isInducedByMap_of_nonbranching_denselyScattered`,
  `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered`,
  `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2`).
- Corollary `cor:final`: on a Polish geodesic locally-uniformly non-branching metric space
  equipped with a locally finite, locally doubling reference measure `m`, every `μ ≪ m`
  admits a unique optimal transport plan and Monge map for `d²`
  (`exists_unique_optimalPlan_and_map_of_nonbranching_ac_locallyDoubling`).

## Main declarations

In namespace `Papers.arxiv_2410_22567`:

- `isInducedByMap_of_nonbranching_denselyScattered`
- `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered`
- `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2`
- `exists_unique_optimalPlan_and_map_of_nonbranching_ac_locallyDoubling`
- `exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists`
- `exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists_p2`
- `exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists_ac_locallyDoubling`
- `isInducedByMap_of_nonbranchingExists_denselyScattered_countable`
- `exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable`
- `exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable_p2`
- `exists_unique_optimalPlan_and_map_of_nonbranchingExists_ac_locallyDoubling_countable`

## Source correspondence

- `main.tex` (`arXiv:2410.22567`):
  - Section 1 (Theorem 1.2, `thm:main2`, lines 216–218) and Section 3
    (Theorem 3.8, `thm:NonBranch+ DenselyScattered -> !OTM`, lines 749–878):
    `isInducedByMap_of_nonbranching_denselyScattered`,
    `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered`,
    `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2`,
    `exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists`,
    `exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists_p2`,
    `isInducedByMap_of_nonbranchingExists_denselyScattered_countable`,
    `exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable`,
    `exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable_p2`.
  - Section 3 (Corollary 3.10, `cor:final`, lines 882–885):
    `exists_unique_optimalPlan_and_map_of_nonbranching_ac_locallyDoubling`,
    `exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists_ac_locallyDoubling`,
    `exists_unique_optimalPlan_and_map_of_nonbranchingExists_ac_locallyDoubling_countable`.

## Formalization Notes

See `README.md#formalization-notes` for the atomlessness, geodesic, and non-branching
hypotheses in Theorem `thm:NonBranch+ DenselyScattered -> !OTM`, Theorem `thm:main2`, and
Corollary `cor:final`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2410_22567

section MainTheorem2

variable {X : Type*} [MetricSpace X] [PolishSpace X] [IsGeodesicSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [PolishSpace X] [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Shared cost-contradiction helper for Case 1: given `0 < dist xtilde x < F0 / L_F` with
`xtilde` in the `ε`-cone of a geodesic `γ` from `x` to `y` at time `t : I` where the Dini
lower bound `-(1 - ρ) * dist x y * t ≤ dist (γ t) z - dist x z` holds, derive a contradiction
with `sqDistCost`-cyclical monotonicity of `Γ`. -/
private lemma case1_cost_contra
    {Γ : Set (X × X)} (hΓ_cm : IsCyclicallyMonotone sqDistCost Γ)
    {x y z xtilde : X} (hxy_Γ : (x, y) ∈ Γ) (hxz_Γ : (xtilde, z) ∈ Γ)
    {γ : C(I, X)} (hγ : γ ∈ geodesicPaths X) (hγ0 : γ 0 = x) (hγ1 : γ 1 = y)
    {δ ρ ε : ℝ} (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (h1mρ_nn : 0 ≤ 1 - ρ)
    (hxz_bound : dist x z ≤ (1 + δ) * dist x y)
    {t : I} (ht_pos : 0 < (t : ℝ)) (ht_cone : dist xtilde (γ t) ≤ (t : ℝ) * ε)
    (hdini_bound : -(1 - ρ) * dist x y * (t : ℝ) ≤ dist (γ t) z - dist x z)
    (hF0_lt : dist xtilde x *
        ((dist x y - ε) / 2 + (dist x y * (1 - ρ) + ε) / 2 + 1) <
      dist x y * (dist x y - ε) - (1 + δ) * dist x y * (dist x y * (1 - ρ) + ε)) :
    False := by
  let d : ℝ := dist x y
  let d0 : ℝ := dist xtilde x
  have hd_nn : 0 ≤ d := dist_nonneg
  have hγ' := mem_geodesicPaths_iff.mp hγ
  have hγt_y : dist (γ t) y = (1 - (t : ℝ)) * d := by
    rw [← hγ1, hγ' t 1, hγ0, hγ1]
    rw [Set.Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  have hdist_xtilde_y : dist xtilde y ≤ d - (t : ℝ) * (d - ε) := by
    calc dist xtilde y ≤ dist xtilde (γ t) + dist (γ t) y := dist_triangle _ _ _
      _ ≤ (t : ℝ) * ε + (1 - (t : ℝ)) * d := by rw [hγt_y]; linarith
      _ = d - (t : ℝ) * (d - ε) := by ring
  have hε_le_d : ε ≤ d := by
    by_contra hlt
    push Not at hlt
    have h1 : d * (d - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd_nn (sub_nonpos.mpr hlt.le)
    have h2 : 0 ≤ (1 + δ) * d * (d * (1 - ρ) + ε) := by positivity
    have h3 : 0 ≤ d0 * ((d - ε) / 2 + (d * (1 - ρ) + ε) / 2 + 1) := by
      have hsub_ge : d * (1 - ρ) + ε + (d - ε) = d * (1 - ρ) + d := by ring
      have : 0 ≤ (d - ε) / 2 + (d * (1 - ρ) + ε) / 2 + 1 := by nlinarith
      exact mul_nonneg dist_nonneg this
    linarith
  have hCost1 : 2 * (t : ℝ) * (d - d0 / 2) * (d - ε) ≤ d ^ 2 - dist xtilde y ^ 2 := by
    have hsum_ge : 2 * d - d0 ≤ d + dist xtilde y := by
      have htri : dist x y ≤ dist x xtilde + dist xtilde y := dist_triangle _ _ _
      rw [dist_comm x xtilde] at htri
      dsimp only [d, d0]; linarith
    have hdiff_ge : (t : ℝ) * (d - ε) ≤ d - dist xtilde y := by linarith
    have hfac : d ^ 2 - dist xtilde y ^ 2 = (d + dist xtilde y) * (d - dist xtilde y) := by ring
    rw [hfac]
    have hmul : (2 * d - d0) * ((t : ℝ) * (d - ε)) ≤ (d + dist xtilde y) * (d - dist xtilde y) :=
      mul_le_mul hsum_ge hdiff_ge (mul_nonneg t.2.1 (sub_nonneg.mpr hε_le_d))
        (add_nonneg hd_nn dist_nonneg)
    linarith [show (2 * d - d0) * ((t : ℝ) * (d - ε)) =
      2 * (t : ℝ) * (d - d0 / 2) * (d - ε) by ring]
  have hCost2 : -2 * (t : ℝ) * ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε) ≤
      dist xtilde z ^ 2 - dist x z ^ 2 := by
    have hdiff_z : -((t : ℝ) * (d * (1 - ρ) + ε)) ≤ dist xtilde z - dist x z := by
      have htri : dist (γ t) z ≤ dist (γ t) xtilde + dist xtilde z := dist_triangle _ _ _
      rw [dist_comm (γ t) xtilde] at htri
      linarith
    have hsum_z : dist x z + dist xtilde z ≤ 2 * ((1 + δ) * d + d0 / 2) := by
      have htri : dist xtilde z ≤ dist xtilde x + dist x z := dist_triangle _ _ _
      dsimp only [d0]; linarith
    have hnn1 : 0 ≤ dist x z + dist xtilde z := add_nonneg dist_nonneg dist_nonneg
    have hmul1 : -((dist x z + dist xtilde z) * ((t : ℝ) * (d * (1 - ρ) + ε))) ≤
        (dist x z + dist xtilde z) * (dist xtilde z - dist x z) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hdiff_z hnn1
    have hmul2 : (dist x z + dist xtilde z) * ((t : ℝ) * (d * (1 - ρ) + ε)) ≤
        (2 * ((1 + δ) * d + d0 / 2)) * ((t : ℝ) * (d * (1 - ρ) + ε)) :=
      mul_le_mul_of_nonneg_right hsum_z (mul_nonneg t.2.1 (by positivity))
    have hfac : dist xtilde z ^ 2 - dist x z ^ 2 =
        (dist x z + dist xtilde z) * (dist xtilde z - dist x z) := by ring
    linarith [hfac,
      show -(2 * ((1 + δ) * d + d0 / 2) * ((t : ℝ) * (d * (1 - ρ) + ε))) =
        -2 * (t : ℝ) * ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε) by ring]
  have hFd0_pos : 0 < (d - d0 / 2) * (d - ε) -
      ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε) := by
    have hrew : (d - d0 / 2) * (d - ε) - ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε) =
        (d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε)) -
          d0 * ((d - ε) / 2 + (d * (1 - ρ) + ε) / 2) := by ring
    rw [hrew]
    have hle : d0 * ((d - ε) / 2 + (d * (1 - ρ) + ε) / 2) ≤
        d0 * ((d - ε) / 2 + (d * (1 - ρ) + ε) / 2 + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
    dsimp only [d, d0] at hF0_lt ⊢
    linarith
  have hstrict : dist xtilde y ^ 2 + dist x z ^ 2 < dist x y ^ 2 + dist xtilde z ^ 2 := by
    have hsum_pos : 0 < 2 * (t : ℝ) * ((d - d0 / 2) * (d - ε) -
        ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε)) := mul_pos (by linarith) hFd0_pos
    have h_eq : 2 * (t : ℝ) * ((d - d0 / 2) * (d - ε) -
        ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε)) =
        2 * (t : ℝ) * (d - d0 / 2) * (d - ε) +
        (-2 * (t : ℝ) * ((1 + δ) * d + d0 / 2) * (d * (1 - ρ) + ε)) := by ring
    dsimp only [d] at hCost1 hCost2 hsum_pos h_eq
    linarith
  have hcm2 := hΓ_cm.add_le_add_swap hxy_Γ hxz_Γ
  simp only [sqDistCost_apply] at hcm2
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hcm2
  linarith

omit [PolishSpace X] [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma dist_pos_of_mem_ball {x0 y0 z0 x y : X} {r : ℝ}
    (hr_r₂ : r ≤ (1 / 3) * min (dist x0 y0) (dist y0 z0))
    (hx_ball : x ∈ ball x0 r) (hy_ball : y ∈ ball y0 r) :
    0 < dist x y := by
  have h1 : dist x0 y0 ≤ dist x0 x + dist x y + dist y y0 :=
    (dist_triangle x0 y y0).trans (add_le_add_left (dist_triangle x0 x y) _)
  have h2 : dist x0 x < r := by rw [dist_comm]; exact mem_ball.mp hx_ball
  have h3 : dist y y0 < r := mem_ball.mp hy_ball
  have h4 : r ≤ (1 / 3) * dist x0 y0 :=
    hr_r₂.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  linarith [dist_nonneg (x := x0) (y := x)]

omit [PolishSpace X] [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma dist_sub_two_mul_le {x0 y0 x y : X} {r₁ : ℝ}
    (hx_dist : dist x x0 < r₁) (hy_dist : dist y y0 < r₁) :
    dist x0 y0 - 2 * r₁ ≤ dist x y := by
  have htri : dist x0 y0 ≤ dist x0 x + dist x y + dist y y0 :=
    (dist_triangle x0 y y0).trans (add_le_add_left (dist_triangle x0 x y) _)
  rw [dist_comm x0 x] at htri
  linarith

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- **Case 1 contradiction helper (`dist x0 y0 = dist x0 z0`)**: given `y0 ≠ z0`,
`dist x0 y0 = dist x0 z0`, a `sqDistCost`-cyclically monotone set `Γ`, a nested family
`E : ℝ → Set X` of points with `Γ`-partners in `ball y0 r` and `ball z0 r`, and the ability to
find good density + cone points in `ball x0 r ∩ E r` and cone intersections `0 < dist xtilde x < D`,
derive a contradiction from `IsLocallyUniformlyNonBranching X`. -/
private lemma case1_contra
    (hnb : IsLocallyUniformlyNonBranching X) {Γ : Set (X × X)}
    (hΓ_cm : IsCyclicallyMonotone sqDistCost Γ)
    {x0 y0 z0 : X} (hyz0 : y0 ≠ z0) (heq : dist x0 z0 = dist x0 y0)
    {E : ℝ → Set X}
    (hE_y : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ y ∈ ball y0 r, (x, y) ∈ Γ)
    (hE_z : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ z ∈ ball z0 r, (x, z) ∈ Γ)
    (hgood : ∀ r > (0 : ℝ), ∃ x ∈ ball x0 r, x ∈ E r ∧
      ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
        ∃ xtilde ∈ geodesicCone γ ε ∩ E r, 0 < dist xtilde x ∧ dist xtilde x < D) :
    False := by
  have hxy0_pos : 0 < dist x0 y0 := by
    by_contra h0
    have h0' : dist x0 y0 = 0 := le_antisymm (not_lt.mp h0) dist_nonneg
    have hxz0 : dist x0 z0 = 0 := heq.trans h0'
    exact hyz0 ((dist_eq_zero.mp h0').symm.trans (dist_eq_zero.mp hxz0))
  obtain ⟨r₀, hr₀, ρ₀, hρ₀, hdist_sub⟩ := hnb.dist_geodesic_sub_ge hyz0 heq.symm
  let ρ : ℝ := min ρ₀ (1 / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have h1mρ_pos : 0 < 1 - ρ := by linarith [min_le_right ρ₀ (1 / 2 : ℝ)]
  let δ : ℝ := (ρ / (1 - ρ)) / 2
  have hδ_pos : 0 < δ := by positivity
  have hprod_lt1 : (1 + δ) * (1 - ρ) < 1 := by
    have h1 : δ * (1 - ρ) = ρ / 2 := by dsimp only [δ]; field_simp [h1mρ_pos.ne']
    nlinarith
  let r₁ : ℝ := (δ * dist x0 y0) / (4 + 2 * δ)
  have hr₁_pos : 0 < r₁ := by positivity
  let r₂ : ℝ := (1 / 3) * min (dist x0 y0) (dist y0 z0)
  have hr₂_pos : 0 < r₂ := mul_pos (by norm_num) (lt_min hxy0_pos (dist_pos.mpr hyz0))
  let r : ℝ := min (r₀ / 2) (min r₁ r₂)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (lt_min hr₁_pos hr₂_pos)
  have hr_le_r₀2 : r ≤ r₀ / 2 := min_le_left _ _
  have hr_le_r₀ : r ≤ r₀ := hr_le_r₀2.trans (half_le_self hr₀.le)
  have hr_le_r₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_r₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x, hx_ball, hx_Er, hx_hit⟩ := hgood r hr_pos
  obtain ⟨y, hy_ball, hxy_Γ⟩ := hE_y hx_Er
  let d : ℝ := dist x y
  have hd_pos : 0 < d := dist_pos_of_mem_ball hr_le_r₂ hx_ball hy_ball
  have hfact3 : ∀ z ∈ ball z0 r, dist x z ≤ (1 + δ) * d := by
    intro z hz
    have hx_dist : dist x x0 < r₁ := lt_of_lt_of_le (mem_ball.mp hx_ball) hr_le_r₁
    have hy_dist : dist y y0 < r₁ := lt_of_lt_of_le (mem_ball.mp hy_ball) hr_le_r₁
    have hz_dist : dist z z0 < r₁ := lt_of_lt_of_le (mem_ball.mp hz) hr_le_r₁
    have hxz_le : dist x z ≤ dist x0 y0 + 2 * r₁ := by
      have htri : dist x z ≤ dist x x0 + dist x0 z0 + dist z0 z :=
        (dist_triangle x z0 z).trans (add_le_add_left (dist_triangle x x0 z0) _)
      rw [dist_comm z0 z, heq] at htri
      linarith
    have hxy_ge : dist x0 y0 - 2 * r₁ ≤ d := dist_sub_two_mul_le hx_dist hy_dist
    have hr₁_eq : (4 + 2 * δ) * r₁ = δ * dist x0 y0 := by
      dsimp only [r₁]; field_simp [show (4 : ℝ) + 2 * δ ≠ 0 by positivity]
    nlinarith
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := IsGeodesicSpace.exists_mem_geodesicPaths x y
  have hγ' := mem_geodesicPaths_iff.mp hγ
  have hgap : 0 < 1 - (1 + δ) * (1 - ρ) := sub_pos.mpr hprod_lt1
  let ε : ℝ := min (d / 2) (d * (1 - (1 + δ) * (1 - ρ)) / (4 + 2 * δ))
  have hε_pos : 0 < ε := lt_min (half_pos hd_pos) (by positivity)
  have hε_lt_d : ε < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd_pos)
  have hF0_pos : 0 < d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε) := by
    have h1 : ε * (4 + 2 * δ) ≤ d * (1 - (1 + δ) * (1 - ρ)) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h_alg : d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε) =
        d * (d * (1 - (1 + δ) * (1 - ρ)) - ε * (2 + δ)) := by ring
    have hε_pos_mul : 0 < ε * (2 + δ) := mul_pos hε_pos (by positivity)
    rw [h_alg]
    exact mul_pos hd_pos (by linarith)
  let F0 : ℝ := d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε)
  let L_F : ℝ := (d - ε) / 2 + (d * (1 - ρ) + ε) / 2 + 1
  have hLF_pos : 0 < L_F := by dsimp only [L_F]; nlinarith
  let D : ℝ := min (d / 2) (min ((r₀ / 2) * (d - ε) / (d + 1)) (F0 / L_F))
  have hD_pos : 0 < D := lt_min (half_pos hd_pos) (lt_min (by positivity) (by positivity))
  obtain ⟨xtilde, ⟨hxtilde_cone, hxtilde_Er⟩, _, hd0_ltD⟩ := hx_hit γ hγ hγ0 ε hε_pos D hD_pos
  obtain ⟨z, hz_ball, hxz_Γ⟩ := hE_z hxtilde_Er
  obtain ⟨t, ht_cone⟩ := mem_geodesicCone_iff.mp hxtilde_cone
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h0 ↦ by
    have ht0 : t = 0 := Subtype.ext h0.symm
    rw [ht0, Set.Icc.coe_zero, zero_mul, hγ0] at ht_cone
    linarith [‹0 < dist xtilde x›]
  have hγt_x : dist (γ t) x = (t : ℝ) * d := by
    rw [← hγ0, hγ' t 0, hγ0, hγ1]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1, d]
  have hd0_ge : (d - ε) * (t : ℝ) ≤ dist xtilde x := by
    have htri : dist (γ t) x ≤ dist (γ t) xtilde + dist xtilde x := dist_triangle _ _ _
    rw [hγt_x, dist_comm (γ t) xtilde] at htri
    linarith
  have hγ_in_r₀ : ∀ s : I, s ≤ t → γ s ∈ ball x0 r₀ := by
    intro s hs
    have hs_real : (s : ℝ) ≤ (t : ℝ) := hs
    have hγs_x : dist (γ s) x = (s : ℝ) * d := by
      rw [← hγ0, hγ' s 0, hγ0, hγ1]
      simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg s.2.1, d]
    have hd0_lt_b : dist xtilde x < (r₀ / 2) * (d - ε) / (d + 1) :=
      lt_of_lt_of_le hd0_ltD ((min_le_right _ _).trans (min_le_left _ _))
    have ht_d_lt : (t : ℝ) * d < r₀ / 2 := by
      have h1 : (d - ε) * (t : ℝ) < (r₀ / 2) * (d - ε) / (d + 1) := lt_of_le_of_lt hd0_ge hd0_lt_b
      have h2 := (lt_div_iff₀ (show (0 : ℝ) < d + 1 by positivity)).mp h1
      nlinarith
    rw [mem_ball]
    calc dist (γ s) x0 ≤ dist (γ s) x + dist x x0 := dist_triangle _ _ _
      _ = (s : ℝ) * d + dist x x0 := by rw [hγs_x]
      _ ≤ (t : ℝ) * d + dist x x0 :=
          add_le_add_left (mul_le_mul_of_nonneg_right hs_real hd_pos.le) _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add ht_d_lt (lt_of_lt_of_le (mem_ball.mp hx_ball) hr_le_r₀2)
      _ = r₀ := by ring
  have hdini_bound : -(1 - ρ) * d * (t : ℝ) ≤ dist (γ t) z - dist x z := by
    have h := hdist_sub x (ball_subset_ball hr_le_r₀ hx_ball)
      y (ball_subset_ball hr_le_r₀ hy_ball)
      z (ball_subset_ball hr_le_r₀ hz_ball) γ hγ hγ0 hγ1 t hγ_in_r₀
    have hρ_mono : -(1 - ρ) * d * (t : ℝ) ≤ -(1 - ρ₀) * d * (t : ℝ) := by
      have h1 : -(1 - ρ) ≤ -(1 - ρ₀) := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd_pos.le) t.2.1
    exact hρ_mono.trans h
  have hF0_lt : dist xtilde x * L_F < F0 :=
    (lt_div_iff₀ hLF_pos).mp (lt_of_lt_of_le hd0_ltD ((min_le_right _ _).trans (min_le_right _ _)))
  exact case1_cost_contra hΓ_cm hxy_Γ hxz_Γ hγ hγ0 hγ1 hδ_pos.le hε_pos.le h1mρ_pos.le
    (hfact3 z hz_ball) ht_pos ht_cone hdini_bound hF0_lt

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- **Case 2 contradiction helper (`dist x0 z0 < dist x0 y0`)**: using only the geodesic space
property and strict convexity of `r ↦ r²`, derive a contradiction with `sqDistCost`-cyclical
monotonicity. -/
private lemma case2_contra
    {Γ : Set (X × X)} (hΓ_cm : IsCyclicallyMonotone sqDistCost Γ)
    {x0 y0 z0 : X} (hyz0 : y0 ≠ z0) (hlt : dist x0 z0 < dist x0 y0)
    {E : ℝ → Set X}
    (hE_y : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ y ∈ ball y0 r, (x, y) ∈ Γ)
    (hE_z : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ z ∈ ball z0 r, (x, z) ∈ Γ)
    (hgood : ∀ r > (0 : ℝ), ∃ x ∈ ball x0 r, x ∈ E r ∧
      ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
        ∃ xtilde ∈ geodesicCone γ ε ∩ E r, 0 < dist xtilde x ∧ dist xtilde x < D) :
    False := by
  have hxy0_pos : 0 < dist x0 y0 := lt_of_le_of_lt dist_nonneg hlt
  let δ : ℝ := (dist x0 y0 - dist x0 z0) / (2 * dist x0 y0)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith [dist_nonneg (x := x0) (y := z0)]
  have hgap2 : dist x0 z0 < (1 - δ) * dist x0 y0 := by
    have h1 : δ * dist x0 y0 = (dist x0 y0 - dist x0 z0) / 2 := by
      dsimp only [δ]; field_simp [hxy0_pos.ne']
    linarith
  let r₁ : ℝ := ((1 - δ) * dist x0 y0 - dist x0 z0) / 4
  have hr₁_pos : 0 < r₁ := by positivity
  let r₂ : ℝ := (1 / 3) * min (dist x0 y0) (dist y0 z0)
  have hr₂_pos : 0 < r₂ := mul_pos (by norm_num) (lt_min hxy0_pos (dist_pos.mpr hyz0))
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_le_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_le_r₂ : r ≤ r₂ := min_le_right _ _
  obtain ⟨x, hx_ball, hx_Er, hx_hit⟩ := hgood r hr_pos
  obtain ⟨y, hy_ball, hxy_Γ⟩ := hE_y hx_Er
  let d : ℝ := dist x y
  have hd_pos : 0 < d := dist_pos_of_mem_ball hr_le_r₂ hx_ball hy_ball
  have hfact3 : ∀ z ∈ ball z0 r, dist x z ≤ (1 - δ) * d := by
    intro z hz
    have hx_dist : dist x x0 < r₁ := lt_of_lt_of_le (mem_ball.mp hx_ball) hr_le_r₁
    have hy_dist : dist y y0 < r₁ := lt_of_lt_of_le (mem_ball.mp hy_ball) hr_le_r₁
    have hz_dist : dist z z0 < r₁ := lt_of_lt_of_le (mem_ball.mp hz) hr_le_r₁
    have hxz_le : dist x z ≤ dist x0 z0 + 2 * r₁ := by
      have htri : dist x z ≤ dist x x0 + dist x0 z0 + dist z0 z :=
        (dist_triangle x z0 z).trans (add_le_add_left (dist_triangle x x0 z0) _)
      rw [dist_comm z0 z] at htri
      linarith
    have hxy_ge : dist x0 y0 - 2 * r₁ ≤ d := dist_sub_two_mul_le hx_dist hy_dist
    have hr₁_eq : 4 * r₁ = (1 - δ) * dist x0 y0 - dist x0 z0 := by dsimp only [r₁]; ring
    nlinarith
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := IsGeodesicSpace.exists_mem_geodesicPaths x y
  have hγ' := mem_geodesicPaths_iff.mp hγ
  let ε : ℝ := δ * d / (4 - 2 * δ)
  have hε_pos : 0 < ε := div_pos (mul_pos hδ_pos hd_pos) (by linarith)
  have hε_lt_d : ε < d := by
    dsimp only [ε]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hG0_pos : 0 < d * (d - ε) - (1 - δ) * d * (d + ε) := by
    have h_alg : d * (d - ε) - (1 - δ) * d * (d + ε) = d * (δ * d - (2 - δ) * ε) := by ring
    have h1 : ε * (4 - 2 * δ) = δ * d := by
      dsimp only [ε]
      exact div_mul_cancel₀ (δ * d) (by linarith)
    have h2 : (2 - δ) * ε < δ * d := by
      have : 0 < (2 - δ) * ε := mul_pos (by linarith) hε_pos
      linarith
    rw [h_alg]
    exact mul_pos hd_pos (by linarith)
  let G0 : ℝ := d * (d - ε) - (1 - δ) * d * (d + ε)
  let L_G : ℝ := d + 1
  have hLG_pos : 0 < L_G := by positivity
  let D : ℝ := min (d / 2) (G0 / L_G)
  have hD_pos : 0 < D := lt_min (half_pos hd_pos) (by positivity)
  obtain ⟨xtilde, ⟨hxtilde_cone, hxtilde_Er⟩, hd0_pos, hd0_ltD⟩ := hx_hit γ hγ hγ0 ε hε_pos D hD_pos
  let d0 : ℝ := dist xtilde x
  obtain ⟨z, hz_ball, hxz_Γ⟩ := hE_z hxtilde_Er
  obtain ⟨t, ht_cone⟩ := mem_geodesicCone_iff.mp hxtilde_cone
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h0 ↦ by
    have ht0 : t = 0 := Subtype.ext h0.symm
    rw [ht0, Set.Icc.coe_zero, zero_mul, hγ0] at ht_cone
    linarith
  have ht_nonneg : 0 ≤ (t : ℝ) := t.2.1
  have ht_le_one : (t : ℝ) ≤ 1 := t.2.2
  have hγt_x : dist (γ t) x = (t : ℝ) * d := by
    rw [← hγ0, hγ' t 0, hγ0, hγ1]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg ht_nonneg, d]
  have hγt_y : dist (γ t) y = (1 - (t : ℝ)) * d := by
    rw [← hγ1, hγ' t 1, hγ0, hγ1]
    rw [Set.Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le_one)]
  have hd0_le_t : d0 ≤ (t : ℝ) * (d + ε) := by
    have htri : dist xtilde x ≤ dist xtilde (γ t) + dist (γ t) x := dist_triangle _ _ _
    rw [hγt_x] at htri
    dsimp only [d0]; linarith
  have hdist_xtilde_y : dist xtilde y ≤ d - (t : ℝ) * (d - ε) := by
    calc dist xtilde y ≤ dist xtilde (γ t) + dist (γ t) y := dist_triangle _ _ _
      _ ≤ (t : ℝ) * ε + (1 - (t : ℝ)) * d := by rw [hγt_y]; linarith
      _ = d - (t : ℝ) * (d - ε) := by ring
  have hCost1 : 2 * (t : ℝ) * (d - d0 / 2) * (d - ε) ≤ d ^ 2 - dist xtilde y ^ 2 := by
    have hsum_ge : 2 * d - d0 ≤ d + dist xtilde y := by
      have htri : dist x y ≤ dist x xtilde + dist xtilde y := dist_triangle _ _ _
      rw [dist_comm x xtilde] at htri
      dsimp only [d, d0]; linarith
    have hdiff_ge : (t : ℝ) * (d - ε) ≤ d - dist xtilde y := by linarith
    have hfac : d ^ 2 - dist xtilde y ^ 2 = (d + dist xtilde y) * (d - dist xtilde y) := by ring
    rw [hfac]
    have hmul : (2 * d - d0) * ((t : ℝ) * (d - ε)) ≤ (d + dist xtilde y) * (d - dist xtilde y) :=
      mul_le_mul hsum_ge hdiff_ge (mul_nonneg ht_nonneg (by linarith))
        (add_nonneg hd_pos.le dist_nonneg)
    linarith [show (2 * d - d0) * ((t : ℝ) * (d - ε)) =
      2 * (t : ℝ) * (d - d0 / 2) * (d - ε) by ring]
  have hCost2 : -2 * (t : ℝ) * ((1 - δ) * d + d0 / 2) * (d + ε) ≤
      dist xtilde z ^ 2 - dist x z ^ 2 := by
    have hdiff_z : -((t : ℝ) * (d + ε)) ≤ dist xtilde z - dist x z := by
      have htri : dist x z ≤ dist x xtilde + dist xtilde z := dist_triangle _ _ _
      rw [dist_comm x xtilde] at htri
      dsimp only [d0] at hd0_le_t; linarith
    have hsum_z : dist x z + dist xtilde z ≤ 2 * ((1 - δ) * d + d0 / 2) := by
      have htri : dist xtilde z ≤ dist xtilde x + dist x z := dist_triangle _ _ _
      have hf3 := hfact3 z hz_ball
      dsimp only [d0]; linarith
    have hnn1 : 0 ≤ dist x z + dist xtilde z := add_nonneg dist_nonneg dist_nonneg
    have hmul1 : -((dist x z + dist xtilde z) * ((t : ℝ) * (d + ε))) ≤
        (dist x z + dist xtilde z) * (dist xtilde z - dist x z) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hdiff_z hnn1
    have hmul2 : (dist x z + dist xtilde z) * ((t : ℝ) * (d + ε)) ≤
        (2 * ((1 - δ) * d + d0 / 2)) * ((t : ℝ) * (d + ε)) :=
      mul_le_mul_of_nonneg_right hsum_z (mul_nonneg ht_nonneg (by positivity))
    have hfac : dist xtilde z ^ 2 - dist x z ^ 2 =
        (dist x z + dist xtilde z) * (dist xtilde z - dist x z) := by ring
    linarith [hfac,
      show -(2 * ((1 - δ) * d + d0 / 2) * ((t : ℝ) * (d + ε))) =
        -2 * (t : ℝ) * ((1 - δ) * d + d0 / 2) * (d + ε) by ring]
  have hGd0_pos : 0 < (d - d0 / 2) * (d - ε) - ((1 - δ) * d + d0 / 2) * (d + ε) := by
    have hrew : (d - d0 / 2) * (d - ε) - ((1 - δ) * d + d0 / 2) * (d + ε) = G0 - d0 * d := by
      dsimp only [G0]; ring
    rw [hrew]
    have hd0_lt_GL : d0 < G0 / L_G := lt_of_lt_of_le hd0_ltD (min_le_right _ _)
    have h1 : d0 * L_G < G0 := (lt_div_iff₀ hLG_pos).mp hd0_lt_GL
    have h2 : d0 * d ≤ d0 * L_G := by
      apply mul_le_mul_of_nonneg_left _ dist_nonneg
      dsimp only [L_G]; linarith
    linarith
  have hstrict : dist xtilde y ^ 2 + dist x z ^ 2 < dist x y ^ 2 + dist xtilde z ^ 2 := by
    have hsum_pos : 0 < 2 * (t : ℝ) *
        ((d - d0 / 2) * (d - ε) - ((1 - δ) * d + d0 / 2) * (d + ε)) :=
      mul_pos (by linarith) hGd0_pos
    have h_eq : 2 * (t : ℝ) * ((d - d0 / 2) * (d - ε) - ((1 - δ) * d + d0 / 2) * (d + ε)) =
        2 * (t : ℝ) * (d - d0 / 2) * (d - ε) +
        (-2 * (t : ℝ) * ((1 - δ) * d + d0 / 2) * (d + ε)) := by ring
    dsimp only [d] at hCost1 hCost2 hsum_pos h_eq
    linarith
  have hcm2 := hΓ_cm.add_le_add_swap hxy_Γ hxz_Γ
  simp only [sqDistCost_apply] at hcm2
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hcm2
  linarith

omit [PolishSpace X] [IsGeodesicSpace X] [BorelSpace X] in
/-- Helper: at a `μ`-open-ball density point `x` of a measurable set `A` with positive cone
lower density for every geodesic from `x`, every cone around every geodesic from `x` intersects `A`
in a point `xtilde ≠ x` arbitrarily close to `x`. -/
private lemma cone_hit_of_pos_dens
    {μ : Measure X} [IsFiniteMeasure μ] [NullSingletonClass μ] {A : Set X}
    (hA_meas : MeasurableSet A) {x : X}
    (hxd : Tendsto (fun s : ℝ ↦ μ (A ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hxc : ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
      (0 : ℝ≥0∞) <
        liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ))) :
    ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
      ∃ xtilde ∈ geodesicCone γ ε ∩ A, 0 < dist xtilde x ∧ dist xtilde x < D := by
  intro γ hγ hγ0 ε hε D hD
  have hlim_pos := hxc γ hγ hγ0 ε hε
  obtain ⟨η, hη0, hη_lt⟩ := exists_between (lt_min hlim_pos (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hη_lim : η < liminf (fun s : ℝ ↦ μ (geodesicCone γ ε ∩ ball x s) / μ (ball x s))
      (𝓝[>] (0 : ℝ)) := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_one : η < 1 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have h_ev_cone : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      η < μ (geodesicCone γ ε ∩ ball x s) / μ (ball x s) :=
    eventually_lt_of_lt_liminf hη_lim
  have h_ev_dens : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      1 - η < μ (A ∩ ball x s) / μ (ball x s) :=
    hxd.eventually
      (Ioi_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη0.ne'))
  obtain ⟨s, hs_cone, hs_dens, _, hs_ltD⟩ :=
    (h_ev_cone.and (h_ev_dens.and (Ioo_mem_nhdsGT hD))).exists
  have hball_pos : 0 < μ (ball x s) := by
    by_contra h0
    have h0' : μ (ball x s) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hsub0 : μ (geodesicCone γ ε ∩ ball x s) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans h0'.le) zero_le
    simp [h0', hsub0] at hs_cone
  have hball_fin : μ (ball x s) ≠ ∞ := measure_ne_top μ _
  have hne : (((geodesicCone γ ε ∩ ball x s) \ {x}) ∩ A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpart := measure_inter_add_sdiff (μ := μ) (ball x s) hA_meas
    rw [inter_comm (ball x s) A] at hpart
    have hcone_sdiff : μ (geodesicCone γ ε ∩ ball x s) ≤ μ (ball x s \ A) := by
      have h1 : μ (geodesicCone γ ε ∩ ball x s) ≤
          μ ((geodesicCone γ ε ∩ ball x s) \ {x}) + μ {x} :=
        (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
      rw [measure_singleton x, add_zero] at h1
      exact h1.trans (measure_mono fun w hw ↦ ⟨hw.1.2, fun hwE ↦ by
        have : w ∈ ((geodesicCone γ ε ∩ ball x s) \ {x}) ∩ A := ⟨hw, hwE⟩
        rw [hemp] at this; exact this⟩)
    have hsum_le : μ (geodesicCone γ ε ∩ ball x s) + μ (A ∩ ball x s) ≤ μ (ball x s) := by
      calc μ (geodesicCone γ ε ∩ ball x s) + μ (A ∩ ball x s)
          ≤ μ (ball x s \ A) + μ (A ∩ ball x s) := add_le_add_left hcone_sdiff _
        _ = μ (A ∩ ball x s) + μ (ball x s \ A) := add_comm _ _
        _ = μ (ball x s) := hpart
    have hsum_div : μ (geodesicCone γ ε ∩ ball x s) / μ (ball x s) +
        μ (A ∩ ball x s) / μ (ball x s) ≤ 1 := by
      rw [← ENNReal.add_div, ENNReal.div_le_iff hball_pos.ne' hball_fin, one_mul]
      exact hsum_le
    have hgt1 : (1 : ℝ≥0∞) < μ (geodesicCone γ ε ∩ ball x s) / μ (ball x s) +
        μ (A ∩ ball x s) / μ (ball x s) := by
      calc (1 : ℝ≥0∞) = η + (1 - η) := (add_tsub_cancel_of_le hη_one.le).symm
        _ < μ (geodesicCone γ ε ∩ ball x s) / μ (ball x s) +
              μ (A ∩ ball x s) / μ (ball x s) := ENNReal.add_lt_add hs_cone hs_dens
    exact not_lt_of_ge hsum_div hgt1
  obtain ⟨xtilde, ⟨⟨hx_cone, hx_ball⟩, hx_ne⟩, hx_A⟩ := hne
  exact ⟨xtilde, ⟨hx_cone, hx_A⟩, dist_pos.mpr hx_ne, (mem_ball.mp hx_ball).trans hs_ltD⟩

omit [IsGeodesicSpace X] in
/-- Helper: for a non-map-induced optimal coupling `π` for `sqDistCost`, restricting to a
compact product `K ×ˢ K` yields `π'`, a measurable `sqDistCost`-cyclically monotone concentration
set `Γ ⊆ K ×ˢ K`, and distinct support points `y0' ≠ z0'` of `diagProdMeasure π' π'.fst`. -/
private lemma with_branching_disintegration
    [Nonempty X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (X × X)} (hπ : IsOptimalCoupling sqDistCost π μ ν)
    (hfin : transportCost sqDistCost μ ν ≠ ∞) (hnot : ¬ IsInducedByMap π μ)
    (hcont : ∀ (K : Set X) (π' : Measure (X × X)) [IsProbabilityMeasure π']
      (Γ : Set (X × X)) (y0' z0' : X),
      IsCompact K → IsOptimalCoupling sqDistCost π' π'.fst π'.snd →
      transportCost sqDistCost π'.fst π'.snd ≠ ∞ → π'.fst ≪ μ → π'.snd ≪ ν →
      MeasurableSet Γ → IsCyclicallyMonotone sqDistCost Γ → Γ ⊆ K ×ˢ K →
      (∀ᵐ x ∂π'.fst, π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ = 0) →
      y0' ≠ z0' → (y0', z0') ∈ (diagProdMeasure π' π'.fst).support → False) :
    False := by
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  obtain ⟨K, hK_comp, hπK_pos, hnot_hat⟩ :=
    exists_restrict_compact_not_isInducedByMap hπ.toIsCoupling hnot
  set S : Set (X × X) := K ×ˢ K
  set π' : Measure (X × X) := (π S)⁻¹ • (π.restrict S)
  have hS_meas : MeasurableSet S :=
    hK_comp.isClosed.measurableSet.prod hK_comp.isClosed.measurableSet
  obtain ⟨hπ'_opt, hπ'_fin⟩ := isOptimalCoupling_restrict_normalized hπ hfin hS_meas hπK_pos
  have : IsProbabilityMeasure π' := ⟨by
    dsimp only [π']
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hπK_pos.ne' (measure_ne_top π S)]⟩
  have hμ'_ac_μ : π'.fst ≪ μ := by
    rw [← hπ.toIsCoupling.fst_eq]
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
    rw [Measure.fst_apply hA] at h0 ⊢
    dsimp only [π']
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_fst hA)]
    have : π (Prod.fst ⁻¹' A ∩ S) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans h0.le) zero_le
    rw [this, mul_zero]
  have hν'_ac_ν : π'.snd ≪ ν := by
    rw [← hπ.toIsCoupling.snd_eq]
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
    rw [Measure.snd_apply hA] at h0 ⊢
    dsimp only [π']
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_snd hA)]
    have : π (Prod.snd ⁻¹' A ∩ S) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans h0.le) zero_le
    rw [this, mul_zero]
  obtain ⟨Γ₀, hΓ₀_meas, hΓ₀_cm, hΓ₀_ae⟩ :=
    hπ'_opt.exists_isCyclicallyMonotone_of_lowerSemicontinuous
      lowerSemicontinuous_sqDistCost hπ'_fin
  set Γ : Set (X × X) := Γ₀ ∩ S
  have hΓ_meas : MeasurableSet Γ := hΓ₀_meas.inter hS_meas
  have hdis_Γ : ∀ᵐ x ∂π'.fst, π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ = 0 := by
    have hΓ_ae : π' Γᶜ = 0 := by
      rw [compl_inter]
      refine measure_union_null hΓ₀_ae ?_
      dsimp only [π']
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS_meas.compl, compl_inter_self,
        measure_empty, mul_zero]
    have hcomp := hπ'_opt.toIsCoupling.compProd_condKernel
    have hzero : (π'.fst ⊗ₘ π'.condKernel) Γᶜ = 0 := by rwa [hcomp]
    rw [Measure.compProd_apply hΓ_meas.compl] at hzero
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hΓ_meas.compl)).mp hzero
  obtain ⟨y0', z0', hyz0', hyz0'_supp⟩ :=
    exists_ne_mem_support_diagProdMeasure_of_not_induced hπ'_opt.toIsCoupling hnot_hat
  exact hcont K π' Γ y0' z0' hK_comp hπ'_opt hπ'_fin hμ'_ac_μ hν'_ac_ν hΓ_meas
    (hΓ₀_cm.mono inter_subset_left) inter_subset_right hdis_Γ hyz0' hyz0'_supp

omit [IsGeodesicSpace X] in
/-- Helper: `π'.fst` gives positive measure to `E_of π' Γ y0' z0' r` for every `r > 0`. -/
private lemma condKernel_E_of_pos
    [Nonempty X] {π' : Measure (X × X)} [IsProbabilityMeasure π'] {Γ : Set (X × X)}
    (hdis_Γ : ∀ᵐ x ∂π'.fst, π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ = 0)
    {y0' z0' : X} (hyz0'_supp : (y0', z0') ∈ (diagProdMeasure π' π'.fst).support)
    {r : ℝ} (hr : 0 < r) :
    0 < π'.fst {x : X | 0 < π'.condKernel x (ball y0' r ∩ (Prod.mk x ⁻¹' Γ)) ∧
      0 < π'.condKernel x (ball z0' r ∩ (Prod.mk x ⁻¹' Γ))} := by
  have : IsProbabilityMeasure π'.fst := by rw [Measure.fst]; infer_instance
  have hη_pos : 0 < diagProdMeasure π' π'.fst (ball y0' r ×ˢ ball z0' r) :=
    (Measure.mem_support_iff_forall (y0', z0')).mp hyz0'_supp _
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_self hr⟩)
  rw [diagProdMeasure_prod π' π'.fst isOpen_ball.measurableSet isOpen_ball.measurableSet] at hη_pos
  by_contra h0
  have h0' : π'.fst {x : X | 0 < π'.condKernel x (ball y0' r ∩ (Prod.mk x ⁻¹' Γ)) ∧
      0 < π'.condKernel x (ball z0' r ∩ (Prod.mk x ⁻¹' Γ))} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hae_notE : ∀ᵐ x ∂π'.fst,
      ¬ (0 < π'.condKernel x (ball y0' r ∩ (Prod.mk x ⁻¹' Γ)) ∧
        0 < π'.condKernel x (ball z0' r ∩ (Prod.mk x ⁻¹' Γ))) := by
    rw [ae_iff]; simpa only [not_not] using h0'
  have hae_zero : ∀ᵐ x ∂π'.fst,
      π'.condKernel x (ball y0' r) * π'.condKernel x (ball z0' r) = 0 := by
    filter_upwards [hae_notE, hdis_Γ] with x hx_notE hx_Γ
    have heq_ball : ∀ c : X, π'.condKernel x (ball c r) =
        π'.condKernel x (ball c r ∩ (Prod.mk x ⁻¹' Γ)) := fun c ↦ by
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      calc π'.condKernel x (ball c r)
          ≤ π'.condKernel x (ball c r ∩ (Prod.mk x ⁻¹' Γ)) +
              π'.condKernel x (Prod.mk x ⁻¹' Γ)ᶜ := by
            refine (measure_mono fun w hw ↦ ?_).trans (measure_union_le _ _)
            by_cases hΓw : (x, w) ∈ Γ
            · exact Or.inl ⟨hw, hΓw⟩
            · exact Or.inr hΓw
        _ = π'.condKernel x (ball c r ∩ (Prod.mk x ⁻¹' Γ)) := by rw [hx_Γ, add_zero]
    rw [heq_ball y0', heq_ball z0']
    simp only [not_and_or, not_lt, nonpos_iff_eq_zero] at hx_notE
    rcases hx_notE with h | h <;> simp [h]
  have hint0 : ∫⁻ x, π'.condKernel x (ball y0' r) * π'.condKernel x (ball z0' r) ∂π'.fst = 0 :=
    (lintegral_eq_zero_iff' ((Kernel.measurable_coe _ isOpen_ball.measurableSet).mul
      (Kernel.measurable_coe _ isOpen_ball.measurableSet)).aemeasurable).mpr hae_zero
  exact hη_pos.ne' hint0

/-- **Core determinism theorem for `d²` (Theorem `thm:NonBranch+ DenselyScattered -> !OTM`)**:
on a Polish geodesic locally-uniformly non-branching metric space `(X, d)`, if `μ` is densely
scattered and `π` is an optimal coupling of finite cost for `sqDistCost` between `μ` and a
probability measure `ν`, then `π` is induced by a transport map. -/
theorem isInducedByMap_of_nonbranching_denselyScattered
    (hnb : IsLocallyUniformlyNonBranching X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    {π : Measure (X × X)} (hπ : IsOptimalCoupling sqDistCost π μ ν)
    (hfin : transportCost sqDistCost μ ν ≠ ∞) :
    IsInducedByMap π μ := by
  obtain ⟨hμ_prob, hμ_noAtoms, hμ_ad, hμ_cone⟩ := hds
  have : IsProbabilityMeasure μ := hμ_prob
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set X)]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  by_contra hnot
  apply with_branching_disintegration hπ hfin hnot
  intro K π' _ Γ y0' z0' hK_comp hπ'_opt hπ'_fin hμ'_ac_μ _ hΓ_meas hΓ_cm hΓ_sub
    hdis_Γ hyz0' hyz0'_supp
  let E_of : X → X → ℝ → Set X := fun a b r ↦
    {x : X | 0 < π'.condKernel x (ball a r ∩ (Prod.mk x ⁻¹' Γ)) ∧
      0 < π'.condKernel x (ball b r ∩ (Prod.mk x ⁻¹' Γ))}
  have hE_swap : ∀ a b r, E_of a b r = E_of b a r := fun a b r ↦ by
    ext x; simp only [E_of, mem_ofPred_eq, and_comm]
  have hE_mono : ∀ (a b : X) {r₁ r₂ : ℝ}, r₁ ≤ r₂ → E_of a b r₁ ⊆ E_of a b r₂ := by
    intro a b r₁ r₂ hr x hx
    exact ⟨lt_of_lt_of_le hx.1 (measure_mono (inter_subset_inter_left _ (ball_subset_ball hr))),
      lt_of_lt_of_le hx.2 (measure_mono (inter_subset_inter_left _ (ball_subset_ball hr)))⟩
  have hE_sub_K : ∀ a b r, E_of a b r ⊆ K := fun a b r x hx ↦ by
    have hne : (ball a r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; have := hx.1; simp [hemp] at this
    obtain ⟨w, _, hwΓ⟩ := hne
    exact (hΓ_sub hwΓ).1
  have hE_meas : ∀ a b r, MeasurableSet (E_of a b r) := fun a b r ↦ by
    have hmeas_c : ∀ c : X,
        Measurable (fun x : X ↦ π'.condKernel x (ball c r ∩ (Prod.mk x ⁻¹' Γ))) := fun c ↦ by
      have hset : MeasurableSet ((univ ×ˢ ball c r) ∩ Γ) :=
        (MeasurableSet.univ.prod isOpen_ball.measurableSet).inter hΓ_meas
      have hsec : ∀ x : X, Prod.mk x ⁻¹' ((univ ×ˢ ball c r) ∩ Γ) =
          ball c r ∩ (Prod.mk x ⁻¹' Γ) := fun x ↦ by ext w; simp
      simpa only [hsec] using Kernel.measurable_kernel_prodMk_left (κ := π'.condKernel) hset
    exact (measurableSet_lt measurable_const (hmeas_c a)).inter
      (measurableSet_lt measurable_const (hmeas_c b))
  have hE_pos_μ : ∀ r > (0 : ℝ), 0 < μ (E_of y0' z0' r) := fun r hr ↦ by
    have hμ'_pos : 0 < π'.fst (E_of y0' z0' r) := condKernel_E_of_pos hdis_Γ hyz0'_supp hr
    by_contra hμ0
    exact hμ'_pos.ne' (hμ'_ac_μ (nonpos_iff_eq_zero.mp (not_lt.mp hμ0)))
  have hex_good : ∀ n : ℕ, ∃ xn ∈ E_of y0' z0' (1 / (n + 1 : ℝ)),
      Tendsto (fun s : ℝ ↦ μ (E_of y0' z0' (1 / (n + 1 : ℝ)) ∩ ball xn s) / μ (ball xn s))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ γ ∈ geodesicPaths X, γ 0 = xn → ∀ k > (0 : ℝ),
        (0 : ℝ≥0∞) <
          liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball xn s) / μ (ball xn s))
            (𝓝[>] (0 : ℝ))) := by
    intro n
    have hpos := hE_pos_μ (1 / (n + 1 : ℝ)) (by positivity)
    have hdens :=
      ae_tendsto_openBall_density_of_isAsymptoticallyDoubling hμ_ad (E_of y0' z0' (1 / (n + 1 : ℝ)))
    have hgood : ∀ᵐ x ∂μ, x ∈ E_of y0' z0' (1 / (n + 1 : ℝ)) →
        Tendsto (fun s : ℝ ↦ μ (E_of y0' z0' (1 / (n + 1 : ℝ)) ∩ ball x s) / μ (ball x s))
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
              (𝓝[>] (0 : ℝ)) := by
      filter_upwards [hdens, hμ_cone] with x hx1 hx2 hxE
      exact ⟨hx1 hxE, hx2⟩
    by_contra hnone
    push Not at hnone
    have hsub : E_of y0' z0' (1 / (n + 1 : ℝ)) ⊆ {x | ¬ (x ∈ E_of y0' z0' (1 / (n + 1 : ℝ)) →
        Tendsto (fun s : ℝ ↦ μ (E_of y0' z0' (1 / (n + 1 : ℝ)) ∩ ball x s) / μ (ball x s))
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
              (𝓝[>] (0 : ℝ)))} := fun x hxE h ↦ by
      have ⟨h1, h2⟩ := h hxE
      obtain ⟨γ, hγ, hγ0, k, hk, hle⟩ := hnone x hxE h1
      exact not_lt_of_ge hle (h2 γ hγ hγ0 k hk)
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hgood))
  choose seq hseq_mem hseq_dens hseq_cone using hex_good
  obtain ⟨x0, -, φ, hφ_mono, hφ_tend⟩ :=
    hK_comp.tendsto_subseq fun n ↦ hE_sub_K _ _ _ (hseq_mem n)
  have hord : ∃ y0 z0 : X, y0 ≠ z0 ∧ dist x0 z0 ≤ dist x0 y0 ∧
      (∀ r : ℝ, E_of y0 z0 r = E_of y0' z0' r) := by
    by_cases hle : dist x0 z0' ≤ dist x0 y0'
    · exact ⟨y0', z0', hyz0', hle, fun _ ↦ rfl⟩
    · exact ⟨z0', y0', hyz0'.symm, (not_le.mp hle).le, fun r ↦ hE_swap z0' y0' r⟩
  obtain ⟨y0, z0, hyz0, hdist_ge, hE_eq⟩ := hord
  let E : ℝ → Set X := E_of y0 z0
  have hseq_mem' : ∀ n : ℕ, seq n ∈ E (1 / ((n : ℝ) + 1)) := fun n ↦ by
    dsimp only [E]; rw [hE_eq]; exact hseq_mem n
  have hseq_dens' : ∀ n : ℕ,
      Tendsto (fun s : ℝ ↦ μ (E (1 / ((n : ℝ) + 1)) ∩ ball (seq n) s) / μ (ball (seq n) s))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := fun n ↦ by
    simpa only [E, hE_eq] using hseq_dens n
  have hE_y : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ y ∈ ball y0 r, (x, y) ∈ Γ := fun {r x} hx ↦ by
    have hne : (ball y0 r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; have := hx.1; simp [hemp] at this
    obtain ⟨y, hy1, hy2⟩ := hne
    exact ⟨y, hy1, hy2⟩
  have hE_z : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ z ∈ ball z0 r, (x, z) ∈ Γ := fun {r x} hx ↦ by
    have hne : (ball z0 r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; have := hx.2; simp [hemp] at this
    obtain ⟨z, hz1, hz2⟩ := hne
    exact ⟨z, hz1, hz2⟩
  have hgood : ∀ r > (0 : ℝ), ∃ x ∈ ball x0 r, x ∈ E r ∧
      ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
        ∃ xtilde ∈ geodesicCone γ ε ∩ E r, 0 < dist xtilde x ∧ dist xtilde x < D := by
    intro r hr
    have h_ev_ball : ∀ᶠ k : ℕ in atTop, seq (φ k) ∈ ball x0 r :=
      hφ_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    have h_ev_large : ∀ᶠ k : ℕ in atTop, N ≤ φ k :=
      hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N)
    obtain ⟨k, hk_ball, hk_N⟩ := (h_ev_ball.and h_ev_large).exists
    have hinv_le : 1 / ((φ k : ℝ) + 1) ≤ r := by
      have hpos_d : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos_d]
      have h2 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_N
      have := (div_lt_iff₀ hr).mp (lt_of_lt_of_le hN h2)
      linarith
    set x : X := seq (φ k)
    have hxd : Tendsto (fun s : ℝ ↦ μ (E r ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hseq_dens' (φ k)) tendsto_const_nhds ?_ ?_
      · exact Eventually.of_forall fun s ↦
          ENNReal.div_le_div_right
            (measure_mono (inter_subset_inter_left _ (hE_mono y0 z0 hinv_le))) _
      · exact Eventually.of_forall fun s ↦
          ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)
    refine ⟨x, hk_ball, hE_mono y0 z0 hinv_le (hseq_mem' (φ k)),
      cone_hit_of_pos_dens (hE_meas y0 z0 r) hxd (hseq_cone (φ k))⟩
  rcases eq_or_lt_of_le hdist_ge with hcase1 | hcase2
  · exact case1_contra hnb hΓ_cm hyz0 hcase1 hE_y hE_z hgood
  · exact case2_contra hΓ_cm hyz0 hcase2 hE_y hE_z hgood

/-- **Theorem `thm:NonBranch+ DenselyScattered -> !OTM`**: on a Polish geodesic locally-uniformly
non-branching metric space `(X, d)`, if `μ` is densely scattered (`IsDenselyScattered μ`), `ν` is
a probability measure, and `HasOptimalTransportPlan sqDistCost μ ν`, then there exists a unique
optimal transport plan `π ∈ OptPlans(μ, ν)` and a `μ`-a.e. unique optimal transport map `T`
solving both the Kantorovich and Monge problems for `c(x, y) = d(x, y)²`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered
    (hnb : IsLocallyUniformlyNonBranching X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hopt : HasOptimalTransportPlan sqDistCost μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) :=
  unique_optimalCoupling_and_mongeMap_of_all_induced measurable_sqDistCost hopt fun _ hπ ↦
    isInducedByMap_of_nonbranching_denselyScattered hnb hds hπ hopt.1

/-- **Theorem `thm:main2` (and Remark on `𝒫₂(X)`)**: on a Polish geodesic locally-uniformly
non-branching metric space `(X, d)`, for every densely scattered probability measure `μ` with
finite second moment (`HasFiniteMoment 2 μ`) and every probability measure `ν` with finite second
moment (`HasFiniteMoment 2 ν`), `OptPlans(μ, ν)` is automatically nonempty of finite cost, and
there exists a unique optimal transport plan and `μ`-a.e. unique Monge optimal transport map for
`c(x, y) = d(x, y)²`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2
    (hnb : IsLocallyUniformlyNonBranching X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) := by
  have : IsProbabilityMeasure μ := hds.1
  have hcost_fin : transportCost sqDistCost μ ν ≠ ∞ := by
    have hfun : (sqDistCost (X := X)) =
        fun p : X × X ↦ edist p.1 p.2 ^ (2 : ℝ≥0∞).toReal := by
      ext p; rw [sqDistCost_eq_edist_rpow]; norm_num
    rw [hfun, ← wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
    have hW_fin : wassersteinEDist 2 μ ν ≠ ∞ :=
      (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ2).mp hν2
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hW_fin
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν lowerSemicontinuous_sqDistCost
  exact exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered
    hnb hds ⟨hcost_fin, π, hπ⟩

/-- **Corollary `cor:final`**: on a Polish geodesic locally-uniformly non-branching metric space
`(X, d)` equipped with a locally finite, locally doubling reference measure `m`, for every pair of
probability measures `μ, ν` with `μ ≪ m` and `HasOptimalTransportPlan sqDistCost μ ν`, there
exists a unique optimal transport plan `π ∈ OptPlans(μ, ν)` and a `μ`-a.e. unique optimal
transport map `T` solving both the Kantorovich and Monge problems for `c(x, y) = d(x, y)²`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranching_ac_locallyDoubling
    (hnb : IsLocallyUniformlyNonBranching X)
    {m : Measure X} [IsLocallyFiniteMeasure m]
    (hm : IsLocallyDoublingMeasure m)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : μ ≪ m) (hopt : HasOptimalTransportPlan sqDistCost μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine unique_optimalCoupling_and_mongeMap_of_all_induced measurable_sqDistCost hopt
      fun π hπ ↦ ?_
    refine ⟨id, aemeasurable_id, ?_⟩
    refine Measure.ext fun s _ ↦ ?_
    have hπ_prob : IsProbabilityMeasure π := hπ.1.isProbabilityMeasure
    have hgp_prob : IsProbabilityMeasure (graphPlan id μ) := by
      have : IsCoupling (graphPlan id μ) μ μ :=
        (isCoupling_graphPlan_iff (μ := μ) aemeasurable_id).mpr ⟨aemeasurable_id, by simp⟩
      exact this.isProbabilityMeasure
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨⟨x, y⟩, hxy⟩ := Set.nonempty_iff_ne_empty.mpr hs
      have hs_univ : s = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun p ↦ (Subsingleton.elim p (x, y)).symm ▸ hxy
      simp [hs_univ]
  · have : NullSingletonClass m := hm.nullSingletonClass_of_isGeodesicSpace
    exact exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered hnb
      (isDenselyScattered_of_ac_locallyDoubling hm hμm) hopt

/-- **Literal existential Definition `def:LocalUniformNonBranch` + geometric non-branching
version of Theorem `thm:NonBranch+ DenselyScattered -> !OTM`**: combines
`IsLocallyUniformlyNonBranchingExists X` directly with `(geodesicPaths X).IsNonbranchingGeodesics`
via `isLocallyUniformlyNonBranching_iff_nonbranching_and_exists`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists
    (hnonbr : (geodesicPaths X).IsNonbranchingGeodesics)
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hopt : HasOptimalTransportPlan sqDistCost μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) :=
  exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered
    (isLocallyUniformlyNonBranching_iff_nonbranching_and_exists.mpr ⟨hnonbr, hnb⟩) hds hopt

/-- **Literal existential Definition `def:LocalUniformNonBranch` + geometric non-branching
version of Theorem `thm:main2` (`𝒫₂(X)`)**. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists_p2
    (hnonbr : (geodesicPaths X).IsNonbranchingGeodesics)
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) :=
  exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2
    (isLocallyUniformlyNonBranching_iff_nonbranching_and_exists.mpr ⟨hnonbr, hnb⟩) hds hμ2 hν2

/-- **Literal existential Definition `def:LocalUniformNonBranch` + geometric non-branching
version of Corollary `cor:final`**. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranchingGeodesics_exists_ac_locallyDoubling
    (hnonbr : (geodesicPaths X).IsNonbranchingGeodesics)
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {m : Measure X} [IsLocallyFiniteMeasure m]
    (hm : IsLocallyDoublingMeasure m)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : μ ≪ m) (hopt : HasOptimalTransportPlan sqDistCost μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) :=
  exists_unique_optimalPlan_and_map_of_nonbranching_ac_locallyDoubling
    (isLocallyUniformlyNonBranching_iff_nonbranching_and_exists.mpr ⟨hnonbr, hnb⟩) hm hμm hopt

omit [PolishSpace X] [IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- **Fixed-target Case 1 contradiction helper under literal existential non-branching**:
when `x ∈ ball x0 r`, `y ∈ ball y0 r`, `z ∈ ball z0 r` are fixed before selecting `γ` and
`E_yz ⊆ {x' | (x', z) ∈ Γ}`, no `IsNonbranchingGeodesics` or universal-geodesic assumption is
needed. -/
private lemma case1_contra_exists_fixed
    {Γ : Set (X × X)} (hΓ_cm : IsCyclicallyMonotone sqDistCost Γ)
    {x0 y0 z0 : X} (hyz0 : y0 ≠ z0) (heq : dist x0 z0 = dist x0 y0)
    {r₀ ρ₀ ρ r : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ₀) (hρ_half : ρ ≤ 1 / 2)
    (hnb_loc : ∀ x' ∈ ball x0 r₀, ∀ y' ∈ ball y0 r₀, ∀ z' ∈ ball z0 r₀,
      ∃ γ ∈ geodesicPaths X, γ 0 = x' ∧ γ 1 = y' ∧
        ((-(1 - ρ₀) * dist x' y' : ℝ) : EReal) ≤
          liminf (fun t : ℝ ↦
            (((dist (IccExtend zero_le_one γ t) z' - dist x' z') / t : ℝ) : EReal))
            (𝓝[>] (0 : ℝ)))
    (hr_r₀ : r ≤ r₀)
    (hr_r₁ : r ≤ ((ρ / (1 - ρ)) / 2 * dist x0 y0) / (4 + 2 * ((ρ / (1 - ρ)) / 2)))
    (hr_r₂ : r ≤ (1 / 3) * min (dist x0 y0) (dist y0 z0))
    {x y z : X} (hx_ball : x ∈ ball x0 r) (hy_ball : y ∈ ball y0 r) (hz_ball : z ∈ ball z0 r)
    (hxy_Γ : (x, y) ∈ Γ) {E_yz : Set X} (hEz : ∀ x' ∈ E_yz, (x', z) ∈ Γ)
    (hgood_yz : ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
      ∃ xtilde ∈ geodesicCone γ ε ∩ E_yz, 0 < dist xtilde x ∧ dist xtilde x < D) :
    False := by
  have hxy0_pos : 0 < dist x0 y0 := by
    by_contra h0
    have h0' : dist x0 y0 = 0 := le_antisymm (not_lt.mp h0) dist_nonneg
    have hxz0 : dist x0 z0 = 0 := heq.trans h0'
    exact hyz0 ((dist_eq_zero.mp h0').symm.trans (dist_eq_zero.mp hxz0))
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  let δ : ℝ := (ρ / (1 - ρ)) / 2
  have hδ_pos : 0 < δ := by positivity
  have hprod_lt1 : (1 + δ) * (1 - ρ) < 1 := by
    have h1 : δ * (1 - ρ) = ρ / 2 := by dsimp only [δ]; field_simp [h1mρ_pos.ne']
    nlinarith
  let r₁ : ℝ := (δ * dist x0 y0) / (4 + 2 * δ)
  let d : ℝ := dist x y
  have hd_pos : 0 < d := dist_pos_of_mem_ball hr_r₂ hx_ball hy_ball
  have hxz_bound : dist x z ≤ (1 + δ) * d := by
    have hx_dist : dist x x0 < r₁ := lt_of_lt_of_le (mem_ball.mp hx_ball) hr_r₁
    have hy_dist : dist y y0 < r₁ := lt_of_lt_of_le (mem_ball.mp hy_ball) hr_r₁
    have hz_dist : dist z z0 < r₁ := lt_of_lt_of_le (mem_ball.mp hz_ball) hr_r₁
    have hxz_le : dist x z ≤ dist x0 y0 + 2 * r₁ := by
      have htri : dist x z ≤ dist x x0 + dist x0 z0 + dist z0 z :=
        (dist_triangle x z0 z).trans (add_le_add_left (dist_triangle x x0 z0) _)
      rw [dist_comm z0 z, heq] at htri
      linarith
    have hxy_ge : dist x0 y0 - 2 * r₁ ≤ d := dist_sub_two_mul_le hx_dist hy_dist
    have hr₁_eq : (4 + 2 * δ) * r₁ = δ * dist x0 y0 := by
      dsimp only [r₁]; field_simp [show (4 : ℝ) + 2 * δ ≠ 0 by positivity]
    nlinarith
  obtain ⟨γ, hγ, hγ0, hγ1, hγ_lim⟩ := hnb_loc x (ball_subset_ball hr_r₀ hx_ball)
    y (ball_subset_ball hr_r₀ hy_ball) z (ball_subset_ball hr_r₀ hz_ball)
  have hγ' := mem_geodesicPaths_iff.mp hγ
  have hgap : 0 < 1 - (1 + δ) * (1 - ρ) := sub_pos.mpr hprod_lt1
  let ε : ℝ := min (d / 2) (d * (1 - (1 + δ) * (1 - ρ)) / (4 + 2 * δ))
  have hε_pos : 0 < ε := lt_min (half_pos hd_pos) (by positivity)
  have hε_lt_d : ε < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd_pos)
  have hF0_pos : 0 < d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε) := by
    have h1 : ε * (4 + 2 * δ) ≤ d * (1 - (1 + δ) * (1 - ρ)) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h_alg : d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε) =
        d * (d * (1 - (1 + δ) * (1 - ρ)) - ε * (2 + δ)) := by ring
    have hε_pos_mul : 0 < ε * (2 + δ) := mul_pos hε_pos (by positivity)
    rw [h_alg]
    exact mul_pos hd_pos (by linarith)
  let F0 : ℝ := d * (d - ε) - (1 + δ) * d * (d * (1 - ρ) + ε)
  let L_F : ℝ := (d - ε) / 2 + (d * (1 - ρ) + ε) / 2 + 1
  have hLF_pos : 0 < L_F := by dsimp only [L_F]; nlinarith
  have hlt_lim : ((-(1 - ρ) * d : ℝ) : EReal) <
      liminf (fun t : ℝ ↦
        (((dist (IccExtend zero_le_one γ t) z - dist x z) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := by
    have h1 : (-(1 - ρ) * d : ℝ) < -(1 - ρ₀) * d :=
      mul_lt_mul_of_pos_right (by linarith) hd_pos
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h1) hγ_lim
  have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((-(1 - ρ) * d : ℝ) : EReal) <
        (((dist (IccExtend zero_le_one γ t) z - dist x z) / t : ℝ) : EReal) :=
    eventually_lt_of_lt_liminf hlt_lim
  obtain ⟨t₀, ht₀_pos, ht₀_mem⟩ := Metric.mem_nhdsWithin_iff.mp hev_gt
  let t₁ : ℝ := min t₀ 1
  have ht₁_pos : 0 < t₁ := lt_min ht₀_pos zero_lt_one
  let D : ℝ := min (d / 2) (min ((d - ε) * t₁) (F0 / L_F))
  have hD_pos : 0 < D :=
    lt_min (half_pos hd_pos) (lt_min (mul_pos (sub_pos.mpr hε_lt_d) ht₁_pos)
      (div_pos hF0_pos hLF_pos))
  obtain ⟨xtilde, ⟨hxtilde_cone, hxtilde_Ez⟩, _, hd0_ltD⟩ :=
    hgood_yz γ hγ hγ0 ε hε_pos D hD_pos
  have hxz_Γ : (xtilde, z) ∈ Γ := hEz xtilde hxtilde_Ez
  obtain ⟨t, ht_cone⟩ := mem_geodesicCone_iff.mp hxtilde_cone
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h0 ↦ by
    have ht0 : t = 0 := Subtype.ext h0.symm
    rw [ht0, Set.Icc.coe_zero, zero_mul, hγ0] at ht_cone
    linarith [‹0 < dist xtilde x›]
  have hγt_x : dist (γ t) x = (t : ℝ) * d := by
    rw [← hγ0, hγ' t 0, hγ0, hγ1]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1, d]
  have hd0_ge : (d - ε) * (t : ℝ) ≤ dist xtilde x := by
    have htri : dist (γ t) x ≤ dist (γ t) xtilde + dist xtilde x := dist_triangle _ _ _
    rw [hγt_x, dist_comm (γ t) xtilde] at htri
    linarith
  have ht_lt_t₀ : (t : ℝ) < t₀ := by
    have hd0_lt_b : dist xtilde x < (d - ε) * t₁ :=
      lt_of_lt_of_le hd0_ltD ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : (d - ε) * (t : ℝ) < (d - ε) * t₁ := lt_of_le_of_lt hd0_ge hd0_lt_b
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_left h1 (sub_pos.mpr hε_lt_d).le) (min_le_left _ _)
  have hdini_bound : -(1 - ρ) * d * (t : ℝ) ≤ dist (γ t) z - dist x z := by
    have hmem : (t : ℝ) ∈ ball (0 : ℝ) t₀ ∩ Ioi 0 :=
      ⟨by simpa [Real.dist_eq, abs_of_nonneg t.2.1] using ht_lt_t₀, ht_pos⟩
    have hval := ht₀_mem hmem
    simp only [mem_ofPred_eq, IccExtend_of_mem zero_le_one γ t.2, EReal.coe_lt_coe_iff] at hval
    exact ((lt_div_iff₀ ht_pos).mp hval).le
  have hF0_lt : dist xtilde x * L_F < F0 :=
    (lt_div_iff₀ hLF_pos).mp (lt_of_lt_of_le hd0_ltD ((min_le_right _ _).trans (min_le_right _ _)))
  exact case1_cost_contra hΓ_cm hxy_Γ hxz_Γ hγ hγ0 hγ1 hδ_pos.le hε_pos.le h1mρ_pos.le
    hxz_bound ht_pos ht_cone hdini_bound hF0_lt

omit [PolishSpace X] [IsGeodesicSpace X] in
/-- Helper: given a `μ`-positive measurable set `A` for a densely scattered measure `μ`, there
exists `x ∈ A` that hits every geodesic cone at arbitrarily small positive scales. -/
private lemma exists_cone_good_of_pos
    {μ : Measure X} (hds : IsDenselyScattered μ)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∃ x ∈ A, ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
      ∃ xtilde ∈ geodesicCone γ ε ∩ A, 0 < dist xtilde x ∧ dist xtilde x < D := by
  have : IsProbabilityMeasure μ := hds.1
  obtain ⟨_, hμ_noAtoms, hμ_ad, hμ_cone⟩ := hds
  have hdens := ae_tendsto_openBall_density_of_isAsymptoticallyDoubling hμ_ad A
  have hgood_ae : ∀ᵐ x ∂μ, x ∈ A →
      Tendsto (fun s : ℝ ↦ μ (A ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
        (0 : ℝ≥0∞) <
          liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
            (𝓝[>] (0 : ℝ)) := by
    filter_upwards [hdens, hμ_cone] with x hx1 hx2 hxA
    exact ⟨hx1 hxA, hx2⟩
  have hex_x : ∃ x ∈ A,
      Tendsto (fun s : ℝ ↦ μ (A ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
        (0 : ℝ≥0∞) <
          liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
            (𝓝[>] (0 : ℝ)) := by
    by_contra hnone
    push Not at hnone
    have hsub : A ⊆ {x | ¬ (x ∈ A →
        Tendsto (fun s : ℝ ↦ μ (A ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
              (𝓝[>] (0 : ℝ)))} := fun x hxA h ↦ by
      obtain ⟨h1, h2⟩ := h hxA
      obtain ⟨γ, hγ, hγ0, k, hk, hle⟩ := hnone x hxA h1
      exact not_lt_of_ge hle (h2 γ hγ hγ0 k hk)
    exact hA_pos.ne' (measure_mono_null hsub (ae_iff.mp hgood_ae))
  obtain ⟨x, hxA, hx_dens, hx_cone⟩ := hex_x
  exact ⟨x, hxA, cone_hit_of_pos_dens hA_meas hx_dens hx_cone⟩

/-- **Countable-target determinism under literal existential local-uniform non-branching**:
on a Polish geodesic space `(X, d)` satisfying the literal existential Definition
`def:LocalUniformNonBranch` (`IsLocallyUniformlyNonBranchingExists X`, with NO
`IsNonbranchingGeodesics` or universal-geodesic assumption), if `μ` is densely scattered and `ν` is
concentrated on a countable set (in particular, any discrete or finitely supported target), then
every finite-cost optimal coupling for `sqDistCost` is induced by a transport map. -/
theorem isInducedByMap_of_nonbranchingExists_denselyScattered_countable
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hν_cnt : ∃ S : Set X, S.Countable ∧ ν Sᶜ = 0)
    {π : Measure (X × X)} (hπ : IsOptimalCoupling sqDistCost π μ ν)
    (hfin : transportCost sqDistCost μ ν ≠ ∞) :
    IsInducedByMap π μ := by
  have hμ_prob := hds.1
  have hμ_noAtoms := hds.2.1
  have hμ_ad := hds.2.2.1
  have hμ_cone := hds.2.2.2
  have : IsProbabilityMeasure μ := hμ_prob
  obtain ⟨S_t, hSt_cnt, hSt_null⟩ := hν_cnt
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set X)]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  by_contra hnot
  apply with_branching_disintegration hπ hfin hnot
  intro K π' _ Γ y0' z0' hK_comp hπ'_opt hπ'_fin hμ'_ac_μ hν'_ac_ν hΓ_meas hΓ_cm hΓ_sub
    hdis_Γ hyz0' hyz0'_supp
  have hdis_St : ∀ᵐ x ∂π'.fst, π'.condKernel x S_tᶜ = 0 := by
    have hSt_meas : MeasurableSet S_t := hSt_cnt.measurableSet
    have hπ'_St : π' (univ ×ˢ S_tᶜ) = 0 := by
      have h1 : π' (univ ×ˢ S_tᶜ) = π'.snd S_tᶜ := by
        rw [Measure.snd_apply hSt_meas.compl]; congr 1; ext ⟨a, b⟩; simp
      rw [h1]; exact hν'_ac_ν hSt_null
    have hcomp := hπ'_opt.toIsCoupling.compProd_condKernel
    have hzero : (π'.fst ⊗ₘ π'.condKernel) (univ ×ˢ S_tᶜ) = 0 := by rwa [hcomp]
    rw [Measure.compProd_apply (MeasurableSet.univ.prod hSt_meas.compl)] at hzero
    have hsec : ∀ x : X, Prod.mk x ⁻¹' (univ ×ˢ S_tᶜ) = S_tᶜ := fun x ↦ by ext w; simp
    simp only [hsec] at hzero
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hSt_meas.compl)).mp hzero
  let E_of : X → X → ℝ → Set X := fun a b r ↦
    {x : X | 0 < π'.condKernel x (ball a r ∩ (Prod.mk x ⁻¹' Γ)) ∧
      0 < π'.condKernel x (ball b r ∩ (Prod.mk x ⁻¹' Γ))}
  have hE_swap : ∀ a b r, E_of a b r = E_of b a r := fun a b r ↦ by
    ext x; simp only [E_of, mem_ofPred_eq, and_comm]
  have hE_mono : ∀ (a b : X) {r₁ r₂ : ℝ}, r₁ ≤ r₂ → E_of a b r₁ ⊆ E_of a b r₂ := by
    intro a b r₁ r₂ hr x hx
    exact ⟨lt_of_lt_of_le hx.1 (measure_mono (inter_subset_inter_left _ (ball_subset_ball hr))),
      lt_of_lt_of_le hx.2 (measure_mono (inter_subset_inter_left _ (ball_subset_ball hr)))⟩
  have hE_sub_K : ∀ a b r, E_of a b r ⊆ K := fun a b r x hx ↦ by
    have hne : (ball a r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; have := hx.1; simp [hemp] at this
    obtain ⟨w, _, hwΓ⟩ := hne
    exact (hΓ_sub hwΓ).1
  have hE_meas : ∀ a b r, MeasurableSet (E_of a b r) := fun a b r ↦ by
    have hmeas_c : ∀ c : X,
        Measurable (fun x : X ↦ π'.condKernel x (ball c r ∩ (Prod.mk x ⁻¹' Γ))) := fun c ↦ by
      have hset : MeasurableSet ((univ ×ˢ ball c r) ∩ Γ) :=
        (MeasurableSet.univ.prod isOpen_ball.measurableSet).inter hΓ_meas
      have hsec : ∀ x : X, Prod.mk x ⁻¹' ((univ ×ˢ ball c r) ∩ Γ) =
          ball c r ∩ (Prod.mk x ⁻¹' Γ) := fun x ↦ by ext w; simp
      simpa only [hsec] using Kernel.measurable_kernel_prodMk_left (κ := π'.condKernel) hset
    exact (measurableSet_lt measurable_const (hmeas_c a)).inter
      (measurableSet_lt measurable_const (hmeas_c b))
  have hex_good : ∀ n : ℕ, ∃ xn ∈ E_of y0' z0' (1 / (n + 1 : ℝ)),
      Tendsto (fun s : ℝ ↦ μ (E_of y0' z0' (1 / (n + 1 : ℝ)) ∩ ball xn s) / μ (ball xn s))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ γ ∈ geodesicPaths X, γ 0 = xn → ∀ k > (0 : ℝ),
        (0 : ℝ≥0∞) <
          liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball xn s) / μ (ball xn s))
            (𝓝[>] (0 : ℝ))) ∧
      (∀ s > (0 : ℝ), 0 < π'.fst (E_of y0' z0' (1 / (n + 1 : ℝ)) ∩ ball xn s)) := by
    intro n
    set A : Set X := E_of y0' z0' (1 / (n + 1 : ℝ))
    have hA_meas : MeasurableSet A := hE_meas y0' z0' _
    have hA_pos : 0 < π'.fst A := condKernel_E_of_pos hdis_Γ hyz0'_supp (by positivity)
    let νA : Measure X := π'.fst.restrict A
    have hνA_ac : νA ≪ μ := Measure.restrict_le_self.absolutelyContinuous.trans hμ'_ac_μ
    have hdens := hνA_ac.ae_le
      (ae_tendsto_openBall_density_of_isAsymptoticallyDoubling hμ_ad A)
    have hcone := hνA_ac.ae_le hμ_cone
    have hsupp : ∀ᵐ x ∂νA, ∀ s > (0 : ℝ), 0 < π'.fst (A ∩ ball x s) := by
      filter_upwards [νA.support_mem_ae] with x hx s hs
      have h1 : 0 < νA (ball x s) := (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hs)
      simpa only [νA, Measure.restrict_apply isOpen_ball.measurableSet, inter_comm] using h1
    have hmem_A : ∀ᵐ x ∂νA, x ∈ A := ae_restrict_mem hA_meas
    have hall : ∀ᵐ x ∂νA, x ∈ A ∧
        Tendsto (fun s : ℝ ↦ μ (A ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        (∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
              (𝓝[>] (0 : ℝ))) ∧
        (∀ s > (0 : ℝ), 0 < π'.fst (A ∩ ball x s)) := by
      filter_upwards [hmem_A, hdens, hcone, hsupp] with x hxA hx1 hx2 hx3
      exact ⟨hxA, hx1 hxA, hx2, hx3⟩
    have hνA_pos : νA ≠ 0 := fun h0 ↦ hA_pos.ne' (by
      have := congrArg (fun m : Measure X ↦ m univ) h0
      simpa [νA] using this)
    by_contra hnone
    push Not at hnone
    have huniv : {x : X | ¬ (x ∈ A ∧
        Tendsto (fun s : ℝ ↦ μ (A ∩ ball x s) / μ (ball x s)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        (∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ k > (0 : ℝ),
          (0 : ℝ≥0∞) <
            liminf (fun s : ℝ ↦ μ (geodesicCone γ k ∩ ball x s) / μ (ball x s))
              (𝓝[>] (0 : ℝ))) ∧
        (∀ s > (0 : ℝ), 0 < π'.fst (A ∩ ball x s)))} = univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro ⟨hxA, h1, h2, h3⟩
      obtain ⟨s, hs, hle⟩ := hnone x hxA h1 h2
      exact absurd (h3 s hs) hle.not_gt
    rw [ae_iff, huniv] at hall
    exact hνA_pos (Measure.measure_univ_eq_zero.mp hall)
  choose seq hseq_mem hseq_dens hseq_cone hseq_π' using hex_good
  obtain ⟨x0, -, φ, hφ_mono, hφ_tend⟩ :=
    hK_comp.tendsto_subseq fun n ↦ hE_sub_K _ _ _ (hseq_mem n)
  have hord : ∃ y0 z0 : X, y0 ≠ z0 ∧ dist x0 z0 ≤ dist x0 y0 ∧
      (∀ r : ℝ, E_of y0 z0 r = E_of y0' z0' r) := by
    by_cases hle : dist x0 z0' ≤ dist x0 y0'
    · exact ⟨y0', z0', hyz0', hle, fun _ ↦ rfl⟩
    · exact ⟨z0', y0', hyz0'.symm, (not_le.mp hle).le, fun r ↦ hE_swap z0' y0' r⟩
  obtain ⟨y0, z0, hyz0, hdist_ge, hE_eq⟩ := hord
  let E : ℝ → Set X := E_of y0 z0
  have hseq_mem' : ∀ n : ℕ, seq n ∈ E (1 / ((n : ℝ) + 1)) := fun n ↦ by
    dsimp only [E]; rw [hE_eq]; exact hseq_mem n
  have hE_y : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ y ∈ ball y0 r, (x, y) ∈ Γ := fun {r x} hx ↦ by
    have hne : (ball y0 r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; have := hx.1; simp [hemp] at this
    obtain ⟨y, hy1, hy2⟩ := hne
    exact ⟨y, hy1, hy2⟩
  have hE_z : ∀ {r : ℝ} {x : X}, x ∈ E r → ∃ z ∈ ball z0 r, (x, z) ∈ Γ := fun {r x} hx ↦ by
    have hne : (ball z0 r ∩ (Prod.mk x ⁻¹' Γ)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; have := hx.2; simp [hemp] at this
    obtain ⟨z, hz1, hz2⟩ := hne
    exact ⟨z, hz1, hz2⟩
  rcases eq_or_lt_of_le hdist_ge with hcase1 | hcase2
  · obtain ⟨r₀, hr₀, ρ₀, hρ₀, hnb_loc⟩ := hnb x0 y0 z0 hyz0 hcase1.symm
    let ρ : ℝ := min (ρ₀ / 2) (1 / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀) (by norm_num)
    have hρ_lt : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
    have hρ_half : ρ ≤ 1 / 2 := min_le_right _ _
    have hxy0_pos : 0 < dist x0 y0 := by
      by_contra h0
      have h0' : dist x0 y0 = 0 := le_antisymm (not_lt.mp h0) dist_nonneg
      have hxz0 : dist x0 z0 = 0 := hcase1.trans h0'
      exact hyz0 ((dist_eq_zero.mp h0').symm.trans (dist_eq_zero.mp hxz0))
    let δ : ℝ := (ρ / (1 - ρ)) / 2
    have h1mρ_pos : 0 < 1 - ρ := by linarith
    have hδ_pos : 0 < δ := by positivity
    let r₁ : ℝ := (δ * dist x0 y0) / (4 + 2 * δ)
    let r₂ : ℝ := (1 / 3) * min (dist x0 y0) (dist y0 z0)
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₂_pos : 0 < r₂ := mul_pos (by norm_num) (lt_min hxy0_pos (dist_pos.mpr hyz0))
    let r : ℝ := min r₀ (min r₁ r₂)
    have hr_pos : 0 < r := lt_min hr₀ (lt_min hr₁_pos hr₂_pos)
    have h_ev_ball : ∀ᶠ k : ℕ in atTop, seq (φ k) ∈ ball x0 r :=
      hφ_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    have h_ev_large : ∀ᶠ k : ℕ in atTop, N ≤ φ k :=
      hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N)
    obtain ⟨k, hk_ball, hk_N⟩ := (h_ev_ball.and h_ev_large).exists
    have hinv_le : 1 / ((φ k : ℝ) + 1) ≤ r := by
      have hpos_d : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos_d]
      have h2 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_N
      have := (div_lt_iff₀ hr_pos).mp (lt_of_lt_of_le hN h2)
      linarith
    have hEr_pos : 0 < π'.fst (E r ∩ ball x0 r) := by
      obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (seq (φ k)) hk_ball
      have h1 : 0 < π'.fst (E_of y0' z0' (1 / (φ k + 1 : ℝ)) ∩ ball (seq (φ k)) s) :=
        hseq_π' (φ k) s hs_pos
      have hsub : E_of y0' z0' (1 / (φ k + 1 : ℝ)) ∩ ball (seq (φ k)) s ⊆ E r ∩ ball x0 r := by
        intro x' ⟨hxE, hxs⟩
        refine ⟨hE_mono y0 z0 hinv_le ?_, hs_sub hxs⟩
        rw [hE_eq]; exact hxE
      exact lt_of_lt_of_le h1 (measure_mono hsub)
    let GoodPairs : Set (X × X) := (S_t ∩ ball y0 r) ×ˢ (S_t ∩ ball z0 r)
    have hGoodPairs_cnt : GoodPairs.Countable :=
      (hSt_cnt.mono inter_subset_left).prod (hSt_cnt.mono inter_subset_left)
    let E_p : X × X → Set X := fun p ↦
      {x' ∈ E r ∩ ball x0 r | (x', p.1) ∈ Γ ∧ (x', p.2) ∈ Γ}
    have hcover : ∀ᵐ x' ∂π'.fst, x' ∈ E r ∩ ball x0 r → x' ∈ ⋃ p ∈ GoodPairs, E_p p := by
      filter_upwards [hdis_St, hdis_Γ] with x' hxSt _ hxEr
      have hex_y : ∃ y ∈ S_t ∩ ball y0 r, (x', y) ∈ Γ := by
        by_contra hnone; push Not at hnone
        have hsub : ball y0 r ∩ (Prod.mk x' ⁻¹' Γ) ⊆ S_tᶜ := fun y ⟨hy1, hy2⟩ hy3 ↦
          hnone y ⟨hy3, hy1⟩ hy2
        exact absurd hxEr.1.1 (not_lt_of_ge ((measure_mono hsub).trans hxSt.le))
      have hex_z : ∃ z ∈ S_t ∩ ball z0 r, (x', z) ∈ Γ := by
        by_contra hnone; push Not at hnone
        have hsub : ball z0 r ∩ (Prod.mk x' ⁻¹' Γ) ⊆ S_tᶜ := fun z ⟨hz1, hz2⟩ hz3 ↦
          hnone z ⟨hz3, hz1⟩ hz2
        exact absurd hxEr.1.2 (not_lt_of_ge ((measure_mono hsub).trans hxSt.le))
      obtain ⟨y, hy_mem, hy_Γ⟩ := hex_y
      obtain ⟨z, hz_mem, hz_Γ⟩ := hex_z
      exact mem_iUnion₂.mpr ⟨(y, z), ⟨hy_mem, hz_mem⟩, hxEr, hy_Γ, hz_Γ⟩
    have hdiff_zero : π'.fst ((E r ∩ ball x0 r) \ ⋃ p ∈ GoodPairs, E_p p) = 0 := by
      rw [ae_iff] at hcover
      refine le_antisymm ?_ zero_le
      calc π'.fst ((E r ∩ ball x0 r) \ ⋃ p ∈ GoodPairs, E_p p)
          ≤ π'.fst {x' | ¬ (x' ∈ E r ∩ ball x0 r → x' ∈ ⋃ p ∈ GoodPairs, E_p p)} :=
            measure_mono fun x' ⟨hx1, hx2⟩ h ↦ hx2 (h hx1)
        _ = 0 := hcover
    have hunion_pos : 0 < π'.fst (⋃ p ∈ GoodPairs, E_p p) := by
      by_contra h0
      have h0' : π'.fst (⋃ p ∈ GoodPairs, E_p p) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hle : π'.fst (E r ∩ ball x0 r) ≤
          π'.fst ((E r ∩ ball x0 r) \ ⋃ p ∈ GoodPairs, E_p p) +
            π'.fst (⋃ p ∈ GoodPairs, E_p p) :=
        (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
      rw [hdiff_zero, h0', zero_add] at hle
      exact hEr_pos.not_ge hle
    have hex_pair : ∃ p ∈ GoodPairs, 0 < π'.fst (E_p p) := by
      by_contra hnone; push Not at hnone
      have hnull : ∀ p ∈ GoodPairs, π'.fst (E_p p) = 0 := fun p hp ↦
        nonpos_iff_eq_zero.mp (hnone p hp)
      exact hunion_pos.ne' ((measure_biUnion_null_iff hGoodPairs_cnt).mpr hnull)
    obtain ⟨⟨y, z⟩, ⟨⟨_, hy_ball⟩, ⟨_, hz_ball⟩⟩, hEp_pos⟩ := hex_pair
    have hEp_pos_μ : 0 < μ (E_p (y, z)) := by
      by_contra h0
      exact hEp_pos.ne' (hμ'_ac_μ (nonpos_iff_eq_zero.mp (not_lt.mp h0)))
    have hEp_meas : MeasurableSet (E_p (y, z)) := by
      have heq_set : E_p (y, z) =
          (E r ∩ ball x0 r) ∩ {x' : X | (x', y) ∈ Γ} ∩ {x' : X | (x', z) ∈ Γ} := by
        ext x'; simp only [E_p, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [heq_set]
      exact ((hE_meas y0 z0 r).inter isOpen_ball.measurableSet).inter
        ((measurable_prodMk_right (y := y)) hΓ_meas) |>.inter
        ((measurable_prodMk_right (y := z)) hΓ_meas)
    obtain ⟨x, hx_Ep, hgood_yz⟩ := exists_cone_good_of_pos hds hEp_meas hEp_pos_μ
    exact case1_contra_exists_fixed hΓ_cm hyz0 hcase1 hρ_pos hρ_lt hρ_half hnb_loc
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      hx_Ep.1.2 hy_ball hz_ball hx_Ep.2.1 (fun x' (hx' : x' ∈ E_p (y, z)) ↦ hx'.2.2) hgood_yz
  · have hgood : ∀ r > (0 : ℝ), ∃ x ∈ ball x0 r, x ∈ E r ∧
        ∀ γ ∈ geodesicPaths X, γ 0 = x → ∀ ε > (0 : ℝ), ∀ D > (0 : ℝ),
          ∃ xtilde ∈ geodesicCone γ ε ∩ E r, 0 < dist xtilde x ∧ dist xtilde x < D := by
      intro r hr
      have h_ev_ball : ∀ᶠ k : ℕ in atTop, seq (φ k) ∈ ball x0 r :=
        hφ_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
      have h_ev_large : ∀ᶠ k : ℕ in atTop, N ≤ φ k :=
        hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N)
      obtain ⟨k, hk_ball, hk_N⟩ := (h_ev_ball.and h_ev_large).exists
      have hinv_le : 1 / ((φ k : ℝ) + 1) ≤ r := by
        have hpos_d : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hpos_d]
        have h2 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_N
        have := (div_lt_iff₀ hr).mp (lt_of_lt_of_le hN h2)
        linarith
      have hxd : Tendsto (fun s : ℝ ↦ μ (E r ∩ ball (seq (φ k)) s) / μ (ball (seq (φ k)) s))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hdens_k : Tendsto
            (fun s : ℝ ↦ μ (E (1 / ((φ k : ℝ) + 1)) ∩ ball (seq (φ k)) s) /
              μ (ball (seq (φ k)) s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa only [E, hE_eq] using hseq_dens (φ k)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdens_k tendsto_const_nhds ?_ ?_
        · exact Eventually.of_forall fun s ↦
            ENNReal.div_le_div_right
              (measure_mono (inter_subset_inter_left _ (hE_mono y0 z0 hinv_le))) _
        · exact Eventually.of_forall fun s ↦
            ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)
      exact ⟨seq (φ k), hk_ball, hE_mono y0 z0 hinv_le (hseq_mem' (φ k)),
        cone_hit_of_pos_dens (hE_meas y0 z0 r) hxd (hseq_cone (φ k))⟩
    exact case2_contra hΓ_cm hyz0 hcase2 hE_y hE_z hgood

/-- **Countable-target existence and uniqueness under literal existential
`IsLocallyUniformlyNonBranchingExists`**: when the target `ν` is concentrated on a countable set,
`[IsGeodesicSpace X]` and `IsLocallyUniformlyNonBranchingExists X` alone yield a unique optimal
plan and `μ`-a.e. unique Monge optimal transport map for `sqDistCost`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hν_cnt : ∃ S : Set X, S.Countable ∧ ν Sᶜ = 0)
    (hopt : HasOptimalTransportPlan sqDistCost μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) :=
  unique_optimalCoupling_and_mongeMap_of_all_induced measurable_sqDistCost hopt fun _ hπ ↦
    isInducedByMap_of_nonbranchingExists_denselyScattered_countable hnb hds hν_cnt hπ hopt.1

/-- **Countable-target Theorem `thm:main2` (`𝒫₂(X)`) under literal existential
`IsLocallyUniformlyNonBranchingExists`**: when `ν` is concentrated on a countable set and
`μ, ν` have finite second moments, `[IsGeodesicSpace X]` and
`IsLocallyUniformlyNonBranchingExists X` alone yield a unique optimal plan and `μ`-a.e. unique
Monge optimal transport map for `sqDistCost`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable_p2
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {μ ν : Measure X} [IsProbabilityMeasure ν] (hds : IsDenselyScattered μ)
    (hν_cnt : ∃ S : Set X, S.Countable ∧ ν Sᶜ = 0)
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) := by
  have : IsProbabilityMeasure μ := hds.1
  have hcost_fin : transportCost sqDistCost μ ν ≠ ∞ := by
    have hfun : (sqDistCost (X := X)) =
        fun p : X × X ↦ edist p.1 p.2 ^ (2 : ℝ≥0∞).toReal := by
      ext p; rw [sqDistCost_eq_edist_rpow]; norm_num
    rw [hfun, ← wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
    have hW_fin : wassersteinEDist 2 μ ν ≠ ∞ :=
      (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ2).mp hν2
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hW_fin
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν lowerSemicontinuous_sqDistCost
  exact exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable
    hnb hds hν_cnt ⟨hcost_fin, π, hπ⟩

/-- **Countable-target Corollary `cor:final` under literal existential
`IsLocallyUniformlyNonBranchingExists`**: on a Polish geodesic space `(X, d)` with a locally
finite, locally doubling reference measure `m`, if `μ ≪ m`, `ν` is concentrated on a countable set,
and `HasOptimalTransportPlan sqDistCost μ ν`, then `[IsGeodesicSpace X]` and
`IsLocallyUniformlyNonBranchingExists X` alone yield a unique optimal plan and `μ`-a.e. unique
Monge optimal transport map for `sqDistCost`. -/
theorem exists_unique_optimalPlan_and_map_of_nonbranchingExists_ac_locallyDoubling_countable
    (hnb : IsLocallyUniformlyNonBranchingExists X)
    {m : Measure X} [IsLocallyFiniteMeasure m]
    (hm : IsLocallyDoublingMeasure m)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : μ ≪ m) (hν_cnt : ∃ S : Set X, S.Countable ∧ ν Sᶜ = 0)
    (hopt : HasOptimalTransportPlan sqDistCost μ ν) :
    (∃! π : Measure (X × X), IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : X → X, IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T ∧
        (∀ π, IsOptimalCoupling sqDistCost π μ ν → π = graphPlan T μ) ∧
        (∀ S : X → X, IsMongeMinimizer sqDistCost μ ν S → S =ᵐ[μ] T) := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine unique_optimalCoupling_and_mongeMap_of_all_induced measurable_sqDistCost hopt
      fun π hπ ↦ ?_
    refine ⟨id, aemeasurable_id, ?_⟩
    refine Measure.ext fun s _ ↦ ?_
    have hπ_prob : IsProbabilityMeasure π := hπ.1.isProbabilityMeasure
    have hgp_prob : IsProbabilityMeasure (graphPlan id μ) := by
      have : IsCoupling (graphPlan id μ) μ μ :=
        (isCoupling_graphPlan_iff (μ := μ) aemeasurable_id).mpr ⟨aemeasurable_id, by simp⟩
      exact this.isProbabilityMeasure
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨⟨x, y⟩, hxy⟩ := Set.nonempty_iff_ne_empty.mpr hs
      have hs_univ : s = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun p ↦ (Subsingleton.elim p (x, y)).symm ▸ hxy
      simp [hs_univ]
  · have : NullSingletonClass m := hm.nullSingletonClass_of_isGeodesicSpace
    exact exists_unique_optimalPlan_and_map_of_nonbranchingExists_denselyScattered_countable hnb
      (isDenselyScattered_of_ac_locallyDoubling hm hμm) hν_cnt hopt

end MainTheorem2

end Papers.arxiv_2410_22567
