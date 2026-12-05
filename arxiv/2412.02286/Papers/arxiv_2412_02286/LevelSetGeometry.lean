module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise Smooth Functions and $C^2$ Level-Set Normal-Ball Geometry

Supporting geometric infrastructure under standard Lean axioms for piecewise smooth functions
across a codimension-one hypersurface $\Gamma = \gamma^{-1}(0)$ and normal-ball node existence
near $C^2$ level sets.

## Main declarations

* **Piecewise smooth functions across a hypersurface**: `piecewiseJumpFunc`,
  `piecewiseJumpFunc_def`, `piecewiseJumpFunc_of_nonneg`, `piecewiseJumpFunc_of_neg`,
  `smoothnessIndicator_congr_ball`.
* **Normal-ball node existence and $C^2$ level-set geometry**:
  `exists_node_in_set_of_normal_ball`, `exists_node_in_smooth_region_of_normal_ball`,
  `exists_node_in_set_of_normal_ball_gt_two_h`, `exists_node_in_smooth_region_of_dist_gt_two_h`,
  `exists_node_in_neg_region_of_dist_gt_two_h`, `exists_normal_ball_of_c2_levelSet`,
  `exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h`,
  `exists_normal_ball_neg_of_c2_levelSet_of_dist_gt_two_h`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v3`):
* Piecewise jump definition: `piecewiseJumpFunc` and its sign-branch simp
  lemmas.
* Discontinuity capture: `exists_node_in_smooth_region_of_normal_ball`,
  `exists_node_in_smooth_region_of_dist_gt_two_h`, `exists_normal_ball_of_c2_levelSet`, and
  `exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v3` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. In particular, the
discontinuity-capture estimate requires the evaluation point $x_0$ to lie at
distance strictly greater than $2h$ from $\Gamma$ (e.g., distance $\ge (2 + 2\varepsilon_0)h$ or
$\ge (c + 2\varepsilon_0)h$) together with a second-derivative curvature bound so that
$D^+ \cap B(x_0, c h)$ contains a ball of radius greater than $h$ (diameter $> 2h$) rather than
diameter $h(1 + \varepsilon_0)$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2412_02286

/-! ### 1. Piecewise Smooth Functions Across a Hypersurface -/

section PiecewiseJump

/-- Piecewise function across the zero level set $\Gamma = \gamma^{-1}(0)$, taking values
`f₁ x` on $\{x \mid 0 \le \gamma(x)\}$ and `f₂ x` on $\{x \mid \gamma(x) < 0\}$. -/
noncomputable def piecewiseJumpFunc {n : ℕ} (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ γ x then f₁ x else f₂ x

/-- Definitional unfolding of `Papers.arxiv_2412_02286.piecewiseJumpFunc`. -/
theorem piecewiseJumpFunc_def {n : ℕ} (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    piecewiseJumpFunc γ f₁ f₂ x = if 0 ≤ γ x then f₁ x else f₂ x := rfl

/-- Evaluation of `piecewiseJumpFunc` on the nonnegative region $\{x \mid 0 \le \gamma(x)\}$. -/
@[simp, grind =]
theorem piecewiseJumpFunc_of_nonneg {n : ℕ} {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : 0 ≤ γ x) :
    piecewiseJumpFunc γ f₁ f₂ x = f₁ x := by
  rw [piecewiseJumpFunc_def, ite_eq_left_iff]
  intro h
  exact absurd hx h

/-- Evaluation of `piecewiseJumpFunc` on the strictly negative region
$\{x \mid \gamma(x) < 0\}$. -/
@[simp, grind =]
theorem piecewiseJumpFunc_of_neg {n : ℕ} {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : γ x < 0) :
    piecewiseJumpFunc γ f₁ f₂ x = f₂ x := by
  rw [piecewiseJumpFunc_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_le.mpr hx)

private lemma smoothnessIndicatorOn_congr {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hfg : ∀ y ∈ S, f y = g y) :
    smoothnessIndicatorOn n S f = smoothnessIndicatorOn n S g := by
  obtain ⟨p, hp⟩ := exists_isDiscretePolyLeastSquares n 1 S f
  have hp_g : IsDiscretePolyLeastSquares n 1 S g p := by
    rw [isDiscretePolyLeastSquares_iff] at hp ⊢
    refine ⟨hp.1, fun q hq ↦ ?_⟩
    have h1 : ∑ y ∈ S, (g y - p y) ^ 2 = ∑ y ∈ S, (f y - p y) ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hfg y hy]
    have h2 : ∑ y ∈ S, (g y - q y) ^ 2 = ∑ y ∈ S, (f y - q y) ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hfg y hy]
    rw [h1, h2]
    exact hp.2 q hq
  rw [smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hp,
    smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hp_g]
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by rw [hfg y hy]

/-- Congruence of `smoothnessIndicator` when two functions agree on `Metric.ball (nodes i) δ`. -/
theorem smoothnessIndicator_congr_ball {N n : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (i : Fin N)
    (hfg : ∀ y ∈ Metric.ball (nodes i) δ, f y = g y) :
    smoothnessIndicator nodes δ f i = smoothnessIndicator nodes δ g i := by
  rw [smoothnessIndicator_def, smoothnessIndicator_def]
  refine smoothnessIndicatorOn_congr fun y hy ↦ hfg y ?_
  obtain ⟨j, hj, rfl⟩ := (mem_stencil_iff nodes δ i y).mp hy
  exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hj)

end PiecewiseJump

/-! ### 2. Normal-Ball Geometry for $C^2$ Level Sets -/

section LevelSetGeometry

private lemma exists_node_in_set_of_shifted_ball {n N : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hS_sub : S ⊆ Ω) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h s₀ : ℝ} (hc_nn : 0 ≤ c + 1) (hs₀ : 0 ≤ s₀)
    (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hball : Metric.closedBall (x₀ + (s₀ * h) • u) ((c + 1) * h) ⊆ S) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (s₀ + 1) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ S := by
  let p : EuclideanSpace ℝ (Fin n) := x₀ + (s₀ * h) • u
  have hcp_nn : 0 ≤ (c + 1) * h := mul_nonneg hc_nn hh_pos.le
  have hp_mem : p ∈ S := hball (Metric.mem_closedBall_self hcp_nn)
  have hpΩ : p ∈ Ω := hS_sub hp_mem
  have hne_N : Nonempty (Fin N) := by
    by_contra hempty
    have hrange : Set.range nodes = ∅ :=
      Set.range_eq_empty_iff.mpr ⟨fun j ↦ hempty ⟨j⟩⟩
    have hh0 : h = 0 := by rw [hh, hrange, Metric.fillDistance_empty_left]
    linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ dist p (nodes i))
    Finset.univ_nonempty
  have hinf_le : Metric.infDist p (Set.range nodes) ≤ h := by
    rw [hh]
    exact Metric.le_fillDistance_of_mem hΩ_bdd hpΩ
  have hdist_le : dist p (nodes i₀) ≤ h := by
    have hle_inf : dist p (nodes i₀) ≤ Metric.infDist p (Set.range nodes) :=
      (Metric.le_infDist (Set.range_nonempty nodes)).mpr (by
        rintro _ ⟨i, rfl⟩
        exact hi₀ i (Finset.mem_univ i))
    exact hle_inf.trans hinf_le
  refine ⟨i₀, ?_, ?_⟩
  · have hp_x₀ : ‖p - x₀‖ = s₀ * h := by
      simp only [p, add_sub_cancel_left, norm_smul, hu, mul_one]
      exact Real.norm_of_nonneg (mul_nonneg hs₀ hh_pos.le)
    have hi₀_p : ‖nodes i₀ - p‖ ≤ h := by
      simpa only [dist_eq_norm, norm_sub_rev] using hdist_le
    calc ‖nodes i₀ - x₀‖
        = ‖(nodes i₀ - p) + (p - x₀)‖ := by abel_nf
      _ ≤ ‖nodes i₀ - p‖ + ‖p - x₀‖ := norm_add_le _ _
      _ ≤ h + s₀ * h := add_le_add hi₀_p hp_x₀.le
      _ = (s₀ + 1) * h := by ring
  · intro y hy
    refine hball (Metric.mem_closedBall.mpr ?_)
    have hy_i₀ : dist y (nodes i₀) < c * h := Metric.mem_ball.mp hy
    have hi₀_p : dist (nodes i₀) p ≤ h := by simpa only [dist_comm] using hdist_le
    calc dist y p ≤ dist y (nodes i₀) + dist (nodes i₀) p := dist_triangle y (nodes i₀) p
      _ ≤ c * h + h := add_le_add hy_i₀.le hi₀_p
      _ = (c + 1) * h := by ring

/-- General normal-ball node existence: if `Ω` is bounded with fill distance `h > 0` for
`nodes`, `S ⊆ Ω`, `2 ≤ c`, `eps₀ ≤ 1`, and a normal ball
`closedBall (x₀ + (1 - eps₀) h • u) ((c + 1) h)` lies in `S`, then there exists a node
`nodes i₀` within `(c - eps₀) * h` of `x₀` whose `c * h`-ball lies inside `S`. -/
theorem exists_node_in_set_of_normal_ball {n N : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hS_sub : S ⊆ Ω) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ : ℝ} (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω)
    (hh_pos : 0 < h) (hε₀_le : eps₀ ≤ 1)
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hball : Metric.closedBall (x₀ + ((1 - eps₀) * h) • u) ((c + 1) * h) ⊆ S) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ S := by
  obtain ⟨i₀, hdist, hsub⟩ := exists_node_in_set_of_shifted_ball hΩ_bdd hS_sub nodes
    (by linarith) (sub_nonneg.mpr hε₀_le) hh hh_pos hu hball
  exact ⟨i₀, hdist.trans (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le), hsub⟩

/-- Normal-ball node existence: if `Ω` is bounded with fill distance `h > 0` for `nodes`,
`2 ≤ c`, `eps₀ ≤ 1`, and a normal ball `closedBall (x₀ + (1 - eps₀) h • u) ((c + 1) h)` lies in
`{z ∈ Ω | 0 ≤ γ z}`, then there exists a node `nodes i₀` within `(c - eps₀) * h` of `x₀` whose
`c * h`-ball lies inside `{z ∈ Ω | 0 ≤ γ z}`. -/
theorem exists_node_in_smooth_region_of_normal_ball {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ : ℝ} (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω)
    (hh_pos : 0 < h) (hε₀_le : eps₀ ≤ 1)
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hball : Metric.closedBall (x₀ + ((1 - eps₀) * h) • u) ((c + 1) * h) ⊆
      {z ∈ Ω | 0 ≤ γ z}) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z ∈ Ω | 0 ≤ γ z} :=
  exists_node_in_set_of_normal_ball hΩ_bdd (fun z (hz : z ∈ {z ∈ Ω | 0 ≤ γ z}) ↦ hz.1)
    nodes hc hh hh_pos hε₀_le hu hball

/-- Deep normal-ball node existence: if `Ω` is bounded with fill distance `h > 0` for `nodes`,
`S ⊆ Ω`, `2 ≤ c`, `eps₀ ≤ 1`, and `closedBall (x₀ + (c - 1 - eps₀) h • u) ((c + 1) h) ⊆ S`,
then there exists a node `nodes i₀` within `(c - eps₀) * h` of `x₀` whose `c * h`-ball lies
inside `S`. -/
theorem exists_node_in_set_of_normal_ball_gt_two_h {n N : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hS_sub : S ⊆ Ω) (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ : ℝ} (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω)
    (hh_pos : 0 < h) (hε₀_le : eps₀ ≤ 1)
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hball : Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆ S) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ S := by
  obtain ⟨i₀, hdist, hsub⟩ := exists_node_in_set_of_shifted_ball hΩ_bdd hS_sub nodes
    (by linarith) (by linarith) hh hh_pos hu hball
  exact ⟨i₀, hdist.trans_eq (by ring), hsub⟩

/-- Smooth-region specialization of `exists_node_in_set_of_normal_ball_gt_two_h` for
`{z ∈ Ω | 0 ≤ γ z}`. -/
theorem exists_node_in_smooth_region_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ : ℝ} (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω)
    (hh_pos : 0 < h) (hε₀_le : eps₀ ≤ 1)
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hball : Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆
      {z ∈ Ω | 0 ≤ γ z}) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z ∈ Ω | 0 ≤ γ z} :=
  exists_node_in_set_of_normal_ball_gt_two_h hΩ_bdd
    (fun z (hz : z ∈ {z ∈ Ω | 0 ≤ γ z}) ↦ hz.1) nodes hc hh hh_pos hε₀_le hu hball

/-- Negative-region specialization of `exists_node_in_set_of_normal_ball_gt_two_h` for
`{z ∈ Ω | γ z < 0}`. -/
theorem exists_node_in_neg_region_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ : ℝ} (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω)
    (hh_pos : 0 < h) (hε₀_le : eps₀ ≤ 1)
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hball : Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆
      {z ∈ Ω | γ z < 0}) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z ∈ Ω | γ z < 0} :=
  exists_node_in_set_of_normal_ball_gt_two_h hΩ_bdd
    (fun z (hz : z ∈ {z ∈ Ω | γ z < 0}) ↦ hz.1) nodes hc hh hh_pos hε₀_le hu hball

private lemma inner_sub_le_zero_of_tangent_closest {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {x₀ z₀ v : EuclideanSpace ℝ (Fin n)} (hz₀ : γ z₀ = 0)
    (hmin : ∀ z, γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hg_ne : fderiv ℝ γ z₀ ≠ 0) (hv : fderiv ℝ γ z₀ v = 0) :
    ⟪x₀ - z₀, v⟫_ℝ ≤ 0 := by
  obtain ⟨g₀, hg₀_apply, hg₀_norm⟩ : ∃ g₀ : EuclideanSpace ℝ (Fin n),
      (∀ w, ⟪g₀, w⟫_ℝ = fderiv ℝ γ z₀ w) ∧ ‖g₀‖ = ‖fderiv ℝ γ z₀‖ :=
    ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ γ z₀),
      fun _ ↦ InnerProductSpace.toDual_symm_apply,
      LinearIsometryEquiv.norm_map _ (fderiv ℝ γ z₀)⟩
  have hc_pos : 0 < ‖g₀‖ ^ 2 := sq_pos_of_pos (hg₀_norm ▸ norm_pos_iff.mpr hg_ne)
  obtain ⟨c_grad, hc_grad_pos, hc_grad_eq⟩ : ∃ c_grad : ℝ, 0 < c_grad ∧ c_grad = ‖g₀‖ ^ 2 :=
    ⟨‖g₀‖ ^ 2, hc_pos, rfl⟩
  let Φ : ℝ → ℝ → ℝ := fun t s ↦ γ (z₀ + t • v + s • g₀)
  have hγ_diff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγ_cont : Continuous γ := hγ.continuous
  have hγ_fd_cont : Continuous (fderiv ℝ γ) := hγ.continuous_fderiv (by norm_num)
  have hΦ_deriv_s : ∀ t s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Φ t r) (fderiv ℝ γ (z₀ + t • v + s • g₀) g₀) s := by
    intro t s
    have hline : HasDerivAt (fun r : ℝ ↦ z₀ + t • v + r • g₀) g₀ s := by
      simpa using ((hasDerivAt_id s).smul_const g₀).const_add (z₀ + t • v)
    exact (hγ_diff (z₀ + t • v + s • g₀)).hasFDerivAt.comp_hasDerivAt s hline
  let D₂ : ℝ × ℝ → ℝ := fun ts ↦ fderiv ℝ γ (z₀ + ts.1 • v + ts.2 • g₀) g₀
  have hD₂_cont : Continuous D₂ := by
    have hmap : Continuous fun ts : ℝ × ℝ ↦ z₀ + ts.1 • v + ts.2 • g₀ := by fun_prop
    exact (hγ_fd_cont.comp hmap).eval_const g₀
  have hD₂_0 : D₂ (0, 0) = c_grad := by
    simp [D₂, hc_grad_eq, ← hg₀_apply g₀]
  have hnhds : ∀ᶠ ts : ℝ × ℝ in nhds (0, 0), c_grad / 2 < D₂ ts :=
    hD₂_cont.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r₀ := ⟨r₀ / 3, by positivity, by linarith⟩
  have hD₂_box : ∀ t s : ℝ, |t| ≤ δ → |s| ≤ δ → c_grad / 2 ≤ D₂ (t, s) := by
    intro t s ht hs
    refine (hr₀_ball ?_).le
    rw [Metric.mem_ball, Prod.dist_eq]
    have ht' : dist t 0 < r₀ := by rw [Real.dist_eq, sub_zero]; linarith
    have hs' : dist s 0 < r₀ := by rw [Real.dist_eq, sub_zero]; linarith
    exact max_lt ht' hs'
  have hΦ_pos : 0 < Φ 0 δ := by
    have hcont : ContinuousOn (fun r : ℝ ↦ Φ 0 r) (Set.Icc 0 δ) :=
      hγ_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ z₀ + (0 : ℝ) • v + r • g₀) |>.continuousOn
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ Φ 0 r)
      (fun r ↦ D₂ (0, r)) hδ_pos hcont (fun r _ ↦ hΦ_deriv_s 0 r)
    have hD_le : c_grad / 2 ≤ D₂ (0, ξ) :=
      hD₂_box 0 ξ (by simp [hδ_pos.le]) (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    have hΦ0 : Φ 0 0 = 0 := by simp [Φ, hz₀]
    rw [hΦ0, sub_zero, sub_zero, eq_div_iff hδ_pos.ne'] at hslope
    have hmul : (c_grad / 2) * δ ≤ D₂ (0, ξ) * δ := mul_le_mul_of_nonneg_right hD_le hδ_pos.le
    have hpos_mul : 0 < (c_grad / 2) * δ := mul_pos (by positivity) hδ_pos
    linarith
  have hΦ_neg : Φ 0 (-δ) < 0 := by
    have hcont : ContinuousOn (fun r : ℝ ↦ Φ 0 r) (Set.Icc (-δ) 0) :=
      hγ_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ z₀ + (0 : ℝ) • v + r • g₀) |>.continuousOn
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ Φ 0 r)
      (fun r ↦ D₂ (0, r)) (neg_lt_zero.mpr hδ_pos) hcont (fun r _ ↦ hΦ_deriv_s 0 r)
    have hD_le : c_grad / 2 ≤ D₂ (0, ξ) :=
      hD₂_box 0 ξ (by simp [hδ_pos.le]) (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    have hΦ0 : Φ 0 0 = 0 := by simp [Φ, hz₀]
    have hneg_δ : (0 : ℝ) - (-δ) = δ := by ring
    rw [hΦ0, zero_sub, hneg_δ, eq_div_iff hδ_pos.ne'] at hslope
    have hmul : (c_grad / 2) * δ ≤ D₂ (0, ξ) * δ := mul_le_mul_of_nonneg_right hD_le hδ_pos.le
    have hpos_mul : 0 < (c_grad / 2) * δ := mul_pos (by positivity) hδ_pos
    linarith
  have hcont_t_pos : Continuous fun t : ℝ ↦ Φ t δ :=
    hγ_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ z₀ + t • v + δ • g₀)
  have hcont_t_neg : Continuous fun t : ℝ ↦ Φ t (-δ) :=
    hγ_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ z₀ + t • v + (-δ) • g₀)
  obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hcont_t_pos.continuousAt.eventually (lt_mem_nhds hΦ_pos))
  obtain ⟨η₂, hη₂_pos, hη₂_ball⟩ := Metric.mem_nhds_iff.mp
    (hcont_t_neg.continuousAt.eventually (gt_mem_nhds hΦ_neg))
  obtain ⟨η, hη_pos, hη_δ, hη_1, hη_2⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min δ (min η₁ η₂), lt_min hδ_pos (lt_min hη₁_pos hη₂_pos),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hs_exists : ∀ t : ℝ, 0 < t → t < η →
      ∃ s : ℝ, |s| ≤ δ ∧ Φ t s = 0 ∧ |s| ≤ (2 / c_grad) * |Φ t 0| := by
    intro t ht0 htη
    have ht_le : |t| ≤ δ := (abs_of_pos ht0).symm ▸ (htη.le.trans hη_δ)
    have ht_pos_δ : 0 < Φ t δ := hη₁_ball
      (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htη.trans_le hη_1)
    have ht_neg_δ : Φ t (-δ) < 0 := hη₂_ball
      (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htη.trans_le hη_2)
    have hcont_s : ContinuousOn (fun r : ℝ ↦ Φ t r) (Set.Icc (-δ) δ) :=
      hγ_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ z₀ + t • v + r • g₀) |>.continuousOn
    obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) hcont_s
      ⟨ht_neg_δ.le, ht_pos_δ.le⟩
    refine ⟨s, abs_le.mpr hs_mem, hs_zero, ?_⟩
    rcases lt_trichotomy s 0 with hs_lt | rfl | hs_gt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ Φ t r)
        (fun r ↦ D₂ (t, r)) hs_lt
        (hcont_s.mono fun r hr ↦ ⟨hs_mem.1.trans hr.1, hr.2.trans hδ_pos.le⟩)
        (fun r _ ↦ hΦ_deriv_s t r)
      have hD_le : c_grad / 2 ≤ D₂ (t, ξ) :=
        hD₂_box t ξ ht_le (abs_le.mpr ⟨by linarith [hξ.1, hs_mem.1], by linarith [hξ.2]⟩)
      have hneg_s : -s ≠ 0 := by linarith
      dsimp only at hs_zero hslope
      rw [hs_zero, sub_zero, zero_sub, eq_div_iff hneg_s] at hslope
      have hmul : (c_grad / 2) * (-s) ≤ D₂ (t, ξ) * (-s) :=
        mul_le_mul_of_nonneg_right hD_le (by linarith)
      have hle_phi : (c_grad / 2) * |s| ≤ |Φ t 0| := by
        rw [abs_of_neg hs_lt]
        exact hmul.trans (hslope ▸ le_abs_self _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_grad_pos]
      linarith
    · rw [abs_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hc_grad_pos.le) (abs_nonneg (Φ t 0))
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ Φ t r)
        (fun r ↦ D₂ (t, r)) hs_gt
        (hcont_s.mono fun r hr ↦ ⟨(neg_nonpos.mpr hδ_pos.le).trans hr.1, hr.2.trans hs_mem.2⟩)
        (fun r _ ↦ hΦ_deriv_s t r)
      have hD_le : c_grad / 2 ≤ D₂ (t, ξ) :=
        hD₂_box t ξ ht_le (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2, hs_mem.2]⟩)
      dsimp only at hs_zero hslope
      rw [hs_zero, zero_sub, sub_zero, eq_div_iff hs_gt.ne'] at hslope
      have hmul : (c_grad / 2) * s ≤ D₂ (t, ξ) * s := mul_le_mul_of_nonneg_right hD_le hs_gt.le
      have hle_phi : (c_grad / 2) * |s| ≤ |Φ t 0| := by
        rw [abs_of_pos hs_gt]
        have hneg_eq : D₂ (t, ξ) * s = -Φ t 0 := hslope
        linarith [neg_le_abs (Φ t 0)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_grad_pos]
      linarith
  have hΦ_t0_deriv : HasDerivAt (fun t : ℝ ↦ Φ t 0) 0 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • v + (0 : ℝ) • g₀) v 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀ using 1
      · ext r; simp
      · simp
    have hγ0 : HasFDerivAt γ (fderiv ℝ γ z₀) (z₀ + (0 : ℝ) • v + (0 : ℝ) • g₀) := by
      convert (hγ_diff z₀).hasFDerivAt using 1
      simp
    have hcomp := hγ0.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt (fun t : ℝ ↦ Φ t 0) (fderiv ℝ γ z₀ v) 0 at hcomp
    rwa [hv] at hcomp
  have htend : Filter.Tendsto (fun t : ℝ ↦ Φ t 0 / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    convert hΦ_t0_deriv.tendsto_slope_zero using 2
    simp [Φ, hz₀, div_eq_inv_mul]
  by_contra hpos_inner
  push Not at hpos_inner
  obtain ⟨A, hA_pos, hA_eq⟩ : ∃ A : ℝ, 0 < A ∧ A = ⟪x₀ - z₀, v⟫_ℝ :=
    ⟨⟪x₀ - z₀, v⟫_ℝ, hpos_inner, rfl⟩
  obtain ⟨B, hB_nn, hB_eq⟩ : ∃ B : ℝ, 0 ≤ B ∧ B = 2 * (2 / c_grad) * |⟪x₀ - z₀, g₀⟫_ℝ| :=
    ⟨2 * (2 / c_grad) * |⟪x₀ - z₀, g₀⟫_ℝ|, by positivity, rfl⟩
  obtain ⟨C, hC_nn, hC_eq⟩ : ∃ C : ℝ, 0 ≤ C ∧ C = 2 * (2 / c_grad) ^ 2 * ‖g₀‖ ^ 2 :=
    ⟨2 * (2 / c_grad) ^ 2 * ‖g₀‖ ^ 2, by positivity, rfl⟩
  obtain ⟨η₃, hη₃_pos, hη₃_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend (Metric.ball_mem_nhds 0 (by positivity : 0 < min (A / (2 * (B + 1))) 1)))
  obtain ⟨t, ht_pos, ht_lt_η, ht_lt_η₃, ht_le_quad⟩ :
      ∃ t : ℝ, 0 < t ∧ t < η ∧ t < η₃ ∧ t ≤ A / (2 * (2 * ‖v‖ ^ 2 + C + 1)) :=
    ⟨min (min (η / 2) (η₃ / 2)) (A / (2 * (2 * ‖v‖ ^ 2 + C + 1))), by positivity,
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith), min_le_right _ _⟩
  have hΦ_small : |Φ t 0| ≤ min (A / (2 * (B + 1))) 1 * t := by
    have hball := hη₃_ball
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_η₃,
        ht_pos.ne'⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_div,
      abs_of_pos ht_pos] at hball
    exact (div_le_iff₀ ht_pos).mp hball.le
  obtain ⟨s, -, hs_zero, hs_le⟩ := hs_exists t ht_pos ht_lt_η
  have hmin_sq : ‖x₀ - z₀‖ ^ 2 ≤ ‖x₀ - (z₀ + t • v + s • g₀)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin _ hs_zero) 2
  have hsplit_vec : x₀ - (z₀ + t • v + s • g₀) = (x₀ - z₀) - (t • v + s • g₀) := by abel
  rw [hsplit_vec] at hmin_sq
  nth_rw 2 [norm_sub_sq_real] at hmin_sq
  have hinner_exp : ⟪x₀ - z₀, t • v + s • g₀⟫_ℝ = t * A + s * ⟪x₀ - z₀, g₀⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hA_eq]
  have hnorm_vs : ‖t • v + s • g₀‖ ^ 2 ≤ 2 * t ^ 2 * ‖v‖ ^ 2 + 2 * s ^ 2 * ‖g₀‖ ^ 2 := by
    have htri : ‖t • v + s • g₀‖ ≤ |t| * ‖v‖ + |s| * ‖g₀‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (t • v) (s • g₀)
    have hsq1 : ‖t • v + s • g₀‖ ^ 2 ≤ (|t| * ‖v‖ + |s| * ‖g₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (|t| * ‖v‖ + |s| * ‖g₀‖) ^ 2 ≤ 2 * t ^ 2 * ‖v‖ ^ 2 + 2 * s ^ 2 * ‖g₀‖ ^ 2 := by
      calc (|t| * ‖v‖ + |s| * ‖g₀‖) ^ 2
          ≤ (|t| * ‖v‖ + |s| * ‖g₀‖) ^ 2 + (|t| * ‖v‖ - |s| * ‖g₀‖) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = 2 * |t| ^ 2 * ‖v‖ ^ 2 + 2 * |s| ^ 2 * ‖g₀‖ ^ 2 := by ring
        _ = 2 * t ^ 2 * ‖v‖ ^ 2 + 2 * s ^ 2 * ‖g₀‖ ^ 2 := by rw [sq_abs t, sq_abs s]
    exact hsq1.trans hsq2
  have hs_le_t : |s| ≤ (2 / c_grad) * (min (A / (2 * (B + 1))) 1 * t) :=
    hs_le.trans (mul_le_mul_of_nonneg_left hΦ_small (by positivity))
  have hs_le_1 : |s| ≤ (2 / c_grad) * t :=
    hs_le.trans (mul_le_mul_of_nonneg_left
      (hΦ_small.trans (mul_le_of_le_one_left ht_pos.le (min_le_right _ _))) (by positivity))
  have hs_sq : s ^ 2 ≤ (2 / c_grad) ^ 2 * t ^ 2 := by
    rw [← sq_abs s]
    calc |s| ^ 2 ≤ ((2 / c_grad) * t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_le_1 2
      _ = (2 / c_grad) ^ 2 * t ^ 2 := by ring
  have hterm1 : -2 * (s * ⟪x₀ - z₀, g₀⟫_ℝ) ≤ (A / 2) * t := by
    have hB1 : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc -2 * (s * ⟪x₀ - z₀, g₀⟫_ℝ)
        ≤ 2 * |s * ⟪x₀ - z₀, g₀⟫_ℝ| := by linarith [neg_le_abs (s * ⟪x₀ - z₀, g₀⟫_ℝ)]
      _ = 2 * |s| * |⟪x₀ - z₀, g₀⟫_ℝ| := by rw [abs_mul]; ring
      _ ≤ 2 * ((2 / c_grad) * (min (A / (2 * (B + 1))) 1 * t)) * |⟪x₀ - z₀, g₀⟫_ℝ| := by gcongr
      _ ≤ 2 * ((2 / c_grad) * ((A / (2 * (B + 1))) * t)) * |⟪x₀ - z₀, g₀⟫_ℝ| := by
          gcongr; exact min_le_left _ _
      _ = (B / (B + 1)) * ((A / 2) * t) := by
          have hne : B + 1 ≠ 0 := by positivity
          rw [hB_eq]; field_simp
      _ ≤ 1 * ((A / 2) * t) := mul_le_mul_of_nonneg_right hB1 (by positivity)
      _ = (A / 2) * t := one_mul _
  have hterm2 : 2 * t ^ 2 * ‖v‖ ^ 2 + 2 * s ^ 2 * ‖g₀‖ ^ 2 ≤ (A / 2) * t := by
    have hD_pos : 0 < 2 * ‖v‖ ^ 2 + C + 1 := by positivity
    calc 2 * t ^ 2 * ‖v‖ ^ 2 + 2 * s ^ 2 * ‖g₀‖ ^ 2
        ≤ 2 * t ^ 2 * ‖v‖ ^ 2 + 2 * ((2 / c_grad) ^ 2 * t ^ 2) * ‖g₀‖ ^ 2 := by gcongr
      _ = (2 * ‖v‖ ^ 2 + C) * t * t := by rw [hC_eq]; ring
      _ ≤ (2 * ‖v‖ ^ 2 + C + 1) * t * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht_pos.le) ht_pos.le
      _ ≤ (2 * ‖v‖ ^ 2 + C + 1) * (A / (2 * (2 * ‖v‖ ^ 2 + C + 1))) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_quad hD_pos.le) ht_pos.le
      _ = (A / 2) * t := by have hne : 2 * ‖v‖ ^ 2 + C + 1 ≠ 0 := hD_pos.ne'; field_simp
  have h2tA_raw : 2 * (t * A) ≤
      -2 * (s * ⟪x₀ - z₀, g₀⟫_ℝ) + (2 * t ^ 2 * ‖v‖ ^ 2 + 2 * s ^ 2 * ‖g₀‖ ^ 2) := by
    have h1 := hmin_sq; rw [hinner_exp] at h1; linarith [h1, hnorm_vs]
  have h2tA : 2 * t * A ≤ (A / 2) * t + (A / 2) * t := by linarith [h2tA_raw, hterm1, hterm2]
  have hfinal : 2 * t * A ≤ t * A := by linarith
  have hta_pos : 0 < t * A := mul_pos ht_pos hA_pos
  linarith

private lemma abs_sub_taylor_order1_global {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {M_γ : ℝ} (hM_γ : ∀ z, ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (z₀ y : EuclideanSpace ℝ (Fin n)) :
    |γ y - (γ z₀ + fderiv ℝ γ z₀ (y - z₀))| ≤ (1 / 2 : ℝ) * M_γ * ‖y - z₀‖ ^ 2 := by
  have hM_nn : 0 ≤ M_γ := (norm_nonneg _).trans (hM_γ z₀)
  have hfd_diff : Differentiable ℝ (fderiv ℝ γ) :=
    (hγ.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hlip : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ γ z - fderiv ℝ γ z₀‖ ≤ M_γ * ‖z - z₀‖ :=
    fun z ↦ Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hfd_diff x)
      (fun x _ ↦ by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hM_γ x)
      convex_univ (Set.mem_univ z₀) (Set.mem_univ z)
  let φ : ℝ → ℝ := fun t ↦ γ (z₀ + t • (y - z₀)) - γ z₀ - t * fderiv ℝ γ z₀ (y - z₀)
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ γ (z₀ + t • (y - z₀)) - fderiv ℝ γ z₀) (y - z₀)
  have hγ_diff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ + s • (y - z₀)) (y - z₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - z₀)).const_add z₀
    exact (((hγ_diff _).hasFDerivAt.comp_hasDerivAt t hline).sub_const (γ z₀)).sub
      (by simpa using (hasDerivAt_id t).mul_const (fderiv ℝ γ z₀ (y - z₀)))
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ (M_γ * ‖y - z₀‖ ^ 2) * t := fun t ht ↦ by
    calc |φ' t| = ‖(fderiv ℝ γ (z₀ + t • (y - z₀)) - fderiv ℝ γ z₀) (y - z₀)‖ := rfl
      _ ≤ ‖fderiv ℝ γ (z₀ + t • (y - z₀)) - fderiv ℝ γ z₀‖ * ‖y - z₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M_γ * ‖(z₀ + t • (y - z₀)) - z₀‖) * ‖y - z₀‖ :=
          mul_le_mul_of_nonneg_right (hlip _) (norm_nonneg _)
      _ = (M_γ * ‖y - z₀‖ ^ 2) * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
  let M : ℝ := M_γ * ‖y - z₀‖ ^ 2
  let B : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * M * t ^ 2
  have hB_cont : ContinuousOn B (Set.Icc 0 1) := by fun_prop
  have hB_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt B (M * t) (Set.Ici t) t := fun t _ ↦ by
    have hmul := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul ((1 / 2 : ℝ) * M)
    have hsq : HasDerivAt B (M * t) t := by
      convert hmul using 1
      · ext s; dsimp [B]; ring
      · simp only [id_eq]; ring
    exact hsq.hasDerivWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hupper : φ 1 ≤ (1 / 2 : ℝ) * M := by
    have hle := image_le_of_deriv_right_le_deriv_boundary hφ_cont
      (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [φ, B]) hB_cont hB_deriv
      (fun t ht ↦ (le_abs_self (φ' t)).trans (hbound t ⟨ht.1, ht.2.le⟩))
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    simpa [B] using hle
  have hlower : -(1 / 2 : ℝ) * M ≤ φ 1 := by
    have hle := image_le_of_deriv_right_le_deriv_boundary hφ_cont.neg
      (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).neg.hasDerivWithinAt) (by simp [φ, B]) hB_cont hB_deriv
      (fun t ht ↦ (neg_le_abs (φ' t)).trans (hbound t ⟨ht.1, ht.2.le⟩))
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    simp only [Pi.neg_apply, B, one_pow, mul_one] at hle
    linarith
  have habs : |φ 1| ≤ (1 / 2 : ℝ) * M := abs_le.mpr ⟨by linarith, hupper⟩
  have hφ_eq : φ 1 = γ y - (γ z₀ + fderiv ℝ γ z₀ (y - z₀)) := by
    simp only [φ, one_smul, add_sub_cancel, one_mul]; ring
  simpa [hφ_eq, M, mul_assoc] using habs

private lemma normal_ball_pos_of_shift {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀)
    {c h eps₀ s₀ R_bound m₁ M_γ : ℝ} (hc_nn : 0 ≤ c + 1) (hh : 0 < h)
    (hε₀_pos : 0 < eps₀) (hs₀_nn : 0 ≤ s₀) (hR_bound : c + 1 + s₀ ≤ R_bound)
    (hx₀_dist : (c + 1 + eps₀ - s₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * R_bound) ^ 2 * h < m₁ * eps₀) :
    let u : EuclideanSpace ℝ (Fin n) := (1 / ‖x₀ - z₀‖) • (x₀ - z₀)
    ‖u‖ = 1 ∧
      Metric.closedBall (x₀ + (s₀ * h) • u) ((c + 1) * h) ⊆ {z | 0 < γ z} := by
  dsimp only
  let d₀ : ℝ := ‖x₀ - z₀‖
  have hd₀_pos : 0 < d₀ := norm_pos_iff.mpr fun h0 ↦ by
    have hxz : x₀ = z₀ := sub_eq_zero.mp h0
    subst hxz
    linarith [hx₀, hz₀_mem]
  let u : EuclideanSpace ℝ (Fin n) := (1 / d₀) • (x₀ - z₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd₀_pos.le),
      one_div_mul_cancel hd₀_pos.ne']
  refine ⟨hu_norm, fun y hy ↦ ?_⟩
  rcases lt_or_ge ‖y - x₀‖ d₀ with hy_lt | hy_ge
  · by_contra hy_nmem
    have hy_le : γ y ≤ 0 := not_lt.mp hy_nmem
    let ψ : ℝ → ℝ := fun r ↦ γ (x₀ + r • (y - x₀))
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      hγ.continuous.comp (by fun_prop : Continuous fun r : ℝ ↦ x₀ + r • (y - x₀)) |>.continuousOn
    have hψ0 : ψ 0 = γ x₀ := by simp [ψ]
    have hψ1 : ψ 1 = γ y := by simp [ψ]
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hψ_cont
      (show (0 : ℝ) ∈ Set.Icc (ψ 1) (ψ 0) from ⟨by linarith, by linarith⟩)
    have hdist_r : ‖x₀ - (x₀ + r • (y - x₀))‖ < d₀ := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hy_lt
    linarith [hz₀_min (x₀ + r • (y - x₀)) hr0]
  · obtain ⟨g₀, hg₀_apply, hg₀_norm⟩ : ∃ g₀ : EuclideanSpace ℝ (Fin n),
        (∀ w, ⟪g₀, w⟫_ℝ = fderiv ℝ γ z₀ w) ∧ ‖g₀‖ = ‖fderiv ℝ γ z₀‖ :=
      ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ γ z₀),
        fun _ ↦ InnerProductSpace.toDual_symm_apply,
        LinearIsometryEquiv.norm_map _ (fderiv ℝ γ z₀)⟩
    have hg_ne : fderiv ℝ γ z₀ ≠ 0 := norm_pos_iff.mp (hm₁.trans_le hm₁_le)
    have hperp : ∀ v, fderiv ℝ γ z₀ v = 0 → ⟪x₀ - z₀, v⟫_ℝ = 0 := fun v hv ↦ by
      have h1 := inner_sub_le_zero_of_tangent_closest hγ hz₀_mem hz₀_min hg_ne hv
      have hv_neg : fderiv ℝ γ z₀ (-v) = 0 := by simp [hv]
      have h2 := inner_sub_le_zero_of_tangent_closest hγ hz₀_mem hz₀_min hg_ne hv_neg
      rw [inner_neg_right] at h2
      linarith
    have hg₀_sq_pos : 0 < ‖g₀‖ ^ 2 := sq_pos_of_pos (hg₀_norm ▸ norm_pos_iff.mpr hg_ne)
    obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = ⟪x₀ - z₀, g₀⟫_ℝ / ‖g₀‖ ^ 2 :=
      ⟨⟪x₀ - z₀, g₀⟫_ℝ / ‖g₀‖ ^ 2, rfl⟩
    let v : EuclideanSpace ℝ (Fin n) := (x₀ - z₀) - α • g₀
    have hv_ker : fderiv ℝ γ z₀ v = 0 := by
      rw [← hg₀_apply v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (x₀ - z₀) g₀, hα_eq, div_mul_cancel₀ _ hg₀_sq_pos.ne', sub_self]
    have hv_norm_sq : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪v, v⟫_ℝ = ⟪x₀ - z₀, v⟫_ℝ - α * ⟪g₀, v⟫_ℝ := by
            rw [inner_sub_left, real_inner_smul_left]
        _ = 0 := by rw [hperp v hv_ker, hg₀_apply v, hv_ker]; ring
    have hx₀_eq : x₀ - z₀ = α • g₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm_sq))
    have hα_pos : 0 < α := by
      by_contra hα_le
      rw [not_lt] at hα_le
      rcases hα_le.eq_or_lt with hα0 | hα_neg
      · rw [hα0, zero_smul] at hx₀_eq
        simp [d₀, hx₀_eq] at hd₀_pos
      · let ψ : ℝ → ℝ := fun r ↦ γ (z₀ + r • (x₀ - z₀))
        have hψ_deriv : HasDerivAt ψ (α * ‖g₀‖ ^ 2) 0 := by
          have hline : HasDerivAt (fun r : ℝ ↦ z₀ + r • (x₀ - z₀)) (x₀ - z₀) 0 := by
            convert ((hasDerivAt_id (0 : ℝ)).smul_const (x₀ - z₀)).const_add z₀ using 1
            · ext r; simp
            · simp
          have hγ0 : HasFDerivAt γ (fderiv ℝ γ z₀) (z₀ + (0 : ℝ) • (x₀ - z₀)) := by
            convert (hγ.differentiable (by norm_num) z₀).hasFDerivAt using 1
            simp
          have hcomp := hγ0.comp_hasDerivAt 0 hline
          have hval : fderiv ℝ γ z₀ (x₀ - z₀) = α * ‖g₀‖ ^ 2 := by
            rw [← hg₀_apply (x₀ - z₀), hx₀_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
          change HasDerivAt ψ (fderiv ℝ γ z₀ (x₀ - z₀)) 0 at hcomp
          rwa [hval] at hcomp
        have htend : Filter.Tendsto (fun r : ℝ ↦ ψ r / r) (nhdsWithin 0 {0}ᶜ)
            (nhds (α * ‖g₀‖ ^ 2)) := by
          convert hψ_deriv.tendsto_slope_zero using 2
          simp [ψ, hz₀_mem, div_eq_inv_mul]
        obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp
          (htend (gt_mem_nhds (mul_neg_of_neg_of_pos hα_neg hg₀_sq_pos)))
        obtain ⟨r₁, hr₁_pos, hr₁_lt1, hr₁_η₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧ r₁ < η₁ :=
          ⟨min (1 / 2) (η₁ / 2), lt_min (by norm_num) (by positivity),
            (min_le_left _ _).trans_lt (by norm_num),
            (min_le_right _ _).trans_lt (by linarith)⟩
        have hψr₁_neg : ψ r₁ < 0 := (div_neg_iff.mp (hη₁_ball
          ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]; exact hr₁_η₁,
            hr₁_pos.ne'⟩)).elim (fun h ↦ absurd h.2 (not_lt.mpr hr₁_pos.le)) (fun h ↦ h.1)
        have hψ_cont : ContinuousOn ψ (Set.Icc r₁ 1) :=
          (hγ.continuous.comp
            (by fun_prop : Continuous fun r : ℝ ↦ z₀ + r • (x₀ - z₀))).continuousOn
        have hψ1 : ψ 1 = γ x₀ := by simp [ψ]
        obtain ⟨r₀, hr₀, hr₀_zero⟩ := intermediate_value_Icc hr₁_lt1.le hψ_cont
          ⟨hψr₁_neg.le, (hψ1 ▸ hx₀).le⟩
        have hr₀_pos : 0 < r₀ := hr₁_pos.trans_le hr₀.1
        have hr₀_lt1 : r₀ < 1 := lt_of_le_of_ne hr₀.2 fun h1 ↦ by
          rw [h1, hψ1] at hr₀_zero; linarith
        have hdist_r₀ : ‖x₀ - (z₀ + r₀ • (x₀ - z₀))‖ < d₀ := by
          have hvec : x₀ - (z₀ + r₀ • (x₀ - z₀)) = (1 - r₀) • (x₀ - z₀) := by
            rw [sub_smul, one_smul]; abel
          rw [hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr₀.2)]
          nlinarith
        linarith [hz₀_min (z₀ + r₀ • (x₀ - z₀)) hr₀_zero]
    have hu_g₀ : u = (1 / ‖g₀‖) • g₀ := by
      have hd₀_mul : d₀ = α * ‖g₀‖ := by
        rw [show d₀ = ‖x₀ - z₀‖ from rfl, hx₀_eq, norm_smul, Real.norm_of_nonneg hα_pos.le]
      rw [show u = (1 / d₀) • (x₀ - z₀) from rfl, hx₀_eq, hd₀_mul, smul_smul]
      congr 1; field_simp [hα_pos.ne', (hg₀_norm ▸ norm_pos_iff.mpr hg_ne).ne']
    let p : EuclideanSpace ℝ (Fin n) := x₀ + (s₀ * h) • u
    have hy_p : ‖y - p‖ ≤ (c + 1) * h := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hy
    have hp_x₀ : ‖p - x₀‖ = s₀ * h := by
      simp only [p, add_sub_cancel_left, norm_smul, hu_norm, mul_one]
      exact Real.norm_of_nonneg (mul_nonneg hs₀_nn hh.le)
    have hy_x₀_le : ‖y - x₀‖ ≤ R_bound * h := by
      calc ‖y - x₀‖ = ‖(y - p) + (p - x₀)‖ := by abel_nf
        _ ≤ ‖y - p‖ + ‖p - x₀‖ := norm_add_le _ _
        _ ≤ (c + 1) * h + s₀ * h := add_le_add hy_p hp_x₀.le
        _ = (c + 1 + s₀) * h := by ring
        _ ≤ R_bound * h := mul_le_mul_of_nonneg_right hR_bound hh.le
    have hd₀_le : d₀ ≤ R_bound * h := hy_ge.trans hy_x₀_le
    have hy_z₀_le : ‖y - z₀‖ ≤ 2 * R_bound * h := by
      calc ‖y - z₀‖ = ‖(y - x₀) + (x₀ - z₀)‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + d₀ := norm_add_le _ _
        _ ≤ R_bound * h + R_bound * h := add_le_add hy_x₀_le hd₀_le
        _ = 2 * R_bound * h := by ring
    have hinner_u_yp : -((c + 1) * h) ≤ ⟪u, y - p⟫_ℝ := by
      have habs : |⟪u, y - p⟫_ℝ| ≤ (c + 1) * h :=
        (abs_real_inner_le_norm u (y - p)).trans (by rw [hu_norm, one_mul]; exact hy_p)
      exact (abs_le.mp habs).1
    have hinner_u_yz₀ : eps₀ * h ≤ ⟪u, y - z₀⟫_ℝ := by
      have hx₀_z₀ : x₀ - z₀ = d₀ • u := by
        rw [show u = (1 / d₀) • (x₀ - z₀) from rfl, smul_smul,
          mul_one_div_cancel hd₀_pos.ne', one_smul]
      have hyz₀_eq : y - z₀ = (y - p) + (d₀ + s₀ * h) • u := by
        calc y - z₀ = (y - (x₀ + (s₀ * h) • u)) + ((x₀ - z₀) + (s₀ * h) • u) := by abel
          _ = (y - p) + (d₀ + s₀ * h) • u := by rw [hx₀_z₀, add_smul]
      rw [hyz₀_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu_norm, one_pow, mul_one]
      have hdist_sub : (c + 1) * h + eps₀ * h - s₀ * h ≤ d₀ := by
        linarith
      linarith
    have hfd_lower : m₁ * eps₀ * h ≤ fderiv ℝ γ z₀ (y - z₀) := by
      have hfd_eq : fderiv ℝ γ z₀ (y - z₀) = ‖fderiv ℝ γ z₀‖ * ⟪u, y - z₀⟫_ℝ := by
        rw [← hg₀_apply (y - z₀), hu_g₀, real_inner_smul_left, hg₀_norm]
        have hpos_fd : ‖fderiv ℝ γ z₀‖ ≠ 0 := (hm₁.trans_le hm₁_le).ne'
        field_simp
      rw [hfd_eq]
      exact (show m₁ * eps₀ * h = m₁ * (eps₀ * h) by ring).trans_le
        ((mul_le_mul_of_nonneg_right hm₁_le (mul_nonneg hε₀_pos.le hh.le)).trans
          (mul_le_mul_of_nonneg_left hinner_u_yz₀ (norm_nonneg _)))
    have htaylor := abs_sub_taylor_order1_global hγ hM_γ z₀ y
    rw [hz₀_mem, zero_add] at htaylor
    have hM_nn : 0 ≤ M_γ := (norm_nonneg _).trans (hM_γ z₀)
    have hR_nn : 0 ≤ R_bound := by linarith
    have hrem_le : |γ y - fderiv ℝ γ z₀ (y - z₀)| ≤
        (1 / 2 : ℝ) * M_γ * (2 * R_bound) ^ 2 * h ^ 2 := by
      refine htaylor.trans ?_
      have hsq : ‖y - z₀‖ ^ 2 ≤ (2 * R_bound * h) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_z₀_le 2
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    have hlow : fderiv ℝ γ z₀ (y - z₀) -
        (1 / 2 : ℝ) * M_γ * (2 * R_bound) ^ 2 * h ^ 2 ≤ γ y := by
      linarith [(abs_le.mp hrem_le).1]
    have hcurv_h : (1 / 2 : ℝ) * M_γ * (2 * R_bound) ^ 2 * h ^ 2 < m₁ * eps₀ * h :=
      (show (1 / 2 : ℝ) * M_γ * (2 * R_bound) ^ 2 * h ^ 2 =
        ((1 / 2 : ℝ) * M_γ * (2 * R_bound) ^ 2 * h) * h by ring).trans_lt
        (mul_lt_mul_of_pos_right h_curv hh)
    change 0 < γ y
    linarith

/-- **Normal-ball geometric lemma for $C^2$ level sets**: if $\gamma \in C^2(\mathbb{R}^n)$ with
bounded second derivative $\|D^2\gamma\| \le M_\gamma$, `z₀` is a closest point on
$\Gamma = \gamma^{-1}(0)$ to `x₀` (`γ x₀ > 0`), `‖x₀ - z₀‖ ≥ (c + 2 * eps₀) * h`,
`0 < m₁ ≤ ‖fderiv ℝ γ z₀‖`, and `(1 / 2) * M_γ * (2 * (c + 2 - eps₀)) ^ 2 * h < m₁ * eps₀`,
then the unit outward normal `u = (1 / ‖x₀ - z₀‖) • (x₀ - z₀)` satisfies `‖u‖ = 1` and
`Metric.closedBall (x₀ + ((1 - eps₀) * h) • u) ((c + 1) * h) ⊆ {z | 0 < γ z}`. -/
theorem exists_normal_ball_of_c2_levelSet {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀)
    {c h eps₀ m₁ M_γ : ℝ} (hc : 2 ≤ c) (hh : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hx₀_dist : (c + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (c + 2 - eps₀)) ^ 2 * h < m₁ * eps₀) :
    let u : EuclideanSpace ℝ (Fin n) := (1 / ‖x₀ - z₀‖) • (x₀ - z₀)
    ‖u‖ = 1 ∧
      Metric.closedBall (x₀ + ((1 - eps₀) * h) • u) ((c + 1) * h) ⊆ {z | 0 < γ z} :=
  normal_ball_pos_of_shift (R_bound := c + 2 - eps₀) hγ hz₀_mem hz₀_min hx₀ (by linarith) hh
    hε₀_pos (sub_nonneg.mpr hε₀_le) (by linarith) (by linarith) hm₁ hm₁_le hM_γ h_curv

/-- **Sharp $> 2h$ normal-ball geometric lemma for $C^2$ level sets**: if
$\gamma \in C^2(\mathbb{R}^n)$ with $\|D^2\gamma\| \le M_\gamma$, `z₀` is a closest point on
$\Gamma = \gamma^{-1}(0)$ to `x₀` (`γ x₀ > 0`), `‖x₀ - z₀‖ ≥ (2 + 2 * eps₀) * h`,
`0 < m₁ ≤ ‖fderiv ℝ γ z₀‖`, and `(1 / 2) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀`,
then the unit outward normal `u = (1 / ‖x₀ - z₀‖) • (x₀ - z₀)` satisfies `‖u‖ = 1` and
`Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆ {z | 0 < γ z}`. -/
theorem exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀)
    {c h eps₀ m₁ M_γ : ℝ} (hc : 2 ≤ c) (hh : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀) :
    let u : EuclideanSpace ℝ (Fin n) := (1 / ‖x₀ - z₀‖) • (x₀ - z₀)
    ‖u‖ = 1 ∧
      Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆ {z | 0 < γ z} :=
  normal_ball_pos_of_shift (R_bound := 2 * c - eps₀) hγ hz₀_mem hz₀_min hx₀ (by linarith) hh
    hε₀_pos (by linarith) (by linarith) (by linarith) hm₁ hm₁_le hM_γ h_curv

/-- **Symmetric negative-region $> 2h$ normal-ball geometric lemma for $C^2$ level sets**:
when `γ x₀ < 0` at distance `‖x₀ - z₀‖ ≥ (2 + 2 * eps₀) * h` from a closest point
`z₀ ∈ γ⁻¹(0)`, the unit normal `u = (1 / ‖x₀ - z₀‖) • (x₀ - z₀)` satisfies `‖u‖ = 1` and
`Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆ {z | γ z < 0}`. -/
theorem exists_normal_ball_neg_of_c2_levelSet_of_dist_gt_two_h {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : γ x₀ < 0)
    {c h eps₀ m₁ M_γ : ℝ} (hc : 2 ≤ c) (hh : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀) :
    let u : EuclideanSpace ℝ (Fin n) := (1 / ‖x₀ - z₀‖) • (x₀ - z₀)
    ‖u‖ = 1 ∧
      Metric.closedBall (x₀ + ((c - 1 - eps₀) * h) • u) ((c + 1) * h) ⊆ {z | γ z < 0} := by
  have hm₁_neg : m₁ ≤ ‖fderiv ℝ (-γ) z₀‖ := by
    rw [fderiv_neg, norm_neg]
    exact hm₁_le
  have hM_γ_neg : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 (-γ) z‖ ≤ M_γ := fun z ↦ by
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hM_γ z
  obtain ⟨hu_norm, hball⟩ := exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h hγ.neg
    (by simp [hz₀_mem]) (fun z hz ↦ hz₀_min z (neg_eq_zero.mp hz)) (neg_pos.mpr hx₀)
    hc hh hε₀_pos hε₀_le hx₀_dist hm₁ hm₁_neg hM_γ_neg h_curv
  exact ⟨hu_norm, fun z hz ↦ neg_pos.mp (hball hz)⟩

end LevelSetGeometry

end Papers.arxiv_2412_02286
