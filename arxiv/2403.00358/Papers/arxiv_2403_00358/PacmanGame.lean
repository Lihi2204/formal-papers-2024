module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.ExitTimes
public import Papers.arxiv_2403_00358.MovingCircles
public import Papers.arxiv_2403_00358.SignedDistData

import Mathlib.Analysis.Convex.Basic

/-!
# Asymptotic `ν⁻¹`-Ball Hull and Small Pac-Man Game Bounds

Asymptotic `ν⁻¹`-ball hull `nuHull`, center convexity (`lem:0924`), exterior separation
(`lem:1011`), Carol's discrete moving-circle game bound (`lem:gote1011`), and Paul's discrete
moving-circle game bound for the Small Pac-Man (`prop:pacman`) example in Section 4.2 of
Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior of solutions to an obstacle
problem for the mean curvature flow equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `nuHull`, `CondA1`: intersection of closed `ν⁻¹`-balls containing `OMinus` and standing
  boundedness assumption `(A1)` (`0_main.tex:1045-1048`).
* `lem_0924`, `lem_1011`, `carol_nuHull_compl_gameValue_bound`: center-set convexity, thickened
  exterior separation, and Carol's discrete game bound outside `nuHull ν OMinus`.
* `pacmanObstacle`, `pacman_paul_gameValue_bound`: Small Pac-Man obstacle and Paul's discrete lower
  game bound on `interior (nuHull ν (pacmanObstacle R'))` (`prop:pacman`).

## Source correspondence

* `0_main.tex`:
  - `1043–1092`: `(A1)`, discrete bound for
    `\label{lem:gote1011}`.
  - `1093–1134`: `\label{prop:pacman}` (discrete game bound).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Asymptotic `ν⁻¹`-Ball Hull, Center Convexity, and Exterior Game Bound -/

/-- Intersection `A = ⋂ {closedBall z ν⁻¹ | OMinus ⊆ closedBall z ν⁻¹}` of closed balls of radius
`ν⁻¹` containing `OMinus` (`0_main.tex:1048`). -/
def nuHull (ν : ℝ) (OMinus : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂₀ {B | ∃ z : EuclideanSpace ℝ (Fin 2), B = Metric.closedBall z ν⁻¹ ∧ OMinus ⊆ B}

theorem nuHull_def (ν : ℝ) (OMinus : Set (EuclideanSpace ℝ (Fin 2))) :
    nuHull ν OMinus =
      ⋂₀ {B | ∃ z : EuclideanSpace ℝ (Fin 2), B = Metric.closedBall z ν⁻¹ ∧ OMinus ⊆ B} := by
  rw [nuHull]

@[simp]
theorem mem_nuHull_iff {ν : ℝ} {OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nuHull ν OMinus ↔
      ∀ z : EuclideanSpace ℝ (Fin 2),
        OMinus ⊆ Metric.closedBall z ν⁻¹ → x ∈ Metric.closedBall z ν⁻¹ := by
  rw [nuHull_def]
  constructor
  · intro hx z hz
    exact hx (Metric.closedBall z ν⁻¹) ⟨z, rfl, hz⟩
  · rintro hx B ⟨z, rfl, hz⟩
    exact hx z hz

/-- Every set `OMinus` is contained in its `ν⁻¹`-ball hull `nuHull ν OMinus`. -/
theorem subset_nuHull (ν : ℝ) (OMinus : Set (EuclideanSpace ℝ (Fin 2))) :
    OMinus ⊆ nuHull ν OMinus := fun _ hx ↦ mem_nuHull_iff.mpr fun _ hz ↦ hz hx

/-- The `ν⁻¹`-ball hull `nuHull ν OMinus` is closed. -/
theorem isClosed_nuHull (ν : ℝ) (OMinus : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (nuHull ν OMinus) := by
  rw [nuHull_def]
  refine isClosed_sInter ?_
  rintro B ⟨_, rfl, _⟩
  exact Metric.isClosed_closedBall

/-- Standing boundedness assumption `(A1)` of Section 4.2 (`0_main.tex:1045`):
`D0 ⊆ Metric.ball z R` for some `z ∈ ℝ²` and `R < ν⁻¹`. -/
def CondA1 (ν : ℝ) (D0 : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ z : EuclideanSpace ℝ (Fin 2), ∃ R < ν⁻¹, D0 ⊆ Metric.ball z R

theorem condA1_def (ν : ℝ) (D0 : Set (EuclideanSpace ℝ (Fin 2))) :
  CondA1 ν D0 = ∃ z : EuclideanSpace ℝ (Fin 2), ∃ R < ν⁻¹, D0 ⊆ Metric.ball z R := by
  rw [CondA1]

@[simp]
theorem condA1_iff (ν : ℝ) (D0 : Set (EuclideanSpace ℝ (Fin 2))) :
    CondA1 ν D0 ↔ ∃ z : EuclideanSpace ℝ (Fin 2), ∃ R < ν⁻¹, D0 ⊆ Metric.ball z R :=
  Iff.rfl

/-- Convexity of the set of centers `{y ∈ ℝ^d | O ⊆ closedBall y r}` (`\label{lem:0924}`,
`0_main.tex:1051-1059`). -/
theorem lem_0924 {d : ℕ} (O : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin d) | O ⊆ Metric.closedBall y r} := by
  intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ u hu
  have h1 : ‖u - y₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy₁ hu
  have h2 : ‖u - y₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy₂ hu
  rw [Metric.mem_closedBall, dist_eq_norm,
    show u - (α • y₁ + β • y₂) = α • (u - y₁) + β • (u - y₂) by
      calc u - (α • y₁ + β • y₂) = (α + β) • u - (α • y₁ + β • y₂) := by rw [hαβ, one_smul]
        _ = α • (u - y₁) + β • (u - y₂) := by module]
  calc ‖α • (u - y₁) + β • (u - y₂)‖
      ≤ ‖α • (u - y₁)‖ + ‖β • (u - y₂)‖ := norm_add_le _ _
    _ = α * ‖u - y₁‖ + β * ‖u - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    _ ≤ α * r + β * r := add_le_add (mul_le_mul_of_nonneg_left h1 hα)
        (mul_le_mul_of_nonneg_left h2 hβ)
    _ = r := by linear_combination r * hαβ

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_vec2_zero_left {c : ℝ} (hc : 0 ≤ c) :
    ‖(!₂[0, c] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  have hsq : ‖(!₂[0, c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by rw [norm_sq_fin2]; simp
  nlinarith [norm_nonneg (!₂[0, c] : EuclideanSpace ℝ (Fin 2))]

private lemma coord_abs_sub_le_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ ‖u - v‖ ∧ |u 1 - v 1| ≤ ‖u - v‖ :=
  ⟨by simpa using PiLp.norm_apply_le (u - v) 0, by simpa using PiLp.norm_apply_le (u - v) 1⟩

private lemma ne_univ_of_subset_ball {S : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (h : S ⊆ Metric.ball z R) : S ≠ Set.univ := fun hu ↦ by
  let w : EuclideanSpace ℝ (Fin 2) := z + !₂[0, max R 0 + 1]
  have hw : ‖w - z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using h (hu ▸ mem_univ w)
  rw [show w - z = !₂[0, max R 0 + 1] by dsimp only [w]; abel,
    norm_vec2_zero_left (by positivity)] at hw
  linarith [le_max_left R 0]

private lemma local_bounded_of_continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    ).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩

private lemma abs_eq_one_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : |σ| = 1 := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp

private lemma ball_subset_centers_step1 {ν a δ₁ δ₂ : ℝ} (ha : a < -δ₁)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) {OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hSu : OMinus ≠ Set.univ) {z : EuclideanSpace ℝ (Fin 2)}
    (hball : Metric.ball z (δ₁ + δ₂) ⊆
      {w : EuclideanSpace ℝ (Fin 2) | OMinus ⊆ Metric.closedBall w ν⁻¹}) :
    {y : EuclideanSpace ℝ (Fin 2) | -δ₁ < signedDistPlateau a OMinus y} ⊆
      Metric.closedBall z (ν⁻¹ - δ₂) := by
  have hO_sub : OMinus ⊆ Metric.closedBall z (ν⁻¹ - (δ₁ + δ₂)) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    let e : EuclideanSpace ℝ (Fin 2) := if u = z then !₂[1, 0] else ‖u - z‖⁻¹ • (u - z)
    have he : ‖e‖ = 1 := by
      dsimp only [e]; split_ifs with huz
      · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      · rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huz))]
    have huz_eq : u - z = ‖u - z‖ • e := by
      dsimp only [e]; split_ifs with huz
      · simp [huz]
      · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huz))]
    by_contra! hlt
    let s := max 0 (δ₁ + δ₂ - (‖u - z‖ + (δ₁ + δ₂) - ν⁻¹) / 2)
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hw_ball : z - s • e ∈ Metric.ball z (δ₁ + δ₂) := by
      rw [Metric.mem_ball, dist_eq_norm, show z - s • e - z = -(s • e) by abel,
        norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hs_nn]
      exact max_lt (by positivity) (by linarith)
    have hu_cb := hball hw_ball hu
    have hdiff : u - (z - s • e) = (‖u - z‖ + s) • e := by
      calc u - (z - s • e) = (u - z) + s • e := by abel
        _ = (‖u - z‖ + s) • e := by nth_rw 1 [huz_eq]; rw [← add_smul]
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff, norm_smul, he, mul_one,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hs_nn)] at hu_cb
    linarith [le_max_right 0 (δ₁ + δ₂ - (‖u - z‖ + (δ₁ + δ₂) - ν⁻¹) / 2)]
  rw [setOf_gt_neg_signedDistPlateau hδ₁ ha hSu]
  intro y hy
  obtain ⟨u, hu, hyu⟩ := Metric.mem_thickening_iff.mp hy
  rw [Metric.mem_closedBall]
  linarith [dist_triangle y u z, Metric.mem_closedBall.mp (hO_sub hu)]

/-- Thickened exterior separation (`\label{lem:1011}`, `0_main.tex:1061-1077`): for `x ∉ nuHull`,
there exist `δ₁, δ₂ > 0` and `zHat` such that both `zHat` and the `(A1)` center `z_a1` belong to
`C_{δ₁, δ₂}`, `max R (ν⁻¹ / 2) < ν⁻¹ - δ₂`, and `x ∉ closedBall zHat ν⁻¹`. -/
theorem lem_1011 {ν a R : ℝ} (hν : 0 < ν) (ha : a < 0)
    {OMinus D0 : Set (EuclideanSpace ℝ (Fin 2))} {z_a1 : EuclideanSpace ℝ (Fin 2)}
    (hSub : OMinus ⊆ D0) (hR : R < ν⁻¹) (hD0 : D0 ⊆ Metric.ball z_a1 R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ nuHull ν OMinus) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∃ zHat : EuclideanSpace ℝ (Fin 2),
      max R (ν⁻¹ / 2) < ν⁻¹ - δ₂ ∧
      ({y | -δ₁ < signedDistPlateau a OMinus y} ⊆ Metric.closedBall zHat (ν⁻¹ - δ₂)) ∧
      ({y | -δ₁ < signedDistPlateau a OMinus y} ⊆ Metric.closedBall z_a1 (ν⁻¹ - δ₂)) ∧
      x ∉ Metric.closedBall zHat ν⁻¹ := by
  set R' : ℝ := max R (ν⁻¹ / 2)
  have hR'_lt : R' < ν⁻¹ := max_lt hR (half_lt_self (inv_pos.mpr hν))
  have hD0' : D0 ⊆ Metric.ball z_a1 R' := hD0.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hSu : OMinus ≠ Set.univ := ne_univ_of_subset_ball (hSub.trans hD0')
  rw [mem_nuHull_iff] at hx; push Not at hx
  obtain ⟨z_t, hz_t_in, hx_out⟩ := hx
  have hx_gt : ν⁻¹ < ‖x - z_t‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_out
  set C00 : Set (EuclideanSpace ℝ (Fin 2)) := {w | OMinus ⊆ Metric.closedBall w ν⁻¹}
  have hball_a1 : Metric.ball z_a1 (ν⁻¹ - R') ⊆ C00 := fun w hw y hy ↦
    Metric.mem_closedBall.mpr (by
      linarith [dist_triangle y z_a1 w, dist_comm z_a1 w,
        Metric.mem_ball.mp (hD0' (hSub hy)), Metric.mem_ball.mp hw])
  let s : ℝ := min (1 / 2) ((‖x - z_t‖ - ν⁻¹) / (2 * (‖z_a1 - z_t‖ + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let zHat : EuclideanSpace ℝ (Fin 2) := (1 - s) • z_t + s • z_a1
  have hx_zHat : ν⁻¹ < ‖x - zHat‖ := by
    have htri : ‖x - z_t‖ - ‖s • (z_a1 - z_t)‖ ≤ ‖x - zHat‖ := by
      rw [show x - zHat = (x - z_t) - s • (z_a1 - z_t) by dsimp only [zHat]; module]
      exact norm_sub_norm_le _ _
    have hsmul : ‖s • (z_a1 - z_t)‖ < ‖x - z_t‖ - ν⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖z_a1 - z_t‖ ≤ s * (‖z_a1 - z_t‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        _ ≤ ((‖x - z_t‖ - ν⁻¹) / (2 * (‖z_a1 - z_t‖ + 1))) * (‖z_a1 - z_t‖ + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (‖x - z_t‖ - ν⁻¹) / 2 := by field_simp [show ‖z_a1 - z_t‖ + 1 ≠ 0 by positivity]
        _ < ‖x - z_t‖ - ν⁻¹ := by linarith
    linarith
  have hball_zHat : Metric.ball zHat (s * (ν⁻¹ - R')) ⊆ C00 := fun w hw ↦ by
    let w' : EuclideanSpace ℝ (Fin 2) := z_a1 + s⁻¹ • (w - zHat)
    have hw'_mem : w' ∈ Metric.ball z_a1 (ν⁻¹ - R') := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hw_lt : ‖w - zHat‖ < s * (ν⁻¹ - R') := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact (mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr hs_pos)).trans_eq
        (inv_mul_cancel_left₀ hs_pos.ne' _)
    have hcomb : (1 - s) • z_t + s • w' = w := by
      dsimp only [w', zHat]; rw [smul_add, smul_inv_smul₀ hs_pos.ne']; abel
    exact hcomb ▸ (lem_0924 OMinus ν⁻¹) hz_t_in (hball_a1 hw'_mem) (by linarith) hs_pos.le (by ring)
  let δ : ℝ := min (-a / 2) (s * (ν⁻¹ - R') / 3)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have ha_δ : a < -δ := by linarith [min_le_left (-a / 2) (s * (ν⁻¹ - R') / 3)]
  have h2δ_zHat : 2 * δ ≤ s * (ν⁻¹ - R') := by linarith [min_le_right (-a / 2) (s * (ν⁻¹ - R') / 3)]
  have h2δ_a1 : 2 * δ ≤ ν⁻¹ - R' :=
    h2δ_zHat.trans (mul_le_of_le_one_left (by linarith) hs_lt1.le)
  exact ⟨δ, hδ_pos, δ, hδ_pos, zHat, by linarith,
    ball_subset_centers_step1 ha_δ hδ_pos hδ_pos hSu
      ((Metric.ball_subset_ball (by linarith)).trans hball_zHat),
    ball_subset_centers_step1 ha_δ hδ_pos hδ_pos hSu
      ((Metric.ball_subset_ball (by linarith)).trans hball_a1),
    by simp [Metric.mem_closedBall, dist_eq_norm, hx_zHat]⟩

private lemma carol_pmds_one_step {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ y z z' : EuclideanSpace ℝ (Fin 2),
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖w‖ = 1 → ‖z' - z‖ ≤ (δ / 2) * ν ^ 2 * ε ^ 2 →
        y ∈ (Metric.closedBall z (ν⁻¹ - δ))ᶜ →
        ∃ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ (Metric.closedBall z' (ν⁻¹ - δ))ᶜ := by
  obtain ⟨ε₀, hε₀, hpmds⟩ := lem_pmds_part1_carol hν hδ
  refine ⟨ε₀, hε₀, fun ε hε y z z' v w hv hw hzz' hy ↦ ?_⟩
  obtain ⟨b₀, hb₀⟩ := exists_isCarolConcentric y z ν ε v w
  refine ⟨b₀, ?_⟩
  let z_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then z else z'
  let x_seq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec y fun m prev ↦ prev + playerStep ε ν v w
    (if m = 0 then b₀ else Classical.choose (exists_isCarolConcentric prev z' ν ε v w))
  let b_seq : ℕ → Fin 1 → Bool := fun m ↦
    if m = 0 then b₀ else Classical.choose (exists_isCarolConcentric (x_seq m) z' ν ε v w)
  have hcarol : IsPushMovingCircleCarol x_seq z_seq ν ε (fun _ ↦ v) (fun _ ↦ w) b_seq
      ((δ / 2) * ν ^ 2 * ε ^ 2) := by
    rw [isPushMovingCircleCarol_def]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases m with _ | m
    · simpa [z_seq] using hzz'
    · simp only [z_seq, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero]; positivity
    · simpa [x_seq, z_seq, b_seq] using hb₀
    · simpa [z_seq, b_seq] using
        Classical.choose_spec (exists_isCarolConcentric (x_seq (m + 1)) z' ν ε v w)
  simpa [x_seq, z_seq, b_seq] using hpmds ε hε x_seq z_seq (fun _ ↦ v) (fun _ ↦ w) b_seq
    (fun _ ↦ rfl) (fun _ ↦ hv) (fun _ ↦ hw) hcarol (by simpa [x_seq, z_seq] using hy) 1

private lemma paul_pmds_one_step {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ y z z' : EuclideanSpace ℝ (Fin 2),
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → Bool),
        IsPaulConcentric y z v w → ‖z' - z‖ ≤ (ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2 →
        y ∈ Metric.closedBall z (ν⁻¹ + δ) →
        y + playerStep ε ν v w b ∈ Metric.closedBall z' (ν⁻¹ + δ) := by
  obtain ⟨ε₀, hε₀, hpmds⟩ := lem_pmds_part2 hν hδ
  refine ⟨ε₀, hε₀, fun ε hε y z z' v w b hp hzz' hy ↦ ?_⟩
  let z_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then z else z'
  let x_seq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec y fun m prev ↦ prev + playerStep ε ν
    (if m = 0 then v else Classical.choose (exists_isPaulConcentric (by decide) prev z'))
    (if m = 0 then w else
      Classical.choose (Classical.choose_spec (exists_isPaulConcentric (by decide) prev z'))) b
  let v_seq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun m ↦
    if m = 0 then v else Classical.choose (exists_isPaulConcentric (by decide) (x_seq m) z')
  let w_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then w else
    Classical.choose (Classical.choose_spec (exists_isPaulConcentric (by decide) (x_seq m) z'))
  have hpaul : IsPushMovingCirclePaul x_seq z_seq v_seq w_seq
      ((ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2) := by
    rw [isPushMovingCirclePaul_def]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases m with _ | m
    · simpa [z_seq] using hzz'
    · simp only [z_seq, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero]; positivity
    · simpa [x_seq, z_seq, v_seq, w_seq] using hp
    · simpa [z_seq, v_seq, w_seq] using Classical.choose_spec
        (Classical.choose_spec (exists_isPaulConcentric (by decide) (x_seq (m + 1)) z'))
  simpa [x_seq, z_seq, v_seq, w_seq] using hpmds ε hε x_seq z_seq v_seq w_seq (fun _ ↦ b)
    (fun _ ↦ rfl) hpaul (by simpa [x_seq, z_seq] using hy) 1

/-- Carol's discrete moving-circle game bound outside `nuHull ν OMinus` (`\label{lem:gote1011}`,
`0_main.tex:1083-1092`). -/
theorem carol_nuHull_compl_gameValue_bound {ν a : ℝ} (hν : 0 < ν) (ha : a < 0)
    {OMinus D0 : Set (EuclideanSpace ℝ (Fin 2))} (hSub : OMinus ⊆ D0) (hA1 : CondA1 ν D0)
    (ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ nuHull ν OMinus) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀,
      gameValue ν (signedDistPlateau a OMinus) ψPlus (signedDistPlateau a D0) 0 x t ε ≤ -c := by
  obtain ⟨z_a1, R, hR_lt, hD0_ball0⟩ := hA1
  obtain ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, z₀, hR_δ₂, hz₀_C, hza1_C, hx_out⟩ :=
    lem_1011 hν ha hSub hR_lt hD0_ball0 hx
  set R' : ℝ := max R (ν⁻¹ / 2)
  have hD0_ball : D0 ⊆ Metric.ball z_a1 R' :=
    hD0_ball0.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hSu_D0 : D0 ≠ Set.univ := ne_univ_of_subset_ball hD0_ball
  obtain ⟨ε_pmds, hε_pmds, hpmds_step⟩ := carol_pmds_one_step hν hδ₂_pos
  set rate : ℝ := (δ₂ / 2) * ν ^ 2
  have hrate_pos : 0 < rate := by positivity
  set τ : ℝ := (‖z_a1 - z₀‖ + 1) / rate
  set gap_D0 : ℝ := min ((ν⁻¹ - δ₂ - R') / 2) (-a / 2)
  have hgap_pos : 0 < gap_D0 := lt_min (by linarith) (by linarith)
  set c : ℝ := min δ₁ gap_D0
  refine ⟨τ, by positivity, c, lt_min hδ₁_pos hgap_pos, ε_pmds, hε_pmds, fun t ht ε hε ↦ ?_⟩
  set N : ℕ := numRounds t ε
  let dir : EuclideanSpace ℝ (Fin 2) := if z_a1 = z₀ then 0 else ‖z_a1 - z₀‖⁻¹ • (z_a1 - z₀)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    z₀ + (min (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖) • dir
  have hz_step : ∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ rate * ε ^ 2 := fun n ↦ by
    dsimp only [z]
    rw [show z₀ + (min (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖z_a1 - z₀‖) • dir -
        (z₀ + (min (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖) • dir) =
        (min (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖z_a1 - z₀‖ -
          min (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖) • dir by module]
    have hdir_le : ‖dir‖ ≤ 1 := by
      dsimp only [dir]; split_ifs with heq
      · simp
      · rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))]
    have hstep_eq : rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 - rate * (n : ℝ) * ε ^ 2 = rate * ε ^ 2 := by
      push_cast; ring
    have hmono : rate * (n : ℝ) * ε ^ 2 ≤ rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 := by
      linarith [hstep_eq, show 0 ≤ rate * ε ^ 2 by positivity]
    have hdiff_le : min (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖z_a1 - z₀‖ -
        min (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖ ≤ rate * ε ^ 2 := by
      rcases le_total (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖ with hle | hge
      · rw [min_eq_left hle]
        linarith [min_le_left (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖z_a1 - z₀‖, hstep_eq]
      · rw [min_eq_right hge, min_eq_right (hge.trans hmono), sub_self]; positivity
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (min_le_min_right _ hmono))]
    exact (mul_le_mul hdiff_le hdir_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hz_mem_C : ∀ n : ℕ,
      {y | -δ₁ < signedDistPlateau a OMinus y} ⊆ Metric.closedBall (z n) (ν⁻¹ - δ₂) := fun n ↦ by
    dsimp only [z, dir]; split_ifs with heq
    · simpa [smul_zero] using hz₀_C
    · have hne : ‖z_a1 - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      set α := (min (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖) * ‖z_a1 - z₀‖⁻¹
      have hα_nn : 0 ≤ α := mul_nonneg (le_min (by positivity) (norm_nonneg _))
        (inv_nonneg.mpr (norm_nonneg _))
      have hα_le1 : α ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (inv_nonneg.mpr (norm_nonneg _))).trans_eq (mul_inv_cancel₀ hne)
      have hcomb : (1 - α) • z₀ + α • z_a1 =
          z₀ + (min (rate * (n : ℝ) * ε ^ 2) ‖z_a1 - z₀‖) • (‖z_a1 - z₀‖⁻¹ • (z_a1 - z₀)) := by
        dsimp only [α]; rw [smul_smul]; module
      exact hcomb ▸ (lem_0924 _ _) hz₀_C hza1_C (by linarith) hα_nn (by ring)
  have hz_N : z N = z_a1 := by
    have hN_ge : ‖z_a1 - z₀‖ ≤ rate * (N : ℝ) * ε ^ 2 := by
      have h2 := le_numRounds_mul_sq (t := t) hε.1
      have h3 : ‖z_a1 - z₀‖ + 1 = rate * τ := by dsimp only [τ]; field_simp [hrate_pos.ne']
      nlinarith
    dsimp only [z, dir]; rw [min_eq_right hN_ge]; split_ifs with heq
    · subst heq; simp
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))]; abel
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ (Metric.closedBall (z (N - k)) (ν⁻¹ - δ₂))ᶜ
  have hS0 : ∀ y ∈ S 0, signedDistPlateau a D0 y ≤ -c := fun y hy ↦ by
    simp only [S, Nat.sub_zero, hz_N, Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
    have hy_not : y ∉ Metric.thickening gap_D0 D0 := by
      rw [Metric.mem_thickening_iff]; rintro ⟨w, hw, hyw⟩
      linarith [dist_triangle y w z_a1, Metric.mem_ball.mp (hD0_ball hw),
        min_le_left ((ν⁻¹ - δ₂ - R') / 2) (-a / 2)]
    exact (signedDistPlateau_le_neg_of_notMem_thickening hgap_pos
      (by linarith [min_le_right ((ν⁻¹ - δ₂ - R') / 2) (-a / 2)]) hSu_D0 hy_not).trans
      (by linarith [min_le_right δ₁ gap_D0])
  have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), signedDistPlateau a OMinus y ≤ -c ∧
      (ψPlus y ≤ -c ∨ ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖w‖ = 1 → ∃ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) :=
    fun k y hy ↦ ⟨by
      by_contra! hgt
      exact hy (hz_mem_C (N - (k + 1))
        (show -δ₁ < signedDistPlateau a OMinus y by linarith [min_le_left δ₁ gap_D0])),
      Or.inr fun v w hv hw ↦ hpmds_step ε hε y (z (N - (k + 1))) (z (N - k)) v w hv hw (by
        rcases le_or_gt (k + 1) N with hkN | hkN
        · rw [show N - k = N - (k + 1) + 1 by omega]; exact hz_step _
        · rw [show N - (k + 1) = 0 by omega, show N - k = 0 by omega, sub_self, norm_zero]
          positivity) hy⟩
  have hx_S : x ∈ S N := by
    simp only [S, Nat.sub_self, z, Nat.cast_zero, mul_zero, zero_mul, min_eq_left (norm_nonneg _),
      zero_smul, add_zero, Set.mem_compl_iff, Metric.mem_closedBall]
    have hx_gt : ν⁻¹ < dist x z₀ := not_le.mp (Metric.mem_closedBall.not.mp hx_out)
    exact not_le.mpr (by linarith)
  rw [gameValue_def]
  exact gameValueRounds_le_of_carol_invariant hν.le (by decide) S hS0 hS_step N x hx_S

/-! ### Small Pac-Man Obstacle and Paul's Discrete Game Bound (`prop:pacman`) -/

/-- Small Pac-Man obstacle `B_{R'}(0) \ {(p, q) | q ≥ |p|}` (`0_main.tex:1094`). -/
def pacmanObstacle (R' : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 R' \ {x | |x 0| ≤ x 1}

theorem pacmanObstacle_def (R' : ℝ) :
    pacmanObstacle R' = Metric.ball 0 R' \ {x | |x 0| ≤ x 1} := by
  rw [pacmanObstacle]

/-- The Small Pac-Man obstacle `pacmanObstacle R'` is open. -/
theorem isOpen_pacmanObstacle (R' : ℝ) : IsOpen (pacmanObstacle R') := by
  rw [pacmanObstacle_def]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).abs
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  exact Metric.isOpen_ball.sdiff (isClosed_le hc0 hc1)

private lemma pacman_interior_nuHull_subset {ν R' : ℝ} (hν : 0 < ν) (hR'0 : 0 < R')
    (hR'1 : R' < ν⁻¹) :
    let y_pac := R' / Real.sqrt 2 - Real.sqrt ((ν⁻¹) ^ 2 - R' ^ 2 / 2)
    interior (nuHull ν (pacmanObstacle R')) ⊆
      Metric.ball 0 R' ∩ Metric.ball !₂[0, y_pac] ν⁻¹ := by
  intro y_pac
  have hR_sq : R' ^ 2 < (ν⁻¹) ^ 2 := pow_lt_pow_left₀ hR'1 hR'0.le two_ne_zero
  have hdiff_pos : 0 < (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by linarith [sq_nonneg R']
  have hy_neg : y_pac < 0 := by
    dsimp only [y_pac]
    have h1 : (R' / Real.sqrt 2) ^ 2 < (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rw [Real.sqrt_sq (by positivity)] at h2; linarith
  have hsub_ball0 : nuHull ν (pacmanObstacle R') ⊆ Metric.closedBall 0 R' := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
    have hu_pos : 0 < ‖u‖ := hR'0.trans hgt
    let e : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
    let z : EuclideanSpace ℝ (Fin 2) := (R' - ν⁻¹) • e
    have hz_in : pacmanObstacle R' ⊆ Metric.closedBall z ν⁻¹ := fun w hw ↦ by
      have hw_lt : ‖w‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
        _ = ‖w‖ + (ν⁻¹ - R') := by
            rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
        _ ≤ ν⁻¹ := by linarith
    have hu_z := (mem_nuHull_iff.mp hu) z hz_in
    have hdiff : u - z = (‖u‖ + ν⁻¹ - R') • e := by
      dsimp only [z, e]
      rw [show u - (R' - ν⁻¹) • (‖u‖⁻¹ • u) = ‖u‖ • (‖u‖⁻¹ • u) - (R' - ν⁻¹) • (‖u‖⁻¹ • u) by
        congr 1; rw [smul_inv_smul₀ hu_pos.ne'], ← sub_smul]
      congr 1; ring
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith)] at hu_z
    linarith
  have hsub_ypac : nuHull ν (pacmanObstacle R') ⊆ Metric.closedBall !₂[0, y_pac] ν⁻¹ :=
    fun u hu ↦ (mem_nuHull_iff.mp hu) !₂[0, y_pac] fun w ⟨hw_ball, hw_cone⟩ ↦ by
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 < R' ^ 2 := by
        rw [← norm_sq_fin2]
        exact pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)
          (norm_nonneg w) two_ne_zero
      have hw1_lt : w 1 < R' / Real.sqrt 2 := by
        rcases le_or_gt (w 1) 0 with hle | hgt
        · exact hle.trans_lt (by positivity)
        · have h2 : w 1 ^ 2 < |w 0| ^ 2 := pow_lt_pow_left₀ (not_le.mp hw_cone) hgt.le two_ne_zero
          rw [sq_abs] at h2
          exact (sq_lt_sq₀ hgt.le (by positivity)).mp
            (by rw [div_pow, Real.sq_sqrt zero_le_two]; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_fin2]
      simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one]
      have hid : (R' / Real.sqrt 2 - y_pac) ^ 2 = (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by
        dsimp only [y_pac]; rw [sub_sub_cancel, Real.sq_sqrt hdiff_pos.le]
      have h2 : (R' / Real.sqrt 2) ^ 2 = R' ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
      have hcalc : R' ^ 2 - 2 * y_pac * (R' / Real.sqrt 2) + y_pac ^ 2 = (ν⁻¹) ^ 2 := by
        linear_combination hid - h2
      nlinarith
  refine fun x hx ↦ ⟨?_, ?_⟩
  · have h1 := interior_mono hsub_ball0 hx
    rwa [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR'0.ne'] at h1
  · have h2 := interior_mono hsub_ypac hx
    rwa [interior_closedBall (!₂[0, y_pac] : EuclideanSpace ℝ (Fin 2)) (inv_pos.mpr hν).ne'] at h2

private lemma pacman_collar_ball_subset {ν R' y_pac c₀ δ₂ η_q r_in δ₁ y_next : ℝ}
    (hR'0 : 0 < R') (hR'1 : R' < ν⁻¹) (hc₀_pos : 0 < c₀)
    (hy_pac_id : (R' / Real.sqrt 2) ^ 2 + (R' / Real.sqrt 2 - y_pac) ^ 2 = (ν⁻¹) ^ 2)
    (hδ₂_sq : (ν⁻¹ + δ₂) ^ 2 ≤ (ν⁻¹) ^ 2 + c₀ ^ 2 / 2)
    (hη_pos : 0 < η_q) (hη_le_R : η_q ≤ R' / Real.sqrt 2)
    (hη_D : η_q * (4 * ν⁻¹ - 2 * y_pac + 1) ≤ c₀ ^ 2 / 2)
    (hr_in_def : r_in = R' / Real.sqrt 2 - η_q / 2) (hr_in_pos : 0 < r_in)
    (hδ₁_pos : 0 < δ₁) (hδ₁_y : δ₁ ≤ -y_pac / 16) (hδ₁_η : δ₁ ≤ η_q / 16)
    (hyn_le : y_next ≤ y_pac - c₀) {y u : EuclideanSpace ℝ (Fin 2)}
    (hy_cone : |y 0| - 4 * δ₁ ≤ y 1) (hu_cb : ‖u - !₂[0, y_next]‖ ≤ ν⁻¹ + δ₂)
    (huy : ‖u - y‖ ≤ δ₁) (hu_lt_cone : u 1 < |u 0| - 4 * δ₁) :
    Metric.ball u (2 * δ₁) ⊆ pacmanObstacle R' := by
  have hcoord := coord_abs_sub_le_norm u y
  have hu_gt_cone : |u 0| - 6 * δ₁ ≤ u 1 := by
    have h1 : |u 0| ≤ |y 0| + δ₁ := by
      calc |u 0| = |(u 0 - y 0) + y 0| := by ring_nf
        _ ≤ |u 0 - y 0| + |y 0| := abs_add_le _ _
        _ ≤ |y 0| + δ₁ := by linarith [hcoord.1]
    linarith [(abs_le.mp (hcoord.2.trans huy)).1]
  have hu1_ge_half : y_pac / 2 ≤ u 1 := by linarith [abs_nonneg (u 0)]
  have hu_ypac_sq : u 0 ^ 2 + (u 1 - y_pac) ^ 2 ≤ (ν⁻¹) ^ 2 - c₀ ^ 2 / 2 := by
    have hcb_sq : u 0 ^ 2 + (u 1 - y_next) ^ 2 ≤ (ν⁻¹ + δ₂) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hu_cb 2
      rw [norm_sq_fin2] at h1; simpa using h1
    have hsq_m :=
      pow_le_pow_left₀ (by linarith) (show u 1 - y_pac + c₀ ≤ u 1 - y_next by linarith) 2
    nlinarith
  have hu1_le_rin : u 1 ≤ R' / Real.sqrt 2 - η_q := by
    rcases le_or_gt (u 1) 0 with hu1_np | hu1_pos
    · linarith
    · have hu1_sq_le : u 1 ^ 2 ≤ u 0 ^ 2 := by
        have := pow_le_pow_left₀ hu1_pos.le (by linarith : u 1 ≤ |u 0|) 2
        rwa [sq_abs] at this
      have hgap_q : c₀ ^ 2 / 2 ≤
          (R' / Real.sqrt 2 - u 1) * (2 * (R' / Real.sqrt 2) + 2 * u 1 - 2 * y_pac) := by nlinarith
      have hpos_diff : 0 < R' / Real.sqrt 2 - u 1 := by
        by_contra! hle
        have hnp := mul_nonpos_of_nonpos_of_nonneg hle
          (show 0 ≤ 2 * (R' / Real.sqrt 2) + 2 * u 1 - 2 * y_pac by
            linarith [show 0 < R' / Real.sqrt 2 by positivity])
        linarith [sq_pos_of_pos hc₀_pos]
      set D_pac := 4 * ν⁻¹ - 2 * y_pac + 1
      have hD_pos : 0 < D_pac := by dsimp only [D_pac]; linarith
      have hdiv : R' / Real.sqrt 2 ≤ R' :=
        div_le_self hR'0.le (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      have hprod_le : (R' / Real.sqrt 2 - u 1) * (2 * (R' / Real.sqrt 2) + 2 * u 1 - 2 * y_pac) ≤
          (R' / Real.sqrt 2 - u 1) * D_pac :=
        mul_le_mul_of_nonneg_left (by dsimp only [D_pac]; linarith) hpos_diff.le
      have hcmp : η_q * D_pac ≤ (R' / Real.sqrt 2 - u 1) * D_pac := by
        dsimp only [D_pac] at *; linarith
      linarith [le_of_mul_le_mul_right hcmp hD_pos]
  have hu0_abs : |u 0| ≤ r_in := by linarith
  have hu1_abs : |u 1| ≤ r_in := abs_le.mpr ⟨by linarith [abs_nonneg (u 0)], by linarith⟩
  have hu_norm : ‖u‖ ≤ R' - 2 * δ₁ := by
    have hsq_u : ‖u‖ ^ 2 ≤ 2 * r_in ^ 2 := by
      rw [norm_sq_fin2]
      have h0 : u 0 ^ 2 ≤ r_in ^ 2 := by
        rw [← sq_abs (u 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hu0_abs 2
      have h1 : u 1 ^ 2 ≤ r_in ^ 2 := by
        rw [← sq_abs (u 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hu1_abs 2
      linarith
    have hsqrt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hrin_bd : Real.sqrt 2 * r_in ≤ R' - 2 * δ₁ := by
      have hid : Real.sqrt 2 * r_in = R' - (Real.sqrt 2 / 2) * η_q := by
        rw [hr_in_def, mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']; ring
      nlinarith
    have hsq_rhs : 2 * r_in ^ 2 ≤ (R' - 2 * δ₁) ^ 2 := by
      calc 2 * r_in ^ 2 = (Real.sqrt 2 * r_in) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
        _ ≤ (R' - 2 * δ₁) ^ 2 := pow_le_pow_left₀ (by positivity) hrin_bd 2
    exact (sq_le_sq₀ (norm_nonneg u)
      ((by positivity : 0 < Real.sqrt 2 * r_in).le.trans hrin_bd)).mp (hsq_u.trans hsq_rhs)
  intro w hw
  have hwu : ‖w - u‖ < 2 * δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  refine ⟨Metric.mem_ball.mpr (by
    rw [dist_zero_right, show w = (w - u) + u by abel]; linarith [norm_add_le (w - u) u]), ?_⟩
  simp only [Set.mem_ofPred_eq, not_le]
  have hcw := coord_abs_sub_le_norm w u
  have hw0 : |u 0| - 2 * δ₁ < |w 0| := by
    have h1 : |u 0| ≤ |w 0 - u 0| + |w 0| := by
      calc |u 0| = |-(w 0 - u 0) + w 0| := by ring_nf
        _ ≤ |-(w 0 - u 0)| + |w 0| := abs_add_le _ _
        _ = |w 0 - u 0| + |w 0| := by rw [abs_neg]
    linarith [hcw.1]
  linarith [(abs_le.mp hcw.2).2]

private lemma vertical_pmds_paul_bound {ν δ₁ δ₂ c σ y_init q_floor : ℝ}
    (hν : 0 < ν) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hc_δ₁ : c ≤ δ₁) (hσ : σ ^ 2 = 1)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψm_c : Continuous ψMinus) (hψp_c : Continuous ψPlus) (hu0_c : Continuous u0)
    (hψm_u0 : ∀ y, ψMinus y ≤ u0 y) (hc_ψp : ∀ y, c ≤ ψPlus y)
    {Tube Chamber : Set (EuclideanSpace ℝ (Fin 2))} (hTube_u0 : ∀ y ∈ Tube, c ≤ u0 y)
    (hTube_step : ∃ ε_tube > 0, ∀ ε ∈ Ioo 0 ε_tube, ∀ y ∈ Tube, c ≤ ψMinus y ∨
      ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ Tube)
    (hCh_floor : ∀ y ∈ Chamber, q_floor ≤ σ * y 1)
    (hCh_exit : ∀ (y y' : EuclideanSpace ℝ (Fin 2)) (y_c : ℝ),
      y_init ≤ y_c → y ∈ Chamber → ‖y' - !₂[0, -σ * y_c]‖ ≤ ν⁻¹ + δ₂ →
      ‖y' - y‖ ≤ δ₁ → y' ∉ Chamber → y' ∈ Tube ∨ δ₁ < ψMinus y')
    {x : EuclideanSpace ℝ (Fin 2)} (hx_ch : x ∈ Chamber)
    (hx_cb : ‖x - !₂[0, -σ * y_init]‖ ≤ ν⁻¹ + δ₂) :
    ∃ τ > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀,
      c ≤ gameValue ν ψMinus ψPlus u0 0 x t ε := by
  obtain ⟨ε_pmds, hε_pmds, hpmds_step⟩ := paul_pmds_one_step hν hδ₂
  obtain ⟨ε_tube, hε_tube, htube⟩ := hTube_step
  set rate : ℝ := ν ^ 2 * δ₂ / (2 * (1 + ν * δ₂))
  have hrate_pos : 0 < rate := by positivity
  set span_y : ℝ := max 1 (ν⁻¹ + δ₂ - q_floor - y_init + 1)
  have hspan_pos : 0 < span_y := lt_of_lt_of_le one_pos (le_max_left _ _)
  set τ : ℝ := span_y / rate
  set ε₀ : ℝ := min (min ε_pmds ε_tube) (min 1 (δ₁ / (Real.sqrt 2 + ν + 1)))
  refine ⟨τ, by positivity, ε₀, lt_min (lt_min hε_pmds hε_tube) (lt_min one_pos (by positivity)),
    fun t ht ε hε ↦ ?_⟩
  have hε_p : ε ∈ Ioo 0 ε_pmds := ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_t : ε ∈ Ioo 0 ε_tube := ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hstep_norm : ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
      (b : Fin 1 → Bool), Orthonormal ℝ v → ‖w‖ = 1 → ‖playerStep ε ν v w b‖ ≤ δ₁ :=
    fun v w b hv hw ↦ by
      have h1 := norm_playerStep_le hε.1.le ν hv hw b
      rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one, abs_of_pos hν] at h1
      have hε1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
      have hmul := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2 + ν + 1)).mp
        (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε.1]
      nlinarith [mul_le_mul_of_nonneg_left hε_sq hν.le]
  set N : ℕ := numRounds t ε
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[0, -σ * (y_init + (n : ℝ) * rate * ε ^ 2)]
  let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ Chamber ∩ Metric.closedBall (z n) (ν⁻¹ + δ₂)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ Ω (N - k) ∪ (Tube ∪ {y | δ₁ < ψMinus y})
  have hΩ_N : Ω N = ∅ := by
    ext y; simp only [Ω, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy_ch hy_cb
    have hN_ge : span_y < (N : ℝ) * rate * ε ^ 2 := by
      have h1 := le_numRounds_mul_sq (t := t) hε.1
      have h2 : span_y = τ * rate := by dsimp only [τ]; field_simp [hrate_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right ht hrate_pos]
    have hdist1 : |y 1 - (z N) 1| ≤ ν⁻¹ + δ₂ := (coord_abs_sub_le_norm y (z N)).2.trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cb)
    have hprod_le : σ * (y 1 - (z N) 1) ≤ ν⁻¹ + δ₂ := (le_abs_self _).trans
      (by rw [abs_mul, abs_eq_one_of_sq_eq_one hσ, one_mul]; exact hdist1)
    have hprod_eq : σ * (y 1 - (z N) 1) = σ * y 1 + y_init + (N : ℝ) * rate * ε ^ 2 := by
      change σ * (y 1 - (-σ * (y_init + (N : ℝ) * rate * ε ^ 2))) = _
      linear_combination (y_init + (N : ℝ) * rate * ε ^ 2) * hσ
    linarith [hCh_floor y hy_ch, le_max_right 1 (ν⁻¹ + δ₂ - q_floor - y_init + 1)]
  have hS0 : ∀ y ∈ S 0, c ≤ u0 y := by
    rintro y (hy_om | hy_tu | hy_st)
    · rw [Nat.sub_zero, hΩ_N] at hy_om; exact hy_om.elim
    · exact hTube_u0 y hy_tu
    · exact hc_δ₁.trans (hy_st.le.trans (hψm_u0 y))
  have hψ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M := fun R ↦ by
    obtain ⟨M₁, hM₁⟩ := local_bounded_of_continuous hψm_c R
    obtain ⟨M₂, hM₂⟩ := local_bounded_of_continuous hψp_c R
    exact ⟨max M₁ M₂, fun y hy ↦
      ⟨(hM₁ y hy).trans (le_max_left _ _), (hM₂ y hy).trans (le_max_right _ _)⟩⟩
  have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), c ≤ ψMinus y ∨
      (c ≤ ψPlus y ∧ ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) := by
    rintro k y (⟨hy_ch, hy_cb⟩ | hy_tu | hy_st)
    · refine Or.inr ⟨hc_ψp y, ?_⟩
      obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric (by decide) y (z (N - (k + 1)))
      have hvw_d := (isPaulConcentric_def y (z (N - (k + 1))) v w).mp hvw
      refine ⟨v, w, hvw_d.1, hvw_d.2.1, fun b ↦ ?_⟩
      set y' := y + playerStep ε ν v w b
      have hz_diff : ‖z (N - k) - z (N - (k + 1))‖ ≤ rate * ε ^ 2 := by
        rcases le_or_gt (k + 1) N with hkN | hkN
        · rw [show N - k = N - (k + 1) + 1 by omega]
          have hsq_z : ‖z (N - (k + 1) + 1) - z (N - (k + 1))‖ ^ 2 = (rate * ε ^ 2) ^ 2 := by
            rw [norm_sq_fin2]
            simp only [z, Nat.cast_add, Nat.cast_one, PiLp.sub_apply, Fin.isValue,
              Matrix.cons_val_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Matrix.cons_val_one, zero_add]
            linear_combination (rate * ε ^ 2) ^ 2 * hσ
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_z.le
        · rw [show N - (k + 1) = 0 by omega, show N - k = 0 by omega, sub_self, norm_zero]
          positivity
      have hy'_cb := hpmds_step ε hε_p y (z (N - (k + 1))) (z (N - k)) v w b hvw hz_diff hy_cb
      by_cases hy'_ch : y' ∈ Chamber
      · exact Or.inl ⟨hy'_ch, hy'_cb⟩
      · exact Or.inr (hCh_exit y y' (y_init + ((N - k : ℕ) : ℝ) * rate * ε ^ 2)
          (by linarith [show 0 ≤ ((N - k : ℕ) : ℝ) * rate * ε ^ 2 by positivity]) hy_ch
          (by simpa [z, Metric.mem_closedBall, dist_eq_norm] using hy'_cb)
          (by simpa [y'] using hstep_norm v w b hvw_d.1 hvw_d.2.1) hy'_ch)
    · rcases htube ε hε_t y hy_tu with hq | ⟨v, w, hv, hw, hst⟩
      · exact Or.inl hq
      · exact Or.inr ⟨hc_ψp y, v, w, hv, hw, fun b ↦ Or.inr (Or.inl (hst b))⟩
    · exact Or.inl (hc_δ₁.trans hy_st.le)
  rw [gameValue_def]
  exact le_gameValueRounds_of_paul_invariant hν.le (by decide) hψ_loc
    (local_bounded_of_continuous hu0_c) hε.1.le S hS0 hS_step N x
    (Or.inl ⟨hx_ch, by simpa [z, Nat.sub_self, Metric.mem_closedBall, dist_eq_norm] using hx_cb⟩)

/-- Paul's discrete lower game bound for the Small Pac-Man obstacle (`\label{prop:pacman}`,
`0_main.tex:1105-1134`). -/
theorem pacman_paul_gameValue_bound {ν R' a : ℝ} (hν : 0 < ν) (hR'0 : 0 < R')
    (hR'1 : R' < ν⁻¹) (ha : a < 0)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hSub : pacmanObstacle R' ⊆ D0) (hA1 : CondA1 ν D0)
    {ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ} (hψp_cont : Continuous ψPlus)
    (hψp_pos : ∃ m_plus > 0, ∀ y, m_plus ≤ ψPlus y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior (nuHull ν (pacmanObstacle R'))) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀,
      c ≤ gameValue ν (signedDistPlateau a (pacmanObstacle R')) ψPlus
        (signedDistPlateau a D0) 0 x t ε := by
  obtain ⟨z_a1, R_a1, _, hD0_ball⟩ := hA1
  obtain ⟨m_plus, hm_plus_pos, hm_plus⟩ := hψp_pos
  set OMinus := pacmanObstacle R'
  set ψMinus := signedDistPlateau a OMinus
  set u0 := signedDistPlateau a D0
  have hSu_O : OMinus ≠ Set.univ := ne_univ_of_subset_ball (fun _ hw ↦ hw.1)
  have hSu_D0 : D0 ≠ Set.univ := ne_univ_of_subset_ball hD0_ball
  by_cases hxO : x ∈ OMinus
  · have hpos_x : 0 < ψMinus x := by
      have hx_mem : x ∈ {y | 0 < ψMinus y} :=
        (setOf_pos_signedDistPlateau (a := a) ha (isOpen_pacmanObstacle R')).symm ▸ hxO
      exact hx_mem
    exact ⟨1, one_pos, ψMinus x / 2, half_pos hpos_x, 1, one_pos, fun t ht ε hε ↦
      (half_lt_self hpos_x).le.trans
        (psiMinus_le_gameValue_of_pos ν ψMinus ψPlus u0 0 x (one_pos.trans ht) hε.1)⟩
  · set y_pac : ℝ := R' / Real.sqrt 2 - Real.sqrt ((ν⁻¹) ^ 2 - R' ^ 2 / 2)
    have hR_sq : R' ^ 2 < (ν⁻¹) ^ 2 := pow_lt_pow_left₀ hR'1 hR'0.le two_ne_zero
    have hdiff_pos : 0 < (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by linarith [sq_nonneg R']
    have hy_neg : y_pac < 0 := by
      dsimp only [y_pac]
      have h1 : (R' / Real.sqrt 2) ^ 2 < (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rw [Real.sqrt_sq (by positivity)] at h2; linarith
    have hy_pac_id : (R' / Real.sqrt 2) ^ 2 + (R' / Real.sqrt 2 - y_pac) ^ 2 = (ν⁻¹) ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      have : (R' / Real.sqrt 2 - y_pac) ^ 2 = (ν⁻¹) ^ 2 - R' ^ 2 / 2 := by
        dsimp only [y_pac]; rw [sub_sub_cancel, Real.sq_sqrt hdiff_pos.le]
      linarith
    obtain ⟨hx_ball0, hx_ypac⟩ := pacman_interior_nuHull_subset hν hR'0 hR'1 hx
    have hx_cone : |x 0| ≤ x 1 := by by_contra hlt; exact hxO ⟨hx_ball0, hlt⟩
    have hx_gap : 0 < ν⁻¹ - ‖x - !₂[0, y_pac]‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hx_ypac
      change ‖x - !₂[0, y_pac]‖ < ν⁻¹ at hx_ypac; linarith
    set c₀ : ℝ := min ((ν⁻¹ - ‖x - !₂[0, y_pac]‖) / 2) (-y_pac / 2)
    have hc₀_pos : 0 < c₀ := lt_min (by linarith) (by linarith)
    set δ₂ : ℝ := min 1 (c₀ ^ 2 / (2 * (2 * ν⁻¹ + 1)))
    have hδ₂_pos : 0 < δ₂ := lt_min one_pos (by positivity)
    have hδ₂_sq : (ν⁻¹ + δ₂) ^ 2 ≤ (ν⁻¹) ^ 2 + c₀ ^ 2 / 2 := by
      have hle2 := (le_div_iff₀ (by positivity : 0 < 2 * (2 * ν⁻¹ + 1))).mp
        (min_le_right 1 (c₀ ^ 2 / (2 * (2 * ν⁻¹ + 1))))
      nlinarith [min_le_left 1 (c₀ ^ 2 / (2 * (2 * ν⁻¹ + 1)))]
    set D_pac : ℝ := 4 * ν⁻¹ - 2 * y_pac + 1
    have hD_pac_pos : 0 < D_pac := by dsimp only [D_pac]; linarith [inv_pos.mpr hν]
    set η_q : ℝ := min (R' / Real.sqrt 2) (c₀ ^ 2 / (2 * D_pac))
    have hη_q_pos : 0 < η_q := lt_min (by positivity) (by positivity)
    have hη_D : η_q * (4 * ν⁻¹ - 2 * y_pac + 1) ≤ c₀ ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pac_pos.le).trans_eq
        (by field_simp [hD_pac_pos.ne'])
    set r_in : ℝ := R' / Real.sqrt 2 - η_q / 2
    have hr_in_pos : 0 < r_in := by
      dsimp only [r_in]; linarith [min_le_left (R' / Real.sqrt 2) (c₀ ^ 2 / (2 * D_pac))]
    set δ₁ : ℝ := min (min (η_q / 16) (-y_pac / 16)) (r_in / 8)
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
    have hx_z₀ : ‖x - !₂[0, -(1 : ℝ) * (-y_pac + c₀)]‖ ≤ ν⁻¹ + δ₂ := by
      have hsub : x - !₂[0, -(1 : ℝ) * (-y_pac + c₀)] = (x - !₂[0, y_pac]) + !₂[0, c₀] := by
        ext i; fin_cases i <;> simp; ring
      have hlt : ‖x - !₂[0, -(1 : ℝ) * (-y_pac + c₀)]‖ < ν⁻¹ := by
        rw [hsub]
        calc ‖(x - !₂[0, y_pac]) + !₂[0, c₀]‖ ≤ ‖x - !₂[0, y_pac]‖ + ‖(!₂[0, c₀] : _)‖ :=
              norm_add_le _ _
          _ < ν⁻¹ := by
              rw [norm_vec2_zero_left hc₀_pos.le]
              linarith [min_le_left ((ν⁻¹ - ‖x - !₂[0, y_pac]‖) / 2) (-y_pac / 2)]
      linarith
    obtain ⟨τ, hτ, ε₀, hε₀, hgame⟩ := vertical_pmds_paul_bound hν hδ₁_pos hδ₂_pos
      (min_le_left δ₁ m_plus) (σ := 1) (y_init := -y_pac + c₀) (q_floor := -4 * δ₁) (by norm_num)
      (continuous_signedDistPlateau a OMinus) hψp_cont (continuous_signedDistPlateau a D0)
      (signedDistPlateau_mono ha hSub hSu_D0) (fun y ↦ (min_le_right δ₁ m_plus).trans (hm_plus y))
      (Tube := ∅) (Chamber := {w | |w 0| - 4 * δ₁ ≤ w 1}) (fun _ h ↦ h.elim)
      ⟨1, one_pos, fun _ _ _ h ↦ h.elim⟩
      (fun y hy ↦ by change |y 0| - 4 * δ₁ ≤ y 1 at hy; linarith [abs_nonneg (y 0)])
      (fun y y' y_c hyc hy hy'_cb hy'y hy'_out ↦ Or.inr
        (lt_signedDistPlateau_of_ball_subset ha hδ₁_pos (by linarith) hSu_O
          (pacman_collar_ball_subset hR'0 hR'1 hc₀_pos hy_pac_id hδ₂_sq hη_q_pos (min_le_left _ _)
            hη_D rfl hr_in_pos hδ₁_pos ((min_le_left _ _).trans (min_le_right _ _))
            ((min_le_left _ _).trans (min_le_left _ _)) (by linarith) hy hy'_cb hy'y
            (not_le.mp hy'_out))))
      (by change |x 0| - 4 * δ₁ ≤ x 1; linarith) hx_z₀
    exact ⟨τ, hτ, min δ₁ m_plus, lt_min hδ₁_pos hm_plus_pos, ε₀, hε₀, hgame⟩

end Papers.arxiv_2403_00358
