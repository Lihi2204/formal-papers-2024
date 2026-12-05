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

public import Papers.arxiv_2403_00358.AsymptoticsNoForce
public import Papers.arxiv_2403_00358.Defs
public import Papers.arxiv_2403_00358.PacmanEvolution
public import Papers.arxiv_2403_00358.PacmanGame
public import Papers.arxiv_2403_00358.SetAndGraphProps
public import Papers.arxiv_2403_00358.SquareBoxesGame
public import Papers.arxiv_2403_00358.TwoBallsAndCurvatureGraph
public import Papers.arxiv_2403_00358.TwoBallsGame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Papers.arxiv_2403_00358.GameInitialAndConvergence
import Papers.arxiv_2403_00358.TubeStrategy

/-!
# Joint Non-Vacuity and TikZ Figure Witnesses

Concrete intended-domain joint non-vacuity theorems and TikZ figure examples for Sections 3 and 4
of Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior of solutions to an obstacle
problem for the mean curvature flow equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `thm_conv_general_nonvacuous`: genuine non-convex `D0` and disconnected `OMinus` where
  `obstacleGraph OMinus D0` is connected and `thm_conv_general` applies (`fig:complex_obstacle`).
* `fig_complex_obstacle_gngn_disconnected`: bounded open connected `D0` containing disconnected
  `OMinus` such that `obstacleGraph OMinus D0` is disconnected (`fig:complex_obstacle_gngn`).
* `thm_stick_nonvacuous`: non-vacuous `d = 3` ball sticking witness for `thm_stick`.
* `prop_pacman_nonvacuous`: non-vacuous `ν = 1, R' = 1 / 2` witness for `prop_pacman` with
  explicitly nonempty `interior A`.
* `prop_twoBalls_nonvacuous`: non-vacuous `ν = 1, d_sep = 1 / 4, r = 1 / 4` witness satisfying
  `(A1)` and `(A2)` jointly for `prop_twoBalls` and `curvObstacleGraph_connected_of_condA2`.
* `prop_squareBoxes_nonvacuous`: non-vacuous witnesses for all three radius regimes of
  `prop_squareBoxes` at `ν = 1`.

## Source correspondence

* `0_main.tex`:
  - `494–501`, `546–549` (`\label{fig:complex_obstacle}`, `many_sikaku_1.tex`):
    `thm_conv_general_nonvacuous`.
  - `503–510`, `546–549` (`\label{fig:complex_obstacle_gngn}`, `complex_obstacle_base_gngn.tex`):
    `fig_complex_obstacle_gngn_disconnected`.
  - `769–786`: `thm_stick_nonvacuous`.
  - `1093–1134`: `prop_pacman_nonvacuous`.
  - `1136–1216`:
    `prop_twoBalls_nonvacuous`.
  - `1224–1305` (`\label{fig:shikaku_waku}`, `prop:squareBoxes`): `prop_squareBoxes_nonvacuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology

/-! ### File-Local Helpers -/

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma coord_abs_sub_le_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ ‖u - v‖ ∧ |u 1 - v 1| ≤ ‖u - v‖ :=
  ⟨by simpa using PiLp.norm_apply_le (u - v) 0, by simpa using PiLp.norm_apply_le (u - v) 1⟩

private lemma l1_le_sqrt_two_mul_norm (u : EuclideanSpace ℝ (Fin 2)) :
    |u 0| + |u 1| ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : (|u 0| + |u 1|) ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_fin2]
    nlinarith [sq_nonneg (|u 0| - |u 1|), sq_abs (u 0), sq_abs (u 1)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-! ### Section 3 Joint Non-Vacuity and TikZ Figure Witnesses -/

/-- Joint non-vacuity and `fig:complex_obstacle` (`many_sikaku_1.tex`) witness for
`thm_conv_general`: three open disks `B((-2, 0), 1/2)`, `B((0, 2), 1/2)`, `B((2, 0), 1/2)` inside
a non-convex bounded open V-corridor `D0` where `OMinus` is disconnected
(`¬ IsPreconnected OMinus`), `¬ (convexHull ℝ OMinus ⊆ D0)`, yet `obstacleGraph OMinus D0` is
connected and the full `thm_conv_general` sandwich holds. -/
theorem thm_conv_general_nonvacuous :
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball !₂[-2, 0] (1 / 2)
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball !₂[0, 2] (1 / 2)
    let B₃ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball !₂[2, 0] (1 / 2)
    let OMinus : Set (EuclideanSpace ℝ (Fin 2)) := B₁ ∪ B₂ ∪ B₃
    let C₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | |x 1 - x 0 - 2| < 1 / 2 ∧ -5 / 2 < x 0 ∧ x 0 < 1 / 2}
    let C₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | |x 1 + x 0 - 2| < 1 / 2 ∧ -1 / 2 < x 0 ∧ x 0 < 5 / 2}
    let D0 : Set (EuclideanSpace ℝ (Fin 2)) := OMinus ∪ C₁ ∪ C₂
    IsOpen D0 ∧ IsBounded D0 ∧ IsOpen OMinus ∧ OMinus.Nonempty ∧ OMinus ⊆ D0 ∧
      ¬ IsPreconnected OMinus ∧ ¬ (convexHull ℝ OMinus ⊆ D0) ∧
      (obstacleGraph OMinus D0).Connected ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 2)),
        IsOpenEvolution 0 D0 OMinus Set.univ D ∧
        IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E ∧
        (convexHull ℝ OMinus ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧
          limsupSets D ⊆ closure (convexHull ℝ OMinus)) ∧
        (convexHull ℝ OMinus ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧
          limsupSets E ⊆ closure (convexHull ℝ OMinus)) := by
  intro B₁ B₂ B₃ OMinus C₁ C₂ D0
  have hB₁_x0 : ∀ x ∈ B₁, x 0 < -3 / 2 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc := (coord_abs_sub_le_norm x !₂[-2, 0]).1
    simp only [Fin.isValue, Matrix.cons_val_zero, sub_neg_eq_add] at hc
    linarith [(abs_le.mp hc).2]
  have hB₂_x0 : ∀ x ∈ B₂, -1 / 2 < x 0 ∧ x 0 < 1 / 2 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc := (coord_abs_sub_le_norm x !₂[0, 2]).1
    simp only [Fin.isValue, Matrix.cons_val_zero, sub_zero] at hc
    exact ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩
  have hB₃_x0 : ∀ x ∈ B₃, 3 / 2 < x 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc := (coord_abs_sub_le_norm x !₂[2, 0]).1
    simp only [Fin.isValue, Matrix.cons_val_zero] at hc
    linarith [(abs_le.mp hc).1]
  have hOM_open : IsOpen OMinus :=
    (Metric.isOpen_ball.union Metric.isOpen_ball).union Metric.isOpen_ball
  have hC₁_open : IsOpen C₁ :=
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.sub
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const))
  have hC₂_open : IsOpen C₂ :=
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.add
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const))
  have hD0_open : IsOpen D0 := (hOM_open.union hC₁_open).union hC₂_open
  have hD0_bdd : IsBounded D0 := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 5)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have ball_sub_5 : ∀ c : EuclideanSpace ℝ (Fin 2), ‖c‖ ≤ 2 →
        ∀ y ∈ Metric.ball c (1 / 2), ‖y‖ < 5 := fun c hc y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - c) + c‖ := by abel_nf
        _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
        _ < 1 / 2 + 2 := by linarith
        _ < 5 := by norm_num
    have c_norm : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 4 →
        ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := fun a b hab ↦ by
      have hsq : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 ^ 2 := by
        rw [norm_sq_fin2]; simp; linarith
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp hsq
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact ball_sub_5 _ (c_norm (-2) 0 (by norm_num)) x hx
    · exact ball_sub_5 _ (c_norm 0 2 (by norm_num)) x hx
    · exact ball_sub_5 _ (c_norm 2 0 (by norm_num)) x hx
    · obtain ⟨h1, h2, h3⟩ := hx
      have hx1 : |x 1| < 3 := by rw [abs_lt] at h1 ⊢; constructor <;> linarith
      have hsq : ‖x‖ ^ 2 < 5 ^ 2 := by
        rw [norm_sq_fin2]; nlinarith [abs_lt.mp hx1, sq_abs (x 0), sq_abs (x 1)]
      exact (sq_lt_sq₀ (norm_nonneg x) (by norm_num)).mp hsq
    · obtain ⟨h1, h2, h3⟩ := hx
      have hx1 : |x 1| < 3 := by rw [abs_lt] at h1 ⊢; constructor <;> linarith
      have hsq : ‖x‖ ^ 2 < 5 ^ 2 := by
        rw [norm_sq_fin2]; nlinarith [abs_lt.mp hx1, sq_abs (x 0), sq_abs (x 1)]
      exact (sq_lt_sq₀ (norm_nonneg x) (by norm_num)).mp hsq
  have hOM_ne : OMinus.Nonempty := ⟨!₂[-2, 0], Or.inl (Or.inl (Metric.mem_ball_self (by norm_num)))⟩
  have hOM_sub : OMinus ⊆ D0 := fun _ h ↦ Or.inl (Or.inl h)
  have hnot_pre : ¬ IsPreconnected OMinus := fun hpre ↦ by
    let u : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < -1}
    let v : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 < x 0}
    have hu : IsOpen u := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
    have hv : IsOpen v := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have huv : OMinus ⊆ u ∪ v := fun x hx ↦ by
      rcases hx with (hx | hx) | hx
      · exact Or.inl (by change x 0 < -1; linarith [hB₁_x0 x hx])
      · exact Or.inr (by change -1 < x 0; linarith [(hB₂_x0 x hx).1])
      · exact Or.inr (by change -1 < x 0; linarith [hB₃_x0 x hx])
    obtain ⟨w, _, hwu, hwv⟩ := hpre u v hu hv huv
      ⟨!₂[-2, 0], Or.inl (Or.inl (Metric.mem_ball_self (by norm_num))), by norm_num [u]⟩
      ⟨!₂[2, 0], Or.inr (Metric.mem_ball_self (by norm_num)), by norm_num [v]⟩
    change w 0 < -1 at hwu; change -1 < w 0 at hwv
    exact absurd (lt_trans hwu hwv) (lt_irrefl _)
  have hnot_co : ¬ (convexHull ℝ OMinus ⊆ D0) := fun hsub ↦ by
    have h0_co : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ OMinus := by
      have h1 : (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ OMinus :=
        subset_convexHull ℝ OMinus (Or.inl (Or.inl (Metric.mem_ball_self (by norm_num))))
      have h3 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ OMinus :=
        subset_convexHull ℝ OMinus (Or.inr (Metric.mem_ball_self (by norm_num)))
      have hmid := (convex_convexHull ℝ OMinus) h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show (1 / 2 : ℝ) • (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) +
          (1 / 2 : ℝ) • (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) = 0 by
        ext i; fin_cases i <;> norm_num] at hmid
    have h0_mem := hsub h0_co
    have hnorm_eq : ∀ c : EuclideanSpace ℝ (Fin 2), ‖c‖ = 2 → (0 : EuclideanSpace ℝ (Fin 2)) ∉
        Metric.ball c (1 / 2) := fun c hc hmem ↦ by
      rw [Metric.mem_ball, dist_zero_left, hc] at hmem; norm_num at hmem
    have n1 : ‖(!₂[-2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      have hsq : ‖(!₂[-2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ^ 2 := by
        rw [norm_sq_fin2]; simp
      nlinarith [norm_nonneg (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2))]
    have n2 : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      have hsq : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ^ 2 := by
        rw [norm_sq_fin2]; simp
      nlinarith [norm_nonneg (!₂[0, 2] : EuclideanSpace ℝ (Fin 2))]
    have n3 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      have hsq : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ^ 2 := by
        rw [norm_sq_fin2]; simp
      nlinarith [norm_nonneg (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))]
    rcases h0_mem with (((h | h) | h) | h) | h
    · exact hnorm_eq _ n1 h
    · exact hnorm_eq _ n2 h
    · exact hnorm_eq _ n3 h
    · simp [C₁] at h; norm_num at h
    · simp [C₂] at h; norm_num at h
  let c₁ : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let c₃ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let O₁ : ObstacleComponent OMinus :=
    ⟨connectedComponentIn OMinus c₁, c₁, Or.inl (Or.inl (Metric.mem_ball_self (by norm_num))), rfl⟩
  let O₂ : ObstacleComponent OMinus :=
    ⟨connectedComponentIn OMinus c₂, c₂, Or.inl (Or.inr (Metric.mem_ball_self (by norm_num))), rfl⟩
  let O₃ : ObstacleComponent OMinus :=
    ⟨connectedComponentIn OMinus c₃, c₃, Or.inr (Metric.mem_ball_self (by norm_num)), rfl⟩
  have hO₁_ne_O₂ : O₁ ≠ O₂ := fun heq ↦ by
    have hc₂_mem : c₂ ∈ O₁.1 := by
      rw [heq]
      exact mem_connectedComponentIn (Or.inl (Or.inr (Metric.mem_ball_self (by norm_num))))
    have hsep : connectedComponentIn OMinus c₁ ∩ {x | -1 < x 0} = ∅ := by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro hy hy0
      have hcomp := isPreconnected_connectedComponentIn (F := OMinus) (x := c₁)
      obtain ⟨w, _, hw1, hw2⟩ := hcomp {z | z 0 < -1} {z | -1 < z 0}
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
        (fun z hz ↦ by
          rcases connectedComponentIn_subset OMinus c₁ hz with (hz | hz) | hz
          · exact Or.inl (by change z 0 < -1; linarith [hB₁_x0 z hz])
          · exact Or.inr (by change -1 < z 0; linarith [(hB₂_x0 z hz).1])
          · exact Or.inr (by change -1 < z 0; linarith [hB₃_x0 z hz]))
        ⟨c₁, mem_connectedComponentIn (Or.inl (Or.inl (Metric.mem_ball_self (by norm_num)))),
          by norm_num [c₁]⟩
        ⟨y, hy, hy0⟩
      change w 0 < -1 at hw1; change -1 < w 0 at hw2
      exact absurd (lt_trans hw1 hw2) (lt_irrefl _)
    have : c₂ ∈ connectedComponentIn OMinus c₁ ∩ {x | -1 < x 0} :=
      ⟨hc₂_mem, by norm_num [c₂]⟩
    rw [hsep] at this; exact this
  have hO₂_ne_O₃ : O₂ ≠ O₃ := fun heq ↦ by
    have hc₃_mem : c₃ ∈ O₂.1 := by
      rw [heq]; exact mem_connectedComponentIn (Or.inr (Metric.mem_ball_self (by norm_num)))
    have hsep : connectedComponentIn OMinus c₂ ∩ {x | 1 < x 0} = ∅ := by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro hy hy0
      have hcomp := isPreconnected_connectedComponentIn (F := OMinus) (x := c₂)
      obtain ⟨w, _, hw1, hw2⟩ := hcomp {z | z 0 < 1} {z | 1 < z 0}
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
        (fun z hz ↦ by
          rcases connectedComponentIn_subset OMinus c₂ hz with (hz | hz) | hz
          · exact Or.inl (by change z 0 < 1; linarith [hB₁_x0 z hz])
          · exact Or.inl (by change z 0 < 1; linarith [(hB₂_x0 z hz).2])
          · exact Or.inr (by change 1 < z 0; linarith [hB₃_x0 z hz]))
        ⟨c₂, mem_connectedComponentIn (Or.inl (Or.inr (Metric.mem_ball_self (by norm_num)))),
          by norm_num [c₂]⟩
        ⟨y, hy, hy0⟩
      change w 0 < 1 at hw1; change 1 < w 0 at hw2
      exact absurd (lt_trans hw1 hw2) (lt_irrefl _)
    have : c₃ ∈ connectedComponentIn OMinus c₂ ∩ {x | 1 < x 0} :=
      ⟨hc₃_mem, by norm_num [c₃]⟩
    rw [hsep] at this; exact this
  have hseg₁₂ : segment ℝ c₁ c₂ ⊆ D0 := fun z hz ↦ by
    rw [segment_eq_image] at hz; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    refine Or.inl (Or.inr ⟨?_, ?_, ?_⟩)
    · rw [abs_lt]; constructor <;>
        (simp only [c₁, c₂, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    · simp only [c₁, c₂, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]; linarith
    · simp only [c₁, c₂, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]; linarith
  have hseg₂₃ : segment ℝ c₂ c₃ ⊆ D0 := fun z hz ↦ by
    rw [segment_eq_image] at hz; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [abs_lt]; constructor <;>
        (simp only [c₂, c₃, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    · simp only [c₂, c₃, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]; linarith
    · simp only [c₂, c₃, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]; linarith
  have hG_conn : (obstacleGraph OMinus D0).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨O₂, fun P ↦ ?_⟩
    have hadj₂₁ : (obstacleGraph OMinus D0).Adj O₂ O₁ :=
      (obstacleGraph_adj_iff OMinus D0 O₂ O₁).mpr ⟨hO₁_ne_O₂.symm, c₂,
        mem_connectedComponentIn (Or.inl (Or.inr (Metric.mem_ball_self (by norm_num)))),
        c₁, mem_connectedComponentIn (Or.inl (Or.inl (Metric.mem_ball_self (by norm_num)))),
        (segment_symm ℝ c₁ c₂) ▸ hseg₁₂⟩
    have hadj₂₃ : (obstacleGraph OMinus D0).Adj O₂ O₃ :=
      (obstacleGraph_adj_iff OMinus D0 O₂ O₃).mpr ⟨hO₂_ne_O₃, c₂,
        mem_connectedComponentIn (Or.inl (Or.inr (Metric.mem_ball_self (by norm_num)))),
        c₃, mem_connectedComponentIn (Or.inr (Metric.mem_ball_self (by norm_num))), hseg₂₃⟩
    obtain ⟨w, hw, hw_eq⟩ := P.2
    have hcomp_eq : ∀ (c : EuclideanSpace ℝ (Fin 2)) (B : Set (EuclideanSpace ℝ (Fin 2))),
        IsPreconnected B → B ⊆ OMinus → c ∈ B →
        ∀ u ∈ B, connectedComponentIn OMinus u = connectedComponentIn OMinus c :=
      fun c B hB hBO hcB u huB ↦
        (connectedComponentIn_eq (hB.subset_connectedComponentIn hcB hBO huB)).symm
    rcases hw with (hw | hw) | hw
    · have hPO : P = O₁ := Subtype.ext (hw_eq.trans
        (hcomp_eq c₁ B₁ (convex_ball _ _).isPreconnected (fun _ h ↦ Or.inl (Or.inl h))
          (Metric.mem_ball_self (by norm_num)) w hw))
      exact hPO ▸ hadj₂₁.reachable
    · have hPO : P = O₂ := Subtype.ext (hw_eq.trans
        (hcomp_eq c₂ B₂ (convex_ball _ _).isPreconnected (fun _ h ↦ Or.inl (Or.inr h))
          (Metric.mem_ball_self (by norm_num)) w hw))
      exact hPO ▸ SimpleGraph.Reachable.refl _
    · have hPO : P = O₃ := Subtype.ext (hw_eq.trans
        (hcomp_eq c₃ B₃ (convex_ball _ _).isPreconnected (fun _ h ↦ Or.inr h)
          (Metric.mem_ball_self (by norm_num)) w hw))
      exact hPO ▸ hadj₂₃.reachable
  obtain ⟨⟨D, hD⟩, ⟨E, hE⟩⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 0
    hD0_open hD0_bdd hOM_open isOpen_univ hOM_sub (subset_univ _)
  rw [closure_univ] at hE
  exact ⟨hD0_open, hD0_bdd, hOM_open, hOM_ne, hOM_sub, hnot_pre, hnot_co, hG_conn,
    D, E, hD, hE, thm_conv_general hD0_open hD0_bdd hOM_open hOM_sub hG_conn hD hE⟩

/-- TikZ figure witness for `fig:complex_obstacle_gngn` (`complex_obstacle_base_gngn.tex`,
`0_main.tex:503-510, 546-549`): an open bounded **connected** U-shaped region `D0` containing two
disjoint open obstacle balls `OMinus = B((-2, 0), 1/2) ∪ B((2, 0), 1/2)` such that every line
segment joining the two balls exits `D0`, so `obstacleGraph OMinus D0` is disconnected. -/
theorem fig_complex_obstacle_gngn_disconnected :
    let B_L : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball !₂[-2, 0] (1 / 2)
    let B_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball !₂[2, 0] (1 / 2)
    let OMinus : Set (EuclideanSpace ℝ (Fin 2)) := B_L ∪ B_R
    let R₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | -3 < x 0 ∧ x 0 < -1 ∧ -1 < x 1 ∧ x 1 < 3}
    let R₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 1 < x 0 ∧ x 0 < 3 ∧ -1 < x 1 ∧ x 1 < 3}
    let R₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | -3 < x 0 ∧ x 0 < 3 ∧ 1 < x 1 ∧ x 1 < 3}
    let D0 : Set (EuclideanSpace ℝ (Fin 2)) := R₁ ∪ R₂ ∪ R₃
    IsOpen D0 ∧ IsBounded D0 ∧ IsConnected D0 ∧ IsOpen OMinus ∧ OMinus ⊆ D0 ∧
      ¬ (obstacleGraph OMinus D0).Connected := by
  intro B_L B_R OMinus R₁ R₂ R₃ D0
  have open_box : ∀ a₁ a₂ b₁ b₂ : ℝ,
      IsOpen {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < a₂ ∧ b₁ < x 1 ∧ x 1 < b₂} :=
    fun a₁ a₂ b₁ b₂ ↦
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const)))
  have convex_box : ∀ a₁ a₂ b₁ b₂ : ℝ,
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < a₂ ∧ b₁ < x 1 ∧ x 1 < b₂} :=
    fun a₁ a₂ b₁ b₂ x ⟨hx0, hx1, hx2, hx3⟩ y ⟨hy0, hy1, hy2, hy3⟩ a b ha hb hab ↦ by
      have conv_lt : ∀ p q c : ℝ, p < c → q < c → a * p + b * q < c := fun p q c hp hq ↦ by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · have h1 : a * p < a * c := mul_lt_mul_of_pos_left hp ha_pos
          have h2 : b * q ≤ b * c := mul_le_mul_of_nonneg_left hq.le hb
          have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
          linarith
      have conv_gt : ∀ p q c : ℝ, c < p → c < q → c < a * p + b * q := fun p q c hp hq ↦ by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · have h1 : a * c < a * p := mul_lt_mul_of_pos_left hp ha_pos
          have h2 : b * c ≤ b * q := mul_le_mul_of_nonneg_left hq.le hb
          have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
          linarith
      exact ⟨by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact conv_gt _ _ _ hx0 hy0,
        by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact conv_lt _ _ _ hx1 hy1,
        by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact conv_gt _ _ _ hx2 hy2,
        by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact conv_lt _ _ _ hx3 hy3⟩
  have hD0_open : IsOpen D0 :=
    ((open_box _ _ _ _).union (open_box _ _ _ _)).union (open_box _ _ _ _)
  have hD0_bdd : IsBounded D0 := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 5)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have box_bd : ∀ {y : EuclideanSpace ℝ (Fin 2)},
        -3 < y 0 ∧ y 0 < 3 ∧ -1 < y 1 ∧ y 1 < 3 → ‖y‖ < 5 := fun {y} ⟨h0, h1, h2, h3⟩ ↦ by
      have hsq : ‖y‖ ^ 2 < 5 ^ 2 := by
        rw [norm_sq_fin2]; nlinarith
      exact (sq_lt_sq₀ (norm_nonneg y) (by norm_num)).mp hsq
    rcases hx with (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) | ⟨h0, h1, h2, h3⟩
    · exact box_bd ⟨h0, by linarith, h2, h3⟩
    · exact box_bd ⟨by linarith, h1, h2, h3⟩
    · exact box_bd ⟨h0, h1, by linarith, h3⟩
  have hD0_conn : IsConnected D0 := by
    have h13 : IsPreconnected (R₁ ∪ R₃) := (convex_box _ _ _ _).isPreconnected.union
      (!₂[-2, 2] : EuclideanSpace ℝ (Fin 2)) (by norm_num [R₁]) (by norm_num [R₃])
      (convex_box _ _ _ _).isPreconnected
    have h132 : IsPreconnected ((R₁ ∪ R₃) ∪ R₂) := h13.union (!₂[2, 2] : EuclideanSpace ℝ (Fin 2))
      (Or.inr (by norm_num [R₃])) (by norm_num [R₂]) (convex_box _ _ _ _).isPreconnected
    have hD0_eq : D0 = (R₁ ∪ R₃) ∪ R₂ := by ext z; simp only [D0, mem_union]; tauto
    exact ⟨⟨!₂[-2, 2], Or.inl (Or.inl (by norm_num [R₁]))⟩, hD0_eq ▸ h132⟩
  have hOM_open : IsOpen OMinus := Metric.isOpen_ball.union Metric.isOpen_ball
  have hBL_bd : ∀ x ∈ B_L, -5 / 2 < x 0 ∧ x 0 < -3 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 :=
    fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 := (coord_abs_sub_le_norm x !₂[-2, 0]).1
    have h1 := (coord_abs_sub_le_norm x !₂[-2, 0]).2
    simp only [Fin.isValue, Matrix.cons_val_zero, sub_neg_eq_add,
      Matrix.cons_val_one, sub_zero] at h0 h1
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2],
      by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hBR_bd : ∀ x ∈ B_R, 3 / 2 < x 0 ∧ x 0 < 5 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 :=
    fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 := (coord_abs_sub_le_norm x !₂[2, 0]).1
    have h1 := (coord_abs_sub_le_norm x !₂[2, 0]).2
    simp only [Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero] at h0 h1
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2],
      by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hOM_sub : OMinus ⊆ D0 := fun x hx ↦ by
    rcases hx with hx | hx
    · obtain ⟨h0, h1, h2, h3⟩ := hBL_bd x hx
      exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · obtain ⟨h0, h1, h2, h3⟩ := hBR_bd x hx
      exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
  refine ⟨hD0_open, hD0_bdd, hD0_conn, hOM_open, hOM_sub, fun hconn ↦ ?_⟩
  let O_L : ObstacleComponent OMinus :=
    ⟨connectedComponentIn OMinus !₂[-2, 0], !₂[-2, 0],
      Or.inl (Metric.mem_ball_self (by norm_num)), rfl⟩
  let O_R : ObstacleComponent OMinus :=
    ⟨connectedComponentIn OMinus !₂[2, 0], !₂[2, 0],
      Or.inr (Metric.mem_ball_self (by norm_num)), rfl⟩
  have hOL_sub : O_L.1 ⊆ B_L := fun y hy ↦ by
    rcases connectedComponentIn_subset OMinus !₂[-2, 0] hy with hyL | hyR
    · exact hyL
    · have hcomp := isPreconnected_connectedComponentIn (F := OMinus) (x := !₂[-2, 0])
      obtain ⟨w, _, hw1, hw2⟩ := hcomp {z | z 0 < 0} {z | 0 < z 0}
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
        (fun z hz ↦ by
          rcases connectedComponentIn_subset OMinus !₂[-2, 0] hz with hz | hz
          · exact Or.inl (by change z 0 < 0; linarith [(hBL_bd z hz).2.1])
          · exact Or.inr (by change 0 < z 0; linarith [(hBR_bd z hz).1]))
        ⟨!₂[-2, 0], mem_connectedComponentIn (Or.inl (Metric.mem_ball_self (by norm_num))),
          by norm_num⟩
        ⟨y, hy, by change 0 < y 0; linarith [(hBR_bd y hyR).1]⟩
      change w 0 < 0 at hw1; change 0 < w 0 at hw2
      exact absurd (lt_trans hw1 hw2) (lt_irrefl _)
  have hno_adj : ∀ P : ObstacleComponent OMinus, ¬ (obstacleGraph OMinus D0).Adj O_L P := by
    intro P hadj
    obtain ⟨hne, x, hx, y, hy, hseg⟩ := (obstacleGraph_adj_iff OMinus D0 O_L P).mp hadj
    have hxL : x ∈ B_L := hOL_sub hx
    have hyR : y ∈ B_R := by
      rcases P.2 with ⟨w, _, hw_eq⟩
      have hyOM : y ∈ OMinus := by
        rw [hw_eq] at hy; exact connectedComponentIn_subset OMinus w hy
      rcases hyOM with hyL | hyR
      · have : O_L = P := Subtype.ext <| by
          have hc1 : connectedComponentIn OMinus x = O_L.1 :=
            (connectedComponentIn_eq hx).symm
          have hc2 : connectedComponentIn OMinus y = P.1 := by
            rw [hw_eq]; exact (connectedComponentIn_eq (hw_eq ▸ hy)).symm
          rw [← hc1, ← hc2]
          exact ((convex_ball !₂[-2, 0] (1 / 2)).isPreconnected.subset_connectedComponentIn
            hxL (fun _ h ↦ Or.inl h) |> fun hsub ↦
            connectedComponentIn_eq (hsub hyL))
        exact absurd this hne
      · exact hyR
    obtain ⟨hx0a, hx0b, _, hx1b⟩ := hBL_bd x hxL
    obtain ⟨hy0a, _, _, hy1b⟩ := hBR_bd y hyR
    set t : ℝ := (-x 0) / (y 0 - x 0)
    have hden : 0 < y 0 - x 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let p : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • y
    have hp_seg : p ∈ segment ℝ x y := by
      rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hp0 : p 0 = 0 := by
      simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hden.ne']; ring
    have hp1 : p 1 < 1 / 2 := by
      simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases ht0.eq_or_lt with h0 | ht_pos
      · rw [← h0]; linarith
      · nlinarith [mul_pos ht_pos (sub_pos.mpr hy1b),
          mul_nonneg (by linarith : 0 ≤ 1 - t) (sub_pos.mpr hx1b).le]
    rcases hseg hp_seg with (⟨_, h, _, _⟩ | ⟨h, _, _, _⟩) | ⟨_, _, h, _⟩
    · linarith
    · linarith
    · linarith
  obtain ⟨w⟩ := hconn.preconnected O_L O_R
  have walk_cases : ∀ {u v : ObstacleComponent OMinus},
      (obstacleGraph OMinus D0).Walk u v → u = v ∨ ∃ P, (obstacleGraph OMinus D0).Adj u P :=
    fun w ↦ match w with
    | .nil => Or.inl rfl
    | .cons hadj _ => Or.inr ⟨_, hadj⟩
  rcases walk_cases w with heq | ⟨P, hadj⟩
  · have hmem : !₂[2, 0] ∈ O_L.1 := by
      rw [heq]; exact mem_connectedComponentIn (Or.inr (Metric.mem_ball_self (by norm_num)))
    have hlt := (hBL_bd _ (hOL_sub hmem)).2.1
    simp only [Fin.isValue, Matrix.cons_val_zero] at hlt
    linarith
  · exact hno_adj P hadj

/-- Joint non-vacuity witness for `thm_stick` in dimension `d = 3` (`OMinus = ball 0 1`,
`D0 = ball 0 2`): proves `SatisfiesInballCondition OMinus` explicitly with `r = 2, z = 0` and
obtains `τ > 0` with `D t = OMinus` and `E t = closure OMinus` for all `t ≥ τ`. -/
theorem thm_stick_nonvacuous :
    let OMinus : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let D0 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
    SatisfiesInballCondition OMinus ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 3)),
        IsOpenEvolution 0 D0 OMinus Set.univ D ∧
        IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E ∧
        (liminfSets D = OMinus ∧ limsupSets D = OMinus) ∧
        (liminfSets E = closure OMinus ∧ limsupSets E = closure OMinus) ∧
        ∃ τ > 0, ∀ t ≥ τ, D t = OMinus ∧ E t = closure OMinus := by
  intro OMinus D0
  have hInball : SatisfiesInballCondition OMinus := by
    rw [satisfiesInballCondition_iff]
    refine ⟨2, by norm_num, fun w hw ↦ ?_⟩
    have hw_cl : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall hw.1
    have hw_not : w ∉ OMinus :=
      fun hmem ↦ hw.2 (interior_maximal Subset.rfl Metric.isOpen_ball hmem)
    have hw_norm : ‖w‖ = 1 := by
      have hle : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_cl
      have hge : 1 ≤ ‖w‖ := by simpa [OMinus, Metric.mem_ball, dist_zero_right, not_lt] using hw_not
      linarith
    refine ⟨0, by simp [Metric.mem_ball, dist_eq_norm, hw_norm], ?_⟩
    simp [OMinus, hw_norm]
  have hOM_sub : OMinus ⊆ D0 := Metric.ball_subset_ball (by norm_num)
  obtain ⟨⟨D, hD⟩, ⟨E, hE⟩⟩ := exists_open_and_closed_evolution (d := 3) (by decide) 0
    (D0 := D0) (OMinus := OMinus) (OPlus := Set.univ)
    Metric.isOpen_ball Metric.isBounded_ball Metric.isOpen_ball isOpen_univ
    hOM_sub (subset_univ _)
  rw [closure_univ] at hE
  exact ⟨hInball, D, E, hD, hE, thm_stick (by decide) Metric.isOpen_ball Metric.isBounded_ball
    Metric.isOpen_ball hOM_sub hInball hD hE⟩

/-! ### Section 4 Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `prop_pacman` (`ν = 1, R' = 1 / 2, D0 = Metric.ball 0 (3 / 4)`):
verifies all hypotheses, exhibits `(0 : ℝ²) ∈ interior (nuHull 1 (pacmanObstacle (1 / 2)))`, and
applies `prop_pacman`. -/
theorem prop_pacman_nonvacuous :
    let D0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (3 / 4)
    let A : Set (EuclideanSpace ℝ (Fin 2)) := nuHull 1 (pacmanObstacle (1 / 2))
    CondA1 1 D0 ∧ pacmanObstacle (1 / 2) ⊆ D0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 2)),
        IsOpenEvolution 1 D0 (pacmanObstacle (1 / 2)) Set.univ D ∧
        IsClosedEvolution 1 (closure D0) (closure (pacmanObstacle (1 / 2))) Set.univ E ∧
        (interior A ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ A) ∧
        (interior A ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ A) := by
  intro D0 A
  have hA1 : CondA1 1 D0 := (condA1_iff 1 D0).mpr ⟨0, 3 / 4, by norm_num, Subset.rfl⟩
  have hSub : pacmanObstacle (1 / 2) ⊆ D0 := fun x hx ↦ by
    rw [pacmanObstacle_def] at hx
    exact Metric.ball_subset_ball (by norm_num) hx.1
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A := by
    have heq := pacman_interior_nuHull_eq (ν := 1) (R' := 1 / 2) one_pos (by norm_num) (by norm_num)
    dsimp only at heq
    rw [heq]
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_left]
    set y_pac : ℝ := (1 / 2 : ℝ) / Real.sqrt 2 - Real.sqrt (((1 : ℝ)⁻¹) ^ 2 - (1 / 2 : ℝ) ^ 2 / 2)
    have hnorm : ‖(!₂[0, y_pac] : EuclideanSpace ℝ (Fin 2))‖ = |y_pac| := by
      have hsq : ‖(!₂[0, y_pac] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |y_pac| ^ 2 := by
        rw [norm_sq_fin2, sq_abs]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm, inv_one]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have h1 : 0 < (1 / 2 : ℝ) / Real.sqrt 2 := div_pos (by norm_num) hsqrt2_pos
    have h2 : (1 / 2 : ℝ) / Real.sqrt 2 < 1 := by
      rw [div_lt_one hsqrt2_pos]; nlinarith [Real.sq_sqrt zero_le_two]
    have h3 : 0 < Real.sqrt (((1 : ℝ)⁻¹) ^ 2 - (1 / 2 : ℝ) ^ 2 / 2) :=
      Real.sqrt_pos.mpr (by norm_num)
    have h4 : Real.sqrt (((1 : ℝ)⁻¹) ^ 2 - (1 / 2 : ℝ) ^ 2 / 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [y_pac]
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨⟨D, hD⟩, ⟨E, hE⟩⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 1
    (D0 := D0) (OMinus := pacmanObstacle (1 / 2)) (OPlus := Set.univ)
    Metric.isOpen_ball Metric.isBounded_ball (isOpen_pacmanObstacle (1 / 2)) isOpen_univ hSub
    (subset_univ _)
  rw [closure_univ] at hE
  exact ⟨hA1, hSub, h0_int, D, E, hD, hE, prop_pacman one_pos (by norm_num) (by norm_num)
    Metric.isOpen_ball hSub hA1 hD hE⟩

/-- Joint non-vacuity witness for `prop_twoBalls` and `curvObstacleGraph_connected_of_condA2`
(`ν = 1, d_sep = 1 / 4, r = 1 / 4, D0 = Metric.ball 0 (3 / 4)`): verifies `(A1)`, `(A2)` via the
horizontal segment `γ t = !₂[-1 / 4 + t / 2, 0]`, exhibits `0 ∈ interior A`, and invokes both
theorems. -/
theorem prop_twoBalls_nonvacuous :
    let D0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (3 / 4)
    let OMinus : Set (EuclideanSpace ℝ (Fin 2)) := twoBallsObstacle (1 / 4) (1 / 4)
    let A : Set (EuclideanSpace ℝ (Fin 2)) := nuHull 1 OMinus
    CondA1 1 D0 ∧ CondA2 1 (1 / 4) (1 / 4) D0 ∧ OMinus ⊆ D0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A ∧
      (curvObstacleGraph 1 OMinus D0).Connected ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 2)),
        IsOpenEvolution 1 D0 OMinus Set.univ D ∧
        IsClosedEvolution 1 (closure D0) (closure OMinus) Set.univ E ∧
        (interior A ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ A) ∧
        (interior A ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ A) := by
  intro D0 OMinus A
  have hA1 : CondA1 1 D0 := (condA1_iff 1 D0).mpr ⟨0, 3 / 4, by norm_num, Subset.rfl⟩
  have hSub : OMinus ⊆ D0 := fun x hx ↦ by
    dsimp only [OMinus] at hx; rw [twoBallsObstacle_def] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have ball_bd : ∀ c : EuclideanSpace ℝ (Fin 2), ‖c‖ = 1 / 4 →
        x ∈ Metric.ball c (1 / 4) → ‖x‖ < 3 / 4 := fun c hc hxc ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hxc
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 4 := by linarith
        _ < 3 / 4 := by norm_num
    have hnorm_x0 : ∀ a : ℝ, ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := fun a ↦ by
      have hsq : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |a| ^ 2 := by
        rw [norm_sq_fin2, sq_abs]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rcases hx with hx | hx
    · exact ball_bd !₂[-(1 / 4 : ℝ), 0] (by rw [hnorm_x0]; norm_num) hx
    · exact ball_bd !₂[1 / 4, 0] (by rw [hnorm_x0]; norm_num) hx
  have hA2 : CondA2 1 (1 / 4) (1 / 4) D0 := by
    rw [condA2_iff]
    refine ⟨-1 / 4, 1 / 4, fun _ ↦ 0, by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [mem_curveClassL_iff]
      let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-1 / 4 + t / 2) • e₀
      have hγ_eq : ∀ t, γ t = !₂[-1 / 4 + t / 2, 0] := fun t ↦ by
        ext i; fin_cases i <;> simp [γ, e₀]
      have hd : ∀ t : ℝ, HasDerivAt γ ((1 / 2 : ℝ) • e₀) t := fun t ↦ by
        have h1 := ((hasDerivAt_const t (-1 / 4 : ℝ)).add
          ((hasDerivAt_id t).div_const 2)).smul_const e₀
        simpa using h1
      have hγ : HasBoundedCurvatureCurve 1 γ := by
        refine (hasBoundedCurvatureCurve_def 1 γ).mpr
          ⟨((contDiff_const.add (contDiff_id.div_const 2)).smul contDiff_const).contDiffOn,
            fun t ht ↦ ?_, fun t _ ↦ ?_⟩
        · rw [(hd t).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)]
          intro h0; have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
          norm_num [e₀] at this
        · have hfn : (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) =
              fun _ ↦ ‖(1 / 2 : ℝ) • e₀‖⁻¹ • ((1 / 2 : ℝ) • e₀) :=
            funext fun s ↦ by rw [(hd s).deriv]
          rw [hfn, deriv_const]; simp
      refine ⟨γ, hγ, ?_⟩
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨hw0a, hw0b, hw1⟩
        refine ⟨2 * (w 0 + 1 / 4), ⟨by linarith, by linarith⟩, ?_⟩
        rw [hγ_eq]; ext i; fin_cases i <;> simp [hw1]; ring
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rw [hγ_eq]; simp; constructor <;> linarith
    · rw [Metric.mem_ball]
      exact lt_of_eq_of_lt (dist_eq_zero.mpr (by ext i; fin_cases i <;> norm_num)) (by norm_num)
    · rw [Metric.mem_ball]
      exact lt_of_eq_of_lt (dist_eq_zero.mpr (by ext i; fin_cases i <;> norm_num)) (by norm_num)
    · intro w ⟨hw0a, hw0b, hw1⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖w‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [norm_sq_fin2, hw1, zero_pow two_ne_zero, add_zero]
        nlinarith
      exact (sq_lt_sq₀ (norm_nonneg w) (by norm_num)).mp hsq
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A := by
    refine mem_interior.mpr ⟨Metric.ball 0 (1 / 4), fun x hx ↦ mem_nuHull_iff.mpr fun z hz ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    have hx_norm : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hpL : !₂[-1 / 4, 0] + x ∈ OMinus := by
      dsimp only [OMinus]; rw [twoBallsObstacle_def]; refine Or.inl ?_
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_eq_of_lt (congrArg norm (?_ : _ = x)) hx_norm
      ext i; fin_cases i <;> simp; norm_num
    have hpR : !₂[1 / 4, 0] + x ∈ OMinus := by
      dsimp only [OMinus]; rw [twoBallsObstacle_def]; refine Or.inr ?_
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_eq_of_lt (congrArg norm (?_ : _ = x)) hx_norm
      ext i; fin_cases i <;> simp
    have hmid := (convex_closedBall z 1⁻¹) (hz hpL) (hz hpR)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 / 2 : ℝ) • (!₂[-1 / 4, 0] + x) + (1 / 2 : ℝ) • (!₂[1 / 4, 0] + x) = x by
      ext i; fin_cases i <;> simp <;> ring] at hmid
  obtain ⟨⟨D, hD⟩, ⟨E, hE⟩⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 1
    (D0 := D0) (OMinus := OMinus) (OPlus := Set.univ)
    Metric.isOpen_ball Metric.isBounded_ball (isOpen_twoBallsObstacle (1 / 4) (1 / 4))
    isOpen_univ hSub (subset_univ _)
  rw [closure_univ] at hE
  exact ⟨hA1, hA2, hSub, h0_int, curvObstacleGraph_connected_of_condA2 (by norm_num) hA2,
    D, E, hD, hE, prop_twoBalls one_pos (by norm_num) (by norm_num) Metric.isOpen_ball hSub
      hA1 hA2 hD hE⟩

/-- Joint non-vacuity witness for `prop_squareBoxes` at `ν = 1` across all three radius regimes:
(1) `R = √2` with `D0 = Metric.ball 0 1` (`0 ∈ A`),
(2) `R = 1 < √2` with `D0 = squareDiamond 1` (`A = ∅`), and
(3) `R = 2 > √2` with `D0 = squareDiamond 2` (`zHat = 0`, `δ = √2 - 1 > 0`, `0 ∈ A`). -/
theorem prop_squareBoxes_nonvacuous :
    let R₁ : ℝ := Real.sqrt 2
    let D0₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let A₁ := squareBoxesAsymptotic 1 (squareDiamond R₁)
    (D0₁ ⊆ squareDiamond R₁ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ A₁ ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 2)),
        IsOpenEvolution 1 D0₁ ∅ (squareDiamond R₁) D ∧
        IsClosedEvolution 1 (closure D0₁) ∅ (closure (squareDiamond R₁)) E ∧
        (A₁ ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ closure A₁) ∧
        (A₁ ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ closure A₁)) ∧
    (1 < Real.sqrt 2 * (1 : ℝ)⁻¹ ∧
      squareBoxesAsymptotic 1 (squareDiamond 1) = ∅ ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 2)),
        IsOpenEvolution 1 (squareDiamond 1) ∅ (squareDiamond 1) D ∧
        IsClosedEvolution 1 (closure (squareDiamond 1)) ∅ (closure (squareDiamond 1)) E ∧
        (∅ ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ closure (∅ : Set _)) ∧
        (∅ ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ closure (∅ : Set _))) ∧
    (Real.sqrt 2 * (1 : ℝ)⁻¹ < 2 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ squareBoxesAsymptotic 1 (squareDiamond 2) ∧
      ∃ D E : ℝ → Set (EuclideanSpace ℝ (Fin 2)),
        IsOpenEvolution 1 (squareDiamond 2) ∅ (squareDiamond 2) D ∧
        IsClosedEvolution 1 (closure (squareDiamond 2)) ∅ (closure (squareDiamond 2)) E ∧
        (squareBoxesAsymptotic 1 (squareDiamond 2) ⊆ liminfSets D ∧
          liminfSets D ⊆ limsupSets D ∧
          limsupSets D ⊆ closure (squareBoxesAsymptotic 1 (squareDiamond 2))) ∧
        (squareBoxesAsymptotic 1 (squareDiamond 2) ⊆ liminfSets E ∧
          liminfSets E ⊆ limsupSets E ∧
          limsupSets E ⊆ closure (squareBoxesAsymptotic 1 (squareDiamond 2)))) := by
  intro R₁ D0₁ A₁
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    conv_rhs => rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hD0₁_sub : D0₁ ⊆ squareDiamond R₁ := fun x hx ↦ by
    rw [mem_squareDiamond_iff]
    have hx1 : ‖x‖ < 1 := by simpa [D0₁, Metric.mem_ball, dist_zero_right] using hx
    have hmul : Real.sqrt 2 * ‖x‖ < Real.sqrt 2 :=
      (mul_lt_mul_of_pos_left hx1 (Real.sqrt_pos.mpr zero_lt_two)).trans_eq (mul_one _)
    exact (l1_le_sqrt_two_mul_norm x).trans_lt hmul
  have hball_sub₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)⁻¹ ⊆ D0₁ := by
    simp [D0₁, inv_one]
  have hA₁_eq : A₁ = Metric.ball 0 (1 : ℝ)⁻¹ :=
    squareBoxesAsymptotic_eq_ball_of_eq one_pos (by simp [R₁])
  have h0_A₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A₁ := by
    rw [hA₁_eq]; exact Metric.mem_ball_self (by norm_num)
  obtain ⟨⟨D₁, hD₁⟩, ⟨E₁, hE₁⟩⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 1
    Metric.isOpen_ball Metric.isBounded_ball isOpen_empty (isOpen_squareDiamond R₁)
    (empty_subset _) hD0₁_sub
  rw [closure_empty] at hE₁
  have hprop₁ := prop_squareBoxes one_pos (Real.sqrt_pos.mpr zero_lt_two)
    Metric.isOpen_ball hD0₁_sub hD₁ hE₁ (Or.inl ⟨by rw [inv_one, mul_one], hball_sub₁⟩)
  have hA₂_eq : squareBoxesAsymptotic 1 (squareDiamond 1) = ∅ :=
    squareBoxesAsymptotic_eq_empty_of_lt one_pos (by simpa [inv_one] using hsqrt2_gt1)
  obtain ⟨⟨D₂, hD₂⟩, ⟨E₂, hE₂⟩⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 1
    (isOpen_squareDiamond 1) (isBounded_squareDiamond 1) isOpen_empty (isOpen_squareDiamond 1)
    (empty_subset _) Subset.rfl
  rw [closure_empty] at hE₂
  have hprop₂ := prop_squareBoxes one_pos one_pos (isOpen_squareDiamond 1) Subset.rfl hD₂ hE₂
    (Or.inr (Or.inl (by simpa [inv_one] using hsqrt2_gt1)))
  rw [hA₂_eq] at hprop₂
  have hball₂_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ)⁻¹ + (Real.sqrt 2 - 1)) ⊆
      squareDiamond 2 := fun x hx ↦ by
    rw [mem_squareDiamond_iff]
    have hx_norm : ‖x‖ < Real.sqrt 2 := by
      simpa [Metric.mem_ball, dist_zero_right, inv_one] using hx
    have hmul : Real.sqrt 2 * ‖x‖ < Real.sqrt 2 * Real.sqrt 2 :=
      mul_lt_mul_of_pos_left hx_norm (Real.sqrt_pos.mpr zero_lt_two)
    rw [Real.mul_self_sqrt zero_le_two] at hmul
    exact (l1_le_sqrt_two_mul_norm x).trans_lt hmul
  have h0_A₃ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ squareBoxesAsymptotic 1 (squareDiamond 2) :=
    mem_squareBoxesAsymptotic_iff.mpr ⟨0, Metric.mem_ball_self (by norm_num),
      fun x hx ↦ hball₂_sub (Metric.ball_subset_ball (by linarith) hx)⟩
  obtain ⟨⟨D₃, hD₃⟩, ⟨E₃, hE₃⟩⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 1
    (isOpen_squareDiamond 2) (isBounded_squareDiamond 2) isOpen_empty (isOpen_squareDiamond 2)
    (empty_subset _) Subset.rfl
  rw [closure_empty] at hE₃
  have hprop₃ := prop_squareBoxes one_pos (by norm_num) (isOpen_squareDiamond 2) Subset.rfl hD₃ hE₃
    (Or.inr (Or.inr ⟨by simp [inv_one], 0, Real.sqrt 2 - 1,
      sub_pos.mpr hsqrt2_gt1, hball₂_sub⟩))
  exact ⟨⟨hD0₁_sub, h0_A₁, D₁, E₁, hD₁, hE₁, hprop₁⟩,
    ⟨by simpa [inv_one] using hsqrt2_gt1, hA₂_eq, D₂, E₂, hD₂, hE₂, hprop₂⟩,
    ⟨by simp [inv_one], h0_A₃, D₃, E₃, hD₃, hE₃, hprop₃⟩⟩

end Papers.arxiv_2403_00358
