module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Danny Krizanc, Evangelos
   Kranakis, Oscar Morales-Ponce, "Optimal Delivery with a Faulty Drone", arXiv:2404.17711,
   https://arxiv.org/abs/2404.17711. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17711.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate Algorithms `𝒜₀`, `𝒜₁`, `𝒜_d` and Hybrid Algorithm 1

Explicit unit-speed online algorithm constructions and exact delivery-time characterizations
for the three candidate algorithms `𝒜₀` (*Go to Last Point of Contact*), `𝒜₁` (*Go to
Destination*), and `𝒜_d` (*Meet in the Middle*), together with Algorithm 1
from *Optimal Delivery with a Faulty Drone* (`arXiv:2404.17711`).

## Main definitions

* `Papers.arxiv_2404_17711.algA0`: candidate algorithm `𝒜₀` (`P → S → T`).
* `Papers.arxiv_2404_17711.algA1`: candidate algorithm `𝒜₁` (`P → T → S`).
* `Papers.arxiv_2404_17711.algAd`: candidate algorithm `𝒜_d` (`P → (d, 0) → S`) for `0 < x`.
* `Papers.arxiv_2404_17711.algHybrid`: hybrid Algorithm 1.

## Main results

* `deliveryTime_algA0_eq`, `deliveryTime_algA0_nonneg_axis`: exact delivery time of `𝒜₀`.
* `deliveryTime_algA1_eq`, `deliveryTime_algA1_eq_outside`, `deliveryTime_algA1_nonpos_axis`:
  exact delivery time of `𝒜₁`.
* `deliveryTime_algAd_eq`: exact delivery time of `𝒜_d` for all `0 < x`.
* `isDirectSegmentAlg_algHybrid`, `bddAbove_crAt_algHybrid`: structural and boundedness
  properties of Algorithm 1.
-/

public section

namespace Papers.arxiv_2404_17711

/-! ### Candidate Algorithm `𝒜₀` (Go to Last Point of Contact) -/

/-- Candidate Algorithm `𝒜₀` (*Go to Last Point of Contact*): move directly from `(x, y)` to
`S = (0, 0)`, then directly to `T = (1, 0)`. -/
noncomputable def algA0 (x y : ℝ) : OnlineAlgorithm x y where
  traj := concatTraj (dist (point x y) starterStart)
    (moveSeg (point x y) starterStart) (moveSeg starterStart destination)
  lipschitz := lipschitzWith_concatTraj
    (lipschitzWith_moveSeg (point x y) starterStart)
    (lipschitzWith_moveSeg starterStart destination)
    (by rw [moveSeg_dist, moveSeg_zero])
  start_eq := by rw [concatTraj_of_le dist_nonneg, moveSeg_zero]
  meets := fun t ht ↦ by
    let L₀ := dist (point x y) starterStart
    refine ⟨L₀ + t, by linarith [dist_nonneg (x := point x y) (y := starterStart), ht.1], ?_⟩
    rw [concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by linarith [ht.1]),
      add_sub_cancel_left]
    rw [starterStart_eq_point, destination_eq_point,
      moveSeg_axis ht.1 (by norm_num; exact ht.2)]
    simp only [zero_le_one, ↓reduceIte, zero_add, starterPos_eq_point]
    rw [min_eq_right (by linarith [dist_nonneg (x := point x y) (y := starterStart)])]

private theorem algA0_traj (x y : ℝ) :
    (algA0 x y).traj = concatTraj (dist (point x y) starterStart)
      (moveSeg (point x y) starterStart) (moveSeg starterStart destination) := rfl

/-- `𝒜₀` is a direct-to-segment algorithm with first contact point `S = (0, 0)`. -/
theorem isDirectSegmentAlg_algA0 (x y : ℝ) : IsDirectSegmentAlg (algA0 x y) := by
  rw [isDirectSegmentAlg_iff]
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [algA0_traj, ← starterStart_eq_point]
    exact concatTraj_of_le (by rw [starterStart_eq_point]; exact hτ.2)
  · rw [algA0_traj,
      concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero])
        (by rw [starterStart_eq_point]; exact hτ)]
    exact mem_segmentST_of_mem_segment (moveSeg_mem_segment starterStart destination _)

/-- Upper bound on the delivery time of `𝒜₀` for all `(x, y)` and `t ∈ [0, 1]`. -/
theorem deliveryTime_algA0_le (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA0 x y) t ≤ 1 + Real.sqrt (x ^ 2 + y ^ 2) := by
  let L₀ := dist (point x y) starterStart
  have hL₀ : L₀ = Real.sqrt (x ^ 2 + y ^ 2) := dist_point_starterStart x y
  have hmt : meetTime (algA0 x y) t ≤ L₀ + t := by
    apply meetTime_le (algA0 x y)
      (by linarith [dist_nonneg (x := point x y) (y := starterStart), ht.1])
    rw [algA0_traj, concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by linarith [ht.1]),
      add_sub_cancel_left, starterStart_eq_point, destination_eq_point,
      moveSeg_axis ht.1 (by norm_num; exact ht.2)]
    simp only [zero_le_one, ↓reduceIte, zero_add, starterPos_eq_point]
    rw [min_eq_right (by linarith [dist_nonneg (x := point x y) (y := starterStart)])]
  rw [deliveryTime_eq_max]
  exact max_le (by linarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2)]) (by linarith [hL₀])

/-- Exact delivery time of `𝒜₀` whenever `y ≠ 0 ∨ x ≤ 0`. -/
theorem deliveryTime_algA0_eq {x y t : ℝ} (hxy : y ≠ 0 ∨ x ≤ 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA0 x y) t = 1 + Real.sqrt (x ^ 2 + y ^ 2) := by
  apply le_antisymm (deliveryTime_algA0_le x y ht)
  let L₀ := dist (point x y) starterStart
  have hL₀ : L₀ = Real.sqrt (x ^ 2 + y ^ 2) := dist_point_starterStart x y
  rw [deliveryTime_eq_max, ← hL₀]
  by_cases hP0 : L₀ = 0
  · rw [hP0, add_zero]
    exact le_max_left _ _
  · have hL₀pos : 0 < L₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hP0)
    have hmt : L₀ + t ≤ meetTime (algA0 x y) t := by
      apply le_meetTime (algA0 x y) ht
      intro τ hτ hmeet
      by_cases hlt : τ < L₀
      · exfalso
        have htraj : (algA0 x y).traj τ = moveSeg (point x y) starterStart τ := by
          rw [algA0_traj]
          exact concatTraj_of_le hlt.le
        rw [htraj, starterStart_eq_point] at hmeet
        have hlt' : τ < dist (point x y) (point 0 0) := by
          rwa [← starterStart_eq_point]
        rcases hxy with hy | hx
        · have hne := moveSeg_snd_ne_zero hy hlt'
          rw [hmeet, starterPos_eq_point, point_one] at hne
          exact hne rfl
        · by_cases hy0 : y = 0
          · have hxlt : x < 0 := lt_of_le_of_ne hx fun hx0 ↦
              hP0 (by rw [hL₀, hx0, hy0]; simp)
            have hfst := moveSeg_fst_lt (y := y) hxlt hlt'
            rw [hmeet, starterPos_eq_point, point_zero] at hfst
            linarith [le_min hτ ht.1]
          · have hne := moveSeg_snd_ne_zero hy0 hlt'
            rw [hmeet, starterPos_eq_point, point_one] at hne
            exact hne rfl
      · push Not at hlt
        by_cases hgt : L₀ + 1 < τ
        · linarith [ht.2]
        · push Not at hgt
          have htraj : (algA0 x y).traj τ = moveSeg starterStart destination (τ - L₀) := by
            rw [algA0_traj]
            exact concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) hlt
          rw [htraj, starterStart_eq_point, destination_eq_point,
            moveSeg_axis (by linarith) (by norm_num; linarith)] at hmeet
          simp only [zero_le_one, ↓reduceIte, zero_add, starterPos_eq_point,
            point_eq_point_iff] at hmeet
          have hmin : min τ t = t := by
            rcases min_cases τ t with ⟨hm, _⟩ | ⟨hm, _⟩
            · linarith
            · exact hm
          linarith [hmeet.1]
    linarith [le_max_right (1 : ℝ) (meetTime (algA0 x y) t + 1 - t)]

/-- On the nonnegative horizontal ray `(x, 0)` with `0 ≤ x`, moving straight toward `S = (0, 0)`
already intercepts the starter along `\overline{ST}` and achieves optimal delivery time. -/
theorem deliveryTime_algA0_nonneg_axis {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA0 x 0) t = optTime x 0 t := by
  apply le_antisymm _ (optTime_le_deliveryTime (algA0 x 0) ht)
  have hL₀ : dist (point x 0) starterStart = x := by
    rw [dist_point_starterStart]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
  by_cases hxt : x / 2 ≤ t
  · have hmt : meetTime (algA0 x 0) t ≤ x / 2 := by
      apply meetTime_le (algA0 x 0) (by linarith)
      rw [algA0_traj, concatTraj_of_le (by rw [hL₀]; linarith), starterStart_eq_point,
        moveSeg_axis (by linarith) (by rw [zero_sub, abs_neg, abs_of_nonneg hx]; linarith)]
      split_ifs with h0
      · have hx0 : x = 0 := le_antisymm h0 hx
        subst hx0
        simp [starterPos_eq_point, min_eq_left ht.1]
      · rw [starterPos_eq_point, min_eq_left hxt]
        congr 1; ring
    rw [deliveryTime_eq_max]
    exact max_le (one_le_optTime x 0 t) (by
      calc meetTime (algA0 x 0) t + 1 - t ≤ x / 2 + 1 - t := by linarith
        _ ≤ 1 := by linarith
        _ ≤ optTime x 0 t := one_le_optTime x 0 t)
  · push Not at hxt
    have hmt : meetTime (algA0 x 0) t ≤ x - t := by
      apply meetTime_le (algA0 x 0) (by linarith [ht.1])
      rw [algA0_traj, concatTraj_of_le (by rw [hL₀]; linarith [ht.1]), starterStart_eq_point,
        moveSeg_axis (by linarith [ht.1])
          (by rw [zero_sub, abs_neg, abs_of_nonneg hx]; linarith [ht.1])]
      split_ifs with h0
      · linarith [ht.1]
      · rw [starterPos_eq_point, min_eq_right (by linarith)]
        congr 1; ring
    have hdist : Real.sqrt ((x - t) ^ 2 + 0 ^ 2) = x - t := by
      simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ x - t)]
    rw [deliveryTime_eq_max]
    exact max_le (one_le_optTime x 0 t) (by
      calc meetTime (algA0 x 0) t + 1 - t ≤ (x - t) + 1 - t := by linarith
        _ = Real.sqrt ((x - t) ^ 2 + 0 ^ 2) + 1 - t := by rw [hdist]
        _ ≤ optTime x 0 t := dist_add_le_optTime x 0 t)

/-- `𝒜₀` has bounded pointwise competitive ratio. -/
theorem bddAbove_crAt_algA0 (x y : ℝ) :
    BddAbove (crAt (algA0 x y) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1 + Real.sqrt (x ^ 2 + y ^ 2), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [crAt_eq_div]
  exact (div_le_iff₀ (optTime_pos x y t)).mpr
    ((deliveryTime_algA0_le x y ht).trans (by
      nlinarith [one_le_optTime x y t, Real.sqrt_nonneg (x ^ 2 + y ^ 2)]))

/-! ### Candidate Algorithm `𝒜₁` (Go to Destination) -/

/-- Candidate Algorithm `𝒜₁` (*Go to Destination*): move directly from `(x, y)` to
`T = (1, 0)`, then directly toward `S = (0, 0)`. -/
noncomputable def algA1 (x y : ℝ) : OnlineAlgorithm x y where
  traj := concatTraj (dist (point x y) destination)
    (moveSeg (point x y) destination) (moveSeg destination starterStart)
  lipschitz := lipschitzWith_concatTraj
    (lipschitzWith_moveSeg (point x y) destination)
    (lipschitzWith_moveSeg destination starterStart)
    (by rw [moveSeg_dist, moveSeg_zero])
  start_eq := by rw [concatTraj_of_le dist_nonneg, moveSeg_zero]
  meets := fun t ht ↦ by
    let L₁ := dist (point x y) destination
    have hL₁_nn : 0 ≤ L₁ := dist_nonneg
    by_cases hcase : t ≤ (L₁ + 1) / 2
    · refine ⟨L₁ + (1 - t), by linarith [ht.2], ?_⟩
      rw [concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by linarith [ht.2])]
      have hsub : L₁ + (1 - t) - L₁ = 1 - t := by ring
      rw [hsub, destination_eq_point, starterStart_eq_point,
        moveSeg_axis (by linarith [ht.2]) (by norm_num; linarith [ht.1])]
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, starterPos_eq_point]
      rw [min_eq_right (by linarith)]
      congr 1; ring
    · push Not at hcase
      refine ⟨(L₁ + 1) / 2, by linarith, ?_⟩
      have hL₁lt : L₁ < 1 := by linarith [ht.2]
      rw [concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by linarith)]
      have hsub : (L₁ + 1) / 2 - L₁ = (1 - L₁) / 2 := by ring
      rw [hsub, destination_eq_point, starterStart_eq_point,
        moveSeg_axis (by linarith) (by norm_num; linarith)]
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, starterPos_eq_point]
      rw [min_eq_left hcase.le]
      congr 1; ring

private theorem algA1_traj (x y : ℝ) :
    (algA1 x y).traj = concatTraj (dist (point x y) destination)
      (moveSeg (point x y) destination) (moveSeg destination starterStart) := rfl

/-- `𝒜₁` is a direct-to-segment algorithm with first contact point `T = (1, 0)`. -/
theorem isDirectSegmentAlg_algA1 (x y : ℝ) : IsDirectSegmentAlg (algA1 x y) := by
  rw [isDirectSegmentAlg_iff]
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [algA1_traj, ← destination_eq_point]
    exact concatTraj_of_le (by rw [destination_eq_point]; exact hτ.2)
  · rw [algA1_traj,
      concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero])
        (by rw [destination_eq_point]; exact hτ)]
    rw [← segment_destination_starterStart]
    exact moveSeg_mem_segment destination starterStart _

/-- Upper bound on the delivery time of `𝒜₁` for all `(x, y)` and `t ∈ [0, 1]`. -/
theorem deliveryTime_algA1_le (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA1 x y) t ≤ max 1 (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - t)) := by
  let L₁ := dist (point x y) destination
  have hL₁ : L₁ = Real.sqrt ((x - 1) ^ 2 + y ^ 2) := dist_point_destination x y
  rw [← hL₁]
  by_cases hcase : t ≤ (L₁ + 1) / 2
  · have hmt : meetTime (algA1 x y) t ≤ L₁ + (1 - t) := by
      apply meetTime_le (algA1 x y)
        (by linarith [dist_nonneg (x := point x y) (y := destination), ht.2])
      rw [algA1_traj, concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by linarith [ht.2])]
      have hsub : L₁ + (1 - t) - L₁ = 1 - t := by ring
      rw [hsub, destination_eq_point, starterStart_eq_point,
        moveSeg_axis (by linarith [ht.2]) (by norm_num; linarith [ht.1])]
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, starterPos_eq_point]
      rw [min_eq_right (by linarith)]
      congr 1; ring
    rw [deliveryTime_eq_max]
    exact max_le_max_left 1 (by linarith)
  · push Not at hcase
    have hL₁lt : L₁ < 1 := by linarith [ht.2]
    have hmt : meetTime (algA1 x y) t ≤ (L₁ + 1) / 2 := by
      apply meetTime_le (algA1 x y)
        (by linarith [dist_nonneg (x := point x y) (y := destination)])
      rw [algA1_traj, concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by linarith)]
      have hsub : (L₁ + 1) / 2 - L₁ = (1 - L₁) / 2 := by ring
      rw [hsub, destination_eq_point, starterStart_eq_point,
        moveSeg_axis (by linarith)
          (by norm_num; linarith [dist_nonneg (x := point x y) (y := destination)])]
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, starterPos_eq_point]
      rw [min_eq_left hcase.le]
      congr 1; ring
    rw [deliveryTime_eq_max]
    exact max_le (le_max_left _ _) (by linarith [le_max_left (1 : ℝ) (L₁ + 2 * (1 - t))])

/-- Exact delivery time of `𝒜₁` whenever `y ≠ 0 ∨ 1 ≤ x`. -/
theorem deliveryTime_algA1_eq {x y t : ℝ} (hxy : y ≠ 0 ∨ 1 ≤ x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA1 x y) t = max 1 (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - t)) := by
  apply le_antisymm (deliveryTime_algA1_le x y ht)
  let L₁ := dist (point x y) destination
  have hL₁ : L₁ = Real.sqrt ((x - 1) ^ 2 + y ^ 2) := dist_point_destination x y
  rw [← hL₁, deliveryTime_eq_max]
  apply max_le (le_max_left _ _)
  by_cases hcase : t ≤ (L₁ + 1) / 2
  · have hmt : L₁ + (1 - t) ≤ meetTime (algA1 x y) t := by
      apply le_meetTime (algA1 x y) ht
      intro τ hτ hmeet
      by_cases hlt : τ < L₁
      · exfalso
        have htraj : (algA1 x y).traj τ = moveSeg (point x y) destination τ := by
          rw [algA1_traj]
          exact concatTraj_of_le hlt.le
        rw [htraj, destination_eq_point] at hmeet
        have hlt' : τ < dist (point x y) (point 1 0) := by
          rwa [← destination_eq_point]
        rcases hxy with hy | hx
        · have hne := moveSeg_snd_ne_zero hy hlt'
          rw [hmeet, starterPos_eq_point, point_one] at hne
          exact hne rfl
        · by_cases hy0 : y = 0
          · have hxgt : 1 < x := lt_of_le_of_ne hx fun hx1 ↦ by
              have hL0 : L₁ = 0 := by rw [hL₁, ← hx1, hy0]; simp
              linarith
            have hfst := moveSeg_fst_gt (y := y) hxgt hlt'
            rw [hmeet, starterPos_eq_point, point_zero] at hfst
            linarith [(min_le_right τ t).trans ht.2]
          · have hne := moveSeg_snd_ne_zero hy0 hlt'
            rw [hmeet, starterPos_eq_point, point_one] at hne
            exact hne rfl
      · push Not at hlt
        by_cases hgt : L₁ + 1 < τ
        · linarith [ht.1]
        · push Not at hgt
          have htraj : (algA1 x y).traj τ = moveSeg destination starterStart (τ - L₁) := by
            rw [algA1_traj]
            exact concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) hlt
          rw [htraj, destination_eq_point, starterStart_eq_point,
            moveSeg_axis (by linarith) (by norm_num; linarith)] at hmeet
          simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, starterPos_eq_point,
            point_eq_point_iff] at hmeet
          rcases le_total τ t with hle | hge
          · rw [min_eq_left hle] at hmeet
            linarith [hmeet.1]
          · rw [min_eq_right hge] at hmeet
            linarith [hmeet.1]
    linarith [le_max_right (1 : ℝ) (meetTime (algA1 x y) t + 1 - t)]
  · push Not at hcase
    exact le_trans (by linarith) (le_max_left _ _)

/-- Outside `D(1, 1)` with `y ≠ 0 ∨ 1 ≤ x`, `deliveryTime (algA1 x y) t` drops the `max`. -/
theorem deliveryTime_algA1_eq_outside {x y t : ℝ} (hD : point x y ∉ openDisk 1 1)
    (hxy : y ≠ 0 ∨ 1 ≤ x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA1 x y) t = Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - t) := by
  rw [deliveryTime_algA1_eq hxy ht, max_eq_right_iff]
  rw [mem_openDisk_iff, not_lt] at hD
  linarith [ht.2]

/-- On the nonpositive horizontal ray `(x, 0)` with `x ≤ 0`, moving straight to `T = (1, 0)`
already intercepts the starter at `(t, 0)` en route to `T`, giving optimal delivery time. -/
theorem deliveryTime_algA1_nonpos_axis {x t : ℝ} (hx : x ≤ 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algA1 x 0) t = optTime x 0 t := by
  apply le_antisymm _ (optTime_le_deliveryTime (algA1 x 0) ht)
  have hL₁ : dist (point x 0) destination = 1 - x := by
    rw [dist_point_destination]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
  have hmt : meetTime (algA1 x 0) t ≤ t - x := by
    apply meetTime_le (algA1 x 0) (by linarith [ht.1])
    rw [algA1_traj, concatTraj_of_le (by rw [hL₁]; linarith [ht.2]), destination_eq_point,
      moveSeg_axis (by linarith [ht.1])
        (by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x)]; linarith [ht.2])]
    simp only [show x ≤ 1 by linarith, ↓reduceIte, starterPos_eq_point]
    rw [min_eq_right (by linarith)]
    congr 1; ring
  have hdist : Real.sqrt ((x - t) ^ 2 + 0 ^ 2) = t - x := by
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [ht.1] : x - t ≤ 0)]
  rw [deliveryTime_eq_max]
  exact max_le (one_le_optTime x 0 t) (by
    calc meetTime (algA1 x 0) t + 1 - t ≤ (t - x) + 1 - t := by linarith
      _ = Real.sqrt ((x - t) ^ 2 + 0 ^ 2) + 1 - t := by rw [hdist]
      _ ≤ optTime x 0 t := dist_add_le_optTime x 0 t)

/-- `𝒜₁` has bounded pointwise competitive ratio. -/
theorem bddAbove_crAt_algA1 (x y : ℝ) :
    BddAbove (crAt (algA1 x y) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨max 1 (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [crAt_eq_div]
  have hdel : deliveryTime (algA1 x y) t ≤ max 1 (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2) :=
    (deliveryTime_algA1_le x y ht).trans (max_le_max_left 1 (by linarith [ht.1]))
  exact (div_le_iff₀ (optTime_pos x y t)).mpr
    (hdel.trans (by
      nlinarith [one_le_optTime x y t,
        le_max_left (1 : ℝ) (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2)]))

/-! ### Candidate Algorithm `𝒜_d` (Meet in the Middle) -/

/-- Candidate Algorithm `𝒜_d` (*Meet in the Middle*), defined for `0 < x`: move directly from
`(x, y)` to `(d, 0)` where `d = (x² + y²) / (2x)`, then directly toward `S = (0, 0)`. -/
noncomputable def algAd (x y : ℝ) (hx : 0 < x) : OnlineAlgorithm x y where
  traj := concatTraj (dist (point x y) (point (meetPoint x y) 0))
    (moveSeg (point x y) (point (meetPoint x y) 0))
    (moveSeg (point (meetPoint x y) 0) starterStart)
  lipschitz := lipschitzWith_concatTraj
    (lipschitzWith_moveSeg (point x y) (point (meetPoint x y) 0))
    (lipschitzWith_moveSeg (point (meetPoint x y) 0) starterStart)
    (by rw [moveSeg_dist, moveSeg_zero])
  start_eq := by rw [concatTraj_of_le dist_nonneg, moveSeg_zero]
  meets := fun t ht ↦ by
    let d := meetPoint x y
    have hd_pos : 0 < d := meetPoint_pos hx
    have hL : dist (point x y) (point d 0) = d := dist_point_meetPoint hx
    by_cases hdt : d ≤ t
    · refine ⟨d, hd_pos.le, ?_⟩
      rw [concatTraj_of_le (by rw [hL])]
      have hmd : moveSeg (point x y) (point d 0) d = point d 0 :=
        moveSeg_eq_right hL.le
      rw [hmd, starterPos_eq_point, min_eq_left hdt]
    · push Not at hdt
      refine ⟨2 * d - t, by linarith, ?_⟩
      rw [concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by rw [hL]; linarith),
        hL, starterStart_eq_point]
      have hsub : 2 * d - t - d = d - t := by ring
      rw [hsub, moveSeg_axis (by linarith)
        (by rw [zero_sub, abs_neg, abs_of_pos hd_pos]; linarith [ht.1])]
      have hnotle : ¬(meetPoint x y ≤ 0) := not_le.mpr hd_pos
      simp only [hnotle, ↓reduceIte, starterPos_eq_point]
      rw [min_eq_right (by linarith)]
      congr 1; dsimp only [d]; ring

private theorem algAd_traj (x y : ℝ) (hx : 0 < x) :
    (algAd x y hx).traj = concatTraj (dist (point x y) (point (meetPoint x y) 0))
      (moveSeg (point x y) (point (meetPoint x y) 0))
      (moveSeg (point (meetPoint x y) 0) starterStart) := rfl

/-- Inside `\overline{D}(1, 1)` (with `0 < x`), `𝒜_d` is a direct-to-segment algorithm with
first contact point `(d, 0) ∈ \overline{ST}`. -/
theorem isDirectSegmentAlg_algAd {x y : ℝ} (hx : 0 < x)
    (hD : point x y ∈ closedDisk 1 1) : IsDirectSegmentAlg (algAd x y hx) := by
  have hd_pos : 0 < meetPoint x y := meetPoint_pos hx
  have hd_le : meetPoint x y ≤ 1 := (meetPoint_le_one_iff hx).mpr hD
  rw [isDirectSegmentAlg_iff]
  refine ⟨meetPoint x y, ⟨hd_pos.le, hd_le⟩, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [algAd_traj]
    exact concatTraj_of_le hτ.2
  · rw [algAd_traj, concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) hτ]
    have hmem := moveSeg_mem_segment (point (meetPoint x y) 0) starterStart
      (τ - dist (point x y) (point (meetPoint x y) 0))
    rw [segment_eq_image] at hmem
    rcases hmem with ⟨θ, hθ, hEq⟩
    rw [← hEq]
    dsimp only
    rw [starterStart_eq_point, affine_point, point_mem_segmentST_iff]
    exact ⟨⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩, by ring⟩

/-- Exact delivery time of `𝒜_d` for every `0 < x`, every `y ∈ ℝ`, and every `t ∈ [0, 1]`. -/
theorem deliveryTime_algAd_eq {x y t : ℝ} (hx : 0 < x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deliveryTime (algAd x y hx) t =
      if meetPoint x y ≤ t then 1 else 2 * meetPoint x y + 1 - 2 * t := by
  let d := meetPoint x y
  have hd_pos : 0 < d := meetPoint_pos hx
  have hL : dist (point x y) (point d 0) = d := dist_point_meetPoint hx
  by_cases hdt : d ≤ t
  · simp only [show meetPoint x y ≤ t from hdt, ↓reduceIte]
    apply le_antisymm _ (one_le_deliveryTime (algAd x y hx) t)
    have hmt : meetTime (algAd x y hx) t ≤ d := by
      apply meetTime_le (algAd x y hx) hd_pos.le
      rw [algAd_traj, concatTraj_of_le (by rw [hL])]
      have hmd : moveSeg (point x y) (point d 0) d = point d 0 :=
        moveSeg_eq_right hL.le
      rw [hmd, starterPos_eq_point, min_eq_left hdt]
    rw [deliveryTime_eq_max]
    exact max_le le_rfl (by linarith)
  · simp only [show ¬(meetPoint x y ≤ t) from hdt, ↓reduceIte]
    push Not at hdt
    have hle : meetTime (algAd x y hx) t ≤ 2 * d - t := by
      apply meetTime_le (algAd x y hx) (by linarith)
      rw [algAd_traj, concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by rw [hL]; linarith),
        hL, starterStart_eq_point]
      have hsub : 2 * d - t - d = d - t := by ring
      rw [hsub, moveSeg_axis (by linarith)
        (by rw [zero_sub, abs_neg, abs_of_pos hd_pos]; linarith [ht.1])]
      have hnotle : ¬(meetPoint x y ≤ 0) := not_le.mpr hd_pos
      simp only [hnotle, ↓reduceIte, starterPos_eq_point]
      rw [min_eq_right (by linarith)]
      congr 1; dsimp only [d]; ring
    have hge : 2 * d - t ≤ meetTime (algAd x y hx) t := by
      apply le_meetTime (algAd x y hx) ht
      intro τ hτ hmeet
      by_cases hlt : τ < d
      · exfalso
        have htraj : (algAd x y hx).traj τ = moveSeg (point x y) (point d 0) τ := by
          rw [algAd_traj]
          exact concatTraj_of_le (by rw [hL]; exact hlt.le)
        rw [htraj] at hmeet
        by_cases hy0 : y = 0
        · have hd_half : d = x / 2 := by
            dsimp only [d]
            rw [hy0]
            exact meetPoint_zero_snd hx
          have hdist_x : |d - x| = d := by
            rw [hd_half, show x / 2 - x = -(x / 2) by ring, abs_neg,
              abs_of_pos (by linarith)]
          rw [hy0, moveSeg_axis hτ (by linarith [hdist_x])] at hmeet
          simp only [show ¬(x ≤ d) by linarith [hd_half], ↓reduceIte,
            starterPos_eq_point, point_eq_point_iff] at hmeet
          linarith [min_le_left τ t, hd_half]
        · have hne := moveSeg_snd_ne_zero (m := d) hy0 (by rw [hL]; exact hlt)
          rw [hmeet, starterPos_eq_point, point_one] at hne
          exact hne rfl
      · push Not at hlt
        by_cases hgt : 2 * d < τ
        · linarith [ht.1]
        · push Not at hgt
          have htraj : (algAd x y hx).traj τ = moveSeg (point d 0) starterStart (τ - d) := by
            rw [algAd_traj,
              concatTraj_of_ge (by rw [moveSeg_dist, moveSeg_zero]) (by rw [hL]; exact hlt), hL]
          rw [htraj, starterStart_eq_point, moveSeg_axis (by linarith)
            (by rw [zero_sub, abs_neg, abs_of_pos hd_pos]; linarith)] at hmeet
          simp only [not_le.mpr hd_pos, ↓reduceIte, starterPos_eq_point,
            point_eq_point_iff] at hmeet
          rw [min_eq_right (by linarith)] at hmeet
          linarith [hmeet.1]
    have heq : meetTime (algAd x y hx) t = 2 * d - t := le_antisymm hle hge
    rw [deliveryTime_eq_max, heq, max_eq_right (by linarith)]
    ring

/-- `𝒜_d` has bounded pointwise competitive ratio. -/
theorem bddAbove_crAt_algAd {x y : ℝ} (hx : 0 < x) :
    BddAbove (crAt (algAd x y hx) '' Set.Icc (0 : ℝ) 1) := by
  have hd_pos : 0 < meetPoint x y := meetPoint_pos hx
  refine ⟨2 * meetPoint x y + 1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [crAt_eq_div, deliveryTime_algAd_eq hx ht]
  split_ifs with h
  · exact (div_le_iff₀ (optTime_pos x y t)).mpr (by nlinarith [one_le_optTime x y t])
  · exact (div_le_iff₀ (optTime_pos x y t)).mpr (by nlinarith [one_le_optTime x y t, ht.1])

/-! ### Hybrid Algorithm 1 -/

/-- Algorithm 1: the hybrid online algorithm selecting the best of
`𝒜₀` and `𝒜₁` outside `\overline{D}(1, 1)`, and the best of `𝒜₀` and `𝒜_d` inside
`\overline{D}(1, 1)` (defaulting to `𝒜₀` at the origin where `𝒜₀` is already optimal with
competitive ratio `1`). -/
noncomputable def algHybrid (x y : ℝ) : OnlineAlgorithm x y := by
  classical
  exact
    if (x - 1) ^ 2 + y ^ 2 > 1 then
      if crENN (algA0 x y) ≤ crENN (algA1 x y) then algA0 x y else algA1 x y
    else
      if hx : 0 < x then
        if crENN (algA0 x y) ≤ crENN (algAd x y hx) then algA0 x y else algAd x y hx
      else algA0 x y

/-- Competitive ratio of Algorithm 1 outside `\overline{D}(1, 1)`. -/
theorem crENN_algHybrid_outside {x y : ℝ} (h : (x - 1) ^ 2 + y ^ 2 > 1) :
    crENN (algHybrid x y) = min (crENN (algA0 x y)) (crENN (algA1 x y)) := by
  classical
  unfold algHybrid
  simp only [h, ↓reduceIte]
  split_ifs with hle
  · exact (min_eq_left hle).symm
  · exact (min_eq_right (le_of_not_ge hle)).symm

/-- Competitive ratio of Algorithm 1 inside `\overline{D}(1, 1)` for `0 < x`. -/
theorem crENN_algHybrid_inside {x y : ℝ} (h : (x - 1) ^ 2 + y ^ 2 ≤ 1) (hx : 0 < x) :
    crENN (algHybrid x y) = min (crENN (algA0 x y)) (crENN (algAd x y hx)) := by
  classical
  unfold algHybrid
  simp only [not_lt.mpr h, ↓reduceIte, hx, ↓reduceDIte]
  split_ifs with hle
  · exact (min_eq_left hle).symm
  · exact (min_eq_right (le_of_not_ge hle)).symm

/-- Algorithm 1 always satisfies `IsDirectSegmentAlg`. -/
theorem isDirectSegmentAlg_algHybrid (x y : ℝ) : IsDirectSegmentAlg (algHybrid x y) := by
  classical
  unfold algHybrid
  split_ifs with h1 h2 h3 h4
  · exact isDirectSegmentAlg_algA0 x y
  · exact isDirectSegmentAlg_algA1 x y
  · exact isDirectSegmentAlg_algA0 x y
  · exact isDirectSegmentAlg_algAd h3
      ((mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr (by linarith))
  · exact isDirectSegmentAlg_algA0 x y

/-- Algorithm 1 has bounded pointwise competitive ratio for every `(x, y)`. -/
theorem bddAbove_crAt_algHybrid (x y : ℝ) :
    BddAbove (crAt (algHybrid x y) '' Set.Icc (0 : ℝ) 1) := by
  classical
  unfold algHybrid
  split_ifs with h1 h2 h3 h4
  · exact bddAbove_crAt_algA0 x y
  · exact bddAbove_crAt_algA1 x y
  · exact bddAbove_crAt_algA0 x y
  · exact bddAbove_crAt_algAd h3
  · exact bddAbove_crAt_algA0 x y

end Papers.arxiv_2404_17711
