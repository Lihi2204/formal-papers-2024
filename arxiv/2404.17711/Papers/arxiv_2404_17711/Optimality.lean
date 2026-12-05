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

public import Papers.arxiv_2404_17711.CandidateRatios

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Lower Bounds, Optimality of Algorithm 1, Decision Regions, and Non-Vacuity Witnesses

Formalization of Lemma 3, Lemma 4,
Theorem 4 (optimality of Algorithm 1), Lemma 1, the decision regions
`Z_{𝒜₀}`, `Z_{𝒜₁}`, `Z_{𝒜_d}` and separating curve from Section 4, the global upper bound `3`
from Section 5, and concrete non-degenerate intended-domain witnesses for
*Optimal Delivery with a Faulty Drone* (`arXiv:2404.17711`).

## Main definitions

* `Papers.arxiv_2404_17711.regionA0`, `regionA1`, `regionAd`: decision regions
  `Z_{𝒜₀}`, `Z_{𝒜₁}`, `Z_{𝒜_d}` partitioning `ℝ²`.

## Main results

* `min_crENN_algAd_algA0_le` (Lemma 3): inside `\overline{D}(1, 1)`
  with `0 ≤ y` and `0 < x`, every online algorithm has competitive ratio at least
  `min(CR_{𝒜_d}, CR_{𝒜₀})`.
* `min_crENN_algA1_algA0_le` (Lemma 4): outside `D(1, 1)` with
  `0 ≤ y`, every online algorithm has competitive ratio at least `min(CR_{𝒜₁}, CR_{𝒜₀})`.
* `algHybrid_optimal` (Theorem 4): Algorithm 1 is optimal over all unit-speed online
  algorithms for every starting position `(x, y)` with `0 ≤ y`.
* `exists_optimal_directSegmentAlg` (Lemma 1): existence of an
  optimal direct-to-segment online algorithm.
* `regions_pairwise_disjoint`, `regions_union_univ`, `bangBangCurve_eq`,
  `crENN_algHybrid_le_three`: Section 4 and Section 5 structural results.
-/

public section

namespace Papers.arxiv_2404_17711

/-! ### Helper lemmas for arbitrary unit-speed online algorithms -/

private theorem dist_le_time_of_traj {x y : ℝ} (alg : OnlineAlgorithm x y) {τ₁ τ₂ : ℝ}
    (hle : τ₁ ≤ τ₂) : dist (alg.traj τ₁) (alg.traj τ₂) ≤ τ₂ - τ₁ := by
  have h := alg.lipschitz.dist_le_mul τ₁ τ₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
  linarith

private theorem dist_start_le_time {x y : ℝ} (alg : OnlineAlgorithm x y) {τ : ℝ}
    (hτ : 0 ≤ τ) : dist (point x y) (alg.traj τ) ≤ τ := by
  have h := dist_le_time_of_traj alg hτ
  rwa [alg.start_eq, sub_zero] at h

/-- If a trajectory hits `starterPos t τ` at `τ` and `t < dist P (point t 0)` for all
`s ≤ t`, then contact cannot occur strictly before time `t`. -/
private theorem le_meetTime_of_lt_dist {x y t : ℝ} (alg : OnlineAlgorithm x y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ∀ s ∈ Set.Icc (0 : ℝ) t, s < dist (point x y) (point s 0)) :
    t ≤ meetTime alg t ∧ alg.traj (meetTime alg t) = point t 0 := by
  have hτ_nn := meetTime_nonneg alg ht
  have htr := traj_meetTime alg ht
  have hle : t ≤ meetTime alg t := by
    by_contra hlt
    push Not at hlt
    have hst : starterPos t (meetTime alg t) = point (meetTime alg t) 0 := by
      rw [starterPos_eq_point, min_eq_left hlt.le]
    rw [hst] at htr
    have h1 := dist_start_le_time alg hτ_nn
    rw [htr] at h1
    have h2 := hdist (meetTime alg t) ⟨hτ_nn, hlt.le⟩
    linarith
  refine ⟨hle, ?_⟩
  rw [htr, starterPos_eq_point, min_eq_right hle]

/-- When `alg` visits `S = (0, 0)` no later than `T = (1, 0)` and meets the starter at `T`
when `t = 1`, `alg` has competitive ratio at least `crENN (algA0 x y)`. -/
private theorem crENN_algA0_le_of_visitS_le_visitT {x y τS τT : ℝ}
    (alg : OnlineAlgorithm x y) (hy : 0 < y)
    (hτS_nn : 0 ≤ τS) (hS : alg.traj τS = starterStart)
    (hST : τS ≤ τT) (hT : alg.traj τT = destination)
    (hT_le : τT ≤ meetTime alg 1) :
    crENN (algA0 x y) ≤ crENN alg := by
  have h1 : Real.sqrt (x ^ 2 + y ^ 2) ≤ τS := by
    have h := dist_start_le_time alg hτS_nn
    rwa [hS, dist_point_starterStart] at h
  have h2 : 1 ≤ τT - τS := by
    have h := dist_le_time_of_traj alg hST
    rw [hS, hT, starterStart_eq_point, destination_eq_point, dist_point] at h
    have h01 : Real.sqrt ((0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2) = 1 := by
      rw [show (0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 by ring, Real.sqrt_sq zero_le_one]
    linarith
  have hdel : 1 + Real.sqrt (x ^ 2 + y ^ 2) ≤ deliveryTime alg 1 := by
    have hm := meetTime_add_sub_le_deliveryTime alg 1
    linarith
  have hcr0 : competitiveRatio (algA0 x y) ≤ crAt alg 1 := by
    rw [competitiveRatio_algA0 (Or.inl hy.ne'), crAt_eq_div, optTime_eq_max]
    simp only [add_sub_cancel_right]
    have hopt1_pos : 0 < max (1 : ℝ) (Real.sqrt ((x - 1) ^ 2 + y ^ 2)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact div_le_div_of_nonneg_right hdel hopt1_pos.le
  rw [crENN_eq_ofReal_competitiveRatio (algA0 x y) (bddAbove_crAt_algA0 x y)]
  exact (ENNReal.ofReal_le_ofReal hcr0).trans (le_crENN_of_mem alg ⟨zero_le_one, le_rfl⟩)

/-- Algebraic inequality from Lemma 3 Case 3b (`main.tex:703-720`):
`(3 + √x) / (√(x² + y²) + 1) ≥ 1 + y² / (x(√x + 1)²)` on `\overline{D}(1, 1)` with `0 < x`. -/
private theorem case3b_ineq {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) :
    1 + y ^ 2 / (x * (Real.sqrt x + 1) ^ 2) ≤
      (3 + Real.sqrt x) / (Real.sqrt (x ^ 2 + y ^ 2) + 1) := by
  have hsq : x ^ 2 + y ^ 2 ≤ 2 * x := by
    have h := (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hD
    nlinarith
  set s := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hr_le : Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hsq
  have hstep1 : (3 + s) / (Real.sqrt (2 * x) + 1) ≤
      (3 + s) / (Real.sqrt (x ^ 2 + y ^ 2) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hsqrt2x : Real.sqrt (2 * x) = Real.sqrt 2 * s := by
    rw [Real.sqrt_mul (by norm_num)]
  have hstep2 : (3 + 2 * s) / (1 + s) ^ 2 ≤ (3 + s) / (Real.sqrt (2 * x) + 1) := by
    rw [hsqrt2x, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2lt : 2 * Real.sqrt 2 < 5 := by
      have : (2 * Real.sqrt 2) ^ 2 < 5 ^ 2 := by nlinarith [hsq2]
      nlinarith [Real.sqrt_nonneg 2]
    have h3lt : 3 * Real.sqrt 2 < 5 := by
      have : (3 * Real.sqrt 2) ^ 2 < 5 ^ 2 := by nlinarith [hsq2]
      nlinarith [Real.sqrt_nonneg 2]
    have hdiff : (3 + s) * (1 + s) ^ 2 - (3 + 2 * s) * (Real.sqrt 2 * s + 1) =
        s * (s ^ 2 + (5 - 2 * Real.sqrt 2) * s + (5 - 3 * Real.sqrt 2)) := by ring
    have hpos_inner : 0 ≤ s ^ 2 + (5 - 2 * Real.sqrt 2) * s + (5 - 3 * Real.sqrt 2) := by
      nlinarith [sq_nonneg s]
    have hprod : 0 ≤ s * (s ^ 2 + (5 - 2 * Real.sqrt 2) * s + (5 - 3 * Real.sqrt 2)) :=
      mul_nonneg hs_pos.le hpos_inner
    linarith
  have hstep3 : 1 + y ^ 2 / (x * (s + 1) ^ 2) ≤ (3 + 2 * s) / (1 + s) ^ 2 := by
    have hden_pos : 0 < x * (s + 1) ^ 2 := by positivity
    have h1 : 1 + y ^ 2 / (x * (s + 1) ^ 2) ≤ 1 + (2 * x - x ^ 2) / (x * (s + 1) ^ 2) := by
      gcongr
      linarith
    have h2 : 1 + (2 * x - x ^ 2) / (x * (s + 1) ^ 2) = (3 + 2 * s) / (1 + s) ^ 2 := by
      have hs1 : (1 + s) ^ 2 ≠ 0 := by positivity
      have hs1' : (s + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hx.ne', hs1, hs1']
      rw [← hs_sq]
      ring
    linarith
  exact hstep3.trans (hstep2.trans hstep1)

/-! ### Lemma 3: Lower bound inside `\overline{D}(1, 1)` -/

/-- Lemma 3: for any `(x, y) ∈ \overline{D}(1, 1)` with `0 ≤ y`
and `0 < x`, every unit-speed online algorithm `alg` satisfies
`min(CR_{𝒜_d}, CR_{𝒜₀}) ≤ CR_{alg}`. -/
theorem min_crENN_algAd_algA0_le {x y : ℝ} (hy : 0 ≤ y)
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) (alg : OnlineAlgorithm x y) :
    min (crENN (algAd x y hx)) (crENN (algA0 x y)) ≤ crENN alg := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · apply le_trans (min_le_right _ _)
    have hcr0_one : crENN (algA0 x 0) = 1 := by
      apply le_antisymm _ (one_le_crENN (algA0 x 0))
      rw [← ENNReal.ofReal_one, crENN_le_ofReal_iff (algA0 x 0) zero_le_one]
      intro t ht
      rw [crAt_eq_div, deliveryTime_algA0_nonneg_axis hx.le ht,
        div_self (optTime_pos x 0 t).ne']
    rw [hcr0_one]
    exact one_le_crENN alg
  · set τ₀ := firstHitTime alg
    have hτ₀ := firstHitTime_mem alg
    have hM := (mem_segmentST_iff (alg.traj τ₀)).mp hτ₀.2
    set a := (alg.traj τ₀) 0
    have hMeq : alg.traj τ₀ = point a 0 := (eq_point_iff (alg.traj τ₀) a 0).mpr ⟨rfl, hM.2⟩
    have hτ₀_ge : dist (point x y) (point a 0) ≤ τ₀ := by
      have h := dist_start_le_time alg hτ₀.1
      rwa [hMeq] at h
    set d := meetPoint x y
    have hd_pos : 0 < d := meetPoint_pos hx
    have hd_le : d ≤ 1 := (meetPoint_le_one_iff hx).mpr hD
    set td := worstFailTimeAd x y
    have htd := worstFailTimeAd_bounds hD hx
    have htd_mem : td ∈ Set.Icc (0 : ℝ) 1 := ⟨htd.1, htd.2.2⟩
    have htd_meet : td ≤ meetTime alg td ∧ alg.traj (meetTime alg td) = point td 0 := by
      refine le_meetTime_of_lt_dist alg htd_mem fun s hs ↦ ?_
      rw [dist_point, sub_zero]
      exact lt_dist_of_lt_meetPoint hx (lt_of_le_of_lt hs.2 htd.2.1)
    by_cases hda : d ≤ a
    · -- Case 1: `a ≥ d`.
      apply le_trans (min_le_left _ _)
      have hτ₀_le : τ₀ ≤ meetTime alg td := firstHitTime_le_meetTime alg htd_mem
      have hseg : a - td ≤ meetTime alg td - τ₀ := by
        have h := dist_le_time_of_traj alg hτ₀_le
        rw [hMeq, htd_meet.2, dist_point] at h
        have hd_at : Real.sqrt ((a - td) ^ 2 + (0 - 0) ^ 2) = a - td := by
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact Real.sqrt_sq (by linarith [htd.2.1])
        linarith
      have htri : d ≤ dist (point x y) (point a 0) + (a - d) := by
        have h := dist_triangle (point x y) (point a 0) (point d 0)
        rw [dist_point_meetPoint hx] at h
        have had : dist (point a 0) (point d 0) = a - d := by
          rw [dist_point]
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact Real.sqrt_sq (by linarith)
        linarith
      have hdel_alg : 2 * d + 1 - 2 * td ≤ deliveryTime alg td := by
        have hm := meetTime_add_sub_le_deliveryTime alg td
        linarith
      have hdel_ad : deliveryTime (algAd x y hx) td = 2 * d + 1 - 2 * td := by
        rw [deliveryTime_algAd_eq hx htd_mem]
        have hnot : ¬(meetPoint x y ≤ td) := not_le.mpr htd.2.1
        simp only [hnot, ↓reduceIte]
        rfl
      have hcr_le : competitiveRatio (algAd x y hx) ≤ crAt alg td := by
        rw [competitiveRatio_algAd_eq_crAt hD hx, crAt_eq_div, crAt_eq_div, hdel_ad]
        exact div_le_div_of_nonneg_right hdel_alg (optTime_pos x y td).le
      rw [crENN_eq_ofReal_competitiveRatio (algAd x y hx) (bddAbove_crAt_algAd hx)]
      exact (ENNReal.ofReal_le_ofReal hcr_le).trans (le_crENN_of_mem alg htd_mem)
    · -- Cases 2 & 3: `a < d`.
      push Not at hda
      have ha_lt_τ₀ : a < τ₀ := by
        have hlt := lt_dist_of_lt_meetPoint hx hda
        rw [dist_point, sub_zero] at hτ₀_ge
        linarith
      -- Because `τ₀ > a`, the finisher lags behind the moving starter for all `τ ≥ τ₀`,
      -- so when `t = 1` it can only meet the starter at `T = (1, 0)`.
      have h1_meet : 1 ≤ meetTime alg 1 ∧ alg.traj (meetTime alg 1) = destination := by
        have hτ1_nn := meetTime_nonneg alg ⟨zero_le_one, le_rfl⟩
        have hτ1_tr := traj_meetTime alg ⟨zero_le_one, le_rfl⟩
        have hτ₀_le1 : τ₀ ≤ meetTime alg 1 := firstHitTime_le_meetTime alg ⟨zero_le_one, le_rfl⟩
        have h1le : 1 ≤ meetTime alg 1 := by
          by_contra hlt
          push Not at hlt
          have hst : starterPos 1 (meetTime alg 1) = point (meetTime alg 1) 0 := by
            rw [starterPos_eq_point, min_eq_left hlt.le]
          rw [hst] at hτ1_tr
          have hdx := abs_sub_zero_le_dist (alg.traj τ₀) (alg.traj (meetTime alg 1))
          have hdt := dist_le_time_of_traj alg hτ₀_le1
          rw [hMeq, hτ1_tr, point_zero, point_zero] at hdx
          rw [hMeq, hτ1_tr] at hdt
          have : meetTime alg 1 - a ≤ |a - meetTime alg 1| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        refine ⟨h1le, ?_⟩
        rw [hτ1_tr, starterPos_eq_point, min_eq_right h1le, destination_eq_point]
      -- First visit times to `S = (0, 0)` and `T = (1, 0)`.
      set τS := meetTime alg 0
      have hτS_nn : 0 ≤ τS := meetTime_nonneg alg ⟨le_rfl, zero_le_one⟩
      have hS_tr : alg.traj τS = starterStart := by
        have h := traj_meetTime alg ⟨le_rfl, zero_le_one⟩
        rw [h, starterPos_eq_point, min_eq_right hτS_nn, starterStart_eq_point]
      set visitTSet : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ alg.traj τ = destination}
      have hT_cl : IsClosed visitTSet :=
        isClosed_Ici.inter (isClosed_eq alg.lipschitz.continuous continuous_const)
      have hT_ne : visitTSet.Nonempty := ⟨meetTime alg 1, by linarith [h1_meet.1], h1_meet.2⟩
      set τT := sInf visitTSet
      have hτT_mem : τT ∈ visitTSet := hT_cl.csInf_mem hT_ne ⟨0, fun _ h ↦ h.1⟩
      have hτT_le1 : τT ≤ meetTime alg 1 :=
        csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨by linarith [h1_meet.1], h1_meet.2⟩
      by_cases hST : τS ≤ τT
      · -- Case 2: visits `S` before `T`.
        exact (min_le_right _ _).trans
          (crENN_algA0_le_of_visitS_le_visitT alg hy_pos hτS_nn hS_tr hST hτT_mem.2 hτT_le1)
      · -- Case 3: visits `T` before `S`.
        push Not at hST
        apply le_trans (min_le_left _ _)
        by_cases hT_le_td : τT ≤ meetTime alg td
        · -- Case 3a: visits `t_d` after visiting `T`.
          have hτ₀_le_T : τ₀ ≤ τT := firstHitTime_le alg hτT_mem.1
            (by
              rw [hτT_mem.2, destination_eq_point, point_mem_segmentST_iff]
              exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)
          have haT : 1 - a ≤ τT - τ₀ := by
            have h := dist_le_time_of_traj alg hτ₀_le_T
            rw [hMeq, hτT_mem.2, destination_eq_point, dist_point] at h
            have h1a : Real.sqrt ((a - 1) ^ 2 + (0 - 0) ^ 2) = 1 - a := by
              simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                add_zero]
              rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [hM.1.2])]; ring
            linarith
          have hTtd : 1 - td ≤ meetTime alg td - τT := by
            have h := dist_le_time_of_traj alg hT_le_td
            rw [hτT_mem.2, htd_meet.2, destination_eq_point, dist_point] at h
            have h1td : Real.sqrt ((1 - td) ^ 2 + (0 - 0) ^ 2) = 1 - td := by
              simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                add_zero]
              exact Real.sqrt_sq (by linarith [htd.2.2])
            linarith
          have htri : d ≤ dist (point x y) (point a 0) + (d - a) := by
            have h := dist_triangle (point x y) (point a 0) (point d 0)
            rw [dist_point_meetPoint hx] at h
            have had : dist (point a 0) (point d 0) = d - a := by
              rw [dist_point]
              simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                add_zero]
              rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]; ring
            linarith
          have hdel_alg : 2 * d + 1 - 2 * td ≤ deliveryTime alg td := by
            have hm := meetTime_add_sub_le_deliveryTime alg td
            linarith
          have hdel_ad : deliveryTime (algAd x y hx) td = 2 * d + 1 - 2 * td := by
            rw [deliveryTime_algAd_eq hx htd_mem]
            have hnot : ¬(meetPoint x y ≤ td) := not_le.mpr htd.2.1
            simp only [hnot, ↓reduceIte]
            rfl
          have hcr_le : competitiveRatio (algAd x y hx) ≤ crAt alg td := by
            rw [competitiveRatio_algAd_eq_crAt hD hx, crAt_eq_div, crAt_eq_div, hdel_ad]
            exact div_le_div_of_nonneg_right hdel_alg (optTime_pos x y td).le
          rw [crENN_eq_ofReal_competitiveRatio (algAd x y hx) (bddAbove_crAt_algAd hx)]
          exact (ENNReal.ofReal_le_ofReal hcr_le).trans (le_crENN_of_mem alg htd_mem)
        · -- Case 3b: visits `t_d` before visiting `T` (and `T` before `S`).
          push Not at hT_le_td
          by_cases hhalf : point x y ∈ closedDisk (1 / 2) (1 / 2)
          · exfalso
            have htd0 : td = 0 := worstFailTimeAd_of_mem hhalf
            have heq : meetTime alg td = τS := by rw [htd0]
            linarith
          · have h1 : Real.sqrt ((x - td) ^ 2 + y ^ 2) ≤ meetTime alg td := by
              have h := dist_start_le_time alg (meetTime_nonneg alg htd_mem)
              rw [htd_meet.2, dist_point] at h
              simpa only [sub_zero] using h
            have h2 : 1 - td ≤ τT - meetTime alg td := by
              have h := dist_le_time_of_traj alg hT_le_td.le
              rw [htd_meet.2, hτT_mem.2, destination_eq_point, dist_point] at h
              have hd1 : Real.sqrt ((td - 1) ^ 2 + (0 - 0) ^ 2) = 1 - td := by
                simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                  add_zero]
                rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [htd.2.2])]; ring
              linarith
            have h3 : 1 ≤ τS - τT := by
              have h := dist_le_time_of_traj alg hST.le
              rw [hτT_mem.2, hS_tr, destination_eq_point, starterStart_eq_point, dist_point] at h
              have hd2 : Real.sqrt ((1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 1 := by
                rw [show (1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 by ring, Real.sqrt_sq zero_le_one]
              linarith
            have hdel0 : Real.sqrt ((x - td) ^ 2 + y ^ 2) + 3 - td ≤ deliveryTime alg 0 := by
              have hm := meetTime_add_sub_le_deliveryTime alg 0
              linarith
            have hsimp : Real.sqrt ((x - td) ^ 2 + y ^ 2) + 3 - td = 3 + Real.sqrt x := by
              dsimp only [td]
              rw [dist_worstFailTimeAd_outside hx hhalf, worstFailTimeAd_of_not_mem hhalf]
              set s := Real.sqrt x
              have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
              have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
              have hden : 0 < 2 * (x + s) := by positivity
              field_simp [hden.ne']
              rw [← hs_sq]
              ring
            have hopt0 : optTime x y 0 = Real.sqrt (x ^ 2 + y ^ 2) + 1 := by
              rw [optTime_eq_max]
              simp only [sub_zero]
              exact max_eq_right (by linarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2)])
            have hcr_le : competitiveRatio (algAd x y hx) ≤ crAt alg 0 := by
              rw [competitiveRatio_algAd_of_not_mem_halfDisk hD hx hhalf, crAt_eq_div, hopt0]
              exact (case3b_ineq hD hx).trans
                (div_le_div_of_nonneg_right (by linarith) (by positivity))
            rw [crENN_eq_ofReal_competitiveRatio (algAd x y hx) (bddAbove_crAt_algAd hx)]
            exact (ENNReal.ofReal_le_ofReal hcr_le).trans
              (le_crENN_of_mem alg ⟨le_rfl, zero_le_one⟩)

/-! ### Lemma 4: Lower bound outside `D(1, 1)` -/

/-- Monotonicity helper for Lemma 4 Case 2b (`main.tex:753-754`):
when `(x, y) ∉ D(1, 1)`, `b ↦ (√((x - b)² + y²) + 3(1 - b)) / (√((x - b)² + y²) + 1 - b)`
is non-increasing on `[0, 1)`. -/
private theorem case2b_ratio_antitone {x y b₁ b₂ : ℝ}
    (hD : point x y ∉ openDisk 1 1) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ < 1) :
    (Real.sqrt ((x - b₂) ^ 2 + y ^ 2) + 3 * (1 - b₂)) /
        (Real.sqrt ((x - b₂) ^ 2 + y ^ 2) + 1 - b₂) ≤
      (Real.sqrt ((x - b₁) ^ 2 + y ^ 2) + 3 * (1 - b₁)) /
        (Real.sqrt ((x - b₁) ^ 2 + y ^ 2) + 1 - b₁) := by
  have hz₁_sq : 1 ≤ (x - 1) ^ 2 + y ^ 2 := by
    have h := (mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).not.mp hD
    push Not at h
    simpa using h
  set z₁ := Real.sqrt ((x - 1) ^ 2 + y ^ 2)
  have hz₁_ge : 1 ≤ z₁ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((x - 1) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hz₁_sq
  have hxm1_ge : -z₁ ≤ x - 1 := by
    have : (x - 1) ^ 2 ≤ z₁ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg y]
    nlinarith
  set u₁ := 1 - b₁
  set u₂ := 1 - b₂
  have hu₂_pos : 0 < u₂ := by linarith
  have hu₁_pos : 0 < u₁ := by linarith
  have hu_le : u₂ ≤ u₁ := by linarith
  have hu₁_le : u₁ ≤ 1 := by linarith
  -- Show `√((x - b₁)² + y²) / u₁ ≤ √((x - b₂)² + y²) / u₂` via squared difference.
  have hrat_sq : ((x - b₁) ^ 2 + y ^ 2) / u₁ ^ 2 ≤ ((x - b₂) ^ 2 + y ^ 2) / u₂ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (x - b₁) ^ 2 + y ^ 2 = z₁ ^ 2 + 2 * (x - 1) * u₁ + u₁ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; dsimp only [u₁]; ring
    have h2 : (x - b₂) ^ 2 + y ^ 2 = z₁ ^ 2 + 2 * (x - 1) * u₂ + u₂ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; dsimp only [u₂]; ring
    rw [h1, h2]
    have hdiff : (z₁ ^ 2 + 2 * (x - 1) * u₂ + u₂ ^ 2) * u₁ ^ 2 -
        (z₁ ^ 2 + 2 * (x - 1) * u₁ + u₁ ^ 2) * u₂ ^ 2 =
        (u₁ - u₂) * (z₁ ^ 2 * (u₁ + u₂) + 2 * (x - 1) * u₁ * u₂) := by ring
    have hinner : 0 ≤ z₁ ^ 2 * (u₁ + u₂) + 2 * (x - 1) * u₁ * u₂ := by
      have h1' : 2 * u₁ * u₂ ≤ u₁ + u₂ := by nlinarith
      have h2' : -z₁ * (2 * u₁ * u₂) ≤ 2 * (x - 1) * u₁ * u₂ := by
        nlinarith [mul_pos hu₁_pos hu₂_pos]
      have h3' : z₁ * (2 * u₁ * u₂) ≤ z₁ ^ 2 * (u₁ + u₂) := by
        have hA : z₁ * (2 * u₁ * u₂) ≤ z₁ * (u₁ + u₂) :=
          mul_le_mul_of_nonneg_left h1' (by linarith)
        have hB : z₁ * (u₁ + u₂) ≤ z₁ ^ 2 * (u₁ + u₂) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
        linarith
      linarith
    have hprod : 0 ≤ (u₁ - u₂) * (z₁ ^ 2 * (u₁ + u₂) + 2 * (x - 1) * u₁ * u₂) :=
      mul_nonneg (by linarith) hinner
    linarith
  set r₁ := Real.sqrt ((x - b₁) ^ 2 + y ^ 2)
  set r₂ := Real.sqrt ((x - b₂) ^ 2 + y ^ 2)
  have hrat : r₁ * u₂ ≤ r₂ * u₁ := by
    have hsq : (r₁ * u₂) ^ 2 ≤ (r₂ * u₁) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mp hrat_sq
    have h1_nn : 0 ≤ r₁ * u₂ := mul_nonneg (Real.sqrt_nonneg _) hu₂_pos.le
    have h2_nn : 0 ≤ r₂ * u₁ := mul_nonneg (Real.sqrt_nonneg _) hu₁_pos.le
    nlinarith
  have hD₁ : 0 < r₁ + u₁ := by positivity
  have hD₂ : 0 < r₂ + u₂ := by positivity
  rw [show Real.sqrt ((x - b₂) ^ 2 + y ^ 2) + 1 - b₂ = r₂ + u₂ by dsimp only [r₂, u₂]; ring,
    show Real.sqrt ((x - b₁) ^ 2 + y ^ 2) + 1 - b₁ = r₁ + u₁ by dsimp only [r₁, u₁]; ring,
    div_le_div_iff₀ hD₂ hD₁]
  dsimp only [r₁, r₂, u₁, u₂] at hrat ⊢
  nlinarith

/-- Outside `D(1, 1)` with `0 < y`, `t < dist (point x y) (point t 0)` for all `t ∈ [0, 1)`. -/
private theorem lt_dist_outside_pos_y {x y t : ℝ} (hy : 0 < y)
    (hD : point x y ∉ openDisk 1 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    t < dist (point x y) (point t 0) := by
  have hz₁ : 1 ≤ dist (point x y) (point 1 0) := by
    rw [dist_point, sub_zero]
    have h := (mem_openDisk_iff x y 1 1).not.mp hD
    push Not at h
    exact h
  have htri : dist (point x y) (point 1 0) ≤
      dist (point x y) (point t 0) + dist (point t 0) (point 1 0) :=
    dist_triangle _ _ _
  have ht1 : dist (point t 0) (point 1 0) = 1 - t := by
    rw [dist_point]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [ht.2])]; ring
  have hle : t ≤ dist (point x y) (point t 0) := by linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hd_sq : (x - t) ^ 2 + y ^ 2 = t ^ 2 := by
    have h1 := congrArg (· ^ 2) heq
    rw [dist_point, sub_zero, Real.sq_sqrt (by positivity)] at h1
    exact h1.symm
  have hz_sq : 1 ≤ (x - 1) ^ 2 + y ^ 2 := by
    have h := (mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).not.mp hD
    push Not at h
    simpa using h
  -- `(x - 1)² + y² ≥ 1` and `(x - t)² + y² = t²` with `t < 1` force `x ≤ 0`, hence
  -- `t² = (x - t)² + y² ≥ t² + y² > t²`, contradiction!
  have hx_nonpos : x ≤ 0 := by nlinarith [ht.2]
  nlinarith [ht.1, sq_pos_of_pos hy]

/-- Lemma 4: for any `(x, y) ∉ D(1, 1)` with `0 ≤ y`,
every unit-speed online algorithm `alg` satisfies `min(CR_{𝒜₁}, CR_{𝒜₀}) ≤ CR_{alg}`. -/
theorem min_crENN_algA1_algA0_le {x y : ℝ} (hy : 0 ≤ y)
    (hD : point x y ∉ openDisk 1 1) (alg : OnlineAlgorithm x y) :
    min (crENN (algA1 x y)) (crENN (algA0 x y)) ≤ crENN alg := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hsq : 1 ≤ (x - 1) ^ 2 + (0 : ℝ) ^ 2 := by
      have h := (mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).not.mp hD
      push Not at h
      simpa using h
    by_cases hx0 : x ≤ 0
    · apply le_trans (min_le_left _ _)
      have hcr1_one : crENN (algA1 x 0) = 1 := by
        apply le_antisymm _ (one_le_crENN (algA1 x 0))
        rw [← ENNReal.ofReal_one, crENN_le_ofReal_iff (algA1 x 0) zero_le_one]
        intro t ht
        rw [crAt_eq_div, deliveryTime_algA1_nonpos_axis hx0 ht,
          div_self (optTime_pos x 0 t).ne']
      rw [hcr1_one]
      exact one_le_crENN alg
    · push Not at hx0
      apply le_trans (min_le_right _ _)
      have hcr0_one : crENN (algA0 x 0) = 1 := by
        apply le_antisymm _ (one_le_crENN (algA0 x 0))
        rw [← ENNReal.ofReal_one, crENN_le_ofReal_iff (algA0 x 0) zero_le_one]
        intro t ht
        rw [crAt_eq_div, deliveryTime_algA0_nonneg_axis hx0.le ht,
          div_self (optTime_pos x 0 t).ne']
      rw [hcr0_one]
      exact one_le_crENN alg
  · -- For every `t ∈ [0, 1]`, `alg` meets the starter only after `t` (at `(t, 0)`).
    have hmeet_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t ≤ meetTime alg t ∧ alg.traj (meetTime alg t) = point t 0 := by
      intro t ht
      have hτ_nn := meetTime_nonneg alg ht
      have htr := traj_meetTime alg ht
      have hle : t ≤ meetTime alg t := by
        by_contra hlt
        push Not at hlt
        have hst : starterPos t (meetTime alg t) = point (meetTime alg t) 0 := by
          rw [starterPos_eq_point, min_eq_left hlt.le]
        rw [hst] at htr
        have h1 := dist_start_le_time alg hτ_nn
        rw [htr] at h1
        have h2 := lt_dist_outside_pos_y hy_pos hD ⟨hτ_nn, lt_of_lt_of_le hlt ht.2⟩
        linarith
      exact ⟨hle, by rw [htr, starterPos_eq_point, min_eq_right hle]⟩
    have h1_meet := hmeet_eq 1 ⟨zero_le_one, le_rfl⟩
    set τS := meetTime alg 0
    have hτS_nn : 0 ≤ τS := meetTime_nonneg alg ⟨le_rfl, zero_le_one⟩
    have hS_tr : alg.traj τS = starterStart := by
      have h := (hmeet_eq 0 ⟨le_rfl, zero_le_one⟩).2
      rwa [← starterStart_eq_point] at h
    set visitTSet : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ alg.traj τ = destination}
    have hT_cl : IsClosed visitTSet :=
      isClosed_Ici.inter (isClosed_eq alg.lipschitz.continuous continuous_const)
    have hT_ne : visitTSet.Nonempty :=
      ⟨meetTime alg 1, by linarith [h1_meet.1], by rw [h1_meet.2, destination_eq_point]⟩
    set τT := sInf visitTSet
    have hτT_mem : τT ∈ visitTSet := hT_cl.csInf_mem hT_ne ⟨0, fun _ h ↦ h.1⟩
    have hτT_le1 : τT ≤ meetTime alg 1 :=
      csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨by linarith [h1_meet.1], by rw [h1_meet.2, destination_eq_point]⟩
    by_cases hST : τS ≤ τT
    · -- Case 1: visits `S` before `T`.
      exact (min_le_right _ _).trans
        (crENN_algA0_le_of_visitS_le_visitT alg hy_pos hτS_nn hS_tr hST hτT_mem.2 hτT_le1)
    · -- Case 2: visits `T` before `S`.
      push Not at hST
      apply le_trans (min_le_left _ _)
      -- Let `b` be the minimum abscissa visited on `\overline{ST}` during `[0, τT]`.
      set K : Set ℝ := {τ : ℝ | τ ∈ Set.Icc 0 τT ∧ alg.traj τ ∈ segmentST}
      have hK_cl : IsClosed K :=
        isClosed_Icc.inter (isClosed_segmentST.preimage alg.lipschitz.continuous)
      have hK_cpt : IsCompact K := isCompact_Icc.of_isClosed_subset hK_cl (fun _ h ↦ h.1)
      have hK_ne : K.Nonempty :=
        ⟨τT, ⟨hτT_mem.1, le_rfl⟩, by
          rw [hτT_mem.2, destination_eq_point, point_mem_segmentST_iff]
          exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩⟩
      have hcont_fst : ContinuousOn (fun τ ↦ (alg.traj τ) 0) K :=
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp alg.lipschitz.continuous).continuousOn
      obtain ⟨τb, hτb_mem, hτb_min⟩ := hK_cpt.exists_isMinOn hK_ne hcont_fst
      set b := (alg.traj τb) 0
      have hb_seg := (mem_segmentST_iff (alg.traj τb)).mp hτb_mem.2
      have hτb_eq : alg.traj τb = point b 0 := (eq_point_iff (alg.traj τb) b 0).mpr ⟨rfl, hb_seg.2⟩
      have hb_pos : 0 < b := by
        refine lt_of_le_of_ne hb_seg.1.1 fun hb0 ↦ ?_
        have hS_at_τb : alg.traj τb = starterPos 0 τb := by
          rw [hτb_eq, ← hb0, starterPos_eq_point, min_eq_right hτb_mem.1.1]
        have hle := meetTime_le alg hτb_mem.1.1 hS_at_τb
        linarith [hτb_mem.1.2]
      set tstar := max (worstFailTimeA1 x y) 0
      have htstar_mem := max_worstFailTimeA1_mem_Icc hy_pos.le hD
      by_cases hbt : tstar < b
      · -- Case 2a: `b > tstar`.
        have hmt_gt : τT < meetTime alg tstar := by
          by_contra hle
          push Not at hle
          have hmemK : meetTime alg tstar ∈ K := by
            refine ⟨⟨meetTime_nonneg alg htstar_mem, hle⟩, ?_⟩
            rw [(hmeet_eq tstar htstar_mem).2, point_mem_segmentST_iff]
            exact ⟨htstar_mem, rfl⟩
          have hmin : (alg.traj τb) 0 ≤ (alg.traj (meetTime alg tstar)) 0 :=
            isMinOn_iff.mp hτb_min _ hmemK
          rw [(hmeet_eq tstar htstar_mem).2, point_zero] at hmin
          linarith
        have hτT_ge : Real.sqrt ((x - 1) ^ 2 + y ^ 2) ≤ τT := by
          have h := dist_start_le_time alg hτT_mem.1
          rwa [hτT_mem.2, dist_point_destination] at h
        have hT_tstar : 1 - tstar ≤ meetTime alg tstar - τT := by
          have h := dist_le_time_of_traj alg hmt_gt.le
          rw [hτT_mem.2, (hmeet_eq tstar htstar_mem).2, destination_eq_point, dist_point] at h
          have hd1 : Real.sqrt ((1 - tstar) ^ 2 + (0 - 0) ^ 2) = 1 - tstar := by
            simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
            exact Real.sqrt_sq (by linarith [htstar_mem.2])
          linarith
        have hdel : Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - tstar) ≤ deliveryTime alg tstar := by
          have hm := meetTime_add_sub_le_deliveryTime alg tstar
          linarith
        have hcr_le : competitiveRatio (algA1 x y) ≤ crAt alg tstar := by
          rw [competitiveRatio_algA1 hy_pos.le hD, crAt_eq_div, crAt_eq_div,
            deliveryTime_algA1_eq_outside hD (Or.inl hy_pos.ne') htstar_mem]
          exact div_le_div_of_nonneg_right hdel (optTime_pos x y tstar).le
        rw [crENN_eq_ofReal_competitiveRatio (algA1 x y) (bddAbove_crAt_algA1 x y)]
        exact (ENNReal.ofReal_le_ofReal hcr_le).trans (le_crENN_of_mem alg htstar_mem)
      · -- Case 2b: `b ≤ tstar`.
        push Not at hbt
        have htstar_lt1 : tstar < 1 := by
          have ht1_lt := worstFailTimeA1_lt_one hy_pos.le hD
          exact max_lt ht1_lt zero_lt_one
        set N := Real.sqrt ((x - b) ^ 2 + y ^ 2) + 3 * (1 - b)
        set D := Real.sqrt ((x - b) ^ 2 + y ^ 2) + 1 - b
        have hD_pos : 0 < D := by
          have : 0 < 1 - b := by linarith
          linarith [Real.sqrt_nonneg ((x - b) ^ 2 + y ^ 2)]
        have hN_nn : 0 ≤ N := by
          have : 0 < 1 - b := by linarith
          linarith [Real.sqrt_nonneg ((x - b) ^ 2 + y ^ 2)]
        -- Step 1: `ENNReal.ofReal (N / D) ≤ crENN alg` via `t = b - ε` as `ε → 0⁺`.
        have hND_le_alg : ENNReal.ofReal (N / D) ≤ crENN alg := by
          by_cases htop : crENN alg = ⊤
          · rw [htop]; exact le_top
          · set c := (crENN alg).toReal
            have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
            have hc_eq : crENN alg = ENNReal.ofReal c := (ENNReal.ofReal_toReal htop).symm
            rw [hc_eq]
            apply ENNReal.ofReal_le_ofReal
            by_contra hlt
            push Not at hlt
            have hc_pos : 0 < c := by
              have h1 := ENNReal.toReal_mono htop (one_le_crENN alg)
              simp only [ENNReal.toReal_one] at h1
              linarith
            have hgap : 0 < N - c * D := by
              have := (lt_div_iff₀ hD_pos).mp hlt
              linarith
            set ε := min (b / 2) ((N - c * D) / (4 * c))
            have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith))
            have hε_lt_b : ε < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
            have hε_small : 2 * c * ε < N - c * D := by
              have h1 : ε ≤ (N - c * D) / (4 * c) := min_le_right _ _
              have h2 : ε * (4 * c) ≤ N - c * D := (le_div_iff₀ (by positivity)).mp h1
              nlinarith
            set tε := b - ε
            have htε_mem : tε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
            have hmt_gt : τT < meetTime alg tε := by
              by_contra hle
              push Not at hle
              have hmemK : meetTime alg tε ∈ K := by
                refine ⟨⟨meetTime_nonneg alg htε_mem, hle⟩, ?_⟩
                rw [(hmeet_eq tε htε_mem).2, point_mem_segmentST_iff]
                exact ⟨htε_mem, rfl⟩
              have hmin : (alg.traj τb) 0 ≤ (alg.traj (meetTime alg tε)) 0 :=
                isMinOn_iff.mp hτb_min _ hmemK
              rw [(hmeet_eq tε htε_mem).2, point_zero] at hmin
              linarith
            have h1 : Real.sqrt ((x - b) ^ 2 + y ^ 2) ≤ τb := by
              have h := dist_start_le_time alg hτb_mem.1.1
              rw [hτb_eq, dist_point] at h
              simpa only [sub_zero] using h
            have h2 : 1 - b ≤ τT - τb := by
              have h := dist_le_time_of_traj alg hτb_mem.1.2
              rw [hτb_eq, hτT_mem.2, destination_eq_point, dist_point] at h
              have hd1 : Real.sqrt ((b - 1) ^ 2 + (0 - 0) ^ 2) = 1 - b := by
                simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                  add_zero]
                rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]; ring
              linarith
            have h3 : 1 - tε ≤ meetTime alg tε - τT := by
              have h := dist_le_time_of_traj alg hmt_gt.le
              rw [hτT_mem.2, (hmeet_eq tε htε_mem).2, destination_eq_point, dist_point] at h
              have hd2 : Real.sqrt ((1 - tε) ^ 2 + (0 - 0) ^ 2) = 1 - tε := by
                simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                  add_zero]
                exact Real.sqrt_sq (by linarith [htε_mem.2])
              linarith
            have hdel_lb : N ≤ deliveryTime alg tε := by
              have hm := meetTime_add_sub_le_deliveryTime alg tε
              linarith
            have hopt_ub : optTime x y tε ≤ D + 2 * ε := by
              rw [optTime_eq_of_not_mem_openDisk hD htε_mem]
              have htri : dist (point x y) (point tε 0) ≤
                  dist (point x y) (point b 0) + dist (point b 0) (point tε 0) :=
                dist_triangle _ _ _
              rw [dist_point, dist_point, dist_point] at htri
              have hbtε : Real.sqrt ((b - tε) ^ 2 + (0 - 0) ^ 2) = ε := by
                simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                  add_zero]
                rw [show b - tε = ε by dsimp only [tε]; ring, Real.sqrt_sq hε_pos.le]
              rw [hbtε] at htri
              simp only [sub_zero] at htri
              linarith
            have hcr_le_c : crAt alg tε ≤ c :=
              (crENN_le_ofReal_iff alg hc_nn).mp (le_of_eq hc_eq) tε htε_mem
            rw [crAt_eq_div, div_le_iff₀ (optTime_pos x y tε)] at hcr_le_c
            nlinarith
        -- Step 2: `competitiveRatio (algA1 x y) ≤ N / D` by monotonicity + triangle inequality.
        have hcr1_le_ND : competitiveRatio (algA1 x y) ≤ N / D := by
          rw [competitiveRatio_algA1 hy_pos.le hD, crAt_eq_div,
            deliveryTime_algA1_eq_outside hD (Or.inl hy_pos.ne') htstar_mem,
            optTime_eq_of_not_mem_openDisk hD htstar_mem]
          have htri : Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - tstar) ≤
              Real.sqrt ((x - tstar) ^ 2 + y ^ 2) + 3 * (1 - tstar) := by
            have h := dist_triangle (point x y) (point tstar 0) (point 1 0)
            rw [dist_point, dist_point, dist_point] at h
            have ht1 : Real.sqrt ((tstar - 1) ^ 2 + (0 - 0) ^ 2) = 1 - tstar := by
              simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                add_zero]
              rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [htstar_lt1])]; ring
            rw [ht1] at h
            simp only [sub_zero] at h
            linarith
          have hDt_pos : 0 < Real.sqrt ((x - tstar) ^ 2 + y ^ 2) + 1 - tstar := by
            rw [← optTime_eq_of_not_mem_openDisk hD htstar_mem]
            exact optTime_pos x y tstar
          exact (div_le_div_of_nonneg_right htri hDt_pos.le).trans
            (case2b_ratio_antitone hD hb_pos.le hbt htstar_lt1)
        rw [crENN_eq_ofReal_competitiveRatio (algA1 x y) (bddAbove_crAt_algA1 x y)]
        exact (ENNReal.ofReal_le_ofReal hcr1_le_ND).trans hND_le_alg

/-! ### Theorem 4 (Optimality of Algorithm 1) and Lemma 1 -/

/-- Theorem 4 (`main.tex:761-763`): Algorithm 1 (`algHybrid`) is optimal over all unit-speed
online algorithms for every starting position `(x, y)` with `0 ≤ y`. -/
theorem algHybrid_optimal {x y : ℝ} (hy : 0 ≤ y) (alg : OnlineAlgorithm x y) :
    crENN (algHybrid x y) ≤ crENN alg := by
  by_cases hout : (x - 1) ^ 2 + y ^ 2 > 1
  · rw [crENN_algHybrid_outside hout]
    have hnotOpen : point x y ∉ openDisk 1 1 := by
      rw [mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]
      linarith
    rw [min_comm]
    exact min_crENN_algA1_algA0_le hy hnotOpen alg
  · push Not at hout
    have hD : point x y ∈ closedDisk 1 1 :=
      (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr (by linarith)
    by_cases hx : 0 < x
    · rw [crENN_algHybrid_inside hout hx, min_comm]
      exact min_crENN_algAd_algA0_le hy hD hx alg
    · push Not at hx
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg y]
      subst hx0; subst hy0
      rw [crENN_eq_one_at_origin (algHybrid 0 0)]
      exact one_le_crENN alg

/-- Real-valued form of Theorem 4 for any online algorithm with bounded competitive ratio. -/
theorem competitiveRatio_algHybrid_le {x y : ℝ} (hy : 0 ≤ y) (alg : OnlineAlgorithm x y)
    (hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1)) :
    competitiveRatio (algHybrid x y) ≤ competitiveRatio alg :=
  competitiveRatio_le_of_crENN_le (bddAbove_crAt_algHybrid x y) hbdd (algHybrid_optimal hy alg)

/-- Real-valued form of Lemma 3 for bounded-ratio algorithms. -/
theorem min_competitiveRatio_algAd_algA0_le {x y : ℝ} (hy : 0 ≤ y)
    (hD : point x y ∈ closedDisk 1 1) (hx : 0 < x) (alg : OnlineAlgorithm x y)
    (hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1)) :
    min (competitiveRatio (algAd x y hx)) (competitiveRatio (algA0 x y)) ≤
      competitiveRatio alg := by
  have h := min_crENN_algAd_algA0_le hy hD hx alg
  rcases le_total (crENN (algAd x y hx)) (crENN (algA0 x y)) with hle | hle
  · rw [min_eq_left hle] at h
    exact (min_le_left _ _).trans
      (competitiveRatio_le_of_crENN_le (bddAbove_crAt_algAd hx) hbdd h)
  · rw [min_eq_right hle] at h
    exact (min_le_right _ _).trans
      (competitiveRatio_le_of_crENN_le (bddAbove_crAt_algA0 x y) hbdd h)

/-- Real-valued form of Lemma 4 for bounded-ratio algorithms. -/
theorem min_competitiveRatio_algA1_algA0_le {x y : ℝ} (hy : 0 ≤ y)
    (hD : point x y ∉ openDisk 1 1) (alg : OnlineAlgorithm x y)
    (hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1)) :
    min (competitiveRatio (algA1 x y)) (competitiveRatio (algA0 x y)) ≤
      competitiveRatio alg := by
  have h := min_crENN_algA1_algA0_le hy hD alg
  rcases le_total (crENN (algA1 x y)) (crENN (algA0 x y)) with hle | hle
  · rw [min_eq_left hle] at h
    exact (min_le_left _ _).trans
      (competitiveRatio_le_of_crENN_le (bddAbove_crAt_algA1 x y) hbdd h)
  · rw [min_eq_right hle] at h
    exact (min_le_right _ _).trans
      (competitiveRatio_le_of_crENN_le (bddAbove_crAt_algA0 x y) hbdd h)

/-- Lemma 1: for every starting position `(x, y)` with `0 ≤ y`,
there exists an online algorithm with optimal competitive ratio that moves directly from
`P = (x, y)` to a point `M = (m, 0) ∈ \overline{ST}` and remains in `\overline{ST}`
thereafter. -/
theorem exists_optimal_directSegmentAlg {x y : ℝ} (hy : 0 ≤ y) :
    ∃ alg : OnlineAlgorithm x y,
      IsDirectSegmentAlg alg ∧ ∀ other : OnlineAlgorithm x y, crENN alg ≤ crENN other :=
  ⟨algHybrid x y, isDirectSegmentAlg_algHybrid x y, fun other ↦ algHybrid_optimal hy other⟩

/-! ### Section 4 (Decision Regions and Bang-Bang Curve) & Section 5 (Global Upper Bound 3) -/

/-- Decision region `Z_{𝒜₀}` where Algorithm 1 executes `𝒜₀` (`main.tex:802`). -/
def regionA0 : Set (ℝ × ℝ) :=
  {p | ((p.1 - 1) ^ 2 + p.2 ^ 2 > 1 ∧ crENN (algA0 p.1 p.2) ≤ crENN (algA1 p.1 p.2)) ∨
    ((p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 ∧
      ∀ hx : 0 < p.1, crENN (algA0 p.1 p.2) ≤ crENN (algAd p.1 p.2 hx))}

/-- Decision region `Z_{𝒜₁}` where Algorithm 1 executes `𝒜₁` (`main.tex:803`). -/
def regionA1 : Set (ℝ × ℝ) :=
  {p | (p.1 - 1) ^ 2 + p.2 ^ 2 > 1 ∧ crENN (algA1 p.1 p.2) < crENN (algA0 p.1 p.2)}

/-- Decision region `Z_{𝒜_d}` where Algorithm 1 executes `𝒜_d` (`main.tex:804`). -/
def regionAd : Set (ℝ × ℝ) :=
  {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 ∧
    ∃ hx : 0 < p.1, crENN (algAd p.1 p.2 hx) < crENN (algA0 p.1 p.2)}

/-- The decision regions `Z_{𝒜₀}`, `Z_{𝒜₁}`, and `Z_{𝒜_d}` are pairwise disjoint
(`main.tex:806`). -/
theorem regions_pairwise_disjoint :
    Disjoint regionA0 regionA1 ∧ Disjoint regionA0 regionAd ∧ Disjoint regionA1 regionAd := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro p (⟨_, hle⟩ | ⟨hin, _⟩) ⟨hout, hlt⟩
    · exact not_lt_of_ge hle hlt
    · linarith
  · rintro p (⟨hout, _⟩ | ⟨_, hle⟩) ⟨hin, hx, hlt⟩
    · linarith
    · exact not_lt_of_ge (hle hx) hlt
  · rintro p ⟨hout, _⟩ ⟨hin, _, _⟩
    linarith

/-- The decision regions `Z_{𝒜₀}`, `Z_{𝒜₁}`, and `Z_{𝒜_d}` cover the entire plane
(`main.tex:806`). -/
theorem regions_union_univ : regionA0 ∪ regionA1 ∪ regionAd = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_univ, iff_true, regionA0, regionA1, regionAd, Set.mem_ofPred_eq]
  by_cases hout : (x - 1) ^ 2 + y ^ 2 > 1
  · rcases le_or_gt (crENN (algA0 x y)) (crENN (algA1 x y)) with hle | hlt
    · exact Or.inl (Or.inl (Or.inl ⟨hout, hle⟩))
    · exact Or.inl (Or.inr ⟨hout, hlt⟩)
  · push Not at hout
    by_cases hx : 0 < x
    · rcases le_or_gt (crENN (algA0 x y)) (crENN (algAd x y hx)) with hle | hlt
      · exact Or.inl (Or.inl (Or.inr ⟨hout, fun _ ↦ hle⟩))
      · exact Or.inr ⟨hout, hx, hlt⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hout, fun h ↦ absurd h hx⟩))

/-- Closed-form equation of the bang-bang separating curve between `Z_{𝒜₀}` and `Z_{𝒜₁}`
outside the `t₁ > 0` region (`main.tex:828-843`): when `0 < x`, `0 ≤ y`, `(x, y) ∉ D(1, 1)`,
and `CR_{𝒜₁}(0) = CR_{𝒜₀}`, then `y = √(1 - 4x + 2x² + 4x³ - 3x⁴) / (2x)`. -/
theorem bangBangCurve_eq {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hD : point x y ∉ openDisk 1 1)
    (heq : (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2) / (Real.sqrt (x ^ 2 + y ^ 2) + 1) =
      (Real.sqrt (x ^ 2 + y ^ 2) + 1) / Real.sqrt ((x - 1) ^ 2 + y ^ 2)) :
    y = Real.sqrt (1 - 4 * x + 2 * x ^ 2 + 4 * x ^ 3 - 3 * x ^ 4) / (2 * x) := by
  set z₁ := Real.sqrt ((x - 1) ^ 2 + y ^ 2)
  set r₀ := Real.sqrt (x ^ 2 + y ^ 2)
  have hz₁_ge : 1 ≤ z₁ := by
    have h := (mem_openDisk_iff x y 1 1).not.mp hD
    push Not at h; exact h
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le zero_lt_one hz₁_ge
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hz₁_sq : z₁ ^ 2 = (x - 1) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hr₀_sq : r₀ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hcross : (z₁ + 2) * z₁ = (r₀ + 1) ^ 2 := by
    have h := (div_eq_div_iff (by positivity : r₀ + 1 ≠ 0) hz₁_pos.ne').mp heq
    linarith
  have hlin : z₁ = r₀ + x := by
    nlinarith [hz₁_sq, hr₀_sq, hcross]
  have h2xr : 2 * x * r₀ = 1 - 2 * x - x ^ 2 := by
    have hsq := congrArg (· ^ 2) hlin
    nlinarith [hz₁_sq, hr₀_sq, hsq]
  have h4x2y2 : (2 * x * y) ^ 2 = 1 - 4 * x + 2 * x ^ 2 + 4 * x ^ 3 - 3 * x ^ 4 := by
    have h1 : (2 * x * r₀) ^ 2 = 4 * x ^ 2 * (x ^ 2 + y ^ 2) := by
      rw [mul_pow, hr₀_sq]; ring
    have h2 : (2 * x * r₀) ^ 2 = (1 - 2 * x - x ^ 2) ^ 2 := congrArg (· ^ 2) h2xr
    nlinarith
  have hsqrt : Real.sqrt (1 - 4 * x + 2 * x ^ 2 + 4 * x ^ 3 - 3 * x ^ 4) = 2 * x * y := by
    rw [← h4x2y2, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  field_simp [hx.ne']

/-- Global upper bound `CR_{𝒜₀} ≤ 3` over the entire plane (`main.tex:850`). -/
theorem crENN_algA0_le_three (x y : ℝ) : crENN (algA0 x y) ≤ 3 := by
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
    crENN_le_ofReal_iff (algA0 x y) (by norm_num)]
  intro t ht
  rw [crAt_eq_div, div_le_iff₀ (optTime_pos x y t)]
  have htri : dist (point x y) starterStart ≤
      dist (point x y) (point t 0) + dist (point t 0) starterStart :=
    dist_triangle _ _ _
  rw [dist_point_starterStart, dist_point, starterStart_eq_point, dist_point] at htri
  have ht0 : Real.sqrt ((t - 0) ^ 2 + (0 - 0) ^ 2) = t := by
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq ht.1
  rw [ht0] at htri
  simp only [sub_zero] at htri
  have hdel := deliveryTime_algA0_le x y ht
  have hopt1 := one_le_optTime x y t
  have hopt2 := dist_add_le_optTime x y t
  linarith [ht.2]

/-- Global upper bound `CR_{𝒜₁} ≤ 3` over the entire plane (`main.tex:850`). -/
theorem crENN_algA1_le_three (x y : ℝ) : crENN (algA1 x y) ≤ 3 := by
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
    crENN_le_ofReal_iff (algA1 x y) (by norm_num)]
  intro t ht
  rw [crAt_eq_div, div_le_iff₀ (optTime_pos x y t)]
  have htri : dist (point x y) destination ≤
      dist (point x y) (point t 0) + dist (point t 0) destination :=
    dist_triangle _ _ _
  rw [dist_point_destination, dist_point, destination_eq_point, dist_point] at htri
  have ht1 : Real.sqrt ((t - 1) ^ 2 + (0 - 0) ^ 2) = 1 - t := by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [ht.2])]; ring
  rw [ht1] at htri
  simp only [sub_zero] at htri
  have hdel := deliveryTime_algA1_le x y ht
  have hopt1 := one_le_optTime x y t
  have hopt2 := dist_add_le_optTime x y t
  have hmax : max 1 (Real.sqrt ((x - 1) ^ 2 + y ^ 2) + 2 * (1 - t)) ≤ 3 * optTime x y t :=
    max_le (by linarith) (by linarith [ht.1])
  linarith

/-- Global upper bound `CR_{Hybrid} ≤ 3` over the entire plane (`main.tex:850`). -/
theorem crENN_algHybrid_le_three {x y : ℝ} (hy : 0 ≤ y) : crENN (algHybrid x y) ≤ 3 :=
  (algHybrid_optimal hy (algA0 x y)).trans (crENN_algA0_le_three x y)

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

/-- Non-degenerate witness inside `\overline{D}(1/2, 1/2)` at `P = (1/2, 1/2)`
(with `0 < x, 0 < y`), inhabiting Lemma 2, Theorem 1, Theorem 3, Lemma 3, and Theorem 4. -/
theorem witness_halfDisk_boundary :
    (0 : ℝ) < 1 / 2 ∧
      point (1 / 2) (1 / 2) ∈ closedDisk (1 / 2) (1 / 2) ∧
      point (1 / 2) (1 / 2) ∈ closedDisk 1 1 ∧
      competitiveRatio (algAd (1 / 2) (1 / 2) (by norm_num)) =
        ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 + 1 / 2) /
          ((1 / 2) * (1 + Real.sqrt ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2))) ∧
      crENN (algAd (1 / 2) (1 / 2) (by norm_num)) ≤ crENN (algA1 (1 / 2) (1 / 2)) := by
  have hhalf : point (1 / 2) (1 / 2) ∈ closedDisk (1 / 2) (1 / 2) := by
    rw [mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hD : point (1 / 2) (1 / 2) ∈ closedDisk 1 1 := by
    rw [mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  exact ⟨by norm_num, hhalf, hD,
    competitiveRatio_algAd_of_mem_halfDisk hD (by norm_num) hhalf,
    (crENN_algAd_le_crENN_algA1_iff (by norm_num) (by norm_num)).mpr hD⟩

/-- Non-degenerate witness in `\overline{D}(1, 1) \ \overline{D}(1/2, 1/2)` at `P = (1, 1)`
(also on `∂D(1, 1)`), inhabiting both Theorem 2 (`x = 1`) and Theorem 3 (second branch),
where `CR_{𝒜_d} = CR_{𝒜₁} = 5/4`. -/
theorem witness_disk_boundary_one_one :
    (0 : ℝ) < 1 ∧
      point 1 1 ∈ closedDisk 1 1 ∧
      point 1 1 ∉ closedDisk (1 / 2) (1 / 2) ∧
      point 1 1 ∉ openDisk 1 1 ∧
      competitiveRatio (algAd 1 1 zero_lt_one) = 5 / 4 ∧
      competitiveRatio (algA1 1 1) = 5 / 4 := by
  have hD : point 1 1 ∈ closedDisk 1 1 := by
    rw [mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hnotHalf : point 1 1 ∉ closedDisk (1 / 2) (1 / 2) := by
    rw [mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hnotOpen : point 1 1 ∉ openDisk 1 1 := by
    rw [mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hAd : competitiveRatio (algAd 1 1 zero_lt_one) = 5 / 4 := by
    rw [competitiveRatio_algAd_of_not_mem_halfDisk hD zero_lt_one hnotHalf, Real.sqrt_one]
    norm_num
  have hA1 : competitiveRatio (algA1 1 1) = 5 / 4 := by
    rw [competitiveRatio_algA1 zero_le_one hnotOpen]
    have ht1 : worstFailTimeA1 1 1 = 1 / 4 := by
      rw [worstFailTimeA1_one]
      norm_num
    rw [ht1, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), crAt_eq_div,
      deliveryTime_algA1_eq_outside hnotOpen (Or.inl one_ne_zero) ⟨by norm_num, by norm_num⟩,
      optTime_eq_of_not_mem_openDisk hnotOpen ⟨by norm_num, by norm_num⟩]
    have hs1 : Real.sqrt ((1 - 1 : ℝ) ^ 2 + 1 ^ 2) = 1 := by
      rw [show (1 - 1 : ℝ) ^ 2 + 1 ^ 2 = 1 ^ 2 by ring, Real.sqrt_sq zero_le_one]
    have hs2 : Real.sqrt ((1 - 1 / 4 : ℝ) ^ 2 + 1 ^ 2) = 5 / 4 := by
      rw [show (1 - 1 / 4 : ℝ) ^ 2 + 1 ^ 2 = (5 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hs1, hs2]
    norm_num
  exact ⟨zero_lt_one, hD, hnotHalf, hnotOpen, hAd, hA1⟩

/-- Non-degenerate witness outside `\overline{D}(1, 1)` with `x ≠ 1` at `P = (2, 1)`,
inhabiting Lemma 2 (strict inequality `CR_{𝒜₁} < CR_{𝒜_d}`), Theorem 1, Theorem 2, Lemma 4,
and Theorem 4. -/
theorem witness_outside_two_one :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
      point 2 1 ∉ closedDisk 1 1 ∧
      point 2 1 ∉ openDisk 1 1 ∧
      crENN (algA1 2 1) < crENN (algAd 2 1 (by norm_num)) ∧
      crENN (algHybrid 2 1) ≤ crENN (algA0 2 1) ∧
      crENN (algHybrid 2 1) ≤ crENN (algA1 2 1) := by
  have hnotD : point 2 1 ∉ closedDisk 1 1 := by
    rw [mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hnotOpen : point 2 1 ∉ openDisk 1 1 := by
    rw [mem_openDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hlt : crENN (algA1 2 1) < crENN (algAd 2 1 (by norm_num)) := by
    have hnotle := (crENN_algAd_le_crENN_algA1_iff (x := 2) (y := 1)
      (by norm_num) zero_lt_one).not.mpr hnotD
    exact lt_of_not_ge hnotle
  exact ⟨by norm_num, zero_lt_one, hnotD, hnotOpen, hlt,
    algHybrid_optimal zero_le_one (algA0 2 1),
    algHybrid_optimal zero_le_one (algA1 2 1)⟩

end Papers.arxiv_2404_17711
