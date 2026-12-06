module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270,
   https://arxiv.org/abs/2403.05270, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05270.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tightness Construction of `2n - 2` Lenses for All `n ≥ 4`

Formalizes the tightness construction of Theorem 1 (`\label{theorem:lenses}`, Section 1
lines 150–162 & Figure `\ref{fig:tight}`) of Rom Pinchasi, *"A note on lenses in arrangements of
pairwise intersecting circles in the plane"* (`arXiv:2403.05270`):

For every `n ≥ 4`, `tightFamily n` consists of two large symmetric circles `tightBigLeft n`,
`tightBigRight n` and `n - 2` smaller circles `tightSmall n k` (`0 ≤ k < n - 2`) arranged
vertically in their upper parabolic gap, forming an `n`-circle pairwise intersecting family with
at least `2n - 2` lenses.

## Main declarations

* `Papers.arxiv_2403_05270.tightFamily`
* `Papers.arxiv_2403_05270.tightFamily_card`
* `Papers.arxiv_2403_05270.isPairwiseIntersecting_tightFamily`
* `Papers.arxiv_2403_05270.two_mul_sub_two_le_lensCount_tightFamily`

## Source correspondence

* `lenses_int_circles.tex` (Section 1, lines 150–162,
  Figure `\ref{fig:tight}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-! ### 3. Tightness Construction for All `n ≥ 4` (Theorem 1, Figure `\ref{fig:tight}`) -/

private noncomputable def tightScale (n : ℕ) : ℝ := 100 * ((n - 2 : ℕ) : ℝ)

private noncomputable def tightR (n : ℕ) : ℝ := tightScale n ^ 2

private noncomputable def tightBigLeft (n : ℕ) : Circle where
  center := !₂[-tightR n, 0]
  radius := tightR n + 1 / (2 * tightR n)

private noncomputable def tightBigRight (n : ℕ) : Circle where
  center := !₂[tightR n, 0]
  radius := tightR n + 1 / (2 * tightR n)

private noncomputable def tightSmallY (n k : ℕ) : ℝ :=
  2 * tightScale n + (k : ℝ) / (2 * ((n - 2 : ℕ) : ℝ))

private noncomputable def tightSmall (n k : ℕ) : Circle where
  center := !₂[0, tightSmallY n k]
  radius := (tightSmallY n k ^ 2 - 1) / (2 * tightR n)

/-- Explicit rational-parameter family of `n` pairwise intersecting circles realizing `2n - 2`
lenses for every `n ≥ 4`: two large symmetric circles `tightBigLeft n`, `tightBigRight n` and
`n - 2` smaller circles `tightSmall n k` (`0 ≤ k < n - 2`) placed vertically in their upper
parabolic gap. -/
noncomputable def tightFamily (n : ℕ) : Finset Circle :=
  let _ := Classical.decEq Circle
  insert (tightBigLeft n) (insert (tightBigRight n) ((Finset.range (n - 2)).image (tightSmall n)))

private lemma tightScale_ge {n : ℕ} (hn : 4 ≤ n) : 200 ≤ tightScale n := by
  dsimp [tightScale]
  have hm : (2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 2)
  linarith

private lemma tightR_ge {n : ℕ} (hn : 4 ≤ n) : 40000 ≤ tightR n := by
  dsimp [tightR]; have hS := tightScale_ge hn; nlinarith

private lemma tightSmallY_bounds {n k : ℕ} (hk : k < n - 2) :
    2 * tightScale n ≤ tightSmallY n k ∧ tightSmallY n k < 2 * tightScale n + 1 / 2 := by
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
  have hk_lt : (k : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hk
  dsimp [tightSmallY]
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) / (2 * ((n - 2 : ℕ) : ℝ)) :=
    div_nonneg (Nat.cast_nonneg k) (by positivity)
  refine ⟨by linarith, ?_⟩
  have hdiv : (k : ℝ) / (2 * ((n - 2 : ℕ) : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma tightSmall_radius_bounds {n k : ℕ} (hn : 4 ≤ n) (hk : k < n - 2) :
    3 / 2 < (tightSmall n k).radius ∧ (tightSmall n k).radius < 5 / 2 := by
  have hS := tightScale_ge hn
  have hR : tightR n = tightScale n ^ 2 := rfl
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  obtain ⟨hy_lo, hy_hi⟩ := tightSmallY_bounds hk
  dsimp [tightSmall]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; rw [hR]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; rw [hR]; nlinarith

private lemma tightBigRight_closedBall_ineq {n : ℕ} (hn : 4 ≤ n) {p : Plane}
    (hp : p ∈ Metric.closedBall (tightBigRight n).center (tightBigRight n).radius) :
    p 0 ^ 2 + p 1 ^ 2 - 2 * tightR n * p 0 ≤ 1 + 1 / (4 * tightR n ^ 2) := by
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  have hR_ne : tightR n ≠ 0 := ne_of_gt hR_pos
  rw [Metric.mem_closedBall] at hp
  have hsq : dist p (tightBigRight n).center ^ 2 ≤ (tightBigRight n).radius ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hp 2
  have hd : dist p (tightBigRight n).center ^ 2 = (p 0 - tightR n) ^ 2 + p 1 ^ 2 := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, tightBigRight, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
  have hr : (tightBigRight n).radius ^ 2 = tightR n ^ 2 + 1 + 1 / (4 * tightR n ^ 2) := by
    dsimp [tightBigRight]; field_simp [hR_ne]; ring
  rw [hd, hr] at hsq; linarith

private lemma tightBigLeft_closedBall_ineq {n : ℕ} (hn : 4 ≤ n) {p : Plane}
    (hp : p ∈ Metric.closedBall (tightBigLeft n).center (tightBigLeft n).radius) :
    p 0 ^ 2 + p 1 ^ 2 + 2 * tightR n * p 0 ≤ 1 + 1 / (4 * tightR n ^ 2) := by
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  have hR_ne : tightR n ≠ 0 := ne_of_gt hR_pos
  rw [Metric.mem_closedBall] at hp
  have hsq : dist p (tightBigLeft n).center ^ 2 ≤ (tightBigLeft n).radius ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hp 2
  have hd : dist p (tightBigLeft n).center ^ 2 = (p 0 + tightR n) ^ 2 + p 1 ^ 2 := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, tightBigLeft, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
  have hr : (tightBigLeft n).radius ^ 2 = tightR n ^ 2 + 1 + 1 / (4 * tightR n ^ 2) := by
    dsimp [tightBigLeft]; field_simp [hR_ne]; ring
  rw [hd, hr] at hsq; linarith

private lemma tightSmall_closedBall_ineq {n k : ℕ} {p : Plane}
    (hp : p ∈ Metric.closedBall (tightSmall n k).center (tightSmall n k).radius) :
    p 0 ^ 2 + (p 1 - tightSmallY n k) ^ 2 ≤ (tightSmall n k).radius ^ 2 := by
  rw [Metric.mem_closedBall] at hp
  have hsq : dist p (tightSmall n k).center ^ 2 ≤ (tightSmall n k).radius ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hp 2
  have hd : dist p (tightSmall n k).center ^ 2 = p 0 ^ 2 + (p 1 - tightSmallY n k) ^ 2 := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, tightSmall, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
  rwa [hd] at hsq

/-- Key vertical localization lemma: every point `p` in
`closedBall (tightBigRight n) ∩ closedBall (tightSmall n k)` satisfies `1 < p 0` and
`tightSmallY n k - 9 / tightScale n ≤ p 1 ≤ tightSmallY n k`. -/
private lemma tightBigRight_small_y_interval {n k : ℕ} (hn : 4 ≤ n) (hk : k < n - 2) {p : Plane}
    (hpB : p ∈ Metric.closedBall (tightBigRight n).center (tightBigRight n).radius)
    (hpS : p ∈ Metric.closedBall (tightSmall n k).center (tightSmall n k).radius) :
    1 < p 0 ∧ tightSmallY n k - 9 / tightScale n ≤ p 1 ∧ p 1 ≤ tightSmallY n k := by
  have hS := tightScale_ge hn
  have hR_ge := tightR_ge hn
  have hR_eq : tightR n = tightScale n ^ 2 := rfl
  have hR_pos : 0 < tightR n := by linarith
  have hS_pos : 0 < tightScale n := by linarith
  obtain ⟨hy_lo, hy_hi⟩ := tightSmallY_bounds hk
  obtain ⟨hr_lo, hr_hi⟩ := tightSmall_radius_bounds hn hk
  have hB := tightBigRight_closedBall_ineq hn hpB
  have hSk := tightSmall_closedBall_ineq hpS
  set yk := tightSmallY n k
  set rk := (tightSmall n k).radius
  have hrk_sq : rk ^ 2 < (5 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hr_hi (by linarith) (by norm_num)
  have habs_p1 : |p 1 - yk| < 5 / 2 := by
    have hsq : (p 1 - yk) ^ 2 < (5 / 2 : ℝ) ^ 2 := by linarith [sq_nonneg (p 0)]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] using sq_lt_sq.mp hsq
  have hp1_lo : yk - 5 / 2 < p 1 := by linarith [(abs_lt.mp habs_p1).1]
  have hp1_pos : 0 < p 1 := by linarith
  have h1_4R2 : 1 / (4 * tightR n ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 1 < tightR n ^ 2 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have hp1_sq_gt : 3 * tightR n < p 1 ^ 2 := by
    have hp1_gt : 7 / 4 * tightScale n < p 1 := by linarith
    have hsq : (7 / 4 * tightScale n) ^ 2 < p 1 ^ 2 :=
      pow_lt_pow_left₀ hp1_gt (by positivity) (by norm_num)
    have hexp : (7 / 4 * tightScale n) ^ 2 = 49 / 16 * tightR n := by rw [hR_eq]; ring
    linarith
  have hp0_gt1 : 1 < p 0 := by
    have h2Rx : 2 * tightR n * 1 < 2 * tightR n * p 0 := by linarith [sq_nonneg (p 0)]
    exact lt_of_mul_lt_mul_left h2Rx (by positivity)
  have h2Rx_gt : p 1 ^ 2 - 1 < 2 * tightR n * p 0 := by
    have hp0_sq : 1 < p 0 ^ 2 := one_lt_pow₀ hp0_gt1 (by norm_num)
    linarith
  have hpx_sq : (p 1 ^ 2 - 1) ^ 2 < (2 * tightR n * p 0) ^ 2 :=
    pow_lt_pow_left₀ h2Rx_gt (by linarith) (by norm_num)
  have hmul_Sk : (2 * tightR n * p 0) ^ 2 + (2 * tightR n) ^ 2 * (p 1 - yk) ^ 2 ≤
      (yk ^ 2 - 1) ^ 2 := by
    have hrk_eq : 2 * tightR n * rk = yk ^ 2 - 1 := by
      dsimp [rk, tightSmall]; exact mul_div_cancel₀ _ (by positivity)
    have h4 : (2 * tightR n) ^ 2 * (p 0 ^ 2 + (p 1 - yk) ^ 2) ≤ (2 * tightR n) ^ 2 * rk ^ 2 :=
      mul_le_mul_of_nonneg_left hSk (sq_nonneg _)
    calc (2 * tightR n * p 0) ^ 2 + (2 * tightR n) ^ 2 * (p 1 - yk) ^ 2
        = (2 * tightR n) ^ 2 * (p 0 ^ 2 + (p 1 - yk) ^ 2) := by ring
      _ ≤ (2 * tightR n) ^ 2 * rk ^ 2 := h4
      _ = (2 * tightR n * rk) ^ 2 := by ring
      _ = (yk ^ 2 - 1) ^ 2 := by rw [hrk_eq]
  have hquad : (2 * tightR n) ^ 2 * (p 1 - yk) ^ 2 <
      (yk - p 1) * (yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2) := by
    have hfac : (yk ^ 2 - 1) ^ 2 - (p 1 ^ 2 - 1) ^ 2 =
        (yk - p 1) * (yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2) := by ring
    linarith
  have hfac_pos : 0 < (yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2) :=
    mul_pos (by linarith) (by linarith [sq_nonneg yk])
  have hp1_le : p 1 ≤ yk := by
    by_contra hgt; push Not at hgt
    have hrhs_neg : (yk - p 1) * (yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2) < 0 := by
      have : (yk - p 1) * ((yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hfac_pos
      linarith
    have hlhs_nonneg : 0 ≤ (2 * tightR n) ^ 2 * (p 1 - yk) ^ 2 := by positivity
    linarith
  have hp1_ge : yk - 9 / tightScale n ≤ p 1 := by
    by_cases heq : p 1 = yk
    · rw [heq]; linarith [div_pos (by norm_num : (0 : ℝ) < 9) hS_pos]
    · have hpos_d : 0 < yk - p 1 := sub_pos.mpr (lt_of_le_of_ne hp1_le heq)
      have hdiv : (2 * tightR n) ^ 2 * (yk - p 1) < (yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2) := by
        have h1 : (yk - p 1) * ((2 * tightR n) ^ 2 * (yk - p 1)) <
            (yk - p 1) * ((yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2)) := by
          linarith
        exact lt_of_mul_lt_mul_left h1 (le_of_lt hpos_d)
      have hbound_rhs : (yk + p 1) * (yk ^ 2 + p 1 ^ 2 - 2) ≤ 36 * tightScale n ^ 3 := by
        have hyk_ub : yk ≤ 41 / 20 * tightScale n := by linarith
        have hsum_ub : yk + p 1 ≤ 41 / 10 * tightScale n := by linarith
        have hp1_sq_le : p 1 ^ 2 ≤ yk ^ 2 := pow_le_pow_left₀ (le_of_lt hp1_pos) hp1_le 2
        have hyk_sq_le : yk ^ 2 ≤ (41 / 20 * tightScale n) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hyk_ub 2
        have hsq_ub : yk ^ 2 + p 1 ^ 2 - 2 ≤ 17 / 2 * tightScale n ^ 2 := by
          have hexp : (41 / 20 * tightScale n) ^ 2 = 1681 / 400 * tightScale n ^ 2 := by ring
          linarith [sq_nonneg (tightScale n)]
        have hprod := mul_le_mul hsum_ub hsq_ub (by linarith [sq_nonneg yk]) (by positivity)
        have hexp2 : (41 / 10 * tightScale n) * (17 / 2 * tightScale n ^ 2) =
            697 / 20 * tightScale n ^ 3 := by ring
        linarith [pow_nonneg (le_of_lt hS_pos) 3]
      have hbound_lhs : (2 * tightR n) ^ 2 = 4 * tightScale n ^ 4 := by rw [hR_eq]; ring
      rw [hbound_lhs] at hdiv
      have hmul : 4 * tightScale n ^ 4 * (yk - p 1) ≤ 36 * tightScale n ^ 3 := by linarith
      have hsub_le : yk - p 1 ≤ 9 / tightScale n := by
        rw [le_div_iff₀ hS_pos]
        have hpow : 0 < 4 * tightScale n ^ 3 := by positivity
        have hmul' : 4 * tightScale n ^ 3 * ((yk - p 1) * tightScale n) ≤
            4 * tightScale n ^ 3 * 9 := by
          calc 4 * tightScale n ^ 3 * ((yk - p 1) * tightScale n)
              = 4 * tightScale n ^ 4 * (yk - p 1) := by ring
            _ ≤ 36 * tightScale n ^ 3 := hmul
            _ = 4 * tightScale n ^ 3 * 9 := by ring
        exact le_of_mul_le_mul_left hmul' hpow
      linarith
  exact ⟨hp0_gt1, hp1_ge, hp1_le⟩

/-- Symmetric localization for `tightBigLeft n` (`x ↦ -x` reflection). -/
private lemma tightBigLeft_small_y_interval {n k : ℕ} (hn : 4 ≤ n) (hk : k < n - 2) {p : Plane}
    (hpA : p ∈ Metric.closedBall (tightBigLeft n).center (tightBigLeft n).radius)
    (hpS : p ∈ Metric.closedBall (tightSmall n k).center (tightSmall n k).radius) :
    p 0 < -1 ∧ tightSmallY n k - 9 / tightScale n ≤ p 1 ∧ p 1 ≤ tightSmallY n k := by
  let q : Plane := !₂[-(p 0), p 1]
  have hqB : q ∈ Metric.closedBall (tightBigRight n).center (tightBigRight n).radius := by
    rw [Metric.mem_closedBall] at hpA ⊢
    have hdist : dist q (tightBigRight n).center = dist p (tightBigLeft n).center := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm_vsub, dist_eq_norm_vsub,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, q, tightBigRight, tightBigLeft, vsub_eq_sub,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [hdist]; exact hpA
  have hqS : q ∈ Metric.closedBall (tightSmall n k).center (tightSmall n k).radius := by
    rw [Metric.mem_closedBall] at hpS ⊢
    have hdist : dist q (tightSmall n k).center = dist p (tightSmall n k).center := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm_vsub, dist_eq_norm_vsub,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, q, tightSmall, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
    rwa [hdist]
  obtain ⟨hq0, hq1_lo, hq1_hi⟩ := tightBigRight_small_y_interval hn hk hqB hqS
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hq0 hq1_lo hq1_hi
  exact ⟨by linarith, hq1_lo, hq1_hi⟩

private lemma tightSmall_intervals_disjoint {n j k : ℕ} (hj : j < n - 2) (hjk : j ≠ k) {y : ℝ}
    (hyj : tightSmallY n j - 9 / tightScale n ≤ y ∧ y ≤ tightSmallY n j)
    (hyk : tightSmallY n k - 9 / tightScale n ≤ y ∧ y ≤ tightSmallY n k) : False := by
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
  have hgap : 9 / tightScale n < 1 / (2 * ((n - 2 : ℕ) : ℝ)) := by
    dsimp [tightScale]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hdiff : 1 / (2 * ((n - 2 : ℕ) : ℝ)) ≤ tightSmallY n k - tightSmallY n j := by
      dsimp [tightSmallY]
      have : ((k : ℝ) - (j : ℝ)) / (2 * ((n - 2 : ℕ) : ℝ)) ≥ 1 / (2 * ((n - 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [sub_div (k : ℝ) (j : ℝ) (2 * ((n - 2 : ℕ) : ℝ))]
    linarith
  · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    have hdiff : 1 / (2 * ((n - 2 : ℕ) : ℝ)) ≤ tightSmallY n j - tightSmallY n k := by
      dsimp [tightSmallY]
      have : ((j : ℝ) - (k : ℝ)) / (2 * ((n - 2 : ℕ) : ℝ)) ≥ 1 / (2 * ((n - 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [sub_div (j : ℝ) (k : ℝ) (2 * ((n - 2 : ℕ) : ℝ))]
    linarith

private lemma tightSmall_crossing_bigRight {n k : ℕ} (hn : 4 ≤ n) (hk : k < n - 2) :
    AreCrossingCircles (tightBigRight n) (tightSmall n k) := by
  have hS := tightScale_ge hn
  have hR_ge := tightR_ge hn
  have hR_pos : 0 < tightR n := by linarith
  have hR_ne : tightR n ≠ 0 := ne_of_gt hR_pos
  obtain ⟨hy_lo, _⟩ := tightSmallY_bounds hk
  obtain ⟨hr_lo, hr_hi⟩ := tightSmall_radius_bounds hn hk
  have hy_pos : 0 < tightSmallY n k := by linarith
  rw [areCrossingCircles_iff]
  have hrB : 0 < (tightBigRight n).radius := by dsimp [tightBigRight]; positivity
  have hrS : 0 < (tightSmall n k).radius := by linarith
  have hd_sq : dist (tightBigRight n).center (tightSmall n k).center ^ 2 =
      tightR n ^ 2 + tightSmallY n k ^ 2 := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, tightBigRight, tightSmall, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
  have hsum_eq : (tightBigRight n).radius + (tightSmall n k).radius =
      tightR n + tightSmallY n k ^ 2 / (2 * tightR n) := by
    dsimp [tightBigRight, tightSmall]; field_simp [hR_ne]; ring
  have hlt_sum : dist (tightBigRight n).center (tightSmall n k).center <
      (tightBigRight n).radius + (tightSmall n k).radius := by
    rw [← sq_lt_sq₀ dist_nonneg (by positivity), hd_sq, hsum_eq]
    have hpos_t : 0 < (tightSmallY n k ^ 2 / (2 * tightR n)) ^ 2 := by positivity
    have hmul : 2 * tightR n * (tightSmallY n k ^ 2 / (2 * tightR n)) = tightSmallY n k ^ 2 :=
      mul_div_cancel₀ _ (by positivity)
    have hexp : (tightR n + tightSmallY n k ^ 2 / (2 * tightR n)) ^ 2 =
        tightR n ^ 2 + 2 * tightR n * (tightSmallY n k ^ 2 / (2 * tightR n)) +
          (tightSmallY n k ^ 2 / (2 * tightR n)) ^ 2 := by ring
    linarith
  have hlt_abs : |(tightBigRight n).radius - (tightSmall n k).radius| <
      dist (tightBigRight n).center (tightSmall n k).center := by
    have hdiff_pos : 0 < (tightBigRight n).radius - (tightSmall n k).radius := by
      dsimp [tightBigRight]; linarith [div_pos one_pos (by positivity : 0 < 2 * tightR n)]
    rw [abs_of_pos hdiff_pos]
    have hdiff_lt_R : (tightBigRight n).radius - (tightSmall n k).radius < tightR n := by
      dsimp [tightBigRight]
      have h1 : 1 / (2 * tightR n) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hR_lt_d : tightR n < dist (tightBigRight n).center (tightSmall n k).center := by
      rw [← sq_lt_sq₀ (le_of_lt hR_pos) dist_nonneg, hd_sq]
      linarith [sq_pos_of_pos hy_pos]
    linarith
  exact ⟨hrB, hrS, hlt_abs, hlt_sum⟩

private lemma tightSmall_crossing_bigLeft {n k : ℕ} (hn : 4 ≤ n) (hk : k < n - 2) :
    AreCrossingCircles (tightBigLeft n) (tightSmall n k) := by
  have h := tightSmall_crossing_bigRight hn hk
  rw [areCrossingCircles_iff] at h ⊢
  have hdist : dist (tightBigLeft n).center (tightSmall n k).center =
      dist (tightBigRight n).center (tightSmall n k).center := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm_vsub, dist_eq_norm_vsub,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, tightBigLeft, tightBigRight, tightSmall, vsub_eq_sub,
      Real.norm_eq_abs, sq_abs]
  rw [hdist]; exact h

private lemma tightSmall_crossing_small {n j k : ℕ} (hn : 4 ≤ n) (hj : j < n - 2)
    (hk : k < n - 2) (hjk : j ≠ k) :
    AreCrossingCircles (tightSmall n j) (tightSmall n k) := by
  have hS := tightScale_ge hn
  have hR_eq : tightR n = tightScale n ^ 2 := rfl
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  obtain ⟨hyj_lo, hyj_hi⟩ := tightSmallY_bounds hj
  obtain ⟨hyk_lo, hyk_hi⟩ := tightSmallY_bounds hk
  obtain ⟨hrj_lo, _⟩ := tightSmall_radius_bounds hn hj
  obtain ⟨hrk_lo, _⟩ := tightSmall_radius_bounds hn hk
  have hd : dist (tightSmall n j).center (tightSmall n k).center =
      |tightSmallY n j - tightSmallY n k| := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, tightSmall, vsub_eq_sub, Real.sqrt_sq_eq_abs]
  have hd_pos : 0 < |tightSmallY n j - tightSmallY n k| := by
    rw [abs_pos, sub_ne_zero]
    intro heq
    dsimp [tightSmallY] at heq
    have hm_ne : (2 * ((n - 2 : ℕ) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      positivity
    have hkj : (j : ℝ) = (k : ℝ) := by
      have h1 : (j : ℝ) / (2 * ((n - 2 : ℕ) : ℝ)) = (k : ℝ) / (2 * ((n - 2 : ℕ) : ℝ)) := by
        linarith
      exact (div_left_inj₀ hm_ne).mp h1
    exact hjk (Nat.cast_injective hkj)
  have hd_lt1 : |tightSmallY n j - tightSmallY n k| < 1 := by
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  have hyjk_pos : 0 < tightSmallY n j + tightSmallY n k := by linarith
  have hrad_diff : |(tightSmall n j).radius - (tightSmall n k).radius| =
      ((tightSmallY n j + tightSmallY n k) / (2 * tightR n)) *
        |tightSmallY n j - tightSmallY n k| := by
    dsimp [tightSmall]
    have hsub : (tightSmallY n j ^ 2 - 1) / (2 * tightR n) -
        (tightSmallY n k ^ 2 - 1) / (2 * tightR n) =
        ((tightSmallY n j + tightSmallY n k) / (2 * tightR n)) *
          (tightSmallY n j - tightSmallY n k) := by field_simp [ne_of_gt hR_pos]; ring
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
  have hslope_lt1 : (tightSmallY n j + tightSmallY n k) / (2 * tightR n) < 1 := by
    rw [div_lt_one (by positivity), hR_eq]
    have h1 : 5 * tightScale n ≤ 2 * tightScale n * tightScale n :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show 2 * tightScale n * tightScale n = 2 * tightScale n ^ 2 by ring]
  rw [areCrossingCircles_iff, hd, hrad_diff]
  exact ⟨by linarith, by linarith, mul_lt_of_lt_one_left hd_pos hslope_lt1, by linarith⟩

private lemma tightBig_crossing {n : ℕ} (hn : 4 ≤ n) :
    AreCrossingCircles (tightBigLeft n) (tightBigRight n) := by
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  have hr : 0 < (tightBigLeft n).radius := by dsimp [tightBigLeft]; positivity
  have hd : dist (tightBigLeft n).center (tightBigRight n).center = 2 * tightR n := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, tightBigLeft, tightBigRight, vsub_eq_sub,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [areCrossingCircles_iff, hd]
  refine ⟨hr, hr, ?_, ?_⟩
  · change |(tightBigLeft n).radius - (tightBigLeft n).radius| < 2 * tightR n
    rw [sub_self, abs_zero]; positivity
  · dsimp [tightBigLeft, tightBigRight]
    linarith [div_pos one_pos (by positivity : 0 < 2 * tightR n)]

private def rot90' (v : Plane) : Plane := !₂[-(v 1), v 0]

private lemma norm_rot90' (v : Plane) : ‖rot90' v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, rot90', Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma inner_self_rot90' (v : Plane) : @inner ℝ Plane _ v (rot90' v) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, rot90', Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

/-- For every `n ≥ 4`, `tightFamily n` is pairwise intersecting. -/
theorem isPairwiseIntersecting_tightFamily {n : ℕ} (hn : 4 ≤ n) :
    IsPairwiseIntersecting (tightFamily n) := by
  classical
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  have hex_of_cross : ∀ {C₁ C₂ : Circle}, AreCrossingCircles C₁ C₂ →
      ((C₁ : Set Plane) ∩ C₂).Nonempty := by
    intro C₁ C₂ hcr
    obtain ⟨hr₁, hr₂, hlt_abs, hlt_sum⟩ := areCrossingCircles_iff.mp hcr
    set d := dist C₁.center C₂.center
    have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlt_abs
    set e := (1 / d) • (C₂.center -ᵥ C₁.center)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hd_pos)),
        ← dist_eq_norm_vsub, dist_comm, one_div_mul_cancel (ne_of_gt hd_pos)]
    set c := (C₁.radius ^ 2 + d ^ 2 - C₂.radius ^ 2) / (2 * d * C₁.radius)
    have hden : 0 < 2 * d * C₁.radius := by positivity
    have hc_lt1 : c < 1 := by rw [div_lt_iff₀ hden]; nlinarith [abs_lt.mp hlt_abs, hlt_sum]
    have hc_gt : -1 < c := by rw [lt_div_iff₀ hden]; nlinarith [abs_lt.mp hlt_abs, hlt_sum]
    set s := Real.sqrt (1 - c ^ 2)
    have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    set w := c • e + s • rot90' e
    have hw : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by
        change ‖c • e + s • rot90' e‖ ^ 2 = 1 ^ 2
        rw [norm_add_sq_real, norm_smul c e, he, mul_one, norm_smul s (rot90' e), norm_rot90',
          he, mul_one, real_inner_smul_left e (s • rot90' e) c,
          real_inner_smul_right e (rot90' e) s, inner_self_rot90',
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs_sq]
        ring
      exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hsq
    set p := C₁.radius • w +ᵥ C₁.center
    refine ⟨p, ?_, ?_⟩
    · change dist p C₁.center = C₁.radius
      rw [dist_eq_norm_vsub]; simp only [p, vadd_vsub, norm_smul,
        Real.norm_of_nonneg (le_of_lt hr₁), hw, mul_one]
    · change dist p C₂.center = C₂.radius
      have hsub : p -ᵥ C₂.center = C₁.radius • w - d • e := by
        have h1 : C₂.center -ᵥ C₁.center = d • e := by
          simp only [e, smul_smul, mul_one_div, div_self (ne_of_gt hd_pos), one_smul]
        calc p -ᵥ C₂.center = (p -ᵥ C₁.center) - (C₂.center -ᵥ C₁.center) :=
              (vsub_sub_vsub_cancel_right _ _ _).symm
          _ = C₁.radius • w - d • e := by simp only [p, vadd_vsub, h1]
      have hwe : @inner ℝ Plane _ w e = c := by
        change @inner ℝ Plane _ (c • e + s • rot90' e) e = c
        rw [inner_add_left, real_inner_smul_left e e c, real_inner_self_eq_norm_sq, he,
          real_inner_smul_left (rot90' e) e s, real_inner_comm e (rot90' e), inner_self_rot90']
        ring
      have hsq : dist p C₂.center ^ 2 = C₂.radius ^ 2 := by
        rw [dist_eq_norm_vsub, hsub, norm_sub_sq_real, norm_smul C₁.radius w, hw,
          Real.norm_of_nonneg (le_of_lt hr₁), mul_one, norm_smul d e, he,
          Real.norm_of_nonneg (le_of_lt hd_pos), mul_one,
          real_inner_smul_left w (d • e) C₁.radius, real_inner_smul_right w e d, hwe]
        have hmul : 2 * d * C₁.radius * c = C₁.radius ^ 2 + d ^ 2 - C₂.radius ^ 2 :=
          mul_div_cancel₀ _ (ne_of_gt hden)
        calc C₁.radius ^ 2 - 2 * (C₁.radius * (d * c)) + d ^ 2
            = C₁.radius ^ 2 + d ^ 2 - 2 * d * C₁.radius * c := by ring
          _ = C₂.radius ^ 2 := by linarith
      exact (sq_eq_sq₀ dist_nonneg (le_of_lt hr₂)).mp hsq
  have hex_self : ∀ {C : Circle}, 0 < C.radius → ((C : Set Plane) ∩ C).Nonempty := by
    intro C hr
    refine ⟨!₂[C.center 0 + C.radius, C.center 1], ?_, ?_⟩ <;>
    · change dist _ C.center = C.radius
      rw [dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, vsub_eq_sub, Real.sqrt_sq (le_of_lt hr)]
  rw [isPairwiseIntersecting_iff]
  refine ⟨?_, ?_⟩
  · intro C hC
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hC
    rcases hC with rfl | rfl | ⟨k, hk, rfl⟩
    · dsimp [tightBigLeft]; positivity
    · dsimp [tightBigRight]; positivity
    · linarith [(tightSmall_radius_bounds hn hk).1]
  · intro C₁ h1 C₂ h2
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h1 with rfl | rfl | ⟨j, hj, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨k, hk, rfl⟩
    · exact hex_self (by dsimp [tightBigLeft]; positivity)
    · exact hex_of_cross (tightBig_crossing hn)
    · exact hex_of_cross (tightSmall_crossing_bigLeft hn hk)
    · exact (Set.inter_comm _ _) ▸ hex_of_cross (tightBig_crossing hn)
    · exact hex_self (by dsimp [tightBigRight]; positivity)
    · exact hex_of_cross (tightSmall_crossing_bigRight hn hk)
    · exact (Set.inter_comm _ _) ▸ hex_of_cross (tightSmall_crossing_bigLeft hn hj)
    · exact (Set.inter_comm _ _) ▸ hex_of_cross (tightSmall_crossing_bigRight hn hj)
    · by_cases hjk : j = k
      · subst hjk; exact hex_self (by linarith [(tightSmall_radius_bounds hn hj).1])
      · exact hex_of_cross (tightSmall_crossing_small hn hj hk hjk)

/-- For every `n ≥ 4`, `tightFamily n` contains `n` distinct circles. -/
theorem tightFamily_card {n : ℕ} (hn : 4 ≤ n) : (tightFamily n).card = n := by
  classical
  have hR_pos : 0 < tightR n := by have := tightR_ge hn; linarith
  have hinj : Function.Injective (tightSmall n) := by
    intro j k heq
    have hy : tightSmallY n j = tightSmallY n k := by
      have := congrArg (fun C : Circle ↦ C.center 1) heq
      simpa [tightSmall] using this
    dsimp [tightSmallY] at hy
    have hm_ne : (2 * ((n - 2 : ℕ) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      positivity
    have hkj : (j : ℝ) = (k : ℝ) := (div_left_inj₀ hm_ne).mp (by linarith)
    exact Nat.cast_injective hkj
  have hA_not : tightBigLeft n ∉
      insert (tightBigRight n) ((Finset.range (n - 2)).image (tightSmall n)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨fun h ↦ ?_, fun k _ h ↦ ?_⟩
    · have := congrArg (fun C : Circle ↦ C.center 0) h
      simp [tightBigLeft, tightBigRight] at this; linarith
    · have := congrArg (fun C : Circle ↦ C.center 0) h
      simp [tightBigLeft, tightSmall] at this; linarith
  have hB_not : tightBigRight n ∉ (Finset.range (n - 2)).image (tightSmall n) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k _ h
    have := congrArg (fun C : Circle ↦ C.center 0) h
    simp [tightBigRight, tightSmall] at this; linarith
  dsimp [tightFamily]
  rw [Finset.card_insert_of_notMem hA_not, Finset.card_insert_of_notMem hB_not,
    Finset.card_image_of_injective _ hinj, Finset.card_range]
  omega

/-- For every `n ≥ 4`, the `n`-circle pairwise intersecting family `tightFamily n` supports at
least `2 * n - 2` lenses. -/
theorem two_mul_sub_two_le_lensCount_tightFamily {n : ℕ} (hn : 4 ≤ n) :
    2 * n - 2 ≤ lensCount (tightFamily n) := by
  classical
  -- Exhibit all `2 * n - 2` lenses explicitly:
  -- `(A, B)`, `(S_0, S_{n-3})`, and `(A, S_k)`, `(B, S_k)` for `0 ≤ k < n - 2`.
  have hS := tightScale_ge hn
  have hR_ge := tightR_ge hn
  have hR_eq : tightR n = tightScale n ^ 2 := rfl
  have hR_pos : 0 < tightR n := by linarith
  have hA_mem : tightBigLeft n ∈ tightFamily n := by simp [tightFamily]
  have hB_mem : tightBigRight n ∈ tightFamily n := by simp [tightFamily]
  have hSk_mem : ∀ {k : ℕ}, k < n - 2 → tightSmall n k ∈ tightFamily n := by
    intro k hk
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  have h1_4R2 : 1 / (4 * tightR n ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [one_lt_pow₀ (by linarith : 1 < tightR n) (by norm_num : 2 ≠ 0)]
  -- 1. `IsLensIn (tightFamily n) A B`
  have hl_AB : IsLensIn (tightFamily n) (tightBigLeft n) (tightBigRight n) := by
    rw [isLensIn_iff]
    refine ⟨hA_mem, hB_mem, tightBig_crossing hn, ?_⟩
    intro C hC hCA hCB p ⟨hpA, hpB⟩ hpC
    exfalso
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hC
    rcases hC with rfl | rfl | ⟨k, hk, rfl⟩
    · exact hCA rfl
    · exact hCB rfl
    · have hA_in := tightBigLeft_closedBall_ineq hn hpA
      have hB_in := tightBigRight_closedBall_ineq hn hpB
      have hSk_in := tightSmall_closedBall_ineq (Metric.sphere_subset_closedBall hpC)
      obtain ⟨hy_lo, _⟩ := tightSmallY_bounds hk
      obtain ⟨hr_lo, hr_hi⟩ := tightSmall_radius_bounds hn hk
      have hp1_sq : p 1 ^ 2 < (2 : ℝ) ^ 2 := by linarith [sq_nonneg (p 0)]
      have hp1_lt2 : p 1 < 2 :=
        (abs_lt.mp (by simpa using sq_lt_sq.mp hp1_sq)).2
      have hrk_sq : (tightSmall n k).radius ^ 2 < (5 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hr_hi (by linarith) (by norm_num)
      have hsub_sq : (p 1 - tightSmallY n k) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
        linarith [sq_nonneg (p 0)]
      have hp1_gt : tightSmallY n k - 5 / 2 < p 1 := by
        have habs : |p 1 - tightSmallY n k| < 5 / 2 := by
          simpa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] using sq_lt_sq.mp hsub_sq
        linarith [(abs_lt.mp habs).1]
      linarith
  -- 2. `IsLensIn (tightFamily n) B (S k)` for `0 ≤ k < n - 2`
  have hl_BS : ∀ {k : ℕ}, k < n - 2 →
      IsLensIn (tightFamily n) (tightBigRight n) (tightSmall n k) := by
    intro k hk
    rw [isLensIn_iff]
    refine ⟨hB_mem, hSk_mem hk, tightSmall_crossing_bigRight hn hk, ?_⟩
    intro C hC hCB hCS p ⟨hpB, hpS⟩ hpC
    exfalso
    obtain ⟨hp0_gt1, hp1_lo, hp1_hi⟩ := tightBigRight_small_y_interval hn hk hpB hpS
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hC
    rcases hC with rfl | rfl | ⟨j, hj, rfl⟩
    · have hA_in := tightBigLeft_closedBall_ineq hn (Metric.sphere_subset_closedBall hpC)
      have h2R : 2 * tightR n * 1 < 2 * tightR n * p 0 :=
        mul_lt_mul_of_pos_left hp0_gt1 (by positivity)
      linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    · exact hCB rfl
    · have hjk : j ≠ k := fun h ↦ hCS (congrArg _ h)
      obtain ⟨_, hp1_lo', hp1_hi'⟩ :=
        tightBigRight_small_y_interval hn hj hpB (Metric.sphere_subset_closedBall hpC)
      exact tightSmall_intervals_disjoint hj hjk ⟨hp1_lo', hp1_hi'⟩ ⟨hp1_lo, hp1_hi⟩
  -- 3. `IsLensIn (tightFamily n) A (S k)` for `0 ≤ k < n - 2`
  have hl_AS : ∀ {k : ℕ}, k < n - 2 →
      IsLensIn (tightFamily n) (tightBigLeft n) (tightSmall n k) := by
    intro k hk
    rw [isLensIn_iff]
    refine ⟨hA_mem, hSk_mem hk, tightSmall_crossing_bigLeft hn hk, ?_⟩
    intro C hC hCA hCS p ⟨hpA, hpS⟩ hpC
    exfalso
    obtain ⟨hp0_lt, hp1_lo, hp1_hi⟩ := tightBigLeft_small_y_interval hn hk hpA hpS
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hC
    rcases hC with rfl | rfl | ⟨j, hj, rfl⟩
    · exact hCA rfl
    · have hB_in := tightBigRight_closedBall_ineq hn (Metric.sphere_subset_closedBall hpC)
      have h2R : 2 * tightR n * p 0 < 2 * tightR n * (-1) :=
        mul_lt_mul_of_pos_left hp0_lt (by positivity)
      linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    · have hjk : j ≠ k := fun h ↦ hCS (congrArg _ h)
      obtain ⟨_, hp1_lo', hp1_hi'⟩ :=
        tightBigLeft_small_y_interval hn hj hpA (Metric.sphere_subset_closedBall hpC)
      exact tightSmall_intervals_disjoint hj hjk ⟨hp1_lo', hp1_hi'⟩ ⟨hp1_lo, hp1_hi⟩
  -- 4. `IsLensIn (tightFamily n) (S 0) (S (n - 3))` via exact polynomial convexity!
  have hl_S0m : IsLensIn (tightFamily n) (tightSmall n 0) (tightSmall n (n - 3)) := by
    have h0 : 0 < n - 2 := by omega
    have hm : n - 3 < n - 2 := by omega
    have h0m : (0 : ℕ) ≠ n - 3 := by omega
    rw [isLensIn_iff]
    refine ⟨hSk_mem h0, hSk_mem hm, tightSmall_crossing_small hn h0 hm h0m, ?_⟩
    intro C hC hC0 hCm p ⟨hp0, hpm⟩ hpC
    exfalso
    simp only [tightFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hC
    rcases hC with rfl | rfl | ⟨k, hk, rfl⟩
    · obtain ⟨_, hlo0, hhi0⟩ :=
        tightBigLeft_small_y_interval hn h0 (Metric.sphere_subset_closedBall hpC) hp0
      obtain ⟨_, hlom, hhim⟩ :=
        tightBigLeft_small_y_interval hn hm (Metric.sphere_subset_closedBall hpC) hpm
      exact tightSmall_intervals_disjoint h0 h0m ⟨hlo0, hhi0⟩ ⟨hlom, hhim⟩
    · obtain ⟨_, hlo0, hhi0⟩ :=
        tightBigRight_small_y_interval hn h0 (Metric.sphere_subset_closedBall hpC) hp0
      obtain ⟨_, hlom, hhim⟩ :=
        tightBigRight_small_y_interval hn hm (Metric.sphere_subset_closedBall hpC) hpm
      exact tightSmall_intervals_disjoint h0 h0m ⟨hlo0, hhi0⟩ ⟨hlom, hhim⟩
    · have hk0 : k ≠ 0 := fun h ↦ hC0 (congrArg _ h)
      have hkm : k ≠ n - 3 := fun h ↦ hCm (congrArg _ h)
      have hk_pos : 0 < k := by omega
      have hk_lt : k < n - 3 := by omega
      set y0 := tightSmallY n 0
      set y1 := tightSmallY n (n - 3)
      set yk := tightSmallY n k
      set d : ℝ := y1 - y0
      set t : ℝ := (k : ℝ) / ((n - 3 : ℕ) : ℝ)
      have hm3_pos : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 3)
      have ht_pos : 0 < t := div_pos (by exact_mod_cast hk_pos) hm3_pos
      have ht_lt1 : t < 1 := (div_lt_one hm3_pos).mpr (by exact_mod_cast hk_lt)
      have hyk_comb : yk = (1 - t) * y0 + t * y1 := by
        dsimp [yk, y0, y1, tightSmallY, t]
        have hm2_ne : (2 * ((n - 2 : ℕ) : ℝ)) ≠ 0 := by
          have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
          positivity
        field_simp [ne_of_gt hm3_pos, hm2_ne]; ring
      have hd_pos : 0 < d := by
        dsimp [d, y1, y0, tightSmallY]
        rw [Nat.cast_zero, zero_div, add_zero, add_sub_cancel_left]
        have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
        exact div_pos hm3_pos (by positivity)
      have hd_le1 : d ≤ 1 := by
        obtain ⟨h0_lo, _⟩ := tightSmallY_bounds h0
        obtain ⟨_, h1_hi⟩ := tightSmallY_bounds hm
        linarith
      obtain ⟨hyk_lo, hyk_hi⟩ := tightSmallY_bounds hk
      have h0_le := tightSmall_closedBall_ineq hp0
      have h1_le := tightSmall_closedBall_ineq hpm
      have hk_eq : p 0 ^ 2 + (p 1 - yk) ^ 2 = (tightSmall n k).radius ^ 2 := by
        have hd_eq : dist p (tightSmall n k).center ^ 2 = p 0 ^ 2 + (p 1 - yk) ^ 2 := by
          rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, tightSmall, yk, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
        rw [← hd_eq, Metric.mem_sphere.mp hpC]
      -- Convexity identity: `(1 - t) f(y0) + t f(y1) - f(yk) > 0`, contradicting `≤ 0`!
      have hquad_pos :
          ((1 - t) * (p 0 ^ 2 + (p 1 - y0) ^ 2) + t * (p 0 ^ 2 + (p 1 - y1) ^ 2)) -
            (p 0 ^ 2 + (p 1 - yk) ^ 2) = t * (1 - t) * d ^ 2 := by
        have hy0_eq : y0 = yk - t * d := by dsimp [d]; linarith [hyk_comb]
        have hy1_eq : y1 = yk + (1 - t) * d := by dsimp [d]; linarith [hyk_comb]
        rw [hy0_eq, hy1_eq]; ring
      have hrad_diff :
          (1 - t) * (tightSmall n 0).radius ^ 2 + t * (tightSmall n (n - 3)).radius ^ 2 -
            (tightSmall n k).radius ^ 2 =
          t * (1 - t) * d ^ 2 *
            (6 * yk ^ 2 + 4 * (1 - 2 * t) * yk * d + (1 - 3 * t + 3 * t ^ 2) * d ^ 2 - 2) /
            (4 * tightR n ^ 2) := by
        have hy0_eq : y0 = yk - t * d := by dsimp [d]; linarith [hyk_comb]
        have hy1_eq : y1 = yk + (1 - t) * d := by dsimp [d]; linarith [hyk_comb]
        dsimp [tightSmall]
        change (1 - t) * ((y0 ^ 2 - 1) / (2 * tightR n)) ^ 2 +
            t * ((y1 ^ 2 - 1) / (2 * tightR n)) ^ 2 -
            ((yk ^ 2 - 1) / (2 * tightR n)) ^ 2 = _
        rw [hy0_eq, hy1_eq]
        field_simp [ne_of_gt hR_pos]; ring
      have hbrack_lt :
          6 * yk ^ 2 + 4 * (1 - 2 * t) * yk * d + (1 - 3 * t + 3 * t ^ 2) * d ^ 2 - 2 <
            4 * tightR n ^ 2 := by
        have hyk_ub : yk ≤ 3 * tightScale n := by linarith
        have hyk_pos : 0 < yk := by linarith
        have hyk_sq : yk ^ 2 ≤ 9 * tightR n := by
          have h1 : yk ^ 2 ≤ (3 * tightScale n) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hyk_pos) hyk_ub 2
          have h2 : (3 * tightScale n) ^ 2 = 9 * tightR n := by rw [hR_eq]; ring
          linarith
        have hmid_le : 4 * (1 - 2 * t) * yk * d ≤ 12 * tightR n := by
          have h1 : 4 * (1 - 2 * t) * (yk * d) ≤ 4 * 1 * (yk * d) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h2 : yk * d ≤ yk * 1 := mul_le_mul_of_nonneg_left hd_le1 (le_of_lt hyk_pos)
          have h3 : tightScale n * 1 ≤ tightScale n * tightScale n :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h4 : tightScale n * tightScale n = tightR n := by rw [hR_eq]; ring
          linarith
        have h3t_le : (1 - 3 * t + 3 * t ^ 2) * d ^ 2 ≤ 1 := by
          have ht1_pos : 0 < 1 - t := by linarith
          have h3t : 1 - 3 * t + 3 * t ^ 2 ≤ 1 := by
            have hpos : 0 < 3 * t * (1 - t) := by positivity
            linarith [show 1 - 3 * t + 3 * t ^ 2 = 1 - 3 * t * (1 - t) by ring]
          have hd2_le1 : d ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hd_pos) hd_le1
          calc (1 - 3 * t + 3 * t ^ 2) * d ^ 2
              ≤ 1 * d ^ 2 := mul_le_mul_of_nonneg_right h3t (sq_nonneg d)
            _ ≤ 1 := by linarith
        have hR2_gt : 66 * tightR n ≤ 4 * tightR n ^ 2 := by
          have h1 : tightR n * 66 ≤ tightR n * (4 * tightR n) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hR_pos)
          linarith [show tightR n * (4 * tightR n) = 4 * tightR n ^ 2 by ring]
        linarith
      have hrad_lt :
          (1 - t) * (tightSmall n 0).radius ^ 2 + t * (tightSmall n (n - 3)).radius ^ 2 -
            (tightSmall n k).radius ^ 2 < t * (1 - t) * d ^ 2 := by
        rw [hrad_diff, div_lt_iff₀ (by positivity)]
        have ht1_pos : 0 < 1 - t := by linarith
        have htd_pos : 0 < t * (1 - t) * d ^ 2 := by positivity
        exact mul_lt_mul_of_pos_left hbrack_lt htd_pos
      have hcomb_le :
          (1 - t) * (p 0 ^ 2 + (p 1 - y0) ^ 2) + t * (p 0 ^ 2 + (p 1 - y1) ^ 2) -
            (p 0 ^ 2 + (p 1 - yk) ^ 2) ≤
          (1 - t) * (tightSmall n 0).radius ^ 2 + t * (tightSmall n (n - 3)).radius ^ 2 -
            (tightSmall n k).radius ^ 2 := by
        have hc0 := mul_le_mul_of_nonneg_left h0_le (by linarith : 0 ≤ 1 - t)
        have hc1 := mul_le_mul_of_nonneg_left h1_le (le_of_lt ht_pos)
        dsimp only [y0, y1]
        linarith
      linarith
  -- Assemble the `2 * n - 2` distinct unordered pairs into a subset of `lensPairs (tightFamily n)`.
  let E_AB : Sym2 Circle := s(tightBigLeft n, tightBigRight n)
  let E_0m : Sym2 Circle := s(tightSmall n 0, tightSmall n (n - 3))
  let E_A : Finset (Sym2 Circle) :=
    (Finset.range (n - 2)).image fun k ↦ s(tightBigLeft n, tightSmall n k)
  let E_B : Finset (Sym2 Circle) :=
    (Finset.range (n - 2)).image fun k ↦ s(tightBigRight n, tightSmall n k)
  let E_all : Finset (Sym2 Circle) := insert E_AB (insert E_0m (E_A ∪ E_B))
  have hE_sub : E_all ⊆ lensPairs (tightFamily n) := by
    intro e he
    simp only [E_all, E_AB, E_0m, E_A, E_B, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_range] at he
    rcases he with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact mem_lensPairs_iff.mpr hl_AB
    · exact mem_lensPairs_iff.mpr hl_S0m
    · exact mem_lensPairs_iff.mpr (hl_AS hk)
    · exact mem_lensPairs_iff.mpr (hl_BS hk)
  -- Helper: distinct center x-coordinates separate `A`, `B`, and `S k`.
  have hA_ne_B : tightBigLeft n ≠ tightBigRight n := fun h ↦ by
    have := congrArg (fun C : Circle ↦ C.center 0) h
    simp [tightBigLeft, tightBigRight] at this; linarith
  have hA_ne_S : ∀ k, tightBigLeft n ≠ tightSmall n k := fun k h ↦ by
    have := congrArg (fun C : Circle ↦ C.center 0) h
    simp [tightBigLeft, tightSmall] at this; linarith
  have hB_ne_S : ∀ k, tightBigRight n ≠ tightSmall n k := fun k h ↦ by
    have := congrArg (fun C : Circle ↦ C.center 0) h
    simp [tightBigRight, tightSmall] at this; linarith
  have hinjS : Function.Injective (tightSmall n) := by
    intro j k heq
    have hy : tightSmallY n j = tightSmallY n k := by
      have := congrArg (fun C : Circle ↦ C.center 1) heq; simpa [tightSmall] using this
    dsimp [tightSmallY] at hy
    have hm_ne : (2 * ((n - 2 : ℕ) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      positivity
    exact Nat.cast_injective ((div_left_inj₀ hm_ne).mp (by linarith))
  have hEA_card : E_A.card = n - 2 := by
    dsimp [E_A]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro j k heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hinjS h
    · exact (hA_ne_S k h).elim
  have hEB_card : E_B.card = n - 2 := by
    dsimp [E_B]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro j k heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hinjS h
    · exact (hB_ne_S k h).elim
  have hAB_disj : Disjoint E_A E_B := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp he2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hA_ne_B h.symm
    · exact hB_ne_S j h
  have h0m_not : E_0m ∉ E_A ∪ E_B := by
    simp only [E_0m, E_A, E_B, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun k _ heq ↦ ?_, fun k _ heq ↦ ?_⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA_ne_S 0 h
      · exact hA_ne_S (n - 3) h
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hB_ne_S 0 h
      · exact hB_ne_S (n - 3) h
  have hAB_not : E_AB ∉ insert E_0m (E_A ∪ E_B) := by
    simp only [E_AB, E_0m, E_A, E_B, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨fun heq ↦ ?_, fun k _ heq ↦ ?_, fun k _ heq ↦ ?_⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA_ne_S 0 h
      · exact hA_ne_S (n - 3) h
    · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hB_ne_S k h.symm
      · exact hA_ne_B h
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hA_ne_B h.symm
      · exact hA_ne_S k h.symm
  have hE_card : E_all.card = 2 * n - 2 := by
    dsimp [E_all]
    rw [Finset.card_insert_of_notMem hAB_not, Finset.card_insert_of_notMem h0m_not,
      Finset.card_union_of_disjoint hAB_disj, hEA_card, hEB_card]
    omega
  rw [lensCount_def, ← hE_card]
  exact Finset.card_le_card hE_sub

end Papers.arxiv_2403_05270

end
