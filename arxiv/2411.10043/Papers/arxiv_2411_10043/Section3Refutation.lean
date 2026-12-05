module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10043.Section3Competitor

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Counterexample 3A (`arXiv:2411.10043`)

This module formalizes an unconditional, general-position counterexample refuting the Section 3
Case (ii) farthest-vertex claim of Chhabra and Inkulu (`arXiv:2411.10043`,
`main.tex`, lines 404–405), directly affecting Lemma 2
(`\\label{lem:caseiianal}`, `main.tex:428-431`) and Theorem 2 (`main.tex:448-450`). On the
general-position J-hook pocket polygons `(sec3P, sec3Q)` constructed in `Section3Geometry`, the
vertex `q_low = (2502, 5599)` of `sec3Q` uniquely maximizes Euclidean distance to the pocket lid
line `p₁p₂`, yet **every** valid weakly simple polygon `R` whose boundary contains `q_low` has
Euclidean perimeter strictly greater than `sec3R0` (`polygonPerimeter sec3R0.toPolygon <
polygonPerimeter R`). Consequently `q_low` cannot lie on the boundary of any `RH(sec3P | sec3Q)`.
See `Section3BridgesRefutation` for the companion zero-bridges refutation (`main.tex:358`).

## Main results

- `refute_sec3_farthest_vertex_on_relativeHull`: disproof of `main.tex:404-405` for all weakly
  simple polygons `R : Polygon ℂ m`.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Part 1: Three nested corridor gate functions and 1D IVT crossings -/

private def fCham (z : ℂ) : ℝ :=
  max (max (980 - z.re) (z.re - 4006)) (max (1980 - z.im) (z.im - 8020))

private def fHall (z : ℂ) : ℝ :=
  max (max (980 - z.re) (z.re - 6994)) (max (1980 - z.im) (z.im - 8020))

private def fShaft (z : ℂ) : ℝ :=
  max (max (6980 - z.re) (z.re - 7020)) (max (1980 - z.im) (z.im - 9990))

private def fPock (z : ℂ) : ℝ :=
  min (fHall z) (fShaft z)

private theorem continuous_fCham : Continuous fCham := by unfold fCham; fun_prop
private theorem continuous_fHall : Continuous fHall := by unfold fHall; fun_prop
private theorem continuous_fShaft : Continuous fShaft := by unfold fShaft; fun_prop
private theorem continuous_fPock : Continuous fPock :=
  continuous_fHall.min continuous_fShaft

private theorem notMem_sec3Pocket_of_out {p : ℂ}
    (h1 : p ∉ polygonRegion sec3A1) (h2 : p ∉ polygonRegion sec3A2)
    (h3 : p ∉ polygonRegion sec3A3) : p ∉ polygonRegion sec3Pocket := by
  rw [sec3Pocket_relInterior_eq.2]
  rintro ((ha | hb) | hc)
  · exact h1 ha
  · exact h2 hb
  · exact h3 hc

private theorem coord_le_of_dist_le {z p : ℂ} {ε : ℝ} (h : dist z p ≤ ε) :
    |z.re - p.re| ≤ ε ∧ |z.im - p.im| ≤ ε := by
  have h1 : |z.re - p.re| ≤ dist z p := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm (z - p)
  have h2 : |z.im - p.im| ≤ dist z p := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm (z - p)
  exact ⟨h1.trans h, h2.trans h⟩

private theorem gate_cham_loc {z p₀ : ℂ} (hf : fCham z = 0)
    (hp₀ : p₀ ∉ polygonRelInterior sec3P) (hd : dist z p₀ ≤ 1) :
    z.re = 4006 ∧ 1992 ≤ z.im ∧ z.im ≤ 2006 ∧ dist z (intPt 1 (4004, 2002)) ≤ 11 := by
  have ⟨hre, him⟩ := coord_le_of_dist_le hd
  rw [abs_le] at hre him
  have hle : fCham z ≤ 0 := le_of_eq hf
  unfold fCham at hle hf
  have hx1 : 980 ≤ z.re := by linarith [le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hle)]
  have hx2 : z.re ≤ 4006 := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hle)]
  have hy1 : 1980 ≤ z.im := by linarith [le_trans (le_max_left _ _) (le_max_right _ _ |>.trans hle)]
  have hy2 : z.im ≤ 8020 := by
    linarith [le_trans (le_max_right _ _) (le_max_right _ _ |>.trans hle)]
  have hp_in_CH : p₀ ∈ polygonRelInterior sec3CH :=
    mem_sec3CH_relInt_of_box (by linarith) (by linarith) (by linarith) (by linarith)
  have hp_in_P' : p₀ ∈ polygonRegion sec3Pocket := by
    by_contra hnot
    exact hp₀ (sec3P_relInterior_eq.1 ▸ ⟨hp_in_CH, hnot⟩)
  rw [sec3Pocket_relInterior_eq.2] at hp_in_P'
  have hA_im : 1994 ≤ p₀.im ∧ p₀.im ≤ 8005 ∧ 996 ≤ p₀.re := by
    rcases hp_in_P' with (h | h) | h
    · have hb := sec3A1_bounds h; linarith
    · have hb := sec3A2_bounds h; exact ⟨by linarith, by linarith, by linarith⟩
    · have hb := sec3A3_bounds h; exact ⟨by linarith, by linarith, by linarith⟩
  have hnotL : 980 - z.re < 0 := by linarith
  have hnotB : 1980 - z.im < 0 := by linarith
  have hnotT : z.im - 8020 < 0 := by linarith
  have hx_eq : z.re = 4006 := by
    rcases max_choice (max (980 - z.re) (z.re - 4006)) (max (1980 - z.im) (z.im - 8020)) with
      hm | hm
    · rw [hm] at hf
      rcases max_choice (980 - z.re) (z.re - 4006) with hm2 | hm2 <;> linarith
    · rw [hm] at hf
      rcases max_choice (1980 - z.im) (z.im - 8020) with hm2 | hm2 <;> linarith
  have hp_A2 : p₀ ∈ polygonRegion sec3A2 := by
    rcases hp_in_P' with (h | h) | h
    · exfalso; have hb := sec3A1_bounds h; linarith
    · exact h
    · exfalso; have hb := sec3A3_bounds h; linarith
  have hb2 := sec3A2_bounds hp_A2
  refine ⟨hx_eq, by linarith, by linarith, ?_⟩
  rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]
  simp only [intPt_re, intPt_im]; nlinarith

private theorem gate_hall_loc {z p₀ : ℂ} (hf : fHall z = 0)
    (hp₀ : p₀ ∉ polygonRelInterior sec3P) (hd : dist z p₀ ≤ 1) :
    z.re = 6994 ∧ 1992 ≤ z.im ∧ z.im ≤ 2006 ∧ dist z (intPt 1 (6996, 2004)) ≤ 13 := by
  have ⟨hre, him⟩ := coord_le_of_dist_le hd
  rw [abs_le] at hre him
  have hle : fHall z ≤ 0 := le_of_eq hf
  unfold fHall at hle hf
  have hx1 : 980 ≤ z.re := by linarith [le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hle)]
  have hx2 : z.re ≤ 6994 := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hle)]
  have hy1 : 1980 ≤ z.im := by linarith [le_trans (le_max_left _ _) (le_max_right _ _ |>.trans hle)]
  have hy2 : z.im ≤ 8020 := by
    linarith [le_trans (le_max_right _ _) (le_max_right _ _ |>.trans hle)]
  have hp_in_CH : p₀ ∈ polygonRelInterior sec3CH :=
    mem_sec3CH_relInt_of_box (by linarith) (by linarith) (by linarith) (by linarith)
  have hp_in_P' : p₀ ∈ polygonRegion sec3Pocket := by
    by_contra hnot
    exact hp₀ (sec3P_relInterior_eq.1 ▸ ⟨hp_in_CH, hnot⟩)
  rw [sec3Pocket_relInterior_eq.2] at hp_in_P'
  have hA_im : 1994 ≤ p₀.im ∧ p₀.im ≤ 8005 ∧ 996 ≤ p₀.re := by
    rcases hp_in_P' with (h | h) | h
    · have hb := sec3A1_bounds h; linarith
    · have hb := sec3A2_bounds h; exact ⟨by linarith, by linarith, by linarith⟩
    · have hb := sec3A3_bounds h; exact ⟨by linarith, by linarith, by linarith⟩
  have hnotL : 980 - z.re < 0 := by linarith
  have hnotB : 1980 - z.im < 0 := by linarith
  have hnotT : z.im - 8020 < 0 := by linarith
  have hx_eq : z.re = 6994 := by
    rcases max_choice (max (980 - z.re) (z.re - 6994)) (max (1980 - z.im) (z.im - 8020)) with
      hm | hm
    · rw [hm] at hf
      rcases max_choice (980 - z.re) (z.re - 6994) with hm2 | hm2 <;> linarith
    · rw [hm] at hf
      rcases max_choice (1980 - z.im) (z.im - 8020) with hm2 | hm2 <;> linarith
  have hp_A2 : p₀ ∈ polygonRegion sec3A2 := by
    rcases hp_in_P' with (h | h) | h
    · exfalso; have hb := sec3A1_bounds h; linarith
    · exact h
    · exfalso; have hb := sec3A3_bounds h; linarith
  have hb2 := sec3A2_bounds hp_A2
  refine ⟨hx_eq, by linarith, by linarith, ?_⟩
  rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]
  simp only [intPt_re, intPt_im]; nlinarith

private theorem gate_pock_loc {z p₀ : ℂ} (hf : fPock z = 0)
    (hp₀ : p₀ ∉ polygonRelInterior sec3P) (hd : dist z p₀ ≤ 1) :
    dist z (intPt 1 (7000, 10000)) ≤ 12 := by
  have ⟨hre, him⟩ := coord_le_of_dist_le hd
  rw [abs_le] at hre him
  unfold fPock at hf
  rcases min_choice (fHall z) (fShaft z) with hm | hm
  · have hH : fHall z = 0 := by linarith
    have hS : 0 ≤ fShaft z := by linarith [min_le_right (fHall z) (fShaft z)]
    have ⟨hx, hy1, hy2, _⟩ := gate_hall_loc hH hp₀ hd
    exfalso
    have hneg : fShaft z < 0 := by
      unfold fShaft; exact max_lt (max_lt (by linarith) (by linarith))
        (max_lt (by linarith) (by linarith))
    linarith
  · have hS : fShaft z = 0 := by linarith
    have hle : fShaft z ≤ 0 := le_of_eq hS
    unfold fShaft at hle hS
    have hx1 : 6980 ≤ z.re := by
      linarith [le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hle)]
    have hx2 : z.re ≤ 7020 := by
      linarith [le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hle)]
    have hy1 : 1980 ≤ z.im := by
      linarith [le_trans (le_max_left _ _) (le_max_right _ _ |>.trans hle)]
    have hy2 : z.im ≤ 9990 := by
      linarith [le_trans (le_max_right _ _) (le_max_right _ _ |>.trans hle)]
    have hp_in_CH : p₀ ∈ polygonRelInterior sec3CH :=
      mem_sec3CH_relInt_of_shaft (by linarith) (by linarith) (by linarith) (by linarith)
    have hp_in_P' : p₀ ∈ polygonRegion sec3Pocket := by
      by_contra hnot
      exact hp₀ (sec3P_relInterior_eq.1 ▸ ⟨hp_in_CH, hnot⟩)
    rw [sec3Pocket_relInterior_eq.2] at hp_in_P'
    have hH : 0 ≤ fHall z := by linarith [min_le_left (fHall z) (fShaft z)]
    have hp_A1 : p₀ ∈ polygonRegion sec3A1 := by
      rcases hp_in_P' with (h | h) | h
      · exact h
      · exfalso
        have hb := sec3A2_bounds h
        rcases lt_or_ge z.re 6994 with hlt | hge
        · have hHlt : fHall z < 0 := by
            unfold fHall
            exact max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
          linarith
        · have hSlt : max (max (6980 - z.re) (z.re - 7020))
              (max (1980 - z.im) (z.im - 9990)) < 0 :=
            max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
          linarith
      · exfalso; have hb := sec3A3_bounds h; linarith
    have hb1 := sec3A1_bounds hp_A1
    have hy_eq : z.im = 9990 := by
      rcases max_choice (max (6980 - z.re) (z.re - 7020)) (max (1980 - z.im) (z.im - 9990)) with
        hm1 | hm1
      · rw [hm1] at hS
        rcases max_choice (6980 - z.re) (z.re - 7020) with hm2 | hm2 <;> linarith
      · rw [hm1] at hS
        rcases max_choice (1980 - z.im) (z.im - 9990) with hm2 | hm2 <;> linarith
    rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]
    simp only [intPt_re, intPt_im]; nlinarith

private theorem corridor_outbound_bound {m : ℕ} [NeZero m] {q : Polygon ℂ m}
    (havoid : ∀ t : ℝ, ∃ p₀ ∉ polygonRelInterior sec3P, dist (q.boundaryParam t) p₀ ≤ 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (ha : fCham (q.boundaryParam a) ≤ 0) (hb : 0 ≤ fPock (q.boundaryParam b)) :
    dist (q.boundaryParam a) (intPt 1 (4004, 2002)) +
      dist (intPt 1 (7000, 10000)) (q.boundaryParam b) + 10916 ≤ polyArcLen q a b := by
  have hb_cham : 0 ≤ fCham (q.boundaryParam b) := by
    have hb_hall : 0 ≤ fHall (q.boundaryParam b) :=
      le_trans hb (min_le_left _ _)
    unfold fHall at hb_hall
    unfold fCham
    rcases max_choice (max (980 - (q.boundaryParam b).re) ((q.boundaryParam b).re - 6994))
      (max (1980 - (q.boundaryParam b).im) ((q.boundaryParam b).im - 8020)) with h1 | h1
    · rw [h1] at hb_hall
      rcases max_choice (980 - (q.boundaryParam b).re) ((q.boundaryParam b).re - 6994) with h2 | h2
      · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · rw [h1] at hb_hall; exact le_trans hb_hall (le_max_right _ _)
  obtain ⟨t1, ht1, hf1⟩ := exists_crossing_between hab
    (continuous_fCham.comp q.continuous_boundaryParam).continuousOn (Or.inl ⟨ha, hb_cham⟩)
  obtain ⟨p1, hp1_out, hd1⟩ := havoid t1
  have ⟨hx1, hy1a, hy1b, hdist1⟩ := gate_cham_loc hf1 hp1_out hd1
  have ht1_hall : fHall (q.boundaryParam t1) ≤ 0 := by
    unfold fHall
    exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hb_hall : 0 ≤ fHall (q.boundaryParam b) := le_trans hb (min_le_left _ _)
  obtain ⟨t2, ht2, hf2⟩ := exists_crossing_between ht1.2
    (continuous_fHall.comp q.continuous_boundaryParam).continuousOn (Or.inl ⟨ht1_hall, hb_hall⟩)
  obtain ⟨p2, hp2_out, hd2⟩ := havoid t2
  have ⟨hx2, hy2a, hy2b, hdist2⟩ := gate_hall_loc hf2 hp2_out hd2
  have ht2_pock : fPock (q.boundaryParam t2) ≤ 0 := by
    unfold fPock; exact le_trans (min_le_left _ _) (le_of_eq hf2)
  obtain ⟨t3, ht3, hf3⟩ := exists_crossing_between ht2.2
    (continuous_fPock.comp q.continuous_boundaryParam).continuousOn (Or.inl ⟨ht2_pock, hb⟩)
  obtain ⟨p3, hp3_out, hd3⟩ := havoid t3
  have hdist3 := gate_pock_loc hf3 hp3_out hd3
  have hlen1 := dist_boundaryParam_le_polyArcLen q ha0 ht1.1
  have hlen2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 ht1.1) ht2.1
  have hlen3 := dist_boundaryParam_le_polyArcLen q (le_trans (le_trans ha0 ht1.1) ht2.1) ht3.1
  have hlen4 := dist_boundaryParam_le_polyArcLen q
    (le_trans (le_trans (le_trans ha0 ht1.1) ht2.1) ht3.1) ht3.2
  have hadd : polyArcLen q a b =
      polyArcLen q a t1 + polyArcLen q t1 t2 + polyArcLen q t2 t3 + polyArcLen q t3 b := by
    rw [polyArcLen_add q a t1 t2, polyArcLen_add q a t2 t3, polyArcLen_add q a t3 b]
  have hdc2c1 : (2992 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (intPt 1 (6996, 2004)) := by
    rw [dist_complex_eq_sqrt, Real.le_sqrt (by norm_num) (by positivity)]
    simp [intPt_re, intPt_im]; norm_num
  have hdc1lid : (7996 : ℝ) ≤ dist (intPt 1 (6996, 2004)) (intPt 1 (7000, 10000)) := by
    rw [dist_complex_eq_sqrt, Real.le_sqrt (by norm_num) (by positivity)]
    simp [intPt_re, intPt_im]; norm_num
  have htria1 : dist (q.boundaryParam a) (intPt 1 (4004, 2002)) ≤
      dist (q.boundaryParam a) (q.boundaryParam t1) + 11 := by
    linarith [dist_triangle (q.boundaryParam a) (q.boundaryParam t1) (intPt 1 (4004, 2002))]
  have htria2 : dist (intPt 1 (4004, 2002)) (intPt 1 (6996, 2004)) ≤
      dist (q.boundaryParam t1) (q.boundaryParam t2) + 24 := by
    have h1 := dist_triangle (intPt 1 (4004, 2002)) (q.boundaryParam t1) (intPt 1 (6996, 2004))
    have h2 := dist_triangle (q.boundaryParam t1) (q.boundaryParam t2) (intPt 1 (6996, 2004))
    rw [dist_comm (intPt 1 (4004, 2002)) (q.boundaryParam t1)] at h1
    linarith
  have htria3 : dist (intPt 1 (6996, 2004)) (intPt 1 (7000, 10000)) ≤
      dist (q.boundaryParam t2) (q.boundaryParam t3) + 25 := by
    have h1 := dist_triangle (intPt 1 (6996, 2004)) (q.boundaryParam t2) (intPt 1 (7000, 10000))
    have h2 := dist_triangle (q.boundaryParam t2) (q.boundaryParam t3) (intPt 1 (7000, 10000))
    rw [dist_comm (intPt 1 (6996, 2004)) (q.boundaryParam t2)] at h1
    linarith
  have htria4 : dist (intPt 1 (7000, 10000)) (q.boundaryParam b) ≤
      dist (q.boundaryParam t3) (q.boundaryParam b) + 12 := by
    have h1 := dist_triangle (intPt 1 (7000, 10000)) (q.boundaryParam t3) (q.boundaryParam b)
    rw [dist_comm (intPt 1 (7000, 10000)) (q.boundaryParam t3)] at h1
    linarith
  linarith

private theorem corridor_inbound_bound {m : ℕ} [NeZero m] {q : Polygon ℂ m}
    (havoid : ∀ t : ℝ, ∃ p₀ ∉ polygonRelInterior sec3P, dist (q.boundaryParam t) p₀ ≤ 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (ha : 0 ≤ fPock (q.boundaryParam a)) (hb : fCham (q.boundaryParam b) ≤ 0) :
    dist (q.boundaryParam a) (intPt 1 (7000, 10000)) +
      dist (intPt 1 (4004, 2002)) (q.boundaryParam b) + 10916 ≤ polyArcLen q a b := by
  have hb_hall : fHall (q.boundaryParam b) ≤ 0 := by
    unfold fCham at hb
    unfold fHall
    have hx1 : 980 - (q.boundaryParam b).re ≤ 0 :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
    have hx2 : (q.boundaryParam b).re - 4006 ≤ 0 :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
    exact max_le (max_le hx1 (by linarith)) (le_trans (le_max_right _ _) hb)
  have hb_pock : fPock (q.boundaryParam b) ≤ 0 := le_trans (min_le_left _ _) hb_hall
  obtain ⟨t3, ht3, hf3⟩ := exists_crossing_between hab
    (continuous_fPock.comp q.continuous_boundaryParam).continuousOn (Or.inr ⟨hb_pock, ha⟩)
  change fPock (q.boundaryParam t3) = 0 at hf3
  obtain ⟨p3, hp3_out, hd3⟩ := havoid t3
  have hdist3 := gate_pock_loc hf3 hp3_out hd3
  have ht3_hall : 0 ≤ fHall (q.boundaryParam t3) := by
    have : fPock (q.boundaryParam t3) ≤ fHall (q.boundaryParam t3) := min_le_left _ _
    linarith
  obtain ⟨t2, ht2, hf2⟩ := exists_crossing_between ht3.2
    (continuous_fHall.comp q.continuous_boundaryParam).continuousOn (Or.inr ⟨hb_hall, ht3_hall⟩)
  obtain ⟨p2, hp2_out, hd2⟩ := havoid t2
  have ⟨hx2, hy2a, hy2b, hdist2⟩ := gate_hall_loc hf2 hp2_out hd2
  have ht2_cham : 0 ≤ fCham (q.boundaryParam t2) := by
    unfold fCham
    exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨t1, ht1, hf1⟩ := exists_crossing_between ht2.2
    (continuous_fCham.comp q.continuous_boundaryParam).continuousOn (Or.inr ⟨hb, ht2_cham⟩)
  obtain ⟨p1, hp1_out, hd1⟩ := havoid t1
  have ⟨hx1, hy1a, hy1b, hdist1⟩ := gate_cham_loc hf1 hp1_out hd1
  have hlen1 := dist_boundaryParam_le_polyArcLen q ha0 ht3.1
  have hlen2 := dist_boundaryParam_le_polyArcLen q (le_trans ha0 ht3.1) ht2.1
  have hlen3 := dist_boundaryParam_le_polyArcLen q (le_trans (le_trans ha0 ht3.1) ht2.1) ht1.1
  have hlen4 := dist_boundaryParam_le_polyArcLen q
    (le_trans (le_trans (le_trans ha0 ht3.1) ht2.1) ht1.1) ht1.2
  have hadd : polyArcLen q a b =
      polyArcLen q a t3 + polyArcLen q t3 t2 + polyArcLen q t2 t1 + polyArcLen q t1 b := by
    rw [polyArcLen_add q a t3 t2, polyArcLen_add q a t2 t1, polyArcLen_add q a t1 b]
  have hdc2c1 : (2992 : ℝ) ≤ dist (intPt 1 (6996, 2004)) (intPt 1 (4004, 2002)) := by
    rw [dist_complex_eq_sqrt, Real.le_sqrt (by norm_num) (by positivity)]
    simp [intPt_re, intPt_im]; norm_num
  have hdc1lid : (7996 : ℝ) ≤ dist (intPt 1 (7000, 10000)) (intPt 1 (6996, 2004)) := by
    rw [dist_complex_eq_sqrt, Real.le_sqrt (by norm_num) (by positivity)]
    simp [intPt_re, intPt_im]; norm_num
  have htria1 : dist (q.boundaryParam a) (intPt 1 (7000, 10000)) ≤
      dist (q.boundaryParam a) (q.boundaryParam t3) + 12 := by
    linarith [dist_triangle (q.boundaryParam a) (q.boundaryParam t3) (intPt 1 (7000, 10000))]
  have htria2 : dist (intPt 1 (7000, 10000)) (intPt 1 (6996, 2004)) ≤
      dist (q.boundaryParam t3) (q.boundaryParam t2) + 25 := by
    have h1 := dist_triangle (intPt 1 (7000, 10000)) (q.boundaryParam t3) (intPt 1 (6996, 2004))
    have h2 := dist_triangle (q.boundaryParam t3) (q.boundaryParam t2) (intPt 1 (6996, 2004))
    rw [dist_comm (intPt 1 (7000, 10000)) (q.boundaryParam t3)] at h1
    linarith
  have htria3 : dist (intPt 1 (6996, 2004)) (intPt 1 (4004, 2002)) ≤
      dist (q.boundaryParam t2) (q.boundaryParam t1) + 24 := by
    have h1 := dist_triangle (intPt 1 (6996, 2004)) (q.boundaryParam t2) (intPt 1 (4004, 2002))
    have h2 := dist_triangle (q.boundaryParam t2) (q.boundaryParam t1) (intPt 1 (4004, 2002))
    rw [dist_comm (intPt 1 (6996, 2004)) (q.boundaryParam t2)] at h1
    linarith
  have htria4 : dist (intPt 1 (4004, 2002)) (q.boundaryParam b) ≤
      dist (q.boundaryParam t1) (q.boundaryParam b) + 11 := by
    have h1 := dist_triangle (intPt 1 (4004, 2002)) (q.boundaryParam t1) (q.boundaryParam b)
    rw [dist_comm (intPt 1 (4004, 2002)) (q.boundaryParam t1)] at h1
    linarith
  linarith

/-! ### Exact 5-point TSP lower bounds for the outer hull and inner chamber -/

private theorem dist_ge_int {a b : ℤ × ℤ} (c : ℝ) (hc : 0 ≤ c)
    (hsq : c ^ 2 ≤ ((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2) :
    c ≤ dist (intPt 1 a) (intPt 1 b) := by
  rw [dist_complex_eq_sqrt, Real.le_sqrt hc (by positivity)]
  simpa [intPt_re, intPt_im] using hsq

private noncomputable def outer5Pt : Fin 4 → ℂ
  | 0 => intPt 1 (10000, -100)
  | 1 => intPt 1 (10010, 9000)
  | 2 => intPt 1 (7000, 10000)
  | 3 => intPt 1 (-10, 9005)

private theorem outer5_tsp_lb (σ : Equiv.Perm (Fin 4)) :
    (38356 : ℝ) ≤ dist (intPt 1 (0, 0)) (outer5Pt (σ 0)) +
      dist (outer5Pt (σ 0)) (outer5Pt (σ 1)) +
      dist (outer5Pt (σ 1)) (outer5Pt (σ 2)) +
      dist (outer5Pt (σ 2)) (outer5Pt (σ 3)) +
      dist (outer5Pt (σ 3)) (intPt 1 (0, 0)) := by
  have d01 : (10000 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (10000, -100)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d02 : (13461 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (10010, 9000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d03 : (12206 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (7000, 10000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d04 : (9005 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d12 : (9100 : ℝ) ≤ dist (intPt 1 (10000, -100)) (intPt 1 (10010, 9000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d13 : (10536 : ℝ) ≤ dist (intPt 1 (10000, -100)) (intPt 1 (7000, 10000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d14 : (13531 : ℝ) ≤ dist (intPt 1 (10000, -100)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d23 : (3171 : ℝ) ≤ dist (intPt 1 (10010, 9000)) (intPt 1 (7000, 10000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d24 : (10020 : ℝ) ≤ dist (intPt 1 (10010, 9000)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d34 : (7080 : ℝ) ≤ dist (intPt 1 (7000, 10000)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d10 := dist_comm (intPt 1 (0, 0)) (intPt 1 (10000, -100)) ▸ d01
  have d20 := dist_comm (intPt 1 (0, 0)) (intPt 1 (10010, 9000)) ▸ d02
  have d30 := dist_comm (intPt 1 (0, 0)) (intPt 1 (7000, 10000)) ▸ d03
  have d40 := dist_comm (intPt 1 (0, 0)) (intPt 1 (-10, 9005)) ▸ d04
  have d21 := dist_comm (intPt 1 (10000, -100)) (intPt 1 (10010, 9000)) ▸ d12
  have d31 := dist_comm (intPt 1 (10000, -100)) (intPt 1 (7000, 10000)) ▸ d13
  have d41 := dist_comm (intPt 1 (10000, -100)) (intPt 1 (-10, 9005)) ▸ d14
  have d32 := dist_comm (intPt 1 (10010, 9000)) (intPt 1 (7000, 10000)) ▸ d23
  have d42 := dist_comm (intPt 1 (10010, 9000)) (intPt 1 (-10, 9005)) ▸ d24
  have d43 := dist_comm (intPt 1 (7000, 10000)) (intPt 1 (-10, 9005)) ▸ d34
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  generalize σ 0 = a0 at h01 h02 h03 ⊢
  generalize σ 1 = a1 at h01 h12 h13 ⊢
  generalize σ 2 = a2 at h02 h12 h23 ⊢
  generalize σ 3 = a3 at h03 h13 h23 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
    first | contradiction | (dsimp [outer5Pt]; linarith)

private noncomputable def cham5Pt : Fin 4 → ℂ
  | 0 => intPt 1 (2502, 5599)
  | 1 => intPt 1 (1001, 6003)
  | 2 => intPt 1 (2501, 8000)
  | 3 => intPt 1 (3999, 6001)

private theorem cham5_tsp_lb (σ : Equiv.Perm (Fin 4)) :
    (14446 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (cham5Pt (σ 0)) +
      dist (cham5Pt (σ 0)) (cham5Pt (σ 1)) +
      dist (cham5Pt (σ 1)) (cham5Pt (σ 2)) +
      dist (cham5Pt (σ 2)) (cham5Pt (σ 3)) +
      dist (cham5Pt (σ 3)) (intPt 1 (4004, 2002)) := by
  have d01 : (3898 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (intPt 1 (2502, 5599)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d02 : (5002 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (intPt 1 (1001, 6003)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d03 : (6183 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (intPt 1 (2501, 8000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d04 : (3999 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (intPt 1 (3999, 6001)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d12 : (1554 : ℝ) ≤ dist (intPt 1 (2502, 5599)) (intPt 1 (1001, 6003)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d13 : (2401 : ℝ) ≤ dist (intPt 1 (2502, 5599)) (intPt 1 (2501, 8000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d14 : (1550 : ℝ) ≤ dist (intPt 1 (2502, 5599)) (intPt 1 (3999, 6001)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d23 : (2497 : ℝ) ≤ dist (intPt 1 (1001, 6003)) (intPt 1 (2501, 8000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d24 : (2998 : ℝ) ≤ dist (intPt 1 (1001, 6003)) (intPt 1 (3999, 6001)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d34 : (2498 : ℝ) ≤ dist (intPt 1 (2501, 8000)) (intPt 1 (3999, 6001)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d10 := dist_comm (intPt 1 (4004, 2002)) (intPt 1 (2502, 5599)) ▸ d01
  have d20 := dist_comm (intPt 1 (4004, 2002)) (intPt 1 (1001, 6003)) ▸ d02
  have d30 := dist_comm (intPt 1 (4004, 2002)) (intPt 1 (2501, 8000)) ▸ d03
  have d40 := dist_comm (intPt 1 (4004, 2002)) (intPt 1 (3999, 6001)) ▸ d04
  have d21 := dist_comm (intPt 1 (2502, 5599)) (intPt 1 (1001, 6003)) ▸ d12
  have d31 := dist_comm (intPt 1 (2502, 5599)) (intPt 1 (2501, 8000)) ▸ d13
  have d41 := dist_comm (intPt 1 (2502, 5599)) (intPt 1 (3999, 6001)) ▸ d14
  have d32 := dist_comm (intPt 1 (1001, 6003)) (intPt 1 (2501, 8000)) ▸ d23
  have d42 := dist_comm (intPt 1 (1001, 6003)) (intPt 1 (3999, 6001)) ▸ d24
  have d43 := dist_comm (intPt 1 (2501, 8000)) (intPt 1 (3999, 6001)) ▸ d34
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  generalize σ 0 = a0 at h01 h02 h03 ⊢
  generalize σ 1 = a1 at h01 h12 h13 ⊢
  generalize σ 2 = a2 at h02 h12 h23 ⊢
  generalize σ 3 = a3 at h03 h13 h23 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
    first | contradiction | (dsimp [cham5Pt]; linarith)

private theorem dist_shift_le {a b a' b' : ℂ} {ea eb : ℝ}
    (ha : dist a a' ≤ ea) (hb : dist b b' ≤ eb) :
    dist a' b' - ea - eb ≤ dist a b := by
  have h1 := dist_triangle a' a b'
  have h2 := dist_triangle a b b'
  rw [dist_comm a' a] at h1
  linarith

private theorem dist_affineSegment_le {a b c x : ℂ} {r : ℝ}
    (hx : x ∈ affineSegment ℝ a b) (ha : dist a c ≤ r) (hb : dist b c ≤ r) :
    dist x c ≤ r := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [AffineMap.lineMap_apply_module, dist_eq_norm]
  have hsub : ((1 - t) • a + t • b) - c = (1 - t) • (a - c) + t • (b - c) := by module
  rw [hsub]
  calc
    ‖(1 - t) • (a - c) + t • (b - c)‖
      ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - c)‖ := norm_add_le _ _
    _ = (1 - t) * dist a c + t * dist b c := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1, ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ (1 - t) * r + t * r := by nlinarith [ht.1, ht.2]
    _ = r := by ring

private theorem sec3_perim_case1 {m : ℕ} [NeZero m] {q : Polygon ℂ m}
    (havoid : ∀ t : ℝ, ∃ p₀ ∉ polygonRelInterior sec3P, dist (q.boundaryParam t) p₀ ≤ 1)
    {t0 tz1 tz2 tz3 cMin cMax : ℝ}
    (ht0 : 0 ≤ t0)
    (htz1 : tz1 ∈ Icc t0 (t0 + (m : ℝ))) (htz2 : tz2 ∈ Icc t0 (t0 + (m : ℝ)))
    (htz3 : tz3 ∈ Icc t0 (t0 + (m : ℝ)))
    (hcMin : cMin ∈ Icc t0 (t0 + (m : ℝ))) (hcMax : cMax ∈ Icc t0 (t0 + (m : ℝ)))
    (hP0 : 0 ≤ fPock (q.boundaryParam t0)) (hP1 : 0 ≤ fPock (q.boundaryParam tz1))
    (hP2 : 0 ≤ fPock (q.boundaryParam tz2)) (hP3 : 0 ≤ fPock (q.boundaryParam tz3))
    (hCmin : fCham (q.boundaryParam cMin) ≤ 0) (hCmax : fCham (q.boundaryParam cMax) ≤ 0)
    (dz0 : dist (q.boundaryParam t0) (intPt 1 (0, 0)) ≤ 6)
    (dz1 : dist (q.boundaryParam tz1) (intPt 1 (10000, -100)) ≤ 6)
    (dz2 : dist (q.boundaryParam tz2) (intPt 1 (10010, 9000)) ≤ 7)
    (dz3 : dist (q.boundaryParam tz3) (intPt 1 (-10, 9005)) ≤ 8)
    (hsplit : (cMin ≤ tz1 ∧ tz1 ≤ cMax) ∨ (cMin ≤ tz2 ∧ tz2 ≤ cMax) ∨
      (cMin ≤ tz3 ∧ tz3 ≤ cMax)) :
    (74480 : ℝ) ≤ polygonPerimeter q := by
  let tz : Fin 3 → ℝ := ![tz1, tz2, tz3]
  let σO := Tuple.sort tz
  have ho01 : tz (σO 0) ≤ tz (σO 1) := Tuple.monotone_sort tz (by decide : (0 : Fin 3) ≤ 1)
  have ho12 : tz (σO 1) ≤ tz (σO 2) := Tuple.monotone_sort tz (by decide : (1 : Fin 3) ≤ 2)
  have htz_mem : ∀ i : Fin 3, tz i ∈ Icc t0 (t0 + (m : ℝ)) := fun i ↦ by
    fin_cases i <;> assumption
  have htz_P : ∀ i : Fin 3, 0 ≤ fPock (q.boundaryParam (tz i)) := fun i ↦ by
    fin_cases i
    · simpa [tz] using hP1
    · simpa [tz] using hP2
    · simpa [tz] using hP3
  have harc_bonus : ∀ {x y w : ℝ}, 0 ≤ x → x ≤ w → w ≤ y →
      0 ≤ fPock (q.boundaryParam x) → 0 ≤ fPock (q.boundaryParam y) →
      fCham (q.boundaryParam w) ≤ 0 →
      dist (q.boundaryParam x) (q.boundaryParam y) + 21832 ≤ polyArcLen q x y := by
    intro x y w hx0 hxw hwy hxP hyP hwC
    have h1 := corridor_inbound_bound havoid hx0 hxw hxP hwC
    have h2 := corridor_outbound_bound havoid (le_trans hx0 hxw) hwy hwC hyP
    have htr := dist_triangle (q.boundaryParam x) (intPt 1 (7000, 10000)) (q.boundaryParam y)
    have hadd := polyArcLen_add q x w y
    linarith [dist_nonneg (x := intPt 1 (4004, 2002)) (y := q.boundaryParam w),
      dist_nonneg (x := q.boundaryParam w) (y := intPt 1 (4004, 2002))]
  set s0 := tz (σO 0); set s1 := tz (σO 1); set s2 := tz (σO 2)
  have hs0_m := htz_mem (σO 0); have hs2_m := htz_mem (σO 2)
  have hL0 := dist_boundaryParam_le_polyArcLen q ht0 hs0_m.1
  have hL1 := dist_boundaryParam_le_polyArcLen q (le_trans ht0 hs0_m.1) ho01
  have hL2 := dist_boundaryParam_le_polyArcLen q (le_trans (le_trans ht0 hs0_m.1) ho01) ho12
  have hL3 := dist_boundaryParam_le_polyArcLen q
    (le_trans (le_trans (le_trans ht0 hs0_m.1) ho01) ho12) hs2_m.2
  have hperim_eq : polyArcLen q t0 s0 + polyArcLen q s0 s1 + polyArcLen q s1 s2 +
      polyArcLen q s2 (t0 + (m : ℝ)) = polygonPerimeter q := by
    rw [polyArcLen_add q t0 s0 s1, polyArcLen_add q t0 s1 s2,
      polyArcLen_add q t0 s2 (t0 + (m : ℝ)), polyArcLen_period q ht0]
  have h2bonus : dist (q.boundaryParam t0) (q.boundaryParam s0) +
      dist (q.boundaryParam s0) (q.boundaryParam s1) +
      dist (q.boundaryParam s1) (q.boundaryParam s2) +
      dist (q.boundaryParam s2) (q.boundaryParam (t0 + (m : ℝ))) + 43664 ≤
      polygonPerimeter q := by
    have hP4 : 0 ≤ fPock (q.boundaryParam (t0 + (m : ℝ))) := by
      rw [q.periodic_boundaryParam]; exact hP0
    have hs_sep : (cMin ≤ s0 ∧ s0 ≤ cMax) ∨ (cMin ≤ s1 ∧ s1 ≤ cMax) ∨
        (cMin ≤ s2 ∧ s2 ≤ cMax) := by
      rcases hsplit with h1 | h2 | h3
      · obtain ⟨k, hk⟩ := σO.surjective 0
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · left; dsimp only [s0]; rw [hk]; exact h1
        · right; left; dsimp only [s1]; rw [hk]; exact h1
        · right; right; dsimp only [s2]; rw [hk]; exact h1
      · obtain ⟨k, hk⟩ := σO.surjective 1
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · left; dsimp only [s0]; rw [hk]; exact h2
        · right; left; dsimp only [s1]; rw [hk]; exact h2
        · right; right; dsimp only [s2]; rw [hk]; exact h2
      · obtain ⟨k, hk⟩ := σO.surjective 2
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · left; dsimp only [s0]; rw [hk]; exact h3
        · right; left; dsimp only [s1]; rw [hk]; exact h3
        · right; right; dsimp only [s2]; rw [hk]; exact h3
    rcases hs_sep with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hA := harc_bonus ht0 hcMin.1 ha hP0 (htz_P (σO 0)) hCmin
      by_cases hc1 : cMax ≤ s1
      · have hB := harc_bonus (le_trans ht0 hs0_m.1) hb hc1 (htz_P (σO 0)) (htz_P (σO 1)) hCmax
        linarith
      · by_cases hc2 : cMax ≤ s2
        · have hB := harc_bonus (le_trans (le_trans ht0 hs0_m.1) ho01) (by linarith) hc2
            (htz_P (σO 1)) (htz_P (σO 2)) hCmax
          linarith
        · have hB := harc_bonus (le_trans (le_trans (le_trans ht0 hs0_m.1) ho01) ho12)
            (by linarith) hcMax.2 (htz_P (σO 2)) hP4 hCmax
          linarith
    · by_cases hc0 : cMin ≤ s0
      · have hA := harc_bonus ht0 hcMin.1 hc0 hP0 (htz_P (σO 0)) hCmin
        by_cases hc2 : cMax ≤ s2
        · have hB := harc_bonus (le_trans (le_trans ht0 hs0_m.1) ho01) hb hc2
            (htz_P (σO 1)) (htz_P (σO 2)) hCmax
          linarith
        · have hB := harc_bonus (le_trans (le_trans (le_trans ht0 hs0_m.1) ho01) ho12)
            (by linarith) hcMax.2 (htz_P (σO 2)) hP4 hCmax
          linarith
      · have hA := harc_bonus (le_trans ht0 hs0_m.1) (by linarith) ha
          (htz_P (σO 0)) (htz_P (σO 1)) hCmin
        by_cases hc2 : cMax ≤ s2
        · have hB := harc_bonus (le_trans (le_trans ht0 hs0_m.1) ho01) hb hc2
            (htz_P (σO 1)) (htz_P (σO 2)) hCmax
          linarith
        · have hB := harc_bonus (le_trans (le_trans (le_trans ht0 hs0_m.1) ho01) ho12)
            (by linarith) hcMax.2 (htz_P (σO 2)) hP4 hCmax
          linarith
    · have hB := harc_bonus (le_trans (le_trans (le_trans ht0 hs0_m.1) ho01) ho12)
        hb hcMax.2 (htz_P (σO 2)) hP4 hCmax
      by_cases hc0 : cMin ≤ s0
      · have hA := harc_bonus ht0 hcMin.1 hc0 hP0 (htz_P (σO 0)) hCmin
        linarith
      · by_cases hc1 : cMin ≤ s1
        · have hA := harc_bonus (le_trans ht0 hs0_m.1) (by linarith) hc1
            (htz_P (σO 0)) (htz_P (σO 1)) hCmin
          linarith
        · have hA := harc_bonus (le_trans (le_trans ht0 hs0_m.1) ho01) (by linarith) ha
            (htz_P (σO 1)) (htz_P (σO 2)) hCmin
          linarith
  rw [q.periodic_boundaryParam] at h2bonus
  have d01 : (10000 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (10000, -100)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d02 : (13461 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (10010, 9000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d03 : (9005 : ℝ) ≤ dist (intPt 1 (0, 0)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d12 : (9100 : ℝ) ≤ dist (intPt 1 (10000, -100)) (intPt 1 (10010, 9000)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d13 : (13531 : ℝ) ≤ dist (intPt 1 (10000, -100)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  have d23 : (10020 : ℝ) ≤ dist (intPt 1 (10010, 9000)) (intPt 1 (-10, 9005)) :=
    dist_ge_int _ (by norm_num) (by norm_num)
  let outer3Pt : Fin 3 → ℂ :=
    ![intPt 1 (10000, -100), intPt 1 (10010, 9000), intPt 1 (-10, 9005)]
  have hpt : ∀ i : Fin 3, dist (q.boundaryParam (tz i)) (outer3Pt i) ≤ 8 := fun i ↦ by
    fin_cases i
    · simpa [tz, outer3Pt] using dz1.trans (by norm_num)
    · simpa [tz, outer3Pt] using dz2.trans (by norm_num)
    · simpa [tz, outer3Pt] using dz3
  have ha := dist_shift_le (dz0.trans (by norm_num : (6 : ℝ) ≤ 8)) (hpt (σO 0))
  have hb := dist_shift_le (hpt (σO 0)) (hpt (σO 1))
  have hc := dist_shift_le (hpt (σO 1)) (hpt (σO 2))
  have hd := dist_shift_le (hpt (σO 2)) (dz0.trans (by norm_num : (6 : ℝ) ≤ 8))
  have h01 : σO 0 ≠ σO 1 := σO.injective.ne (by decide)
  have h02 : σO 0 ≠ σO 2 := σO.injective.ne (by decide)
  have h12 : σO 1 ≠ σO 2 := σO.injective.ne (by decide)
  have d10 := dist_comm (intPt 1 (0, 0)) (intPt 1 (10000, -100)) ▸ d01
  have d20 := dist_comm (intPt 1 (0, 0)) (intPt 1 (10010, 9000)) ▸ d02
  have d30 := dist_comm (intPt 1 (0, 0)) (intPt 1 (-10, 9005)) ▸ d03
  have d21 := dist_comm (intPt 1 (10000, -100)) (intPt 1 (10010, 9000)) ▸ d12
  have d31 := dist_comm (intPt 1 (10000, -100)) (intPt 1 (-10, 9005)) ▸ d13
  have d32 := dist_comm (intPt 1 (10010, 9000)) (intPt 1 (-10, 9005)) ▸ d23
  dsimp only [s0, s1, s2] at h2bonus
  generalize σO 0 = i0 at h01 h02 ha hb h2bonus
  generalize σO 1 = i1 at h01 h12 hb hc h2bonus
  generalize σO 2 = i2 at h02 h12 hc hd h2bonus
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    first | contradiction | (dsimp [outer3Pt] at ha hb hc hd h2bonus; linarith)

private theorem sec3_perim_case2 {m : ℕ} [NeZero m] {q : Polygon ℂ m}
    (havoid : ∀ t : ℝ, ∃ p₀ ∉ polygonRelInterior sec3P, dist (q.boundaryParam t) p₀ ≤ 1)
    {t0 tz1 tz2 tz3 cMin cMax : ℝ}
    (ht0 : 0 ≤ t0)
    (htz1 : tz1 ∈ Icc t0 (t0 + (m : ℝ))) (htz2 : tz2 ∈ Icc t0 (t0 + (m : ℝ)))
    (htz3 : tz3 ∈ Icc t0 (t0 + (m : ℝ)))
    (hcMin : cMin ∈ Icc t0 (t0 + (m : ℝ))) (hcMax : cMax ∈ Icc t0 (t0 + (m : ℝ)))
    (hcMinMax : cMin ≤ cMax)
    (hP0 : 0 ≤ fPock (q.boundaryParam t0)) (hP1 : 0 ≤ fPock (q.boundaryParam tz1))
    (hP2 : 0 ≤ fPock (q.boundaryParam tz2)) (hP3 : 0 ≤ fPock (q.boundaryParam tz3))
    (hCmin : fCham (q.boundaryParam cMin) ≤ 0) (hCmax : fCham (q.boundaryParam cMax) ≤ 0)
    (dz0 : dist (q.boundaryParam t0) (intPt 1 (0, 0)) ≤ 6)
    (dz1 : dist (q.boundaryParam tz1) (intPt 1 (10000, -100)) ≤ 6)
    (dz2 : dist (q.boundaryParam tz2) (intPt 1 (10010, 9000)) ≤ 7)
    (dz3 : dist (q.boundaryParam tz3) (intPt 1 (-10, 9005)) ≤ 8)
    (hcham_len : (14406 : ℝ) ≤ dist (intPt 1 (4004, 2002)) (q.boundaryParam cMin) +
      polyArcLen q cMin cMax + dist (q.boundaryParam cMax) (intPt 1 (4004, 2002)))
    (hnosplit : ¬ ((cMin ≤ tz1 ∧ tz1 ≤ cMax) ∨ (cMin ≤ tz2 ∧ tz2 ≤ cMax) ∨
      (cMin ≤ tz3 ∧ tz3 ≤ cMax))) :
    (74480 : ℝ) ≤ polygonPerimeter q := by
  push Not at hnosplit
  let tO : Fin 4 → ℝ := ![tz1, tz2, tz3, cMin]
  let σO := Tuple.sort tO
  have ho01 : tO (σO 0) ≤ tO (σO 1) := Tuple.monotone_sort tO (by decide : (0 : Fin 4) ≤ 1)
  have ho12 : tO (σO 1) ≤ tO (σO 2) := Tuple.monotone_sort tO (by decide : (1 : Fin 4) ≤ 2)
  have ho23 : tO (σO 2) ≤ tO (σO 3) := Tuple.monotone_sort tO (by decide : (2 : Fin 4) ≤ 3)
  have hblock : ∀ i : Fin 4, i ≠ 3 → tO i < cMin ∨ cMax < tO i := by
    intro i hi
    fin_cases i
    · by_cases h : cMin ≤ tz1
      · exact Or.inr (hnosplit.1 h)
      · exact Or.inl (lt_of_not_ge h)
    · by_cases h : cMin ≤ tz2
      · exact Or.inr (hnosplit.2.1 h)
      · exact Or.inl (lt_of_not_ge h)
    · by_cases h : cMin ≤ tz3
      · exact Or.inr (hnosplit.2.2 h)
      · exact Or.inl (lt_of_not_ge h)
    · exact absurd rfl hi
  have hP_slot : ∀ i : Fin 4, i ≠ 3 → 0 ≤ fPock (q.boundaryParam (tO i)) := by
    intro i hi; fin_cases i
    · simpa [tO] using hP1
    · simpa [tO] using hP2
    · simpa [tO] using hP3
    · exact absurd rfl hi
  let sw : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let ef : Fin 4 → ℝ := fun i ↦ match i with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 0
  have hsw0 : sw 0 = 0 := by decide
  have hsw1 : sw 1 = 1 := by decide
  have hsw2 : sw 2 = 3 := by decide
  have hsw3' : sw 3 = 2 := by decide
  have hE_sw : ∀ i : Fin 4, i ≠ 3 →
      dist (q.boundaryParam (tO i)) (outer5Pt (sw i)) ≤ ef i := by
    intro i hi
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [hsw0]; simpa [tO, outer5Pt, ef] using dz1
    · rw [hsw1]; simpa [tO, outer5Pt, ef] using dz2
    · rw [hsw2]; simpa [tO, outer5Pt, ef] using dz3
    · exact absurd rfl hi
  have hsw3 : outer5Pt (sw 3) = intPt 1 (7000, 10000) := by rw [hsw3']; rfl
  have hP4 : 0 ≤ fPock (q.boundaryParam (t0 + (m : ℝ))) := by
    rw [q.periodic_boundaryParam]; exact hP0
  have htO_mem : ∀ i : Fin 4, tO i ∈ Icc t0 (t0 + (m : ℝ)) := fun i ↦ by
    fin_cases i <;> assumption
  have hcomb_corridor : ∀ {x y : ℝ}, 0 ≤ x → x ≤ cMin → cMax ≤ y →
      0 ≤ fPock (q.boundaryParam x) → 0 ≤ fPock (q.boundaryParam y) →
      dist (q.boundaryParam x) (intPt 1 (7000, 10000)) +
        dist (intPt 1 (7000, 10000)) (q.boundaryParam y) + 21832 + 14406 ≤
        polyArcLen q x y := by
    intro x y hx0 hxc hcy hxP hyP
    have hin := corridor_inbound_bound havoid hx0 hxc hxP hCmin
    have hout := corridor_outbound_bound havoid (le_trans (le_trans hx0 hxc) hcMinMax) hcy hCmax hyP
    have hadd : polyArcLen q x y =
        polyArcLen q x cMin + polyArcLen q cMin cMax + polyArcLen q cMax y := by
      rw [polyArcLen_add q x cMin cMax, polyArcLen_add q x cMax y]
    linarith
  have htspO := outer5_tsp_lb (σO.trans sw)
  simp only [Equiv.trans_apply] at htspO
  have h_err_sum : ef (σO 0) + ef (σO 1) + ef (σO 2) + ef (σO 3) = 21 := by
    have h1 : ∑ i : Fin 4, ef (σO i) = ∑ i : Fin 4, ef i := Equiv.sum_comp σO ef
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
    have hrhs : ef 0 + ef 1 + ef 2 + ef 3 = 21 := by dsimp [ef]; norm_num
    linarith
  obtain ⟨k, hk⟩ := σO.surjective 3
  have h_i_ne3 : ∀ j : Fin 4, j ≠ k → σO j ≠ 3 := fun j hj heq ↦
    hj (σO.injective (heq.trans hk.symm))
  have h_gt_cMax : ∀ j : Fin 4, k < j → cMax ≤ tO (σO j) := by
    intro j hkj
    have hle : cMin ≤ tO (σO j) := by
      have hmono : tO (σO k) ≤ tO (σO j) := Tuple.monotone_sort tO (le_of_lt hkj)
      rw [hk] at hmono; exact hmono
    rcases hblock (σO j) (h_i_ne3 j (ne_of_gt hkj)) with hlt | hgt
    · linarith
    · exact le_of_lt hgt
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · have h1 := hcomb_corridor ht0 hcMin.1 (h_gt_cMax 1 (by decide))
      hP0 (hP_slot (σO 1) (h_i_ne3 1 (by decide)))
    have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ht0 (htO_mem (σO 1)).1) ho12
    have h3 := dist_boundaryParam_le_polyArcLen q
      (le_trans (le_trans ht0 (htO_mem (σO 1)).1) ho12) ho23
    have h4 := dist_boundaryParam_le_polyArcLen q
      (le_trans (le_trans (le_trans ht0 (htO_mem (σO 1)).1) ho12) ho23) (htO_mem (σO 3)).2
    have hper : polyArcLen q t0 (tO (σO 1)) + polyArcLen q (tO (σO 1)) (tO (σO 2)) +
        polyArcLen q (tO (σO 2)) (tO (σO 3)) +
        polyArcLen q (tO (σO 3)) (t0 + (m : ℝ)) = polygonPerimeter q := by
      rw [polyArcLen_add q t0 (tO (σO 1)) (tO (σO 2)),
        polyArcLen_add q t0 (tO (σO 2)) (tO (σO 3)),
        polyArcLen_add q t0 (tO (σO 3)) (t0 + (m : ℝ)), polyArcLen_period q ht0]
    rw [q.periodic_boundaryParam] at h4
    have s0 := dist_shift_le dz0 (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 0))) ≤ 0 by
      rw [hk, hsw3]; simp)
    have s1 := dist_shift_le (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 0))) ≤ 0 by
      rw [hk, hsw3]; simp) (hE_sw (σO 1) (h_i_ne3 1 (by decide)))
    have s2 := dist_shift_le (hE_sw (σO 1) (h_i_ne3 1 (by decide)))
      (hE_sw (σO 2) (h_i_ne3 2 (by decide)))
    have s3 := dist_shift_le (hE_sw (σO 2) (h_i_ne3 2 (by decide)))
      (hE_sw (σO 3) (h_i_ne3 3 (by decide)))
    have s4 := dist_shift_le (hE_sw (σO 3) (h_i_ne3 3 (by decide))) dz0
    have hk0 : ef (σO 0) = 0 := by rw [hk]
    linarith
  · have h0 := dist_boundaryParam_le_polyArcLen q ht0 (htO_mem (σO 0)).1
    have h1 := hcomb_corridor (le_trans ht0 (htO_mem (σO 0)).1)
      (by simpa [tO, hk] using ho01) (h_gt_cMax 2 (by decide))
      (hP_slot (σO 0) (h_i_ne3 0 (by decide))) (hP_slot (σO 2) (h_i_ne3 2 (by decide)))
    have h2 := dist_boundaryParam_le_polyArcLen q (le_trans ht0 (htO_mem (σO 2)).1) ho23
    have h3 := dist_boundaryParam_le_polyArcLen q
      (le_trans (le_trans ht0 (htO_mem (σO 2)).1) ho23) (htO_mem (σO 3)).2
    have hper : polyArcLen q t0 (tO (σO 0)) + polyArcLen q (tO (σO 0)) (tO (σO 2)) +
        polyArcLen q (tO (σO 2)) (tO (σO 3)) +
        polyArcLen q (tO (σO 3)) (t0 + (m : ℝ)) = polygonPerimeter q := by
      rw [polyArcLen_add q t0 (tO (σO 0)) (tO (σO 2)),
        polyArcLen_add q t0 (tO (σO 2)) (tO (σO 3)),
        polyArcLen_add q t0 (tO (σO 3)) (t0 + (m : ℝ)), polyArcLen_period q ht0]
    rw [q.periodic_boundaryParam] at h3
    have s0 := dist_shift_le dz0 (hE_sw (σO 0) (h_i_ne3 0 (by decide)))
    have s1 := dist_shift_le (hE_sw (σO 0) (h_i_ne3 0 (by decide)))
      (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 1))) ≤ 0 by rw [hk, hsw3]; simp)
    have s2 := dist_shift_le
      (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 1))) ≤ 0 by rw [hk, hsw3]; simp)
      (hE_sw (σO 2) (h_i_ne3 2 (by decide)))
    have s3 := dist_shift_le (hE_sw (σO 2) (h_i_ne3 2 (by decide)))
      (hE_sw (σO 3) (h_i_ne3 3 (by decide)))
    have s4 := dist_shift_le (hE_sw (σO 3) (h_i_ne3 3 (by decide))) dz0
    have hk1 : ef (σO 1) = 0 := by rw [hk]
    linarith
  · have h0 := dist_boundaryParam_le_polyArcLen q ht0 (htO_mem (σO 0)).1
    have h1 := dist_boundaryParam_le_polyArcLen q (le_trans ht0 (htO_mem (σO 0)).1) ho01
    have h2 := hcomb_corridor (le_trans ht0 (htO_mem (σO 1)).1)
      (by simpa [tO, hk] using ho12) (h_gt_cMax 3 (by decide))
      (hP_slot (σO 1) (h_i_ne3 1 (by decide))) (hP_slot (σO 3) (h_i_ne3 3 (by decide)))
    have h3 := dist_boundaryParam_le_polyArcLen q
      (le_trans ht0 (htO_mem (σO 3)).1) (htO_mem (σO 3)).2
    have hper : polyArcLen q t0 (tO (σO 0)) + polyArcLen q (tO (σO 0)) (tO (σO 1)) +
        polyArcLen q (tO (σO 1)) (tO (σO 3)) +
        polyArcLen q (tO (σO 3)) (t0 + (m : ℝ)) = polygonPerimeter q := by
      rw [polyArcLen_add q t0 (tO (σO 0)) (tO (σO 1)),
        polyArcLen_add q t0 (tO (σO 1)) (tO (σO 3)),
        polyArcLen_add q t0 (tO (σO 3)) (t0 + (m : ℝ)), polyArcLen_period q ht0]
    rw [q.periodic_boundaryParam] at h3
    have s0 := dist_shift_le dz0 (hE_sw (σO 0) (h_i_ne3 0 (by decide)))
    have s1 := dist_shift_le (hE_sw (σO 0) (h_i_ne3 0 (by decide)))
      (hE_sw (σO 1) (h_i_ne3 1 (by decide)))
    have s2 := dist_shift_le (hE_sw (σO 1) (h_i_ne3 1 (by decide)))
      (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 2))) ≤ 0 by rw [hk, hsw3]; simp)
    have s3 := dist_shift_le
      (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 2))) ≤ 0 by rw [hk, hsw3]; simp)
      (hE_sw (σO 3) (h_i_ne3 3 (by decide)))
    have s4 := dist_shift_le (hE_sw (σO 3) (h_i_ne3 3 (by decide))) dz0
    have hk2 : ef (σO 2) = 0 := by rw [hk]
    linarith
  · have h0 := dist_boundaryParam_le_polyArcLen q ht0 (htO_mem (σO 0)).1
    have h1 := dist_boundaryParam_le_polyArcLen q (le_trans ht0 (htO_mem (σO 0)).1) ho01
    have h2 := dist_boundaryParam_le_polyArcLen q
      (le_trans (le_trans ht0 (htO_mem (σO 0)).1) ho01) ho12
    have h3 := hcomb_corridor (le_trans ht0 (htO_mem (σO 2)).1)
      (by simpa [tO, hk] using ho23) hcMax.2 (hP_slot (σO 2) (h_i_ne3 2 (by decide))) hP4
    have hper : polyArcLen q t0 (tO (σO 0)) + polyArcLen q (tO (σO 0)) (tO (σO 1)) +
        polyArcLen q (tO (σO 1)) (tO (σO 2)) +
        polyArcLen q (tO (σO 2)) (t0 + (m : ℝ)) = polygonPerimeter q := by
      rw [polyArcLen_add q t0 (tO (σO 0)) (tO (σO 1)),
        polyArcLen_add q t0 (tO (σO 1)) (tO (σO 2)),
        polyArcLen_add q t0 (tO (σO 2)) (t0 + (m : ℝ)), polyArcLen_period q ht0]
    rw [q.periodic_boundaryParam] at h3
    have s0 := dist_shift_le dz0 (hE_sw (σO 0) (h_i_ne3 0 (by decide)))
    have s1 := dist_shift_le (hE_sw (σO 0) (h_i_ne3 0 (by decide)))
      (hE_sw (σO 1) (h_i_ne3 1 (by decide)))
    have s2 := dist_shift_le (hE_sw (σO 1) (h_i_ne3 1 (by decide)))
      (hE_sw (σO 2) (h_i_ne3 2 (by decide)))
    have s3 := dist_shift_le (hE_sw (σO 2) (h_i_ne3 2 (by decide)))
      (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 3))) ≤ 0 by rw [hk, hsw3]; simp)
    have s4 := dist_shift_le
      (show dist (intPt 1 (7000, 10000)) (outer5Pt (sw (σO 3))) ≤ 0 by rw [hk, hsw3]; simp) dz0
    have hk3 : ef (σO 3) = 0 := by rw [hk]
    linarith

/-- **Refutation 3A (`main.tex:404-405`, Lemma 2 `\label{lem:caseiianal}`, Theorem 2):**
On the general-position J-hook polygons `(sec3P, sec3Q)` (`IsAlongside sec3P sec3Q`,
`IsPocketWithLid sec3P sec3Pocket p₁ p₂`, `sec3Q ⊆ rint(sec3Pocket)`), the vertex
`q_low = (2502, 5599)` uniquely maximizes distance from the lid line `p₁p₂` over `V(sec3Q)`, yet
**every** valid weakly simple polygon `R` whose boundary contains `q_low` satisfies
`polygonPerimeter sec3R0.toPolygon < polygonPerimeter R`, and hence
`¬ IsRelativeHullAlongside sec3P sec3Q R`. -/
theorem refute_sec3_farthest_vertex_on_relativeHull :
    GeneralPosition (polygonVertices sec3P.toPolygon ∪ polygonVertices sec3Q.toPolygon) ∧
    IsAlongside sec3P sec3Q ∧
    IsPocketWithLid sec3P sec3Pocket (intPt 1 (6997, 10001)) (intPt 1 (7003, 10000)) ∧
    polygonRegion sec3Q ⊆ polygonRelInterior sec3Pocket ∧
    intPt 1 (2502, 5599) ∈ polygonVertices sec3Q.toPolygon ∧
    (∀ q ∈ polygonVertices sec3Q.toPolygon, q ≠ intPt 1 (2502, 5599) →
      pointLineDist q (intPt 1 (6997, 10001)) (intPt 1 (7003, 10000)) <
        pointLineDist (intPt 1 (2502, 5599)) (intPt 1 (6997, 10001)) (intPt 1 (7003, 10000))) ∧
    ∀ (m : ℕ) (R : Polygon ℂ m),
      IsWeaklySimple R →
      polygonRegion sec3P ⊆ weakRegion R →
      polygonRelInterior sec3P ⊆ weakRelInterior R →
      weakRegion R ⊆ convexHull ℝ (polygonRegion sec3P) →
      Disjoint (weakRegion R) (polygonRelInterior sec3Q) →
      intPt 1 (2502, 5599) ∈ R.boundary ℝ →
      polygonPerimeter sec3R0.toPolygon < polygonPerimeter R ∧
      ¬ IsRelativeHullAlongside sec3P sec3Q R := by
  refine ⟨sec3_generalPosition, sec3_isAlongside, sec3_isPocket, sec3_Q_in_pocket,
    sec3_qlow_unique_farthest.1, sec3_qlow_unique_farthest.2, ?_⟩
  intro m R hws hP_sub hPint_sub hR_sub_CH hR_disj_Q hqlow_bd
  have hstrict : polygonPerimeter sec3R0.toPolygon < polygonPerimeter R := by
    have : NeZero m := ⟨by have := (isWeaklySimple_iff.mp hws).1; omega⟩
    -- 7 inside points in `polygonRelInterior sec3P ⊆ weakRelInterior R` and 7 outside points.
    set u0 : ℂ := intPt 1 (4, 4)
    set u1 : ℂ := intPt 1 (9996, -96)
    set u2 : ℂ := intPt 1 (10005, 8996)
    set u3 : ℂ := intPt 1 (-5, 9000)
    set uL : ℂ := intPt 1 (995, 6003)
    set uT : ℂ := intPt 1 (2501, 8006)
    set uR : ℂ := intPt 1 (4006, 6001)
    set v0 : ℂ := intPt 1 (-2, -2)
    set v1 : ℂ := intPt 1 (10002, -102)
    set v2 : ℂ := intPt 1 (10012, 9002)
    set v3 : ℂ := intPt 1 (-12, 9007)
    set vL : ℂ := intPt 1 (1003, 6003)
    set vT : ℂ := intPt 1 (2501, 7998)
    set vR : ℂ := intPt 1 (3997, 6001)
    have hcheck_inP : ∀ p : ℂ,
        (∀ i : Fin sec3CH.numVertices,
          0 < cross2D (sec3CH.toPolygon i) (sec3CH.toPolygon (finRotate sec3CH.numVertices i)) p) →
        p ∉ polygonRegion sec3A1 → p ∉ polygonRegion sec3A2 → p ∉ polygonRegion sec3A3 →
        p ∈ weakRelInterior R := fun p hCH h1 h2 h3 ↦
      hPint_sub (sec3P_relInterior_eq.1 ▸ ⟨sec3CH_chars.1 ▸ hCH, notMem_sec3Pocket_of_out h1 h2 h3⟩)
    have hcheck_outCH : ∀ p : ℂ, p ∉ polygonRegion sec3CH → p ∉ weakRegion R := fun p hp hmem ↦
      hp (sec3P_convexHull_eq ▸ hR_sub_CH hmem)
    have hcheck_inQ : ∀ p : ℂ,
        (∀ i : Fin sec3Q.numVertices,
          0 < cross2D (sec3Q.toPolygon i) (sec3Q.toPolygon (finRotate sec3Q.numVertices i)) p) →
        p ∉ weakRegion R := fun p hQ hmem ↦
      Set.disjoint_left.mp hR_disj_Q hmem (sec3Q_chars.1 ▸ hQ)
    have hu0 : u0 ∈ weakRelInterior R := hcheck_inP u0
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [u0, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [u0] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [u0] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [u0] at hb; linarith)
    have hu1 : u1 ∈ weakRelInterior R := hcheck_inP u1
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [u1, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [u1] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [u1] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [u1] at hb; linarith)
    have hu2 : u2 ∈ weakRelInterior R := hcheck_inP u2
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [u2, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [u2] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [u2] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [u2] at hb; linarith)
    have hu3 : u3 ∈ weakRelInterior R := hcheck_inP u3
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [u3, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [u3] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [u3] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [u3] at hb; linarith)
    have huL : uL ∈ weakRelInterior R := hcheck_inP uL
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [uL, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [uL] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [uL] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [uL] at hb; linarith)
    have huT : uT ∈ weakRelInterior R := hcheck_inP uT
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [uT, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [uT] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [uT] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [uT] at hb; linarith)
    have huR : uR ∈ weakRelInterior R := hcheck_inP uR
      (by rintro ⟨iv, hiv⟩; have hiv' : iv < 6 := sec3CH_numVertices ▸ hiv
          rw [sec3CH_v, sec3CH_rot, cross2D_eq]
          interval_cases iv <;>
            (simp [uR, sec3CHCoords_0, sec3CHCoords_1, sec3CHCoords_2, sec3CHCoords_3,
              sec3CHCoords_4, sec3CHCoords_5]; norm_num))
      (fun h ↦ by have hb := sec3A1_bounds h; simp [uR] at hb; linarith)
      (fun h ↦ by have hb := sec3A2_bounds h; simp [uR] at hb; linarith)
      (fun h ↦ by have hb := sec3A3_bounds h; simp [uR] at hb; linarith)
    have hv0 : v0 ∉ weakRegion R := hcheck_outCH v0 fun h ↦ by
      rw [sec3CH_chars.2.1] at h; have he := h ⟨0, by rw [sec3CH_numVertices]; decide⟩
      rw [sec3CH_v, sec3CH_rot, cross2D_eq] at he
      simp [v0, sec3CHCoords_0, sec3CHCoords_1] at he; linarith
    have hv1 : v1 ∉ weakRegion R := hcheck_outCH v1 fun h ↦ by
      rw [sec3CH_chars.2.1] at h; have he := h ⟨0, by rw [sec3CH_numVertices]; decide⟩
      rw [sec3CH_v, sec3CH_rot, cross2D_eq] at he
      simp [v1, sec3CHCoords_0, sec3CHCoords_1] at he; linarith
    have hv2 : v2 ∉ weakRegion R := hcheck_outCH v2 fun h ↦ by
      rw [sec3CH_chars.2.1] at h; have he := h ⟨1, by rw [sec3CH_numVertices]; decide⟩
      rw [sec3CH_v, sec3CH_rot, cross2D_eq] at he
      simp [v2, sec3CHCoords_1, sec3CHCoords_2] at he; linarith
    have hv3 : v3 ∉ weakRegion R := hcheck_outCH v3 fun h ↦ by
      rw [sec3CH_chars.2.1] at h; have he := h ⟨5, by rw [sec3CH_numVertices]; decide⟩
      rw [sec3CH_v, sec3CH_rot, cross2D_eq] at he
      simp [v3, sec3CHCoords_5, sec3CHCoords_0] at he; linarith
    have hvL : vL ∉ weakRegion R := hcheck_inQ vL fun ⟨iv, hiv⟩ ↦ by
      have hiv' : iv < 4 := sec3Q_numVertices ▸ hiv; rw [sec3Q_v, sec3Q_rot, cross2D_eq]
      interval_cases iv <;>
        (simp [vL, sec3QCoords_0, sec3QCoords_1, sec3QCoords_2, sec3QCoords_3]; norm_num)
    have hvT : vT ∉ weakRegion R := hcheck_inQ vT fun ⟨iv, hiv⟩ ↦ by
      have hiv' : iv < 4 := sec3Q_numVertices ▸ hiv; rw [sec3Q_v, sec3Q_rot, cross2D_eq]
      interval_cases iv <;>
        (simp [vT, sec3QCoords_0, sec3QCoords_1, sec3QCoords_2, sec3QCoords_3]; norm_num)
    have hvR : vR ∉ weakRegion R := hcheck_inQ vR fun ⟨iv, hiv⟩ ↦ by
      have hiv' : iv < 4 := sec3Q_numVertices ▸ hiv; rw [sec3Q_v, sec3Q_rot, cross2D_eq]
      interval_cases iv <;>
        (simp [vR, sec3QCoords_0, sec3QCoords_1, sec3QCoords_2, sec3QCoords_3]; norm_num)
    set ε : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hεpos : 0 < ε := by positivity
    have hεle1 : ε ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2mε : 2 * (m : ℝ) * ε ≤ 1 := by
      dsimp [ε]
      have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      calc
        2 * (m : ℝ) * (1 / (2 * ((m : ℝ) + 1))) = (2 * (m : ℝ)) / (2 * ((m : ℝ) + 1)) := by ring
        _ ≤ 1 := by rw [div_le_one hpos]; linarith
    obtain ⟨q, hq, _, hperim_diff, hq_near_R, hR_near_q, hqIn, hqOut⟩ :=
      exists_perturbation_for_weaklySimple hws
        [u0, u1, u2, u3, uL, uT, uR] [v0, v1, v2, v3, vL, vT, vR]
        (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        hεpos
    have hJC := isJordanCurve_boundary ⟨m, q, hq⟩
    have havoid : ∀ t : ℝ, ∃ p₀ ∉ polygonRelInterior sec3P, dist (q.boundaryParam t) p₀ ≤ 1 := by
      intro t
      obtain ⟨p₀, hp₀_R, hd⟩ := hq_near_R _ (q.boundaryParam_mem_boundary t)
      have hp₀_notP : p₀ ∉ polygonRelInterior sec3P := fun hP ↦
        (mem_weakRelInterior_iff.mp (hPint_sub hP)).1 hp₀_R
      exact ⟨p₀, hp₀_notP, hd.trans hεle1⟩
    -- Obtain the 8 forced boundary points on `q.boundary ℝ`.
    obtain ⟨z0, hz0_seg, hz0_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn u0 (by simp)) (hqOut v0 (by simp))
    obtain ⟨z1, hz1_seg, hz1_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn u1 (by simp)) (hqOut v1 (by simp))
    obtain ⟨z2, hz2_seg, hz2_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn u2 (by simp)) (hqOut v2 (by simp))
    obtain ⟨z3, hz3_seg, hz3_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn u3 (by simp)) (hqOut v3 (by simp))
    obtain ⟨wL, hwL_seg, hwL_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn uL (by simp)) (hqOut vL (by simp))
    obtain ⟨wT, hwT_seg, hwT_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn uT (by simp)) (hqOut vT (by simp))
    obtain ⟨wR, hwR_seg, hwR_bd⟩ := segment_inter_nonempty_of_mem_jordanInside_of_mem_jordanOutside
      hJC (hqIn uR (by simp)) (hqOut vR (by simp))
    obtain ⟨wlow, hwlow_bd, hwlow_d⟩ := hR_near_q _ hqlow_bd
    have dz0 : dist z0 (intPt 1 (0, 0)) ≤ 6 := dist_affineSegment_le hz0_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [u0]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [v0]; norm_num)
    have dz1 : dist z1 (intPt 1 (10000, -100)) ≤ 6 := dist_affineSegment_le hz1_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [u1]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [v1]; norm_num)
    have dz2 : dist z2 (intPt 1 (10010, 9000)) ≤ 7 := dist_affineSegment_le hz2_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [u2]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [v2]; norm_num)
    have dz3 : dist z3 (intPt 1 (-10, 9005)) ≤ 8 := dist_affineSegment_le hz3_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [u3]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [v3]; norm_num)
    have dwL : dist wL (intPt 1 (1001, 6003)) ≤ 6 := dist_affineSegment_le hwL_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [uL]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [vL]; norm_num)
    have dwT : dist wT (intPt 1 (2501, 8000)) ≤ 6 := dist_affineSegment_le hwT_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [uT]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [vT]; norm_num)
    have dwR : dist wR (intPt 1 (3999, 6001)) ≤ 7 := dist_affineSegment_le hwR_seg
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [uR]; norm_num)
      (by rw [dist_complex_eq_sqrt, Real.sqrt_le_left (by norm_num)]; simp [vR]; norm_num)
    have dwlow : dist wlow (intPt 1 (2502, 5599)) ≤ 1 := hwlow_d.trans hεle1
    -- Sign checks for `fPock` on outer corners and `fCham` on chamber points.
    have hfP_out : ∀ p r : ℂ, ∀ e : ℝ, dist p r ≤ e →
        (980 - r.re ≥ e ∨ r.re - 7020 ≥ e ∨ 1980 - r.im ≥ e) → 0 ≤ fPock p := by
      intro p r e hd hdisj
      have ⟨hre, him⟩ := coord_le_of_dist_le hd; rw [abs_le] at hre him
      have hH : 0 ≤ fHall p := by
        unfold fHall
        rcases hdisj with h | h | h
        · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hS : 0 ≤ fShaft p := by
        unfold fShaft
        rcases hdisj with h | h | h
        · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_min hH hS
    have hfC_in : ∀ p r : ℂ, ∀ e : ℝ, dist p r ≤ e →
        980 + e ≤ r.re → r.re + e ≤ 4006 → 1980 + e ≤ r.im → r.im + e ≤ 8020 → fCham p ≤ 0 := by
      intro p r e hd h1 h2 h3 h4
      have ⟨hre, him⟩ := coord_le_of_dist_le hd; rw [abs_le] at hre him
      unfold fCham
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    have hP_z0 : 0 ≤ fPock z0 := hfP_out _ _ 6 dz0 (Or.inl (by simp; norm_num))
    have hP_z1 : 0 ≤ fPock z1 := hfP_out _ _ 6 dz1 (Or.inr (Or.inl (by simp; norm_num)))
    have hP_z2 : 0 ≤ fPock z2 := hfP_out _ _ 7 dz2 (Or.inr (Or.inl (by simp; norm_num)))
    have hP_z3 : 0 ≤ fPock z3 := hfP_out _ _ 8 dz3 (Or.inl (by simp; norm_num))
    have hC_wL : fCham wL ≤ 0 := hfC_in _ _ 6 dwL (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
    have hC_wT : fCham wT ≤ 0 := hfC_in _ _ 6 dwT (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
    have hC_wR : fCham wR ≤ 0 := hfC_in _ _ 7 dwR (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
    have hC_wlow : fCham wlow ≤ 0 := hfC_in _ _ 1 dwlow (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
    -- Shift parameters to start at `z0 = q.boundaryParam t0`.
    obtain ⟨t0, ht0_mem, ht0_eq⟩ := exists_param_in_zero_n q hz0_bd
    obtain ⟨tz1, htz1_mem, htz1_eq⟩ := exists_param_in_shift q ht0_mem hz1_bd
    obtain ⟨tz2, htz2_mem, htz2_eq⟩ := exists_param_in_shift q ht0_mem hz2_bd
    obtain ⟨tz3, htz3_mem, htz3_eq⟩ := exists_param_in_shift q ht0_mem hz3_bd
    obtain ⟨tw0, htw0_mem, htw0_eq⟩ := exists_param_in_shift q ht0_mem hwlow_bd
    obtain ⟨tw1, htw1_mem, htw1_eq⟩ := exists_param_in_shift q ht0_mem hwL_bd
    obtain ⟨tw2, htw2_mem, htw2_eq⟩ := exists_param_in_shift q ht0_mem hwT_bd
    obtain ⟨tw3, htw3_mem, htw3_eq⟩ := exists_param_in_shift q ht0_mem hwR_bd
    let tw : Fin 4 → ℝ := ![tw0, tw1, tw2, tw3]
    let σC := Tuple.sort tw
    set cMin : ℝ := tw (σC 0)
    set cMax : ℝ := tw (σC 3)
    have hc01 : tw (σC 0) ≤ tw (σC 1) := Tuple.monotone_sort tw (by decide : (0 : Fin 4) ≤ 1)
    have hc12 : tw (σC 1) ≤ tw (σC 2) := Tuple.monotone_sort tw (by decide : (1 : Fin 4) ≤ 2)
    have hc23 : tw (σC 2) ≤ tw (σC 3) := Tuple.monotone_sort tw (by decide : (2 : Fin 4) ≤ 3)
    have htw_mem : ∀ i : Fin 4, tw i ∈ Icc t0 (t0 + (m : ℝ)) := fun i ↦ by
      fin_cases i <;> assumption
    have htw_C : ∀ i : Fin 4, fCham (q.boundaryParam (tw i)) ≤ 0 := fun i ↦ by
      fin_cases i
      · simpa [tw, htw0_eq] using hC_wlow
      · simpa [tw, htw1_eq] using hC_wL
      · simpa [tw, htw2_eq] using hC_wT
      · simpa [tw, htw3_eq] using hC_wR
    have htw_err : ∀ i : Fin 4, dist (q.boundaryParam (tw i)) (cham5Pt i) ≤
        match i with | 0 => 1 | 1 => 6 | 2 => 6 | 3 => 7 := fun i ↦ by
      fin_cases i
      · simpa [tw, cham5Pt, htw0_eq] using dwlow
      · simpa [tw, cham5Pt, htw1_eq] using dwL
      · simpa [tw, cham5Pt, htw2_eq] using dwT
      · simpa [tw, cham5Pt, htw3_eq] using dwR
    have hperim_q_ge : (74480 : ℝ) ≤ polygonPerimeter q := by
      have hcMin_mem := htw_mem (σC 0)
      have hcMax_mem := htw_mem (σC 3)
      by_cases hsplit : (cMin ≤ tz1 ∧ tz1 ≤ cMax) ∨ (cMin ≤ tz2 ∧ tz2 ≤ cMax) ∨
          (cMin ≤ tz3 ∧ tz3 ≤ cMax)
      · exact sec3_perim_case1 havoid ht0_mem.1 htz1_mem htz2_mem htz3_mem hcMin_mem hcMax_mem
          (by rwa [ht0_eq]) (by rwa [htz1_eq]) (by rwa [htz2_eq]) (by rwa [htz3_eq])
          (htw_C (σC 0)) (htw_C (σC 3))
          (by rwa [ht0_eq]) (by rwa [htz1_eq]) (by rwa [htz2_eq]) (by rwa [htz3_eq]) hsplit
      · have hcham_len : (14406 : ℝ) ≤
            dist (intPt 1 (4004, 2002)) (q.boundaryParam cMin) +
              polyArcLen q cMin cMax +
              dist (q.boundaryParam cMax) (intPt 1 (4004, 2002)) := by
          have hcL1 := dist_boundaryParam_le_polyArcLen q (le_trans ht0_mem.1 hcMin_mem.1) hc01
          have hcL2 := dist_boundaryParam_le_polyArcLen q
            (le_trans (le_trans ht0_mem.1 hcMin_mem.1) hc01) hc12
          have hcL3 := dist_boundaryParam_le_polyArcLen q
            (le_trans (le_trans (le_trans ht0_mem.1 hcMin_mem.1) hc01) hc12) hc23
          have hadd : polyArcLen q cMin cMax =
              polyArcLen q (tw (σC 0)) (tw (σC 1)) + polyArcLen q (tw (σC 1)) (tw (σC 2)) +
              polyArcLen q (tw (σC 2)) (tw (σC 3)) := by
            dsimp [cMin, cMax]
            rw [polyArcLen_add q (tw (σC 0)) (tw (σC 1)) (tw (σC 2)),
              polyArcLen_add q (tw (σC 0)) (tw (σC 2)) (tw (σC 3))]
          let errC : Fin 4 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 6 | 2 => 6 | 3 => 7
          have herr_sum : errC (σC 0) + errC (σC 1) + errC (σC 2) + errC (σC 3) = 20 := by
            have h1 : ∑ i : Fin 4, errC (σC i) = ∑ i : Fin 4, errC i := Equiv.sum_comp σC errC
            rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
            dsimp [errC] at h1 ⊢; linarith
          have ha := dist_shift_le
            (show dist (intPt 1 (4004, 2002)) (intPt 1 (4004, 2002)) ≤ 0 by simp) (htw_err (σC 0))
          have hb := dist_shift_le (htw_err (σC 0)) (htw_err (σC 1))
          have hc := dist_shift_le (htw_err (σC 1)) (htw_err (σC 2))
          have hd := dist_shift_le (htw_err (σC 2)) (htw_err (σC 3))
          have he := dist_shift_le (htw_err (σC 3))
            (show dist (intPt 1 (4004, 2002)) (intPt 1 (4004, 2002)) ≤ 0 by simp)
          have htsp := cham5_tsp_lb σC
          dsimp [errC] at herr_sum
          dsimp only [cMin, cMax]
          linarith
        exact sec3_perim_case2 havoid ht0_mem.1 htz1_mem htz2_mem htz3_mem hcMin_mem hcMax_mem
          (le_trans hc01 (le_trans hc12 hc23))
          (by rwa [ht0_eq]) (by rwa [htz1_eq]) (by rwa [htz2_eq]) (by rwa [htz3_eq])
          (htw_C (σC 0)) (htw_C (σC 3))
          (by rwa [ht0_eq]) (by rwa [htz1_eq]) (by rwa [htz2_eq]) (by rwa [htz3_eq])
          hcham_len hsplit
    have hdiff := (abs_le.mp hperim_diff).2
    have hR0_le := sec3R0_perimeter_le
    linarith
  refine ⟨hstrict, fun hrh ↦ ?_⟩
  have hmin := (isRelativeHullAlongside_iff.mp hrh).2.2.2.2.2 sec3R0.numVertices sec3R0.toPolygon
    sec3R0_valid.1 sec3R0_valid.2.1 sec3R0_valid.2.2.1 sec3R0_valid.2.2.2.1 sec3R0_valid.2.2.2.2
  linarith


end Papers.arxiv_2411_10043
