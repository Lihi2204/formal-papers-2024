module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Habib, Dylan Helliwell, "Cassini
   sets in taxicab geometry", arXiv:2403.05734, https://arxiv.org/abs/2403.05734. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05734.TopologyModels

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcritical and Critical Topology, Complete Description, and Sharpness

This module completes the topological classification of taxicab Cassini sets $K(p, q; r)$ for
$0 < r \le r^* = \frac{1}{2} d(p, q)$ under standard Lean axioms, combines the regional,
algebraic, and topological parts into the full geometric description, and establishes sharp
$r = 0$ boundary counterexamples together with a concrete general-position witness.

## Main declarations

* `Papers.arxiv_2403_05734.exists_disjoint_isJordanCurve_union_of_lt`: when $0 < r < r^*$,
  $K(p, q; r)$ is the union of two disjoint Jordan curves.
* `Papers.arxiv_2403_05734.homeomorph_twoSquaresSharingVertex_of_eq`,
  `Papers.arxiv_2403_05734.homeomorph_twoSquaresSharingVertex_criticalRadius`: when
  $0 < r = r^*$ and $p, q$ share a coordinate line, $K(p, q; r)$ is homeomorphic to
  `twoSquaresSharingVertex`.
* `Papers.arxiv_2403_05734.homeomorph_twoSquaresSharingEdge_of_eq`,
  `Papers.arxiv_2403_05734.homeomorph_twoSquaresSharingEdge_criticalRadius`: when $r = r^*$ and
  $p_1 \ne q_1$, $p_2 \ne q_2$, $K(p, q; r)$ is homeomorphic to `twoSquaresSharingEdge`.
* `Papers.arxiv_2403_05734.cassiniSet_geometric_description`: combined geometric, regional,
  topological, and standard-position algebraic description of $K(p, q; r)$ for $r > 0$.
* `Papers.arxiv_2403_05734.not_exists_two_isJordanCurve_cassiniSet_zero`,
  `Papers.arxiv_2403_05734.not_homeomorph_twoSquaresSharingVertex_cassiniSet_zero_self`,
  `Papers.arxiv_2403_05734.figure5_intended_domain_witness`: boundary counterexamples at $r = 0$
  and a non-degenerate general-position witness at $p = (8, 3)$, $q = (-8, -3)$.

## Source correspondence

* Section `\label{descriptionsec}` (`\label{descriptionthm}` and Figure `\label{hyperbolafig}`) of
  `arXiv:2403.05734v1`.

## Formalization Notes

* In `\label{descriptionthm}` of `arXiv:2403.05734v1`, the hypothesis is stated for $r \ge 0$,
  whereas the topological conclusions for $r < r^*$ (two simple closed curves) and for $r = r^*$
  when $p = q$ (two squares sharing a vertex) require $r > 0$: at $r = 0$ with $p \ne q$,
  $K(p, q; 0) = \{p, q\}$ is a two-point set (`not_exists_two_isJordanCurve_cassiniSet_zero`), and
  at $r = 0 = r^*$ with $p = q$, $K(p, p; 0) = \{p\}$ is a singleton
  (`not_homeomorph_twoSquaresSharingVertex_cassiniSet_zero_self`).
-/

public section

namespace Papers.arxiv_2403_05734

private lemma pt_zero_zero : pt 0 0 = (0 : TaxicabPlane) := by ext <;> simp

private lemma neg_pt (a b : ℝ) : -pt a b = pt (-a) (-b) := by ext <;> simp

/-! ### Shared upper-right branch analysis for $0 < r \le r^*$ -/

private noncomputable def xMinPos (p : TaxicabPlane) (r : ℝ) : ℝ :=
  -p.snd + √((p.fst + p.snd) ^ 2 - r ^ 2)

private noncomputable def upperLt (p : TaxicabPlane) (r x₁ : ℝ) : ℝ :=
  if x₁ ≤ p.fst then -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2) else sVal p r - x₁

private noncomputable def midLower (p : TaxicabPlane) (r x₁ : ℝ) : ℝ :=
  if x₁ ≤ p.snd + √((p.fst + p.snd) ^ 2 - r ^ 2)
  then -x₁ + √((p.fst + p.snd) ^ 2 - r ^ 2)
  else p.fst - √(r ^ 2 + (x₁ - p.snd) ^ 2)

private noncomputable def lowerLt (p : TaxicabPlane) (r x₁ : ℝ) : ℝ :=
  if x₁ ≤ p.fst then midLower p r x₁ else lowerRight p r x₁

private lemma continuous_upperLt (p : TaxicabPlane) (r : ℝ) : Continuous (upperLt p r) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const fun x₁ hx ↦ ?_
  rw [hx, sVal_def, add_comm (r ^ 2)]; ring

private lemma continuous_lowerLt {p : TaxicabPlane} (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ p.fst + p.snd) : Continuous (lowerLt p r) := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr0 (by linarith)).mpr hr_le
    linarith
  have hcont_mid : Continuous (midLower p r) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_id continuous_const fun x₁ hx ↦ ?_
    have hdiff : x₁ - p.snd = √((p.fst + p.snd) ^ 2 - r ^ 2) := by linarith
    have hsq : r ^ 2 + (x₁ - p.snd) ^ 2 = (p.fst + p.snd) ^ 2 := by
      rw [hdiff, Real.sq_sqrt hnn]; ring
    rw [hsq, Real.sqrt_sq (by linarith)]; linarith
  refine Continuous.if_le hcont_mid (continuous_lowerRight hp12 r)
    continuous_id continuous_const fun x₁ hx ↦ ?_
  rw [hx, lowerRight_def]
  simp only [midLower]
  split_ifs with h1 h2 h2
  · have hsq1 : (p.fst - p.snd) ^ 2 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
      have hs := (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _)).mpr
        (show p.fst - p.snd ≤ √((p.fst + p.snd) ^ 2 - r ^ 2) by linarith)
      rwa [Real.sq_sqrt hnn] at hs
    have hsq2 : (p.fst + p.snd) ^ 2 ≤ (p.fst - p.snd) ^ 2 + r ^ 2 := by
      have hs := (sq_le_sq₀ (by linarith) (tVal_nonneg p r)).mpr
        (show p.fst + p.snd ≤ tVal p r by linarith)
      rwa [sq_tVal] at hs
    have heq_c : √((p.fst + p.snd) ^ 2 - r ^ 2) = p.fst - p.snd := by
      rw [← Real.sqrt_sq (show 0 ≤ p.fst - p.snd by linarith)]
      congr 1; linarith
    have heq_t : tVal p r = p.fst + p.snd := by
      rw [tVal_def, ← Real.sqrt_sq (show 0 ≤ p.fst + p.snd by linarith)]
      congr 1; linarith
    rw [heq_c, heq_t]; ring
  · rfl
  · rw [tVal_def, add_comm (r ^ 2)]
  · exfalso
    push Not at h1 h2
    have hsq1 : (p.fst + p.snd) ^ 2 - r ^ 2 < (p.fst - p.snd) ^ 2 := by
      have hs := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr
        (show √((p.fst + p.snd) ^ 2 - r ^ 2) < p.fst - p.snd by linarith)
      rwa [Real.sq_sqrt hnn] at hs
    have hsq2 : (p.fst - p.snd) ^ 2 + r ^ 2 < (p.fst + p.snd) ^ 2 := by
      have hs := (sq_lt_sq₀ (tVal_nonneg p r) (by linarith)).mpr
        (show tVal p r < p.fst + p.snd by linarith)
      rwa [sq_tVal] at hs
    linarith

private lemma xMinPos_bounds {p : TaxicabPlane} (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd) :
    -p.fst ≤ -p.snd ∧ -p.snd ≤ xMinPos p r ∧ xMinPos p r < p.fst := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
    linarith
  have hlt : √((p.fst + p.snd) ^ 2 - r ^ 2) < p.fst + p.snd := by
    have h1 : √((p.fst + p.snd) ^ 2 - r ^ 2) < √((p.fst + p.snd) ^ 2) :=
      Real.sqrt_lt_sqrt hnn (by nlinarith [sq_pos_of_pos hr_pos])
    rwa [Real.sqrt_sq (by linarith)] at h1
  simp only [xMinPos]
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg ((p.fst + p.snd) ^ 2 - r ^ 2)], by linarith⟩

private lemma upperLt_endpoints {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd) :
    upperLt p r (xMinPos p r) = p.snd ∧ upperLt p r (xMax p r) = p.snd := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
    linarith
  obtain ⟨_, _, hxmin_lt⟩ := xMinPos_bounds hp12 hr_pos hr_le
  have hxmax_gt := xMax_gt_fst hp2 hp12 hr_pos
  refine ⟨?_, ?_⟩
  · simp only [upperLt]
    split_ifs with h
    · have hsum : xMinPos p r + p.snd = √((p.fst + p.snd) ^ 2 - r ^ 2) := by
        simp only [xMinPos]; ring
      rw [hsum, Real.sq_sqrt hnn,
        show r ^ 2 + ((p.fst + p.snd) ^ 2 - r ^ 2) = (p.fst + p.snd) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
      ring
    · linarith
  · simp only [upperLt]
    split_ifs with h
    · linarith
    · rw [xMax_def]; ring

private lemma lowerLt_endpoints {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd) :
    lowerLt p r (xMinPos p r) = p.snd ∧ lowerLt p r (xMax p r) = p.snd := by
  obtain ⟨_, _, hxmin_lt⟩ := xMinPos_bounds hp12 hr_pos hr_le
  have hxmax_gt := xMax_gt_fst hp2 hp12 hr_pos
  have hle_mid : xMinPos p r ≤ p.snd + √((p.fst + p.snd) ^ 2 - r ^ 2) := by
    simp only [xMinPos]; linarith
  refine ⟨?_, ?_⟩
  · simp only [lowerLt, midLower]
    split_ifs with h1
    · simp only [xMinPos]; ring
    · linarith
  · simp only [lowerLt]
    split_ifs with h
    · linarith
    · exact lowerRight_xMax hp2 hp12 r

private lemma snd_lt_upperLt {p : TaxicabPlane}
    {r x₁ : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd)
    (hx₁ : x₁ ∈ Set.Ioo (xMinPos p r) (xMax p r)) :
    p.snd < upperLt p r x₁ := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
    linarith
  have hc0 : 0 ≤ √((p.fst + p.snd) ^ 2 - r ^ 2) := Real.sqrt_nonneg _
  simp only [upperLt]
  split_ifs with hle
  · have hgt : √((p.fst + p.snd) ^ 2 - r ^ 2) < x₁ + p.snd := by
      simp only [xMinPos] at hx₁; linarith [hx₁.1]
    have hsq : (p.fst + p.snd) ^ 2 < r ^ 2 + (x₁ + p.snd) ^ 2 := by
      have hs := (sq_lt_sq₀ hc0 (by linarith)).mpr hgt
      rw [Real.sq_sqrt hnn] at hs; linarith
    have hsqrt : p.fst + p.snd < √(r ^ 2 + (x₁ + p.snd) ^ 2) := by
      have h1 : √((p.fst + p.snd) ^ 2) < √(r ^ 2 + (x₁ + p.snd) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by linarith)] at h1
    linarith
  · have hx2 := hx₁.2; rw [xMax_def] at hx2; linarith

private lemma lowerLt_bounds {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r x₁ : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd) :
    -x₁ ≤ lowerLt p r x₁ ∧
      (x₁ ∈ Set.Ioo (xMinPos p r) (xMax p r) → lowerLt p r x₁ < p.snd) ∧
      (r < p.fst + p.snd ∨ p.snd < x₁ → -x₁ < lowerLt p r x₁) := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
    linarith
  have hc_nn : 0 ≤ √((p.fst + p.snd) ^ 2 - r ^ 2) := Real.sqrt_nonneg _
  simp only [lowerLt]
  split_ifs with h1
  · simp only [midLower]
    split_ifs with h2
    · refine ⟨by linarith, fun hIoo ↦ ?_, fun hor ↦ ?_⟩
      · simp only [xMinPos] at hIoo; linarith [hIoo.1]
      · rcases hor with hlt_r | hgt_p2
        · have hc_pos : 0 < √((p.fst + p.snd) ^ 2 - r ^ 2) := Real.sqrt_pos.mpr (by
            have hs := (sq_lt_sq₀ hr_pos.le (by linarith)).mpr hlt_r; linarith)
          linarith
        · by_cases hc0 : √((p.fst + p.snd) ^ 2 - r ^ 2) = 0
          · linarith
          · have hc_pos : 0 < √((p.fst + p.snd) ^ 2 - r ^ 2) :=
              lt_of_le_of_ne hc_nn (Ne.symm hc0)
            linarith
    · push Not at h2
      have hxp_pos : 0 < x₁ + p.fst := by linarith
      have hsq_lt : r ^ 2 + (x₁ - p.snd) ^ 2 < (x₁ + p.fst) ^ 2 := by
        have hx_gt_snd : p.snd < x₁ := by linarith
        nlinarith [hnn]
      have hsqrt_lt : √(r ^ 2 + (x₁ - p.snd) ^ 2) < x₁ + p.fst := by
        have h1' : √(r ^ 2 + (x₁ - p.snd) ^ 2) < √((x₁ + p.fst) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_lt
        rwa [Real.sqrt_sq hxp_pos.le] at h1'
      have hsq_gt : (p.fst + p.snd) ^ 2 < r ^ 2 + (x₁ - p.snd) ^ 2 := by
        have hs := (sq_lt_sq₀ hc_nn (by linarith)).mpr
          (show √((p.fst + p.snd) ^ 2 - r ^ 2) < x₁ - p.snd by linarith)
        rw [Real.sq_sqrt hnn] at hs; linarith
      have hsqrt_gt : p.fst + p.snd < √(r ^ 2 + (x₁ - p.snd) ^ 2) := by
        have h1' : √((p.fst + p.snd) ^ 2) < √(r ^ 2 + (x₁ - p.snd) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_gt
        rwa [Real.sqrt_sq (by linarith)] at h1'
      exact ⟨by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · push Not at h1
    have hneg_lt : -x₁ < lowerRight p r x₁ := by
      rw [lowerRight_def]
      split_ifs with ht
      · have ht_le : tVal p r ≤ 2 * p.fst := by
          have hr2 : r ^ 2 ≤ (p.fst + p.snd) ^ 2 :=
            (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
          have h1' : tVal p r ≤ √((2 * p.fst) ^ 2) := by
            rw [tVal_def]; exact Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (by linarith)] at h1'
        linarith
      · push Not at ht
        have hgt_t : (tVal p r) ^ 2 < (x₁ + p.snd) ^ 2 :=
          (sq_lt_sq₀ (tVal_nonneg p r) (by linarith)).mpr (by linarith)
        rw [sq_tVal] at hgt_t
        have hlow : p.fst - p.snd ≤ √((x₁ + p.snd) ^ 2 - r ^ 2) := by
          have h1' : √((p.fst - p.snd) ^ 2) ≤ √((x₁ + p.snd) ^ 2 - r ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_sq (by linarith)] at h1'
        linarith
    exact ⟨hneg_lt.le, fun hIoo ↦ lowerRight_lt_snd hp2 hp12 h1.le hIoo.2, fun _ ↦ hneg_lt⟩

private lemma sliceProd_upperLt {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r x₁ : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd)
    (hx₁ : x₁ ∈ Set.Icc (xMinPos p r) (xMax p r)) :
    sliceProd p x₁ (upperLt p r x₁) = r ^ 2 := by
  obtain ⟨h1, h2, _⟩ := xMinPos_bounds hp12 hr_pos hr_le
  by_cases hle : x₁ ≤ p.fst
  · have hy_ge : p.snd ≤ -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2) := by
      rcases hx₁.1.eq_or_lt with rfl | hlt
      · have h := (upperLt_endpoints hp2 hp12 hr_pos hr_le).1
        simp only [upperLt, hle, ↓reduceIte] at h
        linarith
      · have h := snd_lt_upperLt hr_pos hr_le
          ⟨hlt, lt_of_le_of_lt hle (xMax_gt_fst hp2 hp12 hr_pos)⟩
        simp only [upperLt, hle, ↓reduceIte] at h
        exact h.le
    simp only [upperLt, hle, ↓reduceIte]
    exact sliceProd_top_mid hp2 ⟨by linarith [hx₁.1], hle⟩ hy_ge
  · push Not at hle
    simp only [upperLt, not_le.mpr hle, ↓reduceIte]
    exact sliceProd_sVal_sub hp2 hp12 ⟨hle.le, hx₁.2⟩

private lemma sliceProd_lowerLt {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r x₁ : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd)
    (hx₁ : x₁ ∈ Set.Icc (xMinPos p r) (xMax p r)) :
    sliceProd p x₁ (lowerLt p r x₁) = r ^ 2 := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
    linarith
  have hc0 : 0 ≤ √((p.fst + p.snd) ^ 2 - r ^ 2) := Real.sqrt_nonneg _
  obtain ⟨h1, h2, _⟩ := xMinPos_bounds hp12 hr_pos hr_le
  simp only [lowerLt]
  split_ifs with hle
  · have hx_mid : x₁ ∈ Set.Icc (-p.fst) p.fst := ⟨by linarith [hx₁.1], hle⟩
    simp only [midLower]
    split_ifs with h2'
    · have hy_Icc : -x₁ + √((p.fst + p.snd) ^ 2 - r ^ 2) ∈ Set.Icc (-p.snd) p.snd := by
        simp only [xMinPos] at hx₁
        exact ⟨by linarith, by linarith [hx₁.1]⟩
      rw [sliceProd_eq_mid_band hx_mid hy_Icc]
      calc
        (p.fst + p.snd) ^ 2 - (x₁ + (-x₁ + √((p.fst + p.snd) ^ 2 - r ^ 2))) ^ 2 =
            (p.fst + p.snd) ^ 2 - √((p.fst + p.snd) ^ 2 - r ^ 2) ^ 2 := by ring
        _ = r ^ 2 := by rw [Real.sq_sqrt hnn]; ring
    · push Not at h2'
      have hsq_gt : (p.fst + p.snd) ^ 2 < r ^ 2 + (x₁ - p.snd) ^ 2 := by
        have hs := (sq_lt_sq₀ hc0 (by linarith)).mpr
          (show √((p.fst + p.snd) ^ 2 - r ^ 2) < x₁ - p.snd by linarith)
        rw [Real.sq_sqrt hnn] at hs; linarith
      have hsqrt_gt : p.fst + p.snd < √(r ^ 2 + (x₁ - p.snd) ^ 2) := by
        have h1' : √((p.fst + p.snd) ^ 2) < √(r ^ 2 + (x₁ - p.snd) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_gt
        rwa [Real.sqrt_sq (by linarith)] at h1'
      have hnx_mid : -x₁ ∈ Set.Icc (-p.fst) p.fst := ⟨by linarith, by linarith [hx_mid.1]⟩
      have hsq_eq : (x₁ - p.snd) ^ 2 = (-x₁ + p.snd) ^ 2 := by ring
      rw [← sliceProd_neg_neg p x₁, hsq_eq,
        show -(p.fst - √(r ^ 2 + (-x₁ + p.snd) ^ 2)) =
          -p.fst + √(r ^ 2 + (-x₁ + p.snd) ^ 2) by ring]
      refine sliceProd_top_mid hp2 hnx_mid ?_
      rw [← hsq_eq]; linarith
  · push Not at hle
    exact sliceProd_lowerRight hp2 hp12 ⟨hle.le, hx₁.2⟩

private lemma mem_cassiniSet_pos_sum_iff {p : TaxicabPlane}
    (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ p.fst + p.snd) {x : TaxicabPlane}
    (hsum : 0 < x.fst + x.snd) :
    x ∈ cassiniSet p (-p) r ↔
      x.fst ∈ Set.Icc (xMinPos p r) (xMax p r) ∧
        (x.snd = lowerLt p r x.fst ∨ x.snd = upperLt p r x.fst) := by
  have hnn : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
    have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
    linarith
  rw [mem_cassiniSet_neg_iff_sliceProd]
  refine ⟨fun hsol ↦ ?_, fun ⟨hx_Icc, hor⟩ ↦ ?_⟩
  · have hx_gt_neg_fst : -p.fst < x.fst := by
      by_contra hle
      push Not at hle
      rw [← sliceProd_neg_neg p x.fst x.snd,
        right_sliceProd_iff hp2 hp12 r (by linarith) (-x.snd)] at hsol
      rcases hsol.2 with hlr | hs
      · rw [lowerRight_def] at hlr
        split_ifs at hlr with ht
        · have ht_le : tVal p r ≤ 2 * p.fst := by
            have hr2 : r ^ 2 ≤ (p.fst + p.snd) ^ 2 :=
              (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
            have h1' : tVal p r ≤ √((2 * p.fst) ^ 2) := by
              rw [tVal_def]; exact Real.sqrt_le_sqrt (by nlinarith)
            rwa [Real.sqrt_sq (by linarith)] at h1'
          linarith
        · push Not at ht
          have hgt_t : (tVal p r) ^ 2 < (-x.fst + p.snd) ^ 2 :=
            (sq_lt_sq₀ (tVal_nonneg p r) (by linarith)).mpr (by linarith)
          rw [sq_tVal] at hgt_t
          have hlow : p.fst - p.snd ≤ √((-x.fst + p.snd) ^ 2 - r ^ 2) := by
            have h1' : √((p.fst - p.snd) ^ 2) ≤ √((-x.fst + p.snd) ^ 2 - r ^ 2) :=
              Real.sqrt_le_sqrt (by linarith)
            rwa [Real.sqrt_sq (by linarith)] at h1'
          linarith
      · have hs_nn : 0 ≤ sVal p r := sVal_nonneg p r
        linarith
    have hx_ge_min : xMinPos p r ≤ x.fst := by
      by_contra hlt
      push Not at hlt
      have hx_le_fst : x.fst ≤ p.fst := by
        linarith [(xMinPos_bounds hp12 hr_pos hr_le).2.2]
      by_cases hx_le_nsnd : x.fst ≤ -p.snd
      · have hy_gt_snd : p.snd < x.snd := by linarith
        have hmono := sliceProd_strictMonoOn_Ici hp2 x.fst (show p.snd ≤ -x.fst by linarith)
          hy_gt_snd.le (by linarith)
        have hdiag : (p.fst + p.snd) ^ 2 ≤ sliceProd p x.fst (-x.fst) := by
          rw [sliceProd_def, abs_of_nonpos (show x.fst - p.fst ≤ 0 by linarith),
            abs_of_nonneg (show 0 ≤ -x.fst - p.snd by linarith),
            abs_of_nonneg (show 0 ≤ x.fst + p.fst by linarith),
            abs_of_nonneg (show 0 ≤ -x.fst + p.snd by linarith)]
          nlinarith
        have hr2 : r ^ 2 ≤ (p.fst + p.snd) ^ 2 :=
          (sq_le_sq₀ hr_pos.le (by linarith)).mpr hr_le
        linarith
      · push Not at hx_le_nsnd
        have hlt_c : x.fst + p.snd < √((p.fst + p.snd) ^ 2 - r ^ 2) := by
          simp only [xMinPos] at hlt; linarith
        have hsq_lt : (x.fst + p.snd) ^ 2 < (p.fst + p.snd) ^ 2 - r ^ 2 := by
          have hs := (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).mpr hlt_c
          rwa [Real.sq_sqrt hnn] at hs
        have hmin_gt : r ^ 2 < sliceProd p x.fst p.snd := by
          rw [sliceProd_eq_mid_band ⟨hx_gt_neg_fst.le, hx_le_fst⟩ ⟨by linarith, le_rfl⟩]
          linarith
        rcases le_total x.snd p.snd with hle_s | hge_s
        · rcases hle_s.eq_or_lt with heq_s | hlt_s
          · rw [heq_s] at hsol; linarith
          · have hgt := sliceProd_strictAntiOn_Icc_neg hp2 ⟨hx_gt_neg_fst.le, hx_le_fst⟩
              ⟨by linarith, hle_s⟩ ⟨by linarith, le_rfl⟩ hlt_s
            linarith
        · rcases hge_s.eq_or_lt with heq_s | hgt_s
          · rw [← heq_s] at hsol; linarith
          · have hgt := sliceProd_strictMonoOn_Ici hp2 x.fst le_rfl hge_s hgt_s
            linarith
    by_cases hx_le_fst : x.fst ≤ p.fst
    · have hxmax_gt := xMax_gt_fst hp2 hp12 hr_pos
      have hx_Icc : x.fst ∈ Set.Icc (xMinPos p r) (xMax p r) := ⟨hx_ge_min, by linarith⟩
      have hyL_Icc : lowerLt p r x.fst ∈ Set.Icc (-x.fst) p.snd := by
        obtain ⟨hge, hlt_s, _⟩ := lowerLt_bounds (x₁ := x.fst) hp2 hp12 hr_pos hr_le
        rcases hx_ge_min.eq_or_lt with heq | hgt
        · rw [← heq, (lowerLt_endpoints hp2 hp12 hr_pos hr_le).1]
          exact ⟨by linarith [(xMinPos_bounds hp12 hr_pos hr_le).2.1], le_rfl⟩
        · exact ⟨hge, (hlt_s ⟨hgt, by linarith⟩).le⟩
      have hyU_ge : p.snd ≤ upperLt p r x.fst := by
        rcases hx_ge_min.eq_or_lt with heq | hgt
        · rw [← heq, (upperLt_endpoints hp2 hp12 hr_pos hr_le).1]
        · exact (snd_lt_upperLt hr_pos hr_le ⟨hgt, by linarith⟩).le
      have hpair := eq_pair_of_anti_mono_Ici
        (sliceProd_strictAntiOn_Icc_neg hp2 ⟨hx_gt_neg_fst.le, hx_le_fst⟩)
        (sliceProd_strictMonoOn_Ici hp2 x.fst) hyL_Icc hyU_ge
        (sliceProd_lowerLt hp2 hp12 hr_pos hr_le hx_Icc)
        (sliceProd_upperLt hp2 hp12 hr_pos hr_le hx_Icc) (show -x.fst ≤ x.snd by linarith)
      exact ⟨hx_Icc, hpair.mp hsol⟩
    · push Not at hx_le_fst
      obtain ⟨hle_max, hor⟩ := (right_sliceProd_iff hp2 hp12 r hx_le_fst.le x.snd).mp hsol
      have hL : lowerLt p r x.fst = lowerRight p r x.fst := by
        simp [lowerLt, not_le.mpr hx_le_fst]
      have hU : upperLt p r x.fst = sVal p r - x.fst := by
        simp [upperLt, not_le.mpr hx_le_fst]
      rw [← hL, ← hU] at hor
      exact ⟨⟨hx_ge_min, hle_max⟩, hor⟩
  · rcases hor with hL | hU
    · rw [hL]; exact sliceProd_lowerLt hp2 hp12 hr_pos hr_le hx_Icc
    · rw [hU]; exact sliceProd_upperLt hp2 hp12 hr_pos hr_le hx_Icc

/-! ### Case 2: Subcritical parameter $0 < r < r^*$ (two disjoint Jordan curves) -/

private lemma sliceProd_diag_ge {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    (x₁ : ℝ) : (p.fst + p.snd) ^ 2 ≤ sliceProd p x₁ (-x₁) := by
  have hp_nn : 0 ≤ p.fst + p.snd := add_nonneg (hp2.trans hp12) hp2
  have h1 : p.fst + p.snd ≤ |x₁ - p.fst| + |-x₁ - p.snd| := by
    have htri := abs_sub_le p.fst x₁ (-p.snd)
    rw [abs_sub_comm p.fst x₁, show x₁ - -p.snd = -(-x₁ - p.snd) by ring, abs_neg,
      show p.fst - -p.snd = p.fst + p.snd by ring, abs_of_nonneg hp_nn] at htri
    exact htri
  have h2 : p.fst + p.snd ≤ |x₁ + p.fst| + |-x₁ + p.snd| := by
    have htri := abs_sub_le (-p.fst) x₁ p.snd
    rw [show -p.fst - x₁ = -(x₁ + p.fst) by ring, abs_neg,
      show x₁ - p.snd = -(-x₁ + p.snd) by ring, abs_neg,
      show -p.fst - p.snd = -(p.fst + p.snd) by ring, abs_neg,
      abs_of_nonneg hp_nn] at htri
    exact htri
  rw [sliceProd_def]
  nlinarith

private lemma exists_disjoint_isJordanCurve_stdPos_lt {p : TaxicabPlane}
    (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst) {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : r < p.fst + p.snd) :
    ∃ C₁ C₂ : Set TaxicabPlane,
      Disjoint C₁ C₂ ∧ TauCeti.IsJordanCurve C₁ ∧ TauCeti.IsJordanCurve C₂ ∧
        cassiniSet p (-p) r = C₁ ∪ C₂ := by
  let C₁ := twoGraphSet (xMinPos p r) (xMax p r) (lowerLt p r) (upperLt p r)
  let C₂ := negHomeomorph '' C₁
  obtain ⟨_, _, hxmin_lt⟩ := xMinPos_bounds hp12 hr_pos hr_lt.le
  have hxmax_gt := xMax_gt_fst hp2 hp12 hr_pos
  have hab : xMinPos p r < xMax p r := hxmin_lt.trans hxmax_gt
  have hC₁_jordan : TauCeti.IsJordanCurve C₁ := by
    refine isJordanCurve_twoGraphSet hab (continuous_lowerLt hp12 hr_pos.le hr_lt.le)
      (continuous_upperLt p r)
      ((lowerLt_endpoints hp2 hp12 hr_pos hr_lt.le).1.trans
        (upperLt_endpoints hp2 hp12 hr_pos hr_lt.le).1.symm)
      ((lowerLt_endpoints hp2 hp12 hr_pos hr_lt.le).2.trans
        (upperLt_endpoints hp2 hp12 hr_pos hr_lt.le).2.symm)
      fun x₁ hx₁ ↦ ?_
    exact ((lowerLt_bounds hp2 hp12 hr_pos hr_lt.le).2.1 hx₁).trans
      (snd_lt_upperLt hr_pos hr_lt.le hx₁)
  have hC₂_jordan : TauCeti.IsJordanCurve C₂ :=
    hC₁_jordan.image_homeomorph negHomeomorph
  have hC₁_pos : ∀ x ∈ C₁, 0 < x.fst + x.snd := by
    intro x hx
    obtain ⟨hx_Icc, hor⟩ := mem_twoGraphSet_iff.mp hx
    have hL_gt : -x.fst < lowerLt p r x.fst :=
      (lowerLt_bounds hp2 hp12 hr_pos hr_lt.le).2.2 (Or.inl hr_lt)
    rcases hor with hL | hU
    · linarith
    · have hle : lowerLt p r x.fst ≤ upperLt p r x.fst := by
        rcases hx_Icc.1.eq_or_lt with heq | hgt
        · rw [← heq, (lowerLt_endpoints hp2 hp12 hr_pos hr_lt.le).1,
            (upperLt_endpoints hp2 hp12 hr_pos hr_lt.le).1]
        · rcases hx_Icc.2.eq_or_lt with heq2 | hlt2
          · rw [heq2, (lowerLt_endpoints hp2 hp12 hr_pos hr_lt.le).2,
              (upperLt_endpoints hp2 hp12 hr_pos hr_lt.le).2]
          · exact (((lowerLt_bounds hp2 hp12 hr_pos hr_lt.le).2.1 ⟨hgt, hlt2⟩).trans
              (snd_lt_upperLt hr_pos hr_lt.le ⟨hgt, hlt2⟩)).le
      linarith
  have hC₂_neg : ∀ x ∈ C₂, x.fst + x.snd < 0 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [negHomeomorph_apply, WithLp.neg_fst, WithLp.neg_snd]
    linarith [hC₁_pos y hy]
  have hdisj : Disjoint C₁ C₂ :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ (lt_irrefl (0 : ℝ))
      ((hC₁_pos x hx1).trans (hC₂_neg x hx2))
  refine ⟨C₁, C₂, hdisj, hC₁_jordan, hC₂_jordan, ?_⟩
  ext x
  refine ⟨fun hxK ↦ ?_, fun hxU ↦ ?_⟩
  · rcases lt_trichotomy (x.fst + x.snd) 0 with hneg | hzero | hpos
    · right
      have hnxK : -x ∈ cassiniSet p (-p) r := neg_mem_cassiniSet_neg_iff.mpr hxK
      have hnpos : 0 < (-x).fst + (-x).snd := by
        simp only [WithLp.neg_fst, WithLp.neg_snd]; linarith
      have hnxC₁ : -x ∈ C₁ := mem_twoGraphSet_iff.mpr
        ((mem_cassiniSet_pos_sum_iff hp2 hp12 hr_pos hr_lt.le hnpos).mp hnxK)
      exact ⟨-x, hnxC₁, by simp⟩
    · exfalso
      rw [mem_cassiniSet_neg_iff_sliceProd, show x.snd = -x.fst by linarith] at hxK
      have hr2 : r ^ 2 < (p.fst + p.snd) ^ 2 :=
        (sq_lt_sq₀ hr_pos.le (by linarith)).mpr hr_lt
      linarith [sliceProd_diag_ge hp2 hp12 x.fst]
    · exact Or.inl (mem_twoGraphSet_iff.mpr
        ((mem_cassiniSet_pos_sum_iff hp2 hp12 hr_pos hr_lt.le hpos).mp hxK))
  · rcases hxU with hx1 | ⟨y, hy1, rfl⟩
    · exact (mem_cassiniSet_pos_sum_iff hp2 hp12 hr_pos hr_lt.le (hC₁_pos x hx1)).mpr
        (mem_twoGraphSet_iff.mp hx1)
    · rw [negHomeomorph_apply, neg_mem_cassiniSet_neg_iff]
      exact (mem_cassiniSet_pos_sum_iff hp2 hp12 hr_pos hr_lt.le (hC₁_pos y hy1)).mpr
        (mem_twoGraphSet_iff.mp hy1)

/-- When $0 < r < r^* = \frac{1}{2} d(p, q)$, the taxicab Cassini set $K(p, q; r)$ decomposes as
the union of two disjoint Jordan curves. -/
theorem exists_disjoint_isJordanCurve_union_of_lt {p q : TaxicabPlane} {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < criticalRadius p q) :
    ∃ C₁ C₂ : Set TaxicabPlane,
      Disjoint C₁ C₂ ∧ TauCeti.IsJordanCurve C₁ ∧ TauCeti.IsJordanCurve C₂ ∧
        cassiniSet p q r = C₁ ∪ C₂ := by
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  have hcrit : criticalRadius p q = (φ p).fst + (φ p).snd := by
    rw [criticalRadius_def, ← φ.dist_eq p q, ← criticalRadius_def, criticalRadius_of_stdPos hstd]
  rw [hcrit] at hr_lt
  obtain ⟨C₁', C₂', hdisj', hJ₁', hJ₂', hunion'⟩ :=
    exists_disjoint_isJordanCurve_stdPos_lt hp2 hp12 hr_pos hr_lt
  let ψ : TaxicabPlane ≃ₜ TaxicabPlane := φ.symm.toHomeomorph
  refine ⟨ψ '' C₁', ψ '' C₂', ?_, hJ₁'.image_homeomorph ψ, hJ₂'.image_homeomorph ψ, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases ψ.injective hab with rfl
    exact Set.disjoint_left.mp hdisj' ha hb
  · have himg : ψ '' cassiniSet (φ p) (-φ p) r = cassiniSet p q r := by
      change φ.symm '' cassiniSet (φ p) (-φ p) r = _
      rw [← hq, image_isometryEquiv_cassiniSet, φ.symm_apply_apply, φ.symm_apply_apply]
    rw [← himg, hunion', Set.image_union]

/-! ### Case 3: Critical parameter $r = r^* > 0$, shared coordinate line -/

private lemma sliceProd_diag_eq_iff {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    (x₁ : ℝ) :
    sliceProd p x₁ (-x₁) = (p.fst + p.snd) ^ 2 ↔ x₁ ∈ Set.Icc (-p.snd) p.snd := by
  refine ⟨fun heq ↦ ?_, fun hx₁ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have h1 : p.fst + p.snd < |x₁ - p.fst| + |-x₁ - p.snd| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      have h2 : p.fst + p.snd ≤ |x₁ + p.fst| + |-x₁ + p.snd| := by
        have htri := abs_sub_le (-p.fst) x₁ p.snd
        rw [show -p.fst - x₁ = -(x₁ + p.fst) by ring, abs_neg,
          show x₁ - p.snd = -(-x₁ + p.snd) by ring, abs_neg,
          show -p.fst - p.snd = -(p.fst + p.snd) by ring, abs_neg,
          abs_of_nonneg (by linarith)] at htri
        exact htri
      have hp_pos : 0 < p.fst + p.snd := by
        by_cases hp0 : p.fst + p.snd = 0
        · have hx0 : p.fst = 0 ∧ p.snd = 0 := ⟨by linarith, by linarith⟩
          rw [sliceProd_def, hx0.1, hx0.2] at heq
          simp only [sub_zero, add_zero, abs_neg] at heq
          nlinarith [abs_pos.mpr (show x₁ ≠ 0 by linarith)]
        · exact lt_of_le_of_ne (by linarith) (Ne.symm hp0)
      rw [sliceProd_def] at heq
      nlinarith
    · by_contra hgt
      push Not at hgt
      have h1 : p.fst + p.snd ≤ |x₁ - p.fst| + |-x₁ - p.snd| := by
        have htri := abs_sub_le p.fst x₁ (-p.snd)
        rw [abs_sub_comm p.fst x₁, show x₁ - -p.snd = -(-x₁ - p.snd) by ring, abs_neg,
          show p.fst - -p.snd = p.fst + p.snd by ring, abs_of_nonneg (by linarith)] at htri
        exact htri
      have h2 : p.fst + p.snd < |x₁ + p.fst| + |-x₁ + p.snd| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hp_pos : 0 < p.fst + p.snd := by
        by_cases hp0 : p.fst + p.snd = 0
        · have hx0 : p.fst = 0 ∧ p.snd = 0 := ⟨by linarith, by linarith⟩
          rw [sliceProd_def, hx0.1, hx0.2] at heq
          simp only [sub_zero, add_zero, abs_neg] at heq
          nlinarith [abs_pos.mpr (show x₁ ≠ 0 by linarith)]
        · exact lt_of_le_of_ne (by linarith) (Ne.symm hp0)
      rw [sliceProd_def] at heq
      nlinarith
  · rw [sliceProd_eq_mid_band ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
      ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩]
    ring

private noncomputable def stdPosVertexHomeomorph {p : TaxicabPlane}
    (hp1 : 0 < p.fst) (hp2 : p.snd = 0) :
    cassiniSet p (-p) p.fst ≃ₜ twoSquaresSharingVertex := by
  have hp2_nn : 0 ≤ p.snd := by linarith
  have hp12 : p.snd ≤ p.fst := by linarith
  have hr_le : p.fst ≤ p.fst + p.snd := by linarith
  have hxmin0 : xMinPos p p.fst = 0 := by simp [xMinPos, hp2]
  have hab : (0 : ℝ) < xMax p p.fst := hp1.trans (xMax_gt_fst hp2_nn hp12 hp1)
  let K₁ := twoGraphSet 0 (xMax p p.fst) (lowerLt p p.fst) (upperLt p p.fst)
  let K₂ := negHomeomorph '' K₁
  let L₁ := frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1}
  let L₂ := frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc (-1) 0}
  have hL_end : lowerLt p p.fst 0 = 0 := by
    have h := (lowerLt_endpoints hp2_nn hp12 hp1 hr_le).1
    rwa [hxmin0, hp2] at h
  have hU_end : upperLt p p.fst 0 = 0 := by
    have h := (upperLt_endpoints hp2_nn hp12 hp1 hr_le).1
    rwa [hxmin0, hp2] at h
  have ha_eq : lowerLt p p.fst 0 = upperLt p p.fst 0 := hL_end.trans hU_end.symm
  have hb_eq : lowerLt p p.fst (xMax p p.fst) = upperLt p p.fst (xMax p p.fst) :=
    (lowerLt_endpoints hp2_nn hp12 hp1 hr_le).2.trans
      (upperLt_endpoints hp2_nn hp12 hp1 hr_le).2.symm
  have hlt_Ioo : ∀ x₁ ∈ Set.Ioo (0 : ℝ) (xMax p p.fst),
      lowerLt p p.fst x₁ < upperLt p p.fst x₁ := fun x₁ hx₁ ↦ by
    have hx' : x₁ ∈ Set.Ioo (xMinPos p p.fst) (xMax p p.fst) := by rwa [hxmin0]
    exact ((lowerLt_bounds hp2_nn hp12 hp1 hr_le).2.1 hx').trans
      (snd_lt_upperLt hp1 hr_le hx')
  let e_loop : Circle ≃ₜ K₁ := twoGraphLoopHomeomorph hab
    (continuous_lowerLt hp12 hp1.le hr_le) (continuous_upperLt p p.fst)
    ha_eq hb_eq hlt_Ioo
  have he_loop_neg1 : (e_loop (-1) : TaxicabPlane) = 0 := by
    have h := coe_twoGraphLoopHomeomorph_neg_one hab
      (continuous_lowerLt hp12 hp1.le hr_le) (continuous_upperLt p p.fst)
      ha_eq hb_eq hlt_Ioo
    change (e_loop (-1) : TaxicabPlane) = _ at h
    rw [h, hL_end, pt_zero_zero]
  let e₁ : K₁ ≃ₜ L₁ := e_loop.symm.trans circleHomeomorphFrontierSquareRight
  have h0K₁ : (0 : TaxicabPlane) ∈ K₁ := by
    rw [mem_twoGraphSet_iff]
    simp [WithLp.zero_fst, WithLp.zero_snd, hab.le, hL_end]
  have he₁_zero : (e₁ ⟨0, h0K₁⟩ : TaxicabPlane) = 0 := by
    have hsymm : e_loop.symm ⟨0, h0K₁⟩ = -1 :=
      e_loop.injective (Subtype.ext (by simp [he_loop_neg1]))
    change (circleHomeomorphFrontierSquareRight (e_loop.symm ⟨0, h0K₁⟩) : TaxicabPlane) = 0
    rw [hsymm, coe_circleHomeomorphFrontierSquareRight_neg_one]
  let e₂ : K₂ ≃ₜ L₂ := (negHomeomorph.image K₁).symm.trans
    (e₁.trans ((negHomeomorph.image L₁).trans
      (Homeomorph.setCongr image_negHomeomorph_frontier_unitSquareRight)))
  have h0K₂ : (0 : TaxicabPlane) ∈ K₂ := ⟨0, h0K₁, by simp⟩
  have he₂_zero : (e₂ ⟨0, h0K₂⟩ : TaxicabPlane) = 0 := by
    have hsymm : (negHomeomorph.image K₁).symm ⟨0, h0K₂⟩ = ⟨0, h0K₁⟩ :=
      (negHomeomorph.image K₁).injective (Subtype.ext (by simp))
    change negHomeomorph (e₁ ((negHomeomorph.image K₁).symm ⟨0, h0K₂⟩) : TaxicabPlane) = 0
    rw [hsymm, he₁_zero]; simp
  have hK₁_sum : ∀ x ∈ K₁, 0 ≤ x.fst + x.snd ∧ (x.fst + x.snd = 0 → x = 0) := by
    intro x hx
    obtain ⟨hx_Icc, hor⟩ := mem_twoGraphSet_iff.mp hx
    by_cases hx0 : x.fst = 0
    · have hy0 : x.snd = 0 := by
        rcases hor with hL | hU
        · rw [hL, hx0, hL_end]
        · rw [hU, hx0, hU_end]
      exact ⟨by linarith, fun _ ↦ taxicabPlane_ext (by simp [hx0]) (by simp [hy0])⟩
    · have hx_pos : 0 < x.fst := lt_of_le_of_ne hx_Icc.1 (Ne.symm hx0)
      have hL_gt : -x.fst < lowerLt p p.fst x.fst :=
        (lowerLt_bounds hp2_nn hp12 hp1 hr_le).2.2 (Or.inr (by linarith))
      have hsum_pos : 0 < x.fst + x.snd := by
        rcases hor with hL | hU
        · linarith
        · rcases hx_Icc.2.eq_or_lt with heq | hlt
          · rw [hU, heq, (upperLt_endpoints hp2_nn hp12 hp1 hr_le).2, hp2]; linarith
          · have hlt_LU := ((lowerLt_bounds hp2_nn hp12 hp1 hr_le).2.1
              ⟨by rw [hxmin0]; exact hx_pos, hlt⟩).trans
              (snd_lt_upperLt hp1 hr_le ⟨by rw [hxmin0]; exact hx_pos, hlt⟩)
            linarith
      exact ⟨hsum_pos.le, fun h0 ↦ absurd h0 hsum_pos.ne'⟩
  have hK_inter : ∀ x, x ∈ K₁ → x ∈ K₂ → x = 0 := by
    rintro x hx1 ⟨y, hy1, rfl⟩
    have h1 := (hK₁_sum (negHomeomorph y) hx1).1
    have h2 := (hK₁_sum y hy1).1
    simp only [negHomeomorph_apply, WithLp.neg_fst, WithLp.neg_snd] at h1
    exact (hK₁_sum (negHomeomorph y) hx1).2 (by simp; linarith)
  have hK₁_compact : IsCompact K₁ := isCompact_iff_compactSpace.mpr e_loop.compactSpace
  have hK₂_compact : IsCompact K₂ := hK₁_compact.image negHomeomorph.continuous
  have hagree : ∀ x, ∀ (hx₁ : x ∈ K₁) (hx₂ : x ∈ K₂),
      (e₁ ⟨x, hx₁⟩ : TaxicabPlane) = (e₂ ⟨x, hx₂⟩ : TaxicabPlane) := by
    intro x hx₁ hx₂
    rcases hK_inter x hx₁ hx₂ with rfl
    rw [he₁_zero, he₂_zero]
  have hinter : ∀ y ∈ L₁ ∩ L₂, ∃ x, ∃ hx₁ : x ∈ K₁,
      x ∈ K₂ ∧ (e₁ ⟨x, hx₁⟩ : TaxicabPlane) = y := by
    intro y hy
    rw [isJordanCurve_twoSquaresSharingVertex_parts.2.2, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨0, h0K₁, h0K₂, he₁_zero⟩
  have hK_union : K₁ ∪ K₂ = cassiniSet p (-p) p.fst := by
    ext x
    refine ⟨?_, fun hxK ↦ ?_⟩
    · rintro (hx1 | ⟨y, hy1, rfl⟩)
      · rcases eq_or_lt_of_le (hK₁_sum x hx1).1 with h0 | hpos
        · rw [(hK₁_sum x hx1).2 h0.symm, mem_cassiniSet_neg_iff_sliceProd,
            WithLp.zero_fst, WithLp.zero_snd]
          have hd := (sliceProd_diag_eq_iff hp2_nn hp12 0).mpr ⟨by linarith, by linarith⟩
          simpa [hp2] using hd
        · refine (mem_cassiniSet_pos_sum_iff hp2_nn hp12 hp1 hr_le hpos).mpr ?_
          rw [hxmin0]; exact mem_twoGraphSet_iff.mp hx1
      · rw [negHomeomorph_apply, neg_mem_cassiniSet_neg_iff]
        rcases eq_or_lt_of_le (hK₁_sum y hy1).1 with h0 | hpos
        · rw [(hK₁_sum y hy1).2 h0.symm, mem_cassiniSet_neg_iff_sliceProd,
            WithLp.zero_fst, WithLp.zero_snd]
          have hd := (sliceProd_diag_eq_iff hp2_nn hp12 0).mpr ⟨by linarith, by linarith⟩
          simpa [hp2] using hd
        · refine (mem_cassiniSet_pos_sum_iff hp2_nn hp12 hp1 hr_le hpos).mpr ?_
          rw [hxmin0]; exact mem_twoGraphSet_iff.mp hy1
    · rcases lt_trichotomy (x.fst + x.snd) 0 with hneg | hzero | hpos
      · right
        have hnxK : -x ∈ cassiniSet p (-p) p.fst := neg_mem_cassiniSet_neg_iff.mpr hxK
        have hnpos : 0 < (-x).fst + (-x).snd := by
          simp only [WithLp.neg_fst, WithLp.neg_snd]; linarith
        have hmem := (mem_cassiniSet_pos_sum_iff hp2_nn hp12 hp1 hr_le hnpos).mp hnxK
        rw [hxmin0] at hmem
        exact ⟨-x, mem_twoGraphSet_iff.mpr hmem, by simp⟩
      · left
        rw [mem_cassiniSet_neg_iff_sliceProd, show x.snd = -x.fst by linarith] at hxK
        have hdiag : sliceProd p x.fst (-x.fst) = (p.fst + p.snd) ^ 2 := by
          simpa [hp2] using hxK
        have hx_Icc := (sliceProd_diag_eq_iff hp2_nn hp12 x.fst).mp hdiag
        have hx0 : x = 0 := taxicabPlane_ext (by simp; linarith [hx_Icc.1, hx_Icc.2])
          (by simp; linarith [hx_Icc.1, hx_Icc.2])
        exact hx0 ▸ h0K₁
      · left
        have hmem := (mem_cassiniSet_pos_sum_iff hp2_nn hp12 hp1 hr_le hpos).mp hxK
        rw [hxmin0] at hmem
        exact mem_twoGraphSet_iff.mpr hmem
  exact (Homeomorph.setCongr hK_union.symm).trans
    ((homeomorphOfCompactUnion2 hK₁_compact hK₂_compact e₁ e₂ hagree hinter).trans
      (Homeomorph.setCongr twoSquaresSharingVertex_def.symm))

/-- When $0 < r = r^*$ and $p, q$ share a vertical or horizontal coordinate line, $K(p, q; r)$ is
homeomorphic to `twoSquaresSharingVertex`. -/
theorem homeomorph_twoSquaresSharingVertex_of_eq {p q : TaxicabPlane} {r : ℝ}
    (hr_pos : 0 < r) (hr : r = criticalRadius p q) (hcoord : p.fst = q.fst ∨ p.snd = q.snd) :
    Nonempty (cassiniSet p q r ≃ₜ twoSquaresSharingVertex) := by
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  have hcrit : criticalRadius p q = (φ p).fst + (φ p).snd := by
    rw [criticalRadius_def, ← φ.dist_eq p q, ← criticalRadius_def, criticalRadius_of_stdPos hstd]
  have hprod0 : |(φ p).fst - (φ q).fst| * |(φ p).snd - (φ q).snd| = 0 := by
    rw [abs_coord_sub_mul_isometryEquiv φ p q]
    rcases hcoord with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [hq] at hprod0
  simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add, ← two_mul,
    abs_of_nonneg (show 0 ≤ 2 * (φ p).fst by linarith),
    abs_of_nonneg (show 0 ≤ 2 * (φ p).snd by linarith)] at hprod0
  have hp2_zero : (φ p).snd = 0 := by
    rcases mul_eq_zero.mp (show (φ p).fst * (φ p).snd = 0 by linarith) with h1 | h2
    · linarith
    · exact h2
  have hp1_pos : 0 < (φ p).fst := by linarith [hr, hcrit, hp2_zero, hr_pos]
  have hr_eq : r = (φ p).fst := by linarith [hr, hcrit, hp2_zero]
  have himg : φ.toHomeomorph '' cassiniSet p q r = cassiniSet (φ p) (-φ p) (φ p).fst := by
    change φ '' cassiniSet p q r = _
    rw [image_isometryEquiv_cassiniSet, hq, hr_eq]
  exact ⟨(φ.toHomeomorph.image (cassiniSet p q r)).trans
    ((Homeomorph.setCongr himg).trans (stdPosVertexHomeomorph hp1_pos hp2_zero))⟩

/-- When $p \ne q$ share a coordinate line, the critical Cassini set $K(p, q; r^*)$ is homeomorphic
to `twoSquaresSharingVertex`. -/
theorem homeomorph_twoSquaresSharingVertex_criticalRadius {p q : TaxicabPlane}
    (hne : p ≠ q) (hcoord : p.fst = q.fst ∨ p.snd = q.snd) :
    Nonempty (cassiniSet p q (criticalRadius p q) ≃ₜ twoSquaresSharingVertex) :=
  homeomorph_twoSquaresSharingVertex_of_eq (criticalRadius_pos_iff.mpr hne) rfl hcoord

/-! ### Case 4: Critical parameter $r = r^* > 0$, general position (two squares sharing an edge) -/

private noncomputable def critMidParam (p : TaxicabPlane) (t : ℝ) : TaxicabPlane :=
  pt (-p.snd + 2 * p.snd * t) (p.snd - 2 * p.snd * t)

private noncomputable def critOuterPosParam (p : TaxicabPlane) (t : ℝ) : TaxicabPlane :=
  let r := p.fst + p.snd
  let b := xMax p r
  if t ≤ 1 / 2 then
    let x₁ := -p.snd + 2 * t * (b + p.snd)
    pt x₁ (upperLt p r x₁)
  else
    let x₂ := b - (2 * t - 1) * (b - p.snd)
    pt x₂ (lowerLt p r x₂)

private noncomputable def critOuterNegParam (p : TaxicabPlane) (t : ℝ) : TaxicabPlane :=
  -critOuterPosParam p (1 - t)

private lemma continuous_critOuterPosParam {p : TaxicabPlane}
    (hp2_pos : 0 < p.snd) (hp12 : p.snd ≤ p.fst) : Continuous (critOuterPosParam p) := by
  set r := p.fst + p.snd
  have hr_pos : 0 < r := by linarith
  have h1 : Continuous (fun t : ℝ ↦ -p.snd + 2 * t * (xMax p r + p.snd)) := by fun_prop
  have h2 : Continuous (fun t : ℝ ↦ xMax p r - (2 * t - 1) * (xMax p r - p.snd)) := by fun_prop
  refine Continuous.if_le (continuous_pt h1 ((continuous_upperLt p r).comp h1))
    (continuous_pt h2 ((continuous_lowerLt hp12 hr_pos.le le_rfl).comp h2))
    continuous_id continuous_const fun t ht ↦ ?_
  rw [ht]
  dsimp only
  have hx1 : -p.snd + 2 * (1 / 2 : ℝ) * (xMax p r + p.snd) = xMax p r := by ring
  have hx2 : xMax p r - (2 * (1 / 2 : ℝ) - 1) * (xMax p r - p.snd) = xMax p r := by ring
  rw [hx1, hx2, (upperLt_endpoints hp2_pos.le hp12 hr_pos le_rfl).2,
    (lowerLt_endpoints hp2_pos.le hp12 hr_pos le_rfl).2]

private lemma injOn_critOuterPosParam {p : TaxicabPlane}
    (hp2_pos : 0 < p.snd) (hp12 : p.snd ≤ p.fst) :
    Set.InjOn (critOuterPosParam p) (Set.Icc (0 : ℝ) 1) := by
  set r := p.fst + p.snd
  have hr_pos : 0 < r := by linarith
  have hxmax_gt : p.fst < xMax p r := xMax_gt_fst hp2_pos.le hp12 hr_pos
  have hb_add : 0 < xMax p r + p.snd := by linarith
  have hb_sub : 0 < xMax p r - p.snd := by linarith
  have hxmin_eq : xMinPos p r = -p.snd := by simp [xMinPos, r]
  intro t₁ ht₁ t₂ ht₂ heq
  have hf := congr_arg WithLp.fst heq
  have hs := congr_arg WithLp.snd heq
  simp only [critOuterPosParam] at hf hs
  by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
  · simp only [h1, h2, ↓reduceIte, pt_fst] at hf
    nlinarith
  · push Not at h2
    simp only [h1, not_le.mpr h2, ↓reduceIte, pt_fst, pt_snd] at hf hs
    set x₁ := -p.snd + 2 * t₁ * (xMax p r + p.snd)
    set x₂ := xMax p r - (2 * t₂ - 1) * (xMax p r - p.snd)
    have hx₂_ge : p.snd ≤ x₂ := by
      change p.snd ≤ xMax p r - (2 * t₂ - 1) * (xMax p r - p.snd)
      nlinarith [ht₂.2]
    have hx₂_lt : x₂ < xMax p r := by
      change xMax p r - (2 * t₂ - 1) * (xMax p r - p.snd) < xMax p r
      nlinarith
    rcases ht₁.1.eq_or_lt with rfl | ht₁_pos
    · have hx₁0 : x₁ = -p.snd := by simp [x₁]
      linarith
    · rcases h1.eq_or_lt with rfl | ht₁_lt
      · have hx₁b : x₁ = xMax p r := by simp only [x₁]; ring
        linarith
      · have hx₁_Ioo : x₁ ∈ Set.Ioo (xMinPos p r) (xMax p r) := by
          rw [hxmin_eq]; simp only [x₁, Set.mem_Ioo]; exact ⟨by nlinarith, by nlinarith⟩
        have hu_gt : p.snd < upperLt p r x₁ := snd_lt_upperLt hr_pos le_rfl hx₁_Ioo
        have hl_lt : lowerLt p r x₂ < p.snd :=
          (lowerLt_bounds hp2_pos.le hp12 hr_pos le_rfl).2.1 ⟨by rw [hxmin_eq]; linarith, hx₂_lt⟩
        linarith
  · push Not at h1
    simp only [not_le.mpr h1, h2, ↓reduceIte, pt_fst, pt_snd] at hf hs
    set x₂ := -p.snd + 2 * t₂ * (xMax p r + p.snd)
    set x₁ := xMax p r - (2 * t₁ - 1) * (xMax p r - p.snd)
    have hx₁_ge : p.snd ≤ x₁ := by
      change p.snd ≤ xMax p r - (2 * t₁ - 1) * (xMax p r - p.snd)
      nlinarith [ht₁.2]
    have hx₁_lt : x₁ < xMax p r := by
      change xMax p r - (2 * t₁ - 1) * (xMax p r - p.snd) < xMax p r
      nlinarith
    rcases ht₂.1.eq_or_lt with rfl | ht₂_pos
    · have hx₂0 : x₂ = -p.snd := by simp [x₂]
      linarith
    · rcases h2.eq_or_lt with rfl | ht₂_lt
      · have hx₂b : x₂ = xMax p r := by simp only [x₂]; ring
        linarith
      · have hx₂_Ioo : x₂ ∈ Set.Ioo (xMinPos p r) (xMax p r) := by
          rw [hxmin_eq]; simp only [x₂, Set.mem_Ioo]; exact ⟨by nlinarith, by nlinarith⟩
        have hu_gt : p.snd < upperLt p r x₂ := snd_lt_upperLt hr_pos le_rfl hx₂_Ioo
        have hl_lt : lowerLt p r x₁ < p.snd :=
          (lowerLt_bounds hp2_pos.le hp12 hr_pos le_rfl).2.1 ⟨by rw [hxmin_eq]; linarith, hx₁_lt⟩
        linarith
  · push Not at h1 h2
    simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte, pt_fst] at hf
    nlinarith

private lemma critOuterPosParam_endpoints {p : TaxicabPlane}
    (hp2_pos : 0 < p.snd) (hp12 : p.snd ≤ p.fst) :
    critOuterPosParam p 0 = pt (-p.snd) p.snd ∧
      critOuterPosParam p 1 = pt p.snd (-p.snd) := by
  set r := p.fst + p.snd
  have hr_pos : 0 < r := by linarith
  have hxmin_eq : xMinPos p r = -p.snd := by simp [xMinPos, r]
  refine ⟨?_, ?_⟩
  · simp only [critOuterPosParam, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      mul_zero, zero_mul, add_zero]
    have hu_end := (upperLt_endpoints hp2_pos.le hp12 hr_pos le_rfl).1
    rw [hxmin_eq] at hu_end
    rw [hu_end]
  · simp only [critOuterPosParam, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    have hx : xMax p r - (2 * (1 : ℝ) - 1) * (xMax p r - p.snd) = p.snd := by ring
    have hl : lowerLt p r p.snd = -p.snd := by
      have hc0 : √((p.fst + p.snd) ^ 2 - r ^ 2) = 0 := by simp [r]
      simp [lowerLt, hp12, midLower, hc0]
    rw [hx, hl]

private lemma critOuterPosParam_sum {p : TaxicabPlane}
    (hp2_pos : 0 < p.snd) (hp12 : p.snd ≤ p.fst)
    {x : TaxicabPlane} (hx : x ∈ critOuterPosParam p '' Set.Icc (0 : ℝ) 1) :
    0 ≤ x.fst + x.snd ∧
      (x.fst + x.snd = 0 → x = pt (-p.snd) p.snd ∨ x = pt p.snd (-p.snd)) := by
  set r := p.fst + p.snd
  have hr_pos : 0 < r := by linarith
  have hxmin_eq : xMinPos p r = -p.snd := by simp [xMinPos, r]
  have hxmax_gt : p.fst < xMax p r := xMax_gt_fst hp2_pos.le hp12 hr_pos
  obtain ⟨t, ⟨ht_ge, ht_le⟩, rfl⟩ := hx
  rcases ht_ge.eq_or_lt with rfl | ht_pos
  · rw [(critOuterPosParam_endpoints hp2_pos hp12).1]; simp
  · rcases ht_le.eq_or_lt with rfl | ht_lt
    · rw [(critOuterPosParam_endpoints hp2_pos hp12).2]; simp
    · have hpos : 0 < (critOuterPosParam p t).fst + (critOuterPosParam p t).snd := by
        simp only [critOuterPosParam]
        split_ifs with hhalf
        · set x₁ := -p.snd + 2 * t * (xMax p r + p.snd)
          have hx₁_gt : -p.snd < x₁ := by
            simp only [x₁]; nlinarith [show 0 < xMax p r + p.snd by linarith]
          have hx₁_le : x₁ ≤ xMax p r := by
            simp only [x₁]; nlinarith [show 0 < xMax p r + p.snd by linarith]
          simp only [pt_fst, pt_snd]
          rcases hx₁_le.eq_or_lt with heq | hlt
          · rw [heq, (upperLt_endpoints hp2_pos.le hp12 hr_pos le_rfl).2]; linarith
          · have hu_gt := snd_lt_upperLt hr_pos le_rfl ⟨by rw [hxmin_eq]; exact hx₁_gt, hlt⟩
            linarith
        · push Not at hhalf
          set x₂ := xMax p r - (2 * t - 1) * (xMax p r - p.snd)
          have hx₂_gt : p.snd < x₂ := by
            simp only [x₂]; nlinarith [show 0 < xMax p r - p.snd by linarith]
          simp only [pt_fst, pt_snd]
          have hl_gt := (lowerLt_bounds hp2_pos.le hp12 hr_pos le_rfl).2.2 (Or.inr hx₂_gt)
          linarith
      exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩

private lemma critParts_union_eq {p : TaxicabPlane}
    (hp2_pos : 0 < p.snd) (hp12 : p.snd ≤ p.fst) :
    ((critMidParam p '' Set.Icc (0 : ℝ) 1) ∪
        (critOuterPosParam p '' Set.Icc (0 : ℝ) 1)) ∪
        (critOuterNegParam p '' Set.Icc (0 : ℝ) 1) =
      cassiniSet p (-p) (p.fst + p.snd) := by
  set r := p.fst + p.snd
  have hr_pos : 0 < r := by linarith
  have hxmin_eq : xMinPos p r = -p.snd := by simp [xMinPos, r]
  have hxmax_gt : p.fst < xMax p r := xMax_gt_fst hp2_pos.le hp12 hr_pos
  have hA₁_sub : critOuterPosParam p '' Set.Icc (0 : ℝ) 1 ⊆ cassiniSet p (-p) r := by
    rintro _ ⟨t, ⟨ht_ge, ht_le⟩, rfl⟩
    simp only [critOuterPosParam]
    split_ifs with hhalf
    · set x₁ := -p.snd + 2 * t * (xMax p r + p.snd)
      have hx₁_Icc : x₁ ∈ Set.Icc (xMinPos p r) (xMax p r) := by
        rw [hxmin_eq]; simp only [x₁, Set.mem_Icc]
        exact ⟨by nlinarith [show 0 < xMax p r + p.snd by linarith],
          by nlinarith [show 0 < xMax p r + p.snd by linarith]⟩
      rw [mem_cassiniSet_neg_iff_sliceProd, pt_fst, pt_snd]
      exact sliceProd_upperLt hp2_pos.le hp12 hr_pos le_rfl hx₁_Icc
    · push Not at hhalf
      set x₂ := xMax p r - (2 * t - 1) * (xMax p r - p.snd)
      have hx₂_Icc : x₂ ∈ Set.Icc (xMinPos p r) (xMax p r) := by
        rw [hxmin_eq]; simp only [x₂, Set.mem_Icc]
        exact ⟨by nlinarith [show 0 < xMax p r - p.snd by linarith],
          by nlinarith [show 0 < xMax p r - p.snd by linarith]⟩
      rw [mem_cassiniSet_neg_iff_sliceProd, pt_fst, pt_snd]
      exact sliceProd_lowerLt hp2_pos.le hp12 hr_pos le_rfl hx₂_Icc
  have hpos_in_A₁ : ∀ x ∈ cassiniSet p (-p) r, 0 < x.fst + x.snd →
      x ∈ critOuterPosParam p '' Set.Icc (0 : ℝ) 1 := by
    intro x hxK hpos
    obtain ⟨hx_Icc, hor⟩ :=
      (mem_cassiniSet_pos_sum_iff hp2_pos.le hp12 hr_pos le_rfl hpos).mp hxK
    rw [hxmin_eq] at hx_Icc
    rcases hor with hL | hU
    · rcases hx_Icc.2.eq_or_lt with heq | hlt
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [critOuterPosParam, le_refl, ↓reduceIte]
        have hx1 : -p.snd + 2 * (1 / 2 : ℝ) * (xMax p r + p.snd) = xMax p r := by ring
        rw [hx1, (upperLt_endpoints hp2_pos.le hp12 hr_pos le_rfl).2,
          ← (lowerLt_endpoints hp2_pos.le hp12 hr_pos le_rfl).2, ← heq, ← hL, pt_fst_snd]
      · have hx_gt_snd : p.snd < x.fst := by
          by_contra hle
          push Not at hle
          have hc0 : √((p.fst + p.snd) ^ 2 - r ^ 2) = 0 := by simp [r]
          have hl_eq : lowerLt p r x.fst = -x.fst := by
            simp [lowerLt, show x.fst ≤ p.fst by linarith, midLower, hc0, hle]
          linarith
        let t := (1 + (xMax p r - x.fst) / (xMax p r - p.snd)) / 2
        have hden : 0 < xMax p r - p.snd := by linarith
        have ht_gt : 1 / 2 < t := by
          simp only [t]
          have hq_pos : 0 < (xMax p r - x.fst) / (xMax p r - p.snd) := div_pos (by linarith) hden
          linarith
        refine ⟨t, ⟨by linarith, ?_⟩, ?_⟩
        · simp only [t]
          have hq_le : (xMax p r - x.fst) / (xMax p r - p.snd) ≤ 1 :=
            (div_le_one hden).mpr (by linarith)
          linarith
        · simp only [critOuterPosParam, not_le.mpr ht_gt, ↓reduceIte]
          have hx_eq : xMax p r - (2 * t - 1) * (xMax p r - p.snd) = x.fst := by
            simp only [t]; field_simp [hden.ne']; ring
          rw [hx_eq, ← hL, pt_fst_snd]
    · let t := (x.fst + p.snd) / (2 * (xMax p r + p.snd))
      have hden : 0 < xMax p r + p.snd := by linarith
      have ht_le : t ≤ 1 / 2 := by
        simp only [t]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hx_Icc.2]
      refine ⟨t, ⟨div_nonneg (by linarith [hx_Icc.1]) (by positivity), by linarith⟩, ?_⟩
      simp only [critOuterPosParam, ht_le, ↓reduceIte]
      have hx_eq : -p.snd + 2 * t * (xMax p r + p.snd) = x.fst := by
        simp only [t]; field_simp [hden.ne']; ring
      rw [hx_eq, ← hU, pt_fst_snd]
  ext x
  refine ⟨?_, fun hxK ↦ ?_⟩
  · rintro ((⟨t, ht, rfl⟩ | hx1) | ⟨t, ht, rfl⟩)
    · rw [mem_cassiniSet_neg_iff_sliceProd]
      simp only [critMidParam, pt_fst, pt_snd]
      rw [show p.snd - 2 * p.snd * t = -(-p.snd + 2 * p.snd * t) by ring]
      exact (sliceProd_diag_eq_iff hp2_pos.le hp12 _).mpr
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · exact hA₁_sub hx1
    · simp only [critOuterNegParam]
      exact neg_mem_cassiniSet_neg_iff.mpr
        (hA₁_sub ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩)
  · rcases lt_trichotomy (x.fst + x.snd) 0 with hneg | hzero | hpos
    · right
      have hnxK : -x ∈ cassiniSet p (-p) r := neg_mem_cassiniSet_neg_iff.mpr hxK
      have hnpos : 0 < (-x).fst + (-x).snd := by
        simp only [WithLp.neg_fst, WithLp.neg_snd]; linarith
      obtain ⟨s, hs, hγs⟩ := hpos_in_A₁ (-x) hnxK hnpos
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      simp only [critOuterNegParam, sub_sub_cancel, hγs, neg_neg]
    · left; left
      rw [mem_cassiniSet_neg_iff_sliceProd, show x.snd = -x.fst by linarith] at hxK
      have hx_Icc := (sliceProd_diag_eq_iff hp2_pos.le hp12 x.fst).mp hxK
      refine ⟨(x.fst + p.snd) / (2 * p.snd),
        ⟨div_nonneg (by linarith [hx_Icc.1]) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [hx_Icc.2])⟩, ?_⟩
      ext
      · simp only [critMidParam, pt_fst]; field_simp [hp2_pos.ne']; ring
      · simp only [critMidParam, pt_snd]; field_simp [hp2_pos.ne']; linarith
    · exact Or.inl (Or.inr (hpos_in_A₁ x hxK hpos))

private noncomputable def stdPosEdgeHomeomorph {p : TaxicabPlane}
    (hp2_pos : 0 < p.snd) (hp12 : p.snd ≤ p.fst) :
    cassiniSet p (-p) (p.fst + p.snd) ≃ₜ twoSquaresSharingEdge := by
  let u := pt (-p.snd) p.snd
  let v := pt p.snd (-p.snd)
  have hγ₀_cont : Continuous (critMidParam p) := continuous_pt (by fun_prop) (by fun_prop)
  have hγ₀_inj : Set.InjOn (critMidParam p) (Set.Icc (0 : ℝ) 1) := fun t₁ _ t₂ _ h ↦ by
    have hf := congr_arg WithLp.fst h; simp only [critMidParam, pt_fst] at hf; nlinarith
  have hγ₁_cont : Continuous (critOuterPosParam p) := continuous_critOuterPosParam hp2_pos hp12
  have hγ₁_inj : Set.InjOn (critOuterPosParam p) (Set.Icc (0 : ℝ) 1) :=
    injOn_critOuterPosParam hp2_pos hp12
  have hγ₂_cont : Continuous (critOuterNegParam p) := (hγ₁_cont.comp (by fun_prop)).neg
  have hγ₂_inj : Set.InjOn (critOuterNegParam p) (Set.Icc (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have h1 := hγ₁_inj ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ (neg_injective h)
    linarith
  let e₀ := (arcImageHomeomorph hγ₀_cont hγ₀_inj).symm.trans
    (arcImageHomeomorph continuous_sqMidParam injOn_sqMidParam)
  let e₁ := (arcImageHomeomorph hγ₁_cont hγ₁_inj).symm.trans
    (arcImageHomeomorph continuous_sqOuterRightParam injOn_sqOuterRightParam)
  let e₂ := (arcImageHomeomorph hγ₂_cont hγ₂_inj).symm.trans
    (arcImageHomeomorph continuous_sqOuterLeftParam injOn_sqOuterLeftParam)
  have map_end : ∀ {γ δ : ℝ → TaxicabPlane} (hγ : Continuous γ)
      (hγi : Set.InjOn γ (Set.Icc (0 : ℝ) 1)) (hδ : Continuous δ)
      (hδi : Set.InjOn δ (Set.Icc (0 : ℝ) 1)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hx : γ t ∈ γ '' Set.Icc (0 : ℝ) 1),
      (((arcImageHomeomorph hγ hγi).symm.trans (arcImageHomeomorph hδ hδi)) ⟨γ t, hx⟩ :
        TaxicabPlane) = δ t := by
    intro γ δ hγ hγi hδ hδi t ht hx
    have hsymm : (arcImageHomeomorph hγ hγi).symm ⟨γ t, hx⟩ = ⟨t, ht⟩ :=
      (arcImageHomeomorph hγ hγi).injective (Subtype.ext (by simp [coe_arcImageHomeomorph_apply]))
    change (arcImageHomeomorph hδ hδi ((arcImageHomeomorph hγ hγi).symm ⟨γ t, hx⟩) :
      TaxicabPlane) = δ t
    rw [hsymm, coe_arcImageHomeomorph_apply]
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ₀_0 : critMidParam p 0 = u := by ext <;> simp [critMidParam, u]
  have hγ₀_1 : critMidParam p 1 = v := by ext <;> simp [critMidParam, v] <;> ring
  obtain ⟨hγ₁_0, hγ₁_1⟩ := critOuterPosParam_endpoints hp2_pos hp12
  have hγ₂_0 : critOuterNegParam p 0 = u := by
    rw [critOuterNegParam, sub_zero, hγ₁_1, neg_pt]; simp [u]
  have hγ₂_1 : critOuterNegParam p 1 = v := by
    rw [critOuterNegParam, sub_self, hγ₁_0, neg_pt]; simp [v]
  obtain ⟨hδ₀_0, hδ₀_1, hδ₁_0, hδ₁_1, hδ₂_0, hδ₂_1⟩ := sqArc_endpoints
  obtain ⟨hEsq_fst, hB₁_fst, hB₂_fst⟩ := sqArc_fst_signs
  have huE₀ : u ∈ critMidParam p '' Set.Icc (0 : ℝ) 1 := ⟨0, ht0, hγ₀_0⟩
  have hvE₀ : v ∈ critMidParam p '' Set.Icc (0 : ℝ) 1 := ⟨1, ht1, hγ₀_1⟩
  have huA₁ : u ∈ critOuterPosParam p '' Set.Icc (0 : ℝ) 1 := ⟨0, ht0, hγ₁_0⟩
  have hvA₁ : v ∈ critOuterPosParam p '' Set.Icc (0 : ℝ) 1 := ⟨1, ht1, hγ₁_1⟩
  have huA₂ : u ∈ critOuterNegParam p '' Set.Icc (0 : ℝ) 1 := ⟨0, ht0, hγ₂_0⟩
  have hvA₂ : v ∈ critOuterNegParam p '' Set.Icc (0 : ℝ) 1 := ⟨1, ht1, hγ₂_1⟩
  have he₀_u : (e₀ ⟨u, huE₀⟩ : TaxicabPlane) = pt 0 1 := by
    simpa only [e₀, hγ₀_0, hδ₀_0] using
      map_end hγ₀_cont hγ₀_inj continuous_sqMidParam injOn_sqMidParam 0 ht0 ⟨0, ht0, rfl⟩
  have he₀_v : (e₀ ⟨v, hvE₀⟩ : TaxicabPlane) = pt 0 0 := by
    simpa only [e₀, hγ₀_1, hδ₀_1] using
      map_end hγ₀_cont hγ₀_inj continuous_sqMidParam injOn_sqMidParam 1 ht1 ⟨1, ht1, rfl⟩
  have he₁_u : (e₁ ⟨u, huA₁⟩ : TaxicabPlane) = pt 0 1 := by
    simpa only [e₁, hγ₁_0, hδ₁_0, u] using
      map_end hγ₁_cont hγ₁_inj continuous_sqOuterRightParam injOn_sqOuterRightParam 0 ht0
        ⟨0, ht0, rfl⟩
  have he₁_v : (e₁ ⟨v, hvA₁⟩ : TaxicabPlane) = pt 0 0 := by
    simpa only [e₁, hγ₁_1, hδ₁_1, v] using
      map_end hγ₁_cont hγ₁_inj continuous_sqOuterRightParam injOn_sqOuterRightParam 1 ht1
        ⟨1, ht1, rfl⟩
  have he₂_u : (e₂ ⟨u, huA₂⟩ : TaxicabPlane) = pt 0 1 := by
    simpa only [e₂, hγ₂_0, hδ₂_0] using
      map_end hγ₂_cont hγ₂_inj continuous_sqOuterLeftParam injOn_sqOuterLeftParam 0 ht0
        ⟨0, ht0, rfl⟩
  have he₂_v : (e₂ ⟨v, hvA₂⟩ : TaxicabPlane) = pt 0 0 := by
    simpa only [e₂, hγ₂_1, hδ₂_1] using
      map_end hγ₂_cont hγ₂_inj continuous_sqOuterLeftParam injOn_sqOuterLeftParam 1 ht1
        ⟨1, ht1, rfl⟩
  have hE₀_sum : ∀ x ∈ critMidParam p '' Set.Icc (0 : ℝ) 1, x.fst + x.snd = 0 := by
    rintro _ ⟨t, _, rfl⟩; simp only [critMidParam, pt_fst, pt_snd]; ring
  have hA₂_sum : ∀ x ∈ critOuterNegParam p '' Set.Icc (0 : ℝ) 1,
      x.fst + x.snd ≤ 0 ∧ (x.fst + x.snd = 0 → x = u ∨ x = v) := by
    rintro _ ⟨t, ht, rfl⟩
    have h := critOuterPosParam_sum hp2_pos hp12
      ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    have hsum_neg : (critOuterNegParam p t).fst + (critOuterNegParam p t).snd =
        -((critOuterPosParam p (1 - t)).fst + (critOuterPosParam p (1 - t)).snd) := by
      simp only [critOuterNegParam, WithLp.neg_fst, WithLp.neg_snd]; ring
    refine ⟨by linarith [h.1], fun h0 ↦ ?_⟩
    rcases h.2 (by linarith) with h1 | h1
    · right; rw [critOuterNegParam, h1, neg_pt]; simp [v]
    · left; rw [critOuterNegParam, h1, neg_pt]; simp [u]
  have hE₀_comp : IsCompact (critMidParam p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hγ₀_cont
  have hA₁_comp : IsCompact (critOuterPosParam p '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image hγ₁_cont
  have hA₂_comp : IsCompact (critOuterNegParam p '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image hγ₂_cont
  have hagree01 : ∀ x, ∀ (hx₀ : x ∈ critMidParam p '' Set.Icc (0 : ℝ) 1)
      (hx₁ : x ∈ critOuterPosParam p '' Set.Icc (0 : ℝ) 1),
      (e₀ ⟨x, hx₀⟩ : TaxicabPlane) = (e₁ ⟨x, hx₁⟩ : TaxicabPlane) := by
    intro x hx₀ hx₁
    rcases (critOuterPosParam_sum hp2_pos hp12 hx₁).2 (hE₀_sum x hx₀) with rfl | rfl
    · rw [he₀_u, he₁_u]
    · rw [he₀_v, he₁_v]
  have hinter01 : ∀ y ∈ (sqMidParam '' Set.Icc (0 : ℝ) 1) ∩
        (sqOuterRightParam '' Set.Icc (0 : ℝ) 1),
      ∃ x, ∃ hx₀ : x ∈ critMidParam p '' Set.Icc (0 : ℝ) 1,
        x ∈ critOuterPosParam p '' Set.Icc (0 : ℝ) 1 ∧ (e₀ ⟨x, hx₀⟩ : TaxicabPlane) = y := by
    intro y ⟨hy0, hy1⟩
    rcases (hB₁_fst y hy1).2 (hEsq_fst y hy0) with rfl | rfl
    · exact ⟨u, huE₀, huA₁, he₀_u⟩
    · exact ⟨v, hvE₀, hvA₁, he₀_v⟩
  let e₀₁ := homeomorphOfCompactUnion2 hE₀_comp hA₁_comp e₀ e₁ hagree01 hinter01
  have he₀₁_u : ∀ hx : u ∈ (critMidParam p '' Set.Icc (0 : ℝ) 1) ∪
      (critOuterPosParam p '' Set.Icc (0 : ℝ) 1),
      (e₀₁ ⟨u, hx⟩ : TaxicabPlane) = pt 0 1 := fun hx ↦ by
    rw [coe_homeomorphOfCompactUnion2_left hE₀_comp hA₁_comp e₀ e₁ hagree01 hinter01 hx huE₀, he₀_u]
  have he₀₁_v : ∀ hx : v ∈ (critMidParam p '' Set.Icc (0 : ℝ) 1) ∪
      (critOuterPosParam p '' Set.Icc (0 : ℝ) 1),
      (e₀₁ ⟨v, hx⟩ : TaxicabPlane) = pt 0 0 := fun hx ↦ by
    rw [coe_homeomorphOfCompactUnion2_left hE₀_comp hA₁_comp e₀ e₁ hagree01 hinter01 hx hvE₀, he₀_v]
  have hagree012 : ∀ x, ∀ (hx₀₁ : x ∈ (critMidParam p '' Set.Icc (0 : ℝ) 1) ∪
        (critOuterPosParam p '' Set.Icc (0 : ℝ) 1))
      (hx₂ : x ∈ critOuterNegParam p '' Set.Icc (0 : ℝ) 1),
      (e₀₁ ⟨x, hx₀₁⟩ : TaxicabPlane) = (e₂ ⟨x, hx₂⟩ : TaxicabPlane) := by
    intro x hx₀₁ hx₂
    have h0 : x.fst + x.snd = 0 := by
      rcases hx₀₁ with hx₀ | hx₁
      · exact hE₀_sum x hx₀
      · linarith [(critOuterPosParam_sum hp2_pos hp12 hx₁).1, (hA₂_sum x hx₂).1]
    rcases (hA₂_sum x hx₂).2 h0 with rfl | rfl
    · rw [he₀₁_u hx₀₁, he₂_u]
    · rw [he₀₁_v hx₀₁, he₂_v]
  have hinter012 : ∀ y ∈ ((sqMidParam '' Set.Icc (0 : ℝ) 1) ∪
        (sqOuterRightParam '' Set.Icc (0 : ℝ) 1)) ∩ (sqOuterLeftParam '' Set.Icc (0 : ℝ) 1),
      ∃ x, ∃ hx₀₁ : x ∈ (critMidParam p '' Set.Icc (0 : ℝ) 1) ∪
        (critOuterPosParam p '' Set.Icc (0 : ℝ) 1),
        x ∈ critOuterNegParam p '' Set.Icc (0 : ℝ) 1 ∧ (e₀₁ ⟨x, hx₀₁⟩ : TaxicabPlane) = y := by
    intro y ⟨hy01, hy2⟩
    have hf0 : y.fst = 0 := by
      rcases hy01 with hy0 | hy1
      · exact hEsq_fst y hy0
      · linarith [(hB₁_fst y hy1).1, (hB₂_fst y hy2).1]
    rcases (hB₂_fst y hy2).2 hf0 with rfl | rfl
    · exact ⟨u, Or.inl huE₀, huA₂, he₀₁_u (Or.inl huE₀)⟩
    · exact ⟨v, Or.inl hvE₀, hvA₂, he₀₁_v (Or.inl hvE₀)⟩
  exact (Homeomorph.setCongr (critParts_union_eq hp2_pos hp12).symm).trans
    ((homeomorphOfCompactUnion2 (hE₀_comp.union hA₁_comp) hA₂_comp
      e₀₁ e₂ hagree012 hinter012).trans
      (Homeomorph.setCongr sqParts_union_eq))

/-- When $r = r^*$ and $p, q$ do not share a coordinate line ($p_1 \ne q_1$ and $p_2 \ne q_2$),
the taxicab Cassini set $K(p, q; r)$ is homeomorphic to `twoSquaresSharingEdge`. -/
theorem homeomorph_twoSquaresSharingEdge_of_eq {p q : TaxicabPlane} {r : ℝ}
    (hr : r = criticalRadius p q) (h1 : p.fst ≠ q.fst) (h2 : p.snd ≠ q.snd) :
    Nonempty (cassiniSet p q r ≃ₜ twoSquaresSharingEdge) := by
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  have hcrit : criticalRadius p q = (φ p).fst + (φ p).snd := by
    rw [criticalRadius_def, ← φ.dist_eq p q, ← criticalRadius_def, criticalRadius_of_stdPos hstd]
  have hprod_pos : 0 < |(φ p).fst - (φ q).fst| * |(φ p).snd - (φ q).snd| := by
    rw [abs_coord_sub_mul_isometryEquiv φ p q]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr h1)) (abs_pos.mpr (sub_ne_zero.mpr h2))
  rw [hq] at hprod_pos
  simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add, ← two_mul,
    abs_of_nonneg (show 0 ≤ 2 * (φ p).fst by linarith),
    abs_of_nonneg (show 0 ≤ 2 * (φ p).snd by linarith)] at hprod_pos
  have hp2_pos : 0 < (φ p).snd := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle hp2] at hprod_pos; linarith
  have hr_eq : r = (φ p).fst + (φ p).snd := hr.trans hcrit
  have himg : φ.toHomeomorph '' cassiniSet p q r =
      cassiniSet (φ p) (-φ p) ((φ p).fst + (φ p).snd) := by
    change φ '' cassiniSet p q r = _
    rw [image_isometryEquiv_cassiniSet, hq, hr_eq]
  exact ⟨(φ.toHomeomorph.image (cassiniSet p q r)).trans
    ((Homeomorph.setCongr himg).trans (stdPosEdgeHomeomorph hp2_pos hp12))⟩

/-- When $p_1 \ne q_1$ and $p_2 \ne q_2$, the critical Cassini set $K(p, q; r^*)$ is homeomorphic
to `twoSquaresSharingEdge`. -/
theorem homeomorph_twoSquaresSharingEdge_criticalRadius {p q : TaxicabPlane}
    (h1 : p.fst ≠ q.fst) (h2 : p.snd ≠ q.snd) :
    Nonempty (cassiniSet p q (criticalRadius p q) ≃ₜ twoSquaresSharingEdge) :=
  homeomorph_twoSquaresSharingEdge_of_eq rfl h1 h2

/-! ### Complete geometric, topological, and algebraic description -/

/-- Complete geometric, topological, and standard-position algebraic description of the taxicab
Cassini set $K(p, q; r)$ for $p, q \in (\mathbb{R}^2, d)$ and $r > 0$:
1. In each quadrant $Q$, $K \cap Q$ is empty or a guide-line segment between the bounding
   coordinate lines of $Q$.
2. In the central rectangle $R$, $K \cap R$ is empty, a single segment on the equidistant locus, or
   two segments on disjoint guide lines parallel to $E(p, q) \cap R$.
3. In each half-strip $S$, $K \cap S = \mathcal{H}(g; r) \cap S$ for a guide complement $g$ whose
   defining guide lines avoid $\mathrm{int}(S)$.
4. The regional pieces agree on shared boundaries and their union across all nine regions is $K$.
5. Topologically, $K$ is two disjoint Jordan curves if $r < r^*$, a single Jordan curve if
   $r > r^*$, homeomorphic to `twoSquaresSharingEdge` if $r = r^*$ and $p_1 \ne q_1$, $p_2 \ne q_2$,
   and homeomorphic to `twoSquaresSharingVertex` if $r = r^*$ and $p, q$ share a coordinate line.
6. When $m(p, q)$ and $p$ are in standard position, $K$ satisfies the explicit interior equations
   across quadrants, the central rectangle, and half-strips. -/
theorem cassiniSet_geometric_description (p q : TaxicabPlane) {r : ℝ} (hr : 0 < r) :
    (∀ Q ∈ quadrants p q,
      cassiniSet p q r ∩ Q = ∅ ∨
        ∃ (a b : TaxicabPlane) (L L₁ L₂ : Set TaxicabPlane),
          IsGuideLine L ∧ (L₁ = coordLine1 p ∨ L₁ = coordLine1 q) ∧
          (L₂ = coordLine2 p ∨ L₂ = coordLine2 q) ∧ Q ∩ (L₁ ∪ L₂) = frontier Q ∧
          a ∈ L₁ ∩ Q ∧ b ∈ L₂ ∩ Q ∧ segment ℝ a b ⊆ L ∧ cassiniSet p q r ∩ Q = segment ℝ a b) ∧
    (∃ L₀ : Set TaxicabPlane,
      IsGuideLine L₀ ∧ equidistantSet p q ∩ centralRect p q ⊆ L₀ ∧
      (cassiniSet p q r ∩ centralRect p q = ∅ ∨
        (∃ a b : TaxicabPlane,
          cassiniSet p q r ∩ centralRect p q = equidistantSet p q ∩ centralRect p q ∧
          cassiniSet p q r ∩ centralRect p q = segment ℝ a b ∧ segment ℝ a b ⊆ L₀) ∨
        (∃ (a₁ b₁ a₂ b₂ : TaxicabPlane) (L₁ L₂ : Set TaxicabPlane),
          ParallelGuideLines L₁ L₀ ∧ ParallelGuideLines L₂ L₀ ∧ Disjoint L₁ L₂ ∧
          segment ℝ a₁ b₁ ⊆ L₁ ∧ segment ℝ a₂ b₂ ⊆ L₂ ∧
          cassiniSet p q r ∩ centralRect p q = segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂))) ∧
    (∀ S ∈ halfStrips p q,
      ∃ g ∈ ({guideComplPos p q, guideComplNeg p q} : Set TaxicabPlane),
        Disjoint (guideLinePos g ∪ guideLineNeg g) (interior S) ∧
          cassiniSet p q r ∩ S = guideHyperbolaPair g r ∩ S) ∧
    ((∀ M₁ ∈ nineRegions p q, ∀ M₂ ∈ nineRegions p q,
        (cassiniSet p q r ∩ M₁) ∩ M₂ = (cassiniSet p q r ∩ M₂) ∩ M₁) ∧
      (⋃ M ∈ nineRegions p q, cassiniSet p q r ∩ M) = cassiniSet p q r) ∧
    ((r < criticalRadius p q →
        ∃ C₁ C₂ : Set TaxicabPlane,
          Disjoint C₁ C₂ ∧ TauCeti.IsJordanCurve C₁ ∧ TauCeti.IsJordanCurve C₂ ∧
            cassiniSet p q r = C₁ ∪ C₂) ∧
      (criticalRadius p q < r → TauCeti.IsJordanCurve (cassiniSet p q r)) ∧
      (r = criticalRadius p q → p.fst ≠ q.fst → p.snd ≠ q.snd →
        Nonempty (cassiniSet p q r ≃ₜ twoSquaresSharingEdge)) ∧
      (r = criticalRadius p q → (p.fst = q.fst ∨ p.snd = q.snd) →
        Nonempty (cassiniSet p q r ≃ₜ twoSquaresSharingVertex))) ∧
    (InStandardPosition (taxicabMidpoint p q) p →
      (∀ Q ∈ quadrants p q, ∀ x ∈ interior Q,
        x ∈ cassiniSet p q r ↔ coordSign1 p x * x.fst + coordSign2 p x * x.snd =
          √((coordSign1 p x * p.fst + coordSign2 p x * p.snd) ^ 2 + r ^ 2)) ∧
      (∀ x ∈ interior (centralRect p q),
        x ∈ cassiniSet p q r ↔ r ≤ p.fst + p.snd ∧
          (x.fst + x.snd = √((p.fst + p.snd) ^ 2 - r ^ 2) ∨
            x.fst + x.snd = -√((p.fst + p.snd) ^ 2 - r ^ 2))) ∧
      (∀ S ∈ halfStrips p q, ∀ x ∈ interior S,
        x ∈ cassiniSet p q r ↔
          (x.fst - coordSign1 p x * coordSign2 p x * p.snd) ^ 2 -
              (x.snd - coordSign1 p x * coordSign2 p x * p.fst) ^ 2 =
            coordSign1 p x * coordSign1 q x * r ^ 2)) :=
  ⟨fun _ hQ ↦ cassiniSet_inter_quadrant p q r hQ,
    cassiniSet_inter_centralRect_trichotomy p q hr.le,
    fun _ hS ↦ cassiniSet_inter_halfStrip p q r hS,
    ⟨fun M₁ _ M₂ _ ↦ cassiniSet_inter_region_inter_eq p q r M₁ M₂,
      iUnion_nineRegions_cassiniSet p q r⟩,
    ⟨exists_disjoint_isJordanCurve_union_of_lt hr,
      isJordanCurve_cassiniSet_of_gt,
      fun heq h1 h2 ↦ homeomorph_twoSquaresSharingEdge_of_eq heq h1 h2,
      fun heq hcoord ↦ homeomorph_twoSquaresSharingVertex_of_eq hr heq hcoord⟩,
    fun hstd ↦ ⟨fun _ hQ _ hx ↦ mem_cassiniSet_iff_quadrant_eq hstd hQ hx,
      fun _ hx ↦ mem_cassiniSet_iff_centralRect_eq hstd hr.le hx,
      fun _ hS _ hx ↦ mem_cassiniSet_iff_halfStrip_eq hstd hS hx⟩⟩

/-! ### Boundary $r = 0$ counterexamples and non-degenerate witness -/

/-- At $r = 0$ with $p = (1, 1)$ and $q = (-1, -1)$, $0 \le r < r^* = 2$ holds, yet
$K(p, q; 0) = \{p, q\}$ is not the union of two Jordan curves. -/
theorem not_exists_two_isJordanCurve_cassiniSet_zero :
    0 ≤ (0 : ℝ) ∧ (0 : ℝ) < criticalRadius (pt 1 1) (pt (-1) (-1)) ∧
      ¬ ∃ C₁ C₂ : Set TaxicabPlane,
        TauCeti.IsJordanCurve C₁ ∧ TauCeti.IsJordanCurve C₂ ∧
          cassiniSet (pt 1 1) (pt (-1) (-1)) 0 = C₁ ∪ C₂ := by
  have hne : pt 1 1 ≠ pt (-1) (-1) := fun h ↦ by
    have hf := congr_arg WithLp.fst h; simp only [pt_fst] at hf; norm_num at hf
  refine ⟨le_rfl, criticalRadius_pos_iff.mpr hne, ?_⟩
  rintro ⟨C₁, C₂, hC₁, _, hunion⟩
  rw [cassiniSet_zero_eq_pair] at hunion
  have hsub : C₁ ⊆ {pt 1 1, pt (-1) (-1)} := hunion ▸ Set.subset_union_left
  have hnot_sub := hC₁.not_subsingleton
  have hp_mem : pt 1 1 ∈ C₁ ∧ pt (-1) (-1) ∈ C₁ := by
    by_contra hnot_both
    apply hnot_sub
    intro x hx y hy
    rcases hsub hx with rfl | rfl <;> rcases hsub hy with rfl | rfl
    · rfl
    · exact (hnot_both ⟨hx, hy⟩).elim
    · exact (hnot_both ⟨hy, hx⟩).elim
    · rfl
  have hC₁_eq : C₁ = {pt 1 1, pt (-1) (-1)} :=
    Set.Subset.antisymm hsub (by rintro x (rfl | rfl); exacts [hp_mem.1, hp_mem.2])
  have hprec := hC₁.isConnected.isPreconnected
  let U : Set TaxicabPlane := {pt (-1) (-1)}ᶜ
  let V : Set TaxicabPlane := {pt 1 1}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hV : IsOpen V := isOpen_compl_singleton
  have hcov : C₁ ⊆ U ∪ V := by
    rw [hC₁_eq]; rintro x (rfl | rfl)
    · exact Or.inl hne
    · exact Or.inr hne.symm
  obtain ⟨z, hzC₁, hzU, hzV⟩ := hprec U V hU hV hcov
    ⟨pt 1 1, hp_mem.1, hne⟩ ⟨pt (-1) (-1), hp_mem.2, hne.symm⟩
  rcases hsub hzC₁ with rfl | rfl
  · exact hzV rfl
  · exact hzU rfl

/-- At $r = 0$ with coinciding foci $p = q$, $0 \le r = r^* = 0$ and $p, q$ share both coordinate
lines, yet $K(p, p; 0) = \{p\}$ is not homeomorphic to `twoSquaresSharingVertex`. -/
theorem not_homeomorph_twoSquaresSharingVertex_cassiniSet_zero_self (p : TaxicabPlane) :
    0 ≤ (0 : ℝ) ∧ (0 : ℝ) = criticalRadius p p ∧ (p.fst = p.fst ∨ p.snd = p.snd) ∧
      IsEmpty (cassiniSet p p 0 ≃ₜ twoSquaresSharingVertex) := by
  refine ⟨le_rfl, (criticalRadius_eq_zero_iff.mpr rfl).symm, Or.inl rfl, ⟨fun e ↦ ?_⟩⟩
  have h0_mem : (0 : TaxicabPlane) ∈ twoSquaresSharingVertex := by
    rw [twoSquaresSharingVertex_def]; left; rw [frontier_boxIcc]
    simp [WithLp.zero_fst, WithLp.zero_snd]
  have h1_mem : pt 1 0 ∈ twoSquaresSharingVertex := by
    rw [twoSquaresSharingVertex_def]; left; rw [frontier_boxIcc]
    simp
  have hK : cassiniSet p p 0 = {p} := by rw [cassiniSet_zero_eq_pair, Set.pair_eq_singleton]
  have ha : (e.symm ⟨0, h0_mem⟩).1 = p :=
    Set.mem_singleton_iff.mp (hK ▸ (e.symm ⟨0, h0_mem⟩).2)
  have hb : (e.symm ⟨pt 1 0, h1_mem⟩).1 = p :=
    Set.mem_singleton_iff.mp (hK ▸ (e.symm ⟨pt 1 0, h1_mem⟩).2)
  have heq : (⟨0, h0_mem⟩ : twoSquaresSharingVertex) = ⟨pt 1 0, h1_mem⟩ :=
    e.symm.injective (Subtype.ext (ha.trans hb.symm))
  have hf := congr_arg (fun z : twoSquaresSharingVertex ↦ z.1.fst) heq
  simp only [WithLp.zero_fst, pt_fst] at hf
  norm_num at hf

/-- Concrete general-position witness at $p = (8, 3)$ and $q = (-8, -3)$, verifying standard
position, distinctness of both focal coordinates, $r^* = 11$, decomposition into two disjoint
Jordan curves at $r = 8$, homeomorphism to `twoSquaresSharingEdge` at $r = 11$, and a single
Jordan curve at $r = 16$. -/
theorem figure5_intended_domain_witness :
    InStandardPosition (taxicabMidpoint (pt 8 3) (pt (-8) (-3))) (pt 8 3) ∧
      (pt 8 3).fst ≠ (pt (-8) (-3)).fst ∧
      (pt 8 3).snd ≠ (pt (-8) (-3)).snd ∧
      criticalRadius (pt 8 3) (pt (-8) (-3)) = 11 ∧
      (∃ C₁ C₂ : Set TaxicabPlane,
        Disjoint C₁ C₂ ∧ TauCeti.IsJordanCurve C₁ ∧ TauCeti.IsJordanCurve C₂ ∧
          cassiniSet (pt 8 3) (pt (-8) (-3)) 8 = C₁ ∪ C₂) ∧
      Nonempty (cassiniSet (pt 8 3) (pt (-8) (-3)) 11 ≃ₜ twoSquaresSharingEdge) ∧
      TauCeti.IsJordanCurve (cassiniSet (pt 8 3) (pt (-8) (-3)) 16) := by
  have hmid : taxicabMidpoint (pt 8 3) (pt (-8) (-3)) = 0 := by
    ext <;> simp
  have hstd : InStandardPosition (taxicabMidpoint (pt 8 3) (pt (-8) (-3))) (pt 8 3) := by
    rw [inStandardPosition_iff, hmid]; simp; norm_num
  have h1 : (pt 8 3).fst ≠ (pt (-8) (-3)).fst := by simp; norm_num
  have h2 : (pt 8 3).snd ≠ (pt (-8) (-3)).snd := by simp; norm_num
  have hcrit : criticalRadius (pt 8 3) (pt (-8) (-3)) = 11 := by
    rw [criticalRadius_of_stdPos hstd]; simp; norm_num
  refine ⟨hstd, h1, h2, hcrit, ?_, ?_, ?_⟩
  · exact exists_disjoint_isJordanCurve_union_of_lt (by norm_num) (by rw [hcrit]; norm_num)
  · exact homeomorph_twoSquaresSharingEdge_of_eq hcrit.symm h1 h2
  · exact isJordanCurve_cassiniSet_of_gt (by rw [hcrit]; norm_num)

end Papers.arxiv_2403_05734
