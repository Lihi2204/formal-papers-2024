module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15772.Union

/-!
# Real-Line Interval and Infinite-Union Examples

This module formalizes the real-line bounded interval, separated interval-union, punctured-line
subspace, and countable interval-union examples from Section 3 of Badra and Singh, *Center and
radius of a subset of metric space* (`arXiv:2406.15772v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.subsetCenter_Icc_real`,
  `Papers.arxiv_2406_15772.subsetRadius_Icc_real`,
  `Papers.arxiv_2406_15772.subsetCenter_Ioo_real`,
  `Papers.arxiv_2406_15772.subsetRadius_Ioo_real`,
  `Papers.arxiv_2406_15772.subsetCenter_Ico_real`,
  `Papers.arxiv_2406_15772.subsetRadius_Ico_real`: centers and radii of bounded intervals in
  `ℝ`.
- `Papers.arxiv_2406_15772.example_2_3_real`: centers and radii of `[0, 1]`,
  `[0, 1] ∪ [2, 3]`, and `[0, 1] ∪ [5, 10]` in `ℝ`.
- `Papers.arxiv_2406_15772.example_3_6_punctured_line`,
  `Papers.arxiv_2406_15772.example_3_6_quasiradius`: empty center and quasi-center, infinite
  radius and quasi-radius, and unit semi-radius and semi-quasi-radius of `[0, 2] \ {1}` in the
  punctured real line `ℝ \ {1}`.
- `Papers.arxiv_2406_15772.example_3_7_real`,
  `Papers.arxiv_2406_15772.example_3_7_quasiradius`: empty center and quasi-center, infinite
  radius and quasi-radius, and semi-radius and semi-quasi-radius `1 / 2` of
  `⋃_{n ≥ 1} [n + 1 / n, n + 1]` in `ℝ`.

## Source correspondence

- `arXiv:2406.15772v1`, Section 3 and Section 6
  (line 849).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Bounded Real Intervals -/

section IntervalExamples

private lemma infEDist_pair {X : Type*} [PseudoEMetricSpace X] (x a b : X) :
    infEDist x {a, b} = min (edist x a) (edist x b) := by
  rw [Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton]

private lemma real_interval_center_radius {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hsub_lo : Ioo a b ⊆ S) (hsub_hi : S ⊆ Icc a b) (hfr : frontier S = {a, b}) :
    subsetCenter S = {(a + b) / 2} ∧ subsetRadius S = ENNReal.ofReal ((b - a) / 2) := by
  have hmid_mem : (a + b) / 2 ∈ S := hsub_lo ⟨by linarith, by linarith⟩
  have hmid_dist : infEDist ((a + b) / 2) (frontier S) = ENNReal.ofReal ((b - a) / 2) := by
    rw [hfr, infEDist_pair, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have h1 : |(a + b) / 2 - a| = (b - a) / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |(a + b) / 2 - b| = (b - a) / 2 := by rw [abs_of_nonpos (by linarith)]; linarith
    rw [h1, h2, min_self]
  have hub : ∀ x ∈ S, infEDist x (frontier S) ≤ ENNReal.ofReal ((b - a) / 2) := by
    intro x hx
    have hx' := hsub_hi hx
    rw [hfr, infEDist_pair, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    rw [abs_of_nonneg (by linarith [hx'.1]), abs_of_nonpos (by linarith [hx'.2])]
    by_cases hle : x ≤ (a + b) / 2
    · exact (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hlt : ∀ x ∈ S, x ≠ (a + b) / 2 →
      infEDist x (frontier S) < ENNReal.ofReal ((b - a) / 2) := by
    intro x hx hne
    have hx' := hsub_hi hx
    rw [hfr, infEDist_pair, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    rw [abs_of_nonneg (by linarith [hx'.1]), abs_of_nonpos (by linarith [hx'.2])]
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (min_le_left _ _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        (by linarith))
    · exact (min_le_right _ _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        (by linarith))
  have hcent : subsetCenter S = {(a + b) / 2} := by
    ext x
    rw [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      exact (hlt x hx.1 hne).not_ge (hmid_dist ▸ hx.2 ((a + b) / 2) hmid_mem)
    · rintro rfl
      exact ⟨hmid_mem, fun y hy ↦ (hub y hy).trans_eq hmid_dist.symm⟩
  have hrad : subsetRadius S = ENNReal.ofReal ((b - a) / 2) := by
    have hm : (a + b) / 2 ∈ subsetCenter S := by rw [hcent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hmid_dist]
  exact ⟨hcent, hrad⟩

/-- In `ℝ`, for `a < b`, the center of `Icc a b` is `{(a + b) / 2}`. -/
theorem subsetCenter_Icc_real {a b : ℝ} (hab : a < b) :
    subsetCenter (Icc a b) = {(a + b) / 2} := by
  exact (real_interval_center_radius hab Ioo_subset_Icc_self Subset.rfl (frontier_Icc hab.le)).1

/-- In `ℝ`, for `a < b`, the radius of `Icc a b` is `ENNReal.ofReal ((b - a) / 2)`. -/
theorem subsetRadius_Icc_real {a b : ℝ} (hab : a < b) :
    subsetRadius (Icc a b) = ENNReal.ofReal ((b - a) / 2) := by
  exact (real_interval_center_radius hab Ioo_subset_Icc_self Subset.rfl (frontier_Icc hab.le)).2

/-- In `ℝ`, for `a < b`, the center of `Ioo a b` is `{(a + b) / 2}`. -/
theorem subsetCenter_Ioo_real {a b : ℝ} (hab : a < b) :
    subsetCenter (Ioo a b) = {(a + b) / 2} := by
  exact (real_interval_center_radius hab Subset.rfl Ioo_subset_Icc_self (frontier_Ioo hab)).1

/-- In `ℝ`, for `a < b`, the radius of `Ioo a b` is `ENNReal.ofReal ((b - a) / 2)`. -/
theorem subsetRadius_Ioo_real {a b : ℝ} (hab : a < b) :
    subsetRadius (Ioo a b) = ENNReal.ofReal ((b - a) / 2) := by
  exact (real_interval_center_radius hab Subset.rfl Ioo_subset_Icc_self (frontier_Ioo hab)).2

/-- In `ℝ`, for `a < b`, the center of `Ico a b` is `{(a + b) / 2}`. -/
theorem subsetCenter_Ico_real {a b : ℝ} (hab : a < b) :
    subsetCenter (Ico a b) = {(a + b) / 2} := by
  exact (real_interval_center_radius hab Ioo_subset_Ico_self Ico_subset_Icc_self
    (frontier_Ico hab)).1

/-- In `ℝ`, for `a < b`, the radius of `Ico a b` is `ENNReal.ofReal ((b - a) / 2)`. -/
theorem subsetRadius_Ico_real {a b : ℝ} (hab : a < b) :
    subsetRadius (Ico a b) = ENNReal.ofReal ((b - a) / 2) := by
  exact (real_interval_center_radius hab Ioo_subset_Ico_self Ico_subset_Icc_self
    (frontier_Ico hab)).2

/-- In `ℝ`, `Icc 0 1` has center `{0.5}` and radius `ENNReal.ofReal 0.5`, `Icc 0 1 ∪ Icc 2 3` has
center `{0.5, 2.5}` and radius `ENNReal.ofReal 0.5`, and `Icc 0 1 ∪ Icc 5 10` has center `{7.5}`
and radius `ENNReal.ofReal 2.5`. -/
theorem example_2_3_real :
    subsetCenter (Icc (0 : ℝ) 1) = {0.5} ∧
      subsetRadius (Icc (0 : ℝ) 1) = ENNReal.ofReal 0.5 ∧
      subsetCenter (Icc (0 : ℝ) 1 ∪ Icc 2 3) = {0.5, 2.5} ∧
      subsetRadius (Icc (0 : ℝ) 1 ∪ Icc 2 3) = ENNReal.ofReal 0.5 ∧
      subsetCenter (Icc (0 : ℝ) 1 ∪ Icc 5 10) = {7.5} ∧
      subsetRadius (Icc (0 : ℝ) 1 ∪ Icc 5 10) = ENNReal.ofReal 2.5 := by
  have hsep1 : Disjoint (closure (Icc (0 : ℝ) 1)) (Icc 2 3) ∧
      Disjoint (Icc (0 : ℝ) 1) (closure (Icc 2 3)) := by
    rw [isClosed_Icc.closure_eq, isClosed_Icc.closure_eq]
    constructor <;> rw [disjoint_left] <;> intro x hx1 hx2 <;> linarith [hx1.2, hx2.1]
  have hsep2 : Disjoint (closure (Icc (0 : ℝ) 1)) (Icc 5 10) ∧
      Disjoint (Icc (0 : ℝ) 1) (closure (Icc 5 10)) := by
    rw [isClosed_Icc.closure_eq, isClosed_Icc.closure_eq]
    constructor <;> rw [disjoint_left] <;> intro x hx1 hx2 <;> linarith [hx1.2, hx2.1]
  have hr01 : subsetRadius (Icc (0 : ℝ) 1) = ENNReal.ofReal 0.5 := by
    rw [subsetRadius_Icc_real (zero_lt_one' ℝ)]; norm_num
  have hr23 : subsetRadius (Icc (2 : ℝ) 3) = ENNReal.ofReal 0.5 := by
    rw [subsetRadius_Icc_real (by norm_num : (2 : ℝ) < 3)]; norm_num
  have hr510 : subsetRadius (Icc (5 : ℝ) 10) = ENNReal.ofReal 2.5 := by
    rw [subsetRadius_Icc_real (by norm_num : (5 : ℝ) < 10)]; norm_num
  have hc01 : subsetCenter (Icc (0 : ℝ) 1) = {0.5} := by
    rw [subsetCenter_Icc_real (zero_lt_one' ℝ)]; norm_num
  have hc23 : subsetCenter (Icc (2 : ℝ) 3) = {2.5} := by
    rw [subsetCenter_Icc_real (by norm_num : (2 : ℝ) < 3)]; norm_num
  have hc510 : subsetCenter (Icc (5 : ℝ) 10) = {7.5} := by
    rw [subsetCenter_Icc_real (by norm_num : (5 : ℝ) < 10)]; norm_num
  have ht01_23 : centerTrim (Icc (0 : ℝ) 1) (Icc 2 3) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_centerTrim_iff, hc01, mem_singleton_iff] at ha
    rcases ha with ⟨rfl, hlt⟩
    rw [hr01, frontier_Icc (by norm_num : (2 : ℝ) ≤ 3), infEDist_pair] at hlt
    have hge : ENNReal.ofReal 0.5 ≤ min (edist (0.5 : ℝ) 2) (edist (0.5 : ℝ) 3) := by
      simp only [edist_dist, Real.dist_eq, le_min_iff]
      constructor <;> apply ENNReal.ofReal_le_ofReal <;> norm_num
    exact hlt.not_ge hge
  have ht23_01 : centerTrim (Icc (2 : ℝ) 3) (Icc 0 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_centerTrim_iff, hc23, mem_singleton_iff] at ha
    rcases ha with ⟨rfl, hlt⟩
    rw [hr23, frontier_Icc zero_le_one, infEDist_pair] at hlt
    have hge : ENNReal.ofReal 0.5 ≤ min (edist (2.5 : ℝ) 0) (edist (2.5 : ℝ) 1) := by
      simp only [edist_dist, Real.dist_eq, le_min_iff]
      constructor <;> apply ENNReal.ofReal_le_ofReal <;> norm_num
    exact hlt.not_ge hge
  have ht510_01 : centerTrim (Icc (5 : ℝ) 10) (Icc 0 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_centerTrim_iff, hc510, mem_singleton_iff] at ha
    rcases ha with ⟨rfl, hlt⟩
    rw [hr510, frontier_Icc zero_le_one, infEDist_pair] at hlt
    have hge : ENNReal.ofReal 2.5 ≤ min (edist (7.5 : ℝ) 0) (edist (7.5 : ℝ) 1) := by
      simp only [edist_dist, Real.dist_eq, le_min_iff]
      constructor <;> apply ENNReal.ofReal_le_ofReal <;> norm_num
    exact hlt.not_ge hge
  have heq1 := subsetCenter_union_of_subsetRadius_eq hsep1 (hr01.trans hr23.symm)
    ⟨0.5, Or.inl (by simp [hc01, ht01_23])⟩
  have hrad1 := subsetRadius_union_of_subsetRadius_eq hsep1 (hr01.trans hr23.symm)
    ⟨0.5, Or.inl (by simp [hc01, ht01_23])⟩
  have hsep2' : Disjoint (closure (Icc (5 : ℝ) 10)) (Icc 0 1) ∧
      Disjoint (Icc (5 : ℝ) 10) (closure (Icc 0 1)) := ⟨hsep2.2.symm, hsep2.1.symm⟩
  have hgt2 : subsetRadius (Icc (0 : ℝ) 1) < subsetRadius (Icc (5 : ℝ) 10) := by
    rw [hr01, hr510]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have heq2 := subsetCenter_union_of_subsetRadius_gt hsep2' hgt2
    ⟨7.5, by simp [hc510, ht510_01]⟩
  have hrad2 := subsetRadius_union_of_subsetRadius_gt hsep2' hgt2
    ⟨7.5, by simp [hc510, ht510_01]⟩
  rw [ht01_23, ht23_01, sdiff_empty, sdiff_empty, hc01, hc23, singleton_union] at heq1
  rw [hr01] at hrad1
  rw [ht510_01, sdiff_empty, hc510] at heq2
  rw [hr510] at hrad2
  rw [union_comm (Icc (0 : ℝ) 1) (Icc 5 10)]
  exact ⟨hc01, hr01, heq1, hrad1, heq2, hrad2⟩

end IntervalExamples

/-! ### Punctured Line and Infinite Interval Union -/

section RealLineInfiniteExamples

/-- In the metric subspace `X = {x : ℝ // x ≠ 1}`, the subset `A = {x : X | x.1 ∈ Icc 0 2}` has
empty center, `subsetRadius A = ⊤`, and `subsetSemiRadius A = ENNReal.ofReal 1`. -/
theorem example_3_6_punctured_line :
    let X := {x : ℝ // x ≠ 1}
    let A : Set X := {x | x.1 ∈ Icc 0 2}
    subsetCenter A = ∅ ∧ subsetRadius A = ⊤ ∧
      subsetSemiRadius A = ENNReal.ofReal 1 := by
  intro X A
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have h21 : (2 : ℝ) ≠ 1 := by norm_num
  let x0 : X := ⟨0, h01⟩
  let x2 : X := ⟨2, h21⟩
  have hfr_sub : frontier A ⊆ {x0, x2} := by
    intro x ⟨hx_cl, hx_nint⟩
    have hx_sub : x.1 ∈ Icc 0 2 := by
      have hcl_sub : closure A ⊆ {y : X | y.1 ∈ Icc 0 2} :=
        (isClosed_Icc.preimage continuous_subtype_val).closure_subset_iff.mpr subset_rfl
      exact hcl_sub hx_cl
    by_cases h0 : x.1 = 0
    · exact Or.inl (Subtype.ext h0)
    · by_cases h2 : x.1 = 2
      · exact Or.inr (Subtype.ext h2)
      · exfalso
        apply hx_nint
        refine mem_interior.mpr ⟨Subtype.val ⁻¹' Ioo 0 2, fun y hy ↦ Ioo_subset_Icc_self hy,
          isOpen_Ioo.preimage continuous_subtype_val,
          ⟨lt_of_le_of_ne hx_sub.1 (Ne.symm h0), lt_of_le_of_ne hx_sub.2 h2⟩⟩
  have hsub_fr : {x0, x2} ⊆ frontier A := by
    rintro x (rfl | rfl)
    · refine ⟨subset_closure (by norm_num : (0 : ℝ) ∈ Icc 0 2), fun hint ↦ ?_⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hint
      let eps := min (r / 2) (1 / 2)
      have heps_pos : 0 < eps := by positivity
      have hy1 : -eps ≠ (1 : ℝ) := by linarith
      let y : X := ⟨-eps, hy1⟩
      have hyd : dist y x0 < r := by
        change |(-eps) - 0| < r
        rw [sub_zero, abs_neg, abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hyA : y ∈ A := interior_subset (hr_sub hyd)
      have hy0 : 0 ≤ -eps := hyA.1
      linarith
    · refine ⟨subset_closure (by norm_num : (2 : ℝ) ∈ Icc 0 2), fun hint ↦ ?_⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x2 hint
      let eps := min (r / 2) (1 / 2)
      have heps_pos : 0 < eps := by positivity
      have hy1 : 2 + eps ≠ (1 : ℝ) := by linarith
      let y : X := ⟨2 + eps, hy1⟩
      have hyd : dist y x2 < r := by
        change |(2 + eps) - 2| < r
        rw [add_sub_cancel_left, abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hyA : y ∈ A := interior_subset (hr_sub hyd)
      have hy2 : 2 + eps ≤ 2 := hyA.2
      linarith
  have hfr_eq : frontier A = {x0, x2} := subset_antisymm hfr_sub hsub_fr
  have hdist_eq : ∀ x ∈ A, infEDist x (frontier A) = ENNReal.ofReal (min x.1 (2 - x.1)) := by
    intro x hx
    rw [hfr_eq, infEDist_pair, ENNReal.ofReal_min]
    have hx0 : edist x x0 = ENNReal.ofReal x.1 := by
      rw [edist_dist]
      change ENNReal.ofReal (dist x.1 0) = ENNReal.ofReal x.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    have hx2 : edist x x2 = ENNReal.ofReal (2 - x.1) := by
      rw [edist_dist]
      change ENNReal.ofReal (dist x.1 2) = ENNReal.ofReal (2 - x.1)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    rw [hx0, hx2]
  have hsrad_le : subsetSemiRadius A ≤ ENNReal.ofReal 1 := by
    rw [subsetSemiRadius_le_iff]
    intro x hx
    rw [hdist_eq x hx]
    rcases lt_or_gt_of_ne x.2 with hx_lt | hx_gt
    · exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans hx_lt.le)
    · exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith))
  have hsrad_ge : ENNReal.ofReal 1 ≤ subsetSemiRadius A := by
    refine le_of_forall_lt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht1⟩
    have ht_lt : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp ht1
    let yval : ℝ := max (1 / 2) ((t + 1) / 2)
    have hy_lt1 : yval < 1 := max_lt (by norm_num) (by linarith)
    have hyA : (⟨yval, hy_lt1.ne⟩ : X) ∈ A := ⟨by positivity, by linarith⟩
    have hy_ge : t ≤ min yval (2 - yval) :=
      le_min (le_trans (by linarith) (le_max_right _ _)) (by linarith [hy_lt1])
    refine hrt.trans_le ((ENNReal.ofReal_le_ofReal hy_ge).trans ?_)
    rw [← hdist_eq ⟨yval, hy_lt1.ne⟩ hyA]
    exact infEDist_le_subsetSemiRadius hyA
  have hcent_emp : subsetCenter A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_subsetCenter_iff] at hx
    have hx_ne : x.1 ≠ 1 := x.2
    let c : ℝ := min x.1 (2 - x.1)
    have hlt_one : c < 1 := by
      rcases lt_or_gt_of_ne hx_ne with h1 | h2
      · exact min_lt_of_left_lt h1
      · exact min_lt_of_right_lt (by linarith)
    have hc_pos : 0 ≤ c := le_min hx.1.1 (sub_nonneg.mpr hx.1.2)
    let yval : ℝ := (c + 1) / 2
    have hy_lt1 : yval < 1 := by dsimp [yval]; linarith
    have hyA : (⟨yval, hy_lt1.ne⟩ : X) ∈ A := ⟨by dsimp [yval]; linarith, by linarith⟩
    have hc_lt_y : c < min yval (2 - yval) := by
      apply lt_min <;> (dsimp [yval]; linarith)
    have hmax := hx.2 ⟨yval, hy_lt1.ne⟩ hyA
    rw [hdist_eq x hx.1, hdist_eq ⟨yval, hy_lt1.ne⟩ hyA] at hmax
    have hlt_e : ENNReal.ofReal c < ENNReal.ofReal (min yval (2 - yval)) :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc_pos hc_lt_y)).mpr hc_lt_y
    exact hlt_e.not_ge hmax
  exact ⟨hcent_emp, subsetRadius_eq_top_of_center_empty hcent_emp,
    le_antisymm hsrad_le hsrad_ge⟩

/-- In `ℝ`, `A = {x | ∃ n : ℕ, 1 ≤ n ∧ x ∈ Icc ((n : ℝ) + 1 / n) (n + 1)}` satisfies
`subsetCenter A = ∅`, `subsetRadius A = ⊤`, and `subsetSemiRadius A = ENNReal.ofReal (1 / 2)`. -/
theorem example_3_7_real :
    let A : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x ∈ Icc ((n : ℝ) + 1 / n) (n + 1)}
    subsetCenter A = ∅ ∧ subsetRadius A = ⊤ ∧
      subsetSemiRadius A = ENNReal.ofReal (1 / 2) := by
  intro A
  have hcl : IsClosed A := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases hx2 : x < 2
    · refine ⟨2 - x, sub_pos.mpr hx2, fun y hy hmem ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rcases hmem with ⟨k, hk1, hy1, _⟩
      have h2k : (2 : ℝ) ≤ k + 1 / k := by
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · norm_num
        · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          have : (0 : ℝ) < 1 / k := by positivity
          linarith
      linarith [neg_le_abs (y - x), le_abs_self (y - x)]
    · push Not at hx2
      let m := Nat.floor x
      have hm2 : 2 ≤ m := Nat.le_floor hx2
      have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hlt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      have hx_ne_m : x ≠ m := by
        intro hxm
        have hm1 : 1 ≤ m - 1 := by omega
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        refine hx ⟨m - 1, hm1, ?_, by rw [hcast]; linarith [hxm]⟩
        rw [hcast]
        have hm_pos : (0 : ℝ) < m - 1 := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
        have hinv1 : 1 / ((m : ℝ) - 1) ≤ 1 := by
          rw [div_le_one hm_pos]
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
        linarith [hxm]
      have hgt_m : (m : ℝ) < x := lt_of_le_of_ne hm_le (Ne.symm hx_ne_m)
      have hx_lt_inv : x < (m : ℝ) + 1 / m := by
        by_contra hge
        push Not at hge
        exact hx ⟨m, by omega, hge, hlt_m1.le⟩
      refine ⟨min (x - m) (m + 1 / m - x), by positivity, fun y hy hmem ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hym : (m : ℝ) < y := by linarith [neg_le_abs (y - x), hy.trans_le (min_le_left _ _)]
      have hy_lt : y < (m : ℝ) + 1 / m := by
        linarith [le_abs_self (y - x), hy.trans_le (min_le_right _ _)]
      rcases hmem with ⟨k, hk1, hyk1, hyk2⟩
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1 : 1 / (m : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
      have hy_lt1 : y < (m : ℝ) + 1 := by linarith
      by_cases hkm : k < m
      · have hk_le : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
        linarith
      · have hmk : m ≤ k := Nat.le_of_not_lt hkm
        rcases eq_or_lt_of_le hmk with rfl | hmk_lt
        · linarith
        · have hk_ge : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk_lt
          have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
          linarith
  have hfr_eq : frontier A = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      (x = (n : ℝ) + 1 / n ∨ x = n + 1)} := by
    ext x
    constructor
    · intro ⟨hx_cl, hx_nint⟩
      have hxA : x ∈ A := hcl.closure_subset_iff.mpr subset_rfl hx_cl
      rcases hxA with ⟨n, hn1, hxn1, hxn2⟩
      refine ⟨n, hn1, ?_⟩
      by_contra hne
      push Not at hne
      apply hx_nint
      refine mem_interior.mpr ⟨Ioo ((n : ℝ) + 1 / n) (n + 1),
        fun y hy ↦ ⟨n, hn1, Ioo_subset_Icc_self hy⟩,
        isOpen_Ioo, lt_of_le_of_ne hxn1 (Ne.symm hne.1), lt_of_le_of_ne hxn2 hne.2⟩
    · rintro ⟨n, hn1, rfl | rfl⟩
      · have hn_pos : (0 : ℝ) < n := by positivity
        have hinv_le : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast hn1
        refine ⟨subset_closure ⟨n, hn1, le_rfl, by linarith⟩, fun hint ↦ ?_⟩
        obtain ⟨r, hr_pos, hr_sub⟩ :=
          Metric.isOpen_iff.mp isOpen_interior ((n : ℝ) + 1 / n) hint
        rcases eq_or_lt_of_le hn1 with rfl | hn2
        · let d := min (r / 2) (1 / 2)
          have hd_pos : 0 < d := by positivity
          have hy_mem : ((1 : ℕ) : ℝ) + 1 / (1 : ℕ) - d ∈
              Metric.ball (((1 : ℕ) : ℝ) + 1 / (1 : ℕ)) r := by
            rw [Metric.mem_ball, Real.dist_eq,
              show ((1 : ℕ) : ℝ) + 1 / (1 : ℕ) - d - (((1 : ℕ) : ℝ) + 1 / (1 : ℕ)) = -d by ring,
              abs_neg, abs_of_pos hd_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          obtain ⟨k, hk1, hy1, hy2⟩ := interior_subset (hr_sub hy_mem)
          have h12 : ((1 : ℕ) : ℝ) + 1 / ((1 : ℕ) : ℝ) = 2 := by norm_num
          rw [h12] at hy1 hy2
          have hd_le : d ≤ 1 / 2 := min_le_right _ _
          have hk_ge2 : 2 ≤ k := by
            by_contra hklt
            have hk_eq1 : k = 1 := by omega
            subst hk_eq1
            norm_num at hy2
            linarith
          have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
          have hk_inv : (0 : ℝ) < 1 / (k : ℝ) := by positivity
          linarith
        · let d := min (r / 2) (1 / (2 * (n : ℝ)))
          have hd_pos : 0 < d := by positivity
          have hy_mem : (n : ℝ) + 1 / n - d ∈ Metric.ball ((n : ℝ) + 1 / n) r := by
            rw [Metric.mem_ball, Real.dist_eq,
              show (n : ℝ) + 1 / n - d - (n + 1 / n) = -d by ring,
              abs_neg, abs_of_pos hd_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          obtain ⟨k, hk1, hy1, hy2⟩ := interior_subset (hr_sub hy_mem)
          have hd_le : d ≤ 1 / (2 * (n : ℝ)) := min_le_right _ _
          have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
          have h2n : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by ring
          by_cases hkn : k < n
          · have hk_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
            linarith
          · have hnk : n ≤ k := Nat.le_of_not_lt hkn
            rcases eq_or_lt_of_le hnk with rfl | hnk_lt
            · linarith
            · have hk_ge : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk_lt
              have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              have hinv_n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2'
              linarith
      · have hn_pos : (0 : ℝ) < n := by positivity
        have hinv_le : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast hn1
        refine ⟨subset_closure ⟨n, hn1, by linarith, le_rfl⟩, fun hint ↦ ?_⟩
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior ((n : ℝ) + 1) hint
        let d := min (r / 2) (1 / (2 * ((n : ℝ) + 1)))
        have hd_pos : 0 < d := by positivity
        have hy_mem : (n : ℝ) + 1 + d ∈ Metric.ball ((n : ℝ) + 1) r := by
          rw [Metric.mem_ball, Real.dist_eq, show (n : ℝ) + 1 + d - (n + 1) = d by ring,
            abs_of_pos hd_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        obtain ⟨k, hk1, hy1, hy2⟩ := interior_subset (hr_sub hy_mem)
        have hd_le : d ≤ 1 / (2 * ((n : ℝ) + 1)) := min_le_right _ _
        have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        have h2n1 : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
        by_cases hkn : k ≤ n
        · have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hkn
          linarith
        · have hnk : n + 1 ≤ k := by omega
          rcases eq_or_lt_of_le hnk with rfl | hnk_lt
          · push_cast at hy1; linarith
          · have hk_ge : (n : ℝ) + 2 ≤ k := by exact_mod_cast hnk_lt
            have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 4 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
  have hdist_lt : ∀ x ∈ A, infEDist x (frontier A) < ENNReal.ofReal (1 / 2) := by
    rintro x ⟨n, hn1, hx1, hx2⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
    have hfr1 : (n : ℝ) + 1 / n ∈ frontier A := hfr_eq ▸ ⟨n, hn1, Or.inl rfl⟩
    have hfr2 : (n : ℝ) + 1 ∈ frontier A := hfr_eq ▸ ⟨n, hn1, Or.inr rfl⟩
    have hle1 : infEDist x (frontier A) ≤ ENNReal.ofReal (x - (n + 1 / n)) := by
      refine (infEDist_le_edist_of_mem hfr1).trans_eq ?_
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1)]
    have hle2 : infEDist x (frontier A) ≤ ENNReal.ofReal (n + 1 - x) := by
      refine (infEDist_le_edist_of_mem hfr2).trans_eq ?_
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx2), neg_sub]
    have hmin_lt : min (x - (n + 1 / (n : ℝ))) (n + 1 - x) < 1 / 2 := by
      rcases le_total (x - (n + 1 / (n : ℝ))) (n + 1 - x) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    refine (le_min hle1 hle2).trans_lt ?_
    rw [← ENNReal.ofReal_min]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hmin_lt
  have hsrad_le : subsetSemiRadius A ≤ ENNReal.ofReal (1 / 2) :=
    subsetSemiRadius_le_iff.mpr fun x hx ↦ (hdist_lt x hx).le
  have hsrad_ge : ENNReal.ofReal (1 / 2) ≤ subsetSemiRadius A := by
    refine le_of_forall_lt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht1⟩
    have ht_lt : t < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp ht1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - 2 * t))
    let m := max n 2
    have hm2 : 2 ≤ m := le_max_right n 2
    have hm_gt : 1 / (1 - 2 * t) < (m : ℝ) := hn.trans_le (Nat.cast_le.mpr (le_max_left n 2))
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm_inv_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have hinv_lt : 1 / (m : ℝ) < 1 - 2 * t := by
      rw [one_div] at hm_gt ⊢
      exact (inv_lt_comm₀ hm_pos (by linarith)).mpr hm_gt
    have hm_inv_le : 1 / (m : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
    let x : ℝ := m + (1 + 1 / m) / 2
    have hxA : x ∈ A := ⟨m, by omega, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hx_dist : ENNReal.ofReal t ≤ infEDist x (frontier A) := by
      rw [le_infEDist]
      rintro w hw
      rw [hfr_eq] at hw
      obtain ⟨k, hk1, rfl | rfl⟩ := hw
      · rw [edist_dist, Real.dist_eq]
        apply ENNReal.ofReal_le_ofReal
        by_cases hkm : k < m
        · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
          have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hk1
          have : x - (k + 1 / k) ≥ 1 / 2 := by dsimp [x]; linarith
          exact (by linarith : t ≤ 1 / 2).trans (this.trans (le_abs_self _))
        · rcases eq_or_lt_of_le (Nat.le_of_not_lt hkm) with rfl | hmk
          · have hge : t ≤ x - (m + 1 / (m : ℝ)) := by dsimp [x]; linarith
            exact hge.trans (le_abs_self _)
          · rcases eq_or_lt_of_le (show m + 1 ≤ k from hmk) with rfl | hk_m2
            · have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
              have hinv_cmp : 1 / (2 * (m : ℝ)) ≤ 1 / ((m : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by linarith)
              have hhalf : 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) / 2 := by ring
              have hdiff : ((m : ℝ) + 1 + 1 / ((m : ℝ) + 1)) - x ≥ 1 / 2 := by
                dsimp [x]; linarith
              push_cast
              exact (by linarith : t ≤ 1 / 2).trans
                (hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _))
            · have : (m : ℝ) + 2 ≤ k := by exact_mod_cast hk_m2
              have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
              have : (k + 1 / k) - x ≥ 1 / 2 := by dsimp [x]; linarith
              exact (by linarith : t ≤ 1 / 2).trans
                (this.trans (by rw [abs_sub_comm]; exact le_abs_self _))
      · rw [edist_dist, Real.dist_eq]
        apply ENNReal.ofReal_le_ofReal
        by_cases hkm : k < m
        · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
          have : x - (k + 1) ≥ 1 / 2 := by dsimp [x]; linarith
          exact (by linarith : t ≤ 1 / 2).trans (this.trans (le_abs_self _))
        · rcases eq_or_lt_of_le (Nat.le_of_not_lt hkm) with rfl | hmk
          · have hge : t ≤ ((m : ℝ) + 1) - x := by dsimp [x]; linarith
            exact hge.trans (by rw [abs_sub_comm]; exact le_abs_self _)
          · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
            have : (k + 1) - x ≥ 1 / 2 := by dsimp [x]; linarith
            exact (by linarith : t ≤ 1 / 2).trans
              (this.trans (by rw [abs_sub_comm]; exact le_abs_self _))
    exact hrt.trans_le (hx_dist.trans (infEDist_le_subsetSemiRadius hxA))
  have hsrad_eq : subsetSemiRadius A = ENNReal.ofReal (1 / 2) := le_antisymm hsrad_le hsrad_ge
  have hcent_emp : subsetCenter A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_subsetCenter_iff] at hx
    have hlt := hdist_lt x hx.1
    rw [← hsrad_eq] at hlt
    obtain ⟨y, hy, hy_gt⟩ : ∃ y ∈ A,
        infEDist x (frontier A) < infEDist y (frontier A) := by
      by_contra hno
      push Not at hno
      exact (subsetSemiRadius_le_iff.mpr hno).not_gt hlt
    exact hy_gt.not_ge (hx.2 y hy)
  exact ⟨hcent_emp, subsetRadius_eq_top_of_center_empty hcent_emp, hsrad_eq⟩

/-- In the punctured real line `X = {x : ℝ // x ≠ 1}`, the subset `A = {x : X | x.1 ∈ Icc 0 2}`
satisfies `subsetQuasiCenter A = ∅`, `subsetQuasiRadius A = ⊤`,
`subsetSemiQuasiRadius A = ENNReal.ofReal 1`, and `subsetSemiQuasiRadius A < subsetQuasiRadius A`
(Section 6, line 849). -/
theorem example_3_6_quasiradius :
    let X := {x : ℝ // x ≠ 1}
    let A : Set X := {x | x.1 ∈ Icc 0 2}
    subsetQuasiCenter A = ∅ ∧ subsetQuasiRadius A = ⊤ ∧
      subsetSemiQuasiRadius A = ENNReal.ofReal 1 ∧
      subsetSemiQuasiRadius A < subsetQuasiRadius A := by
  intro X A
  obtain ⟨hcent, _, hsrad⟩ := example_3_6_punctured_line
  have hsq_le : subsetSemiQuasiRadius A ≤ ENNReal.ofReal 1 :=
    (subsetSemiQuasiRadius_le_subsetSemiRadius A).trans hsrad.le
  have hsq_ge : ENNReal.ofReal 1 ≤ subsetSemiQuasiRadius A := by
    refine le_of_forall_lt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht1⟩
    have ht_lt : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp ht1
    let yval : ℝ := max (1 / 2) ((t + 1) / 2)
    have hy_lt1 : yval < 1 := max_lt (by norm_num) (by linarith)
    let y : X := ⟨yval, hy_lt1.ne⟩
    have hyA : y ∈ A := ⟨by positivity, by linarith⟩
    have hy_compl : ENNReal.ofReal t ≤ infEDist y Aᶜ := by
      rw [le_infEDist]
      intro z hz
      have hz' : z.1 < 0 ∨ 2 < z.1 := by
        by_contra h
        push Not at h
        exact hz ⟨h.1, h.2⟩
      rw [edist_dist]
      change ENNReal.ofReal t ≤ ENNReal.ofReal |y.1 - z.1|
      apply ENNReal.ofReal_le_ofReal
      have hy_ge1 : t ≤ yval := le_trans (by linarith) (le_max_right _ _)
      rcases hz' with hlt | hgt
      · rw [abs_of_nonneg (by dsimp [y]; linarith [hyA.1])]
        dsimp [y]; linarith
      · rw [abs_of_nonpos (by dsimp [y]; linarith [hyA.2])]
        dsimp [y]; linarith
    exact hrt.trans_le (hy_compl.trans (infEDist_compl_le_subsetSemiQuasiRadius hyA))
  have hsq_eq : subsetSemiQuasiRadius A = ENNReal.ofReal 1 := le_antisymm hsq_le hsq_ge
  have hqc_emp : subsetQuasiCenter A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxA, hxmax⟩ := mem_subsetQuasiCenter_iff.mp hx
    have hx_lt : infEDist x Aᶜ < subsetSemiQuasiRadius A := by
      rw [hsq_eq, ← hsrad]
      exact (Metric.infEDist_compl_le_infEDist_frontier x A).trans_lt
        (infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hcent hxA)
    exact hx_lt.not_ge (subsetSemiQuasiRadius_le_iff.mpr hxmax)
  have hqr_top : subsetQuasiRadius A = ⊤ := subsetQuasiRadius_eq_top_of_center_empty hqc_emp
  exact ⟨hqc_emp, hqr_top, hsq_eq, by rw [hsq_eq, hqr_top]; exact ENNReal.ofReal_lt_top⟩

/-- In `ℝ`, `A = {x | ∃ n : ℕ, 1 ≤ n ∧ x ∈ Icc ((n : ℝ) + 1 / n) (n + 1)}` satisfies
`subsetQuasiCenter A = ∅`, `subsetQuasiRadius A = ⊤`,
`subsetSemiQuasiRadius A = ENNReal.ofReal (1 / 2)`, and
`subsetSemiQuasiRadius A < subsetQuasiRadius A` (Section 6, line 849). -/
theorem example_3_7_quasiradius :
    let A : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x ∈ Icc ((n : ℝ) + 1 / n) (n + 1)}
    subsetQuasiCenter A = ∅ ∧ subsetQuasiRadius A = ⊤ ∧
      subsetSemiQuasiRadius A = ENNReal.ofReal (1 / 2) ∧
      subsetSemiQuasiRadius A < subsetQuasiRadius A := by
  intro A
  obtain ⟨hcent, hrad, hsrad⟩ := example_3_7_real
  have hqc : subsetQuasiCenter A = ∅ := by rwa [subsetQuasiCenter_eq_subsetCenter]
  have hqr : subsetQuasiRadius A = ⊤ := by rwa [subsetQuasiRadius_eq_subsetRadius]
  have hsq : subsetSemiQuasiRadius A = ENNReal.ofReal (1 / 2) := by
    rw [← hsrad, subsetSemiQuasiRadius_def, subsetSemiRadius_def]
    exact iSup_congr fun a ↦ (Metric.infEDist_frontier_eq_infEDist_compl a.2).symm
  exact ⟨hqc, hqr, hsq, by rw [hsq, hqr]; exact ENNReal.ofReal_lt_top⟩

end RealLineInfiniteExamples

end Papers.arxiv_2406_15772
