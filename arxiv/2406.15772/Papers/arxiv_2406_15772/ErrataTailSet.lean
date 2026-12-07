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

public import Papers.arxiv_2406_15772.ErrataTwoLine

/-!
# Tail and Composite Bottom-Line Sets on TwoLineSpace

This module constructs and analyzes the infinite bottom-line tail union
`Papers.arxiv_2406_15772.tailBottomSet` and composite subset
`Papers.arxiv_2406_15772.erratum2A = headBottomSet ∪ tailBottomSet` on
`Papers.arxiv_2406_15772.TwoLineSpace`, proved under standard Lean axioms. These constructions
supply the asymptotic semi-radius lower bound used in `Papers/arxiv_2406_15772/ErrataUnion.lean` for
the separated-union counterexamples to Section 5 of Badra and Singh,
*Center and radius of a subset of metric space* (`arXiv:2406.15772v2`).

## Main declarations

- `Papers.arxiv_2406_15772.tailBottomSet`, `Papers.arxiv_2406_15772.tailBottomSet_def`,
  `Papers.arxiv_2406_15772.mem_tailBottomSet_iff`,
  `Papers.arxiv_2406_15772.tailBottomSet_frontier`,
  `Papers.arxiv_2406_15772.tailBottomSet_props`: the infinite tail union
  `⋃_{n ≥ 2} ([10n, 10n + 2 - 1 / n] × {0})` and its frontier, empty center, infinite radius, and
  semi-radius `1`.
- `Papers.arxiv_2406_15772.headBottomSet`, `Papers.arxiv_2406_15772.headBottomSet_def`,
  `Papers.arxiv_2406_15772.mem_headBottomSet_iff`,
  `Papers.arxiv_2406_15772.erratum2A`, `Papers.arxiv_2406_15772.erratum2A_def`,
  `Papers.arxiv_2406_15772.mem_erratum2A_iff`,
  `Papers.arxiv_2406_15772.sep_headBottom_tailBottom`,
  `Papers.arxiv_2406_15772.erratum2A_props`: the head segment `[-1, 1] × {0}` and composite
  bottom-line subset `erratum2A`.
- `Papers.arxiv_2406_15772.twoLine_horizontal_Icc_far_from_tail`,
  `Papers.arxiv_2406_15772.tailBottomSet_sup_union_ge_one`: asymptotic tail semi-radius lower
  bounds for separated unions on `TwoLineSpace`.

## Source correspondence

- Supporting constructions for the Section 5 separated-union analysis of `arXiv:2406.15772v2`
  (Theorem 5.3, `\label{4.2}`(i)–(ii), and Theorem 5.6(ii), `\label{4.3}`(ii)).

## Formalization Notes

Provides the unattained-supremum bottom-line sets for items 2 and 3 of
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

section TailSetGeometry

/-- Tail union `⋃_{n ≥ 2} ([10n, 10n + 2 - 1 / n] × {0})` inside `TwoLineSpace`. -/
def tailBottomSet : Set TwoLineSpace :=
  {p | p.1 1 = 0 ∧ ∃ n : ℕ, 2 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * n + 2 - 1 / n)}

/-- Definitional unfolding of `tailBottomSet`. -/
theorem tailBottomSet_def :
    tailBottomSet = {p : TwoLineSpace | p.1 1 = 0 ∧
      ∃ n : ℕ, 2 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * n + 2 - 1 / n)} := by
  rfl

/-- Membership criterion for `tailBottomSet`. -/
@[simp, grind =]
theorem mem_tailBottomSet_iff {p : TwoLineSpace} :
    p ∈ tailBottomSet ↔
      p.1 1 = 0 ∧ ∃ n : ℕ, 2 ≤ n ∧ p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * n + 2 - 1 / n) := by
  rfl

private lemma tailBottomSet_isClosed : IsClosed tailBottomSet := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  by_cases hp1 : p.1 1 = 0
  · by_cases hp_neg : p.1 0 < 19
    · refine ⟨min (1 / 4) (20 - p.1 0), lt_min (by norm_num) (by linarith), fun q hqd hq ↦ ?_⟩
      rw [Metric.mem_ball, dist_comm] at hqd
      have hle : q.1 0 - p.1 0 ≤ dist p q := by
        have habs : |p.1 0 - q.1 0| ≤ dist p q := twoLine_coord_le_dist p q
        linarith [neg_le_abs (p.1 0 - q.1 0)]
      have hq20 : q.1 0 < 20 := by linarith [hqd.trans_le (min_le_right _ _)]
      rcases (mem_tailBottomSet_iff.mp hq).2 with ⟨k, hk2, hqk, _⟩
      have hk20 : (20 : ℝ) ≤ 10 * k := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      linarith
    · push Not at hp_neg
      let m := Nat.floor (p.1 0 / 10)
      have hm_le : (m : ℝ) ≤ p.1 0 / 10 := Nat.floor_le (by positivity)
      have hlt_m1 : p.1 0 / 10 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_ge1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hlt_m1
        linarith
      have hgap_left : p.1 0 < 10 * (m : ℝ) ∨
          (10 * (m : ℝ) + 2 - 1 / m < p.1 0 ∧ p.1 0 < 10 * ((m : ℝ) + 1)) := by
        have hm2_or : m = 1 ∨ 2 ≤ m := by omega
        rcases hm2_or with hm1 | hm2
        · rw [hm1]
          push_cast
          exact Or.inr ⟨by linarith, by rw [hm1] at hlt_m1; push_cast at hlt_m1; linarith⟩
        · by_cases hle1 : p.1 0 ≤ 10 * (m : ℝ) + 2 - 1 / m
          · have hlt1 : p.1 0 < 10 * (m : ℝ) := by
              by_contra hge
              push Not at hge
              exact hp (mem_tailBottomSet_iff.mpr ⟨hp1, m, hm2, hge, hle1⟩)
            exact Or.inl hlt1
          · push Not at hle1
            exact Or.inr ⟨hle1, by linarith [hlt_m1]⟩
      let δ1 : ℝ := if p.1 0 < 10 * (m : ℝ) then 10 * m - p.1 0 else p.1 0 - (10 * m + 2 - 1 / m)
      let δ2 : ℝ := 10 * ((m : ℝ) + 1) - p.1 0
      have hδ1_pos : 0 < δ1 := by
        dsimp [δ1]
        rcases hgap_left with h1 | h2
        · split_ifs <;> linarith
        · split_ifs <;> linarith [h2.1]
      have hδ2_pos : 0 < δ2 := by dsimp [δ2]; linarith [hlt_m1]
      refine ⟨min (1 / 4) (min δ1 δ2), by positivity, fun q hqd hq ↦ ?_⟩
      rw [Metric.mem_ball, dist_comm] at hqd
      have hq_abs : |q.1 0 - p.1 0| < min δ1 δ2 := by
        have hle : |p.1 0 - q.1 0| ≤ dist p q := twoLine_coord_le_dist p q
        rw [abs_sub_comm] at hle
        exact hle.trans_lt (hqd.trans_le (min_le_right _ _))
      have hq_δ1 : |q.1 0 - p.1 0| < δ1 := hq_abs.trans_le (min_le_left _ _)
      have hq_δ2 : |q.1 0 - p.1 0| < δ2 := hq_abs.trans_le (min_le_right _ _)
      have hq_lt_m1 : q.1 0 < 10 * ((m : ℝ) + 1) := by
        have := le_abs_self (q.1 0 - p.1 0)
        dsimp [δ2] at hq_δ2
        linarith
      rcases (mem_tailBottomSet_iff.mp hq).2 with ⟨k, hk2, hqk1, hqk2⟩
      have hkm : k ≤ m := by
        by_contra hgt
        have hk_ge : m + 1 ≤ k := by omega
        have hk_r : 10 * ((m : ℝ) + 1) ≤ 10 * k := by
          have : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk_ge
          push_cast at this
          linarith
        linarith
      rcases lt_or_eq_of_le hkm with hk_lt | rfl
      · have hk_le_pred : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk_lt
        have hk_pos : (0 : ℝ) < k := by positivity
        have : (0 : ℝ) < 1 / k := by positivity
        have hk2_lt : 10 * (k : ℝ) + 2 - 1 / k < 10 * (m : ℝ) - 5 := by linarith
        have hq_ge : 10 * (m : ℝ) - 1 ≤ q.1 0 := by
          have h1 := neg_le_abs (q.1 0 - p.1 0)
          dsimp [δ1] at hq_δ1
          rcases hgap_left with h1' | h2'
          · split_ifs at hq_δ1
            · have : (10 * (m : ℝ) : ℝ) ≤ p.1 0 + 1 := by linarith
              linarith [hm_le]
            · contradiction
          · split_ifs at hq_δ1
            · linarith [h2'.1]
            · have hk_r : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
              have hinv : 1 / (m : ℝ) ≤ 1 := by
                rw [div_le_one (by positivity)]; exact hk_r
              linarith [h2'.1]
        linarith
      · rcases hgap_left with h1' | h2'
        · dsimp [δ1] at hq_δ1
          split_ifs at hq_δ1
          · have := le_abs_self (q.1 0 - p.1 0)
            linarith
          · contradiction
        · dsimp [δ1] at hq_δ1
          split_ifs at hq_δ1
          · linarith [h2'.1]
          · have := neg_le_abs (q.1 0 - p.1 0)
            linarith
  · refine ⟨1 / 4, by norm_num, fun q hqd hq ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm] at hqd
    have hne : p.1 1 ≠ q.1 1 := fun h ↦ hp1 (h.trans (mem_tailBottomSet_iff.mp hq).1)
    have hge := twoLine_dist_diff_ge_half p q hne
    linarith

/-- Exact frontier of `tailBottomSet` in `TwoLineSpace`. -/
theorem tailBottomSet_frontier :
    frontier tailBottomSet = {p : TwoLineSpace | p.1 1 = 0 ∧ ∃ n : ℕ, 2 ≤ n ∧
      (p.1 0 = 10 * (n : ℝ) ∨ p.1 0 = 10 * n + 2 - 1 / n)} := by
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  ext p
  constructor
  · intro ⟨hp_cl, hp_nint⟩
    have hpS : p ∈ tailBottomSet :=
      tailBottomSet_isClosed.closure_subset_iff.mpr subset_rfl hp_cl
    obtain ⟨hpS1, n, hn2, hpn1, hpn2⟩ := mem_tailBottomSet_iff.mp hpS
    refine ⟨hpS1, n, hn2, ?_⟩
    by_contra hneither
    push Not at hneither
    have hgt : 10 * (n : ℝ) < p.1 0 := lt_of_le_of_ne hpn1 (Ne.symm hneither.1)
    have hlt : p.1 0 < 10 * (n : ℝ) + 2 - 1 / n := lt_of_le_of_ne hpn2 hneither.2
    apply hp_nint
    let δ := min (1 / 4 : ℝ) (min (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0))
    have hδ_pos : 0 < δ := by
      dsimp [δ]; positivity
    refine mem_interior.mpr ⟨Metric.ball p δ, fun q hqd ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hδ_pos⟩
    rw [Metric.mem_ball, dist_comm] at hqd
    have hq1 : q.1 1 = 0 := by
      by_contra hne
      have hge := twoLine_dist_diff_ge_half p q (by rw [hpS1]; exact Ne.symm hne)
      linarith [hqd.trans_le (min_le_left (1 / 4 : ℝ)
        (min (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0)))]
    have hq0_abs : |p.1 0 - q.1 0| < min (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0) :=
      (twoLine_coord_le_dist p q).trans_lt (hqd.trans_le (min_le_right _ _))
    have h1 := le_abs_self (p.1 0 - q.1 0)
    have h2 : q.1 0 - p.1 0 ≤ |p.1 0 - q.1 0| := by rw [abs_sub_comm]; exact le_abs_self _
    exact mem_tailBottomSet_iff.mpr ⟨hq1, n, hn2,
      by linarith [min_le_left (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0)],
      by linarith [min_le_right (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0)]⟩
  · rintro ⟨hp1, n, hn2, hpt⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hinv_le : 1 / (n : ℝ) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      exact one_div_le_one_div_of_le (by norm_num) this
    have hpS : p ∈ tailBottomSet := by
      refine mem_tailBottomSet_iff.mpr ⟨hp1, n, hn2, ?_⟩
      rcases hpt with h1 | h2
      · exact ⟨h1.ge, by linarith⟩
      · exact ⟨by linarith, h2.le⟩
    refine ⟨subset_closure hpS, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hint
    let eps := min (r / 2) 1
    have heps_pos : 0 < eps := by positivity
    rcases hpt with h1 | h2
    · let q := twoLinePt (10 * (n : ℝ) - eps) 0 h0
      have hqd : dist q p < r := by
        have hp_eq : p = twoLinePt (10 * (n : ℝ)) 0 h0 := eq_twoLinePt_of_coords h1 hp1 h0
        rw [hp_eq, twoLinePt_dist_same_y, show 10 * (n : ℝ) - eps - 10 * n = -eps by ring,
          abs_neg, abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hqS := interior_subset (hr_sub hqd)
      obtain ⟨_, k, hk2, hqk1, hqk2⟩ := mem_tailBottomSet_iff.mp hqS
      have hq0 : q.1 0 = 10 * (n : ℝ) - eps := twoLinePt_fst _ _ _
      by_cases hkn : k = n
      · subst hkn; linarith
      · rcases lt_or_gt_of_ne hkn with hk_lt | hk_gt
        · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk_lt
          have : (0 : ℝ) < 1 / k := by positivity
          have heps1 : eps ≤ 1 := min_le_right _ _
          linarith
        · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk_gt
          have heps1 : eps ≤ 1 := min_le_right _ _
          linarith
    · let q := twoLinePt (10 * (n : ℝ) + 2 - 1 / n + eps) 0 h0
      have hqd : dist q p < r := by
        have hp_eq : p = twoLinePt (10 * (n : ℝ) + 2 - 1 / n) 0 h0 :=
          eq_twoLinePt_of_coords h2 hp1 h0
        rw [hp_eq, twoLinePt_dist_same_y,
          show 10 * (n : ℝ) + 2 - 1 / n + eps - (10 * n + 2 - 1 / n) = eps by ring,
          abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hqS := interior_subset (hr_sub hqd)
      obtain ⟨_, k, hk2, hqk1, hqk2⟩ := mem_tailBottomSet_iff.mp hqS
      have hq0 : q.1 0 = 10 * (n : ℝ) + 2 - 1 / n + eps := twoLinePt_fst _ _ _
      by_cases hkn : k = n
      · subst hkn; linarith
      · rcases lt_or_gt_of_ne hkn with hk_lt | hk_gt
        · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk_lt
          have : (0 : ℝ) < 1 / k := by positivity
          linarith
        · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk_gt
          have heps1 : eps ≤ 1 := min_le_right _ _
          have : (0 : ℝ) < 1 / n := by positivity
          linarith

private lemma tailBottomSet_infEDist {p : TwoLineSpace} {n : ℕ} (hn2 : 2 ≤ n)
    (hp1 : p.1 1 = 0) (hp0 : p.1 0 ∈ Icc (10 * (n : ℝ)) (10 * n + 2 - 1 / n)) :
    infEDist p (frontier tailBottomSet) =
      ENNReal.ofReal (min (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0)) := by
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  let q1 := twoLinePt (10 * (n : ℝ)) 0 h0
  let q2 := twoLinePt (10 * (n : ℝ) + 2 - 1 / n) 0 h0
  have hq1_fr : q1 ∈ frontier tailBottomSet := by
    rw [tailBottomSet_frontier]
    exact ⟨twoLinePt_snd _ _ _, n, hn2, Or.inl (twoLinePt_fst _ _ _)⟩
  have hq2_fr : q2 ∈ frontier tailBottomSet := by
    rw [tailBottomSet_frontier]
    exact ⟨twoLinePt_snd _ _ _, n, hn2, Or.inr (twoLinePt_fst _ _ _)⟩
  have hp_eq : p = twoLinePt (p.1 0) 0 h0 := eq_twoLinePt_of_coords rfl hp1 h0
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · refine (infEDist_le_edist_of_mem hq1_fr).trans_eq ?_
      rw [edist_dist, hp_eq, twoLinePt_dist_same_y, twoLinePt_fst,
        abs_of_nonneg (sub_nonneg.mpr hp0.1)]
    · refine (infEDist_le_edist_of_mem hq2_fr).trans_eq ?_
      rw [edist_dist, hp_eq, twoLinePt_dist_same_y, twoLinePt_fst,
        abs_of_nonpos (sub_nonpos.mpr hp0.2), neg_sub]
  · refine le_infEDist.mpr fun w hw_fr ↦ ?_
    rw [tailBottomSet_frontier] at hw_fr
    obtain ⟨hw1, k, hk2, hw0⟩ := hw_fr
    have hw_eq : w = twoLinePt (w.1 0) 0 h0 := eq_twoLinePt_of_coords rfl hw1 h0
    have hpw_dist : dist p w = |p.1 0 - w.1 0| := by
      conv_lhs => rw [hp_eq, hw_eq]
      exact twoLinePt_dist_same_y _ _ _ _
    rw [edist_dist, hpw_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hnk : k = n
    · subst hnk
      rcases hw0 with h1 | h2
      · rw [h1, abs_of_nonneg (sub_nonneg.mpr hp0.1)]
        exact min_le_left _ _
      · rw [h2, abs_of_nonpos (sub_nonpos.mpr hp0.2), neg_sub]
        exact min_le_right _ _
    · have hk_pos : (0 : ℝ) < k := by positivity
      have hmin_le : min (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0) ≤ 1 := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hinv : (0 : ℝ) < 1 / n := by positivity
        rcases le_total (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have hdist_ge : (1 : ℝ) ≤ |p.1 0 - w.1 0| := by
        rcases lt_or_gt_of_ne hnk with hk_lt | hk_gt
        · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk_lt
          have hk_inv : (0 : ℝ) < 1 / k := by positivity
          have hw_le : w.1 0 ≤ 10 * (k : ℝ) + 2 := by
            rcases hw0 with h1 | h2 <;> linarith
          have h1 : 1 ≤ p.1 0 - w.1 0 := by linarith [hp0.1]
          exact h1.trans (le_abs_self _)
        · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk_gt
          have hn_pos : (0 : ℝ) < 1 / n := by positivity
          have hw_ge : 10 * (k : ℝ) ≤ w.1 0 := by
            rcases hw0 with h1 | h2
            · linarith
            · have hk_inv : 1 / (k : ℝ) ≤ 1 / 2 := by
                have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                exact one_div_le_one_div_of_le (by norm_num) this
              linarith
          have h1 : 1 ≤ w.1 0 - p.1 0 := by linarith [hp0.2]
          exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      exact hmin_le.trans hdist_ge

/-- Nonclopenness, empty center, infinite radius, and semi-radius `1` for `tailBottomSet`. -/
theorem tailBottomSet_props :
    ¬ IsClopen tailBottomSet ∧
      subsetCenter tailBottomSet = ∅ ∧
      subsetRadius tailBottomSet = ⊤ ∧
      subsetSemiRadius tailBottomSet = ENNReal.ofReal 1 := by
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  have hnclop : ¬ IsClopen tailBottomSet := by
    intro hcl
    have hemp := isClopen_iff_frontier_eq_empty.mp hcl
    have hpt : twoLinePt 20 0 h0 ∈ frontier tailBottomSet := by
      rw [tailBottomSet_frontier]
      refine ⟨twoLinePt_snd 20 0 h0, 2, le_rfl, Or.inl ?_⟩
      rw [twoLinePt_fst]
      norm_num
    rw [hemp] at hpt
    exact notMem_empty _ hpt
  have hlt1 : ∀ p ∈ tailBottomSet, infEDist p (frontier tailBottomSet) < ENNReal.ofReal 1 := by
    intro p hp
    obtain ⟨hp1, n, hn2, hp0⟩ := mem_tailBottomSet_iff.mp hp
    rw [tailBottomSet_infEDist hn2 hp1 hp0]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hinv : 0 < 1 / (n : ℝ) := by positivity
    rcases le_total (p.1 0 - 10 * n) (10 * n + 2 - 1 / n - p.1 0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hsrad_le : subsetSemiRadius tailBottomSet ≤ ENNReal.ofReal 1 := by
    rw [subsetSemiRadius_le_iff]
    intro p hp
    exact (hlt1 p hp).le
  have hsrad_ge : ENNReal.ofReal 1 ≤ subsetSemiRadius tailBottomSet := by
    refine le_of_forall_lt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht1⟩
    have ht_lt : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp ht1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * (1 - t)))
    let m := max n 2
    have hm2 : 2 ≤ m := le_max_right n 2
    have hm_gt : 1 / (2 * (1 - t)) < (m : ℝ) := hn.trans_le (Nat.cast_le.mpr (le_max_left n 2))
    have hdiff_pos : 0 < 2 * (1 - t) := by linarith
    have hm_pos : (0 : ℝ) < m := by positivity
    have hinv_lt : 1 / (2 * (m : ℝ)) < 1 - t := by
      have h1 : 1 / (m : ℝ) < 2 * (1 - t) := by
        rw [one_div]; rw [one_div] at hm_gt
        exact (inv_lt_comm₀ hm_pos hdiff_pos).mpr hm_gt
      have h1' : 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) / 2 := by ring
      linarith
    have hm_inv_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
    have hm_inv2 : 1 / (m : ℝ) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      exact one_div_le_one_div_of_le (by norm_num) this
    let p := twoLinePt (10 * (m : ℝ) + 1 - 1 / (2 * m)) 0 h0
    have hp0_val : p.1 0 = 10 * (m : ℝ) + 1 - 1 / (2 * m) := twoLinePt_fst _ _ _
    have hp0 : p.1 0 ∈ Icc (10 * (m : ℝ)) (10 * m + 2 - 1 / m) := by
      rw [hp0_val]
      have h2m : 1 / (m : ℝ) = 2 * (1 / (2 * (m : ℝ))) := by ring
      constructor <;> linarith
    have hp_mem : p ∈ tailBottomSet :=
      mem_tailBottomSet_iff.mpr ⟨twoLinePt_snd _ _ _, m, hm2, hp0⟩
    have hp_dist : ENNReal.ofReal t ≤ infEDist p (frontier tailBottomSet) := by
      rw [tailBottomSet_infEDist hm2 (mem_tailBottomSet_iff.mp hp_mem).1 hp0, hp0_val]
      apply ENNReal.ofReal_le_ofReal
      have h2m : 1 / (m : ℝ) = 2 * (1 / (2 * (m : ℝ))) := by ring
      apply le_min <;> linarith
    exact hrt.trans_le (hp_dist.trans (infEDist_le_subsetSemiRadius hp_mem))
  have hsrad_eq : subsetSemiRadius tailBottomSet = ENNReal.ofReal 1 :=
    le_antisymm hsrad_le hsrad_ge
  have hcent_emp : subsetCenter tailBottomSet = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_subsetCenter_iff.mp hp
    have hlt := hlt1 p hp1
    rw [← hsrad_eq] at hlt
    obtain ⟨q, hq, hq_gt⟩ : ∃ q ∈ tailBottomSet,
        infEDist p (frontier tailBottomSet) < infEDist q (frontier tailBottomSet) := by
      by_contra hno
      push Not at hno
      exact (subsetSemiRadius_le_iff.mpr hno).not_gt hlt
    exact hq_gt.not_ge (hp2 q hq)
  exact ⟨hnclop, hcent_emp, subsetRadius_eq_top_of_center_empty hcent_emp, hsrad_eq⟩

/-- Head interval `[-1, 1] × {0}` inside `TwoLineSpace`. -/
def headBottomSet : Set TwoLineSpace :=
  {p | p.1 1 = 0 ∧ p.1 0 ∈ Icc (-1) 1}

/-- Definitional unfolding of `headBottomSet`. -/
theorem headBottomSet_def :
    headBottomSet = {p : TwoLineSpace | p.1 1 = 0 ∧ p.1 0 ∈ Icc (-1) 1} := by
  rfl

/-- Membership criterion for `headBottomSet`. -/
@[simp, grind =]
theorem mem_headBottomSet_iff {p : TwoLineSpace} :
    p ∈ headBottomSet ↔ p.1 1 = 0 ∧ p.1 0 ∈ Icc (-1) 1 := by
  rfl

/-- Union `headBottomSet ∪ tailBottomSet` in `TwoLineSpace`, combining finite radius `1` on
`headBottomSet` with an unattained supremum `1` along the infinite tail. -/
def erratum2A : Set TwoLineSpace := headBottomSet ∪ tailBottomSet

/-- Definitional unfolding of `erratum2A`. -/
theorem erratum2A_def : erratum2A = headBottomSet ∪ tailBottomSet := by
  rfl

/-- Membership criterion for `erratum2A`. -/
@[simp, grind =]
theorem mem_erratum2A_iff {p : TwoLineSpace} :
    p ∈ erratum2A ↔ p ∈ headBottomSet ∨ p ∈ tailBottomSet := by
  rfl

/-- `headBottomSet` and `tailBottomSet` are separated in `TwoLineSpace`. -/
theorem sep_headBottom_tailBottom :
    Disjoint (closure headBottomSet) tailBottomSet ∧
      Disjoint headBottomSet (closure tailBottomSet) := by
  have hH_cl : IsClosed headBottomSet := by
    rw [headBottomSet_def]
    exact twoLine_isClosed_horizontal_Icc (-1) 1 0
  rw [hH_cl.closure_eq, tailBottomSet_isClosed.closure_eq]
  constructor <;> rw [disjoint_left]
  · intro p hpH hpT
    obtain ⟨_, _, hp1⟩ := mem_headBottomSet_iff.mp hpH
    obtain ⟨_, n, hn2, hn1, _⟩ := mem_tailBottomSet_iff.mp hpT
    have : (20 : ℝ) ≤ 10 * n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    linarith
  · intro p hpH hpT
    obtain ⟨_, _, hp1⟩ := mem_headBottomSet_iff.mp hpH
    obtain ⟨_, n, hn2, hn1, _⟩ := mem_tailBottomSet_iff.mp hpT
    have : (20 : ℝ) ≤ 10 * n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    linarith

/-- Nonclopenness, center `{(0, 0)}`, and radius `1` for `erratum2A`. -/
theorem erratum2A_props :
    let h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
    ¬ IsClopen erratum2A ∧
      subsetCenter erratum2A = {twoLinePt 0 0 h0} ∧
      subsetRadius erratum2A = ENNReal.ofReal 1 := by
  intro h0
  obtain ⟨_, hH_cent, hH_rad⟩ :=
    twoLine_center_radius_horizontal_Icc (by norm_num : (-1 : ℝ) < 1) h0
  have hH_rad' : subsetRadius headBottomSet = ENNReal.ofReal 1 := by
    rw [headBottomSet_def, hH_rad]; norm_num
  have hH_cent' : subsetCenter headBottomSet = {twoLinePt 0 0 h0} := by
    rw [headBottomSet_def, hH_cent]; norm_num
  obtain ⟨_, hT_cent, _, hT_srad⟩ := tailBottomSet_props
  have hfr_eq : frontier erratum2A = frontier headBottomSet ∪ frontier tailBottomSet := by
    rw [erratum2A_def]
    exact Topology.frontier_union_eq_of_disjoint_closure sep_headBottom_tailBottom.1
      sep_headBottom_tailBottom.2
  have hp0_mem : twoLinePt 0 0 h0 ∈ erratum2A :=
    mem_erratum2A_iff.mpr
      (Or.inl (mem_headBottomSet_iff.mpr ⟨twoLinePt_snd 0 0 h0, by rw [twoLinePt_fst]; norm_num⟩))
  have hp0_dist : infEDist (twoLinePt 0 0 h0) (frontier erratum2A) = ENNReal.ofReal 1 := by
    rw [hfr_eq, infEDist_union]
    have h1 : infEDist (twoLinePt 0 0 h0) (frontier headBottomSet) = ENNReal.ofReal 1 := by
      have hmid : twoLinePt 0 0 h0 ∈ subsetCenter headBottomSet := by rw [hH_cent']; rfl
      rw [← subsetRadius_eq_infEDist_of_mem hmid, hH_rad']
    have h2 : ENNReal.ofReal 1 ≤ infEDist (twoLinePt 0 0 h0) (frontier tailBottomSet) := by
      rw [le_infEDist]
      intro w hw
      rw [tailBottomSet_frontier] at hw
      obtain ⟨hw1, n, hn2, hwn⟩ := hw
      have hw_eq : w = twoLinePt (w.1 0) 0 h0 := eq_twoLinePt_of_coords rfl hw1 h0
      rw [edist_dist, hw_eq, twoLinePt_dist_same_y]
      apply ENNReal.ofReal_le_ofReal
      have : (20 : ℝ) ≤ w.1 0 := by
        have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        rcases hwn with h1' | h2'
        · linarith
        · have hn_inv : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2n
          linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [h1, min_eq_left h2]
  have hub : ∀ p ∈ erratum2A, infEDist p (frontier erratum2A) ≤ ENNReal.ofReal 1 := by
    intro p hp
    rcases mem_erratum2A_iff.mp hp with hpH | hpT
    · rw [hfr_eq, infEDist_union]
      exact (min_le_left _ _).trans ((infEDist_le_subsetRadius hpH).trans hH_rad'.le)
    · rw [hfr_eq, infEDist_union]
      exact (min_le_right _ _).trans ((infEDist_le_subsetSemiRadius hpT).trans hT_srad.le)
  have hlt : ∀ p ∈ erratum2A, p ≠ twoLinePt 0 0 h0 →
      infEDist p (frontier erratum2A) < ENNReal.ofReal 1 := by
    intro p hp hp_ne
    rcases mem_erratum2A_iff.mp hp with hpH | hpT
    · rw [hfr_eq, infEDist_union]
      refine (min_le_left _ _).trans_lt ?_
      refine lt_of_le_of_ne ((infEDist_le_subsetRadius hpH).trans hH_rad'.le) fun heq ↦ ?_
      have hpc : p ∈ subsetCenter headBottomSet :=
        mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hpH, heq.trans hH_rad'.symm⟩
      rw [hH_cent', mem_singleton_iff] at hpc
      exact hp_ne hpc
    · rw [hfr_eq, infEDist_union]
      refine (min_le_right _ _).trans_lt ?_
      have := infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hT_cent hpT
      rwa [hT_srad] at this
  have hcent : subsetCenter erratum2A = {twoLinePt 0 0 h0} := by
    ext p
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · intro hp
      by_contra hne
      exact (hlt p hp.1 hne).not_ge (hp0_dist ▸ hp.2 (twoLinePt 0 0 h0) hp0_mem)
    · rintro rfl
      refine ⟨hp0_mem, fun q hq ↦ ?_⟩
      rw [hp0_dist]
      exact hub q hq
  have hrad : subsetRadius erratum2A = ENNReal.ofReal 1 := by
    have hm : twoLinePt 0 0 h0 ∈ subsetCenter erratum2A := by rw [hcent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hp0_dist]
  have hnclop : ¬ IsClopen erratum2A := by
    intro hcl
    have hemp := isClopen_iff_frontier_eq_empty.mp hcl
    have hne : twoLinePt 1 0 h0 ∈ frontier headBottomSet := by
      rw [headBottomSet_def, twoLine_frontier_horizontal_Icc (by norm_num : (-1 : ℝ) < 1) h0]
      exact Or.inr rfl
    have hfr : twoLinePt 1 0 h0 ∈ frontier erratum2A := hfr_eq ▸ Or.inl hne
    rw [hemp] at hfr
    exact notMem_empty _ hfr
  exact ⟨hnclop, hcent, hrad⟩

/-- Every horizontal segment `[a, b] × {1 / 2}` with `b ≤ 25` stays at distance at least `1` from
the tail midpoints `twoLinePt (10 * n + 1 - 1 / (2 * n)) 0` for all sufficiently large `n`. -/
theorem twoLine_horizontal_Icc_far_from_tail {a b : ℝ} (hab : a < b) (hb : b ≤ 25) :
    ∀ N : ℕ, ∃ n₀ ≥ N, ∀ n ≥ n₀,
      ∀ w ∈ frontier {p : TwoLineSpace | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc a b},
        1 ≤ dist (twoLinePt (10 * (n : ℝ) + 1 - 1 / (2 * n)) 0 (Or.inl rfl)) w := by
  intro N
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  have h12 : (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 / 2 := Or.inr rfl
  refine ⟨max N 3, le_max_left N 3, fun n hn w hw ↦ ?_⟩
  rw [twoLine_frontier_horizontal_Icc hab h12] at hw
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 3).trans hn
  let pt := twoLinePt (10 * (n : ℝ) + 1 - 1 / (2 * n)) 0 h0
  have hcoord : |pt.1 0 - w.1 0| ≤ dist pt w := twoLine_coord_le_dist pt w
  have hp0 : pt.1 0 = 10 * (n : ℝ) + 1 - 1 / (2 * n) := twoLinePt_fst _ _ _
  have hn_inv : 1 / (2 * (n : ℝ)) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  rcases hw with rfl | rfl
  · have hw0 : (twoLinePt a (1 / 2) h12).1 0 = a := twoLinePt_fst _ _ _
    linarith [le_abs_self (pt.1 0 - (twoLinePt a (1 / 2) h12).1 0)]
  · have hw0 : (twoLinePt b (1 / 2) h12).1 0 = b := twoLinePt_fst _ _ _
    linarith [le_abs_self (pt.1 0 - (twoLinePt b (1 / 2) h12).1 0)]

/-- Asymptotic tail lower bound: if `A₀` is `erratum2A` or `tailBottomSet`, separated from `B`,
and `frontier B` stays at distance at least `1` from late tail midpoints, then
`ENNReal.ofReal 1 ≤ subsetSemiRadius (A₀ ∪ B)`. -/
theorem tailBottomSet_sup_union_ge_one {A₀ B : Set TwoLineSpace}
    (hA₀ : A₀ = erratum2A ∨ A₀ = tailBottomSet)
    (hsep : Disjoint (closure A₀) B ∧ Disjoint A₀ (closure B))
    (hB_far : ∀ N : ℕ, ∃ n₀ ≥ N, ∀ n ≥ n₀, ∀ w ∈ frontier B,
      1 ≤ dist (twoLinePt (10 * (n : ℝ) + 1 - 1 / (2 * n)) 0 (Or.inl rfl)) w) :
    ENNReal.ofReal 1 ≤ subsetSemiRadius (A₀ ∪ B) := by
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  refine le_of_forall_lt fun r hr ↦ ?_
  rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht1⟩
  have ht_lt : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp ht1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * (1 - t)))
  obtain ⟨n₀, hn₀, hfar⟩ := hB_far (max N 2)
  let m := n₀
  have hm2 : 2 ≤ m := (le_max_right N 2).trans hn₀
  have hm_gt : 1 / (2 * (1 - t)) < (m : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr ((le_max_left N 2).trans hn₀))
  have hdiff_pos : 0 < 2 * (1 - t) := by linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have hinv_lt : 1 / (2 * (m : ℝ)) < 1 - t := by
    have h1 : 1 / (m : ℝ) < 2 * (1 - t) := by
      rw [one_div]; rw [one_div] at hm_gt
      exact (inv_lt_comm₀ hm_pos hdiff_pos).mpr hm_gt
    have h1' : 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) / 2 := by ring
    linarith
  have hm_inv_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hm_inv2 : 1 / (m : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    exact one_div_le_one_div_of_le (by norm_num) this
  let p := twoLinePt (10 * (m : ℝ) + 1 - 1 / (2 * m)) 0 h0
  have hp0_val : p.1 0 = 10 * (m : ℝ) + 1 - 1 / (2 * m) := twoLinePt_fst _ _ _
  have h2m : 1 / (m : ℝ) = 2 * (1 / (2 * (m : ℝ))) := by ring
  have hp0 : p.1 0 ∈ Icc (10 * (m : ℝ)) (10 * m + 2 - 1 / m) := by
    rw [hp0_val]
    constructor <;> linarith
  have hpT : p ∈ tailBottomSet := mem_tailBottomSet_iff.mpr ⟨twoLinePt_snd _ _ _, m, hm2, hp0⟩
  have hdist_B : ENNReal.ofReal 1 ≤ infEDist p (frontier B) := by
    rw [le_infEDist]
    intro w hw
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hfar m le_rfl w hw)
  have hdist_T : ENNReal.ofReal t ≤ infEDist p (frontier tailBottomSet) := by
    rw [tailBottomSet_infEDist hm2 (mem_tailBottomSet_iff.mp hpT).1 hp0, hp0_val]
    apply ENNReal.ofReal_le_ofReal
    exact le_min (by linarith) (by linarith)
  have hp_mem : p ∈ A₀ ∪ B := by
    rcases hA₀ with rfl | rfl
    · exact Or.inl (mem_erratum2A_iff.mpr (Or.inr hpT))
    · exact Or.inl hpT
  have hp_ge : ENNReal.ofReal t ≤ infEDist p (frontier (A₀ ∪ B)) := by
    rw [Topology.frontier_union_eq_of_disjoint_closure hsep.1 hsep.2, infEDist_union]
    refine le_min ?_ (ht1.le.trans hdist_B)
    rcases hA₀ with rfl | rfl
    · rw [erratum2A_def, Topology.frontier_union_eq_of_disjoint_closure
        sep_headBottom_tailBottom.1 sep_headBottom_tailBottom.2, infEDist_union]
      refine le_min (ht1.le.trans ?_) hdist_T
      rw [le_infEDist]
      intro w hw
      rw [headBottomSet_def, twoLine_frontier_horizontal_Icc (by norm_num : (-1 : ℝ) < 1) h0] at hw
      have hm20 : (20 : ℝ) ≤ p.1 0 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        rw [hp0_val]; linarith
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rcases hw with rfl | rfl
      · have hcoord := twoLine_coord_le_dist p (twoLinePt (-1) 0 h0)
        have hw0 : (twoLinePt (-1) 0 h0).1 0 = -1 := twoLinePt_fst _ _ _
        linarith [le_abs_self (p.1 0 - (twoLinePt (-1) 0 h0).1 0)]
      · have hcoord := twoLine_coord_le_dist p (twoLinePt 1 0 h0)
        have hw0 : (twoLinePt 1 0 h0).1 0 = 1 := twoLinePt_fst _ _ _
        linarith [le_abs_self (p.1 0 - (twoLinePt 1 0 h0).1 0)]
    · exact hdist_T
  exact hrt.trans_le (hp_ge.trans (infEDist_le_subsetSemiRadius hp_mem))

end TailSetGeometry

end Papers.arxiv_2406_15772
