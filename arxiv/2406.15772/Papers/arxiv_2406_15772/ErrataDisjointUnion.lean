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

public import Papers.arxiv_2406_15772.Basic

/-!
# Disjoint-Union Distance Counterexample and Repaired Metric

This module formalizes the disjoint-union metric analysis for Section 3 of Badra and Singh,
*Center and radius of a subset of metric space* (`arXiv:2406.15772v1`), proved under standard Lean
axioms.

On the countable disjoint union `⨆ n : ℕ, [0, 1]`, the formula
`d_X(a_i, b_j) = (1/2)(1 - δ_i^j) + (2 - δ_i^j)|a - b|` fails the triangle inequality
(`Papers.arxiv_2406_15772.erratum_line176_not_triangle`). Replacing `(2 - δ_i^j)` by `1` yields a
genuine metric on `Papers.arxiv_2406_15772.RepairedCoprodPoint` satisfying all properties of the
subset `A = ⨆ n ≥ 3, [1/n, 1 - 1/n]`, namely empty center, infinite radius, and semi-radius `1/2`
(`Papers.arxiv_2406_15772.repairedCoprod_example`).

## Main declarations

- `Papers.arxiv_2406_15772.erratum_line176_not_triangle`: disproof of the triangle inequality for
  `d_X(a_i, b_j) = (1/2)(1 - δ_i^j) + (2 - δ_i^j)|a - b|`.
- `Papers.arxiv_2406_15772.RepairedCoprodPoint`,
  `Papers.arxiv_2406_15772.repairedCoprodDist`,
  `Papers.arxiv_2406_15772.repairedCoprodDist_def`,
  `Papers.arxiv_2406_15772.instMetricSpaceRepairedCoprodPoint`: carrier and repaired metric for
  `⨆ n : ℕ, [0, 1]`.
- `Papers.arxiv_2406_15772.repairedCoprod_example`: verified example on `RepairedCoprodPoint`
  with `subsetCenter A = ∅`, `subsetRadius A = ⊤`, and
  `subsetSemiRadius A = ENNReal.ofReal (1 / 2)`.

## Source correspondence

- `arXiv:2406.15772v1`, Section 3, unnumbered example at lines 176–180.

## Formalization Notes

In `arXiv:2406.15772v1`, Section 3 (line 176), the factor `(2 - δ_i^j)` in the disjoint-union
distance formula breaks the triangle inequality at `(0, 0)`, `(1, 0)`, and `(1, 1)`. Replacing
`(2 - δ_i^j)` by `1` restores the metric space axioms while preserving empty center, infinite
radius, and semi-radius `1/2`; see `README.md#formalization-notes`, item 1.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

section DisjointUnionErratum

/-- The function `d (i, a) (j, b) = (1 / 2) * (1 - δ_{i,j}) + (2 - δ_{i,j}) * |a - b|` on
`ℕ × Icc (0 : ℝ) 1` violates the triangle inequality, as witnessed by `(0, 0)`, `(1, 0)`, and
`(1, 1)`. -/
theorem erratum_line176_not_triangle :
    let d : ℕ × Icc (0 : ℝ) 1 → ℕ × Icc (0 : ℝ) 1 → ℝ := fun p q ↦
      (if p.1 = q.1 then 0 else (1 / 2 : ℝ)) +
        (if p.1 = q.1 then 1 else 2) * |p.2.1 - q.2.1|
    ¬ (∀ x y z : ℕ × Icc (0 : ℝ) 1, d x z ≤ d x y + d y z) := by
  intro d htri
  let i0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let i1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h := htri (0, i0) (1, i0) (1, i1)
  dsimp only [d, i0, i1] at h
  norm_num at h

/-- Point in the countable disjoint union `⨆ n : ℕ, Icc (0 : ℝ) 1` of unit closed intervals. -/
@[ext]
structure RepairedCoprodPoint where
  /-- Component index `n ∈ ℕ`. -/
  index : ℕ
  /-- Coordinate inside `[0, 1]`. -/
  coord : Icc (0 : ℝ) 1

/-- Metric on `RepairedCoprodPoint` assigning `(1 / 2) * (1 - δ_{i,j}) + |a - b|` to pairs of
points in `⨆ n : ℕ, Icc (0 : ℝ) 1`. -/
noncomputable def repairedCoprodDist (p q : RepairedCoprodPoint) : ℝ :=
  (if p.index = q.index then 0 else (1 / 2 : ℝ)) + dist p.coord.1 q.coord.1

/-- Definitional unfolding of `repairedCoprodDist`. -/
theorem repairedCoprodDist_def (p q : RepairedCoprodPoint) :
    repairedCoprodDist p q =
      (if p.index = q.index then 0 else (1 / 2 : ℝ)) + dist p.coord.1 q.coord.1 := by
  rfl

/-- Metric space structure on `RepairedCoprodPoint` with distance `repairedCoprodDist`. -/
noncomputable instance instMetricSpaceRepairedCoprodPoint : MetricSpace RepairedCoprodPoint where
  dist := repairedCoprodDist
  dist_self p := by simp [repairedCoprodDist]
  dist_comm p q := by
    simp only [repairedCoprodDist, eq_comm, dist_comm]
  dist_triangle p q r := by
    simp only [repairedCoprodDist]
    have htri := dist_triangle p.coord.1 q.coord.1 r.coord.1
    by_cases hpq : p.index = q.index
    · rw [hpq]
      by_cases hqr : q.index = r.index
      · simpa [hqr] using htri
      · simp [hqr]; linarith
    · by_cases hqr : q.index = r.index
      · rw [← hqr]
        simp [hpq]; linarith
      · have h1 : (if p.index = q.index then (0 : ℝ) else 1 / 2) = 1 / 2 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hpq
        have h2 : (if q.index = r.index then (0 : ℝ) else 1 / 2) = 1 / 2 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hqr
        have h3 : (if p.index = r.index then (0 : ℝ) else 1 / 2) ≤ 1 / 2 := by
          split_ifs <;> norm_num
        rw [h1, h2]
        linarith
  eq_of_dist_eq_zero {p q} h := by
    simp only [repairedCoprodDist] at h
    have hd_nonneg : 0 ≤ dist p.coord.1 q.coord.1 := dist_nonneg
    have h1_nonneg : 0 ≤ (if p.index = q.index then (0 : ℝ) else 1 / 2) := by
      split_ifs <;> norm_num
    have h1 : (if p.index = q.index then (0 : ℝ) else 1 / 2) = 0 := by linarith
    have h2 : dist p.coord.1 q.coord.1 = 0 := by linarith
    have hpq1 : p.index = q.index := by
      by_contra hne
      simp [hne] at h1
    ext
    · exact hpq1
    · exact dist_eq_zero.mp h2

private lemma repairedCoprodPoint_dist_eq (p q : RepairedCoprodPoint) :
    dist p q = repairedCoprodDist p q := by
  rfl

/-- On `RepairedCoprodPoint`, the subset
`A = {p | 3 ≤ p.index ∧ 1 / (p.index : ℝ) ≤ p.coord.1 ∧ p.coord.1 ≤ 1 - 1 / (p.index : ℝ)}`
satisfies `subsetCenter A = ∅`, `subsetRadius A = ⊤`, and
`subsetSemiRadius A = ENNReal.ofReal (1 / 2)`. -/
theorem repairedCoprod_example :
    let A : Set RepairedCoprodPoint :=
      {p | 3 ≤ p.index ∧ 1 / (p.index : ℝ) ≤ p.coord.1 ∧ p.coord.1 ≤ 1 - 1 / (p.index : ℝ)}
    subsetCenter A = ∅ ∧ subsetRadius A = ⊤ ∧
      subsetSemiRadius A = ENNReal.ofReal (1 / 2) := by
  intro A
  have hdist_def : ∀ p q : RepairedCoprodPoint,
      dist p q = repairedCoprodDist p q := repairedCoprodPoint_dist_eq
  have hfr_sub : frontier A ⊆ {p : RepairedCoprodPoint |
      3 ≤ p.index ∧ (p.coord.1 = 1 / (p.index : ℝ) ∨ p.coord.1 = 1 - 1 / (p.index : ℝ))} := by
    rintro ⟨n, y⟩ ⟨hcl, hnint⟩
    have hn3 : 3 ≤ n ∧ y.1 ∈ Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) := by
      have h_closed_A : IsClosed A := by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro ⟨m, z⟩ hnz
        by_cases hm3 : 3 ≤ m
        · have hz_out : z.1 < 1 / (m : ℝ) ∨ 1 - 1 / (m : ℝ) < z.1 := by
            by_contra h
            push Not at h
            exact hnz ⟨hm3, h.1, h.2⟩
          rcases hz_out with hlt | hgt
          · refine ⟨min (1 / 4) ((1 / (m : ℝ) - z.1) / 2), by positivity, fun ⟨k, w⟩ hdw ↦ ?_⟩
            rw [Metric.mem_ball, hdist_def] at hdw
            have hkm : k = m := by
              by_contra hne
              have hge : (1 / 2 : ℝ) ≤ repairedCoprodDist ⟨k, w⟩ ⟨m, z⟩ := by
                simp [repairedCoprodDist, hne, show (0 : ℝ) ≤ dist w.1 z.1 from dist_nonneg]
              linarith [min_le_left (1 / 4 : ℝ) ((1 / (m : ℝ) - z.1) / 2)]
            subst hkm
            have hdw' : |w.1 - z.1| < (1 / (k : ℝ) - z.1) / 2 := by
              simpa [repairedCoprodDist, Real.dist_eq] using
                hdw.trans_le (min_le_right (1 / 4 : ℝ) _)
            intro hwA
            have hw1 : 1 / (k : ℝ) ≤ w.1 := hwA.2.1
            have : w.1 - z.1 ≤ |w.1 - z.1| := le_abs_self _
            linarith
          · refine ⟨min (1 / 4) ((z.1 - (1 - 1 / (m : ℝ))) / 2), by positivity,
              fun ⟨k, w⟩ hdw ↦ ?_⟩
            rw [Metric.mem_ball, hdist_def] at hdw
            have hkm : k = m := by
              by_contra hne
              have hge : (1 / 2 : ℝ) ≤ repairedCoprodDist ⟨k, w⟩ ⟨m, z⟩ := by
                simp [repairedCoprodDist, hne, show (0 : ℝ) ≤ dist w.1 z.1 from dist_nonneg]
              linarith [min_le_left (1 / 4 : ℝ) ((z.1 - (1 - 1 / (m : ℝ))) / 2)]
            subst hkm
            have hdw' : |w.1 - z.1| < (z.1 - (1 - 1 / (k : ℝ))) / 2 := by
              simpa [repairedCoprodDist, Real.dist_eq] using
                hdw.trans_le (min_le_right (1 / 4 : ℝ) _)
            intro hwA
            have hw2 : w.1 ≤ 1 - 1 / (k : ℝ) := hwA.2.2
            have : z.1 - w.1 ≤ |w.1 - z.1| := by rw [abs_sub_comm]; exact le_abs_self _
            linarith
        · refine ⟨1 / 4, by norm_num, fun ⟨k, w⟩ hdw ↦ ?_⟩
          rw [Metric.mem_ball, hdist_def] at hdw
          have hkm : k = m := by
            by_contra hne
            have hge : (1 / 2 : ℝ) ≤ repairedCoprodDist ⟨k, w⟩ ⟨m, z⟩ := by
              simp [repairedCoprodDist, hne, show (0 : ℝ) ≤ dist w.1 z.1 from dist_nonneg]
            linarith
          subst hkm
          intro hwA
          exact hm3 hwA.1
      have hmem := h_closed_A.closure_subset_iff.mpr subset_rfl hcl
      exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
    refine ⟨hn3.1, ?_⟩
    by_contra hneither
    push Not at hneither
    have hgt : 1 / (n : ℝ) < y.1 := lt_of_le_of_ne hn3.2.1 (Ne.symm hneither.1)
    have hlt : y.1 < 1 - 1 / (n : ℝ) := lt_of_le_of_ne hn3.2.2 hneither.2
    let r := min (1 / 4 : ℝ) (min ((y.1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ) - y.1) / 2))
    apply hnint
    refine mem_interior.mpr ⟨Metric.ball ⟨n, y⟩ r, fun ⟨k, w⟩ hdw ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    rw [Metric.mem_ball, hdist_def] at hdw
    have hkn : k = n := by
      by_contra hne
      have hge : (1 / 2 : ℝ) ≤ repairedCoprodDist ⟨k, w⟩ ⟨n, y⟩ := by
        simp [repairedCoprodDist, hne, show (0 : ℝ) ≤ dist w.1 y.1 from dist_nonneg]
      have hmin : r ≤ 1 / 4 := min_le_left _ _
      linarith
    subst hkn
    have hdw' : |w.1 - y.1| < min ((y.1 - 1 / (k : ℝ)) / 2) ((1 - 1 / (k : ℝ) - y.1) / 2) := by
      simpa [repairedCoprodDist, Real.dist_eq] using hdw.trans_le (min_le_right (1 / 4 : ℝ) _)
    have h1 : |w.1 - y.1| < (y.1 - 1 / (k : ℝ)) / 2 := hdw'.trans_le (min_le_left _ _)
    have h2 : |w.1 - y.1| < (1 - 1 / (k : ℝ) - y.1) / 2 := hdw'.trans_le (min_le_right _ _)
    have ha1 : y.1 - w.1 ≤ |w.1 - y.1| := by rw [abs_sub_comm]; exact le_abs_self _
    have ha2 : w.1 - y.1 ≤ |w.1 - y.1| := le_abs_self _
    exact ⟨hn3.1, by linarith, by linarith⟩
  have hsub_fr : {p : RepairedCoprodPoint |
      3 ≤ p.index ∧ (p.coord.1 = 1 / (p.index : ℝ) ∨ p.coord.1 = 1 - 1 / (p.index : ℝ))} ⊆
      frontier A := by
    rintro ⟨n, y⟩ ⟨hn3, hpt⟩
    dsimp only [mem_ofPred_eq] at hn3 hpt
    have hn_pos : (0 : ℝ) < n := by positivity
    have hyA : (⟨n, y⟩ : RepairedCoprodPoint) ∈ A := by
      rcases hpt with h1 | h2
      · refine ⟨hn3, h1.ge, ?_⟩
        rw [h1]
        have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have hle : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      · refine ⟨hn3, ?_, h2.le⟩
        rw [h2]
        have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have hle : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
    refine ⟨subset_closure hyA, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (⟨n, y⟩ : RepairedCoprodPoint) hint
    let eps := min (r / 2) (1 / (2 * (n : ℝ)))
    have heps_pos : 0 < eps := by positivity
    have heps_lt_n : eps < 1 / (n : ℝ) := by
      refine (min_le_right _ _).trans_lt ?_
      rw [one_div, one_div, inv_lt_inv₀ (by positivity) hn_pos]
      linarith
    rcases hpt with h1 | h2
    · have hw_mem : 1 / (n : ℝ) - eps ∈ Icc (0 : ℝ) 1 := by
        have hy0 : 0 ≤ y.1 := y.2.1
        have hy1 : y.1 ≤ 1 := y.2.2
        exact ⟨by linarith, by linarith [h1]⟩
      have hdw : (⟨n, ⟨1 / (n : ℝ) - eps, hw_mem⟩⟩ : RepairedCoprodPoint) ∈
          Metric.ball (⟨n, y⟩ : RepairedCoprodPoint) r := by
        rw [Metric.mem_ball, hdist_def]
        simp only [repairedCoprodDist, ↓reduceIte, zero_add, Real.dist_eq, h1, sub_sub_cancel_left,
          abs_neg, abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hwA := interior_subset (hr_sub hdw)
      have : 1 / (n : ℝ) ≤ 1 / (n : ℝ) - eps := hwA.2.1
      linarith
    · have hw_mem : 1 - 1 / (n : ℝ) + eps ∈ Icc (0 : ℝ) 1 := by
        have h13 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have hle : eps ≤ 1 / (n : ℝ) := heps_lt_n.le
        have h3 : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h13
        exact ⟨by linarith, by linarith⟩
      have hdw : (⟨n, ⟨1 - 1 / (n : ℝ) + eps, hw_mem⟩⟩ : RepairedCoprodPoint) ∈
          Metric.ball (⟨n, y⟩ : RepairedCoprodPoint) r := by
        rw [Metric.mem_ball, hdist_def]
        simp only [repairedCoprodDist, ↓reduceIte, zero_add, Real.dist_eq, h2]
        rw [show 1 - 1 / (n : ℝ) + eps - (1 - 1 / (n : ℝ)) = eps by ring, abs_of_pos heps_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hwA := interior_subset (hr_sub hdw)
      have : 1 - 1 / (n : ℝ) + eps ≤ 1 - 1 / (n : ℝ) := hwA.2.2
      linarith
  have hfr_eq : frontier A = {p : RepairedCoprodPoint |
      3 ≤ p.index ∧ (p.coord.1 = 1 / (p.index : ℝ) ∨ p.coord.1 = 1 - 1 / (p.index : ℝ))} :=
    subset_antisymm hfr_sub hsub_fr
  have hdist_eq : ∀ p ∈ A, infEDist p (frontier A) =
      ENNReal.ofReal
        (min (p.coord.1 - 1 / (p.index : ℝ)) (1 - 1 / (p.index : ℝ) - p.coord.1)) := by
    rintro ⟨n, y⟩ ⟨hn3, hy1, hy2⟩
    dsimp only [mem_ofPred_eq] at hn3 hy1 hy2
    have hn_pos : (0 : ℝ) < n := by positivity
    have h13 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn13 : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h13
    have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
    let q1 : RepairedCoprodPoint := ⟨n, ⟨1 / (n : ℝ), hinv_nonneg, by linarith⟩⟩
    let q2 : RepairedCoprodPoint := ⟨n, ⟨1 - 1 / (n : ℝ), by linarith, by linarith⟩⟩
    have hq1_fr : q1 ∈ frontier A := by rw [hfr_eq]; exact ⟨hn3, Or.inl rfl⟩
    have hq2_fr : q2 ∈ frontier A := by rw [hfr_eq]; exact ⟨hn3, Or.inr rfl⟩
    refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_min]
      refine le_min ?_ ?_
      · refine (infEDist_le_edist_of_mem hq1_fr).trans_eq ?_
        rw [edist_dist, hdist_def]
        simp only [repairedCoprodDist, ↓reduceIte, zero_add, Real.dist_eq, q1,
          abs_of_nonneg (sub_nonneg.mpr hy1)]
      · refine (infEDist_le_edist_of_mem hq2_fr).trans_eq ?_
        rw [edist_dist, hdist_def]
        simp only [repairedCoprodDist, ↓reduceIte, zero_add, Real.dist_eq, q2,
          abs_of_nonpos (sub_nonpos.mpr hy2), neg_sub]
    · refine le_infEDist.mpr fun ⟨m, w⟩ hm_fr ↦ ?_
      rw [hfr_eq] at hm_fr
      dsimp only [mem_ofPred_eq] at hm_fr
      rw [edist_dist, hdist_def]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hnm : n = m
      · subst hnm
        simp only [repairedCoprodDist, ↓reduceIte, zero_add, Real.dist_eq]
        rcases hm_fr.2 with hw1 | hw2
        · rw [hw1, abs_of_nonneg (sub_nonneg.mpr hy1)]
          exact min_le_left _ _
        · rw [hw2, abs_of_nonpos (sub_nonpos.mpr hy2), neg_sub]
          exact min_le_right _ _
      · have hge : (1 / 2 : ℝ) ≤ repairedCoprodDist ⟨n, y⟩ ⟨m, w⟩ := by
          simp [repairedCoprodDist, hnm, show (0 : ℝ) ≤ dist y.1 w.1 from dist_nonneg]
        have hle_half : min (y.1 - 1 / (n : ℝ)) (1 - 1 / (n : ℝ) - y.1) ≤ 1 / 2 := by
          have : (y.1 - 1 / (n : ℝ)) + (1 - 1 / (n : ℝ) - y.1) ≤ 1 := by linarith
          rcases le_total (y.1 - 1 / (n : ℝ)) (1 - 1 / (n : ℝ) - y.1) with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith
        exact hle_half.trans hge
  have hsrad_le : subsetSemiRadius A ≤ ENNReal.ofReal (1 / 2) := by
    rw [subsetSemiRadius_le_iff]
    rintro ⟨n, y⟩ ⟨hn3, hy1, hy2⟩
    rw [hdist_eq ⟨n, y⟩ ⟨hn3, hy1, hy2⟩]
    apply ENNReal.ofReal_le_ofReal
    have h13 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have : (y.1 - 1 / (n : ℝ)) + (1 - 1 / (n : ℝ) - y.1) < 1 := by linarith
    rcases le_total (y.1 - 1 / (n : ℝ)) (1 - 1 / (n : ℝ) - y.1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hlt_half : ∀ p ∈ A, infEDist p (frontier A) < ENNReal.ofReal (1 / 2) := by
    rintro ⟨n, y⟩ ⟨hn3, hy1, hy2⟩
    rw [hdist_eq ⟨n, y⟩ ⟨hn3, hy1, hy2⟩]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hlt : min (y.1 - 1 / (n : ℝ)) (1 - 1 / (n : ℝ) - y.1) < 1 / 2 := by
      rcases le_total (y.1 - 1 / (n : ℝ)) (1 - 1 / (n : ℝ) - y.1) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt
  have hsrad_ge : ENNReal.ofReal (1 / 2) ≤ subsetSemiRadius A := by
    refine le_of_forall_lt fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨t, _, hrt, ht_half⟩
    have ht_lt : t < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp ht_half
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 / 2 - t))
    let m := max n 3
    have hm3 : 3 ≤ m := le_max_right n 3
    have hm_gt : 1 / (1 / 2 - t) < (m : ℝ) := hn.trans_le (Nat.cast_le.mpr (le_max_left n 3))
    have hdiff_pos : 0 < 1 / 2 - t := by linarith
    have hinv_lt : 1 / (m : ℝ) < 1 / 2 - t := by
      rw [one_div, inv_lt_comm₀ (by positivity) hdiff_pos]
      simpa [one_div] using hm_gt
    let p : RepairedCoprodPoint := ⟨m, ⟨1 / 2, by norm_num, by norm_num⟩⟩
    have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hm13 : 1 / (m : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3m
    have hpA : p ∈ A := ⟨hm3, by linarith, by linarith⟩
    have hp_ge : ENNReal.ofReal t ≤ infEDist p (frontier A) := by
      rw [hdist_eq p hpA]
      exact ENNReal.ofReal_le_ofReal (le_min (by linarith) (by linarith))
    exact hrt.trans_le (hp_ge.trans (infEDist_le_subsetSemiRadius hpA))
  have hsrad_eq : subsetSemiRadius A = ENNReal.ofReal (1 / 2) := le_antisymm hsrad_le hsrad_ge
  have hcent_empty : subsetCenter A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_subsetCenter_iff.mp hp
    have hlt := hlt_half p hp1
    rw [← hsrad_eq] at hlt
    obtain ⟨q, hqA, hq_gt⟩ : ∃ q ∈ A, infEDist p (frontier A) < infEDist q (frontier A) := by
      by_contra hno
      push Not at hno
      exact (subsetSemiRadius_le_iff.mpr hno).not_gt hlt
    exact hq_gt.not_ge (hp2 q hqA)
  exact ⟨hcent_empty, subsetRadius_eq_top_of_center_empty hcent_empty, hsrad_eq⟩

end DisjointUnionErratum

end Papers.arxiv_2406_15772
