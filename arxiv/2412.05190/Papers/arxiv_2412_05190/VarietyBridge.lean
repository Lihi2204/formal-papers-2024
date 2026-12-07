module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v2), https://arxiv.org/abs/2412.05190v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05190.EliminationIdeal
public import Papers.arxiv_2412_05190.FivePointClassification
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Variety Projection and 9 + 24 = 33 Geometric Decomposition

Bridges between the Section 3 algebraic elimination system (`fivePtGenerators`, `elimPoly1..4`,
`thirtyThreePoints` in `EliminationIdeal`) and the geometric classification of Subsection 3.1
(`diceFiveConfigs`, `pentagonCenterConfigs`, `normalized_five_point_classification`):

* **Geometric partition of the 33-point variety (Figures `fig:33p`, `fig:dice5`, `fig:6sets`)**:
  `thirtyThreePoints` equals the disjoint union of the `9` non-base points covered by
  `diceFiveConfigs` and the `24` non-base points covered by `pentagonCenterConfigs` (`9 + 24 = 33`).
* **Real projection of `fivePtGenerators`**: every real zero `v : Fin 7 → ℝ` of
  `fivePtGenerators` projects to `(v 0, v 1)` satisfying `elimPoly1..4 (v 0) (v 1) = 0` and
  `pt (v 0) (v 1) ∈ thirtyThreePoints`; conversely, every point of `thirtyThreePoints` extends to
  a real zero of `fivePtGenerators`.
* **Normalized five-point variety membership**: every point other than `(-1, 0)` and `(1, 0)` in a
  five-point normalized planar isosceles set belongs to `thirtyThreePoints` and vanishes on
  `elimPoly1..4`.

## Main declarations

* `Papers.arxiv_2412_05190.diceFivePoints`
* `Papers.arxiv_2412_05190.pentagonConfigPoints`
* `Papers.arxiv_2412_05190.diceFivePoints_ncard`,
  `Papers.arxiv_2412_05190.pentagonConfigPoints_ncard`,
  `Papers.arxiv_2412_05190.disjoint_diceFivePoints_pentagonConfigPoints`,
  `Papers.arxiv_2412_05190.thirtyThreePoints_eq_diceFivePoints_union_pentagonConfigPoints`
* `Papers.arxiv_2412_05190.elimPoly_of_mem_fivePtIsosceles`,
  `Papers.arxiv_2412_05190.mem_thirtyThreePoints_of_fivePtGenerators_zero`,
  `Papers.arxiv_2412_05190.elimPoly_of_fivePtGenerators_zero`,
  `Papers.arxiv_2412_05190.mem_thirtyThreePoints_iff_exists_fivePtGenerators_zero`

## Source correspondence

* `Erdos91.tex`, Section 3 (lines 107--145) and Subsection 3.1
  (lines 146--177, Figures `fig:33p`, `fig:dice5`, `fig:6sets`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05190

open Set

/-! ### Non-Base Points of the Normalized Five- and Six-Point Families (`9 + 24 = 33`) -/

/-- The `9` points distinct from `(-1, 0)` and `(1, 0)` covered by the five normalized
`\dice{5}` configurations (`diceFiveConfigs`, Figure `fig:dice5`). -/
noncomputable def diceFivePoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ i : Fin 5, diceFiveConfigs i) \ {pt (-1) 0, pt 1 0}

/-- Definitional unfolding of `diceFivePoints`. -/
theorem diceFivePoints_def :
    diceFivePoints = (⋃ i : Fin 5, diceFiveConfigs i) \ {pt (-1) 0, pt 1 0} := by
  rfl

/-- The `24` points distinct from `(-1, 0)` and `(1, 0)` covered by the six normalized
regular-pentagon-with-center configurations (`pentagonCenterConfigs`, Figure `fig:6sets`). -/
noncomputable def pentagonConfigPoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ j : Fin 6, pentagonCenterConfigs j) \ {pt (-1) 0, pt 1 0}

/-- Definitional unfolding of `pentagonConfigPoints`. -/
theorem pentagonConfigPoints_def :
    pentagonConfigPoints = (⋃ j : Fin 6, pentagonCenterConfigs j) \ {pt (-1) 0, pt 1 0} := by
  rfl

private noncomputable def diceFiveNineList : List (EuclideanSpace ℝ (Fin 2)) :=
  [pt (-3) 0, pt (-1) (-2), pt (-1) 2, pt 0 (-1), pt 0 0, pt 0 1, pt 1 (-2), pt 1 2, pt 3 0]

private def ptLexLt' (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

private lemma ptLexLt'_irrefl (p : EuclideanSpace ℝ (Fin 2)) : ¬ ptLexLt' p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

private local instance instTransPtLexLt' : Trans ptLexLt' ptLexLt' ptLexLt' where
  trans
    | Or.inl hpq, Or.inl hqr => Or.inl (lt_trans hpq hqr)
    | Or.inl hpq, Or.inr ⟨hqr0, _⟩ => Or.inl (hqr0 ▸ hpq)
    | Or.inr ⟨hpq0, _⟩, Or.inl hqr => Or.inl (hpq0.symm ▸ hqr)
    | Or.inr ⟨hpq0, hpq1⟩, Or.inr ⟨hqr0, hqr1⟩ => Or.inr ⟨hpq0.trans hqr0, lt_trans hpq1 hqr1⟩

private lemma sqrt_five_sq' : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt_five_pos' : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_five_gt_eleven_fifths' : (11 / 5 : ℝ) < Real.sqrt 5 := by
  nlinarith [sqrt_five_sq', sqrt_five_pos']
private lemma sqrt_five_lt_nine_fourths' : Real.sqrt 5 < 9 / 4 := by
  nlinarith [sqrt_five_sq', sqrt_five_pos']

private lemma diceFiveNineList_nodup : diceFiveNineList.Nodup := by
  have hchain : diceFiveNineList.IsChain ptLexLt' := by
    simp only [diceFiveNineList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inl (by simp only [pt_zero]; norm_num)
    · exact Or.inr ⟨rfl, by simp only [pt_one]; norm_num⟩
    · exact Or.inl (by simp only [pt_zero]; norm_num)
    · exact Or.inr ⟨rfl, by simp only [pt_one]; norm_num⟩
    · exact Or.inr ⟨rfl, by simp only [pt_one]; norm_num⟩
    · exact Or.inl (by simp only [pt_zero]; norm_num)
    · exact Or.inr ⟨rfl, by simp only [pt_one]; norm_num⟩
    · exact Or.inl (by simp only [pt_zero]; norm_num)
  exact hchain.pairwise.imp fun {a b} (hne : ptLexLt' a b) (heq : a = b) ↦
    ptLexLt'_irrefl b (heq ▸ hne)

private lemma diceFivePoints_eq_explicit :
    diceFivePoints =
      {pt 0 0, pt 0 1, pt 0 (-1), pt (-1) 2, pt 1 2, pt (-1) (-2), pt 1 (-2), pt (-3) 0,
        pt 3 0} := by
  ext p
  simp only [diceFivePoints_def, mem_sdiff, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, hnot⟩
    fin_cases i
    · rw [Fin.zero_eta, diceFiveConfigs_zero_eq] at hi
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · simp
      · simp
      · simp
    · rw [show (⟨1, by decide⟩ : Fin 5) = 1 by rfl, diceFiveConfigs_one_eq] at hi
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · simp
      · simp
      · simp
    · rw [show (⟨2, by decide⟩ : Fin 5) = 2 by rfl, diceFiveConfigs_two_eq] at hi
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · simp
      · simp
      · simp
    · rw [show (⟨3, by decide⟩ : Fin 5) = 3 by rfl, diceFiveConfigs_three_eq] at hi
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · simp
      · simp
      · simp
    · rw [show (⟨4, by decide⟩ : Fin 5) = 4 by rfl, diceFiveConfigs_four_eq] at hi
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · simp
      · simp
      · simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, by rw [diceFiveConfigs_zero_eq]; simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨0, by rw [diceFiveConfigs_zero_eq]; simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨0, by rw [diceFiveConfigs_zero_eq]; simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨1, by simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨1, by simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨2, by simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨2, by simp⟩, by simp [pt_inj]⟩
    · exact ⟨⟨3, by simp⟩, by simp [pt_inj]; norm_num⟩
    · exact ⟨⟨4, by simp⟩, by simp [pt_inj]; norm_num⟩

/-- `diceFivePoints` is finite. -/
theorem diceFivePoints_finite : diceFivePoints.Finite := by
  rw [diceFivePoints_eq_explicit]
  repeat' apply Set.Finite.insert
  exact Set.finite_singleton _

/-- `diceFivePoints` has exact cardinality `9` (Subsection 3.1, line 158, Figure `fig:dice5`). -/
theorem diceFivePoints_ncard : diceFivePoints.ncard = 9 := by
  classical
  have hset : diceFivePoints = (diceFiveNineList.toFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    rw [diceFivePoints_eq_explicit, Finset.mem_coe, List.mem_toFinset]
    simp only [diceFiveNineList, mem_insert_iff, mem_singleton_iff, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup diceFiveNineList_nodup]
  rfl

private noncomputable def pentagonTwentyFourList : List (EuclideanSpace ℝ (Fin 2)) :=
  [pt ((-Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt ((-Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt (-(Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt (-(Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt (-(Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt (-(Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt 0 (-Real.sqrt (5 + 2 * Real.sqrt 5)),
    pt 0 (-Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)),
    pt 0 (-Real.sqrt (5 - 2 * Real.sqrt 5)),
    pt 0 (-Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)),
    pt 0 (Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)),
    pt 0 (Real.sqrt (5 - 2 * Real.sqrt 5)),
    pt 0 (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)),
    pt 0 (Real.sqrt (5 + 2 * Real.sqrt 5)),
    pt ((-Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt ((-Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)),
    pt ((Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2))]

private lemma yChainPentagon :
    Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) < Real.sqrt (5 - 2 * Real.sqrt 5) ∧
      Real.sqrt (5 - 2 * Real.sqrt 5) < Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) ∧
      Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) < Real.sqrt (5 + 2 * Real.sqrt 5) := by
  have hlt := sqrt_five_lt_nine_fourths'
  have hgt := sqrt_five_gt_eleven_fifths'
  have hpos := sqrt_five_pos'
  refine ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith), ?_,
    Real.sqrt_lt_sqrt (by positivity) (by linarith)⟩
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

private lemma pentagonTwentyFourList_nodup : pentagonTwentyFourList.Nodup := by
  have hlt := sqrt_five_lt_nine_fourths'
  have hgt := sqrt_five_gt_eleven_fifths'
  have hpos := sqrt_five_pos'
  have hrp : 0 < Real.sqrt ((5 + Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hrm : 0 < Real.sqrt ((5 - Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hqm5 : 0 < Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hy1, hy2, hy3⟩ := yChainPentagon
  have hchain : pentagonTwentyFourList.IsChain ptLexLt' := by
    simp only [pentagonTwentyFourList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    all_goals first
      | (refine Or.inl ?_; simp only [pt_zero]; nlinarith)
      | (refine Or.inr ⟨rfl, ?_⟩; simp only [pt_one]; linarith)
  exact hchain.pairwise.imp fun {a b} (hne : ptLexLt' a b) (heq : a = b) ↦
    ptLexLt'_irrefl b (heq ▸ hne)

private lemma pentagonConfigPoints_iff_list (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ pentagonConfigPoints ↔ p ∈ pentagonTwentyFourList := by
  have hlt := sqrt_five_lt_nine_fourths'
  have hgt := sqrt_five_gt_eleven_fifths'
  have hpos := sqrt_five_pos'
  simp only [pentagonConfigPoints_def, mem_sdiff, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, hnot⟩
    fin_cases j <;> dsimp only at hj
    · rw [Fin.zero_eta, pentagonCenterConfigs_zero_eq] at hj
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      all_goals simp [pentagonTwentyFourList]
    · rw [show (⟨1, by decide⟩ : Fin 6) = 1 by rfl, pentagonCenterConfigs_one_eq] at hj
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      all_goals simp [pentagonTwentyFourList]
    · rw [show (⟨2, by decide⟩ : Fin 6) = 2 by rfl, pentagonCenterConfigs_two_eq] at hj
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      all_goals simp [pentagonTwentyFourList]
    · rw [show (⟨3, by decide⟩ : Fin 6) = 3 by rfl, pentagonCenterConfigs_three_eq] at hj
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      all_goals simp [pentagonTwentyFourList]
    · rw [show (⟨4, by decide⟩ : Fin 6) = 4 by rfl, pentagonCenterConfigs_four_eq] at hj
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      all_goals simp [pentagonTwentyFourList]
    · rw [show (⟨5, by decide⟩ : Fin 6) = 5 by rfl, pentagonCenterConfigs_five_eq] at hj
      simp only [mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      all_goals simp [pentagonTwentyFourList]
  · intro hp
    simp only [pentagonTwentyFourList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨4, by rw [pentagonCenterConfigs_four_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨4, by rw [pentagonCenterConfigs_four_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨1, by rw [pentagonCenterConfigs_one_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨0, by rw [pentagonCenterConfigs_zero_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨2, by rw [pentagonCenterConfigs_two_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨3, by rw [pentagonCenterConfigs_three_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨4, by rw [pentagonCenterConfigs_four_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨4, by rw [pentagonCenterConfigs_four_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨1, by rw [pentagonCenterConfigs_one_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨1, by rw [pentagonCenterConfigs_one_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨3, by rw [pentagonCenterConfigs_three_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨2, by rw [pentagonCenterConfigs_two_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨3, by rw [pentagonCenterConfigs_three_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨2, by rw [pentagonCenterConfigs_two_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨0, by rw [pentagonCenterConfigs_zero_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨0, by rw [pentagonCenterConfigs_zero_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> norm_num at hx⟩
    · exact ⟨⟨5, by rw [pentagonCenterConfigs_five_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨5, by rw [pentagonCenterConfigs_five_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨2, by rw [pentagonCenterConfigs_two_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨3, by rw [pentagonCenterConfigs_three_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨1, by rw [pentagonCenterConfigs_one_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨0, by rw [pentagonCenterConfigs_zero_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨5, by rw [pentagonCenterConfigs_five_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩
    · exact ⟨⟨5, by rw [pentagonCenterConfigs_five_eq]; simp⟩,
        by simp only [pt_inj]; rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> linarith⟩

/-- `pentagonConfigPoints` is finite. -/
theorem pentagonConfigPoints_finite : pentagonConfigPoints.Finite := by
  have hset : pentagonConfigPoints =
      (pentagonTwentyFourList.toFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    rw [pentagonConfigPoints_iff_list, Finset.mem_coe, List.mem_toFinset]
  rw [hset]
  exact Finset.finite_toSet _

/-- `pentagonConfigPoints` has exact cardinality `24` (Subsection 3.1, line 167, Figure
`fig:6sets`). -/
theorem pentagonConfigPoints_ncard : pentagonConfigPoints.ncard = 24 := by
  classical
  have hset : pentagonConfigPoints =
      (pentagonTwentyFourList.toFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    rw [pentagonConfigPoints_iff_list, Finset.mem_coe, List.mem_toFinset]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup pentagonTwentyFourList_nodup]
  rfl

private lemma mem_thirtyThreePoints_iff_coords (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ thirtyThreePoints ↔
      p = pt 0 0 ∨ p = pt 3 0 ∨ p = pt (-3) 0 ∨ p = pt 1 2 ∨ p = pt (-1) 2 ∨
      p = pt 1 (-2) ∨ p = pt (-1) (-2) ∨
      p = pt ((Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt 0 1 ∨ p = pt 0 (-1) ∨
      p = pt 0 (Real.sqrt (5 + 2 * Real.sqrt 5)) ∨
      p = pt 0 (-Real.sqrt (5 + 2 * Real.sqrt 5)) ∨
      p = pt 0 (Real.sqrt (5 - 2 * Real.sqrt 5)) ∨
      p = pt 0 (-Real.sqrt (5 - 2 * Real.sqrt 5)) ∨
      p = pt 0 (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) ∨
      p = pt 0 (-Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) ∨
      p = pt 0 (Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)) ∨
      p = pt 0 (-Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)) := by
  rw [thirtyThreePoints_def, pentagramPlusY_def, pentagramMinusY_def, yAxisOuter_def,
    yAxisInner_def, yAxisScaledOuter_def, yAxisScaledInner_def]
  simp only [mem_insert_iff, mem_singleton_iff,
    show (Real.sqrt 5 + 5) / 2 = (5 + Real.sqrt 5) / 2 by ring,
    show (-Real.sqrt 5 + 5) / 2 = (5 - Real.sqrt 5) / 2 by ring,
    show 2 * Real.sqrt 5 + 5 = 5 + 2 * Real.sqrt 5 by ring,
    show -2 * Real.sqrt 5 + 5 = 5 - 2 * Real.sqrt 5 by ring]

private lemma not_mem_diceX {x : ℝ} (h1 : x ≠ -3) (h2 : x ≠ -1) (h3 : x ≠ 0) (h4 : x ≠ 1)
    (h5 : x ≠ 3) : x ∉ ({-3, -1, 0, 1, 3} : Set ℝ) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The `9` points from `diceFiveConfigs` and the `24` points from `pentagonCenterConfigs` are
pairwise disjoint (Figures `fig:dice5` and `fig:6sets`). -/
theorem disjoint_diceFivePoints_pentagonConfigPoints :
    Disjoint diceFivePoints pentagonConfigPoints := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [diceFivePoints_eq_explicit] at hp1
  rw [pentagonConfigPoints_iff_list] at hp2
  have hlt := sqrt_five_lt_nine_fourths'
  have hgt := sqrt_five_gt_eleven_fifths'
  have hpos := sqrt_five_pos'
  have hsq5 := sqrt_five_sq'
  have hd : p 0 ∈ ({-3, -1, 1, 3} : Set ℝ) ∨ (p 0 = 0 ∧ p 1 ^ 2 ∈ ({0, 1} : Set ℝ)) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [pt_zero, pt_one, mem_insert_iff, mem_singleton_iff]
    · exact Or.inr ⟨trivial, by norm_num⟩
    · exact Or.inr ⟨trivial, by norm_num⟩
    · exact Or.inr ⟨trivial, by norm_num⟩
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
  have hp_not :
      p 0 ∉ ({-3, -1, 0, 1, 3} : Set ℝ) ∨ (p 0 = 0 ∧ p 1 ^ 2 ∉ ({0, 1} : Set ℝ)) := by
    simp only [pentagonTwentyFourList, List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, neg_sq, Real.sq_sqrt (by positivity : 0 ≤ 5 + 2 * Real.sqrt 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, neg_sq, Real.sq_sqrt (by positivity : 0 ≤ (5 + 2 * Real.sqrt 5) / 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, neg_sq, Real.sq_sqrt (by linarith : 0 ≤ 5 - 2 * Real.sqrt 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, neg_sq, Real.sq_sqrt (by linarith : 0 ≤ (5 - 2 * Real.sqrt 5) / 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, Real.sq_sqrt (by linarith : 0 ≤ (5 - 2 * Real.sqrt 5) / 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, Real.sq_sqrt (by linarith : 0 ≤ 5 - 2 * Real.sqrt 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, Real.sq_sqrt (by positivity : 0 ≤ (5 + 2 * Real.sqrt 5) / 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [pt_one, Real.sq_sqrt (by positivity : 0 ≤ 5 + 2 * Real.sqrt 5),
        mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
    · exact Or.inl (not_mem_diceX (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith)
        (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith) (by rw [pt_zero]; linarith))
  rcases hd with hx | ⟨hx0, hy⟩ <;> rcases hp_not with hnot | ⟨hx0', hynot⟩
  · exact hnot (by simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
  · rw [hx0'] at hx; simp only [mem_insert_iff, mem_singleton_iff] at hx; norm_num at hx
  · exact hnot (by simp only [mem_insert_iff, mem_singleton_iff, hx0]; norm_num)
  · exact hynot hy

private lemma mem_pentagonTwentyFourList_iff_union_coords (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ pentagonTwentyFourList ↔
      p = pt ((Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt ((-Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)) ∨
      p = pt 0 (Real.sqrt (5 + 2 * Real.sqrt 5)) ∨
      p = pt 0 (-Real.sqrt (5 + 2 * Real.sqrt 5)) ∨
      p = pt 0 (Real.sqrt (5 - 2 * Real.sqrt 5)) ∨
      p = pt 0 (-Real.sqrt (5 - 2 * Real.sqrt 5)) ∨
      p = pt 0 (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) ∨
      p = pt 0 (-Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) ∨
      p = pt 0 (Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)) ∨
      p = pt 0 (-Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)) := by
  have heq1 : -(Real.sqrt 5 + 1) / 2 = (-Real.sqrt 5 - 1) / 2 := by ring
  have heq2 : -(Real.sqrt 5 - 1) / 2 = (-Real.sqrt 5 + 1) / 2 := by ring
  simp only [pentagonTwentyFourList, List.mem_cons, List.not_mem_nil, or_false, heq1, heq2]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- **Subsection 3.1 / Figures `fig:33p`, `fig:dice5`, `fig:6sets` union decomposition**:
`thirtyThreePoints` decomposes as the disjoint union of the `9` non-base points of `diceFiveConfigs`
and the `24` non-base points of `pentagonCenterConfigs` (`9 + 24 = 33`). -/
theorem thirtyThreePoints_eq_diceFivePoints_union_pentagonConfigPoints :
    thirtyThreePoints = diceFivePoints ∪ pentagonConfigPoints := by
  ext p
  rw [mem_union, mem_thirtyThreePoints_iff_coords, diceFivePoints_eq_explicit,
    pentagonConfigPoints_iff_list, mem_pentagonTwentyFourList_iff_union_coords]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
  · rintro (h | h)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### Section 3 Real-Variety Projection Bridge -/

/-- Every point `p` distinct from `(-1, 0)` and `(1, 0)` in a five-point normalized planar
isosceles set `S'` belongs to `thirtyThreePoints` (Section 3, lines 122--141). -/
theorem mem_thirtyThreePoints_of_mem_fivePtIsosceles {S' : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S'.Finite) (hcard : S'.ncard = 5) (hm1 : pt (-1) 0 ∈ S') (hp1 : pt 1 0 ∈ S')
    (hiso : IsIsoscelesSet S') {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S') (hpm1 : p ≠ pt (-1) 0) (hpp1 : p ≠ pt 1 0) :
    p ∈ thirtyThreePoints := by
  rw [thirtyThreePoints_eq_diceFivePoints_union_pentagonConfigPoints]
  rcases normalized_five_point_classification hfin hcard hm1 hp1 hiso with ⟨i, rfl⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨mem_iUnion.mpr ⟨i, hp⟩, by simp [hpm1, hpp1]⟩
  · exact Or.inr ⟨mem_iUnion.mpr ⟨j, hj hp⟩, by simp [hpm1, hpp1]⟩

/-- Every point `p` distinct from `(-1, 0)` and `(1, 0)` in any finite normalized planar isosceles
set `S'` of cardinality at least `5` belongs to `thirtyThreePoints` and vanishes on the four
elimination ideal generators `elimPoly1..4` (Section 3, lines 112--141). -/
theorem mem_thirtyThreePoints_of_mem_isIsoscelesSet {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S.Finite) (hcard : 5 ≤ S.ncard) (hm1 : pt (-1) 0 ∈ S) (hp1 : pt 1 0 ∈ S)
    (hiso : IsIsoscelesSet S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S) (hpm1 : p ≠ pt (-1) 0) (hpp1 : p ≠ pt 1 0) :
    p ∈ thirtyThreePoints := by
  have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have hT3 : ({pt (-1) 0, pt 1 0, p} : Set _).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hm1p1, hpm1.symm]),
      ncard_insert_of_notMem (by simp [hpp1.symm]), ncard_singleton]
  have hT_sub : ({pt (-1) 0, pt 1 0, p} : Set _) ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hdiff_ge : 2 ≤ (S \ {pt (-1) 0, pt 1 0, p}).ncard := by
    have h1 := ncard_sdiff_add_ncard_of_subset hT_sub hfin
    rw [hT3] at h1
    omega
  obtain ⟨u, hu⟩ :=
    Set.nonempty_of_ncard_ne_zero (by omega : (S \ {pt (-1) 0, pt 1 0, p}).ncard ≠ 0)
  have hdiff2_ne : ((S \ {pt (-1) 0, pt 1 0, p}) \ {u}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hu), ncard_singleton]
    omega
  obtain ⟨v, hv⟩ := hdiff2_ne
  let S' : Set (EuclideanSpace ℝ (Fin 2)) := {pt (-1) 0, pt 1 0, p, u, v}
  have hS'_sub : S' ⊆ S := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    exacts [hm1, hp1, hp, hu.1, hv.1.1]
  have hS'_fin : S'.Finite := hfin.subset hS'_sub
  have hu_ne_m1 : pt (-1) 0 ≠ u := fun h ↦ hu.2 (by simp [h])
  have hu_ne_p1 : pt 1 0 ≠ u := fun h ↦ hu.2 (by simp [h])
  have hu_ne_p : p ≠ u := fun h ↦ hu.2 (by simp [h])
  have hv_ne_m1 : pt (-1) 0 ≠ v := fun h ↦ hv.1.2 (by simp [h])
  have hv_ne_p1 : pt 1 0 ≠ v := fun h ↦ hv.1.2 (by simp [h])
  have hv_ne_p : p ≠ v := fun h ↦ hv.1.2 (by simp [h])
  have huv : u ≠ v := fun h ↦ hv.2 (mem_singleton_iff.mpr h.symm)
  have hS'_card : S'.ncard = 5 := by
    dsimp only [S']
    rw [ncard_insert_of_notMem (by simp [hm1p1, hpm1.symm, hu_ne_m1, hv_ne_m1]),
      ncard_insert_of_notMem (by simp [hpp1.symm, hu_ne_p1, hv_ne_p1]),
      ncard_insert_of_notMem (by simp [hu_ne_p, hv_ne_p]),
      ncard_insert_of_notMem (by simp [huv]), ncard_singleton]
  exact mem_thirtyThreePoints_of_mem_fivePtIsosceles hS'_fin hS'_card (by simp [S']) (by simp [S'])
    (hiso.subset hS'_sub) (by simp [S']) hpm1 hpp1

/-- Every point `p` distinct from `(±1, 0)` in a finite normalized planar isosceles set of
cardinality at least `5` satisfies `elimPoly1..4 (p 0) (p 1) = 0`. -/
theorem elimPoly_of_mem_fivePtIsosceles {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S.Finite) (hcard : 5 ≤ S.ncard) (hm1 : pt (-1) 0 ∈ S) (hp1 : pt 1 0 ∈ S)
    (hiso : IsIsoscelesSet S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S) (hpm1 : p ≠ pt (-1) 0) (hpp1 : p ≠ pt 1 0) :
    elimPoly1 (p 0) (p 1) = 0 ∧ elimPoly2 (p 0) (p 1) = 0 ∧
      elimPoly3 (p 0) (p 1) = 0 ∧ elimPoly4 (p 0) (p 1) = 0 :=
  (mem_thirtyThreePoints_iff_elimPoly p).mp
    (mem_thirtyThreePoints_of_mem_isIsoscelesSet hfin hcard hm1 hp1 hiso hp hpm1 hpp1)

private lemma real_zero_ne_of_fivePtGenerators {v : Fin 7 → ℝ}
    (hv : ∀ f ∈ fivePtGenerators, MvPolynomial.aeval v f = 0) :
    pt (-1) 0 ≠ pt (v 0) (v 1) ∧ pt (-1) 0 ≠ pt (v 2) (v 3) ∧
      pt (-1) 0 ≠ pt (v 4) (v 5) ∧ pt 1 0 ≠ pt (v 0) (v 1) ∧
      pt 1 0 ≠ pt (v 2) (v 3) ∧ pt 1 0 ≠ pt (v 4) (v 5) ∧
      pt (v 0) (v 1) ≠ pt (v 2) (v 3) ∧ pt (v 0) (v 1) ≠ pt (v 4) (v 5) ∧
      pt (v 2) (v 3) ≠ pt (v 4) (v 5) := by
  have hrab := hv fivePtRabinowitsch fivePtRabinowitsch_mem_fivePtGenerators
  rw [aeval_fivePtRabinowitsch] at hrab
  have hprod :
      dist (pt (-1) 0) (pt (v 0) (v 1)) ^ 2 * dist (pt (-1) 0) (pt (v 2) (v 3)) ^ 2 *
        dist (pt (-1) 0) (pt (v 4) (v 5)) ^ 2 * dist (pt 1 0) (pt (v 0) (v 1)) ^ 2 *
        dist (pt 1 0) (pt (v 2) (v 3)) ^ 2 * dist (pt 1 0) (pt (v 4) (v 5)) ^ 2 *
        dist (pt (v 0) (v 1)) (pt (v 2) (v 3)) ^ 2 *
        dist (pt (v 0) (v 1)) (pt (v 4) (v 5)) ^ 2 *
        dist (pt (v 2) (v 3)) (pt (v 4) (v 5)) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub] at hrab
    norm_num at hrab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun h ↦ hprod (by simp [h])

/-- Forward Section 3 real projection: for any common real zero `v : Fin 7 → ℝ` of
`fivePtGenerators`, the point `A₃ = pt (v 0) (v 1)` belongs to `thirtyThreePoints`
(Section 3, lines 107--141). -/
theorem mem_thirtyThreePoints_of_fivePtGenerators_zero {v : Fin 7 → ℝ}
    (hv : ∀ f ∈ fivePtGenerators, MvPolynomial.aeval v f = 0) :
    pt (v 0) (v 1) ∈ thirtyThreePoints := by
  obtain ⟨h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ :=
    real_zero_ne_of_fivePtGenerators hv
  set A₃ := pt (v 0) (v 1)
  set A₄ := pt (v 2) (v 3)
  set A₅ := pt (v 4) (v 5)
  have hvec : ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, v 6] = v := by
    ext i
    fin_cases i <;> rfl
  have hiso : IsIsoscelesSet {pt (-1) 0, pt 1 0, A₃, A₄, A₅} :=
    (isIsoscelesSet_fivePt_iff_exists_zero h13 h14 h15 h23 h24 h25 h34 h35 h45).mpr
      ⟨v 6, fun f hf ↦ by rw [hvec]; exact hv f hf⟩
  have h12 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have hcard : ({pt (-1) 0, pt 1 0, A₃, A₄, A₅} : Set _).ncard = 5 := by
    rw [ncard_insert_of_notMem (by simp [h12, h13, h14, h15]),
      ncard_insert_of_notMem (by simp [h23, h24, h25]),
      ncard_insert_of_notMem (by simp [h34, h35]),
      ncard_insert_of_notMem (by simp [h45]), ncard_singleton]
  have hfin : ({pt (-1) 0, pt 1 0, A₃, A₄, A₅} : Set _).Finite := by
    repeat' apply Set.Finite.insert
    exact Set.finite_singleton _
  exact mem_thirtyThreePoints_of_mem_fivePtIsosceles hfin hcard (by simp) (by simp) hiso
    (by simp) h13.symm h23.symm

/-- Forward Section 3 elimination ideal projection: every common real zero `v : Fin 7 → ℝ` of
`fivePtGenerators` annihilates the four elimination ideal generators `elimPoly1..4` at
`(v 0, v 1)` (Section 3, lines 107--121). -/
theorem elimPoly_of_fivePtGenerators_zero {v : Fin 7 → ℝ}
    (hv : ∀ f ∈ fivePtGenerators, MvPolynomial.aeval v f = 0) :
    elimPoly1 (v 0) (v 1) = 0 ∧ elimPoly2 (v 0) (v 1) = 0 ∧
      elimPoly3 (v 0) (v 1) = 0 ∧ elimPoly4 (v 0) (v 1) = 0 := by
  have hp := (mem_thirtyThreePoints_iff_elimPoly (pt (v 0) (v 1))).mp
    (mem_thirtyThreePoints_of_fivePtGenerators_zero hv)
  simpa only [pt_zero, pt_one] using hp

private lemma exists_fivePtGenerators_zero_of_mem_fivePtConfig
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hcard : S.ncard = 5)
    (hm1 : pt (-1) 0 ∈ S) (hp1 : pt 1 0 ∈ S) (hiso : IsIsoscelesSet S)
    {A₃ : EuclideanSpace ℝ (Fin 2)} (hA₃ : A₃ ∈ S)
    (h13 : pt (-1) 0 ≠ A₃) (h23 : pt 1 0 ≠ A₃) :
    ∃ A₄ A₅ : EuclideanSpace ℝ (Fin 2), ∃ t : ℝ,
      ∀ f ∈ fivePtGenerators,
        MvPolynomial.aeval ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t] f = 0 := by
  have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have hT3 : ({pt (-1) 0, pt 1 0, A₃} : Set _).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hm1p1, h13]),
      ncard_insert_of_notMem (by simp [h23]), ncard_singleton]
  have hT_sub : ({pt (-1) 0, pt 1 0, A₃} : Set _) ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hdiff_card : (S \ {pt (-1) 0, pt 1 0, A₃}).ncard = 2 := by
    have h1 := ncard_sdiff_add_ncard_of_subset hT_sub hfin
    rw [hT3, hcard] at h1
    omega
  obtain ⟨A₄, A₅, h45, hdiff_eq⟩ := Set.ncard_eq_two.mp hdiff_card
  have hS_eq : ({pt (-1) 0, pt 1 0, A₃, A₄, A₅} : Set _) = S := by
    rw [← union_sdiff_cancel hT_sub, hdiff_eq]
    ext x; simp; tauto
  have hnot : ∀ x ∈ ({A₄, A₅} : Set _), ∀ q ∈ ({pt (-1) 0, pt 1 0, A₃} : Set _), q ≠ x :=
    fun x hx q hq h ↦ (hdiff_eq ▸ hx).2 (h ▸ hq)
  have h14 : pt (-1) 0 ≠ A₄ := hnot A₄ (by simp) _ (by simp)
  have h15 : pt (-1) 0 ≠ A₅ := hnot A₅ (by simp) _ (by simp)
  have h24 : pt 1 0 ≠ A₄ := hnot A₄ (by simp) _ (by simp)
  have h25 : pt 1 0 ≠ A₅ := hnot A₅ (by simp) _ (by simp)
  have h34 : A₃ ≠ A₄ := hnot A₄ (by simp) _ (by simp)
  have h35 : A₃ ≠ A₅ := hnot A₅ (by simp) _ (by simp)
  refine ⟨A₄, A₅, (isIsoscelesSet_fivePt_iff_exists_zero h13 h14 h15 h23 h24 h25 h34 h35 h45).mp
    (hS_eq ▸ hiso)⟩

/-- Complete Section 3 real-variety projection equivalence: a point `A₃` belongs to
`thirtyThreePoints` (equivalently `elimPoly1..4 (A₃ 0) (A₃ 1) = 0`) if and only if `A₃` extends
to a real zero `(A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t)` of `fivePtGenerators`
(Section 3, lines 122--145, Subsection 3.1). -/
theorem mem_thirtyThreePoints_iff_exists_fivePtGenerators_zero (A₃ : EuclideanSpace ℝ (Fin 2)) :
    A₃ ∈ thirtyThreePoints ↔
      ∃ A₄ A₅ : EuclideanSpace ℝ (Fin 2), ∃ t : ℝ,
        ∀ f ∈ fivePtGenerators,
          MvPolynomial.aeval ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t] f = 0 := by
  constructor
  · intro hA₃
    have hm1 : pt (-1) 0 ≠ A₃ := fun h ↦ pt_neg_one_zero_notMem_thirtyThreePoints (h ▸ hA₃)
    have hp1 : pt 1 0 ≠ A₃ := fun h ↦ pt_one_zero_notMem_thirtyThreePoints (h ▸ hA₃)
    rw [thirtyThreePoints_eq_diceFivePoints_union_pentagonConfigPoints] at hA₃
    rcases hA₃ with ⟨hmem, _⟩ | ⟨hmem, _⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      have hm1i : pt (-1) 0 ∈ diceFiveConfigs i := by
        fin_cases i
        · rw [Fin.zero_eta, diceFiveConfigs_zero_eq]; simp
        all_goals simp
      have hp1i : pt 1 0 ∈ diceFiveConfigs i := by
        fin_cases i
        · rw [Fin.zero_eta, diceFiveConfigs_zero_eq]; simp
        all_goals simp
      exact exists_fivePtGenerators_zero_of_mem_fivePtConfig (diceFiveConfigs_ncard i)
        hm1i hp1i (isIsoscelesSet_diceFiveConfigs i) hi hm1 hp1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      have hm1j : pt (-1) 0 ∈ pentagonCenterConfigs j := by
        fin_cases j <;> simp
      have hp1j : pt 1 0 ∈ pentagonCenterConfigs j := by
        fin_cases j <;> simp
      have h6 := pentagonCenterConfigs_ncard j
      have hfinj := pentagonCenterConfigs_finite j
      have hT3 : ({pt (-1) 0, pt 1 0, A₃} : Set _).ncard = 3 := by
        have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
        rw [ncard_insert_of_notMem (by simp [hm1p1, hm1]),
          ncard_insert_of_notMem (by simp [hp1]), ncard_singleton]
      have hT_sub : ({pt (-1) 0, pt 1 0, A₃} : Set _) ⊆ pentagonCenterConfigs j := by
        rintro x (rfl | rfl | rfl) <;> assumption
      have hrem_card : (pentagonCenterConfigs j \ {pt (-1) 0, pt 1 0, A₃}).ncard = 3 := by
        have h1 := ncard_sdiff_add_ncard_of_subset hT_sub hfinj
        rw [hT3, h6] at h1
        omega
      obtain ⟨x, _, _, _, _, _, hx_eq⟩ := Set.ncard_eq_three.mp hrem_card
      let S' : Set (EuclideanSpace ℝ (Fin 2)) := pentagonCenterConfigs j \ {x}
      have hx_mem : x ∈ pentagonCenterConfigs j \ {pt (-1) 0, pt 1 0, A₃} := by
        rw [hx_eq]; simp
      have hx_in : x ∈ pentagonCenterConfigs j := hx_mem.1
      have hx_not_T : x ∉ ({pt (-1) 0, pt 1 0, A₃} : Set _) := hx_mem.2
      have hS'_card : S'.ncard = 5 := by
        rw [ncard_sdiff (singleton_subset_iff.mpr hx_in), h6, ncard_singleton]
      have hm1' : pt (-1) 0 ∈ S' :=
        ⟨hm1j, fun h ↦ hx_not_T (by rw [mem_singleton_iff.mp h]; simp)⟩
      have hp1' : pt 1 0 ∈ S' :=
        ⟨hp1j, fun h ↦ hx_not_T (by rw [mem_singleton_iff.mp h]; simp)⟩
      have hA₃' : A₃ ∈ S' :=
        ⟨hj, fun h ↦ hx_not_T (by rw [mem_singleton_iff.mp h]; simp)⟩
      exact exists_fivePtGenerators_zero_of_mem_fivePtConfig hS'_card hm1' hp1'
        ((isIsoscelesSet_pentagonCenterConfigs j).subset sdiff_subset) hA₃' hm1 hp1
  · rintro ⟨A₄, A₅, t, hv⟩
    have hmem := mem_thirtyThreePoints_of_fivePtGenerators_zero hv
    have h0 : ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t] 0 = A₃ 0 := rfl
    have h1 : ![A₃ 0, A₃ 1, A₄ 0, A₄ 1, A₅ 0, A₅ 1, t] 1 = A₃ 1 := rfl
    rwa [h0, h1, ← eq_pt_self A₃] at hmem

end Papers.arxiv_2412_05190
