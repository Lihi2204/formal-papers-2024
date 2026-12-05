module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v1), https://arxiv.org/abs/2412.05190v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05190.FivePointClassification
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős's Remark on Problem #91: Uniqueness of the Regular Pentagon

Formalization of Section 5 ("The mysterious remark") of Zoltán Kovács, *A note on Erdős's
mysterious remark* (`arXiv:2412.05190v1`, lines 256--273):

* **Two-distance sets are isosceles** (`IsIsoscelesSet.of_sqDistances_ncard_le_two` and
  `IsIsoscelesSet.of_isDistanceSet_two`): any planar set with at most $2$ distinct pairwise
  distances satisfies `IsIsoscelesSet`.
* **Exact distance counts of the three five-point types** (Section 5, lines 264--270):
  1. `diceFiveSet.IsDistanceSet 3` (squared distances `{1, 2, 4}`).
  2. `(regularPentagonWithCenterSet \ {regularPentagonVertex k}).IsDistanceSet 3` (squared
     distances `{1, (5 - √5)/2, (5 + √5)/2}`).
  3. `regularPentagonSet.IsDistanceSet 2` (squared distances `{(5 - √5)/2, (5 + √5)/2}`).
* **Five-point minimum distinct distance and uniqueness of the regular pentagon**
  (`not_exists_five_point_sqDistances_ncard_le_one` and
  `five_point_two_distance_areSimilar_regularPentagon`): no $5$-point planar set has fewer than $2$
  distinct distances, and every $5$-point planar set with $2$ distinct distances
  (`Set.IsDistanceSet 2`) is similar (`Set.AreSimilar`) to the regular pentagon
  `regularPentagonSet`.

## Main declarations

* `Papers.arxiv_2412_05190.IsIsoscelesSet.of_isDistanceSet_two`
* `Papers.arxiv_2412_05190.diceFiveSet_sqDistances`,
  `Papers.arxiv_2412_05190.isDistanceSet_diceFiveSet`
* `Papers.arxiv_2412_05190.regularPentagonSet_sqDistances`,
  `Papers.arxiv_2412_05190.isDistanceSet_regularPentagonSet`
* `Papers.arxiv_2412_05190.isDistanceSet_regularPentagonWithCenterSet_sdiff_vertex`
* `Papers.arxiv_2412_05190.not_exists_five_point_sqDistances_ncard_le_one`
* `Papers.arxiv_2412_05190.regularPentagonSet_min_sqDistances`
* `Papers.arxiv_2412_05190.five_point_two_distance_areSimilar_regularPentagon`
* `Papers.arxiv_2412_05190.five_point_min_distances_areSimilar_regularPentagon`

## Source correspondence

* `Erdos91.tex`, Section 5 (lines 256--273).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05190

open Set

/-! ### Two-Distance Sets Are Isosceles -/

/-- Any finite planar set with at most `2` distinct pairwise squared distances is an isosceles
point set (Section 5, line 262). -/
theorem IsIsoscelesSet.of_sqDistances_ncard_le_two {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S.Finite) (hcard : S.sqDistances.ncard ≤ 2) : IsIsoscelesSet S :=
  Set.IsIsoscelesSet.of_sqDistances_ncard_le_two hfin hcard

/-- Every planar two-distance set (`Set.IsDistanceSet 2`) is an isosceles point set. -/
theorem IsIsoscelesSet.of_isDistanceSet_two {S : Set (EuclideanSpace ℝ (Fin 2))}
    (h : S.IsDistanceSet 2) : IsIsoscelesSet S :=
  Set.IsIsoscelesSet.of_isDistanceSet_two h

/-! ### Exact Distance Sets of the Three Five-Point Configurations -/

/-- The squared distance set of `diceFiveSet` is `{1, 2, 4}` (corresponding to distances
`1, √2, 2`, or `√2/2, 1, √2` when scaled to unit square side; Section 5, line 264). -/
theorem diceFiveSet_sqDistances : diceFiveSet.sqDistances = ({1, 2, 4} : Set ℝ) := by
  ext r
  simp only [Set.mem_sqDistances_iff, diceFiveSet_def, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | (simp only [dist_pt_sq]; norm_num)
  · rintro (rfl | rfl | rfl)
    · exact ⟨pt 0 0, Or.inr (Or.inr (Or.inl rfl)), pt 1 0, Or.inr (Or.inl rfl),
        by simp [pt_inj], by simp [dist_pt_sq]⟩
    · exact ⟨pt 1 0, Or.inr (Or.inl rfl), pt 0 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        by simp [pt_inj], by simp [dist_pt_sq]; norm_num⟩
    · exact ⟨pt (-1) 0, Or.inl rfl, pt 1 0, Or.inr (Or.inl rfl),
        by simp [pt_inj]; norm_num, by simp [dist_pt_sq]; norm_num⟩

/-- `diceFiveSet` has `3` distinct pairwise distances (`Set.IsDistanceSet 3`). -/
theorem isDistanceSet_diceFiveSet : diceFiveSet.IsDistanceSet 3 := by
  rw [Set.isDistanceSet_def, diceFiveSet_sqDistances]
  refine ⟨diceFiveSet_finite, ?_⟩
  rw [ncard_insert_of_notMem (by norm_num), ncard_insert_of_notMem (by norm_num), ncard_singleton]

private lemma eq_of_sq_eq_of_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma sq_s5' : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pos_s5' : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma lt_s5_3' : Real.sqrt 5 < 3 := by nlinarith [sq_s5', pos_s5']
private lemma sq_rp' : Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)
private lemma sq_rm' : Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 2 = (5 - Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by nlinarith [lt_s5_3', pos_s5'])

private lemma cos_two_pi_div_five' : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [sq_s5']

private lemma sin_two_pi_div_five' :
    Real.sin (2 * Real.pi / 5) = Real.sqrt ((5 + Real.sqrt 5) / 2) / 2 := by
  apply eq_of_sq_eq_of_nonneg'
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])) (by positivity)
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos_two_pi_div_five'] at h1; nlinarith [sq_s5', sq_rp']

private lemma sin_pi_div_five' :
    Real.sin (Real.pi / 5) = Real.sqrt ((5 - Real.sqrt 5) / 2) / 2 := by
  apply eq_of_sq_eq_of_nonneg'
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])) (by positivity)
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at h1; nlinarith [sq_s5', sq_rm']

private lemma regularPentagonVertex_explicit (k : Fin 5) :
    regularPentagonVertex k =
      match k with
      | 0 => pt 1 0
      | 1 => pt ((Real.sqrt 5 - 1) / 4) (Real.sqrt ((5 + Real.sqrt 5) / 2) / 2)
      | 2 => pt ((-Real.sqrt 5 - 1) / 4) (Real.sqrt ((5 - Real.sqrt 5) / 2) / 2)
      | 3 => pt ((-Real.sqrt 5 - 1) / 4) (-Real.sqrt ((5 - Real.sqrt 5) / 2) / 2)
      | 4 => pt ((Real.sqrt 5 - 1) / 4) (-Real.sqrt ((5 + Real.sqrt 5) / 2) / 2) := by
  fin_cases k <;> dsimp only <;> rw [regularPentagonVertex_def]
  · simp
  · rw [show 2 * Real.pi * ((⟨1, by decide⟩ : Fin 5) : ℝ) / 5 = 2 * Real.pi / 5 by norm_num,
      cos_two_pi_div_five', sin_two_pi_div_five']
  · rw [show 2 * Real.pi * ((⟨2, by decide⟩ : Fin 5) : ℝ) / 5 = Real.pi - Real.pi / 5 by
      norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_five, sin_pi_div_five',
      pt_inj]; constructor <;> ring
  · rw [show 2 * Real.pi * ((⟨3, by decide⟩ : Fin 5) : ℝ) / 5 = Real.pi - (-Real.pi / 5) by
      norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, show -Real.pi / 5 = -(Real.pi / 5) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_five, sin_pi_div_five', pt_inj]
    constructor <;> ring
  · rw [show 2 * Real.pi * ((⟨4, by decide⟩ : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 by
      norm_num; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, cos_two_pi_div_five',
      sin_two_pi_div_five', pt_inj]; constructor <;> ring

private noncomputable def pentagonPairSq (i j : Fin 5) : ℝ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => 0
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 0 | 0, 4 =>
      (5 - Real.sqrt 5) / 2
  | _, _ => (5 + Real.sqrt 5) / 2

private lemma dist_regularPentagonVertex_sq (i j : Fin 5) :
    dist (regularPentagonVertex i) (regularPentagonVertex j) ^ 2 = pentagonPairSq i j := by
  have hsq5 := sq_s5'; have hsqp := sq_rp'; have hsqm := sq_rm'
  have hprm : Real.sqrt ((5 + Real.sqrt 5) / 2) * Real.sqrt ((5 - Real.sqrt 5) / 2) =
      Real.sqrt 5 := by
    apply eq_of_sq_eq_of_nonneg' (by positivity) (by positivity)
    rw [mul_pow, hsqp, hsqm]; nlinarith [hsq5]
  rw [regularPentagonVertex_explicit i, regularPentagonVertex_explicit j]
  fin_cases i <;> fin_cases j <;>
    dsimp only [pentagonPairSq] <;>
    simp only [dist_pt_sq] <;>
    first | (norm_num; done) | linarith

/-- The squared distance set of the regular pentagon `regularPentagonSet` is
`{(5 - √5) / 2, (5 + √5) / 2}` (Section 5, line 268). -/
theorem regularPentagonSet_sqDistances :
    regularPentagonSet.sqDistances = ({(5 - Real.sqrt 5) / 2, (5 + Real.sqrt 5) / 2} : Set ℝ) := by
  ext r
  simp only [Set.mem_sqDistances_iff, regularPentagonSet_def, mem_range, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij, rfl⟩
    have hij' : i ≠ j := fun h ↦ hij (congrArg regularPentagonVertex h)
    rw [dist_regularPentagonVertex_sq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij' | simp [pentagonPairSq]
  · rintro (rfl | rfl)
    · refine ⟨regularPentagonVertex 0, ⟨0, rfl⟩, regularPentagonVertex 1, ⟨1, rfl⟩, ?_, ?_⟩
      · intro h
        have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 0) p ^ 2) h
        rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
        change (0 : ℝ) = (5 - Real.sqrt 5) / 2 at hsq
        linarith [lt_s5_3']
      · rw [dist_regularPentagonVertex_sq]; rfl
    · refine ⟨regularPentagonVertex 0, ⟨0, rfl⟩, regularPentagonVertex 2, ⟨2, rfl⟩, ?_, ?_⟩
      · intro h
        have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 0) p ^ 2) h
        rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
        change (0 : ℝ) = (5 + Real.sqrt 5) / 2 at hsq
        linarith [pos_s5']
      · rw [dist_regularPentagonVertex_sq]; rfl

/-- The regular pentagon `regularPentagonSet` is a planar two-distance set
(`Set.IsDistanceSet 2`). -/
theorem isDistanceSet_regularPentagonSet : regularPentagonSet.IsDistanceSet 2 := by
  rw [Set.isDistanceSet_def, regularPentagonSet_sqDistances]
  refine ⟨regularPentagonSet_finite, ?_⟩
  rw [ncard_insert_of_notMem (by simp; linarith [pos_s5']), ncard_singleton]

/-- Deleting any single vertex `regularPentagonVertex k` from `regularPentagonWithCenterSet`
leaves a $5$-point set with `3` distinct pairwise distances (`Set.IsDistanceSet 3`; Section 5,
lines 267--270). -/
theorem isDistanceSet_regularPentagonWithCenterSet_sdiff_vertex (k : Fin 5) :
    (regularPentagonWithCenterSet \ {regularPentagonVertex k}).IsDistanceSet 3 := by
  set S := regularPentagonWithCenterSet \ {regularPentagonVertex k}
  have hpt0 : pt 0 0 = 0 := by ext i; fin_cases i <;> rfl
  have hS_sq : S.sqDistances = ({1, (5 - Real.sqrt 5) / 2, (5 + Real.sqrt 5) / 2} : Set ℝ) := by
    ext r
    simp only [S, regularPentagonWithCenterSet_def, regularPentagonSet_def, Set.mem_sqDistances_iff,
      mem_sdiff, mem_insert_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨rfl | ⟨i, rfl⟩, hxk⟩, y, ⟨rfl | ⟨j, rfl⟩, hyk⟩, hxy, rfl⟩
      · exact absurd rfl hxy
      · rw [hpt0, dist_zero_left, norm_regularPentagonVertex_sq]; exact Or.inl rfl
      · rw [hpt0, dist_zero_right, norm_regularPentagonVertex_sq]; exact Or.inl rfl
      · have hij : i ≠ j := fun h ↦ hxy (congrArg regularPentagonVertex h)
        rw [dist_regularPentagonVertex_sq]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [pentagonPairSq]
    · have hv : ∀ i : Fin 5, i ≠ k → regularPentagonVertex i ≠ regularPentagonVertex k := by
        intro i hik h
        have hsq := congrArg (fun p ↦ dist (regularPentagonVertex i) p ^ 2) h
        rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
        fin_cases i <;> fin_cases k <;> simp only [pentagonPairSq] at hsq <;>
          first | exact absurd rfl hik | linarith [pos_s5', lt_s5_3']
      rintro (rfl | rfl | rfl)
      · have h0_not : pt 0 0 ≠ regularPentagonVertex k := fun h ↦
          pt_zero_notMem_regularPentagonSet ⟨k, h.symm⟩
        have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
        have hk1_not : regularPentagonVertex (k + 1) ≠ regularPentagonVertex k := hv (k + 1) hk1
        refine ⟨pt 0 0, ⟨Or.inl rfl, h0_not⟩,
          regularPentagonVertex (k + 1), ⟨Or.inr ⟨k + 1, rfl⟩, hk1_not⟩,
          fun h ↦ pt_zero_notMem_regularPentagonSet ⟨k + 1, h.symm⟩, ?_⟩
        rw [hpt0, dist_zero_left, norm_regularPentagonVertex_sq]
      · have hk012 : (0 ≠ k ∧ 1 ≠ k) ∨ (1 ≠ k ∧ 2 ≠ k) ∨ (2 ≠ k ∧ 3 ≠ k) := by
          fin_cases k <;> dsimp only <;> decide
        rcases hk012 with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h3⟩
        · refine ⟨regularPentagonVertex 0, ⟨Or.inr ⟨0, rfl⟩, hv 0 h0⟩,
            regularPentagonVertex 1, ⟨Or.inr ⟨1, rfl⟩, hv 1 h1⟩, ?_, ?_⟩
          · intro h
            have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 0) p ^ 2) h
            rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
            change (0 : ℝ) = (5 - Real.sqrt 5) / 2 at hsq; linarith [lt_s5_3']
          · rw [dist_regularPentagonVertex_sq]; rfl
        · refine ⟨regularPentagonVertex 1, ⟨Or.inr ⟨1, rfl⟩, hv 1 h1⟩,
            regularPentagonVertex 2, ⟨Or.inr ⟨2, rfl⟩, hv 2 h2⟩, ?_, ?_⟩
          · intro h
            have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 1) p ^ 2) h
            rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
            change (0 : ℝ) = (5 - Real.sqrt 5) / 2 at hsq; linarith [lt_s5_3']
          · rw [dist_regularPentagonVertex_sq]; rfl
        · refine ⟨regularPentagonVertex 2, ⟨Or.inr ⟨2, rfl⟩, hv 2 h2⟩,
            regularPentagonVertex 3, ⟨Or.inr ⟨3, rfl⟩, hv 3 h3⟩, ?_, ?_⟩
          · intro h
            have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 2) p ^ 2) h
            rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
            change (0 : ℝ) = (5 - Real.sqrt 5) / 2 at hsq; linarith [lt_s5_3']
          · rw [dist_regularPentagonVertex_sq]; rfl
      · have hk0213 : (0 ≠ k ∧ 2 ≠ k) ∨ (1 ≠ k ∧ 3 ≠ k) := by
          fin_cases k <;> dsimp only <;> decide
        refine Or.elim hk0213 ?_ ?_
        · rintro ⟨h0, h2⟩
          refine ⟨regularPentagonVertex 0, ⟨Or.inr ⟨0, rfl⟩, hv 0 h0⟩,
            regularPentagonVertex 2, ⟨Or.inr ⟨2, rfl⟩, hv 2 h2⟩, ?_, ?_⟩
          · intro h
            have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 0) p ^ 2) h
            rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
            change (0 : ℝ) = (5 + Real.sqrt 5) / 2 at hsq; linarith [pos_s5']
          · rw [dist_regularPentagonVertex_sq]; rfl
        · rintro ⟨h1, h3⟩
          refine ⟨regularPentagonVertex 1, ⟨Or.inr ⟨1, rfl⟩, hv 1 h1⟩,
            regularPentagonVertex 3, ⟨Or.inr ⟨3, rfl⟩, hv 3 h3⟩, ?_, ?_⟩
          · intro h
            have hsq := congrArg (fun p ↦ dist (regularPentagonVertex 1) p ^ 2) h
            rw [dist_self, zero_pow two_ne_zero, dist_regularPentagonVertex_sq] at hsq
            change (0 : ℝ) = (5 + Real.sqrt 5) / 2 at hsq; linarith [pos_s5']
          · rw [dist_regularPentagonVertex_sq]; rfl
  rw [Set.isDistanceSet_def, hS_sq]
  refine ⟨regularPentagonWithCenterSet_finite.sdiff, ?_⟩
  rw [ncard_insert_of_notMem (by simp; constructor <;> linarith [pos_s5', lt_s5_3']),
    ncard_insert_of_notMem (by simp; linarith [pos_s5']), ncard_singleton]

/-! ### Erdős's Remark on Problem #91: Minimum Distinct Distances for Five Points -/

private lemma five_point_isosceles_cases {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : B.Finite) (hcard : B.ncard = 5) (hiso : IsIsoscelesSet B) :
    B.AreSimilar diceFiveSet ∨ B.AreSimilar regularPentagonSet ∨
      ∃ k : Fin 5, B.AreSimilar (regularPentagonWithCenterSet \ {regularPentagonVertex k}) := by
  obtain ⟨u₁, hu₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
  have hne2 : (B \ {u₁}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hu₁), hcard, ncard_singleton]
    omega
  obtain ⟨u₂, hu₂, hu₂1⟩ := hne2
  have hne : u₁ ≠ u₂ := fun h ↦ hu₂1 (mem_singleton_iff.mpr h.symm)
  obtain ⟨B', hsim, hm1, hp1⟩ := exists_similar_normalized_pair hu₁ hu₂ hne
  have hfin' : B'.Finite := by
    have : Finite B := hfin
    obtain ⟨e, -, -, -⟩ := hsim
    exact Finite.of_equiv B e
  have hcard' : B'.ncard = 5 := hsim.ncard_eq.symm.trans hcard
  rcases normalized_five_point_classification hfin' hcard' hm1 hp1 (hiso.of_areSimilar hsim) with
    ⟨i, rfl⟩ | ⟨j, hsub⟩
  · exact Or.inl (hsim.trans (areSimilar_diceFiveConfigs i))
  · obtain ⟨e, r, hr, hdist⟩ := areSimilar_pentagonCenterConfigs j
    let g : B' → EuclideanSpace ℝ (Fin 2) := fun b ↦ (e ⟨b.1, hsub b.2⟩ : EuclideanSpace ℝ (Fin 2))
    have hg_inj : Function.Injective g := fun a b h ↦ by
      have h1 : e ⟨a.1, hsub a.2⟩ = e ⟨b.1, hsub b.2⟩ := Subtype.ext h
      have h2 : (⟨a.1, hsub a.2⟩ : pentagonCenterConfigs j) = ⟨b.1, hsub b.2⟩ := e.injective h1
      exact Subtype.ext (congrArg (Subtype.val : pentagonCenterConfigs j → _) h2)
    let T : Set (EuclideanSpace ℝ (Fin 2)) := Set.range g
    have hT_sub : T ⊆ regularPentagonWithCenterSet := by
      rintro _ ⟨b, rfl⟩
      exact (e ⟨b.1, hsub b.2⟩).2
    have hsim_T : B'.AreSimilar T := by
      refine ⟨Equiv.ofInjective g hg_inj, r, hr, fun a b ↦ ?_⟩
      exact hdist ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩
    have hT_card : T.ncard = 5 := hsim_T.ncard_eq.symm.trans hcard'
    have h6 : regularPentagonWithCenterSet.ncard = 6 :=
      (areSimilar_pentagonCenterConfigs 4).symm.ncard_eq.trans (pentagonCenterConfigs_ncard 4)
    have hdiff_card : (regularPentagonWithCenterSet \ T).ncard = 1 := by
      have h1 := ncard_sdiff_add_ncard_of_subset hT_sub regularPentagonWithCenterSet_finite
      rw [hT_card, h6] at h1
      omega
    obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hx_mem : x ∈ regularPentagonWithCenterSet := (hx_eq ▸ mem_singleton x).1
    have hT_eq : T = regularPentagonWithCenterSet \ {x} := by
      rw [← hx_eq, Set.sdiff_sdiff_right_self, inf_eq_right.mpr hT_sub]
    simp only [regularPentagonWithCenterSet_def, regularPentagonSet_def, mem_insert_iff,
      mem_range] at hx_mem
    rcases hx_mem with rfl | ⟨k, rfl⟩
    · right; left
      have hT_pent : T = regularPentagonSet := by
        rw [hT_eq, regularPentagonWithCenterSet_def, insert_sdiff_self_of_notMem
          pt_zero_notMem_regularPentagonSet]
      exact hsim.trans (hT_pent ▸ hsim_T)
    · right; right
      exact ⟨k, hsim.trans (hT_eq ▸ hsim_T)⟩

/-- No $5$-point subset of $\mathbb{R}^2$ has at most $1$ distinct pairwise distance
(Section 5, lines 260--272). -/
theorem not_exists_five_point_sqDistances_ncard_le_one :
    ¬ ∃ B : Set (EuclideanSpace ℝ (Fin 2)),
      B.Finite ∧ B.ncard = 5 ∧ B.sqDistances.ncard ≤ 1 := by
  rintro ⟨B, hfin, hcard, hle1⟩
  have hiso : IsIsoscelesSet B := IsIsoscelesSet.of_sqDistances_ncard_le_two hfin (by omega)
  rcases five_point_isosceles_cases hfin hcard hiso with hsim | hsim | ⟨k, hsim⟩
  · have h3 := (isDistanceSet_diceFiveSet.of_areSimilar hsim.symm).ncard_sqDistances
    omega
  · have h2 := (isDistanceSet_regularPentagonSet.of_areSimilar hsim.symm).ncard_sqDistances
    omega
  · have h3 :=
      ((isDistanceSet_regularPentagonWithCenterSet_sdiff_vertex k).of_areSimilar
        hsim.symm).ncard_sqDistances
    omega

/-- **Main Theorem 3 (Erdős's remark on Problem #91)** (Section 5, lines 258--272):
every $5$-point subset $B \subset \mathbb{R}^2$ with $2$ distinct pairwise distances
(`Set.IsDistanceSet 2`) is similar (`Set.AreSimilar`) to the regular pentagon
`regularPentagonSet`. -/
theorem five_point_two_distance_areSimilar_regularPentagon
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hfin : B.Finite) (hcard : B.ncard = 5)
    (hdist2 : B.IsDistanceSet 2) :
    B.AreSimilar regularPentagonSet := by
  have hiso : IsIsoscelesSet B := IsIsoscelesSet.of_isDistanceSet_two hdist2
  rcases five_point_isosceles_cases hfin hcard hiso with hsim | hsim | ⟨k, hsim⟩
  · have h3 := (isDistanceSet_diceFiveSet.of_areSimilar hsim.symm).ncard_sqDistances
    have h2 := hdist2.ncard_sqDistances
    omega
  · exact hsim
  · have h3 :=
      ((isDistanceSet_regularPentagonWithCenterSet_sdiff_vertex k).of_areSimilar
        hsim.symm).ncard_sqDistances
    have h2 := hdist2.ncard_sqDistances
    omega

/-- The regular pentagon `regularPentagonSet` achieves the minimum possible number (`2`) of
distinct pairwise squared distances among all $5$-point planar sets, witnessing non-vacuity of
`five_point_min_distances_areSimilar_regularPentagon`. -/
theorem regularPentagonSet_min_sqDistances :
    ∀ A : Set (EuclideanSpace ℝ (Fin 2)), A.Finite → A.ncard = 5 →
      regularPentagonSet.sqDistances.ncard ≤ A.sqDistances.ncard := by
  intro A hfin hcard
  rw [isDistanceSet_regularPentagonSet.ncard_sqDistances]
  by_contra hlt
  exact not_exists_five_point_sqDistances_ncard_le_one ⟨A, hfin, hcard, by omega⟩

/-- Any $5$-point planar set `B` that achieves no more distinct pairwise squared distances than
every other $5$-point planar set (equivalently, `B.sqDistances.ncard ≤ 2`) is similar
(`Set.AreSimilar`) to `regularPentagonSet` (Section 5, lines 259--272). -/
theorem five_point_min_distances_areSimilar_regularPentagon
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hfin : B.Finite) (hcard : B.ncard = 5)
    (hmin : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), A.Finite → A.ncard = 5 →
      B.sqDistances.ncard ≤ A.sqDistances.ncard) :
    B.AreSimilar regularPentagonSet := by
  have hle2 : B.sqDistances.ncard ≤ 2 := by
    have h := hmin regularPentagonSet regularPentagonSet_finite regularPentagonSet_ncard
    rwa [isDistanceSet_regularPentagonSet.ncard_sqDistances] at h
  have hgt1 : 1 < B.sqDistances.ncard := by
    by_contra hle1
    exact not_exists_five_point_sqDistances_ncard_le_one ⟨B, hfin, hcard, by omega⟩
  have hdist2 : B.IsDistanceSet 2 := (Set.isDistanceSet_def B 2).mpr ⟨hfin, by omega⟩
  exact five_point_two_distance_areSimilar_regularPentagon hfin hcard hdist2

end Papers.arxiv_2412_05190
