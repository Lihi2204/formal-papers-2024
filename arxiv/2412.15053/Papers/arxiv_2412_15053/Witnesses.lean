module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.LowerBound
public import Papers.arxiv_2412_15053.PolyTimeAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete non-degenerate joint non-vacuity witnesses

This module constructs explicit rational simple counter-clockwise non-star-shaped polygons
simultaneously satisfying the standing hypotheses of the paper's combinatorial, geometric,
structural, and algorithmic theorems (`IsSimple ℝ`, `IsCCW`, `¬ IsStarShaped`, `8 ≤ n`),
together with both positive and negative instances of `cbgDecisionLanguage`.

## Main definitions

* `Papers.arxiv_2412_15053.witnessHexVerts`: explicit 6-vertex rational vertex list realizing
  `lowerBoundEvenPoly 1` (`optGuardNumber = 2`).
* `Papers.arxiv_2412_15053.witnessDecVerts`: explicit 10-vertex rational vertex list realizing
  `lowerBoundEvenPoly 2` (`optGuardNumber = 4`, `8 ≤ n`).

## Main results

* `Papers.arxiv_2412_15053.witnessHex_mem_cbgDecisionLanguage` and
  `Papers.arxiv_2412_15053.witnessHex_not_mem_cbgDecisionLanguage`: positive and negative
  instances of `cbgDecisionLanguage` on `witnessHexVerts`.
* `Papers.arxiv_2412_15053.witnessDec_joint_nonvacuity`: single non-degenerate 10-vertex
  rational polygon simultaneously inhabiting `8 ≤ n`, `IsSimple ℝ`, `IsCCW`, `¬ IsStarShaped`,
  `optGuardNumber = 4`, and positive/negative `cbgDecisionLanguage` membership.
-/

public section

namespace Papers.arxiv_2412_15053

/-- Explicit 6-vertex rational vertex list realizing `lowerBoundEvenPoly 1`. -/
abbrev witnessHexVerts : List RatPt :=
  [(0, 0), (1, -1), (2, -4), (3, -9), (2, -15 / 4), (1, -3 / 4)]

/-- Explicit 10-vertex rational vertex list realizing `lowerBoundEvenPoly 2`. -/
abbrev witnessDecVerts : List RatPt :=
  [(0, 0), (1, -1), (2, -4), (3, -9), (4, -16), (5, -25),
    (4, -63 / 4), (3, -35 / 4), (2, -15 / 4), (1, -3 / 4)]

theorem ratPolyToPolygon_witnessHexVerts :
    ratPolyToPolygon witnessHexVerts = lowerBoundEvenPoly 1 := by
  change Polygon.mk _ = Polygon.mk _
  congr 1
  funext i
  change (ratPolyToPolygon witnessHexVerts) i = (lowerBoundEvenPoly 1) i
  fin_cases i
  · rw [lowerBoundEvenPoly_apply_lower 1 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply]
  · rw [lowerBoundEvenPoly_apply_lower 1 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply]
  · rw [lowerBoundEvenPoly_apply_lower 1 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_lower 1 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_upper 1 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_upper 1 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num

theorem ratPolyToPolygon_witnessDecVerts :
    ratPolyToPolygon witnessDecVerts = lowerBoundEvenPoly 2 := by
  change Polygon.mk _ = Polygon.mk _
  congr 1
  funext i
  change (ratPolyToPolygon witnessDecVerts) i = (lowerBoundEvenPoly 2) i
  fin_cases i
  · rw [lowerBoundEvenPoly_apply_lower 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply]
  · rw [lowerBoundEvenPoly_apply_lower 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply]
  · rw [lowerBoundEvenPoly_apply_lower 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_lower 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_lower 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_lower 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_upper 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_upper 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_upper 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num
  · rw [lowerBoundEvenPoly_apply_upper 2 (by decide)]
    simp [ratPolyToPolygon_apply, ratToComplex_apply, Complex.ext_iff]; norm_num

theorem witnessHex_isSimple : (ratPolyToPolygon witnessHexVerts).IsSimple ℝ := by
  rw [ratPolyToPolygon_witnessHexVerts]
  exact lowerBoundEvenPoly_isSimple 1 le_rfl

theorem witnessDec_isSimple : (ratPolyToPolygon witnessDecVerts).IsSimple ℝ := by
  rw [ratPolyToPolygon_witnessDecVerts]
  exact lowerBoundEvenPoly_isSimple 2 (by norm_num)

theorem witnessHex_isCCW : IsCCW (ratPolyToPolygon witnessHexVerts) := by
  rw [isCCW_iff_signedArea_pos witnessHex_isSimple, signedArea_eq,
    ratPolyToPolygon_witnessHexVerts]
  have hsum : (∑ i : Fin (4 * 1 + 2), cross (lowerBoundEvenPoly 1 i)
      (lowerBoundEvenPoly 1 (nextVertex i))) =
      cross (lowerBoundEvenPoly 1 0) (lowerBoundEvenPoly 1 1) +
      cross (lowerBoundEvenPoly 1 1) (lowerBoundEvenPoly 1 2) +
      cross (lowerBoundEvenPoly 1 2) (lowerBoundEvenPoly 1 3) +
      cross (lowerBoundEvenPoly 1 3) (lowerBoundEvenPoly 1 4) +
      cross (lowerBoundEvenPoly 1 4) (lowerBoundEvenPoly 1 5) +
      cross (lowerBoundEvenPoly 1 5) (lowerBoundEvenPoly 1 0) := by
    have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    change (∑ i ∈ (Finset.univ : Finset (Fin 6)), _) = _
    rw [huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    have hr0 : nextVertex (0 : Fin 6) = 1 := by decide
    have hr1 : nextVertex (1 : Fin 6) = 2 := by decide
    have hr2 : nextVertex (2 : Fin 6) = 3 := by decide
    have hr3 : nextVertex (3 : Fin 6) = 4 := by decide
    have hr4 : nextVertex (4 : Fin 6) = 5 := by decide
    have hr5 : nextVertex (5 : Fin 6) = 0 := by decide
    rw [hr0, hr1, hr2, hr3, hr4, hr5]
    abel
  change 0 < (1 / 2 : ℝ) * ∑ i : Fin (4 * 1 + 2),
    cross (lowerBoundEvenPoly 1 i) (lowerBoundEvenPoly 1 (nextVertex i))
  rw [hsum]
  have hv0 := lowerBoundEvenPoly_apply_lower 1 (i := (0 : Fin 6)) (by decide)
  have hv1 := lowerBoundEvenPoly_apply_lower 1 (i := (1 : Fin 6)) (by decide)
  have hv2 := lowerBoundEvenPoly_apply_lower 1 (i := (2 : Fin 6)) (by decide)
  have hv3 := lowerBoundEvenPoly_apply_lower 1 (i := (3 : Fin 6)) (by decide)
  have hv4 := lowerBoundEvenPoly_apply_upper 1 (i := (4 : Fin 6)) (by decide)
  have hv5 := lowerBoundEvenPoly_apply_upper 1 (i := (5 : Fin 6)) (by decide)
  rw [hv0, hv1, hv2, hv3, hv4, hv5]
  simp only [cross_eq_re_im]
  norm_num

theorem witnessDec_isCCW : IsCCW (ratPolyToPolygon witnessDecVerts) := by
  rw [isCCW_iff_signedArea_pos witnessDec_isSimple, signedArea_eq,
    ratPolyToPolygon_witnessDecVerts]
  have hsum : (∑ i : Fin (4 * 2 + 2), cross (lowerBoundEvenPoly 2 i)
      (lowerBoundEvenPoly 2 (nextVertex i))) =
      cross (lowerBoundEvenPoly 2 0) (lowerBoundEvenPoly 2 1) +
      cross (lowerBoundEvenPoly 2 1) (lowerBoundEvenPoly 2 2) +
      cross (lowerBoundEvenPoly 2 2) (lowerBoundEvenPoly 2 3) +
      cross (lowerBoundEvenPoly 2 3) (lowerBoundEvenPoly 2 4) +
      cross (lowerBoundEvenPoly 2 4) (lowerBoundEvenPoly 2 5) +
      cross (lowerBoundEvenPoly 2 5) (lowerBoundEvenPoly 2 6) +
      cross (lowerBoundEvenPoly 2 6) (lowerBoundEvenPoly 2 7) +
      cross (lowerBoundEvenPoly 2 7) (lowerBoundEvenPoly 2 8) +
      cross (lowerBoundEvenPoly 2 8) (lowerBoundEvenPoly 2 9) +
      cross (lowerBoundEvenPoly 2 9) (lowerBoundEvenPoly 2 0) := by
    have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    change (∑ i ∈ (Finset.univ : Finset (Fin 10)), _) = _
    rw [huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    have hr0 : nextVertex (0 : Fin 10) = 1 := by decide
    have hr1 : nextVertex (1 : Fin 10) = 2 := by decide
    have hr2 : nextVertex (2 : Fin 10) = 3 := by decide
    have hr3 : nextVertex (3 : Fin 10) = 4 := by decide
    have hr4 : nextVertex (4 : Fin 10) = 5 := by decide
    have hr5 : nextVertex (5 : Fin 10) = 6 := by decide
    have hr6 : nextVertex (6 : Fin 10) = 7 := by decide
    have hr7 : nextVertex (7 : Fin 10) = 8 := by decide
    have hr8 : nextVertex (8 : Fin 10) = 9 := by decide
    have hr9 : nextVertex (9 : Fin 10) = 0 := by decide
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
    abel
  change 0 < (1 / 2 : ℝ) * ∑ i : Fin (4 * 2 + 2),
    cross (lowerBoundEvenPoly 2 i) (lowerBoundEvenPoly 2 (nextVertex i))
  rw [hsum]
  have hv0 := lowerBoundEvenPoly_apply_lower 2 (i := (0 : Fin 10)) (by decide)
  have hv1 := lowerBoundEvenPoly_apply_lower 2 (i := (1 : Fin 10)) (by decide)
  have hv2 := lowerBoundEvenPoly_apply_lower 2 (i := (2 : Fin 10)) (by decide)
  have hv3 := lowerBoundEvenPoly_apply_lower 2 (i := (3 : Fin 10)) (by decide)
  have hv4 := lowerBoundEvenPoly_apply_lower 2 (i := (4 : Fin 10)) (by decide)
  have hv5 := lowerBoundEvenPoly_apply_lower 2 (i := (5 : Fin 10)) (by decide)
  have hv6 := lowerBoundEvenPoly_apply_upper 2 (i := (6 : Fin 10)) (by decide)
  have hv7 := lowerBoundEvenPoly_apply_upper 2 (i := (7 : Fin 10)) (by decide)
  have hv8 := lowerBoundEvenPoly_apply_upper 2 (i := (8 : Fin 10)) (by decide)
  have hv9 := lowerBoundEvenPoly_apply_upper 2 (i := (9 : Fin 10)) (by decide)
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
  simp only [cross_eq_re_im]
  norm_num

theorem witnessHex_optGuardNumber :
    optGuardNumber (ratPolyToPolygon witnessHexVerts) = 2 := by
  rw [ratPolyToPolygon_witnessHexVerts]
  exact lowerBoundEvenPoly_optGuardNumber 1 le_rfl

theorem witnessDec_optGuardNumber :
    optGuardNumber (ratPolyToPolygon witnessDecVerts) = 4 := by
  rw [ratPolyToPolygon_witnessDecVerts]
  exact lowerBoundEvenPoly_optGuardNumber 2 (by norm_num)

private theorem not_isStarShaped_of_two_le_optGuardNumber {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (h2 : 2 ≤ optGuardNumber poly) :
    ¬ IsStarShaped poly := by
  intro hstar
  have h1 : greedyGuardCount poly 0 = 1 :=
    (greedyGuardCount_eq_one_iff_isStarShaped hs 0).mpr hstar
  have hle : optGuardNumber poly ≤ greedyGuardCount poly 0 := (greedy_thr hs 0).1
  omega

theorem witnessHex_not_isStarShaped : ¬ IsStarShaped (ratPolyToPolygon witnessHexVerts) :=
  not_isStarShaped_of_two_le_optGuardNumber witnessHex_isSimple
    (by rw [witnessHex_optGuardNumber])

theorem witnessDec_not_isStarShaped : ¬ IsStarShaped (ratPolyToPolygon witnessDecVerts) :=
  not_isStarShaped_of_two_le_optGuardNumber witnessDec_isSimple
    (by rw [witnessDec_optGuardNumber]; norm_num)

theorem witnessHex_ratOptGuardNumber : ratOptGuardNumber witnessHexVerts = 2 := by
  rw [ratOptGuardNumber_eq witnessHex_isSimple witnessHex_isCCW, witnessHex_optGuardNumber]

theorem witnessHex_mem_cbgDecisionLanguage : (witnessHexVerts, 2) ∈ cbgDecisionLanguage := by
  rw [mem_cbgDecisionLanguage_iff]
  refine ⟨by decide, witnessHex_isSimple, witnessHex_isCCW, ?_⟩
  rw [witnessHex_optGuardNumber]

theorem witnessHex_not_mem_cbgDecisionLanguage : (witnessHexVerts, 1) ∉ cbgDecisionLanguage := by
  rw [mem_cbgDecisionLanguage_iff]
  rintro ⟨_, _, _, hle⟩
  rw [witnessHex_optGuardNumber] at hle
  omega

theorem witnessDec_mem_cbgDecisionLanguage : (witnessDecVerts, 4) ∈ cbgDecisionLanguage := by
  rw [mem_cbgDecisionLanguage_iff]
  refine ⟨by decide, witnessDec_isSimple, witnessDec_isCCW, ?_⟩
  rw [witnessDec_optGuardNumber]

theorem witnessDec_not_mem_cbgDecisionLanguage : (witnessDecVerts, 3) ∉ cbgDecisionLanguage := by
  rw [mem_cbgDecisionLanguage_iff]
  rintro ⟨_, _, _, hle⟩
  rw [witnessDec_optGuardNumber] at hle
  omega

/-- Combined non-degenerate joint non-vacuity witness: `witnessDecVerts` is a 10-vertex simple
CCW non-star-shaped rational polygon (`8 ≤ n`) with exact guard number `4`, simultaneously
inhabiting the hypotheses of Lemma 1, Theorem 1, Lemma 2, Lemma 3, Theorem 2, Corollary 1,
Observation 2, Lemma 4, Lemma 5, Lemmas 6–10, and Theorem 3 (both positive and negative
decision-language instances). -/
theorem witnessDec_joint_nonvacuity :
    8 ≤ witnessDecVerts.length ∧
    (ratPolyToPolygon witnessDecVerts).IsSimple ℝ ∧
    IsCCW (ratPolyToPolygon witnessDecVerts) ∧
    ¬ IsStarShaped (ratPolyToPolygon witnessDecVerts) ∧
    optGuardNumber (ratPolyToPolygon witnessDecVerts) = 4 ∧
    (witnessDecVerts, 4) ∈ cbgDecisionLanguage ∧
    (witnessDecVerts, 3) ∉ cbgDecisionLanguage :=
  ⟨by decide, witnessDec_isSimple, witnessDec_isCCW, witnessDec_not_isStarShaped,
    witnessDec_optGuardNumber, witnessDec_mem_cbgDecisionLanguage,
    witnessDec_not_mem_cbgDecisionLanguage⟩

end Papers.arxiv_2412_15053
