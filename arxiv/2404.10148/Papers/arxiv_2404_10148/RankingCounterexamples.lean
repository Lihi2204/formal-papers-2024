module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v1), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2404_10148.Defs
public import TauCeti.Probability.Distributions.StudentT.Basic

import Papers.arxiv_2404_10148.GraphProjection
import Papers.arxiv_2404_10148.Ranking

/-!
# Ranking Strict-Inequality Counterexamples (`K_{1,q} ⊔ K_2`) and Joint Non-Vacuity Witness

Formalizes the sharpness refutations on `K_{1,q} ⊔ K_2` showing that strict `>` in
`cor:relVarianceTIssue`, `cor:RelevanceT`, `cor:rankingVarianceAIssue`, and `cor:RelevanceA`
of `arXiv:2404.10148v1` fails (with equality attained), together with a simultaneous non-vacuity
witness for the graph and ranking hypotheses across §2, §3, and Appendix §B.

## Main declarations

* `Papers.«arxiv-2404.10148».starDisjointEdgeGraph`, `starDisjointEdgeMatrix`:
  the graph `K_{1,q} ⊔ K_2` on `Fin (q + 3)` and its adjacency matrix.
* `Papers.«arxiv-2404.10148».starDisjointEdgeGraph_equality_witness`:
  exact computation showing `γ = 1` and equality in both the standard-deviation lower bounds and
  Student-$t$ flip probabilities for both `P = T` and `P = A`.
* `Papers.«arxiv-2404.10148».cor_relVarianceTIssue_strict_counterexample`,
  `cor_RelevanceT_strict_counterexample`, `cor_rankingVarianceAIssue_strict_counterexample`,
  `cor_RelevanceA_strict_counterexample`: refutations of the literal strict `>` claims.
* `Papers.«arxiv-2404.10148».joint_nonvacuity_witness`: simultaneous witness inhabiting all
  graph degree, relevance, and cardinality hypotheses.
-/

public section

namespace Papers.arxiv_2404_10148

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped RealInnerProductSpace

/-- Disjoint union `K_{1,q} ⊔ K_2` on `Fin (q + 3)`: vertex `0` is the star center (`deg = q`),
vertices `1..q` are star leaves (`deg = 1`), and `{q + 1, q + 2}` is an isolated edge
(`deg = 1`). -/
def starDisjointEdgeGraph (q : ℕ) : SimpleGraph (Fin (q + 3)) where
  Adj i j := (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ q) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ q) ∨
    (i.1 = q + 1 ∧ j.1 = q + 2) ∨ (i.1 = q + 2 ∧ j.1 = q + 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h <;> omega⟩

/-- Adjacency matrix of `starDisjointEdgeGraph q` on `Fin (q + 3)`. -/
def starDisjointEdgeMatrix (q : ℕ) : Matrix (Fin (q + 3)) (Fin (q + 3)) ℕ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ q) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ q) ∨
      (i.1 = q + 1 ∧ j.1 = q + 2) ∨ (i.1 = q + 2 ∧ j.1 = q + 1) then 1 else 0

private lemma starDisjointEdgeMatrix_zero_apply (q : ℕ) (w : Fin (q + 3)) :
    starDisjointEdgeMatrix q ⟨0, by omega⟩ w = if 1 ≤ w.1 ∧ w.1 ≤ q then 1 else 0 := by
  simp only [starDisjointEdgeMatrix, Matrix.of_apply]
  by_cases hw : 1 ≤ w.1 ∧ w.1 ≤ q
  · simp [hw]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_right_iff]
    intro h; exfalso
    rcases h with ⟨_, h'⟩ | ⟨_, h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact hw h'
    all_goals omega

private lemma starDisjointEdgeMatrix_qp1_apply (q : ℕ) (w : Fin (q + 3)) :
    starDisjointEdgeMatrix q ⟨q + 1, by omega⟩ w = if w.1 = q + 2 then 1 else 0 := by
  simp only [starDisjointEdgeMatrix, Matrix.of_apply]
  by_cases hw : w.1 = q + 2
  · simp [hw]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_right_iff]
    intro h; exfalso
    rcases h with ⟨h', _⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨h', _⟩
    · omega
    · omega
    · exact hw h'
    · omega

private lemma starDisjointEdgeMatrix_deg_zero (q : ℕ) :
    adjDegree (starDisjointEdgeMatrix q) ⟨0, by omega⟩ = q := by
  rw [adjDegree_def]
  simp_rw [starDisjointEdgeMatrix_zero_apply]
  rw [Finset.sum_boole, Nat.cast_id]
  let f : Fin q → Fin (q + 3) := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext (by
    have := congrArg Fin.val hij; dsimp [f] at this; omega)
  have hfilt : (Finset.univ.filter fun j : Fin (q + 3) ↦ 1 ≤ j.1 ∧ j.1 ≤ q) =
      Finset.univ.image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, hq⟩
      exact ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨i, rfl⟩
      dsimp [f]; omega
  rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma starDisjointEdgeMatrix_twoHop_zero (q : ℕ) :
    twoHopConn (starDisjointEdgeMatrix q) ⟨0, by omega⟩ ⟨0, by omega⟩ = q := by
  rw [twoHopConn_def]
  simp_rw [starDisjointEdgeMatrix_zero_apply]
  calc ∑ w : Fin (q + 3),
      (if 1 ≤ w.1 ∧ w.1 ≤ q then 1 else 0) * (if 1 ≤ w.1 ∧ w.1 ≤ q then 1 else 0)
      = ∑ w : Fin (q + 3), if 1 ≤ w.1 ∧ w.1 ≤ q then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> rfl
    _ = adjDegree (starDisjointEdgeMatrix q) ⟨0, by omega⟩ := by
          rw [adjDegree_def]; simp_rw [starDisjointEdgeMatrix_zero_apply]
    _ = q := starDisjointEdgeMatrix_deg_zero q

private lemma starDisjointEdgeMatrix_deg_qp1 (q : ℕ) :
    adjDegree (starDisjointEdgeMatrix q) ⟨q + 1, by omega⟩ = 1 := by
  rw [adjDegree_def]
  simp_rw [starDisjointEdgeMatrix_qp1_apply]
  rw [Finset.sum_eq_single ⟨q + 2, by omega⟩]
  · simp
  · intro w _ hw
    split_ifs with h
    · exact absurd (Fin.ext h) hw
    · rfl
  · simp

private lemma starDisjointEdgeMatrix_twoHop_qp1 (q : ℕ) :
    twoHopConn (starDisjointEdgeMatrix q) ⟨q + 1, by omega⟩ ⟨q + 1, by omega⟩ = 1 := by
  rw [twoHopConn_def]
  simp_rw [starDisjointEdgeMatrix_qp1_apply]
  rw [Finset.sum_eq_single ⟨q + 2, by omega⟩]
  · simp
  · intro w _ hw
    split_ifs with h
    · exact absurd (Fin.ext h) hw
    · norm_num
  · simp

private lemma starDisjointEdgeMatrix_twoHop_zero_qp1 (q : ℕ) :
    twoHopConn (starDisjointEdgeMatrix q) ⟨0, by omega⟩ ⟨q + 1, by omega⟩ = 0 := by
  rw [twoHopConn_def, Finset.sum_eq_zero]
  intro w _
  rw [starDisjointEdgeMatrix_zero_apply, starDisjointEdgeMatrix_qp1_apply]
  split_ifs with h1 h2
  · exfalso; omega
  · simp
  · simp
  · simp

private lemma starDisjointEdgeMatrix_all_pos_deg {q : ℕ} (hq : 1 ≤ q) (w : Fin (q + 3)) :
    0 < adjDegree (starDisjointEdgeMatrix q) w := by
  classical
  have heq : starDisjointEdgeMatrix q = (starDisjointEdgeGraph q).adjMatrix ℕ := by
    ext i j
    simp [starDisjointEdgeMatrix, starDisjointEdgeGraph, SimpleGraph.adjMatrix_apply]
  rw [heq, adjDegree_simpleGraph, SimpleGraph.degree_pos_iff_exists_adj]
  rcases Nat.lt_trichotomy w.1 0 with h | h0 | hpos
  · omega
  · exact ⟨⟨1, by omega⟩, Or.inl ⟨h0, le_rfl, hq⟩⟩
  · by_cases hwq : w.1 ≤ q
    · exact ⟨⟨0, by omega⟩, Or.inr (Or.inl ⟨rfl, hpos, hwq⟩)⟩
    · by_cases hw1 : w.1 = q + 1
      · exact ⟨⟨q + 2, by omega⟩, Or.inr (Or.inr (Or.inl ⟨hw1, rfl⟩))⟩
      · have hw2 : w.1 = q + 2 := by omega
        exact ⟨⟨q + 1, by omega⟩, Or.inr (Or.inr (Or.inr ⟨hw2, rfl⟩))⟩

private lemma starDisjointEdgeMatrix_gamma (q : ℕ) :
    graphGamma (starDisjointEdgeMatrix q) = 1 := by
  classical
  have heq : starDisjointEdgeMatrix q = (starDisjointEdgeGraph q).adjMatrix ℕ := by
    ext i j
    simp [starDisjointEdgeMatrix, starDisjointEdgeGraph, SimpleGraph.adjMatrix_apply]
  rw [heq]
  exact graphGamma_simpleGraph (starDisjointEdgeGraph q)
    ⟨⟨q + 1, by omega⟩, by
      rw [← adjDegree_simpleGraph, ← heq, starDisjointEdgeMatrix_deg_qp1]
      exact zero_lt_one⟩

private lemma cosineSimilarity_sub_ne_one_of_inner_zero' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ⟪x, y⟫ = 0) :
    cosineSimilarity x (x - y) ≠ 1 := by
  intro h1
  have hdiff : x - y ≠ 0 := fun h ↦ by
    have heq : x = y := sub_eq_zero.mp h
    rw [← heq, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hxy
    exact hx hxy
  obtain ⟨α, hα, heq⟩ := (cosineSimilarity_eq_one_iff hx hdiff).mp h1
  have hzero : α * ‖y‖ ^ 2 = 0 := by
    calc α * ‖y‖ ^ 2
        = α * ⟪y, y⟫ := by rw [real_inner_self_eq_norm_sq]
      _ = ⟪x, y⟫ - α * (⟪x, y⟫ - ⟪y, y⟫) := by rw [hxy]; ring
      _ = ⟪x - α • (x - y), y⟫ := by
        rw [inner_sub_left, inner_smul_left, conj_trivial, inner_sub_left]
      _ = 0 := by rw [← heq, sub_self, inner_zero_left]
  rcases mul_eq_zero.mp hzero with hα0 | hy0
  · exact hα.ne' hα0
  · exact hy (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0))

/-- **Sharpness counterexample on `K_{1,q} ⊔ K_2`**: refutes the strict `>` variance claims in
`cor:relVarianceTIssue` and `cor:rankingVarianceAIssue`, and the strict `>` flip probability
bounds in `cor:RelevanceT` and `cor:RelevanceA`. -/
theorem starDisjointEdgeGraph_equality_witness {q : ℕ} (hq : 1 ≤ q) :
    let A := starDisjointEdgeMatrix q
    let u : Fin (q + 3) := ⟨0, by omega⟩
    let v : Fin (q + 3) := ⟨q + 1, by omega⟩
    (∀ w : Fin (q + 3), 0 < adjDegree A w) ∧
      u ∈ highDegreeSet A 1 q ∧
      v ∈ lowDegreeSet A 1 ∧
      graphGamma A = 1 ∧
      0 < nodeRelevance (transitionMatrix A) u u ∧
      nodeRelevance (transitionMatrix A) u v = 0 ∧
      0 < nodeRelevance (A.map Nat.cast) v v ∧
      nodeRelevance (A.map Nat.cast) v u = 0 ∧
      graphGamma A / (adjDegree A u : ℝ) =
        √((1 : ℝ) / (q : ℝ) *
          ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
              ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
            ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2)) ∧
      graphGamma A * (adjDegree A v : ℝ) =
        √(((twoHopConn A v v : ℝ) * (twoHopConn A u u : ℝ) + (twoHopConn A v u : ℝ) ^ 2) /
          (q : ℝ)) ∧
      (jlGaussianMatrixMeasure q (Fintype.card (Fin (q + 3)))).real
          {Q | rpNodeRelevance (transitionMatrix A) Q u u <
            rpNodeRelevance (transitionMatrix A) Q u v} =
        (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) ∧
      (jlGaussianMatrixMeasure q (Fintype.card (Fin (q + 3)))).real
          {Q | rpNodeRelevance (A.map Nat.cast) Q v v <
            rpNodeRelevance (A.map Nat.cast) Q v u} =
        (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) := by
  intro A u v
  have hγ : graphGamma A = 1 := starDisjointEdgeMatrix_gamma q
  have hdu : adjDegree A u = q := starDisjointEdgeMatrix_deg_zero q
  have hdv : adjDegree A v = 1 := starDisjointEdgeMatrix_deg_qp1 q
  have huu : twoHopConn A u u = q := starDisjointEdgeMatrix_twoHop_zero q
  have hvv : twoHopConn A v v = 1 := starDisjointEdgeMatrix_twoHop_qp1 q
  have huv : twoHopConn A u v = 0 := starDisjointEdgeMatrix_twoHop_zero_qp1 q
  have hvu : twoHopConn A v u = 0 := by rw [twoHopConn_comm, huv]
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have hu_mem : u ∈ highDegreeSet A 1 q := by
    rw [mem_highDegreeSet_iff, hγ, hdu]; norm_num
  have hv_mem : v ∈ lowDegreeSet A 1 := by
    rw [mem_lowDegreeSet_iff, hdv]; norm_num
  have hrelT_uu : 0 < nodeRelevance (transitionMatrix A) u u := by
    rw [(propo_relTIneq A u u).1, huu, hdu]; positivity
  have hrelT_uv : nodeRelevance (transitionMatrix A) u v = 0 := by
    rw [(propo_relTIneq A u v).1, huv]; simp
  have hrelA_vv : 0 < nodeRelevance (A.map Nat.cast) v v := by
    rw [(propo_relAIneq A v v).1, hvv]; norm_num
  have hrelA_vu : nodeRelevance (A.map Nat.cast) v u = 0 := by
    rw [(propo_relAIneq A v u).1, hvu]; simp
  have heq_stdT : graphGamma A / (adjDegree A u : ℝ) =
      √((1 : ℝ) / (q : ℝ) *
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
          ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2)) := by
    rw [hγ, hdu, hdv, huu, hvv, huv, Nat.cast_zero, Nat.cast_one]
    have hsimp : (1 : ℝ) / (q : ℝ) *
        ((q : ℝ) * 1 / ((q : ℝ) ^ 2 * 1 ^ 2) + (0 / ((q : ℝ) * 1)) ^ 2) =
        (1 / (q : ℝ)) ^ 2 := by
      field_simp [hqR.ne']; ring
    rw [hsimp, Real.sqrt_sq (by positivity)]
  have heq_stdA : graphGamma A * (adjDegree A v : ℝ) =
      √(((twoHopConn A v v : ℝ) * (twoHopConn A u u : ℝ) + (twoHopConn A v u : ℝ) ^ 2) /
        (q : ℝ)) := by
    rw [hγ, hdv, hvv, huu, hvu, Nat.cast_zero, Nat.cast_one]
    have hsimp : (1 * (q : ℝ) + 0 ^ 2) / (q : ℝ) = 1 := by
      simp [hqR.ne']
    rw [hsimp]; norm_num
  have horthoT : ⟪rowVecT A u, rowVecT A v⟫ = 0 := by
    simpa only [nodeRelevance_def, ← rowVecT_def, real_inner_comm] using hrelT_uv
  have hflipT : (jlGaussianMatrixMeasure q (Fintype.card (Fin (q + 3)))).real
      {Q | rpNodeRelevance (transitionMatrix A) Q u u <
        rpNodeRelevance (transitionMatrix A) Q u v} =
      (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) := by
    have hTu : rowVecT A u ≠ 0 := rowVecT_ne_zero (hdu.symm ▸ hqpos)
    have hTv : rowVecT A v ≠ 0 := rowVecT_ne_zero (hdv.symm ▸ zero_lt_one)
    have hc := cosineSimilarity_sub_ne_one_of_inner_zero' hTu hTv horthoT
    rw [rowVecT_def, rowVecT_def] at hc
    have hfl := thm_flip hq (transitionMatrix A) (hrelT_uv.symm ▸ hrelT_uu) hc
    have hcalc : cosineSimilarity (matRowVec (transitionMatrix A) u)
          (matRowVec (transitionMatrix A) u - matRowVec (transitionMatrix A) v) * √(q : ℝ) /
        √(1 - cosineSimilarity (matRowVec (transitionMatrix A) u)
          (matRowVec (transitionMatrix A) u - matRowVec (transitionMatrix A) v) ^ 2) = 1 := by
      simp only [← rowVecT_def, mul_div_right_comm]
      rw [lemma_cosineCalc horthoT]
      have hnu : ‖rowVecT A u‖ = 1 / √(q : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowVecT, huu, hdu,
          show (q : ℝ) / (q : ℝ) ^ 2 = (1 / (q : ℝ)) by field_simp [hqR.ne'],
          Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hnv : ‖rowVecT A v‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowVecT, hvv, hdv]; norm_num
      rw [hnu, hnv, div_one, one_div_mul_cancel (Real.sqrt_pos.mpr hqR).ne']
    rw [hfl, hcalc, hγ, Real.one_rpow]
  have horthoA : ⟪rowVecA A v, rowVecA A u⟫ = 0 := by
    simpa only [nodeRelevance_def, ← rowVecA_def, real_inner_comm] using hrelA_vu
  have hflipA : (jlGaussianMatrixMeasure q (Fintype.card (Fin (q + 3)))).real
      {Q | rpNodeRelevance (A.map Nat.cast) Q v v <
        rpNodeRelevance (A.map Nat.cast) Q v u} =
      (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) := by
    have hAv : rowVecA A v ≠ 0 := rowVecA_ne_zero (hdv.symm ▸ zero_lt_one)
    have hAu : rowVecA A u ≠ 0 := rowVecA_ne_zero (hdu.symm ▸ hqpos)
    have hc := cosineSimilarity_sub_ne_one_of_inner_zero' hAv hAu horthoA
    rw [rowVecA_def, rowVecA_def] at hc
    have hfl := thm_flip hq (A.map Nat.cast) (hrelA_vu.symm ▸ hrelA_vv) hc
    have hcalc : cosineSimilarity (matRowVec (A.map Nat.cast) v)
          (matRowVec (A.map Nat.cast) v - matRowVec (A.map Nat.cast) u) * √(q : ℝ) /
        √(1 - cosineSimilarity (matRowVec (A.map Nat.cast) v)
          (matRowVec (A.map Nat.cast) v - matRowVec (A.map Nat.cast) u) ^ 2) = 1 := by
      simp only [← rowVecA_def, mul_div_right_comm]
      rw [lemma_cosineCalc horthoA]
      have hnv : ‖rowVecA A v‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowVecA, hvv]; norm_num
      have hnu : ‖rowVecA A u‖ = √(q : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowVecA, huu]
      rw [hnv, hnu, one_div_mul_cancel (Real.sqrt_pos.mpr hqR).ne']
    rw [hfl, hcalc, hγ, Real.one_rpow]
  exact ⟨starDisjointEdgeMatrix_all_pos_deg hq, hu_mem, hv_mem, hγ, hrelT_uu, hrelT_uv,
    hrelA_vv, hrelA_vu, heq_stdT, heq_stdA, hflipT, hflipA⟩

/-- Literal strict `>` in `cor:relVarianceTIssue` (`paper_main_part.tex:453`) fails (`q = 1`). -/
theorem cor_relVarianceTIssue_strict_counterexample :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (c : ℝ) (q : ℕ)
        (_ : 0 < q) (u v : V) (_ : 0 < adjDegree A v),
        u ∈ highDegreeSet A c q → v ∈ lowDegreeSet A c →
        graphGamma A / (adjDegree A u : ℝ) <
          √((1 : ℝ) / (q : ℝ) *
            ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
                ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
              ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2))) := by
  intro H
  have h := starDisjointEdgeGraph_equality_witness (q := 1) le_rfl
  dsimp only at h
  have hstrict := H (Fin 4) (starDisjointEdgeMatrix 1) 1 1 one_pos
    ⟨0, by decide⟩ ⟨2, by decide⟩ (h.1 ⟨2, by decide⟩) h.2.1 h.2.2.1
  linarith [h.2.2.2.2.2.2.2.2.1]

/-- Literal strict `>` in `cor:RelevanceT` (`paper_main_part.tex:471`) fails (`q = 1`). -/
theorem cor_RelevanceT_strict_counterexample :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (c : ℝ) (q : ℕ)
        (_ : 0 < q) (u v : V) (_ : 0 < adjDegree A v),
        u ∈ highDegreeSet A c q → v ∈ lowDegreeSet A c →
        0 < nodeRelevance (transitionMatrix A) u u →
        nodeRelevance (transitionMatrix A) u v = 0 →
        (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) <
          (jlGaussianMatrixMeasure q (Fintype.card V)).real
            {Q | rpNodeRelevance (transitionMatrix A) Q u u <
              rpNodeRelevance (transitionMatrix A) Q u v}) := by
  intro H
  have h := starDisjointEdgeGraph_equality_witness (q := 1) le_rfl
  dsimp only at h
  have hstrict := H (Fin 4) (starDisjointEdgeMatrix 1) 1 1 one_pos
    ⟨0, by decide⟩ ⟨2, by decide⟩ (h.1 ⟨2, by decide⟩) h.2.1 h.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1
  linarith [h.2.2.2.2.2.2.2.2.2.2.1]

/-- Literal strict `>` in `cor:rankingVarianceAIssue` (`paper_appendix.tex:1518`) fails at
`q = 1`. -/
theorem cor_rankingVarianceAIssue_strict_counterexample :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (c : ℝ) (q : ℕ)
        (_ : 0 < q) (v u : V),
        v ∈ lowDegreeSet A c → u ∈ highDegreeSet A c q →
        graphGamma A * (adjDegree A v : ℝ) <
          √(((twoHopConn A v v : ℝ) * (twoHopConn A u u : ℝ) +
              (twoHopConn A v u : ℝ) ^ 2) / (q : ℝ))) := by
  intro H
  have h := starDisjointEdgeGraph_equality_witness (q := 1) le_rfl
  dsimp only at h
  have hstrict := H (Fin 4) (starDisjointEdgeMatrix 1) 1 1 one_pos
    ⟨2, by decide⟩ ⟨0, by decide⟩ h.2.2.1 h.2.1
  linarith [h.2.2.2.2.2.2.2.2.2.1]

/-- Literal strict `>` in `cor:RelevanceA` (`paper_appendix.tex:1531`) fails (`q = 1`). -/
theorem cor_RelevanceA_strict_counterexample :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (c : ℝ) (q : ℕ)
        (_ : 0 < q) (v u : V),
        v ∈ lowDegreeSet A c → u ∈ highDegreeSet A c q →
        0 < nodeRelevance (A.map Nat.cast) v v →
        nodeRelevance (A.map Nat.cast) v u = 0 →
        (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) <
          (jlGaussianMatrixMeasure q (Fintype.card V)).real
            {Q | rpNodeRelevance (A.map Nat.cast) Q v v <
              rpNodeRelevance (A.map Nat.cast) Q v u}) := by
  intro H
  have h := starDisjointEdgeGraph_equality_witness (q := 1) le_rfl
  dsimp only at h
  have hstrict := H (Fin 4) (starDisjointEdgeMatrix 1) 1 1 one_pos
    ⟨2, by decide⟩ ⟨0, by decide⟩ h.2.2.1 h.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  linarith [h.2.2.2.2.2.2.2.2.2.2.2]

/-- **Joint non-vacuity witness**: on `K_{1,2} ⊔ K_2` (`q = 2`, `c = 1`), all high-degree /
low-degree, positive-degree, positive-self-relevance, zero-cross-relevance, and `2 ≤ |V|`
hypotheses of §2, §3, and Appendix §B hold simultaneously on a single concrete graph. -/
theorem joint_nonvacuity_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (A : Matrix V V ℕ) (c : ℝ) (q : ℕ)
      (u v : V),
      2 ≤ q ∧ 2 ≤ Fintype.card V ∧ (∀ w : V, 0 < adjDegree A w) ∧
      u ∈ highDegreeSet A c q ∧ v ∈ lowDegreeSet A c ∧
      0 < nodeRelevance (transitionMatrix A) u u ∧
      nodeRelevance (transitionMatrix A) u v = 0 ∧
      0 < nodeRelevance (A.map Nat.cast) v v ∧
      nodeRelevance (A.map Nat.cast) v u = 0 ∧
      cosineNodeRelevance (transitionMatrix A) u v = 0 ∧
      cosineNodeRelevance (A.map Nat.cast) v u = 0 := by
  have h := starDisjointEdgeGraph_equality_witness (q := 2) (by decide)
  dsimp only at h
  refine ⟨Fin 5, inferInstance, inferInstance, starDisjointEdgeMatrix 2, 1, 2,
    ⟨0, by decide⟩, ⟨3, by decide⟩, le_rfl, by decide, h.1, h.2.1, h.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · have hT0 : nodeRelevance (transitionMatrix (starDisjointEdgeMatrix 2))
        ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := h.2.2.2.2.2.1
    rw [nodeRelevance_def, real_inner_comm] at hT0
    rw [cosineNodeRelevance_def, cosineSimilarity_def, hT0, zero_div]
  · have hA0 : nodeRelevance ((starDisjointEdgeMatrix 2).map Nat.cast)
        ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := h.2.2.2.2.2.2.2.1
    rw [nodeRelevance_def, real_inner_comm] at hA0
    rw [cosineNodeRelevance_def, cosineSimilarity_def, hA0, zero_div]

end Papers.arxiv_2404_10148
