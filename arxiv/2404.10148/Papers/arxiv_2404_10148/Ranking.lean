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
public import Papers.arxiv_2404_10148.Defs
public import TauCeti.Probability.Distributions.StudentT.Basic

import Papers.arxiv_2404_10148.CosineAsymptotics
import Papers.arxiv_2404_10148.CosineConcentration
import Papers.arxiv_2404_10148.DotProduct
import Papers.arxiv_2404_10148.GraphProjection
import Papers.arxiv_2404_10148.Rotation
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Application to Ranking (§3 and Appendix §B.2)

Formalizes Section 3 (`paper_main_part.tex:415-527`) and Appendix §B.2
(`paper_appendix.tex:1488-1546`) of *Node Similarities under Random Projections: Limits and
Pathological Cases* (`arXiv:2404.10148v1`) under standard Lean axioms. (Sharpness refutations on
`K_{1,q} ⊔ K_2` and the joint non-vacuity witness live in `RankingCounterexamples.lean`.)

## Main declarations

* `Papers.«arxiv-2404.10148».thm_flip`, `Papers.«arxiv-2404.10148».thm_flip_eq_zero_of_cos_eq_one`:
  exact Student-$t$ probability of a pairwise relevance flip under random projection (`thm:flip`).
* `Papers.«arxiv-2404.10148».propo_relTIneq`, `cor_relVarianceTIssue`, `cor_RelevanceT`:
  relevance upper bound, variance dominance, and pathological flip lower bound for `P = T`.
* `Papers.«arxiv-2404.10148».propo_cosineRelevance`, `propo_cosineRelevance_graph`,
  `cor_rankingCosine_a_counterexample`, `cor_rankingCosine_a`, `cor_rankingCosine_a_graph`,
  `cor_rankingCosine_b`: self-relevance preservation, `q = 1` counterexample on `K_2 ⊔ K_2`,
  almost-sure separation (`2 ≤ q`), and uniform ranking stability for cosine similarity.
* `Papers.«arxiv-2404.10148».lemma_cosineCalc`, `propo_relAIneq`, `cor_rankingVarianceAIssue`,
  `cor_RelevanceA`: Appendix §B.2 (`P = A`) orthogonal tangent identity and low-degree instability.

## Source discrepancies

* `cor:relVarianceTIssue`, `cor:RelevanceT`, `cor:rankingVarianceAIssue`, `cor:RelevanceA`: the
  paper writes strict `>` (`greater than`), whereas equality holds on `K_{1,q} ⊔ K_2` (and
  `cor:relVarianceTIssue` writes `H_c^M` for `H_c^γ`). Repaired with `≥` (and `0 < adjDegree A v`
  in `cor_RelevanceT`); see `RankingCounterexamples.lean`.
* `cor:rankingCosine` (a): fails at `q = 1` (`P(cosRel^R_{02} = 1) = 1 / 2 ≠ 0` on `K_2 ⊔ K_2`);
  repaired under `2 ≤ q`.
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Pairwise Relevance Flip Probability (`thm:flip`, `eq:Psignflip`) -/

section FlipTheorem

/-- **Pairwise relevance flip probability (`thm:flip`, `eq:Psignflip`)**: for `1 ≤ q` and
`rel_{wv} < rel_{wu}` with `cos(P_{w*}, P_{u*} - P_{v*}) ≠ 1`,
`P(rel^R_{wu} < rel^R_{wv}) = P(T_q > cos(P_{w*}, P_{u*} - P_{v*}) √q / √(1 - cos²(...)))`. -/
theorem thm_flip {V : Type*} [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    (P : Matrix V V ℝ) {w u v : V}
    (hrel : nodeRelevance P w v < nodeRelevance P w u)
    (hcos : cosineSimilarity (matRowVec P w) (matRowVec P u - matRowVec P v) ≠ 1) :
    (jlGaussianMatrixMeasure q (Fintype.card V)).real
        {Q | rpNodeRelevance P Q w u < rpNodeRelevance P Q w v} =
      (studentTMeasure (q : ℝ)).real
        (Ioi (cosineSimilarity (matRowVec P w) (matRowVec P u - matRowVec P v) * √(q : ℝ) /
          √(1 - cosineSimilarity (matRowVec P w) (matRowVec P u - matRowVec P v) ^ 2))) := by
  have hpos : 0 < ⟪matRowVec P w, matRowVec P u - matRowVec P v⟫ := by
    rw [inner_sub_right, real_inner_comm]
    have hvu : ⟪matRowVec P w, matRowVec P v⟫ = ⟪matRowVec P v, matRowVec P w⟫ :=
      real_inner_comm _ _
    rw [hvu, ← nodeRelevance_def, ← nodeRelevance_def]
    exact sub_pos.mpr hrel
  have hxw : matRowVec P w ≠ 0 := fun h ↦ by simp [h] at hpos
  have hxy : matRowVec P u - matRowVec P v ≠ 0 := fun h ↦ by simp [h] at hpos
  have hcos_pos : 0 < cosineSimilarity (matRowVec P w) (matRowVec P u - matRowVec P v) := by
    rw [cosineSimilarity_def]
    exact div_pos hpos (mul_pos (norm_pos_iff.mpr hxw) (norm_pos_iff.mpr hxy))
  have hset : {Q : Fin q → Fin (Fintype.card V) → ℝ |
      rpNodeRelevance P Q w u < rpNodeRelevance P Q w v} =
      {Q : Fin q → Fin (Fintype.card V) → ℝ |
        ⟪gaussianProjectionLinearMap Q (matRowVec P w),
          gaussianProjectionLinearMap Q (matRowVec P u - matRowVec P v)⟫ < 0} := by
    ext Q
    simp only [mem_ofPred_eq, rpNodeRelevance_def, map_sub, inner_sub_right]
    rw [real_inner_comm (gaussianProjectionLinearMap Q (matRowVec P w)),
      real_inner_comm (gaussianProjectionLinearMap Q (matRowVec P w))]
    exact sub_neg.symm
  rw [hset, propo_signChangeAppendix hq hpos hcos, abs_of_pos hcos_pos]

/-- Boundary case of `thm:flip`: when `cos(P_{w*}, P_{u*} - P_{v*}) = 1` and
`rel_{wv} < rel_{wu}`, the flip event is empty and has probability `0`. -/
theorem thm_flip_eq_zero_of_cos_eq_one {V : Type*} [Fintype V] (q : ℕ)
    (P : Matrix V V ℝ) {w u v : V}
    (hrel : nodeRelevance P w v < nodeRelevance P w u)
    (hcos : cosineSimilarity (matRowVec P w) (matRowVec P u - matRowVec P v) = 1) :
    (jlGaussianMatrixMeasure q (Fintype.card V)).real
      {Q | rpNodeRelevance P Q w u < rpNodeRelevance P Q w v} = 0 := by
  have hpos : 0 < ⟪matRowVec P w, matRowVec P u - matRowVec P v⟫ := by
    rw [inner_sub_right, real_inner_comm]
    have hvu : ⟪matRowVec P w, matRowVec P v⟫ = ⟪matRowVec P v, matRowVec P w⟫ :=
      real_inner_comm _ _
    rw [hvu, ← nodeRelevance_def, ← nodeRelevance_def]
    exact sub_pos.mpr hrel
  have hxw : matRowVec P w ≠ 0 := fun h ↦ by simp [h] at hpos
  have hxy : matRowVec P u - matRowVec P v ≠ 0 := fun h ↦ by simp [h] at hpos
  obtain ⟨α, hα, heq⟩ := (cosineSimilarity_eq_one_iff hxw hxy).mp hcos
  have hempty : {Q : Fin q → Fin (Fintype.card V) → ℝ |
      rpNodeRelevance P Q w u < rpNodeRelevance P Q w v} = ∅ := by
    ext Q
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, rpNodeRelevance_def]
    have hdiff : 0 ≤ ⟪gaussianProjectionLinearMap Q (matRowVec P u) -
        gaussianProjectionLinearMap Q (matRowVec P v),
        gaussianProjectionLinearMap Q (matRowVec P w)⟫ := by
      rw [← map_sub, real_inner_comm, heq, map_smul, inner_smul_left, conj_trivial]
      exact mul_nonneg hα.le real_inner_self_nonneg
    rw [inner_sub_left] at hdiff
    linarith
  rw [hempty, measureReal_empty]

end FlipTheorem

/-! ### 2. Orthogonal Cosine Identity (`eq:cosineCalc`) -/

section CosineCalc

/-- **Orthogonal tangent identity (`eq:cosineCalc`, `paper_appendix.tex:1492-1498`)**:
for orthogonal vectors `x, y` in a real inner product space,
`cos(x, x - y) / √(1 - cos²(x, x - y)) = ‖x‖ / ‖y‖`. -/
theorem lemma_cosineCalc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : ⟪x, y⟫ = 0) :
    cosineSimilarity x (x - y) / √(1 - cosineSimilarity x (x - y) ^ 2) = ‖x‖ / ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy
    rw [sub_zero, cosineSimilarity_self_of_ne_zero hx, norm_zero, div_zero]
    norm_num
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnorm_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, hxy, mul_zero, sub_zero]
  have hsum_pos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  have hnorm_xy : ‖x - y‖ = √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), hnorm_sq]
  have hcos : cosineSimilarity x (x - y) = ‖x‖ / √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [cosineSimilarity_def, inner_sub_right, hxy, sub_zero, real_inner_self_eq_norm_sq,
      hnorm_xy, sq]
    field_simp [hx0.ne', (Real.sqrt_pos.mpr hsum_pos).ne']
  have hone_sub : 1 - cosineSimilarity x (x - y) ^ 2 =
      ‖y‖ ^ 2 / (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [hcos, div_pow, Real.sq_sqrt hsum_pos.le]
    field_simp [hsum_pos.ne']; ring
  have hden : √(1 - cosineSimilarity x (x - y) ^ 2) = ‖y‖ / √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [hone_sub, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hy0.le]
  rw [hden, hcos, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hsum_pos).ne']

private lemma cosineSimilarity_sub_ne_one_of_inner_zero {E : Type*} [NormedAddCommGroup E]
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

end CosineCalc

/-! ### 3. Instability of Ranking for Dot Product when `P = T` (§3.1) -/

section InstabilityT

/-- **Relevance upper bound for `P = T` (`propo:relTIneq`, `paper_main_part.tex:443-448`)**:
`rel_{uv} = n_{uv} / (d_u d_v) ≤ γ / d_u`. -/
theorem propo_relTIneq {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (u v : V) :
    nodeRelevance (transitionMatrix A) u v =
        (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ∧
      nodeRelevance (transitionMatrix A) u v ≤ graphGamma A / (adjDegree A u : ℝ) := by
  have heq : nodeRelevance (transitionMatrix A) u v =
      (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) := by
    rw [nodeRelevance_def, real_inner_comm, ← rowVecT_def, ← rowVecT_def, inner_rowVecT]
  exact ⟨heq, heq ▸ lemma_similarityEstimates_a1 A u v⟩

/-- **Variance dominance issue for `P = T` (`cor:relVarianceTIssue`,
`paper_main_part.tex:451-454`, repaired `>` → `≥`)**:
for `u ∈ H^γ_c`, `v ∈ L_c` with `0 < q`, `0 < d_v`, `rel^R_{uu}` is asymptotically normal with
mean `n_{uu}/d_u²` and variance `2 n_{uu}²/(d_u⁴ q)`, and `rel^R_{uv}` is asymptotically normal
with nonnegative expectation and asymptotic standard deviation at least `γ / d_u`. (Strict `>`
fails on `K_{1,q} ⊔ K_2`, see `cor_relVarianceTIssue_strict_counterexample`; note `H_c^M` in source
denotes `H_c^γ`.) -/
theorem cor_relVarianceTIssue {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {u v : V} (hdv : 0 < adjDegree A v)
    (hu : u ∈ highDegreeSet A c q) (hv : v ∈ lowDegreeSet A c) :
    AsymptoticallyNormal (fun r (Q : Fin r → Fin (Fintype.card V) → ℝ) ↦
        rpNodeRelevance (transitionMatrix A) Q u u)
      (fun r ↦ jlGaussianMatrixMeasure r (Fintype.card V))
      ((twoHopConn A u u : ℝ) / (adjDegree A u : ℝ) ^ 2)
      (2 * (twoHopConn A u u : ℝ) ^ 2 / (adjDegree A u : ℝ) ^ 4) ∧
    AsymptoticallyNormal (fun r (Q : Fin r → Fin (Fintype.card V) → ℝ) ↦
        rpNodeRelevance (transitionMatrix A) Q u v)
      (fun r ↦ jlGaussianMatrixMeasure r (Fintype.card V))
      ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)))
      ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
          ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
        ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2) ∧
    0 ≤ (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ∧
    graphGamma A / (adjDegree A u : ℝ) ≤
      √((1 : ℝ) / (q : ℝ) *
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
          ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2)) := by
  have huu := thm_graphDotProductT_asymptotic A u u
  have huv := thm_graphDotProductT_asymptotic A u v
  refine ⟨?_, ?_, by positivity, lemma_similarityEstimates_b A hq hdv hv hu⟩
  · convert huu using 1
    · ext r Q
      simp only [rpNodeRelevance_def, ← rowVecT_def]
    · ring
    · ring
  · convert huv using 1
    ext r Q
    simp only [rpNodeRelevance_def, ← rowVecT_def, real_inner_comm]

/-- **High-degree ranking flip lower bound for `P = T` (`cor:RelevanceT`,
`paper_main_part.tex:469-472`, repaired `>` → `≥`)**:
if `0 < q`, `u ∈ H^γ_c`, `v ∈ L_c`, `0 < d_v`, `rel_{uu} > 0`, and `rel_{uv} = 0`, then
`P(rel^R_{uu} < rel^R_{uv}) ≥ P(T_q > γ^{-1/2}) ≥ P(T_q > 1)`. -/
theorem cor_RelevanceT {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {u v : V} (hdv : 0 < adjDegree A v)
    (hu : u ∈ highDegreeSet A c q) (hv : v ∈ lowDegreeSet A c)
    (huu : 0 < nodeRelevance (transitionMatrix A) u u)
    (huv : nodeRelevance (transitionMatrix A) u v = 0) :
    (studentTMeasure (q : ℝ)).real (Ioi (1 : ℝ)) ≤
        (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) ∧
      (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) ≤
        (jlGaussianMatrixMeasure q (Fintype.card V)).real
          {Q | rpNodeRelevance (transitionMatrix A) Q u u <
            rpNodeRelevance (transitionMatrix A) Q u v} := by
  let _ := isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr hq)
  have hγ1 : 1 ≤ graphGamma A := one_le_graphGamma A ⟨v, hdv⟩
  have hγ_pos : 0 < graphGamma A := lt_of_lt_of_le zero_lt_one hγ1
  have hγ_pow : graphGamma A ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hγ1 (by norm_num)
  have hγ_sqrt_eq : graphGamma A ^ (-(1 / 2 : ℝ)) = 1 / √(graphGamma A) := by
    rw [Real.rpow_neg hγ_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hle_t1 : (studentTMeasure (q : ℝ)).real (Ioi (1 : ℝ)) ≤
      (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) :=
    measureReal_mono (Ioi_subset_Ioi hγ_pow) (measure_ne_top _ _)
  have hdu : 0 < adjDegree A u := by
    by_contra h0
    have hdu0 : adjDegree A u = 0 := Nat.eq_zero_of_not_pos h0
    rw [(propo_relTIneq A u u).1, hdu0, Nat.cast_zero, zero_mul, div_zero] at huu
    exact lt_irrefl 0 huu
  have hortho : ⟪rowVecT A u, rowVecT A v⟫ = 0 := by
    simpa only [nodeRelevance_def, ← rowVecT_def, real_inner_comm] using huv
  have hTu : rowVecT A u ≠ 0 := rowVecT_ne_zero hdu
  have hTv : rowVecT A v ≠ 0 := rowVecT_ne_zero hdv
  have hcos_ne_one :
      cosineSimilarity (matRowVec (transitionMatrix A) u)
        (matRowVec (transitionMatrix A) u - matRowVec (transitionMatrix A) v) ≠ 1 := by
    simp only [← rowVecT_def]
    exact cosineSimilarity_sub_ne_one_of_inner_zero hTu hTv hortho
  have hflip := thm_flip hq (transitionMatrix A) (huv.symm ▸ huu) hcos_ne_one
  have hcalc :
      cosineSimilarity (matRowVec (transitionMatrix A) u)
          (matRowVec (transitionMatrix A) u - matRowVec (transitionMatrix A) v) * √(q : ℝ) /
        √(1 - cosineSimilarity (matRowVec (transitionMatrix A) u)
          (matRowVec (transitionMatrix A) u - matRowVec (transitionMatrix A) v) ^ 2) =
      ‖rowVecT A u‖ / ‖rowVecT A v‖ * √(q : ℝ) := by
    simp only [← rowVecT_def, mul_div_right_comm]
    rw [lemma_cosineCalc hortho]
  rw [hcalc] at hflip
  have hnvv_pos : 0 < twoHopConn A v v := lt_of_lt_of_le hdv (adjDegree_le_twoHopConn_self A v)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hduR : (0 : ℝ) < (adjDegree A u : ℝ) := Nat.cast_pos.mpr hdu
  have hdvR : (0 : ℝ) < (adjDegree A v : ℝ) := Nat.cast_pos.mpr hdv
  have hnvvR : (0 : ℝ) < (twoHopConn A v v : ℝ) := Nat.cast_pos.mpr hnvv_pos
  have hratio_sq : (‖rowVecT A u‖ / ‖rowVecT A v‖ * √(q : ℝ)) ^ 2 ≤ 1 / graphGamma A := by
    rw [mul_pow, div_pow, Real.sq_sqrt hqR.le, norm_sq_rowVecT, norm_sq_rowVecT,
      le_div_iff₀ hγ_pos]
    have h1 : (twoHopConn A u u : ℝ) ≤ graphGamma A * (adjDegree A u : ℝ) :=
      twoHopConn_le_graphGamma_mul_adjDegree A u u
    have h2 : (adjDegree A v : ℝ) ≤ c := (mem_lowDegreeSet_iff A c v).mp hv
    have h3 : graphGamma A ^ 2 * c * (q : ℝ) ≤ (adjDegree A u : ℝ) :=
      (mem_highDegreeSet_iff A c q u).mp hu
    have h4 : (adjDegree A v : ℝ) ≤ (twoHopConn A v v : ℝ) :=
      Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A v)
    have hnum : (twoHopConn A u u : ℝ) * (adjDegree A v : ℝ) ^ 2 * (q : ℝ) * graphGamma A ≤
        (adjDegree A u : ℝ) ^ 2 * (twoHopConn A v v : ℝ) := by
      calc (twoHopConn A u u : ℝ) * (adjDegree A v : ℝ) ^ 2 * (q : ℝ) * graphGamma A
          = (twoHopConn A u u : ℝ) * ((adjDegree A v : ℝ) * (adjDegree A v : ℝ)) * (q : ℝ) *
              graphGamma A := by ring
        _ ≤ (graphGamma A * (adjDegree A u : ℝ)) * ((adjDegree A v : ℝ) * c) * (q : ℝ) *
              graphGamma A := by gcongr
        _ = (adjDegree A u : ℝ) * (graphGamma A ^ 2 * c * (q : ℝ)) * (adjDegree A v : ℝ) := by
            ring
        _ ≤ (adjDegree A u : ℝ) * (adjDegree A u : ℝ) * (twoHopConn A v v : ℝ) := by gcongr
        _ = (adjDegree A u : ℝ) ^ 2 * (twoHopConn A v v : ℝ) := by ring
    have hden_pos : 0 < (adjDegree A u : ℝ) ^ 2 * (twoHopConn A v v : ℝ) := by positivity
    calc ((twoHopConn A u u : ℝ) / (adjDegree A u : ℝ) ^ 2) /
          ((twoHopConn A v v : ℝ) / (adjDegree A v : ℝ) ^ 2) * (q : ℝ) * graphGamma A
        = ((twoHopConn A u u : ℝ) * (adjDegree A v : ℝ) ^ 2 * (q : ℝ) * graphGamma A) /
          ((adjDegree A u : ℝ) ^ 2 * (twoHopConn A v v : ℝ)) := by
            field_simp [hduR.ne', hdvR.ne', hnvvR.ne']
      _ ≤ ((adjDegree A u : ℝ) ^ 2 * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) ^ 2 * (twoHopConn A v v : ℝ)) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 1 := div_self hden_pos.ne'
  have h1s : 1 / √(graphGamma A) = √(1 / graphGamma A) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hratio : ‖rowVecT A u‖ / ‖rowVecT A v‖ * √(q : ℝ) ≤ graphGamma A ^ (-(1 / 2 : ℝ)) := by
    rw [hγ_sqrt_eq, h1s]
    exact Real.le_sqrt_of_sq_le hratio_sq
  exact ⟨hle_t1, hflip ▸ measureReal_mono (Ioi_subset_Ioi hratio) (measure_ne_top _ _)⟩

end InstabilityT

/-! ### 4. Stability of Ranking for Cosine Similarity (§3.2) -/

section StabilityCosine

/-- **Self-relevance preservation (`propo:cosineRelevance`, `paper_main_part.tex:500-502`)**:
for nonzero row `P_{u*}`, `cosRel_{uu} = 1` and `cosRel^R_{uu} = 1` almost surely (`1 ≤ q`);
all pairwise cosine relevances and their projections are at most `1`. -/
theorem propo_cosineRelevance {V : Type*} [Fintype V] (P : Matrix V V ℝ) (u v : V) :
    (matRowVec P u ≠ 0 → cosineNodeRelevance P u u = 1) ∧
    (∀ {q : ℕ}, 1 ≤ q → matRowVec P u ≠ 0 →
      ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V), rpCosineNodeRelevance P Q u u = 1) ∧
    cosineNodeRelevance P u v ≤ 1 ∧
    (∀ {q : ℕ} (Q : Fin q → Fin (Fintype.card V) → ℝ), rpCosineNodeRelevance P Q u v ≤ 1) := by
  refine ⟨fun hu ↦ by rw [cosineNodeRelevance_def]; exact cosineSimilarity_self_of_ne_zero hu,
    fun hq hu ↦ ?_,
    by rw [cosineNodeRelevance_def]; exact (cosineSimilarity_mem_Icc _ _).2,
    fun Q ↦ by rw [rpCosineNodeRelevance_def]; exact (cosineSimilarity_mem_Icc _ _).2⟩
  · simpa only [rpCosineNodeRelevance_def, cosineSimilarity_self_of_ne_zero hu] using
      ae_cosineSimilarity_eq_of_abs_eq_one hq hu hu
        (by rw [cosineSimilarity_self_of_ne_zero hu, abs_one])

/-- Graph specialization of `propo:cosineRelevance` for `P ∈ {A, T}` and `0 < d_u`. -/
theorem propo_cosineRelevance_graph {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {u : V} (hu : 0 < adjDegree A u) (v : V) :
    cosineNodeRelevance P u u = 1 ∧
    (∀ {q : ℕ}, 1 ≤ q →
      ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V), rpCosineNodeRelevance P Q u u = 1) ∧
    cosineNodeRelevance P u v ≤ 1 ∧
    (∀ {q : ℕ} (Q : Fin q → Fin (Fintype.card V) → ℝ), rpCosineNodeRelevance P Q u v ≤ 1) := by
  have hPu : matRowVec P u ≠ 0 := by
    rcases hP with rfl | rfl
    · rw [← rowVecA_def]; exact rowVecA_ne_zero hu
    · rw [← rowVecT_def]; exact rowVecT_ne_zero hu
  have h := propo_cosineRelevance P u v
  exact ⟨h.1 hPu, fun hq ↦ h.2.1 hq hPu, h.2.2.1, h.2.2.2⟩

private lemma gaussianReal_Iio_Ioi_zero :
    (gaussianReal (0 : ℝ) 1).real (Iio 0) = 1 / 2 ∧
    (gaussianReal (0 : ℝ) 1).real (Ioi 0) = 1 / 2 := by
  set ν := gaussianReal (0 : ℝ) 1
  have hIio : ν.real (Iio 0) = ν.real (Ioi 0) := by
    simp only [Measure.real]
    conv_lhs => rw [show ν = ν.map (-·) from by
      simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1)).symm]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 2; ext; simp
  have hsum : ν.real (Iio 0) + ν.real (Ioi 0) = 1 := by
    rw [← measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi,
      Iio_union_Ioi, measureReal_compl (measurableSet_singleton 0)]
    simp [Measure.real, ν, (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton]
  exact ⟨by linarith, by linarith⟩

/-- **Counterexample (`cor:rankingCosine` (a) at `q = 1`)**: on `K_2 ⊔ K_2` (`Fin 4`), every
vertex has positive degree and `cosRel_{02} = 0`, yet at `q = 1`, `P(cosRel^R_{02} = 1) = 1 / 2`
for both `P = A` and `P = T`, so `cosRel^R_{02} < cosRel^R_{00}` does NOT hold almost surely. -/
theorem cor_rankingCosine_a_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
    let μ := jlGaussianMatrixMeasure 1 (Fintype.card (Fin 4))
    (∀ w : Fin 4, 0 < adjDegree A w) ∧
      cosineNodeRelevance (A.map Nat.cast) 0 2 = 0 ∧
      cosineNodeRelevance (transitionMatrix A) 0 2 = 0 ∧
      μ.real {Q | rpCosineNodeRelevance (A.map Nat.cast) Q 0 2 = 1} = 1 / 2 ∧
      μ.real {Q | rpCosineNodeRelevance (transitionMatrix A) Q 0 2 = 1} = 1 / 2 ∧
      ¬ (∀ᵐ Q ∂μ, rpCosineNodeRelevance (A.map Nat.cast) Q 0 2 <
        rpCosineNodeRelevance (A.map Nat.cast) Q 0 0) ∧
      ¬ (∀ᵐ Q ∂μ, rpCosineNodeRelevance (transitionMatrix A) Q 0 2 <
        rpCosineNodeRelevance (transitionMatrix A) Q 0 0) := by
  intro A μ
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_jlGaussianMatrixMeasure 1 (Fintype.card (Fin 4))
  have hd : ∀ w : Fin 4, 0 < adjDegree A w := fun w ↦ by
    fin_cases w <;> simp [adjDegree_def, A]
  have h00_conn : twoHopConn A 0 0 = 1 := by simp [twoHopConn_def, A]
  have h22_conn : twoHopConn A 2 2 = 1 := by simp [twoHopConn_def, A]
  have h02_conn : twoHopConn A 0 2 = 0 := by simp [twoHopConn_def, A]
  have hcosA : cosineNodeRelevance (A.map Nat.cast) 0 2 = 0 := by
    rw [cosineNodeRelevance_def, ← rowVecA_def, ← rowVecA_def, cosineSimilarity_def,
      inner_rowVecA, h02_conn, Nat.cast_zero, zero_div]
  have hcosT : cosineNodeRelevance (transitionMatrix A) 0 2 = 0 := by
    rw [cosineNodeRelevance_def, ← rowVecT_def, ← rowVecT_def,
      (lem_cosAT (q := 1) A 0 0 2).2.1]
    simpa only [cosineNodeRelevance_def, ← rowVecA_def] using hcosA
  let x₀ : EuclideanSpace ℝ (Fin (Fintype.card (Fin 4))) := rowVecA A 0
  let x₂ : EuclideanSpace ℝ (Fin (Fintype.card (Fin 4))) := rowVecA A 2
  have hx₀ : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      dsimp only [x₀]
      rw [norm_sq_rowVecA, h00_conn, Nat.cast_one]
    nlinarith [norm_nonneg x₀]
  have hx₂ : ‖x₂‖ = 1 := by
    have hsq : ‖x₂‖ ^ 2 = 1 := by
      dsimp only [x₂]
      rw [norm_sq_rowVecA, h22_conn, Nat.cast_one]
    nlinarith [norm_nonneg x₂]
  have hortho : ⟪x₀, x₂⟫ = 0 := by
    dsimp only [x₀, x₂]
    rw [inner_rowVecA, h02_conn, Nat.cast_zero]
  let Z₀ (Q : Fin 1 → Fin (Fintype.card (Fin 4)) → ℝ) : ℝ := unnormalizedProjLinearMap Q x₀ 0
  let Z₂ (Q : Fin 1 → Fin (Fintype.card (Fin 4)) → ℝ) : ℝ := unnormalizedProjLinearMap Q x₂ 0
  have hLaw₀ : HasLaw (fun Q ↦ unnormalizedProjLinearMap Q x₀) (multivariateGaussian 0 1) μ :=
    hasLaw_unnormalizedProjLinearMap_unitVec hx₀
  have hLaw₂ : HasLaw (fun Q ↦ unnormalizedProjLinearMap Q x₂) (multivariateGaussian 0 1) μ :=
    hasLaw_unnormalizedProjLinearMap_unitVec hx₂
  have hZ₀ : HasLaw Z₀ (gaussianReal 0 1) μ :=
    hasLaw_head_of_multivariateGaussian one_pos hLaw₀
  have hZ₂ : HasLaw Z₂ (gaussianReal 0 1) μ :=
    hasLaw_head_of_multivariateGaussian one_pos hLaw₂
  have heval : Measurable fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hInd : IndepFun Z₀ Z₂ μ :=
    (indepFun_unnormalizedProjLinearMap_of_orthonormal hx₀ hx₂ hortho).comp heval heval
  have hprod := hInd.hasLaw_prod hZ₀ hZ₂
  let S : Set (ℝ × ℝ) := (Ioi 0 ×ˢ Ioi 0) ∪ (Iio 0 ×ˢ Iio 0)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.prod measurableSet_Ioi).union (measurableSet_Iio.prod measurableSet_Iio)
  have hprod_S : ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)).real S = 1 / 2 := by
    have hdisj : Disjoint (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ lt_asymm h1.1 h2.1
    rw [measureReal_union hdisj (measurableSet_Iio.prod measurableSet_Iio)]
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← Measure.real_def, ← Measure.real_def, gaussianReal_Iio_Ioi_zero.2,
      gaussianReal_Iio_Ioi_zero.1]
    norm_num
  have hpre_S : μ.real ((fun Q ↦ (Z₀ Q, Z₂ Q)) ⁻¹' S) = 1 / 2 := by
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hS_meas, hprod.map_eq]
    exact hprod_S
  have hae_nz_std : ∀ᵐ a ∂gaussianReal (0 : ℝ) 1, a ≠ 0 := by
    rw [ae_iff, show {a : ℝ | ¬ a ≠ 0} = {0} from by ext a; simp]
    exact (nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero).measure_singleton 0
  have hae_nz₀ : ∀ᵐ Q ∂μ, Z₀ Q ≠ 0 :=
    (hZ₀.ae_iff (measurableSet_singleton 0).compl.mem).mpr hae_nz_std
  have hae_nz₂ : ∀ᵐ Q ∂μ, Z₂ Q ≠ 0 :=
    (hZ₂.ae_iff (measurableSet_singleton 0).compl.mem).mpr hae_nz_std
  have hprobA : μ.real {Q | rpCosineNodeRelevance (A.map Nat.cast) Q 0 2 = 1} = 1 / 2 := by
    refine (measureReal_congr ?_).trans hpre_S
    filter_upwards [hae_nz₀, hae_nz₂] with Q hQ0 hQ2
    dsimp only [S]
    simp only [mem_preimage, mem_union, mem_prod, mem_Ioi, mem_Iio]
    rw [rpCosineNodeRelevance_def, ← rowVecA_def, ← rowVecA_def,
      cosineSimilarity_gaussianProjectionLinearMap one_pos]
    have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
      rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs]
    have hcos_eq : cosineSimilarity (unnormalizedProjLinearMap Q x₀)
        (unnormalizedProjLinearMap Q x₂) = (Z₀ Q * Z₂ Q) / (|Z₀ Q| * |Z₂ Q|) := by
      rw [cosineSimilarity_def, hnorm _, hnorm _, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, Z₀, Z₂]
      rw [mul_comm]
    rw [hcos_eq, div_eq_one_iff_eq (mul_ne_zero (abs_ne_zero.mpr hQ0) (abs_ne_zero.mpr hQ2))]
    rcases lt_trichotomy (Z₀ Q) 0 with h0 | h0 | h0 <;>
      rcases lt_trichotomy (Z₂ Q) 0 with h2 | h2 | h2
    · simp [abs_of_neg h0, abs_of_neg h2, h0, h2]
    · exact absurd h2 hQ2
    · have hne : Z₀ Q * Z₂ Q ≠ -(Z₀ Q * Z₂ Q) := by
        have hneg : Z₀ Q * Z₂ Q < 0 := mul_neg_of_neg_of_pos h0 h2
        linarith
      simp [abs_of_neg h0, abs_of_pos h2, hne, lt_asymm h0, lt_asymm h2]
    · exact absurd h0 hQ0
    · exact absurd h0 hQ0
    · exact absurd h0 hQ0
    · have hne : Z₀ Q * Z₂ Q ≠ -(Z₀ Q * Z₂ Q) := by
        have hneg : Z₀ Q * Z₂ Q < 0 := mul_neg_of_pos_of_neg h0 h2
        linarith
      simp [abs_of_pos h0, abs_of_neg h2, hne, lt_asymm h0, lt_asymm h2]
    · exact absurd h2 hQ2
    · simp [abs_of_pos h0, abs_of_pos h2, h0, h2]
  have heqT : ∀ Q : Fin 1 → Fin (Fintype.card (Fin 4)) → ℝ,
      rpCosineNodeRelevance (transitionMatrix A) Q 0 2 =
        rpCosineNodeRelevance (A.map Nat.cast) Q 0 2 := fun Q ↦ by
    simp only [rpCosineNodeRelevance_def, ← rowVecT_def, ← rowVecA_def]
    exact (lem_cosAT A Q 0 2).1
  have hprobT : μ.real {Q | rpCosineNodeRelevance (transitionMatrix A) Q 0 2 = 1} = 1 / 2 := by
    simpa only [heqT] using hprobA
  refine ⟨hd, hcosA, hcosT, hprobA, hprobT, fun hae ↦ ?_, fun hae ↦ ?_⟩
  · have hnull : μ.real {Q | rpCosineNodeRelevance (A.map Nat.cast) Q 0 2 = 1} = 0 := by
      refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
        (measure_mono_null ?_ (ae_iff.mp hae))
      intro Q hQ hlt
      have hle : rpCosineNodeRelevance (A.map Nat.cast) Q 0 0 ≤ 1 := by
        rw [rpCosineNodeRelevance_def]; exact (cosineSimilarity_mem_Icc _ _).2
      have hQ1 : rpCosineNodeRelevance (A.map Nat.cast) Q 0 2 = 1 := hQ
      linarith
    linarith
  · have hnull : μ.real {Q | rpCosineNodeRelevance (transitionMatrix A) Q 0 2 = 1} = 0 := by
      refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
        (measure_mono_null ?_ (ae_iff.mp hae))
      intro Q hQ hlt
      have hle : rpCosineNodeRelevance (transitionMatrix A) Q 0 0 ≤ 1 := by
        rw [rpCosineNodeRelevance_def]; exact (cosineSimilarity_mem_Icc _ _).2
      have hQ1 : rpCosineNodeRelevance (transitionMatrix A) Q 0 2 = 1 := hQ
      linarith
    linarith

/-- **Cosine ranking separation (`cor:rankingCosine` (a), `paper_main_part.tex:509`, repaired
for `2 ≤ q`)**: for `2 ≤ q`, if `P_{u*} ≠ 0` and `cosRel_{uv} = 0`, then `cosRel_{uu} = 1 > 0`
and `cosRel^R_{uu} > cosRel^R_{uv}` almost surely. -/
theorem cor_rankingCosine_a {V : Type*} [Fintype V] {q : ℕ} (hq : 2 ≤ q)
    (P : Matrix V V ℝ) {u v : V} (hu : matRowVec P u ≠ 0)
    (huv : cosineNodeRelevance P u v = 0) :
    (cosineNodeRelevance P u u = 1 ∧ 0 < cosineNodeRelevance P u u) ∧
      ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V),
        rpCosineNodeRelevance P Q u v < rpCosineNodeRelevance P Q u u := by
  have h1 : cosineNodeRelevance P u u = 1 := (propo_cosineRelevance P u v).1 hu
  have hae_self : ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V),
      rpCosineNodeRelevance P Q u u = 1 :=
    (propo_cosineRelevance P u v).2.1 (by omega) hu
  refine ⟨⟨h1, h1 ▸ zero_lt_one⟩, ?_⟩
  by_cases hv : matRowVec P v = 0
  · refine hae_self.mono fun Q hQ ↦ ?_
    rw [rpCosineNodeRelevance_def, hv, map_zero, cosineSimilarity_zero_right, hQ]
    exact zero_lt_one
  · have habs : |cosineSimilarity (matRowVec P u) (matRowVec P v)| < 1 := by
      rw [← cosineNodeRelevance_def, huv, abs_zero]
      exact zero_lt_one
    have hzero : (jlGaussianMatrixMeasure q (Fintype.card V)).real
        {Q | |rpCosineNodeRelevance P Q u v| = 1} = 0 := by
      simp only [rpCosineNodeRelevance_def]
      exact measureReal_abs_cosineSimilarity_eq_one_eq_zero hq hu hv habs
    have hae_lt1 : ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V),
        rpCosineNodeRelevance P Q u v < 1 := by
      have hne : ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V),
          |rpCosineNodeRelevance P Q u v| ≠ 1 :=
        ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by simpa using hzero))
      refine hne.mono fun Q hQ ↦ ?_
      have hle : rpCosineNodeRelevance P Q u v ≤ 1 := by
        rw [rpCosineNodeRelevance_def]; exact (cosineSimilarity_mem_Icc _ _).2
      refine lt_of_le_of_ne hle fun heq ↦ hQ ?_
      rw [heq, abs_one]
    exact (hae_self.and hae_lt1).mono fun Q ⟨hQ1, hQlt⟩ ↦ hQ1 ▸ hQlt

/-- Graph specialization of `cor_rankingCosine_a` for `P ∈ {A, T}` and `0 < d_u`. -/
theorem cor_rankingCosine_a_graph {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {q : ℕ} (hq : 2 ≤ q) {u v : V} (hu : 0 < adjDegree A u)
    (huv : cosineNodeRelevance P u v = 0) :
    (cosineNodeRelevance P u u = 1 ∧ 0 < cosineNodeRelevance P u u) ∧
      ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V),
        rpCosineNodeRelevance P Q u v < rpCosineNodeRelevance P Q u u := by
  have hPu : matRowVec P u ≠ 0 := by
    rcases hP with rfl | rfl
    · rw [← rowVecA_def]; exact rowVecA_ne_zero hu
    · rw [← rowVecT_def]; exact rowVecT_ne_zero hu
  exact cor_rankingCosine_a hq P hPu huv

/-- **Uniform cosine ranking stability (`cor:rankingCosine` (b), `paper_main_part.tex:510-512`)**:
under the hypotheses of `propo:cosSimProperties` (c), if `cosRel_{uv} - cosRel_{wh} > 2 ε`,
then `P(cosRel^R_{uv} > cosRel^R_{wh}) ≥ 1 - δ`. -/
theorem cor_rankingCosine_b {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (A : Matrix V V ℕ) (hd : ∀ x : V, 0 < adjDegree A x)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {q : ℕ} {ε δ : ℝ} (hε : ε ∈ Ioc 0 (0.05 : ℝ)) (hδ : δ ∈ Ioo 0 1)
    (hq : 2 * Real.log (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (1 + ε ^ 2 / 4) / δ) /
      Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2))) ≤ (q : ℝ))
    {u v w h : V} (hgap : 2 * ε < cosineNodeRelevance P u v - cosineNodeRelevance P w h) :
    1 - δ ≤ (jlGaussianMatrixMeasure q (Fintype.card V)).real
      {Q | rpCosineNodeRelevance P Q w h < rpCosineNodeRelevance P Q u v} := by
  have hprop := propo_cosSimProperties_c hn A hd P hP hε hδ hq
  refine hprop.trans (measureReal_mono (fun Q hQ ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hQ ⊢
  have huv := hQ u v
  have hwh := hQ w h
  simp only [← cosineNodeRelevance_def, ← rpCosineNodeRelevance_def] at huv hwh
  linarith [huv.1, hwh.2]

end StabilityCosine

/-! ### 5. Instability of Ranking for Dot Product when `P = A` (Appendix §B.2) -/

section InstabilityA

/-- **Relevance upper bound for `P = A` (Appendix §B.2 Proposition,
`paper_appendix.tex:1508-1510`)**: `rel_{vu} = n_{vu} ≤ γ d_v`. -/
theorem propo_relAIneq {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (v u : V) :
    nodeRelevance (A.map Nat.cast) v u = (twoHopConn A v u : ℝ) ∧
      nodeRelevance (A.map Nat.cast) v u ≤ graphGamma A * (adjDegree A v : ℝ) := by
  have heq : nodeRelevance (A.map Nat.cast) v u = (twoHopConn A v u : ℝ) := by
    rw [nodeRelevance_def, real_inner_comm, ← rowVecA_def, ← rowVecA_def, inner_rowVecA]
  have hbd : (twoHopConn A v u : ℝ) ≤ graphGamma A * (adjDegree A v : ℝ) := by
    rw [twoHopConn_comm]
    exact twoHopConn_le_graphGamma_mul_adjDegree A u v
  exact ⟨heq, heq ▸ hbd⟩

/-- **Variance dominance issue for `P = A` (`cor:rankingVarianceAIssue`,
`paper_appendix.tex:1516-1519`, repaired `>` → `≥`)**:
for `v ∈ L_c`, `u ∈ H^γ_c`, `0 < q`, `rel^R_{vv} ~ᵃ N(n_{vv}, 2 n_{vv}² / q)` and
`rel^R_{vu}` is asymptotically normal with nonnegative expectation `n_{vu}` and standard deviation
at least `γ d_v`. -/
theorem cor_rankingVarianceAIssue {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {v u : V}
    (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q) :
    AsymptoticallyNormal (fun r (Q : Fin r → Fin (Fintype.card V) → ℝ) ↦
        rpNodeRelevance (A.map Nat.cast) Q v v)
      (fun r ↦ jlGaussianMatrixMeasure r (Fintype.card V))
      (twoHopConn A v v : ℝ) (2 * (twoHopConn A v v : ℝ) ^ 2) ∧
    AsymptoticallyNormal (fun r (Q : Fin r → Fin (Fintype.card V) → ℝ) ↦
        rpNodeRelevance (A.map Nat.cast) Q v u)
      (fun r ↦ jlGaussianMatrixMeasure r (Fintype.card V))
      (twoHopConn A v u : ℝ)
      ((twoHopConn A v v : ℝ) * (twoHopConn A u u : ℝ) + (twoHopConn A v u : ℝ) ^ 2) ∧
    0 ≤ (twoHopConn A v u : ℝ) ∧
    graphGamma A * (adjDegree A v : ℝ) ≤
      √(((twoHopConn A v v : ℝ) * (twoHopConn A u u : ℝ) + (twoHopConn A v u : ℝ) ^ 2) /
        (q : ℝ)) := by
  have hvv := thm_graphDotProduct_asymptotic A v v
  have hvu := thm_graphDotProduct_asymptotic A v u
  refine ⟨?_, ?_, Nat.cast_nonneg _, ?_⟩
  · convert hvv using 1
    · ext r Q
      simp only [rpNodeRelevance_def, ← rowVecA_def]
    · ring
  · convert hvu using 1
    ext r Q
    simp only [rpNodeRelevance_def, ← rowVecA_def, real_inner_comm]
  · simpa only [mul_comm (twoHopConn A v v : ℝ), twoHopConn_comm A v u] using
      lem_STDGeDegree A hq hv hu

/-- **Low-degree ranking flip lower bound for `P = A` (`cor:RelevanceA`,
`paper_appendix.tex:1529-1532`, repaired `>` → `≥`)**:
if `0 < q`, `v ∈ L_c`, `u ∈ H^γ_c`, `rel_{vv} > 0`, and `rel_{vu} = 0`, then
`P(rel^R_{vv} < rel^R_{vu}) ≥ P(T_q > γ^{-1/2}) ≥ P(T_q > 1)`. -/
theorem cor_RelevanceA {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {v u : V}
    (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q)
    (hvv : 0 < nodeRelevance (A.map Nat.cast) v v)
    (hvu : nodeRelevance (A.map Nat.cast) v u = 0) :
    (studentTMeasure (q : ℝ)).real (Ioi (1 : ℝ)) ≤
        (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) ∧
      (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) ≤
        (jlGaussianMatrixMeasure q (Fintype.card V)).real
          {Q | rpNodeRelevance (A.map Nat.cast) Q v v <
            rpNodeRelevance (A.map Nat.cast) Q v u} := by
  let _ := isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr hq)
  have hnvv_pos : 0 < twoHopConn A v v := by
    have hvv' := hvv
    rw [(propo_relAIneq A v v).1] at hvv'
    exact Nat.cast_pos.mp hvv'
  have hdv : 0 < adjDegree A v := by
    by_contra h0
    have hle := twoHopConn_self_le_adjDegree_sq A v
    rw [Nat.eq_zero_of_not_pos h0, zero_pow (by decide)] at hle
    omega
  have hγ1 : 1 ≤ graphGamma A := one_le_graphGamma A ⟨v, hdv⟩
  have hγ_pos : 0 < graphGamma A := lt_of_lt_of_le zero_lt_one hγ1
  have hγ_pow : graphGamma A ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hγ1 (by norm_num)
  have hγ_sqrt_eq : graphGamma A ^ (-(1 / 2 : ℝ)) = 1 / √(graphGamma A) := by
    rw [Real.rpow_neg hγ_pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hle_t1 : (studentTMeasure (q : ℝ)).real (Ioi (1 : ℝ)) ≤
      (studentTMeasure (q : ℝ)).real (Ioi (graphGamma A ^ (-(1 / 2 : ℝ)))) :=
    measureReal_mono (Ioi_subset_Ioi hγ_pow) (measure_ne_top _ _)
  have hc_pos : 0 < c := lt_of_lt_of_le (Nat.cast_pos.mpr hdv) ((mem_lowDegreeSet_iff A c v).mp hv)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdu_ge : graphGamma A ^ 2 * c * (q : ℝ) ≤ (adjDegree A u : ℝ) :=
    (mem_highDegreeSet_iff A c q u).mp hu
  have hdu : 0 < adjDegree A u :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hdu_ge)
  have hortho : ⟪rowVecA A v, rowVecA A u⟫ = 0 := by
    simpa only [nodeRelevance_def, ← rowVecA_def, real_inner_comm] using hvu
  have hAv : rowVecA A v ≠ 0 := rowVecA_ne_zero hdv
  have hAu : rowVecA A u ≠ 0 := rowVecA_ne_zero hdu
  have hcos_ne_one :
      cosineSimilarity (matRowVec (A.map Nat.cast) v)
        (matRowVec (A.map Nat.cast) v - matRowVec (A.map Nat.cast) u) ≠ 1 := by
    simp only [← rowVecA_def]
    exact cosineSimilarity_sub_ne_one_of_inner_zero hAv hAu hortho
  have hflip := thm_flip hq (A.map Nat.cast) (hvu.symm ▸ hvv) hcos_ne_one
  have hcalc :
      cosineSimilarity (matRowVec (A.map Nat.cast) v)
          (matRowVec (A.map Nat.cast) v - matRowVec (A.map Nat.cast) u) * √(q : ℝ) /
        √(1 - cosineSimilarity (matRowVec (A.map Nat.cast) v)
          (matRowVec (A.map Nat.cast) v - matRowVec (A.map Nat.cast) u) ^ 2) =
      ‖rowVecA A v‖ / ‖rowVecA A u‖ * √(q : ℝ) := by
    simp only [← rowVecA_def, mul_div_right_comm]
    rw [lemma_cosineCalc hortho]
  rw [hcalc] at hflip
  have hnuu_pos : 0 < twoHopConn A u u := lt_of_lt_of_le hdu (adjDegree_le_twoHopConn_self A u)
  have hnuuR : (0 : ℝ) < (twoHopConn A u u : ℝ) := Nat.cast_pos.mpr hnuu_pos
  have hratio_sq : (‖rowVecA A v‖ / ‖rowVecA A u‖ * √(q : ℝ)) ^ 2 ≤ 1 / graphGamma A := by
    rw [mul_pow, div_pow, Real.sq_sqrt hqR.le, norm_sq_rowVecA, norm_sq_rowVecA,
      le_div_iff₀ hγ_pos]
    have h1 : (twoHopConn A v v : ℝ) ≤ graphGamma A * (adjDegree A v : ℝ) :=
      twoHopConn_le_graphGamma_mul_adjDegree A v v
    have h2 : (adjDegree A v : ℝ) ≤ c := (mem_lowDegreeSet_iff A c v).mp hv
    have h3 : (adjDegree A u : ℝ) ≤ (twoHopConn A u u : ℝ) :=
      Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A u)
    have hnum : (twoHopConn A v v : ℝ) * (q : ℝ) * graphGamma A ≤ (twoHopConn A u u : ℝ) := by
      calc (twoHopConn A v v : ℝ) * (q : ℝ) * graphGamma A
          ≤ (graphGamma A * (adjDegree A v : ℝ)) * (q : ℝ) * graphGamma A := by gcongr
        _ ≤ (graphGamma A * c) * (q : ℝ) * graphGamma A := by gcongr
        _ = graphGamma A ^ 2 * c * (q : ℝ) := by ring
        _ ≤ (adjDegree A u : ℝ) := hdu_ge
        _ ≤ (twoHopConn A u u : ℝ) := h3
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hnuuR]
    exact hnum
  have h1s : 1 / √(graphGamma A) = √(1 / graphGamma A) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hratio : ‖rowVecA A v‖ / ‖rowVecA A u‖ * √(q : ℝ) ≤ graphGamma A ^ (-(1 / 2 : ℝ)) := by
    rw [hγ_sqrt_eq, h1s]
    exact Real.le_sqrt_of_sq_le hratio_sq
  exact ⟨hle_t1, hflip ▸ measureReal_mono (Ioi_subset_Ioi hratio) (measure_ne_top _ _)⟩

end InstabilityA

end Papers.arxiv_2404_10148
