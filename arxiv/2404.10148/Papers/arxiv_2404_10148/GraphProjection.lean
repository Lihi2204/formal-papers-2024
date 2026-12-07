module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v2), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2404_10148.Defs

import Papers.arxiv_2404_10148.CosineAsymptotics
import Papers.arxiv_2404_10148.CosineConcentration
import Papers.arxiv_2404_10148.DotProduct
import Papers.arxiv_2404_10148.DotProductFourier
import Papers.arxiv_2404_10148.Rotation

/-!
# Random Projections in Graphs (§2 and Appendix §B.1)

Formalizes Section 2 (`paper_main_part.tex:191-413`) and Appendix §B.1
(`paper_appendix.tex:1395-1486`) of *Node Similarities under Random Projections: Limits and
Pathological Cases* (`arXiv:2404.10148v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.10148».lemma_degreeAndNeighbor`: bounds `d_u ≤ n_{uu} ≤ d_u^2` and
  `n_{uv} / (d_u d_v) = ⟪T_{u*}, T_{v*}⟫`.
* `Papers.«arxiv-2404.10148».one_le_graphGamma`, `graphGamma_le_max_entry`,
  `graphGamma_eq_one_of_zero_one`: graph-wide 2-hop ratio bounds (`1 ≤ γ ≤ max A_{uv}`).
* `Papers.«arxiv-2404.10148».thm_graphDotProductT_asymptotic`, `thm_graphDotProductT_jl`:
  asymptotic normality and all-pairs JL concentration for `P = T` (`thm:graphDotProductT`).
* `Papers.«arxiv-2404.10148».cor_exLessDev2`: standard deviation exceeds expectation for
  `v ∈ L_c`, `u ∈ H^γ_c` under `P = T`.
* `Papers.«arxiv-2404.10148».lem_cosAT`, `thm_GraphCosineSimilarity_asymptotic`,
  `thm_GraphCosineSimilarity_jl`, `propo_cosSimProperties_a`, `propo_cosSimProperties_b`,
  `propo_cosSimProperties_b_q1_counterexample`, `propo_cosSimProperties_c`: invariance of cosine
  similarity between `A` and `T`, asymptotic normality, uniform JL guarantees, and `±1`
  preservation.
* `Papers.«arxiv-2404.10148».thm_graphDotProduct_asymptotic`, `thm_graphDotProduct_jl`,
  `lem_STDGeDegree`, `lem_LH1`, `lemma_similarityEstimates_a1`,
  `lemma_similarityEstimates_a2_counterexample`, `lemma_similarityEstimates_a2`,
  `lemma_similarityEstimates_a2_of_zero_one`, `lemma_similarityEstimates_b`: Appendix §B.1 `P = A`
  analogues and similarity ratio bounds.

## Source discrepancies

* `propo_cosSimProperties_b_q1_counterexample`: `propo:cosSimProperties` (b) fails at `q = 1` on
  `K_2 ⊔ K_2`; repaired under `2 ≤ q`.
* `lemma_similarityEstimates_a2_counterexample`: the literal RHS `√(γ / d_v) / √d_u` in
  `eq:similarityEstimates:a2` fails for general weighted adjacency matrices with `γ > 1`;
  repaired to `(γ / √d_v) / √d_u` (`lemma_similarityEstimates_a2`) and recovered for
  `{0, 1}`-matrices (`lemma_similarityEstimates_a2_of_zero_one`).
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Basic Graph Connectivity, Transition Inner Products, and `γ` Bounds -/

section DegreeAndGamma

lemma adjDegree_le_twoHopConn_self {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u : V) :
    adjDegree A u ≤ twoHopConn A u u := by
  rw [adjDegree_def, twoHopConn_def]
  exact Finset.sum_le_sum fun w _ ↦ Nat.le_mul_self (A u w)

lemma twoHopConn_self_le_adjDegree_sq {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u : V) :
    twoHopConn A u u ≤ adjDegree A u ^ 2 := by
  rw [adjDegree_def, twoHopConn_def, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (A u w * A u j)) (Finset.mem_univ w)

lemma inner_rowVecT {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u v : V) :
    ⟪rowVecT A u, rowVecT A v⟫ =
      (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) := by
  rw [rowVecT_eq_smul_rowVecA, rowVecT_eq_smul_rowVecA, inner_smul_left, inner_smul_right,
    conj_trivial, inner_rowVecA]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma norm_sq_rowVecT {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u : V) :
    ‖rowVecT A u‖ ^ 2 = (twoHopConn A u u : ℝ) / (adjDegree A u : ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_rowVecT, sq]

/-- **Degree and 2-hop connectivity lemma (`lemma:degreeAndNeighbor`,
`paper_main_part.tex:195-219`)**. -/
theorem lemma_degreeAndNeighbor {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u v : V) :
    (adjDegree A u ≤ twoHopConn A u u ∧ twoHopConn A u u ≤ adjDegree A u ^ 2) ∧
      (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) =
        ⟪rowVecT A u, rowVecT A v⟫ :=
  ⟨⟨adjDegree_le_twoHopConn_self A u, twoHopConn_self_le_adjDegree_sq A u⟩,
    (inner_rowVecT A u v).symm⟩

private lemma twoHopConn_eq_zero_of_adjDegree_eq_zero {V : Type*} [Fintype V]
    (A : Matrix V V ℕ) {u v : V} (hv : adjDegree A v = 0) : twoHopConn A u v = 0 := by
  rw [adjDegree_def, Finset.sum_eq_zero_iff] at hv
  rw [twoHopConn_def, Finset.sum_eq_zero_iff]
  intro w hw
  rw [hv w hw, mul_zero]

private lemma rowVecA_eq_zero_of_adjDegree_eq_zero {V : Type*} [Fintype V]
    (A : Matrix V V ℕ) {u : V} (hu : adjDegree A u = 0) : rowVecA A u = 0 := by
  have huu := twoHopConn_eq_zero_of_adjDegree_eq_zero A (u := u) hu
  have hnorm : ‖rowVecA A u‖ ^ 2 = 0 := by rw [norm_sq_rowVecA, huu, Nat.cast_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

lemma graphGamma_nonneg {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ) :
    0 ≤ graphGamma A := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact le_trans (by positivity) (div_le_graphGamma A u u)

lemma twoHopConn_le_graphGamma_mul_adjDegree {V : Type*} [Fintype V] [Nonempty V]
    (A : Matrix V V ℕ) (u v : V) :
    (twoHopConn A u v : ℝ) ≤ graphGamma A * (adjDegree A v : ℝ) := by
  rcases Nat.eq_zero_or_pos (adjDegree A v) with hv | hv
  · simp [twoHopConn_eq_zero_of_adjDegree_eq_zero A hv, hv]
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hv)).mp (div_le_graphGamma A u v)

/-- Lower bound `1 ≤ γ` when at least one vertex has positive degree
(`paper_main_part.tex:231`). -/
theorem one_le_graphGamma {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    (hpos : ∃ v : V, 0 < adjDegree A v) : 1 ≤ graphGamma A := by
  obtain ⟨v, hv⟩ := hpos
  have hvR : (0 : ℝ) < (adjDegree A v : ℝ) := Nat.cast_pos.mpr hv
  have h1 : (1 : ℝ) ≤ (twoHopConn A v v : ℝ) / (adjDegree A v : ℝ) :=
    (one_le_div hvR).mpr (Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A v))
  exact h1.trans (div_le_graphGamma A v v)

/-- Upper bound `γ ≤ max_{u, v ∈ V} A_{uv}` (`paper_main_part.tex:231`). -/
theorem graphGamma_le_max_entry {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ) :
    graphGamma A ≤
      ((Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ A p.1 p.2 : ℕ) : ℝ) := by
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ A p.1 p.2
  rw [graphGamma_def, Finset.sup'_le_iff]
  rintro ⟨u, v⟩ _
  rcases Nat.eq_zero_or_pos (adjDegree A v) with hv | hv
  · simp [hv]
  · refine (div_le_iff₀ (Nat.cast_pos.mpr hv)).mpr ?_
    have hnat : twoHopConn A u v ≤ M * adjDegree A v := by
      rw [twoHopConn_def, adjDegree_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hle : A u w ≤ M := Finset.le_sup' (fun p : V × V ↦ A p.1 p.2) (Finset.mem_univ (u, w))
      exact Nat.mul_le_mul_right (A v w) hle
    exact_mod_cast hnat

/-- Specialization `γ = 1` for `{0, 1}`-valued adjacency matrices with at least one nonzero
entry (`paper_main_part.tex:231`). -/
theorem graphGamma_eq_one_of_zero_one {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    (h01 : ∀ u v : V, A u v = 0 ∨ A u v = 1) (hpos : ∃ v : V, 0 < adjDegree A v) :
    graphGamma A = 1 := by
  refine le_antisymm ?_ (one_le_graphGamma A hpos)
  refine (graphGamma_le_max_entry A).trans ?_
  norm_cast
  rw [Finset.sup'_le_iff]
  rintro ⟨u, v⟩ _
  rcases h01 u v with h | h <;> simp [h]

end DegreeAndGamma

/-! ### 2. Dot-Product Projection with `P = T` (`subsec:dotP`) -/

section DotProductT

/-- **Asymptotic normality for `P = T` (`thm:graphDotProductT` (a), `eq:dotANormalityPT`)**. -/
theorem thm_graphDotProductT_asymptotic {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u v : V) :
    AsymptoticallyNormal (fun q (Q : Fin q → Fin (Fintype.card V) → ℝ) ↦
        ⟪gaussianProjectionLinearMap Q (rowVecT A u),
          gaussianProjectionLinearMap Q (rowVecT A v)⟫)
      (fun q ↦ jlGaussianMatrixMeasure q (Fintype.card V))
      ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)))
      ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
          ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
        ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2) := by
  have hclt := cor_CLTDotProd (rowVecT A u) (rowVecT A v)
  rw [inner_rowVecT, norm_sq_rowVecT, norm_sq_rowVecT, div_mul_div_comm] at hclt
  exact hclt

/-- **Finite-sample all-pairs JL bound for `P = T` (`thm:graphDotProductT` (b),
`eq:graphJLDotT`)**. -/
theorem thm_graphDotProductT_jl {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (A : Matrix V V ℕ) (hd : ∀ u : V, 0 < adjDegree A u)
    {q : ℕ} {ε δ : ℝ} (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) *
      Real.log ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q (Fintype.card V)).real
      {Q | ∀ u v : V,
        |⟪gaussianProjectionLinearMap Q (rowVecT A u),
            gaussianProjectionLinearMap Q (rowVecT A v)⟫ -
          (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))| <
        ε * √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))} := by
  let e := (Fintype.equivFin V).symm
  let p : Fin (Fintype.card V) → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun i ↦ rowVecT A (e i)
  have hp : ∀ i, p i ≠ 0 := fun i ↦ rowVecT_ne_zero (hd (e i))
  have hjl := propo_dotProduct_jl_all_pairs hn p hp hε hδ hq
  refine hjl.trans (measureReal_mono (fun Q hQ u v ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hQ ⊢
  have hpair := hQ (Fintype.equivFin V v) (Fintype.equivFin V u)
  dsimp only [p, e] at hpair
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, inner_rowVecT] at hpair
  have hnorm (w : V) : ‖rowVecT A w‖ = √(twoHopConn A w w : ℝ) / (adjDegree A w : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowVecT, Real.sqrt_div (Nat.cast_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hnorm u, hnorm v, mul_assoc ε,
    show (√(twoHopConn A u u : ℝ) / (adjDegree A u : ℝ)) *
        (√(twoHopConn A v v : ℝ) / (adjDegree A v : ℝ)) =
      √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
        ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) by
      rw [div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)],
    ← mul_div_assoc] at hpair
  exact hpair

private lemma q_mul_twoHopConn_sq_le_sum {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} {u v : V} (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q) :
    (q : ℝ) * (twoHopConn A u v : ℝ) ^ 2 ≤
      (twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A u v : ℝ) ^ 2 := by
  have hdv_le : (adjDegree A v : ℝ) ≤ c := (mem_lowDegreeSet_iff A c v).mp hv
  have hdu_ge : graphGamma A ^ 2 * c * (q : ℝ) ≤ (adjDegree A u : ℝ) :=
    (mem_highDegreeSet_iff A c q u).mp hu
  have hnuv_le : (twoHopConn A u v : ℝ) ≤ graphGamma A * (adjDegree A v : ℝ) :=
    twoHopConn_le_graphGamma_mul_adjDegree A u v
  have hnuv_sq : (twoHopConn A u v : ℝ) ^ 2 ≤ graphGamma A ^ 2 * (adjDegree A v : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnuv_le 2
    rwa [mul_pow] at h1
  have h1 : (q : ℝ) * (twoHopConn A u v : ℝ) ^ 2 ≤
      (graphGamma A ^ 2 * c * (q : ℝ)) * (adjDegree A v : ℝ) := by
    calc (q : ℝ) * (twoHopConn A u v : ℝ) ^ 2
        ≤ (q : ℝ) * (graphGamma A ^ 2 * (adjDegree A v : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnuv_sq (Nat.cast_nonneg _)
      _ = (graphGamma A ^ 2 * (adjDegree A v : ℝ) * (q : ℝ)) * (adjDegree A v : ℝ) := by ring
      _ ≤ (graphGamma A ^ 2 * c * (q : ℝ)) * (adjDegree A v : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdv_le (sq_nonneg _)) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
  have h2 : (graphGamma A ^ 2 * c * (q : ℝ)) * (adjDegree A v : ℝ) ≤
      (adjDegree A u : ℝ) * (adjDegree A v : ℝ) :=
    mul_le_mul_of_nonneg_right hdu_ge (Nat.cast_nonneg _)
  have h3 : (adjDegree A u : ℝ) * (adjDegree A v : ℝ) ≤
      (twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) := by
    have huu : (adjDegree A u : ℝ) ≤ (twoHopConn A u u : ℝ) :=
      Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A u)
    have hvv : (adjDegree A v : ℝ) ≤ (twoHopConn A v v : ℝ) :=
      Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A v)
    exact mul_le_mul huu hvv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith [sq_nonneg (twoHopConn A u v : ℝ)]

/-- **High-vs-low degree variance domination for `P = T` (`eq:exLessDev2`,
`paper_main_part.tex:291-296`)**: if `0 < q`, `v ∈ L_c`, and `u ∈ H^γ_c`, then the
expectation `n_{uv} / (d_u d_v)` does not exceed the asymptotic standard deviation. -/
theorem cor_exLessDev2 {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {u v : V}
    (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q) :
    (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ≤
      √((1 : ℝ) / (q : ℝ) *
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
          ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2)) := by
  rcases Nat.eq_zero_or_pos (adjDegree A u) with hdu | hdu
  · simp [hdu]
  rcases Nat.eq_zero_or_pos (adjDegree A v) with hdv | hdv
  · simp [hdv]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hduR : (0 : ℝ) < (adjDegree A u : ℝ) := Nat.cast_pos.mpr hdu
  have hdvR : (0 : ℝ) < (adjDegree A v : ℝ) := Nat.cast_pos.mpr hdv
  have hden_pos : 0 < (adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 * (q : ℝ) := by positivity
  have hnum := q_mul_twoHopConn_sq_le_sum A hv hu
  have hsq : ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2 ≤
      (1 : ℝ) / (q : ℝ) *
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
          ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2) := by
    calc ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2
        = ((q : ℝ) * (twoHopConn A u v : ℝ) ^ 2) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 * (q : ℝ)) := by
          field_simp [hduR.ne', hdvR.ne', hqR.ne']
      _ ≤ ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 * (q : ℝ)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = _ := by field_simp [hduR.ne', hdvR.ne', hqR.ne']
  exact Real.le_sqrt_of_sq_le hsq

end DotProductT

/-! ### 3. Graph Cosine Similarity (`subsec:cosineP`) -/

section GraphCosineSimilarity

/-- **Equality of `P = T` and `P = A` cosine similarities (`lem:cosAT`,
`paper_main_part.tex:334-337`)**. -/
theorem lem_cosAT {V : Type*} [Fintype V] {q : ℕ} (A : Matrix V V ℕ)
    (Q : Fin q → Fin (Fintype.card V) → ℝ) (u v : V) :
    cosineSimilarity (gaussianProjectionLinearMap Q (rowVecT A u))
        (gaussianProjectionLinearMap Q (rowVecT A v)) =
      cosineSimilarity (gaussianProjectionLinearMap Q (rowVecA A u))
        (gaussianProjectionLinearMap Q (rowVecA A v)) ∧
    cosineSimilarity (rowVecT A u) (rowVecT A v) =
      cosineSimilarity (rowVecA A u) (rowVecA A v) ∧
    cosineSimilarity (rowVecA A u) (rowVecA A v) =
      (twoHopConn A u v : ℝ) / √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by
  have hcosA : cosineSimilarity (rowVecA A u) (rowVecA A v) =
      (twoHopConn A u v : ℝ) / √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by
    rw [cosineSimilarity_def, inner_rowVecA, ← Real.sqrt_sq (norm_nonneg (rowVecA A u)),
      ← Real.sqrt_sq (norm_nonneg (rowVecA A v)), norm_sq_rowVecA, norm_sq_rowVecA,
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
  rcases Nat.eq_zero_or_pos (adjDegree A u) with hdu | hdu
  · have hA0 := rowVecA_eq_zero_of_adjDegree_eq_zero A hdu
    have hT0 : rowVecT A u = 0 := by simp [rowVecT_eq_smul_rowVecA, hdu]
    have hnuv : twoHopConn A u v = 0 := by
      rw [twoHopConn_comm]
      exact twoHopConn_eq_zero_of_adjDegree_eq_zero A hdu
    refine ⟨by simp [hA0, hT0], by simp [hA0, hT0], ?_⟩
    rw [hA0, cosineSimilarity_zero_left, hnuv, Nat.cast_zero, zero_div]
  rcases Nat.eq_zero_or_pos (adjDegree A v) with hdv | hdv
  · have hA0 := rowVecA_eq_zero_of_adjDegree_eq_zero A hdv
    have hT0 : rowVecT A v = 0 := by simp [rowVecT_eq_smul_rowVecA, hdv]
    have hnuv : twoHopConn A u v = 0 := twoHopConn_eq_zero_of_adjDegree_eq_zero A hdv
    refine ⟨by simp [hA0, hT0], by simp [hA0, hT0], ?_⟩
    rw [hA0, cosineSimilarity_zero_right, hnuv, Nat.cast_zero, zero_div]
  have hdu_inv : 0 < (adjDegree A u : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hdu)
  have hdv_inv : 0 < (adjDegree A v : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hdv)
  refine ⟨?_, ?_, hcosA⟩
  · rw [rowVecT_eq_smul_rowVecA, rowVecT_eq_smul_rowVecA, map_smul, map_smul,
      cosineSimilarity_smul_left_pos hdu_inv, cosineSimilarity_smul_right_pos hdv_inv]
  · rw [rowVecT_eq_smul_rowVecA, rowVecT_eq_smul_rowVecA,
      cosineSimilarity_smul_left_pos hdu_inv, cosineSimilarity_smul_right_pos hdv_inv]

private lemma two_le_of_cosine_graph_jl_bound {n q : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε : ε ∈ Ioc 0 (0.05 : ℝ)) (hδ : δ ∈ Ioo 0 1)
    (hq : 2 * Real.log (2 * (n : ℝ) * ((n : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ) /
      Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2))) ≤ (q : ℝ)) : 2 ≤ q := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      simpa [Real.exp_neg] using inv_anti₀ (by norm_num) h
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]
    nlinarith only [hh, (Real.exp_pos (1 / 2)).le]
  have harg : Real.exp 1 < 2 * (n : ℝ) * ((n : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ := by
    refine hexp1.trans_lt ?_
    rw [lt_div_iff₀ hδ.1]
    nlinarith only [(by nlinarith only [hn2] : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1)),
      hδ.1, hδ.2, sq_nonneg ε]
  have hlog_num : 1 < Real.log (2 * (n : ℝ) * ((n : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ) :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) harg)
  set b := ε ^ 2 / (2 * (1 + ε * √2))
  have hb_pos : 0 < b := div_pos (sq_pos_of_pos hε.1) (by nlinarith only [hε.1, Real.sqrt_nonneg 2])
  have hb_le : b ≤ 1 / 800 := by
    dsimp [b]; rw [div_le_iff₀ (by nlinarith only [hε.1, Real.sqrt_nonneg 2])]
    nlinarith only [pow_le_pow_left₀ hε.1.le hε.2 2, hε.1, Real.sqrt_nonneg 2]
  have hlog_den : 0 < Real.log (1 + b) ∧ Real.log (1 + b) ≤ 1 / 800 :=
    ⟨Real.log_pos (by linarith [hb_pos]), ((Real.log_le_log (by linarith [hb_pos])
      (by rw [add_comm 1 b]; exact Real.add_one_le_exp b)).trans_eq (Real.log_exp b)).trans hb_le⟩
  have hq_gt : (2 : ℝ) < (q : ℝ) :=
    lt_of_lt_of_le (by rw [lt_div_iff₀ hlog_den.1]; nlinarith only [hlog_num, hlog_den.2]) hq
  exact Nat.cast_le.mp (le_trans (by norm_num) hq_gt.le)

/-- **Asymptotic normality for graph cosine similarity (`thm:GraphCosineSimilarity` (a),
`eq:asymptCosine`)** for `P ∈ {A, T}` and positive-degree nodes `u, v : V`. -/
theorem thm_GraphCosineSimilarity_asymptotic {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {u v : V} (hu : 0 < adjDegree A u) (hv : 0 < adjDegree A v) :
    AsymptoticallyNormal (fun q (Q : Fin q → Fin (Fintype.card V) → ℝ) ↦
        cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
          (gaussianProjectionLinearMap Q (matRowVec P v)))
      (fun q ↦ jlGaussianMatrixMeasure q (Fintype.card V))
      ((twoHopConn A u v : ℝ) / √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)))
      ((1 - (twoHopConn A u v : ℝ) ^ 2 /
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ))) ^ 2) := by
  have hclt := thm_asymptoticNormality (rowVecA_ne_zero hu) (rowVecA_ne_zero hv)
  have hcos := (lem_cosAT (q := 1) A 0 u v).2.2
  have hsq : cosineSimilarity (rowVecA A u) (rowVecA A v) ^ 2 =
      (twoHopConn A u v : ℝ) ^ 2 / ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by
    rw [hcos, div_pow, Real.sq_sqrt (by positivity)]
  rw [hsq, hcos] at hclt
  rcases hP with rfl | rfl
  · simpa only [← rowVecA_def] using hclt
  · simp only [← rowVecT_def]
    convert hclt using 1
    ext q Q
    exact (lem_cosAT A Q u v).1

/-- **Uniform finite-sample JL theorem for graph cosine similarity
(`thm:GraphCosineSimilarity` (b), `paper_main_part.tex:364-371`)** for `P ∈ {A, T}`,
holding simultaneously for all `u, v : V` (including `u = v`). -/
theorem thm_GraphCosineSimilarity_jl {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (A : Matrix V V ℕ) (hd : ∀ u : V, 0 < adjDegree A u)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {q : ℕ} {ε δ : ℝ} (hε : ε ∈ Ioc 0 (0.05 : ℝ)) (hδ : δ ∈ Ioo 0 1)
    (hq : 2 * Real.log (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (1 + ε ^ 2 / 4) / δ) /
      Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2))) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q (Fintype.card V)).real
      {Q | ∀ u v : V,
        |cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
            (gaussianProjectionLinearMap Q (matRowVec P v)) -
          (twoHopConn A u v : ℝ) / √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ))| ≤
        ε * (1 - (twoHopConn A u v : ℝ) ^ 2 /
          ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)))} := by
  have hq2 : 2 ≤ q := two_le_of_cosine_graph_jl_bound hn hε hδ hq
  have hq1 : 1 ≤ q := le_trans (by decide) hq2
  let e := (Fintype.equivFin V).symm
  let p : Fin (Fintype.card V) → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun i ↦ rowVecA A (e i)
  have hp : ∀ i, p i ≠ 0 := fun i ↦ rowVecA_ne_zero (hd (e i))
  have hjl := propo_cosineSimilarity_jl p hp hε hδ hq
  let G_off : Set (Fin q → Fin (Fintype.card V) → ℝ) :=
    {Q | ∀ i j : Fin (Fintype.card V), i < j →
      |cosineSimilarity (gaussianProjectionLinearMap Q (p j))
          (gaussianProjectionLinearMap Q (p i)) -
        cosineSimilarity (p j) (p i)| ≤
      ε * (1 - cosineSimilarity (p j) (p i) ^ 2)}
  let G_diag : Set (Fin q → Fin (Fintype.card V) → ℝ) :=
    {Q | ∀ w : V, cosineSimilarity (gaussianProjectionLinearMap Q (rowVecA A w))
      (gaussianProjectionLinearMap Q (rowVecA A w)) = 1}
  have hae_diag : ∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V), Q ∈ G_diag := by
    simp only [G_diag, mem_ofPred_eq, ae_all_iff]
    intro w
    have hnw := rowVecA_ne_zero (hd w)
    have hself := cosineSimilarity_self_of_ne_zero hnw
    exact (ae_cosineSimilarity_eq_of_abs_eq_one hq1 hnw hnw (by rw [hself, abs_one])).mono
      fun Q hQ ↦ hQ.trans hself
  have heq_meas : (jlGaussianMatrixMeasure q (Fintype.card V)).real G_off =
      (jlGaussianMatrixMeasure q (Fintype.card V)).real (G_off ∩ G_diag) := by
    refine measureReal_congr ?_
    filter_upwards [hae_diag] with Q hQ
    exact ⟨fun h ↦ ⟨h, hQ⟩, fun h ↦ h.1⟩
  have hsub : G_off ∩ G_diag ⊆ {Q | ∀ u v : V,
      |cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
          (gaussianProjectionLinearMap Q (matRowVec P v)) -
        (twoHopConn A u v : ℝ) / √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ))| ≤
      ε * (1 - (twoHopConn A u v : ℝ) ^ 2 /
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)))} := by
    rintro Q ⟨hQ_off, hQ_diag⟩ u v
    have hcos_eq : cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
        (gaussianProjectionLinearMap Q (matRowVec P v)) =
        cosineSimilarity (gaussianProjectionLinearMap Q (rowVecA A u))
          (gaussianProjectionLinearMap Q (rowVecA A v)) := by
      rcases hP with rfl | rfl
      · simp only [← rowVecA_def]
      · simp only [← rowVecT_def]; exact (lem_cosAT A Q u v).1
    rw [hcos_eq]
    have hcos_uv := (lem_cosAT (q := q) A Q u v).2.2
    have hsq_uv : cosineSimilarity (rowVecA A u) (rowVecA A v) ^ 2 =
        (twoHopConn A u v : ℝ) ^ 2 / ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by
      rw [hcos_uv, div_pow, Real.sq_sqrt (by positivity)]
    rw [← hcos_uv, ← hsq_uv]
    rcases lt_trichotomy (Fintype.equivFin V u) (Fintype.equivFin V v) with huv | huv | hvu
    · have hp_uv := hQ_off (Fintype.equivFin V u) (Fintype.equivFin V v) huv
      dsimp only [p, e] at hp_uv
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        cosineSimilarity_symm (gaussianProjectionLinearMap Q (rowVecA A v)),
        cosineSimilarity_symm (rowVecA A v)] at hp_uv
      exact hp_uv
    · obtain rfl : u = v := (Fintype.equivFin V).injective huv
      have h1 := hQ_diag u
      have h2 := cosineSimilarity_self_of_ne_zero (rowVecA_ne_zero (hd u))
      rw [h1, h2]
      norm_num
    · have hp_vu := hQ_off (Fintype.equivFin V v) (Fintype.equivFin V u) hvu
      dsimp only [p, e] at hp_vu
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp_vu
      exact hp_vu
  exact (hjl.trans_eq heq_meas).trans (measureReal_mono hsub (measure_ne_top _ _))

/-- **Cosine-similarity property (a) (`propo:cosSimProperties` (a),
`paper_main_part.tex:392`)**: `cos(X_{u*}, X_{v*}) ∈ [-1, 1]` for all `u, v : V`. -/
theorem propo_cosSimProperties_a {V : Type*} [Fintype V] {q : ℕ} (P : Matrix V V ℝ)
    (Q : Fin q → Fin (Fintype.card V) → ℝ) (u v : V) :
    cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
      (gaussianProjectionLinearMap Q (matRowVec P v)) ∈ Icc (-1 : ℝ) 1 :=
  cosineSimilarity_mem_Icc _ _

/-- **Cosine-similarity property (b) (`propo:cosSimProperties` (b),
`paper_main_part.tex:393`, repaired for `2 ≤ q`)**: almost surely `|cos(X_{u*}, X_{v*})| = 1`
if and only if `|cos(P_{u*}, P_{v*})| = 1` (note: fails at `q = 1`, see
`cor_cosineEqual1_counterexample`). -/
theorem propo_cosSimProperties_b {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {q : ℕ} (hq : 2 ≤ q) {u v : V} (hu : 0 < adjDegree A u) (hv : 0 < adjDegree A v) :
    (∀ᵐ Q ∂jlGaussianMatrixMeasure q (Fintype.card V),
      |cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
        (gaussianProjectionLinearMap Q (matRowVec P v))| = 1) ↔
      |cosineSimilarity (matRowVec P u) (matRowVec P v)| = 1 := by
  rcases hP with rfl | rfl
  · simp only [← rowVecA_def]
    exact cor_cosineEqual1 hq (rowVecA_ne_zero hu) (rowVecA_ne_zero hv)
  · simp only [← rowVecT_def]
    exact cor_cosineEqual1 hq (rowVecT_ne_zero hu) (rowVecT_ne_zero hv)

/-- **Counterexample (`propo:cosSimProperties` (b) at `q = 1`)**: on `K_2 ⊔ K_2` (`SimpleGraph
(Fin 4)` with edges `0-1` and `2-3`), every vertex has positive degree and
`cos(P_{0*}, P_{2*}) = 0`, yet at `q = 1`, `|cos(X_{0*}, X_{2*})| = 1` almost surely. -/
theorem propo_cosSimProperties_b_q1_counterexample :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
        symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
    let A : Matrix (Fin 4) (Fin 4) ℕ := G.adjMatrix ℕ
    (∀ w : Fin 4, 0 < adjDegree A w) ∧
      cosineSimilarity (rowVecA A 0) (rowVecA A 2) = 0 ∧
      cosineSimilarity (rowVecT A 0) (rowVecT A 2) = 0 ∧
      (∀ᵐ Q ∂jlGaussianMatrixMeasure 1 (Fintype.card (Fin 4)),
        |cosineSimilarity (gaussianProjectionLinearMap Q (rowVecA A 0))
          (gaussianProjectionLinearMap Q (rowVecA A 2))| = 1 ∧
        |cosineSimilarity (gaussianProjectionLinearMap Q (rowVecT A 0))
          (gaussianProjectionLinearMap Q (rowVecT A 2))| = 1) := by
  intro G A
  have hd : ∀ w : Fin 4, 0 < adjDegree A w := fun w ↦ by
    fin_cases w <;> simp [adjDegree_def, A, G]
  have h02 : twoHopConn A 0 2 = 0 := by
    simp [twoHopConn_def, A, G]
  have hcosA : cosineSimilarity (rowVecA A 0) (rowVecA A 2) = 0 := by
    rw [cosineSimilarity_def, inner_rowVecA, h02, Nat.cast_zero, zero_div]
  have hcosT : cosineSimilarity (rowVecT A 0) (rowVecT A 2) = 0 := by
    rw [← (lem_cosAT (q := 1) A 0 0 2).2.1] at hcosA
    exact hcosA
  refine ⟨hd, hcosA, hcosT, ?_⟩
  have hae (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
      ∀ᵐ Q ∂jlGaussianMatrixMeasure 1 (Fintype.card (Fin 4)),
        gaussianProjectionLinearMap Q v ≠ 0 :=
    (ae_ne_zero_of_multivariateGaussian (q := 1) one_pos
      (hasLaw_unnormalizedProjLinearMap_unitVec (q := 1) (n := 4)
        (norm_unitVec_of_ne_zero hv))).mono fun Q hQ h0 ↦ hQ <| by
      rw [unitVec_def, map_smul, unnormalizedProjLinearMap_eq_smul one_pos, smul_smul,
        mul_comm, h0, smul_zero]
  let e0 : EuclideanSpace ℝ (Fin 4) := rowVecA A 0
  let e2 : EuclideanSpace ℝ (Fin 4) := rowVecA A 2
  have hAE : ∀ᵐ Q ∂jlGaussianMatrixMeasure 1 (Fintype.card (Fin 4)),
      |cosineSimilarity (gaussianProjectionLinearMap Q e0)
        (gaussianProjectionLinearMap Q e2)| = 1 := by
    refine ((hae e0 (rowVecA_ne_zero (hd 0))).and (hae e2 (rowVecA_ne_zero (hd 2)))).mono
      fun Q ⟨hQ0, hQ2⟩ ↦ ?_
    have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
      rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs]
    have hnz {z : EuclideanSpace ℝ (Fin 1)} (hz : z ≠ 0) : z 0 ≠ 0 :=
      fun h ↦ hz (by ext i; fin_cases i; exact h)
    rw [cosineSimilarity_def, show ⟪gaussianProjectionLinearMap Q e0,
        gaussianProjectionLinearMap Q e2⟫ =
        (gaussianProjectionLinearMap Q e0 0) * (gaussianProjectionLinearMap Q e2 0) by
      simp [PiLp.inner_apply, mul_comm], hnorm _, hnorm _, abs_div, abs_mul, abs_mul, abs_abs,
      abs_abs, div_self (mul_ne_zero (abs_ne_zero.mpr (hnz hQ0)) (abs_ne_zero.mpr (hnz hQ2)))]
  refine hAE.mono fun Q hQ ↦ ⟨hQ, ?_⟩
  rwa [(lem_cosAT (q := 1) A Q 0 2).1]

/-- **Cosine-similarity property (c) (`propo:cosSimProperties` (c),
`paper_main_part.tex:394-402`)**: uniform `±ε` interval guarantee for all `u, v : V`. -/
theorem propo_cosSimProperties_c {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (A : Matrix V V ℕ) (hd : ∀ u : V, 0 < adjDegree A u)
    (P : Matrix V V ℝ) (hP : P = A.map Nat.cast ∨ P = transitionMatrix A)
    {q : ℕ} {ε δ : ℝ} (hε : ε ∈ Ioc 0 (0.05 : ℝ)) (hδ : δ ∈ Ioo 0 1)
    (hq : 2 * Real.log (2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (1 + ε ^ 2 / 4) / δ) /
      Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2))) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q (Fintype.card V)).real
      {Q | ∀ u v : V,
        cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
          (gaussianProjectionLinearMap Q (matRowVec P v)) ∈
          Icc (cosineSimilarity (matRowVec P u) (matRowVec P v) - ε)
            (cosineSimilarity (matRowVec P u) (matRowVec P v) + ε)} := by
  have hjl := thm_GraphCosineSimilarity_jl hn A hd P hP hε hδ hq
  refine hjl.trans (measureReal_mono (fun Q hQ u v ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hQ ⊢
  have hQ_uv := hQ u v
  have hcos_P : cosineSimilarity (matRowVec P u) (matRowVec P v) =
      (twoHopConn A u v : ℝ) / √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by
    rcases hP with rfl | rfl
    · simp only [← rowVecA_def]; exact (lem_cosAT (q := q) A Q u v).2.2
    · simp only [← rowVecT_def]
      exact (lem_cosAT (q := q) A Q u v).2.1.trans (lem_cosAT (q := q) A Q u v).2.2
  have hsq_P : cosineSimilarity (matRowVec P u) (matRowVec P v) ^ 2 =
      (twoHopConn A u v : ℝ) ^ 2 / ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by
    rw [hcos_P, div_pow, Real.sq_sqrt (by positivity)]
  rw [← hcos_P, ← hsq_P] at hQ_uv
  have hnonneg : 0 ≤ (twoHopConn A u v : ℝ) ^ 2 /
      ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) := by positivity
  rw [← hsq_P] at hnonneg
  have hle : ε * (1 - cosineSimilarity (matRowVec P u) (matRowVec P v) ^ 2) ≤ ε :=
    mul_le_of_le_one_right hε.1.le (by linarith)
  have hdiff := abs_sub_le_iff.mp (hQ_uv.trans hle)
  exact ⟨by linarith [hdiff.2], by linarith [hdiff.1]⟩

end GraphCosineSimilarity

/-! ### 4. Dot-Product Projection with `P = A` (Appendix §B.1) -/

section DotProductA

/-- **Asymptotic normality for `P = A` (`thm:graphDotProduct` (a), `eq:dotANormalityPA`)**. -/
theorem thm_graphDotProduct_asymptotic {V : Type*} [Fintype V] (A : Matrix V V ℕ) (u v : V) :
    AsymptoticallyNormal (fun q (Q : Fin q → Fin (Fintype.card V) → ℝ) ↦
        ⟪gaussianProjectionLinearMap Q (rowVecA A u),
          gaussianProjectionLinearMap Q (rowVecA A v)⟫)
      (fun q ↦ jlGaussianMatrixMeasure q (Fintype.card V))
      (twoHopConn A u v : ℝ)
      ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) := by
  have hclt := cor_CLTDotProd (rowVecA A u) (rowVecA A v)
  rw [inner_rowVecA, norm_sq_rowVecA, norm_sq_rowVecA] at hclt
  exact hclt

/-- **Finite-sample all-pairs JL bound for `P = A` (`thm:graphDotProduct` (b),
`eq:JLDotAdjec`)**. -/
theorem thm_graphDotProduct_jl {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (A : Matrix V V ℕ) (hd : ∀ u : V, 0 < adjDegree A u)
    {q : ℕ} {ε δ : ℝ} (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) *
      Real.log ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q (Fintype.card V)).real
      {Q | ∀ u v : V,
        |⟪gaussianProjectionLinearMap Q (rowVecA A u),
            gaussianProjectionLinearMap Q (rowVecA A v)⟫ - (twoHopConn A u v : ℝ)| <
        ε * √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ))} := by
  let e := (Fintype.equivFin V).symm
  let p : Fin (Fintype.card V) → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun i ↦ rowVecA A (e i)
  have hp : ∀ i, p i ≠ 0 := fun i ↦ rowVecA_ne_zero (hd (e i))
  have hjl := propo_dotProduct_jl_all_pairs hn p hp hε hδ hq
  refine hjl.trans (measureReal_mono (fun Q hQ u v ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hQ ⊢
  have hpair := hQ (Fintype.equivFin V v) (Fintype.equivFin V u)
  dsimp only [p, e] at hpair
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, inner_rowVecA] at hpair
  have hnorm (w : V) : ‖rowVecA A w‖ = √(twoHopConn A w w : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rowVecA]
  rw [hnorm u, hnorm v, mul_assoc ε, ← Real.sqrt_mul (Nat.cast_nonneg _)] at hpair
  exact hpair

/-- **Standard deviation lower bound for `P = A` (`lem:STDGeDegree`, `eq:STDGeDegree`)**. -/
theorem lem_STDGeDegree {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {u v : V}
    (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q) :
    graphGamma A * (adjDegree A v : ℝ) ≤
      √(((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) /
        (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdv_le : (adjDegree A v : ℝ) ≤ c := (mem_lowDegreeSet_iff A c v).mp hv
  have hdu_ge : graphGamma A ^ 2 * c * (q : ℝ) ≤ (adjDegree A u : ℝ) :=
    (mem_highDegreeSet_iff A c q u).mp hu
  have h1 : graphGamma A ^ 2 * (adjDegree A v : ℝ) ^ 2 ≤
      ((adjDegree A u : ℝ) * (adjDegree A v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) / (q : ℝ) := by
    rw [le_div_iff₀ hqR]
    calc graphGamma A ^ 2 * (adjDegree A v : ℝ) ^ 2 * (q : ℝ)
        = (graphGamma A ^ 2 * (adjDegree A v : ℝ) * (q : ℝ)) * (adjDegree A v : ℝ) := by ring
      _ ≤ (graphGamma A ^ 2 * c * (q : ℝ)) * (adjDegree A v : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdv_le (sq_nonneg _)) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ ≤ (adjDegree A u : ℝ) * (adjDegree A v : ℝ) :=
          mul_le_mul_of_nonneg_right hdu_ge (Nat.cast_nonneg _)
      _ ≤ (adjDegree A u : ℝ) * (adjDegree A v : ℝ) + (twoHopConn A u v : ℝ) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ((adjDegree A u : ℝ) * (adjDegree A v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) / (q : ℝ) ≤
      ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) / (q : ℝ) := by
    have huu : (adjDegree A u : ℝ) ≤ (twoHopConn A u u : ℝ) :=
      Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A u)
    have hvv : (adjDegree A v : ℝ) ≤ (twoHopConn A v v : ℝ) :=
      Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A v)
    gcongr
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow]
  exact h1.trans h2

/-- **Expectation vs standard deviation for `P = A` (`lem:LH1`, `eq:exLessDev`)**. -/
theorem lem_LH1 {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {u v : V}
    (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q) :
    (twoHopConn A u v : ℝ) ≤
      √(((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A u v : ℝ) ^ 2) /
        (q : ℝ)) :=
  (twoHopConn_le_graphGamma_mul_adjDegree A u v).trans (lem_STDGeDegree A hq hv hu)

/-- **Low-degree variance bound (`paper_appendix.tex:1443-1449`)**: for `w, v ∈ L_c`, the
variance `(n_{ww} n_{vv} + n_{wv}^2) / q` is at most `2 * c^4 / q`. -/
theorem lowDegree_variance_le {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    {c : ℝ} (q : ℕ) {w v : V} (hw : w ∈ lowDegreeSet A c) (hv : v ∈ lowDegreeSet A c) :
    ((twoHopConn A w w : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A w v : ℝ) ^ 2) / (q : ℝ) ≤
      c ^ 4 * (2 / (q : ℝ)) := by
  have hdw : (adjDegree A w : ℝ) ≤ c := (mem_lowDegreeSet_iff A c w).mp hw
  have hdv : (adjDegree A v : ℝ) ≤ c := (mem_lowDegreeSet_iff A c v).mp hv
  have hww : (twoHopConn A w w : ℝ) ≤ (adjDegree A w : ℝ) ^ 2 := by
    exact_mod_cast twoHopConn_self_le_adjDegree_sq A w
  have hvv : (twoHopConn A v v : ℝ) ≤ (adjDegree A v : ℝ) ^ 2 := by
    exact_mod_cast twoHopConn_self_le_adjDegree_sq A v
  have hwv : twoHopConn A w v ≤ adjDegree A w * adjDegree A v := by
    rw [twoHopConn_def, adjDegree_def, adjDegree_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (A w x * A v j)) (Finset.mem_univ x)
  have hwvR : (twoHopConn A w v : ℝ) ^ 2 ≤ (adjDegree A w : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hwv :
      (twoHopConn A w v : ℝ) ≤ (adjDegree A w : ℝ) * (adjDegree A v : ℝ)) 2
    rwa [mul_pow] at h1
  have hc_nn : 0 ≤ c := le_trans (Nat.cast_nonneg _) hdw
  have hdw_sq : (adjDegree A w : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdw 2
  have hdv_sq : (adjDegree A v : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdv 2
  have hprod : (adjDegree A w : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 ≤ c ^ 4 := by
    calc (adjDegree A w : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 ≤ c ^ 2 * c ^ 2 := by gcongr
      _ = c ^ 4 := by ring
  have hnum : (twoHopConn A w w : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A w v : ℝ) ^ 2 ≤
      2 * c ^ 4 := by
    have hmul : (twoHopConn A w w : ℝ) * (twoHopConn A v v : ℝ) ≤
        (adjDegree A w : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2 := by gcongr
    linarith
  calc ((twoHopConn A w w : ℝ) * (twoHopConn A v v : ℝ) + (twoHopConn A w v : ℝ) ^ 2) / (q : ℝ)
      ≤ (2 * c ^ 4) / (q : ℝ) := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = c ^ 4 * (2 / (q : ℝ)) := by ring

/-- **Similarity estimates part (a.1) (`lemma:similarityEstimates`, `eq:similarityEstimates:a1`)**:
`n_{uv} / (d_u d_v) ≤ γ / d_u`. -/
theorem lemma_similarityEstimates_a1 {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    (u v : V) :
    (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ≤
      graphGamma A / (adjDegree A u : ℝ) := by
  rcases Nat.eq_zero_or_pos (adjDegree A v) with hv | hv
  · simp [hv, div_nonneg (graphGamma_nonneg A) (Nat.cast_nonneg _)]
  · calc (twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))
        = ((twoHopConn A u v : ℝ) / (adjDegree A v : ℝ)) / (adjDegree A u : ℝ) := by ring
      _ ≤ graphGamma A / (adjDegree A u : ℝ) :=
          div_le_div_of_nonneg_right (div_le_graphGamma A u v) (Nat.cast_nonneg _)

/-- **Counterexample (`lemma:similarityEstimates` (a), `eq:similarityEstimates:a2`)**:
for general weighted adjacency matrices `A : Matrix V V ℕ` with `γ > 1`, the literal upper bound
`√(n_{uu} n_{vv}) / (d_u d_v) ≤ √(γ / d_v) / √d_u` fails (`A_{01} = A_{10} = 2`, `A_{ii} = 0`,
`d = 2`, `γ = 2`, LHS `1 > 1 / √2` RHS). -/
theorem lemma_similarityEstimates_a2_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 0 else 2
    (∀ u : Fin 2, 0 < adjDegree A u) ∧
      √(graphGamma A / (adjDegree A 0 : ℝ)) * (1 / √(adjDegree A 0 : ℝ)) <
        √((twoHopConn A 0 0 : ℝ) * (twoHopConn A 0 0 : ℝ)) /
          ((adjDegree A 0 : ℝ) * (adjDegree A 0 : ℝ)) := by
  intro A
  have hd0 : adjDegree A 0 = 2 := by simp [adjDegree_def, A, Fin.sum_univ_two]
  have hd1 : adjDegree A 1 = 2 := by simp [adjDegree_def, A, Fin.sum_univ_two]
  have h00 : twoHopConn A 0 0 = 4 := by simp [twoHopConn_def, A, Fin.sum_univ_two]
  have h01 : twoHopConn A 0 1 = 0 := by simp [twoHopConn_def, A, Fin.sum_univ_two]
  have h10 : twoHopConn A 1 0 = 0 := by simp [twoHopConn_def, A, Fin.sum_univ_two]
  have h11 : twoHopConn A 1 1 = 4 := by simp [twoHopConn_def, A, Fin.sum_univ_two]
  have hgamma : graphGamma A = 2 := by
    refine le_antisymm ?_ ?_
    · rw [graphGamma_def, Finset.sup'_le_iff]
      rintro ⟨u, v⟩ _
      fin_cases u <;> fin_cases v <;> simp [hd0, hd1, h00, h01, h10, h11] <;> norm_num
    · have h := div_le_graphGamma A 0 0
      rw [hd0, h00] at h
      norm_num at h
      exact h
  refine ⟨fun u ↦ by fin_cases u <;> simp [hd0, hd1], ?_⟩
  rw [hgamma, hd0, h00]
  norm_num
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  norm_num
  exact inv_lt_one_of_one_lt₀ (by
    have hpos : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

/-- Literal universal statement of `eq:similarityEstimates:a2` fails for general weighted `A`. -/
theorem lemma_similarityEstimates_a2_literal_false :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (A : Matrix V V ℕ) (u v : V),
      (∀ w : V, 0 < adjDegree A w) →
      √(twoHopConn A v v : ℝ) / (adjDegree A v : ℝ) * (1 / √(adjDegree A u : ℝ)) ≤
        √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ∧
      √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ≤
        √(graphGamma A / (adjDegree A v : ℝ)) * (1 / √(adjDegree A u : ℝ))) := by
  intro h
  obtain ⟨hd, hlt⟩ := lemma_similarityEstimates_a2_counterexample
  exact absurd (h (Fin 2) (Matrix.of fun i j ↦ if i = j then 0 else 2) 0 0 hd).2 hlt.not_ge

/-- **Similarity estimates part (a.2) (`lemma:similarityEstimates`, `eq:similarityEstimates:a2`,
repaired for weighted `A`)**:
`√n_{vv} / d_v * (1 / √d_u) ≤ √(n_{uu} n_{vv}) / (d_u d_v) ≤ (γ / √d_v) * (1 / √d_u)`.
The literal paper bound `√(γ / d_v)` drops a factor of `√γ` when `γ > 1`
(`lemma_similarityEstimates_a2_counterexample`); it holds for `{0, 1}`-matrices
(`lemma_similarityEstimates_a2_of_zero_one`). -/
theorem lemma_similarityEstimates_a2 {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    (u v : V) :
    √(twoHopConn A v v : ℝ) / (adjDegree A v : ℝ) * (1 / √(adjDegree A u : ℝ)) ≤
        √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ∧
      √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ≤
        (graphGamma A / √(adjDegree A v : ℝ)) * (1 / √(adjDegree A u : ℝ)) := by
  rcases Nat.eq_zero_or_pos (adjDegree A u) with hdu | hdu
  · simp [hdu]
  rcases Nat.eq_zero_or_pos (adjDegree A v) with hdv | hdv
  · simp [hdv]
  have hduR : (0 : ℝ) < (adjDegree A u : ℝ) := Nat.cast_pos.mpr hdu
  have hdvR : (0 : ℝ) < (adjDegree A v : ℝ) := Nat.cast_pos.mpr hdv
  have huu_lo : (adjDegree A u : ℝ) ≤ (twoHopConn A u u : ℝ) :=
    Nat.cast_le.mpr (adjDegree_le_twoHopConn_self A u)
  have huu_hi : (twoHopConn A u u : ℝ) ≤ graphGamma A * (adjDegree A u : ℝ) :=
    twoHopConn_le_graphGamma_mul_adjDegree A u u
  have hvv_hi : (twoHopConn A v v : ℝ) ≤ graphGamma A * (adjDegree A v : ℝ) :=
    twoHopConn_le_graphGamma_mul_adjDegree A v v
  have hsdu : √(adjDegree A u : ℝ) ^ 2 = (adjDegree A u : ℝ) := Real.sq_sqrt hduR.le
  refine ⟨?_, ?_⟩
  · have h1 : (adjDegree A u : ℝ) * (twoHopConn A v v : ℝ) ≤
        (twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) :=
      mul_le_mul_of_nonneg_right huu_lo (Nat.cast_nonneg _)
    have hs := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h1) (mul_pos hduR hdvR).le
    refine hs.trans_eq' ?_
    rw [Real.sqrt_mul hduR.le]
    field_simp [(Real.sqrt_pos.mpr hduR).ne', hduR.ne', hdvR.ne']
    rw [hsdu]; ring
  · have h1 : (twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) ≤
        (graphGamma A * (adjDegree A u : ℝ)) * (graphGamma A * (adjDegree A v : ℝ)) :=
      mul_le_mul huu_hi hvv_hi (Nat.cast_nonneg _)
        (mul_nonneg (graphGamma_nonneg A) hduR.le)
    have hs := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h1) (mul_pos hduR hdvR).le
    refine hs.trans_eq ?_
    have hprod_eq : (graphGamma A * (adjDegree A u : ℝ)) * (graphGamma A * (adjDegree A v : ℝ)) =
        graphGamma A ^ 2 * ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) := by ring
    rw [hprod_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (graphGamma_nonneg A),
      Real.sqrt_mul hduR.le]
    field_simp [(Real.sqrt_pos.mpr hduR).ne', (Real.sqrt_pos.mpr hdvR).ne', hduR.ne', hdvR.ne']
    rw [hsdu, Real.sq_sqrt hdvR.le]

/-- Specialization of `eq:similarityEstimates:a2` for `{0, 1}`-valued adjacency matrices
(`γ = 1`), where the literal paper RHS holds. -/
theorem lemma_similarityEstimates_a2_of_zero_one {V : Type*} [Fintype V] [Nonempty V]
    (A : Matrix V V ℕ) (h01 : ∀ u v : V, A u v = 0 ∨ A u v = 1)
    (hpos : ∃ w : V, 0 < adjDegree A w) (u v : V) :
    √(twoHopConn A v v : ℝ) / (adjDegree A v : ℝ) * (1 / √(adjDegree A u : ℝ)) ≤
        √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ∧
      √((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ)) /
          ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) ≤
        √(graphGamma A / (adjDegree A v : ℝ)) * (1 / √(adjDegree A u : ℝ)) := by
  have h := lemma_similarityEstimates_a2 A u v
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [graphGamma_eq_one_of_zero_one A h01 hpos, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- **Similarity estimates part (b) (`lemma:similarityEstimates` (b),
`paper_appendix.tex:1473-1476`)**: for `0 < q`, `0 < d_v`, `u ∈ H^γ_c`, and `v ∈ L_c`,
`γ / d_u ≤ √((1/q) * [n_{uu} n_{vv} / (d_u^2 d_v^2) + (n_{uv} / (d_u d_v))^2])`. -/
theorem lemma_similarityEstimates_b {V : Type*} [Fintype V] [Nonempty V] (A : Matrix V V ℕ)
    {c : ℝ} {q : ℕ} (hq : 0 < q) {u v : V} (hdv : 0 < adjDegree A v)
    (hv : v ∈ lowDegreeSet A c) (hu : u ∈ highDegreeSet A c q) :
    graphGamma A / (adjDegree A u : ℝ) ≤
      √((1 : ℝ) / (q : ℝ) *
        ((twoHopConn A u u : ℝ) * (twoHopConn A v v : ℝ) /
            ((adjDegree A u : ℝ) ^ 2 * (adjDegree A v : ℝ) ^ 2) +
          ((twoHopConn A u v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ))) ^ 2)) := by
  rcases Nat.eq_zero_or_pos (adjDegree A u) with hdu | hdu
  · simp [hdu]
  have hduR : (0 : ℝ) < (adjDegree A u : ℝ) := Nat.cast_pos.mpr hdu
  have hdvR : (0 : ℝ) < (adjDegree A v : ℝ) := Nat.cast_pos.mpr hdv
  have hstd := lem_STDGeDegree A hq hv hu
  have hmul := div_le_div_of_nonneg_right hstd (mul_pos hduR hdvR).le
  have hrew_l : graphGamma A * (adjDegree A v : ℝ) / ((adjDegree A u : ℝ) * (adjDegree A v : ℝ)) =
      graphGamma A / (adjDegree A u : ℝ) := by field_simp [hduR.ne', hdvR.ne']
  rw [hrew_l] at hmul
  refine hmul.trans_eq ?_
  conv_lhs => rw [← Real.sqrt_sq (mul_pos hduR hdvR).le, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hduR.ne', hdvR.ne', (Nat.cast_pos.mpr hq).ne']

end DotProductA

end Papers.arxiv_2404_10148
