module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EnergySurplus
public import PaperLib.Combinatorics.Hypergraph.MaxCut
public import PaperLib.Probability.Concentration.MatrixBernstein.Oliveira
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Sampling Edge-Colored Multi-Graphs and Energy-to-Surplus Bounds

This module formalizes Section 4 (`\label{sect:colored}`, *Sampling colored multi-graphs*) of
Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under
standard Lean axioms:

1. **Edge-colored multi-graph sampling model**:
   For a finite `2`-uniform multi-hypergraph `G : MultiHypergraph V E` with edge coloring
   `φ : E → ι`, we define `colorSubgraph G φ i`, `colorAdjMatrix G φ i`, `sampledSubgraph G φ ω`
   (retaining active edges `e ∈ G.edges` with `ω (φ e) = 1`), `sampledAdjMatrix G φ ω`, and
   `colorSampleMeasure ι pu := Measure.pi (fun _ : ι ↦ Ber((1 : ℕ), 0, pu))`.
2. **Operator-norm concentration**:
   Via a symmetric nonnegative row-sum spectral bound and Oliveira's uncentered Matrix Bernstein
   inequality (`Matrix.oliveira_matrix_bernstein_norm`), if `G.maxDegree ≤ Δ` and
   `∀ i, (colorSubgraph G φ i).maxDegree ≤ D`, then for all `t ≥ 0` on nonempty `G.verts`
   (`colored_sampling_opNorm_tail`, and unconditionally for `t > 0` in
   `colored_sampling_opNorm_tail_of_pos`),
   `ℙ(‖p A - B‖ ≥ t) ≤ 2 |V(G)| exp(-t^2 / (8 p Δ D + 4 D t))`.
3. **Expected spectral energy lower bound**:
   Combining Frobenius-squared variance lower bounds, the spectral norm tail bound at
   `t = 20 log m √(Δ D)`, and `Matrix.IsHermitian.sum_sq_le_l2_opNorm_mul_energy` after reducing
   to `G.nonIsolatedVerts`, `expected_energy_sub_sampled_ge` proves
   `𝔼[𝓔(p A - B)] ≥ c (p m / (√(Δ D) log m))` for a universal constant `c > 0`.
4. **Expected cut-surplus lower bound with deterministic shift**:
   Using submatrix cut-surplus monotonicity (`Matrix.cutSurplus_submatrix_le`), convexity of
   `Matrix.cutSurplus`, `Matrix.IsHermitian.energy_div_log_le_cutSurplus`, and
   `Matrix.IsHermitian.energy_add_le`, `expected_cutSurplus_add_sampled_ge` proves that for every
   symmetric zero-diagonal `M : Matrix G.verts G.verts ℝ`,
   `𝔼[sp(M + B)] ≥ c (p m / (√(Δ D) (log m)^2))`.

## Main declarations

- `Papers.arxiv_2410_01682.colorSubgraph`, `Papers.arxiv_2410_01682.colorAdjMatrix`,
  `Papers.arxiv_2410_01682.sampledSubgraph`, `Papers.arxiv_2410_01682.sampledAdjMatrix`,
  `Papers.arxiv_2410_01682.colorSampleMeasure`
- `Papers.arxiv_2410_01682.colored_sampling_opNorm_tail_of_pos`,
  `Papers.arxiv_2410_01682.colored_sampling_opNorm_tail`,
  `Papers.arxiv_2410_01682.not_colored_sampling_opNorm_tail_empty_zero`
- `Papers.arxiv_2410_01682.expected_energy_sub_sampled_ge_explicit`,
  `Papers.arxiv_2410_01682.expected_energy_sub_sampled_ge`
- `Papers.arxiv_2410_01682.expected_cutSurplus_add_sampled_ge_explicit`,
  `Papers.arxiv_2410_01682.expected_cutSurplus_add_sampled_ge`,
  `Papers.arxiv_2410_01682.exists_colored_sampling_regime_witness`

## Source correspondence

- `main.tex`, Section 4 (`\label{sect:colored}`, lines 383–474):
  - Setup (lines 389–391): `colorSubgraph`, `colorAdjMatrix`, `sampledSubgraph`,
    `sampledAdjMatrix`, `colorSampleMeasure`.
  - `\label{lemma:colored_sampling}` (lines 403–418): `colored_sampling_opNorm_tail_of_pos`,
    `colored_sampling_opNorm_tail`.
  - `\label{lemma:large_energy}` (lines 422–447): `expected_energy_sub_sampled_ge_explicit`,
    `expected_energy_sub_sampled_ge`.
  - `\label{lemma:ultimate}` (lines 451–474): `expected_cutSurplus_add_sampled_ge_explicit`,
    `expected_cutSurplus_add_sampled_ge`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Finset Matrix.Norms.L2Operator ProbabilityTheory unitInterval

namespace Papers.arxiv_2410_01682

/-! ### 1. Edge-Colored Multi-Graph Sampling Setup and Basic Identities -/

section Setup

variable {V E ι : Type*}

/-- The color-`i` sub-multi-hypergraph of `G` under edge coloring `φ : E → ι`, retaining
`G.verts` and keeping active edges `e ∈ G.edges` with `φ e = i`. -/
@[expose] def colorSubgraph [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    MultiHypergraph V E where
  verts := G.verts
  edges := G.edges.filter fun e ↦ φ e = i
  inc := fun e ↦ if φ e = i then G.inc e else ∅
  inc_subset_verts e he := by
    rw [Finset.mem_filter] at he; split_ifs
    · exact G.inc_subset_verts he.1
    · exact Finset.empty_subset _
  inc_eq_empty_of_notMem e he := by
    rw [Finset.mem_filter, not_and_or] at he
    rcases he with heG | _ <;> split_ifs
    · exact G.inc_eq_empty_of_notMem heG
    · rfl
    · rfl

lemma colorSubgraph_def [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    (colorSubgraph G φ i).verts = G.verts ∧
      (colorSubgraph G φ i).edges = G.edges.filter (fun e ↦ φ e = i) ∧
      ∀ e, (colorSubgraph G φ i).inc e = if φ e = i then G.inc e else ∅ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp] lemma colorSubgraph_verts [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    (colorSubgraph G φ i).verts = G.verts := rfl

@[simp] lemma colorSubgraph_edges [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    (colorSubgraph G φ i).edges = G.edges.filter (fun e ↦ φ e = i) := rfl

lemma mem_colorSubgraph_edges_iff [DecidableEq ι] {G : MultiHypergraph V E} {φ : E → ι}
    {i : ι} {e : E} : e ∈ (colorSubgraph G φ i).edges ↔ e ∈ G.edges ∧ φ e = i := by
  simp [colorSubgraph_edges]

@[simp] lemma colorSubgraph_inc [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι)
    (e : E) : (colorSubgraph G φ i).inc e = if φ e = i then G.inc e else ∅ := rfl

theorem isSubhypergraph_colorSubgraph [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι)
    (i : ι) : (colorSubgraph G φ i).IsSubhypergraph G := by
  rw [MultiHypergraph.isSubhypergraph_iff]
  refine ⟨Subset.rfl, Finset.filter_subset _ _, fun e he ↦ ?_⟩
  rw [mem_colorSubgraph_edges_iff] at he; simp [he.2]

theorem isUniform_colorSubgraph [DecidableEq ι] {G : MultiHypergraph V E} {r : ℕ}
    (hG : G.IsUniform r) (φ : E → ι) (i : ι) : (colorSubgraph G φ i).IsUniform r := by
  rw [MultiHypergraph.isUniform_iff] at hG ⊢
  intro e he; rw [mem_colorSubgraph_edges_iff] at he; simp [he.2, hG e he.1]

/-- The real adjacency matrix of color class `i` on `G.verts`. -/
@[expose] noncomputable def colorAdjMatrix [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι)
    (i : ι) : Matrix G.verts G.verts ℝ :=
  Matrix.of fun u v ↦ ((colorSubgraph G φ i).pairCodegree u.1 v.1 : ℝ)

lemma colorAdjMatrix_def [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    colorAdjMatrix G φ i =
      Matrix.of (fun u v : G.verts ↦ ((colorSubgraph G φ i).pairCodegree u.1 v.1 : ℝ)) := rfl

@[simp] lemma colorAdjMatrix_apply [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι)
    (u v : G.verts) :
    colorAdjMatrix G φ i u v = ((colorSubgraph G φ i).pairCodegree u.1 v.1 : ℝ) := rfl

theorem isSymm_colorAdjMatrix [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    (colorAdjMatrix G φ i).IsSymm := (colorSubgraph G φ i).isSymm_adjMatrix

theorem isHermitian_colorAdjMatrix [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι) :
    (colorAdjMatrix G φ i).IsHermitian := (colorSubgraph G φ i).isHermitian_adjMatrix

lemma colorAdjMatrix_diag [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι)
    (u : G.verts) : colorAdjMatrix G φ i u u = 0 := by simp

lemma colorAdjMatrix_nonneg [DecidableEq ι] (G : MultiHypergraph V E) (φ : E → ι) (i : ι)
    (u v : G.verts) : 0 ≤ colorAdjMatrix G φ i u v := by simp

/-- The sampled sub-multi-hypergraph of `G` under sample configuration `ω : ι → ℕ`, retaining
`G.verts` and keeping active edges `e ∈ G.edges` with `ω (φ e) = 1`. -/
@[expose] def sampledSubgraph (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    MultiHypergraph V E where
  verts := G.verts
  edges := G.edges.filter fun e ↦ ω (φ e) = 1
  inc := fun e ↦ if ω (φ e) = 1 then G.inc e else ∅
  inc_subset_verts e he := by
    rw [Finset.mem_filter] at he; split_ifs
    · exact G.inc_subset_verts he.1
    · exact Finset.empty_subset _
  inc_eq_empty_of_notMem e he := by
    rw [Finset.mem_filter, not_and_or] at he
    rcases he with heG | _ <;> split_ifs
    · exact G.inc_eq_empty_of_notMem heG
    · rfl
    · rfl

lemma sampledSubgraph_def (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    (sampledSubgraph G φ ω).verts = G.verts ∧
      (sampledSubgraph G φ ω).edges = G.edges.filter (fun e ↦ ω (φ e) = 1) ∧
      ∀ e, (sampledSubgraph G φ ω).inc e = if ω (φ e) = 1 then G.inc e else ∅ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp] lemma sampledSubgraph_verts (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    (sampledSubgraph G φ ω).verts = G.verts := rfl

@[simp] lemma sampledSubgraph_edges (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    (sampledSubgraph G φ ω).edges = G.edges.filter (fun e ↦ ω (φ e) = 1) := rfl

lemma mem_sampledSubgraph_edges_iff {G : MultiHypergraph V E} {φ : E → ι} {ω : ι → ℕ}
    {e : E} : e ∈ (sampledSubgraph G φ ω).edges ↔ e ∈ G.edges ∧ ω (φ e) = 1 := by
  simp [sampledSubgraph_edges]

@[simp] lemma sampledSubgraph_inc (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) (e : E) :
    (sampledSubgraph G φ ω).inc e = if ω (φ e) = 1 then G.inc e else ∅ := rfl

theorem isSubhypergraph_sampledSubgraph (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    (sampledSubgraph G φ ω).IsSubhypergraph G := by
  rw [MultiHypergraph.isSubhypergraph_iff]
  refine ⟨Subset.rfl, Finset.filter_subset _ _, fun e he ↦ ?_⟩
  rw [mem_sampledSubgraph_edges_iff] at he; simp [he.2]

theorem isUniform_sampledSubgraph {G : MultiHypergraph V E} {r : ℕ} (hG : G.IsUniform r)
    (φ : E → ι) (ω : ι → ℕ) : (sampledSubgraph G φ ω).IsUniform r := by
  rw [MultiHypergraph.isUniform_iff] at hG ⊢
  intro e he; rw [mem_sampledSubgraph_edges_iff] at he; simp [he.2, hG e he.1]

/-- The real adjacency matrix of the sampled subgraph `sampledSubgraph G φ ω` on `G.verts`. -/
@[expose] noncomputable def sampledAdjMatrix (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    Matrix G.verts G.verts ℝ :=
  Matrix.of fun u v ↦ ((sampledSubgraph G φ ω).pairCodegree u.1 v.1 : ℝ)

lemma sampledAdjMatrix_def (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    sampledAdjMatrix G φ ω =
      Matrix.of (fun u v : G.verts ↦ ((sampledSubgraph G φ ω).pairCodegree u.1 v.1 : ℝ)) := rfl

@[simp] lemma sampledAdjMatrix_apply (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ)
    (u v : G.verts) :
    sampledAdjMatrix G φ ω u v = ((sampledSubgraph G φ ω).pairCodegree u.1 v.1 : ℝ) := rfl

theorem isSymm_sampledAdjMatrix (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    (sampledAdjMatrix G φ ω).IsSymm := (sampledSubgraph G φ ω).isSymm_adjMatrix

theorem isHermitian_sampledAdjMatrix (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    (sampledAdjMatrix G φ ω).IsHermitian := (sampledSubgraph G φ ω).isHermitian_adjMatrix

lemma sampledAdjMatrix_diag (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ)
    (u : G.verts) : sampledAdjMatrix G φ ω u u = 0 := by simp

theorem isSymm_smul_adjMatrix_sub_sampledAdjMatrix (G : MultiHypergraph V E) (φ : E → ι) (c : ℝ)
    (ω : ι → ℕ) : (c • G.adjMatrix - sampledAdjMatrix G φ ω).IsSymm :=
  (G.isSymm_adjMatrix.smul c).sub (isSymm_sampledAdjMatrix G φ ω)

theorem isHermitian_smul_adjMatrix_sub_sampledAdjMatrix (G : MultiHypergraph V E) (φ : E → ι)
    (c : ℝ) (ω : ι → ℕ) : (c • G.adjMatrix - sampledAdjMatrix G φ ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_adjMatrix_sub_sampledAdjMatrix G φ c ω)

/-- Product Bernoulli measure on color-indicator configurations `ι → ℕ`, sampling each color
independently with probability `pu : unitInterval`. -/
noncomputable abbrev colorSampleMeasure (ι : Type*) [Fintype ι] (pu : unitInterval) :
    Measure (ι → ℕ) :=
  Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, pu)

lemma colorSampleMeasure_def (ι : Type*) [Fintype ι] (pu : unitInterval) :
    colorSampleMeasure ι pu = Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, pu) := rfl

theorem pairCodegree_eq_sum_colorSubgraph [Fintype ι] [DecidableEq ι] (G : MultiHypergraph V E)
    (φ : E → ι) (u v : V) :
    G.pairCodegree u v = ∑ i : ι, (colorSubgraph G φ i).pairCodegree u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [G.pairCodegree_of_ne huv]
    simp_rw [(colorSubgraph G φ _).pairCodegree_of_ne huv]
    have hcongr : ∀ i : ι,
        @Finset.filter E (fun e ↦ u ∈ (colorSubgraph G φ i).inc e ∧
          v ∈ (colorSubgraph G φ i).inc e) (Classical.decPred _) (colorSubgraph G φ i).edges =
        (@Finset.filter E (fun e ↦ u ∈ G.inc e ∧ v ∈ G.inc e) (Classical.decPred _)
          G.edges).filter (fun e ↦ φ e = i) := fun i ↦ by
      ext e
      rw [@Finset.mem_filter E _ (Classical.decPred _), Finset.mem_filter,
        @Finset.mem_filter E _ (Classical.decPred _), mem_colorSubgraph_edges_iff,
        colorSubgraph_inc]
      by_cases hφ : φ e = i <;> simp [hφ, and_comm]
    simp_rw [hcongr]
    exact Finset.card_eq_sum_card_fiberwise fun e _ ↦ Finset.mem_univ (φ e)

theorem pairCodegree_sampledSubgraph_eq_sum [Fintype ι] [DecidableEq ι] (G : MultiHypergraph V E)
    (φ : E → ι) (ω : ι → ℕ) (u v : V) :
    (sampledSubgraph G φ ω).pairCodegree u v =
      ∑ i : ι, (if ω i = 1 then 1 else 0) * (colorSubgraph G φ i).pairCodegree u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [(sampledSubgraph G φ ω).pairCodegree_of_ne huv]
    simp_rw [(colorSubgraph G φ _).pairCodegree_of_ne huv]
    have hcongr : ∀ i : ι,
        (if ω i = 1 then 1 else 0) *
          #(@Finset.filter E (fun e ↦ u ∈ (colorSubgraph G φ i).inc e ∧
            v ∈ (colorSubgraph G φ i).inc e) (Classical.decPred _) (colorSubgraph G φ i).edges) =
        #((@Finset.filter E (fun e ↦ u ∈ (sampledSubgraph G φ ω).inc e ∧
            v ∈ (sampledSubgraph G φ ω).inc e) (Classical.decPred _)
            (sampledSubgraph G φ ω).edges).filter (fun e ↦ φ e = i)) := fun i ↦ by
      by_cases hω : ω i = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, one_mul]; congr 1; ext e
        rw [@Finset.mem_filter E _ (Classical.decPred _), Finset.mem_filter,
          @Finset.mem_filter E _ (Classical.decPred _), mem_colorSubgraph_edges_iff,
          colorSubgraph_inc, mem_sampledSubgraph_edges_iff, sampledSubgraph_inc]
        by_cases hφ : φ e = i
        · subst hφ; simp [hω, and_comm]
        · simp only [hφ, ↓reduceIte, Finset.notMem_empty, and_false]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, zero_mul, eq_comm,
          Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_filter, @Finset.mem_filter E _ (Classical.decPred _),
          mem_sampledSubgraph_edges_iff] at he
        exact hω (he.2 ▸ he.1.1.2)
    simp_rw [hcongr]
    exact Finset.card_eq_sum_card_fiberwise fun e _ ↦ Finset.mem_univ (φ e)

theorem adjMatrix_eq_sum_colorAdjMatrix [Fintype ι] [DecidableEq ι] (G : MultiHypergraph V E)
    (φ : E → ι) : G.adjMatrix = ∑ i : ι, colorAdjMatrix G φ i := by
  ext u v
  rw [MultiHypergraph.adjMatrix_apply, Matrix.sum_apply,
    pairCodegree_eq_sum_colorSubgraph G φ u.1 v.1, Nat.cast_sum]; rfl

theorem sampledAdjMatrix_eq_sum_colorAdjMatrix [Fintype ι] [DecidableEq ι]
    (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    sampledAdjMatrix G φ ω =
      ∑ i : ι, (if ω i = 1 then (1 : ℝ) else 0) • colorAdjMatrix G φ i := by
  ext u v
  rw [sampledAdjMatrix_apply, Matrix.sum_apply,
    pairCodegree_sampledSubgraph_eq_sum G φ ω u.1 v.1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hω : ω i = 1 <;> simp [hω]

end Setup

/-! ### 2. Measurability, Bernoulli Moments, and Spectral Concentration -/

noncomputable section

section SpectralConcentration

variable {V E ι : Type*}

private def colorBoolEncode (ω : ι → ℕ) : ι → Bool := fun i ↦ decide (ω i = 1)

private lemma measurable_colorBoolEncode : Measurable (colorBoolEncode (ι := ι)) :=
  Measurable.of_eval fun i ↦ (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
    (measurable_pi_apply i)

private lemma measurable_of_factors_bool [Finite ι] {α : Type*} [MeasurableSpace α]
    (g : (ι → Bool) → α) : Measurable (fun ω : ι → ℕ ↦ g (colorBoolEncode ω)) :=
  (measurable_of_countable g).comp measurable_colorBoolEncode

private lemma integrable_of_factors_bool [Fintype ι] (g : (ι → Bool) → ℝ) (pu : unitInterval) :
    Integrable (fun ω : ι → ℕ ↦ g (colorBoolEncode ω)) (colorSampleMeasure ι pu) := by
  classical
  refine Integrable.of_bound (measurable_of_factors_bool g).aestronglyMeasurable
    (∑ b : ι → Bool, ‖g b‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun b _ ↦ norm_nonneg (g b)) (Finset.mem_univ (colorBoolEncode ω))

private lemma sampledAdjMatrix_eq_fromBool (G : MultiHypergraph V E) (φ : E → ι) (ω : ι → ℕ) :
    sampledAdjMatrix G φ ω =
      sampledAdjMatrix G φ (fun i ↦ if colorBoolEncode ω i then 1 else 0) := by
  ext u v; simp only [sampledAdjMatrix_apply]; congr 2
  refine MultiHypergraph.ext rfl ?_ (funext fun e ↦ ?_)
  · ext e; simp [colorBoolEncode]
  · simp [colorBoolEncode]

private lemma measurable_comp_sampledAdjMatrix [Finite ι] {α : Type*} [MeasurableSpace α]
    (G : MultiHypergraph V E) (φ : E → ι) (f : Matrix G.verts G.verts ℝ → α) :
    Measurable (fun ω ↦ f (sampledAdjMatrix G φ ω)) := by
  have heq : (fun ω ↦ f (sampledAdjMatrix G φ ω)) =
      fun ω ↦ f (sampledAdjMatrix G φ (fun i ↦ if colorBoolEncode ω i then 1 else 0)) :=
    funext fun ω ↦ congrArg f (sampledAdjMatrix_eq_fromBool G φ ω)
  rw [heq]
  exact measurable_of_factors_bool fun b ↦ f (sampledAdjMatrix G φ (fun i ↦ if b i then 1 else 0))

private lemma integrable_comp_sampledAdjMatrix [Fintype ι] (G : MultiHypergraph V E) (φ : E → ι)
    (pu : unitInterval) (f : Matrix G.verts G.verts ℝ → ℝ) :
    Integrable (fun ω ↦ f (sampledAdjMatrix G φ ω)) (colorSampleMeasure ι pu) :=
  (integrable_of_factors_bool
    (fun b ↦ f (sampledAdjMatrix G φ (fun i ↦ if b i then 1 else 0))) pu).congr
    (Filter.Eventually.of_forall fun ω ↦ congrArg f (sampledAdjMatrix_eq_fromBool G φ ω).symm)

private lemma integrable_colorInd [Fintype ι] (pu : unitInterval) (i : ι) :
    Integrable (fun ω : ι → ℕ ↦ if ω i = 1 then (1 : ℝ) else 0) (colorSampleMeasure ι pu) :=
  (integrable_of_factors_bool (fun b ↦ if b i then (1 : ℝ) else 0) pu).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp [colorBoolEncode])

private lemma integral_colorInd [Fintype ι] (pu : unitInterval) (i : ι) :
    ∫ ω, (if ω i = 1 then (1 : ℝ) else 0) ∂(colorSampleMeasure ι pu) = (pu : ℝ) := by
  have hset : (fun ω : ι → ℕ ↦ if ω i = 1 then (1 : ℝ) else 0) =
      {ω : ι → ℕ | ω i = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : ω i = 1 <;> simp [h]
  have hmeas : MeasurableSet {ω : ι → ℕ | ω i = 1} :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply i)
  rw [hset, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
  exact measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure pu i)

theorem integral_sampledAdjMatrix_apply [Fintype ι] (G : MultiHypergraph V E) (φ : E → ι)
    (pu : unitInterval) (u v : G.verts) :
    ∫ ω, sampledAdjMatrix G φ ω u v ∂(colorSampleMeasure ι pu) =
      (pu : ℝ) * G.adjMatrix u v := by
  classical
  have hfun : (fun ω : ι → ℕ ↦ sampledAdjMatrix G φ ω u v) =
      fun ω ↦ ∑ i : ι, (if ω i = 1 then (1 : ℝ) else 0) * colorAdjMatrix G φ i u v := by
    ext ω; rw [sampledAdjMatrix_eq_sum_colorAdjMatrix G φ ω, Matrix.sum_apply]
    simp [Matrix.smul_apply, smul_eq_mul]
  rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦ (integrable_colorInd pu i).mul_const _]
  simp_rw [integral_mul_const, integral_colorInd pu, ← Finset.mul_sum,
    adjMatrix_eq_sum_colorAdjMatrix G φ, Matrix.sum_apply]

/-- Symmetric nonnegative row-sum operator-norm bound (`‖S‖ ≤ R`). -/
private lemma l2_opNorm_le_of_isSymm_of_nonneg_of_row_sum_le {d : Type*} [Fintype d]
    [DecidableEq d] {S : Matrix d d ℝ} (hS : S.IsSymm) (hnonneg : ∀ u v, 0 ≤ S u v) {R : ℝ}
    (hR : 0 ≤ R) (hrow : ∀ u, ∑ v, S u v ≤ R) : ‖S‖ ≤ R := by
  rcases isEmpty_or_nonempty d with _ | _
  · rw [Subsingleton.elim S 0, norm_zero]; exact hR
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  rw [hH.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hR]
  intro k; rw [Real.norm_eq_abs]
  let v : EuclideanSpace ℝ d := hH.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  obtain ⟨u₀, _, hu₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun u : d ↦ |v.ofLp u|) ⟨k, Finset.mem_univ k⟩
  have hu₀_pos : 0 < |v.ofLp u₀| := by
    by_contra hle; push Not at hle
    have hv_zero : v = 0 := by
      ext u; exact abs_nonpos_iff.mp ((hu₀_max u (Finset.mem_univ u)).trans hle)
    rw [hv_zero, norm_zero] at hv_norm; norm_num at hv_norm
  have heig : ∑ w : d, S u₀ w * v.ofLp w = hH.eigenvalues k * v.ofLp u₀ := by
    simpa [v, Matrix.mulVec, dotProduct] using congr_fun (hH.mulVec_eigenvectorBasis k) u₀
  have habs : |hH.eigenvalues k| * |v.ofLp u₀| ≤ R * |v.ofLp u₀| := by
    calc
      |hH.eigenvalues k| * |v.ofLp u₀| = |∑ w : d, S u₀ w * v.ofLp w| := by rw [← abs_mul, heig]
      _ ≤ ∑ w : d, |S u₀ w * v.ofLp w| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w : d, S u₀ w * |v.ofLp w| := Finset.sum_congr rfl fun w _ ↦ by
          rw [abs_mul, abs_of_nonneg (hnonneg u₀ w)]
      _ ≤ ∑ w : d, S u₀ w * |v.ofLp u₀| := Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_left (hu₀_max w (Finset.mem_univ w)) (hnonneg u₀ w)
      _ = (∑ w : d, S u₀ w) * |v.ofLp u₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ R * |v.ofLp u₀| := mul_le_mul_of_nonneg_right (hrow u₀) hu₀_pos.le
  exact le_of_mul_le_mul_right habs hu₀_pos

private lemma row_sum_adjMatrix_le_maxDegree {G : MultiHypergraph V E} (hG : G.IsUniform 2)
    (u : G.verts) : ∑ v : G.verts, G.adjMatrix u v ≤ (G.maxDegree : ℝ) := by
  have h := MultiHypergraph.sum_pairCodegree_right_of_isUniform hG u.1
  simp only [Nat.reduceSub, one_mul] at h
  have hsum : ∑ v : G.verts, G.adjMatrix u v = (G.degree u.1 : ℝ) := by
    calc
      ∑ v : G.verts, G.adjMatrix u v = ∑ v : G.verts, (G.pairCodegree u.1 v.1 : ℝ) := rfl
      _ = ((∑ v ∈ G.verts, G.pairCodegree u.1 v : ℕ) : ℝ) := by
          rw [Finset.sum_coe_sort G.verts (fun v ↦ (G.pairCodegree u.1 v : ℝ)), Nat.cast_sum]
      _ = (G.degree u.1 : ℝ) := by rw [h]
  rw [hsum]; exact_mod_cast G.degree_le_maxDegree u.1

theorem l2_opNorm_colorAdjMatrix_le [DecidableEq V] [DecidableEq ι] {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) (φ : E → ι) {D : ℕ}
    (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D) (i : ι) :
    ‖colorAdjMatrix G φ i‖ ≤ (D : ℝ) :=
  l2_opNorm_le_of_isSymm_of_nonneg_of_row_sum_le (isSymm_colorAdjMatrix G φ i)
    (colorAdjMatrix_nonneg G φ i) (Nat.cast_nonneg D) fun u ↦
    (row_sum_adjMatrix_le_maxDegree (isUniform_colorSubgraph hG φ i) u).trans
      (Nat.cast_le.mpr (hD i))

private lemma l2_opNorm_variance_matrix_le [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {G : MultiHypergraph V E} (hG : G.IsUniform 2) (φ : E → ι) (pu : unitInterval) {Δ D : ℕ}
    (hΔ : G.maxDegree ≤ Δ) (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D) :
    ‖(pu : ℝ) • ∑ i : ι, (colorAdjMatrix G φ i) ^ 2‖ ≤ (pu : ℝ) * (Δ : ℝ) * (D : ℝ) := by
  have hp : 0 ≤ (pu : ℝ) := unitInterval.nonneg pu
  have hSymm : ((pu : ℝ) • ∑ i : ι, (colorAdjMatrix G φ i) ^ 2).IsSymm := by
    refine Matrix.IsSymm.smul ?_ _
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pow_two, Matrix.transpose_mul, (isSymm_colorAdjMatrix G φ i).eq]
  have hNonneg : ∀ u w : G.verts,
      0 ≤ ((pu : ℝ) • ∑ i : ι, (colorAdjMatrix G φ i) ^ 2) u w := fun u w ↦ by
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pow_two, Matrix.mul_apply]
    exact mul_nonneg hp (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (colorAdjMatrix_nonneg G φ i u v) (colorAdjMatrix_nonneg G φ i v w))
  refine l2_opNorm_le_of_isSymm_of_nonneg_of_row_sum_le hSymm hNonneg (by positivity) fun u ↦ ?_
  have hsum_i : ∑ w : G.verts, (∑ i : ι, (colorAdjMatrix G φ i) ^ 2) u w ≤ (Δ : ℝ) * (D : ℝ) := by
    calc
      ∑ w : G.verts, (∑ i : ι, (colorAdjMatrix G φ i) ^ 2) u w
        = ∑ i : ι, ∑ v : G.verts, colorAdjMatrix G φ i u v *
            (∑ w : G.verts, colorAdjMatrix G φ i v w) := by
          simp_rw [Matrix.sum_apply, pow_two, Matrix.mul_apply]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : ι, ∑ v : G.verts, colorAdjMatrix G φ i u v * (D : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left
              ((row_sum_adjMatrix_le_maxDegree (isUniform_colorSubgraph hG φ i) v).trans
                (Nat.cast_le.mpr (hD i)))
              (colorAdjMatrix_nonneg G φ i u v)
      _ = (∑ v : G.verts, G.adjMatrix u v) * (D : ℝ) := by
          rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]; congr 1
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [adjMatrix_eq_sum_colorAdjMatrix G φ, Matrix.sum_apply]
      _ ≤ (Δ : ℝ) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right
            ((row_sum_adjMatrix_le_maxDegree hG u).trans (Nat.cast_le.mpr hΔ))
            (Nat.cast_nonneg D)
  calc
    ∑ w : G.verts, ((pu : ℝ) • ∑ i : ι, (colorAdjMatrix G φ i) ^ 2) u w
      = (pu : ℝ) * ∑ w : G.verts, (∑ i : ι, (colorAdjMatrix G φ i) ^ 2) u w := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    _ ≤ (pu : ℝ) * ((Δ : ℝ) * (D : ℝ)) := mul_le_mul_of_nonneg_left hsum_i hp
    _ = (pu : ℝ) * (Δ : ℝ) * (D : ℝ) := (mul_assoc _ _ _).symm

/-- **Operator-norm tail bound for sampled colored multi-graphs (`0 < t`)**, valid unconditionally
without assuming `G.verts.Nonempty`. -/
theorem colored_sampling_opNorm_tail_of_pos [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {G : MultiHypergraph V E} (hG : G.IsUniform 2) (φ : E → ι) (pu : unitInterval) {Δ D : ℕ}
    (hΔ : G.maxDegree ≤ Δ) (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D) {t : ℝ}
    (ht : 0 < t) :
    (colorSampleMeasure ι pu).real
        {ω | t ≤ ‖(pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω‖} ≤
      2 * (#G.verts : ℝ) *
        Real.exp (-t ^ 2 / (8 * (pu : ℝ) * (Δ : ℝ) * (D : ℝ) + 4 * (D : ℝ) * t)) := by
  by_cases hD0 : D = 0
  · subst hD0
    have hA_zero : ∀ i, colorAdjMatrix G φ i = 0 := fun i ↦ by
      have hnorm := l2_opNorm_colorAdjMatrix_le hG φ hD i
      rw [Nat.cast_zero] at hnorm; exact norm_le_zero_iff.mp hnorm
    have hdiff_zero : ∀ ω, (pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω = 0 := fun ω ↦ by
      rw [adjMatrix_eq_sum_colorAdjMatrix G φ, sampledAdjMatrix_eq_sum_colorAdjMatrix G φ ω]
      simp [hA_zero]
    have hempty : {ω : ι → ℕ | t ≤ ‖(pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hdiff_zero ω, norm_zero, Set.mem_empty_iff_false, iff_false,
        not_le]
      exact ht
    rw [hempty, measureReal_empty]; positivity
  · have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    let M : ι → (ι → ℕ) → Matrix G.verts G.verts ℝ :=
      fun i ω ↦ (if ω i = 1 then (1 : ℝ) else 0) • colorAdjMatrix G φ i
    have hM_ind : iIndepFun M (colorSampleMeasure ι pu) :=
      (iIndepFun_eval_pi_bernoulliMeasure ι pu).comp
        (fun i (n : ℕ) ↦ (if n = 1 then (1 : ℝ) else 0) • colorAdjMatrix G φ i)
        (fun _ ↦ Measurable.of_discrete)
    have hM_meas : ∀ i, AEMeasurable (M i) (colorSampleMeasure ι pu) := fun i ↦
      (Measurable.of_discrete (f := fun n : ℕ ↦ (if n = 1 then (1 : ℝ) else 0) •
        colorAdjMatrix G φ i).comp (measurable_pi_apply i)).aemeasurable
    have hM_symm : ∀ i ∈ (Finset.univ : Finset ι),
        ∀ᵐ ω ∂(colorSampleMeasure ι pu), (M i ω).IsSymm :=
      fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ (isSymm_colorAdjMatrix G φ i).smul _
    have hM_bdd : ∀ i ∈ (Finset.univ : Finset ι),
        ∀ᵐ ω ∂(colorSampleMeasure ι pu), ‖M i ω‖ ≤ (D : ℝ) := fun i _ ↦
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [M]; by_cases hω : ω i = 1
        · simp only [hω, ↓reduceIte, one_smul]; exact l2_opNorm_colorAdjMatrix_le hG φ hD i
        · simp only [hω, ↓reduceIte, zero_smul, norm_zero]; exact Nat.cast_nonneg D
    have hInt_sum : ∫ ω, (∑ i : ι, M i ω) ∂(colorSampleMeasure ι pu) =
        (pu : ℝ) • G.adjMatrix := by
      rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
        (integrable_colorInd pu i).smul_const (colorAdjMatrix G φ i)]
      simp_rw [integral_smul_const, integral_colorInd pu]
      rw [← Finset.smul_sum, adjMatrix_eq_sum_colorAdjMatrix G φ]
    have hSq_sum : ∑ i : ι, ∫ ω, (M i ω) ^ 2 ∂(colorSampleMeasure ι pu) =
        (pu : ℝ) • ∑ i : ι, (colorAdjMatrix G φ i) ^ 2 := by
      have hMi2 : ∀ i : ι, ∫ ω, (M i ω) ^ 2 ∂(colorSampleMeasure ι pu) =
          (pu : ℝ) • (colorAdjMatrix G φ i) ^ 2 := fun i ↦ by
        have hsq_eq : (fun ω ↦ (M i ω) ^ 2) =
            fun ω ↦ (if ω i = 1 then (1 : ℝ) else 0) • (colorAdjMatrix G φ i) ^ 2 := by
          ext ω u v; dsimp only [M]; by_cases hω : ω i = 1 <;> simp [hω, pow_two]
        rw [hsq_eq, integral_smul_const, integral_colorInd pu]
      simp_rw [hMi2, ← Finset.smul_sum]
    have holiv := Matrix.oliveira_matrix_bernstein_norm hM_ind hM_meas hM_symm hM_bdd ht
    have hset : {ω | t ≤ ‖(pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω‖} =
        {ω | t ≤ ‖∑ i ∈ Finset.univ, M i ω -
          ∫ ω', ∑ i ∈ Finset.univ, M i ω' ∂(colorSampleMeasure ι pu)‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hInt_sum, sampledAdjMatrix_eq_sum_colorAdjMatrix G φ ω, M]
      rw [norm_sub_rev]
    rw [hset]; refine holiv.trans ?_
    rw [Fintype.card_coe, hSq_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div]; refine neg_le_neg ?_
    have hW := l2_opNorm_variance_matrix_le hG φ pu hΔ hD
    have hden_pos : 0 < 8 * ‖(pu : ℝ) • ∑ i : ι, (colorAdjMatrix G φ i) ^ 2‖ +
        4 * (D : ℝ) * t := by positivity
    exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)

/-- **Spectral approximation of sampled edge-colored multi-graphs** for all `0 ≤ t` on nonempty
vertex sets `G.verts.Nonempty`. -/
theorem colored_sampling_opNorm_tail [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {G : MultiHypergraph V E} (hG : G.IsUniform 2) (hV : G.verts.Nonempty) (φ : E → ι)
    (pu : unitInterval) {Δ D : ℕ} (hΔ : G.maxDegree ≤ Δ)
    (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    (colorSampleMeasure ι pu).real
        {ω | t ≤ ‖(pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω‖} ≤
      2 * (#G.verts : ℝ) *
        Real.exp (-t ^ 2 / (8 * (pu : ℝ) * (Δ : ℝ) * (D : ℝ) + 4 * (D : ℝ) * t)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    have hcard : (1 : ℝ) ≤ (#G.verts : ℝ) := Nat.one_le_cast.mpr hV.card_pos
    exact (measureReal_le_one (μ := colorSampleMeasure ι pu)).trans (by linarith)
  · exact colored_sampling_opNorm_tail_of_pos hG φ pu hΔ hD ht_pos

/-- **Zero-threshold sharpness on empty vertex set**: at `G = MultiHypergraph.empty`
(`#G.verts = 0`) and `t = 0`, the tail probability is `1` while `2 * (#G.verts : ℝ) * exp(...) = 0`,
showing why `G.verts.Nonempty` is required in `colored_sampling_opNorm_tail` at `t = 0`. -/
theorem not_colored_sampling_opNorm_tail_empty_zero :
    let G : MultiHypergraph (Fin 1) (Fin 1) := MultiHypergraph.empty
    let φ : Fin 1 → Fin 1 := id
    G.IsUniform 2 ∧ G.maxDegree ≤ 0 ∧ (∀ i, (colorSubgraph G φ i).maxDegree ≤ 0) ∧
      ¬ ((colorSampleMeasure (Fin 1) 0).real
          {ω | (0 : ℝ) ≤ ‖((0 : unitInterval) : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω‖} ≤
        2 * (#G.verts : ℝ) * Real.exp (-(0 : ℝ) ^ 2 / (8 * 0 * 0 * 0 + 4 * 0 * 0))) := by
  refine ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_, fun i ↦ ?_, ?_⟩
  · rw [MultiHypergraph.maxDegree_le_iff]; intro v hv; exact False.elim (Finset.notMem_empty _ hv)
  · rw [MultiHypergraph.maxDegree_le_iff]; intro v hv
    rw [colorSubgraph_verts, MultiHypergraph.empty_verts] at hv
    exact False.elim (Finset.notMem_empty _ hv)
  · have huniv : {ω : Fin 1 → ℕ |
        (0 : ℝ) ≤ ‖((0 : unitInterval) : ℝ) • (MultiHypergraph.empty (V := Fin 1)
          (E := Fin 1)).adjMatrix - sampledAdjMatrix MultiHypergraph.empty id ω‖} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact norm_nonneg _
    rw [huniv, probReal_univ]; simp

end SpectralConcentration

/-! ### 3. Expected Energy of the Centered Sampled Adjacency Matrix -/

section ExpectedEnergy

variable {V E ι : Type*}

private lemma colorSubgraph_induce_eq_induce [DecidableEq ι] {G : MultiHypergraph V E}
    {S : Finset V} (hS : ∀ e ∈ G.edges, G.inc e ⊆ S) (φ : E → ι) (i : ι) :
    colorSubgraph (G.induce S) φ i = (colorSubgraph G φ i).induce S := by
  have hSi : ∀ e ∈ (colorSubgraph G φ i).edges, (colorSubgraph G φ i).inc e ⊆ S := fun e he ↦ by
    rw [mem_colorSubgraph_edges_iff] at he
    rw [colorSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd he.2 h]
    exact hS e he.1
  refine MultiHypergraph.ext ?_ ?_ (funext fun e ↦ ?_)
  · simp [MultiHypergraph.induce_verts]
  · rw [colorSubgraph_edges, G.induce_edges_eq_self_of_forall_inc_subset hS,
      (colorSubgraph G φ i).induce_edges_eq_self_of_forall_inc_subset hSi, colorSubgraph_edges]
  · rw [colorSubgraph_inc, G.induce_inc_eq_self_of_forall_inc_subset hS e,
      (colorSubgraph G φ i).induce_inc_eq_self_of_forall_inc_subset hSi e, colorSubgraph_inc]

private lemma sampledSubgraph_induce_eq_induce {G : MultiHypergraph V E} {S : Finset V}
    (hS : ∀ e ∈ G.edges, G.inc e ⊆ S) (φ : E → ι) (ω : ι → ℕ) :
    sampledSubgraph (G.induce S) φ ω = (sampledSubgraph G φ ω).induce S := by
  have hSω : ∀ e ∈ (sampledSubgraph G φ ω).edges, (sampledSubgraph G φ ω).inc e ⊆ S := fun e he ↦ by
    rw [mem_sampledSubgraph_edges_iff] at he
    rw [sampledSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd he.2 h]
    exact hS e he.1
  refine MultiHypergraph.ext ?_ ?_ (funext fun e ↦ ?_)
  · simp [MultiHypergraph.induce_verts]
  · rw [sampledSubgraph_edges, G.induce_edges_eq_self_of_forall_inc_subset hS,
      (sampledSubgraph G φ ω).induce_edges_eq_self_of_forall_inc_subset hSω, sampledSubgraph_edges]
  · rw [sampledSubgraph_inc, G.induce_inc_eq_self_of_forall_inc_subset hS e,
      (sampledSubgraph G φ ω).induce_inc_eq_self_of_forall_inc_subset hSω e, sampledSubgraph_inc]

private lemma nonIsolatedVerts_reduction_props [DecidableEq ι] {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) (φ : E → ι) {Δ D : ℕ} (hΔ : G.maxDegree ≤ Δ)
    (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D) :
    let G' := G.induce G.nonIsolatedVerts
    G'.IsUniform 2 ∧ #G'.edges = #G.edges ∧ G'.maxDegree ≤ Δ ∧
      (∀ i, (colorSubgraph G' φ i).maxDegree ≤ D) ∧ #G'.verts ≤ 2 * #G.edges := by
  have hS : ∀ e ∈ G.edges, G.inc e ⊆ G.nonIsolatedVerts :=
    fun _ he ↦ G.inc_subset_nonIsolatedVerts he
  refine ⟨?_, congrArg Finset.card (G.induce_edges_eq_self_of_forall_inc_subset hS),
    (G.induce_maxDegree_eq_of_forall_inc_subset hS).trans_le hΔ, fun i ↦ ?_, ?_⟩
  · rw [MultiHypergraph.isUniform_iff] at hG ⊢
    intro e he
    rw [G.induce_edges_eq_self_of_forall_inc_subset hS] at he
    rw [G.induce_inc_eq_self_of_forall_inc_subset hS e]
    exact hG e he
  · have hSi : ∀ e ∈ (colorSubgraph G φ i).edges,
        (colorSubgraph G φ i).inc e ⊆ G.nonIsolatedVerts := fun e he ↦ by
      rw [mem_colorSubgraph_edges_iff] at he
      rw [colorSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd he.2 h]
      exact hS e he.1
    rw [colorSubgraph_induce_eq_induce hS φ i,
      (colorSubgraph G φ i).induce_maxDegree_eq_of_forall_inc_subset hSi]
    exact hD i
  · have hsub : (G.induce G.nonIsolatedVerts).verts ⊆ G.nonIsolatedVerts := fun v hv ↦
      (MultiHypergraph.mem_induce_verts_iff.mp hv).2
    exact (Finset.card_le_card hsub).trans (G.card_nonIsolatedVerts_le_mul_card_edges hG)

private lemma pairCodegree_eq_zero_of_notMem_nonIsolatedVerts (G : MultiHypergraph V E) {u : V}
    (hu : u ∉ G.nonIsolatedVerts) (v : V) : G.pairCodegree u v = 0 := by
  by_cases huv : u = v
  · subst huv; exact G.pairCodegree_self u
  · rw [G.pairCodegree_of_ne huv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [@Finset.mem_filter E _ (Classical.decPred _)] at he
    exact hu (MultiHypergraph.mem_nonIsolatedVerts_iff.mpr ⟨e, he.1, he.2.1⟩)

/-- Removing isolated vertices preserves the spectral energy of
`c • G.adjMatrix - sampledAdjMatrix G φ ω`. -/
private lemma energy_induce_nonIsolatedVerts_eq [DecidableEq V] (G : MultiHypergraph V E)
    (φ : E → ι) (c : ℝ) (ω : ι → ℕ) :
    (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix (G.induce G.nonIsolatedVerts) φ c ω).energy =
      (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ c ω).energy := by
  set G' := G.induce G.nonIsolatedVerts
  have hS : ∀ e ∈ G.edges, G.inc e ⊆ G.nonIsolatedVerts :=
    fun _ he ↦ G.inc_subset_nonIsolatedVerts he
  have hSω : ∀ e ∈ (sampledSubgraph G φ ω).edges,
      (sampledSubgraph G φ ω).inc e ⊆ G.nonIsolatedVerts := fun e he ↦ by
    rw [mem_sampledSubgraph_edges_iff] at he
    rw [sampledSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd he.2 h]
    exact hS e he.1
  let e : G.verts ≃ G'.verts ⊕ {u : G.verts // u.1 ∉ G.nonIsolatedVerts} :=
    { toFun := fun u ↦ if hu : u.1 ∈ G.nonIsolatedVerts
        then Sum.inl ⟨u.1, MultiHypergraph.mem_induce_verts_iff.mpr ⟨u.2, hu⟩⟩
        else Sum.inr ⟨u, hu⟩
      invFun := fun s ↦ match s with
        | Sum.inl w => ⟨w.1, (MultiHypergraph.mem_induce_verts_iff.mp w.2).1⟩
        | Sum.inr u₀ => u₀.1
      left_inv := fun u ↦ by by_cases hu : u.1 ∈ G.nonIsolatedVerts <;> simp [hu]
      right_inv := fun s ↦ by
        rcases s with w | u₀
        · have hw := (MultiHypergraph.mem_induce_verts_iff.mp w.2).2; simp [hw]
        · simp [u₀.2] }
  set B := c • G.adjMatrix - sampledAdjMatrix G φ ω
  set B' := c • G'.adjMatrix - sampledAdjMatrix G' φ ω
  have hzero_u : ∀ u : G.verts, u.1 ∉ G.nonIsolatedVerts → ∀ v : G.verts, B u v = 0 :=
    fun u hu v ↦ by
      have h1 := pairCodegree_eq_zero_of_notMem_nonIsolatedVerts G hu v.1
      have h2 : (sampledSubgraph G φ ω).pairCodegree u.1 v.1 = 0 := by
        refine pairCodegree_eq_zero_of_notMem_nonIsolatedVerts (sampledSubgraph G φ ω)
          (fun hm ↦ hu ?_) v.1
        obtain ⟨ed, hed, hu_ed⟩ := MultiHypergraph.mem_nonIsolatedVerts_iff.mp hm
        rw [mem_sampledSubgraph_edges_iff] at hed
        rw [sampledSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd hed.2 h] at hu_ed
        exact MultiHypergraph.mem_nonIsolatedVerts_iff.mpr ⟨ed, hed.1, hu_ed⟩
      simp [B, h1, h2]
  have hreind : Matrix.reindex e e B = Matrix.fromBlocks B' 0 0
      (0 : Matrix {u : G.verts // u.1 ∉ G.nonIsolatedVerts}
        {u : G.verts // u.1 ∉ G.nonIsolatedVerts} ℝ) := by
    ext x y
    rcases x with u' | u₀ <;> rcases y with v' | v₀
    · change B ⟨u'.1, _⟩ ⟨v'.1, _⟩ = B' u' v'
      simp only [B, B', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        MultiHypergraph.adjMatrix_apply, sampledAdjMatrix_apply, G',
        G.induce_pairCodegree_eq_of_forall_inc_subset hS,
        sampledSubgraph_induce_eq_induce hS φ ω,
        (sampledSubgraph G φ ω).induce_pairCodegree_eq_of_forall_inc_subset hSω]
    · change B ⟨u'.1, _⟩ v₀.1 = 0
      have hsymm : B ⟨u'.1, (MultiHypergraph.mem_induce_verts_iff.mp u'.2).1⟩ v₀.1 =
          B v₀.1 ⟨u'.1, (MultiHypergraph.mem_induce_verts_iff.mp u'.2).1⟩ :=
        congr_fun (congr_fun (isSymm_smul_adjMatrix_sub_sampledAdjMatrix G φ c ω).eq v₀.1) _
      rw [hsymm]; exact hzero_u v₀.1 v₀.2 _
    · change B u₀.1 ⟨v'.1, _⟩ = 0; exact hzero_u u₀.1 u₀.2 _
    · change B u₀.1 v₀.1 = 0; exact hzero_u u₀.1 u₀.2 _
  have hchar : B.charpoly = B'.charpoly *
      (0 : Matrix {u : G.verts // u.1 ∉ G.nonIsolatedVerts}
        {u : G.verts // u.1 ∉ G.nonIsolatedVerts} ℝ).charpoly := by
    rw [← Matrix.charpoly_reindex e B, hreind, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [Matrix.IsHermitian.energy_eq_charpolyEnergy, Matrix.IsHermitian.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_charpoly_mul
      (Matrix.charpoly_monic _).ne_zero hchar,
    ← Matrix.charpolyEnergy_def, Matrix.charpolyEnergy_zero, add_zero]

/-- Expected squared Frobenius norm lower bound `𝔼[‖p A - B‖_F^2] ≥ 2 (p - p^2) m`. -/
private lemma integral_frob_sq_ge [Fintype ι] {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) (φ : E → ι) (pu : unitInterval) :
    2 * ((pu : ℝ) - (pu : ℝ) ^ 2) * (#G.edges : ℝ) ≤
      ∫ ω, (∑ u : G.verts, ∑ v : G.verts,
        ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2) ∂(colorSampleMeasure ι pu) := by
  classical
  have hp0 : 0 ≤ (pu : ℝ) := unitInterval.nonneg pu
  have hp1 : (pu : ℝ) ≤ 1 := unitInterval.le_one pu
  have hpp : 0 ≤ (pu : ℝ) - (pu : ℝ) ^ 2 := by nlinarith
  have hentry : ∀ u v : G.verts,
      ((pu : ℝ) - (pu : ℝ) ^ 2) * G.adjMatrix u v ≤
        ∫ ω, ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2
          ∂(colorSampleMeasure ι pu) := fun u v ↦ by
    let Z : ι → (ι → ℕ) → ℝ :=
      fun i ω ↦ ((pu : ℝ) - if ω i = 1 then 1 else 0) * colorAdjMatrix G φ i u v
    have hZ_ind : iIndepFun Z (colorSampleMeasure ι pu) :=
      (iIndepFun_eval_pi_bernoulliMeasure ι pu).comp
        (fun i (n : ℕ) ↦ ((pu : ℝ) - if n = 1 then 1 else 0) * colorAdjMatrix G φ i u v)
        (fun _ ↦ Measurable.of_discrete)
    have hZ_int : ∀ i : ι, Integrable (Z i) (colorSampleMeasure ι pu) := fun i ↦
      ((integrable_const (pu : ℝ)).sub (integrable_colorInd pu i)).mul_const _
    have hZ_mean : ∀ i : ι, ∫ ω, Z i ω ∂(colorSampleMeasure ι pu) = 0 := fun i ↦ by
      dsimp only [Z]
      rw [integral_mul_const, integral_sub (integrable_const _) (integrable_colorInd pu i),
        integral_const, probReal_univ, one_smul, integral_colorInd pu, sub_self, zero_mul]
    have hZ_prod_int : ∀ i j : ι, Integrable (fun ω ↦ Z i ω * Z j ω) (colorSampleMeasure ι pu) :=
      fun i j ↦ (integrable_of_factors_bool
        (fun b ↦ (((pu : ℝ) - if b i then 1 else 0) * colorAdjMatrix G φ i u v) *
          (((pu : ℝ) - if b j then 1 else 0) * colorAdjMatrix G φ j u v)) pu).congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [Z, colorBoolEncode])
    have hdiff_eq : ∀ ω, ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2 =
        ∑ i : ι, ∑ j : ι, Z i ω * Z j ω := fun ω ↦ by
      have hlin : ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v = ∑ i : ι, Z i ω := by
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, adjMatrix_eq_sum_colorAdjMatrix G φ,
          sampledAdjMatrix_eq_sum_colorAdjMatrix G φ ω, Matrix.sum_apply, Matrix.sum_apply,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, Z]; ring
      rw [hlin, pow_two, Finset.sum_mul_sum]
    simp_rw [hdiff_eq]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hZ_prod_int i j]
    have hdiag_sum : ∀ i : ι,
        ∫ ω, (∑ j : ι, Z i ω * Z j ω) ∂(colorSampleMeasure ι pu) =
          ((pu : ℝ) - (pu : ℝ) ^ 2) * (colorAdjMatrix G φ i u v) ^ 2 := fun i ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hZ_prod_int i j]
      have hoff : ∀ j : ι, j ≠ i → ∫ ω, Z i ω * Z j ω ∂(colorSampleMeasure ι pu) = 0 :=
        fun j hji ↦ by
          rw [(hZ_ind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
            (hZ_int i).aestronglyMeasurable (hZ_int j).aestronglyMeasurable, hZ_mean i, zero_mul]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hoff j hji)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      have hsq : (fun ω ↦ Z i ω * Z i ω) = fun ω ↦
          ((1 - 2 * (pu : ℝ)) * (if ω i = 1 then 1 else 0) + (pu : ℝ) ^ 2) *
            (colorAdjMatrix G φ i u v) ^ 2 := by
        ext ω; dsimp only [Z]; by_cases hω : ω i = 1 <;> simp [hω] <;> ring
      have hind_int := integrable_colorInd pu i
      rw [hsq, integral_mul_const,
        integral_add (hind_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul, integral_colorInd pu]
      ring
    simp_rw [hdiag_sum]
    rw [adjMatrix_eq_sum_colorAdjMatrix G φ, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ hpp
    simp only [colorAdjMatrix_apply]
    rcases (colorSubgraph G φ i).pairCodegree u.1 v.1 with _ | k
    · simp
    · push_cast; nlinarith
  have hint_uv : ∀ u v : G.verts,
      Integrable (fun ω ↦ ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2)
        (colorSampleMeasure ι pu) := fun u v ↦
    integrable_comp_sampledAdjMatrix G φ pu fun S ↦ (((pu : ℝ) • G.adjMatrix - S) u v) ^ 2
  rw [MeasureTheory.integral_finsetSum _ fun u _ ↦
    integrable_finsetSum _ fun v _ ↦ hint_uv u v]
  calc
    2 * ((pu : ℝ) - (pu : ℝ) ^ 2) * (#G.edges : ℝ)
      = ∑ u : G.verts, ∑ v : G.verts, ((pu : ℝ) - (pu : ℝ) ^ 2) * G.adjMatrix u v := by
        simp_rw [← Finset.mul_sum, G.sum_adjMatrix_eq_two_mul_card_edges hG]; ring
    _ ≤ ∑ u : G.verts, ∑ v : G.verts,
          ∫ ω, ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2
            ∂(colorSampleMeasure ι pu) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hentry u v
    _ = ∑ u : G.verts, ∫ ω, (∑ v : G.verts,
          ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2)
            ∂(colorSampleMeasure ι pu) :=
        Finset.sum_congr rfl fun u _ ↦
          (MeasureTheory.integral_finsetSum _ fun v _ ↦ hint_uv u v).symm

private lemma frob_sq_le_two_mul_card_edges_sq {G : MultiHypergraph V E} (hG : G.IsUniform 2)
    (φ : E → ι) (pu : unitInterval) (ω : ι → ℕ) :
    (∑ u : G.verts, ∑ v : G.verts,
      ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2) ≤ 2 * (#G.edges : ℝ) ^ 2 := by
  have hp0 : 0 ≤ (pu : ℝ) := unitInterval.nonneg pu
  have hp1 : (pu : ℝ) ≤ 1 := unitInterval.le_one pu
  have hle_adj : ∀ u v : G.verts,
      ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2 ≤
        (#G.edges : ℝ) * G.adjMatrix u v := fun u v ↦ by
    have hsub_cod : (sampledSubgraph G φ ω).pairCodegree u.1 v.1 ≤ G.pairCodegree u.1 v.1 := by
      by_cases huv : u.1 = v.1
      · simp [huv]
      · rw [(sampledSubgraph G φ ω).pairCodegree_of_ne huv, G.pairCodegree_of_ne huv]
        refine Finset.card_le_card fun e he ↦ ?_
        rw [@Finset.mem_filter E _ (Classical.decPred _)] at he ⊢
        obtain ⟨heS, hu_e, hv_e⟩ := he
        rw [mem_sampledSubgraph_edges_iff] at heS
        rw [sampledSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd heS.2 h] at hu_e hv_e
        exact ⟨heS.1, hu_e, hv_e⟩
    have hb : 0 ≤ sampledAdjMatrix G φ ω u v := by simp
    have hba : sampledAdjMatrix G φ ω u v ≤ G.adjMatrix u v := by
      rw [sampledAdjMatrix_apply, MultiHypergraph.adjMatrix_apply]; exact_mod_cast hsub_cod
    have ha : 0 ≤ G.adjMatrix u v := by simp
    have ham : G.adjMatrix u v ≤ (#G.edges : ℝ) := by
      rw [MultiHypergraph.adjMatrix_apply]
      have hcod_le : G.pairCodegree u.1 v.1 ≤ #G.edges := by
        by_cases huv : u.1 = v.1
        · simp [huv]
        · rw [G.pairCodegree_of_ne huv]
          exact @Finset.card_filter_le E G.edges _ (Classical.decPred _)
      exact_mod_cast hcod_le
    have hdiff : ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2 ≤
        (G.adjMatrix u v) ^ 2 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg ha]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith
  calc
    (∑ u : G.verts, ∑ v : G.verts, ((pu : ℝ) • G.adjMatrix - sampledAdjMatrix G φ ω) u v ^ 2)
      ≤ ∑ u : G.verts, ∑ v : G.verts, (#G.edges : ℝ) * G.adjMatrix u v :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle_adj u v
    _ = 2 * (#G.edges : ℝ) ^ 2 := by
        simp_rw [← Finset.mul_sum, G.sum_adjMatrix_eq_two_mul_card_edges hG]; ring

/-- **Explicit expected spectral energy lower bound** (`\label{lemma:large_energy}` with explicit
constant `1 / 200`). -/
theorem expected_energy_sub_sampled_ge_explicit [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MultiHypergraph V E) (φ : E → ι) (pu : unitInterval) {Δ D : ℕ}
    (hG : G.IsUniform 2) (hΔ : G.maxDegree ≤ Δ)
    (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D)
    (hD1 : 1 ≤ D) (hDΔ : D ≤ Δ)
    (hp_lo : 100 / (#G.edges : ℝ) < (pu : ℝ)) (hp_hi : (pu : ℝ) ≤ 9 / 10) :
    (1 / 200 : ℝ) * ((pu : ℝ) * (#G.edges : ℝ) /
        (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * Real.log (#G.edges : ℝ))) ≤
      ∫ ω, (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ (pu : ℝ) ω).energy
        ∂(colorSampleMeasure ι pu) := by
  rcases Nat.eq_zero_or_pos #G.edges with hm0 | hm_pos
  · rw [hm0, Nat.cast_zero, mul_zero, zero_div, mul_zero]
    exact integral_nonneg fun _ ↦ Matrix.IsHermitian.energy_nonneg _
  set G' := G.induce G.nonIsolatedVerts
  set m : ℕ := #G.edges
  obtain ⟨hG', hm', hΔ', hD', hn'_le⟩ := nonIsolatedVerts_reduction_props hG φ hΔ hD
  have hp0 : 0 ≤ (pu : ℝ) := unitInterval.nonneg pu
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hpm_gt : 100 < (pu : ℝ) * (m : ℝ) := (div_lt_iff₀ hm_real_pos).mp hp_lo
  have hm_ge : 112 ≤ m := by
    have h1000 : (1000 : ℝ) < 9 * (m : ℝ) := by nlinarith
    have hnat : 1000 < 9 * m := by exact_mod_cast h1000
    omega
  have hlog_gt_one : 1 < Real.log (m : ℝ) := by
    have hm112 : (112 : ℝ) ≤ m := by exact_mod_cast hm_ge
    simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := lt_trans zero_lt_one hlog_gt_one
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast hD1.trans hDΔ
  have hsqrt_pos : 0 < Real.sqrt ((Δ : ℝ) * (D : ℝ)) := by positivity
  set t : ℝ := 20 * Real.log (m : ℝ) * Real.sqrt ((Δ : ℝ) * (D : ℝ))
  have ht_pos : 0 < t := by positivity
  let C : (ι → ℕ) → Matrix G'.verts G'.verts ℝ :=
    fun ω ↦ (pu : ℝ) • G'.adjMatrix - sampledAdjMatrix G' φ ω
  have htail_le : (colorSampleMeasure ι pu).real {ω | t ≤ ‖C ω‖} ≤ 1 / (m : ℝ) ^ 2 := by
    have h1 := colored_sampling_opNorm_tail_of_pos hG' φ pu hΔ' hD' ht_pos
    have hD_le_sqrt : (D : ℝ) ≤ Real.sqrt ((Δ : ℝ) * (D : ℝ)) := by
      have hD_le_Δ : (D : ℝ) ≤ Δ := by exact_mod_cast hDΔ
      nth_rw 1 [← Real.sqrt_sq hD_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hDt : (D : ℝ) * Real.sqrt ((Δ : ℝ) * (D : ℝ)) ≤ (Δ : ℝ) * (D : ℝ) :=
      (mul_le_mul_of_nonneg_right hD_le_sqrt hsqrt_pos.le).trans_eq
        (Real.mul_self_sqrt (by positivity))
    have hden_pos : 0 < 8 * (pu : ℝ) * (Δ : ℝ) * (D : ℝ) + 4 * (D : ℝ) * t := by positivity
    have hden_ub : 8 * (pu : ℝ) * (Δ : ℝ) * (D : ℝ) + 4 * (D : ℝ) * t ≤
        100 * Real.log (m : ℝ) * ((Δ : ℝ) * (D : ℝ)) := by
      have hterm2 : 4 * (D : ℝ) * t ≤ 80 * Real.log (m : ℝ) * ((Δ : ℝ) * (D : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hDt (by positivity : 0 ≤ 80 * Real.log (m : ℝ))
        dsimp only [t]; linarith
      nlinarith [mul_pos hΔ_pos hD_pos]
    have hratio : 4 * Real.log (m : ℝ) ≤
        t ^ 2 / (8 * (pu : ℝ) * (Δ : ℝ) * (D : ℝ) + 4 * (D : ℝ) * t) := by
      rw [le_div_iff₀ hden_pos]
      have hsq : t ^ 2 = 400 * (Real.log (m : ℝ)) ^ 2 * ((Δ : ℝ) * (D : ℝ)) := by
        dsimp only [t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq]; nlinarith [mul_pos hlog_pos (mul_pos hΔ_pos hD_pos)]
    have hexp_le : Real.exp (-t ^ 2 / (8 * (pu : ℝ) * (Δ : ℝ) * (D : ℝ) + 4 * (D : ℝ) * t)) ≤
        1 / (m : ℝ) ^ 4 := by
      have hexp4 : Real.exp (-(4 * Real.log (m : ℝ))) = 1 / (m : ℝ) ^ 4 := by
        have hlog4 : -(4 * Real.log (m : ℝ)) = Real.log (1 / (m : ℝ) ^ 4) := by
          rw [one_div, Real.log_inv, Real.log_pow]; ring
        rw [hlog4, Real.exp_log (by positivity)]
      rw [← hexp4, neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg hratio)
    calc
      (colorSampleMeasure ι pu).real {ω | t ≤ ‖C ω‖}
        ≤ 2 * (#G'.verts : ℝ) * (1 / (m : ℝ) ^ 4) :=
          h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ ≤ 4 * (m : ℝ) * (1 / (m : ℝ) ^ 4) := by
          have hn'_real : (#G'.verts : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn'_le
          nlinarith [show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 4 by positivity]
      _ ≤ 1 / (m : ℝ) ^ 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
          nlinarith [pow_pos hm_real_pos 2, pow_pos hm_real_pos 3]
  let Y : (ι → ℕ) → ℝ := fun ω ↦ ∑ u : G'.verts, ∑ v : G'.verts, (C ω u v) ^ 2
  let E : Set (ι → ℕ) := {ω | ‖C ω‖ ≤ t}
  have hE_meas : MeasurableSet E :=
    measurableSet_Iic.preimage
      (measurable_comp_sampledAdjMatrix G' φ fun S ↦ ‖(pu : ℝ) • G'.adjMatrix - S‖)
  have hY_int : Integrable Y (colorSampleMeasure ι pu) :=
    integrable_comp_sampledAdjMatrix G' φ pu fun S ↦
      ∑ u : G'.verts, ∑ v : G'.verts, (((pu : ℝ) • G'.adjMatrix - S) u v) ^ 2
  have hEn_int : Integrable
      (fun ω ↦ (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ (pu : ℝ) ω).energy)
      (colorSampleMeasure ι pu) :=
    (integrable_comp_sampledAdjMatrix G φ pu fun S ↦
      ((pu : ℝ) • G.adjMatrix - S).charpolyEnergy).congr
      (Filter.Eventually.of_forall fun ω ↦
        (Matrix.IsHermitian.energy_eq_charpolyEnergy _).symm)
  have hEc_int : ∫ ω, Eᶜ.indicator Y ω ∂(colorSampleMeasure ι pu) ≤ 2 := by
    have hpt : ∀ ω, Eᶜ.indicator Y ω ≤ Eᶜ.indicator (fun _ ↦ 2 * (m : ℝ) ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ Eᶜ
      · simp only [Set.indicator_of_mem hω]
        simpa only [Y, C, hm'] using frob_sq_le_two_mul_card_edges_sq hG' φ pu ω
      · simp [hω]
    have hEc_prob : (colorSampleMeasure ι pu).real Eᶜ ≤ 1 / (m : ℝ) ^ 2 := by
      refine (measureReal_mono ?_).trans htail_le
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
    calc
      ∫ ω, Eᶜ.indicator Y ω ∂(colorSampleMeasure ι pu)
        ≤ ∫ ω, Eᶜ.indicator (fun _ ↦ 2 * (m : ℝ) ^ 2) ω ∂(colorSampleMeasure ι pu) :=
          integral_mono (hY_int.indicator hE_meas.compl)
            ((integrable_const _).indicator hE_meas.compl) hpt
      _ = (colorSampleMeasure ι pu).real Eᶜ * (2 * (m : ℝ) ^ 2) := by
          rw [integral_indicator_const _ hE_meas.compl, smul_eq_mul]
      _ ≤ (1 / (m : ℝ) ^ 2) * (2 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hEc_prob (by positivity)
      _ = 2 := by field_simp [hm_real_pos.ne']
  have hEY_ge : (1 / 10 : ℝ) * ((pu : ℝ) * (m : ℝ)) ≤
      ∫ ω, E.indicator Y ω ∂(colorSampleMeasure ι pu) := by
    have hsplit : ∫ ω, E.indicator Y ω ∂(colorSampleMeasure ι pu) +
        ∫ ω, Eᶜ.indicator Y ω ∂(colorSampleMeasure ι pu) =
        ∫ ω, Y ω ∂(colorSampleMeasure ι pu) := by
      rw [← integral_add (hY_int.indicator hE_meas) (hY_int.indicator hE_meas.compl)]
      congr 1; exact Set.indicator_self_add_compl E Y
    have hY_lo := integral_frob_sq_ge hG' φ pu
    rw [hm'] at hY_lo
    nlinarith
  have hpt_en : ∀ ω, E.indicator (fun ω ↦ Y ω / t) ω ≤
      (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ (pu : ℝ) ω).energy := fun ω ↦ by
    rw [← energy_induce_nonIsolatedVerts_eq G φ (pu : ℝ) ω]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, div_le_iff₀ ht_pos]
      have hfrob := (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω
        |>.sum_sq_le_l2_opNorm_mul_energy)
      have hen_nn := (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy_nonneg
      linarith [mul_le_mul_of_nonneg_right hω hen_nn]
    · rw [Set.indicator_of_notMem hω]; exact Matrix.IsHermitian.energy_nonneg _
  have hInt_div : ∫ ω, E.indicator (fun ω ↦ Y ω / t) ω ∂(colorSampleMeasure ι pu) =
      (∫ ω, E.indicator Y ω ∂(colorSampleMeasure ι pu)) / t := by
    have hpull : E.indicator (fun ω ↦ Y ω / t) = fun ω ↦ E.indicator Y ω / t := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [hpull, integral_div]
  have hmono := integral_mono ((hY_int.div_const t).indicator hE_meas) hEn_int hpt_en
  rw [hInt_div] at hmono
  calc
    (1 / 200 : ℝ) * ((pu : ℝ) * (m : ℝ) /
        (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * Real.log (m : ℝ)))
      = ((1 / 10 : ℝ) * ((pu : ℝ) * (m : ℝ))) / t := by
        dsimp only [t]; field_simp [hsqrt_pos.ne', hlog_pos.ne']; ring
    _ ≤ (∫ ω, E.indicator Y ω ∂(colorSampleMeasure ι pu)) / t :=
        div_le_div_of_nonneg_right hEY_ge ht_pos.le
    _ ≤ ∫ ω, (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ (pu : ℝ) ω).energy
          ∂(colorSampleMeasure ι pu) := hmono

/-- **Expected spectral energy of centered sampled multi-graph**:
there exists a universal constant `c > 0` such that
`c * (p m / (√(Δ D) log m)) ≤ 𝔼[𝓔(p A - B)]`. -/
theorem expected_energy_sub_sampled_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E ι : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]
        (G : MultiHypergraph V E) (φ : E → ι) (pu : unitInterval) {Δ D : ℕ},
        G.IsUniform 2 →
        G.maxDegree ≤ Δ →
        (∀ i, (colorSubgraph G φ i).maxDegree ≤ D) →
        1 ≤ D → D ≤ Δ →
        100 / (#G.edges : ℝ) < (pu : ℝ) → (pu : ℝ) ≤ 9 / 10 →
        c * ((pu : ℝ) * (#G.edges : ℝ) /
            (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * Real.log (#G.edges : ℝ))) ≤
          ∫ ω, (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ (pu : ℝ) ω).energy
            ∂(colorSampleMeasure ι pu) :=
  ⟨1 / 200, by norm_num, fun G φ pu _ _ hG hΔ hD hD1 hDΔ hp_lo hp_hi ↦
    expected_energy_sub_sampled_ge_explicit G φ pu hG hΔ hD hD1 hDΔ hp_lo hp_hi⟩

end ExpectedEnergy

/-! ### 4. Expected Cut Surplus of Perturbed Sampled Adjacency Matrix -/

section ExpectedCutSurplus

variable {V E ι : Type*}

/-- Jensen lower bound for `Matrix.cutSurplus`:
`(M + p • A).cutSurplus ≤ 𝔼[(M + B).cutSurplus]`. -/
private lemma cutSurplus_add_smul_le_integral [Fintype ι] (G : MultiHypergraph V E) (φ : E → ι)
    (pu : unitInterval) (M : Matrix G.verts G.verts ℝ) :
    (M + (pu : ℝ) • G.adjMatrix).cutSurplus ≤
      ∫ ω, (M + sampledAdjMatrix G φ ω).cutSurplus ∂(colorSampleMeasure ι pu) := by
  have hInt_surp : Integrable (fun ω ↦ (M + sampledAdjMatrix G φ ω).cutSurplus)
      (colorSampleMeasure ι pu) :=
    integrable_comp_sampledAdjMatrix G φ pu fun S ↦ (M + S).cutSurplus
  rw [Matrix.cutSurplus_le_iff]
  intro x hx
  have hquad_int : ∀ u v : G.verts,
      Integrable (fun ω ↦ (M + sampledAdjMatrix G φ ω) u v * x u * x v)
        (colorSampleMeasure ι pu) := fun u v ↦
    integrable_comp_sampledAdjMatrix G φ pu fun S ↦ (M + S) u v * x u * x v
  have hsum_int : Integrable
      (fun ω ↦ -(1 / 2 : ℝ) * ∑ u : G.verts, ∑ v : G.verts,
        (M + sampledAdjMatrix G φ ω) u v * x u * x v)
      (colorSampleMeasure ι pu) :=
    (integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hquad_int u v).const_mul _
  have hpt : ∀ ω, -(1 / 2 : ℝ) * ∑ u : G.verts, ∑ v : G.verts,
        (M + sampledAdjMatrix G φ ω) u v * x u * x v ≤
      (M + sampledAdjMatrix G φ ω).cutSurplus := fun ω ↦
    (Matrix.cutSurplus_le_iff (M + sampledAdjMatrix G φ ω)).mp le_rfl x hx
  have hexp : ∫ ω, (-(1 / 2 : ℝ) * ∑ u : G.verts, ∑ v : G.verts,
        (M + sampledAdjMatrix G φ ω) u v * x u * x v) ∂(colorSampleMeasure ι pu) =
      -(1 / 2 : ℝ) * ∑ u : G.verts, ∑ v : G.verts,
        (M + (pu : ℝ) • G.adjMatrix) u v * x u * x v := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun v _ ↦ hquad_int u v]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun v _ ↦ hquad_int u v]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsamp_int := integrable_comp_sampledAdjMatrix G φ pu fun S ↦ S u v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, integral_mul_const]
    rw [integral_add (integrable_const _) hsamp_int, integral_const, probReal_univ, one_smul,
      integral_sampledAdjMatrix_apply]
  exact hexp ▸ integral_mono hsum_int hInt_surp hpt

/-- **Explicit expected cut-surplus lower bound** (`\label{lemma:ultimate}` with explicit constant
`1 / 768000`). -/
theorem expected_cutSurplus_add_sampled_ge_explicit [Fintype ι] [DecidableEq ι]
    (G : MultiHypergraph V E) (φ : E → ι) (pu : unitInterval) {Δ D : ℕ}
    (M : Matrix G.verts G.verts ℝ)
    (hG : G.IsUniform 2) (hΔ : G.maxDegree ≤ Δ)
    (hD : ∀ i, (colorSubgraph G φ i).maxDegree ≤ D)
    (hD1 : 1 ≤ D) (hDΔ : D ≤ Δ)
    (hp_lo : 100 / (#G.edges : ℝ) < (pu : ℝ)) (hp_hi : (pu : ℝ) ≤ 9 / 10)
    (hM : M.IsSymm) (hMdiag : ∀ u, M u u = 0) :
    (1 / 768000 : ℝ) * ((pu : ℝ) * (#G.edges : ℝ) /
        (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * (Real.log (#G.edges : ℝ)) ^ 2)) ≤
      ∫ ω, (M + sampledAdjMatrix G φ ω).cutSurplus ∂(colorSampleMeasure ι pu) := by
  classical
  rcases Nat.eq_zero_or_pos #G.edges with hm0 | hm_pos
  · rw [hm0, Nat.cast_zero, mul_zero, zero_div, mul_zero]
    exact integral_nonneg fun _ ↦ Matrix.cutSurplus_nonneg _ fun u ↦ by simp [hMdiag u]
  set G' := G.induce G.nonIsolatedVerts
  set m : ℕ := #G.edges
  have hS : ∀ e ∈ G.edges, G.inc e ⊆ G.nonIsolatedVerts :=
    fun _ he ↦ G.inc_subset_nonIsolatedVerts he
  have hSω : ∀ ω (e : E), e ∈ (sampledSubgraph G φ ω).edges →
      (sampledSubgraph G φ ω).inc e ⊆ G.nonIsolatedVerts := fun ω e he ↦ by
    rw [mem_sampledSubgraph_edges_iff] at he
    rw [sampledSubgraph_inc, ite_eq_left_iff.mpr fun h ↦ absurd he.2 h]
    exact hS e he.1
  obtain ⟨hG', hm', hΔ', hD', hn'_le_card⟩ := nonIsolatedVerts_reduction_props hG φ hΔ hD
  let emb : G'.verts ↪ G.verts :=
    ⟨fun u ↦ ⟨u.1, (MultiHypergraph.mem_induce_verts_iff.mp u.2).1⟩,
      fun u v h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  set M' : Matrix G'.verts G'.verts ℝ := M.submatrix emb emb
  have hM' : M'.IsSymm := hM.submatrix emb
  have hM'diag : ∀ u, M' u u = 0 := fun u ↦ hMdiag (emb u)
  have hsub_surp : ∫ ω, (M' + sampledAdjMatrix G' φ ω).cutSurplus ∂(colorSampleMeasure ι pu) ≤
      ∫ ω, (M + sampledAdjMatrix G φ ω).cutSurplus ∂(colorSampleMeasure ι pu) := by
    refine integral_mono
      (integrable_comp_sampledAdjMatrix G' φ pu fun S ↦ (M' + S).cutSurplus)
      (integrable_comp_sampledAdjMatrix G φ pu fun S ↦ (M + S).cutSurplus) fun ω ↦ ?_
    have hmat_eq : (M + sampledAdjMatrix G φ ω).submatrix emb emb =
        M' + sampledAdjMatrix G' φ ω := by
      ext u v
      change M (emb u) (emb v) + ((sampledSubgraph G φ ω).pairCodegree u.1 v.1 : ℝ) =
        M (emb u) (emb v) + ((sampledSubgraph G' φ ω).pairCodegree u.1 v.1 : ℝ)
      rw [sampledSubgraph_induce_eq_induce hS φ ω,
        (sampledSubgraph G φ ω).induce_pairCodegree_eq_of_forall_inc_subset (hSω ω)]
    rw [← hmat_eq]
    exact Matrix.cutSurplus_submatrix_le (M + sampledAdjMatrix G φ ω)
      (fun u ↦ by simp [hMdiag u]) emb
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hpm_gt : 100 < (pu : ℝ) * (m : ℝ) := (div_lt_iff₀ hm_real_pos).mp hp_lo
  have hm_ge : 112 ≤ m := by
    have h1000 : (1000 : ℝ) < 9 * (m : ℝ) := by nlinarith
    have hnat : 1000 < 9 * m := by exact_mod_cast h1000
    omega
  have hn'2 : 2 ≤ Fintype.card G'.verts := by
    rw [Fintype.card_coe]
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hm_pos
    have hsub0 : G.inc e₀ ⊆ G'.verts := fun v hv ↦
      MultiHypergraph.mem_induce_verts_iff.mpr ⟨G.inc_subset_verts he₀ hv, hS e₀ he₀ hv⟩
    have hcard0 := Finset.card_le_card hsub0
    rw [hG e₀ he₀] at hcard0; exact hcard0
  have hn'_le : Fintype.card G'.verts ≤ 2 * m := by rwa [Fintype.card_coe]
  have hlog_m_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_n'_pos : 0 < Real.log (Fintype.card G'.verts : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card G'.verts))
  have hlog_n'_le : Real.log (Fintype.card G'.verts : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have hn'_cast : (Fintype.card G'.verts : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn'_le
    have hlog2 : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m))
    calc
      Real.log (Fintype.card G'.verts : ℝ)
        ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log (by positivity) hn'_cast
      _ = Real.log 2 + Real.log (m : ℝ) := Real.log_mul (by norm_num) hm_real_pos.ne'
      _ ≤ 2 * Real.log (m : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((Δ : ℝ) * (D : ℝ)) := by
    have : (0 : ℝ) < D := by exact_mod_cast hD1
    have : (0 : ℝ) < Δ := by exact_mod_cast hD1.trans hDΔ
    positivity
  set T : ℝ := (1 / 200 : ℝ) * ((pu : ℝ) * (m : ℝ) /
      (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * Real.log (m : ℝ)))
  have hEn_lo : T ≤ ∫ ω,
      (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy
        ∂(colorSampleMeasure ι pu) := by
    have hm'_eq : #G'.edges = m := hm'
    have hp_lo' : 100 / (#G'.edges : ℝ) < (pu : ℝ) := by rwa [hm'_eq]
    have h := expected_energy_sub_sampled_ge_explicit G' φ pu hG' hΔ' hD' hD1 hDΔ hp_lo' hp_hi
    rwa [hm'_eq] at h
  have hMA' : (M' + (pu : ℝ) • G'.adjMatrix).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (hM'.add (G'.isSymm_adjMatrix.smul (pu : ℝ)))
  have hMA'_diag : ∀ u, (M' + (pu : ℝ) • G'.adjMatrix) u u = 0 := fun u ↦ by simp [hM'diag u]
  have hgoal_G' : (1 / 3840 : ℝ) * (T / Real.log (m : ℝ)) ≤
      ∫ ω, (M' + sampledAdjMatrix G' φ ω).cutSurplus ∂(colorSampleMeasure ι pu) := by
    by_cases hcase : T / 8 ≤ hMA'.energy
    · have h1 := hMA'.energy_div_log_le_cutSurplus hMA'_diag hn'2
      have h2 := cutSurplus_add_smul_le_integral G' φ pu M'
      have h3 : (1 / 3840 : ℝ) * (T / Real.log (m : ℝ)) ≤
          (1 / 240 : ℝ) * (hMA'.energy / Real.log (Fintype.card G'.verts : ℝ)) := by
        calc
          (1 / 3840 : ℝ) * (T / Real.log (m : ℝ))
            = (1 / 240 : ℝ) * ((T / 8) / (2 * Real.log (m : ℝ))) := by ring
          _ ≤ (1 / 240 : ℝ) * (hMA'.energy / (2 * Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hcase (by positivity)) (by norm_num)
          _ ≤ (1 / 240 : ℝ) * (hMA'.energy / Real.log (Fintype.card G'.verts : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hMA'.energy_nonneg hlog_n'_pos hlog_n'_le) (by norm_num)
      exact h3.trans (h1.trans h2)
    · push Not at hcase
      let hMB' : ∀ ω, (M' + sampledAdjMatrix G' φ ω).IsHermitian := fun ω ↦
        Matrix.isHermitian_iff_isSymm.mpr (hM'.add (isSymm_sampledAdjMatrix G' φ ω))
      have hpt_add : ∀ ω,
          (1 / 4 : ℝ) *
              (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy -
            hMA'.energy ≤ (hMB' ω).energy := fun ω ↦ by
        have hmat : -((pu : ℝ) • G'.adjMatrix - sampledAdjMatrix G' φ ω) =
            (M' + sampledAdjMatrix G' φ ω) + -(M' + (pu : ℝ) • G'.adjMatrix) := by
          ext u v; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
        have heq_en :
            (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy =
              ((hMB' ω).add hMA'.neg).energy := by
          rw [← (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy_neg,
            Matrix.IsHermitian.energy_eq_charpolyEnergy,
            Matrix.IsHermitian.energy_eq_charpolyEnergy, hmat]
        have hadd := (hMB' ω).energy_add_le hMA'.neg
        rw [hMA'.energy_neg, ← heq_en] at hadd; linarith
      have hInt_C : Integrable
          (fun ω ↦ (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy)
          (colorSampleMeasure ι pu) :=
        (integrable_comp_sampledAdjMatrix G' φ pu fun S ↦
          ((pu : ℝ) • G'.adjMatrix - S).charpolyEnergy).congr
          (Filter.Eventually.of_forall fun ω ↦
            (Matrix.IsHermitian.energy_eq_charpolyEnergy _).symm)
      have hInt_MB : Integrable (fun ω ↦ (hMB' ω).energy) (colorSampleMeasure ι pu) :=
        (integrable_comp_sampledAdjMatrix G' φ pu fun S ↦ (M' + S).charpolyEnergy).congr
          (Filter.Eventually.of_forall fun ω ↦
            (Matrix.IsHermitian.energy_eq_charpolyEnergy _).symm)
      have hInt_surp : Integrable (fun ω ↦ (M' + sampledAdjMatrix G' φ ω).cutSurplus)
          (colorSampleMeasure ι pu) :=
        integrable_comp_sampledAdjMatrix G' φ pu fun S ↦ (M' + S).cutSurplus
      have hMB_lo : T / 8 ≤ ∫ ω, (hMB' ω).energy ∂(colorSampleMeasure ι pu) := by
        have hInt_lhs : Integrable
            (fun ω ↦ (1 / 4 : ℝ) *
              (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy -
              hMA'.energy) (colorSampleMeasure ι pu) :=
          (hInt_C.const_mul _).sub (integrable_const _)
        have hm := integral_mono hInt_lhs hInt_MB hpt_add
        have hlhs_eq : ∫ ω, ((1 / 4 : ℝ) *
            (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy -
            hMA'.energy) ∂(colorSampleMeasure ι pu) =
            (1 / 4 : ℝ) * ∫ ω,
              (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G' φ (pu : ℝ) ω).energy
              ∂(colorSampleMeasure ι pu) - hMA'.energy := by
          rw [integral_sub (hInt_C.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
        linarith
      have hsurp_pt : ∀ ω,
          (1 / 240 : ℝ) * ((hMB' ω).energy / Real.log (Fintype.card G'.verts : ℝ)) ≤
            (M' + sampledAdjMatrix G' φ ω).cutSurplus := fun ω ↦
        (hMB' ω).energy_div_log_le_cutSurplus (fun u ↦ by simp [hM'diag u]) hn'2
      have hsurp_int := integral_mono ((hInt_MB.div_const _).const_mul _) hInt_surp hsurp_pt
      rw [integral_const_mul, integral_div] at hsurp_int
      have hMB_nn : 0 ≤ ∫ ω, (hMB' ω).energy ∂(colorSampleMeasure ι pu) :=
        integral_nonneg fun ω ↦ (hMB' ω).energy_nonneg
      calc
        (1 / 3840 : ℝ) * (T / Real.log (m : ℝ))
          = (1 / 240 : ℝ) * ((T / 8) / (2 * Real.log (m : ℝ))) := by ring
        _ ≤ (1 / 240 : ℝ) * ((∫ ω, (hMB' ω).energy ∂(colorSampleMeasure ι pu)) /
              (2 * Real.log (m : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hMB_lo (by positivity)) (by norm_num)
        _ ≤ (1 / 240 : ℝ) * ((∫ ω, (hMB' ω).energy ∂(colorSampleMeasure ι pu)) /
              Real.log (Fintype.card G'.verts : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hMB_nn hlog_n'_pos hlog_n'_le) (by norm_num)
        _ ≤ ∫ ω, (M' + sampledAdjMatrix G' φ ω).cutSurplus ∂(colorSampleMeasure ι pu) := hsurp_int
  have hconst_eq : (1 / 768000 : ℝ) * ((pu : ℝ) * (m : ℝ) /
      (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * (Real.log (m : ℝ)) ^ 2)) =
      (1 / 3840 : ℝ) * (T / Real.log (m : ℝ)) := by
    dsimp only [T]; field_simp [hsqrt_pos.ne', hlog_m_pos.ne']; ring
  exact (hconst_eq ▸ hgoal_G').trans hsub_surp

/-- **Expected cut surplus of perturbed sampled multi-graph**:
there exists a universal constant `c > 0` such that for every symmetric zero-diagonal matrix
`M : Matrix G.verts G.verts ℝ`,
`c * (p m / (√(Δ D) (log m)^2)) ≤ 𝔼[(M + B).cutSurplus]`. -/
theorem expected_cutSurplus_add_sampled_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E ι : Type*} [Fintype ι] [DecidableEq ι]
        (G : MultiHypergraph V E) (φ : E → ι) (pu : unitInterval) {Δ D : ℕ}
        (M : Matrix G.verts G.verts ℝ),
        G.IsUniform 2 →
        G.maxDegree ≤ Δ →
        (∀ i, (colorSubgraph G φ i).maxDegree ≤ D) →
        1 ≤ D → D ≤ Δ →
        100 / (#G.edges : ℝ) < (pu : ℝ) → (pu : ℝ) ≤ 9 / 10 →
        M.IsSymm → (∀ u, M u u = 0) →
        c * ((pu : ℝ) * (#G.edges : ℝ) /
            (Real.sqrt ((Δ : ℝ) * (D : ℝ)) * (Real.log (#G.edges : ℝ)) ^ 2)) ≤
          ∫ ω, (M + sampledAdjMatrix G φ ω).cutSurplus ∂(colorSampleMeasure ι pu) :=
  ⟨1 / 768000, by norm_num, fun G φ pu _ _ M hG hΔ hD hD1 hDΔ hp_lo hp_hi hM hMdiag ↦
    expected_cutSurplus_add_sampled_ge_explicit G φ pu M hG hΔ hD hD1 hDΔ hp_lo hp_hi hM hMdiag⟩

/-- **Intended-domain joint non-vacuity witness** on a rainbow `200`-edge matching (`V = Fin 400`,
`E = ι = Fin 200`, `Δ = D = 1`, `pu = 3 / 4`), verifying simultaneous satisfaction of all Section 4
hypotheses and strict positivity of both expected energy and expected cut surplus. -/
theorem exists_colored_sampling_regime_witness :
    ∃ (G : MultiHypergraph (Fin 400) (Fin 200)) (φ : Fin 200 → Fin 200) (pu : unitInterval),
      G.IsUniform 2 ∧ #G.edges = 200 ∧ G.maxDegree ≤ 1 ∧
        (∀ i, (colorSubgraph G φ i).maxDegree ≤ 1) ∧
        100 / (#G.edges : ℝ) < (pu : ℝ) ∧ (pu : ℝ) ≤ 9 / 10 ∧
        0 < ∫ ω, (isHermitian_smul_adjMatrix_sub_sampledAdjMatrix G φ (pu : ℝ) ω).energy
              ∂(colorSampleMeasure (Fin 200) pu) ∧
        0 < ∫ ω, ((0 : Matrix G.verts G.verts ℝ) + sampledAdjMatrix G φ ω).cutSurplus
              ∂(colorSampleMeasure (Fin 200) pu) := by
  let G : MultiHypergraph (Fin 400) (Fin 200) :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun e ↦ {⟨2 * e.1, by omega⟩, ⟨2 * e.1 + 1, by omega⟩}
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
  let pu : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hG : G.IsUniform 2 := fun e _ ↦ Finset.card_pair (by simp [Fin.ext_iff])
  have hm : #G.edges = 200 := by simp [G]
  have hΔ : G.maxDegree ≤ 1 := by
    rw [MultiHypergraph.maxDegree_le_iff]; intro v _; rw [MultiHypergraph.degree_def]
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    rw [MultiHypergraph.mem_incEdges_iff] at he₁ he₂
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    have h1 : v.1 = 2 * e₁.1 ∨ v.1 = 2 * e₁.1 + 1 := by
      rcases he₁.2 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h2 : v.1 = 2 * e₂.1 ∨ v.1 = 2 * e₂.1 + 1 := by
      rcases he₂.2 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    exact Fin.ext (by omega)
  have hD : ∀ i, (colorSubgraph G id i).maxDegree ≤ 1 := fun i ↦ by
    rw [MultiHypergraph.maxDegree_le_iff]; intro v _
    exact ((isSubhypergraph_colorSubgraph G id i).degree_le v).trans
      ((G.degree_le_maxDegree v).trans hΔ)
  have hp_lo : 100 / (#G.edges : ℝ) < (pu : ℝ) := by rw [hm]; norm_num [pu]
  have hp_hi : (pu : ℝ) ≤ 9 / 10 := by norm_num [pu]
  have hlog_pos : 0 < Real.log (#G.edges : ℝ) := by rw [hm]; exact Real.log_pos (by norm_num)
  have hen := expected_energy_sub_sampled_ge_explicit G id pu hG hΔ hD (le_refl 1) (le_refl 1)
    hp_lo hp_hi
  have hsurp := expected_cutSurplus_add_sampled_ge_explicit G id pu 0 hG hΔ hD (le_refl 1)
    (le_refl 1) hp_lo hp_hi Matrix.isSymm_zero (fun _ ↦ rfl)
  have hpos1 : 0 < (1 / 200 : ℝ) * ((pu : ℝ) * (#G.edges : ℝ) /
      (Real.sqrt ((1 : ℕ) * (1 : ℕ)) * Real.log (#G.edges : ℝ))) := by
    rw [hm]; simp only [pu, Nat.cast_one, mul_one, Real.sqrt_one]; positivity
  have hpos2 : 0 < (1 / 768000 : ℝ) * ((pu : ℝ) * (#G.edges : ℝ) /
      (Real.sqrt ((1 : ℕ) * (1 : ℕ)) * (Real.log (#G.edges : ℝ)) ^ 2)) := by
    rw [hm]; simp only [pu, Nat.cast_one, mul_one, Real.sqrt_one]; positivity
  exact ⟨G, id, pu, hG, hm, hΔ, hD, hp_lo, hp_hi, hpos1.trans_le hen, hpos2.trans_le hsurp⟩

end ExpectedCutSurplus

end

end Papers.arxiv_2410_01682
