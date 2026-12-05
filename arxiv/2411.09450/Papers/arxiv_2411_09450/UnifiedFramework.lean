module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Jiang Zhou, "Unified bounds for
   the independence number of graph powers", arXiv:2411.09450, https://arxiv.org/abs/2411.09450.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09450.Preliminaries
public import PaperLib.Combinatorics.SimpleGraph.DistancePower

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Unified Framework for Bounds on the $k$-Independence Number

This module formalizes Section 3 of Aida Abiad and Jiang Zhou,
*"Unified bounds for the independence number of graph powers"* (`arXiv:2411.09450`, 2024), under
standard Lean axioms:

1. **$k$-distance colorings**: Partition characterization `IsDistColoring` of vertex sets into
   $k$-independent sets and equivalence with proper colorings of the $k$-th distance power
   $G^{(k)}$.
2. **Distance matrix-vector pairs $\mathcal{M}_k(G)$ and unified $k$-independence bounds**:
   Identification `distMatrixVectorPairSet G k = matrixVectorPairSet (G.graphPower k)` and the
   three unified bounds for $k$-independent sets, $\alpha_k(G)$, and $k$-distance colorings.
3. **Symmetric adjacency-support matrices $\mathcal{S}(G)$ and polynomial support vanishing**:
   The matrix family `symmAdjSupportMatrixSet G` and degree-bounded vanishing of $p(A)_{uv}$ beyond
   extended distance $\deg p$.
4. **Eigenvector, Lovász $\vartheta$, Schrijver $\vartheta'$, and constant row-sum polynomial
   bounds**: Spectral upper bounds on $\alpha_k(G)$ and spectral lower bounds on
   $\vartheta(\overline{G^k})$ and $\vartheta'(\overline{G^k})$ from positive-semidefinite matrix
   polynomials $p(A)$, together with their constant row-sum specialization.
5. **Walk-count lower bound on $\vartheta'(\overline{G^{2k}})$**: Walk and closed-walk counts
   `walkCount` and `closedWalkCount`, matrix power trace/bilinear identities, and the ratio lower
   bound $w_{2k}(G) / c_{2k}(G) \le \vartheta'(\overline{G^{2k}})$.
6. **Concrete non-vacuity witnesses**: Explicit matrix-vector, coloring, and equality witnesses on
   `SimpleGraph.pathGraph 4`.

## Main declarations

* `Papers.arxiv_2411_09450.IsDistColoring`,
  `Papers.arxiv_2411_09450.isDistColoring_def`,
  `Papers.arxiv_2411_09450.isDistColoring_iff`,
  `Papers.arxiv_2411_09450.isDistColoring_iff_nonempty_coloring`: $k$-distance colorings and
  equivalence with proper colorings of $G^{(k)}$.
* `Papers.arxiv_2411_09450.distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.distMatrixVectorPairSet_def`,
  `Papers.arxiv_2411_09450.mem_distMatrixVectorPairSet_iff`,
  `Papers.arxiv_2411_09450.distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower`: the
  distance matrix-vector pair family $\mathcal{M}_k(G)$.
* `Papers.arxiv_2411_09450.sum_sq_card_le_of_mem_distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.distIndepNum_le_of_mem_distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.sum_sq_card_coloring_le_of_mem_distMatrixVectorPairSet`: unified
  matrix-vector bounds on $k$-independent sets, $\alpha_k(G)$, and $k$-distance colorings.
* `Papers.arxiv_2411_09450.symmAdjSupportMatrixSet`,
  `Papers.arxiv_2411_09450.symmAdjSupportMatrixSet_def`,
  `Papers.arxiv_2411_09450.mem_symmAdjSupportMatrixSet_iff`,
  `Papers.arxiv_2411_09450.mem_symmAdjSupportMatrixSet_iff_adj`,
  `Papers.arxiv_2411_09450.aeval_eq_zero_of_mem_symmAdjSupportMatrixSet`: the symmetric
  adjacency-support family $\mathcal{S}(G)$ and degree-bounded polynomial support vanishing.
* `Papers.arxiv_2411_09450.aeval_mulVec_eq_eval_smul`,
  `Papers.arxiv_2411_09450.distIndepNum_le_of_mem_symmAdjSupportMatrixSet`: polynomial
  eigenvector upper bound on $\alpha_k(G)$.
* `Papers.arxiv_2411_09450.dotProduct_ones_div_trace_le_lovaszTheta_compl_graphPower`,
  `Papers.arxiv_2411_09450.dotProduct_ones_div_trace_le_schrijverTheta_compl_graphPower`:
  polynomial lower bounds on $\vartheta(\overline{G^k})$ and $\vartheta'(\overline{G^k})$.
* `Papers.arxiv_2411_09450.distIndepNum_le_of_rowSum_aeval`,
  `Papers.arxiv_2411_09450.card_mul_eval_div_trace_le_lovaszTheta_compl_graphPower`,
  `Papers.arxiv_2411_09450.distIndepNum_le_and_card_mul_div_trace_le_of_rowSum`: constant row-sum
  polynomial bounds on $\alpha_k(G)$ and $\vartheta(\overline{G^k})$.
* `Papers.arxiv_2411_09450.walkCount`, `Papers.arxiv_2411_09450.walkCount_def`,
  `Papers.arxiv_2411_09450.closedWalkCount`, `Papers.arxiv_2411_09450.closedWalkCount_def`,
  `Papers.arxiv_2411_09450.walkCount_eq_dotProduct_ones_adjMatrix_pow`,
  `Papers.arxiv_2411_09450.closedWalkCount_eq_trace_adjMatrix_pow`,
  `Papers.arxiv_2411_09450.walkCount_div_closedWalkCount_le_schrijverTheta`: walk-count lower
  bound on $\vartheta'(\overline{G^{2k}})$.
* `Papers.arxiv_2411_09450.pathGraph_four_witnesses`: concrete non-vacuity and equality witnesses
  on `SimpleGraph.pathGraph 4`.

## Source correspondence

Corresponds to Section 3 of
`main.tex`:
* $k$-distance coloring: `Papers.arxiv_2411_09450.IsDistColoring`,
  `Papers.arxiv_2411_09450.isDistColoring_iff_nonempty_coloring`
* $\mathcal{M}_k(G)$ and `\label{thm1}`: `Papers.arxiv_2411_09450.distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower`,
  `Papers.arxiv_2411_09450.sum_sq_card_le_of_mem_distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.distIndepNum_le_of_mem_distMatrixVectorPairSet`,
  `Papers.arxiv_2411_09450.sum_sq_card_coloring_le_of_mem_distMatrixVectorPairSet`
* $\mathcal{S}(G)$ and `\label{thm:6}`: `Papers.arxiv_2411_09450.symmAdjSupportMatrixSet`,
  `Papers.arxiv_2411_09450.aeval_eq_zero_of_mem_symmAdjSupportMatrixSet`,
  `Papers.arxiv_2411_09450.distIndepNum_le_of_mem_symmAdjSupportMatrixSet`
* `\label{thm:7}`:
  `Papers.arxiv_2411_09450.dotProduct_ones_div_trace_le_lovaszTheta_compl_graphPower`,
  `Papers.arxiv_2411_09450.dotProduct_ones_div_trace_le_schrijverTheta_compl_graphPower`
* `\label{thm2}`:
  `Papers.arxiv_2411_09450.distIndepNum_le_and_card_mul_div_trace_le_of_rowSum`
* Walk counts $w_k(G)$, $c_k(G)$, and Corollary 1:
  `Papers.arxiv_2411_09450.walkCount`, `Papers.arxiv_2411_09450.closedWalkCount`,
  `Papers.arxiv_2411_09450.walkCount_div_closedWalkCount_le_schrijverTheta`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2411_09450

/-! ### 1. $k$-distance colorings -/

/-- A $t$-part vertex partition `part : Fin t → Finset V` is a *$k$-distance coloring* of `G` if
every vertex belongs to a unique part `part i` and each part is $k$-independent in `G`. -/
def IsDistColoring {V : Type*} (G : SimpleGraph V) (k t : ℕ) (part : Fin t → Finset V) : Prop :=
  (∀ u : V, ∃! i : Fin t, u ∈ part i) ∧ ∀ i : Fin t, G.IsDistIndepSet k (part i : Set V)

/-- Definitional unfolding of `IsDistColoring`. -/
theorem isDistColoring_def {V : Type*} (G : SimpleGraph V) (k t : ℕ)
    (part : Fin t → Finset V) :
    IsDistColoring G k t part =
      ((∀ u : V, ∃! i : Fin t, u ∈ part i) ∧
        ∀ i : Fin t, G.IsDistIndepSet k (part i : Set V)) :=
  rfl

/-- Characterization of `IsDistColoring`. -/
@[simp, grind =]
theorem isDistColoring_iff {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    {part : Fin t → Finset V} :
    IsDistColoring G k t part ↔
      (∀ u : V, ∃! i : Fin t, u ∈ part i) ∧
        ∀ i : Fin t, G.IsDistIndepSet k (part i : Set V) :=
  Iff.rfl

/-- A finite simple graph `G` admits a $t$-part $k$-distance coloring if and only if its $k$-th
distance power `G.graphPower k` admits a proper coloring with `Fin t`. -/
theorem isDistColoring_iff_nonempty_coloring {V : Type*} [Finite V]
    (G : SimpleGraph V) (k t : ℕ) :
    (∃ part : Fin t → Finset V, IsDistColoring G k t part) ↔
      Nonempty ((G.graphPower k).Coloring (Fin t)) := by
  let instFintype : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨part, huniq, hind⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ Classical.choose (huniq u).exists) ?_⟩
    intro u v huv heq
    set i : Fin t := Classical.choose (huniq u).exists
    have hu : u ∈ part i := Classical.choose_spec (huniq u).exists
    have hv : v ∈ part i := by
      have hv' : v ∈ part (Classical.choose (huniq v).exists) :=
        Classical.choose_spec (huniq v).exists
      rwa [← heq] at hv'
    exact hind i (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv.ne huv
  · rintro ⟨c⟩
    refine ⟨fun i ↦ Finset.univ.filter (fun u ↦ c u = i), ?_, ?_⟩
    · intro u
      exact ⟨c u, by simp, fun i hi ↦ (Finset.mem_filter.mp hi).2.symm⟩
    · intro i u hu v hv _ hadj
      have hcu : c u = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hcv : c v = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      exact c.valid hadj (hcu.trans hcv.symm)

/-! ### 2. Distance matrix-vector pairs $\mathcal{M}_k(G)$ and unified bounds -/

/-- The set of real matrix-vector pairs `(M, x)` associated with a finite simple graph `G` and
distance threshold `k`: `M` is positive semidefinite and vanishes on vertex pairs at extended
distance strictly greater than `k`, while `x` lies in the column space of `M` and is nowhere zero.
-/
def distMatrixVectorPairSet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Set (Matrix V V ℝ × (V → ℝ)) :=
  {p | p.1.PosSemidef ∧ (∀ u v, (k : ℕ∞) < G.edist u v → p.1 u v = 0) ∧
    p.2 ∈ Set.range p.1.mulVec ∧ ∀ u, p.2 u ≠ 0}

/-- Definitional unfolding of `distMatrixVectorPairSet`. -/
theorem distMatrixVectorPairSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    distMatrixVectorPairSet G k =
      {p | p.1.PosSemidef ∧ (∀ u v, (k : ℕ∞) < G.edist u v → p.1 u v = 0) ∧
        p.2 ∈ Set.range p.1.mulVec ∧ ∀ u, p.2 u ≠ 0} :=
  rfl

/-- Membership characterization for `distMatrixVectorPairSet`. -/
@[simp, grind =]
theorem mem_distMatrixVectorPairSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {p : Matrix V V ℝ × (V → ℝ)} :
    p ∈ distMatrixVectorPairSet G k ↔
      p.1.PosSemidef ∧ (∀ u v, (k : ℕ∞) < G.edist u v → p.1 u v = 0) ∧
        p.2 ∈ Set.range p.1.mulVec ∧ ∀ u, p.2 u ≠ 0 :=
  Iff.rfl

private lemma compl_graphPower_adj_iff_lt_edist {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (G.graphPower k)ᶜ.Adj u v ↔ (k : ℕ∞) < G.edist u v := by
  rw [SimpleGraph.compl_adj, SimpleGraph.graphPower_adj]
  constructor
  · rintro ⟨hne, hnot⟩
    exact lt_of_not_ge fun hle ↦ hnot ⟨hne, hle⟩
  · intro hlt
    have hne : u ≠ v := by
      rintro rfl
      simp at hlt
    exact ⟨hne, fun ⟨_, hle⟩ ↦ hlt.not_ge hle⟩

/-- The distance matrix-vector pair set `distMatrixVectorPairSet G k` coincides with
`matrixVectorPairSet (G.graphPower k)`. -/
theorem distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    distMatrixVectorPairSet G k = matrixVectorPairSet (G.graphPower k) := by
  ext ⟨M, x⟩
  simp only [mem_distMatrixVectorPairSet_iff, mem_matrixVectorPairSet_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun u v ↦ ?_
  have hiff : (k : ℕ∞) < G.edist u v ↔ u ≠ v ∧ ¬ (G.graphPower k).Adj u v := by
    rw [← compl_graphPower_adj_iff_lt_edist, SimpleGraph.compl_adj]
  exact ⟨fun h hne hadj ↦ h (hiff.mpr ⟨hne, hadj⟩), fun h hlt ↦
    let ⟨hne, hadj⟩ := hiff.mp hlt
    h hne hadj⟩

/-- For any `(M, x) ∈ distMatrixVectorPairSet G k` and any $k$-independent set `S` of `G`,
`((S.card : ℝ) ^ 2) ≤ (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2`. -/
theorem sum_sq_card_le_of_mem_distMatrixVectorPairSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {M : Matrix V V ℝ} {x : V → ℝ}
    (hMx : (M, x) ∈ distMatrixVectorPairSet G k) {S : Finset V}
    (hS : G.IsDistIndepSet k (S : Set V)) :
    ((S.card : ℝ) ^ 2) ≤ (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2 := by
  rw [distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower] at hMx
  exact sum_sq_card_le_of_mem_matrixVectorPairSet hMx hS

/-- For any `(M, x) ∈ distMatrixVectorPairSet G k` on a nonempty finite graph `G`,
`(G.distIndepNum k : ℝ)` is at most
`(x ⬝ᵥ (drazinInverse M *ᵥ x)) * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ M u u / (x u) ^ 2)`.
-/
theorem distIndepNum_le_of_mem_distMatrixVectorPairSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {k : ℕ} {M : Matrix V V ℝ} {x : V → ℝ}
    (hMx : (M, x) ∈ distMatrixVectorPairSet G k) :
    (G.distIndepNum k : ℝ) ≤
      (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / (x u) ^ 2) := by
  rw [distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower] at hMx
  rw [SimpleGraph.distIndepNum_def]
  exact indepNum_le_of_mem_matrixVectorPairSet hMx

private lemma sum_partition_eq_sum_univ {V : Type*} [Fintype V] {t : ℕ}
    {part : Fin t → Finset V} (huniq : ∀ u : V, ∃! i : Fin t, u ∈ part i) (f : V → ℝ) :
    (∑ i : Fin t, ∑ u ∈ part i, f u) = ∑ u : V, f u := by
  classical
  calc ∑ i : Fin t, ∑ u ∈ part i, f u
    _ = ∑ i : Fin t, ∑ u : V, if u ∈ part i then f u else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ((Finset.sum_ite_mem Finset.univ (part i) f).trans (by simp)).symm
    _ = ∑ u : V, ∑ i : Fin t, if u ∈ part i then f u else 0 := Finset.sum_comm
    _ = ∑ u : V, f u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      obtain ⟨i₀, hi₀, hi₀_uniq⟩ := huniq u
      rw [Finset.sum_eq_single i₀]
      · split_ifs
        rfl
      · intro j _ hj
        split_ifs with h
        · exact False.elim (hj (hi₀_uniq j h))
        · rfl
      · intro hi₀_univ
        exact False.elim (hi₀_univ (Finset.mem_univ i₀))

/-- For any `(M, x) ∈ distMatrixVectorPairSet G k` and any $k$-distance coloring `part` of `G`,
the sum of squared part sizes satisfies
`(∑ i : Fin t, ((part i).card : ℝ) ^ 2) ≤`
`(x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u : V, M u u / (x u) ^ 2`. -/
theorem sum_sq_card_coloring_le_of_mem_distMatrixVectorPairSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k t : ℕ} {M : Matrix V V ℝ} {x : V → ℝ}
    (hMx : (M, x) ∈ distMatrixVectorPairSet G k) {part : Fin t → Finset V}
    (hpart : IsDistColoring G k t part) :
    (∑ i : Fin t, ((part i).card : ℝ) ^ 2) ≤
      (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u : V, M u u / (x u) ^ 2 := by
  calc ∑ i : Fin t, ((part i).card : ℝ) ^ 2
    _ ≤ ∑ i : Fin t, (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ part i, M u u / (x u) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        sum_sq_card_le_of_mem_distMatrixVectorPairSet hMx (hpart.2 i)
    _ = (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ i : Fin t, ∑ u ∈ part i, M u u / (x u) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ = (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u : V, M u u / (x u) ^ 2 := by
      rw [sum_partition_eq_sum_univ hpart.1]

/-! ### 3. Symmetric adjacency-support matrices $\mathcal{S}(G)$ and polynomial vanishing -/

/-- The set of real symmetric matrices `A` associated with a simple graph `G` such that `A u v = 0`
whenever `(1 : ℕ∞) < G.edist u v`. -/
def symmAdjSupportMatrixSet {V : Type*} (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {A | A.IsSymm ∧ ∀ u v, (1 : ℕ∞) < G.edist u v → A u v = 0}

/-- Definitional unfolding of `symmAdjSupportMatrixSet`. -/
theorem symmAdjSupportMatrixSet_def {V : Type*} (G : SimpleGraph V) :
    symmAdjSupportMatrixSet G = {A | A.IsSymm ∧ ∀ u v, (1 : ℕ∞) < G.edist u v → A u v = 0} :=
  rfl

/-- Membership characterization for `symmAdjSupportMatrixSet`. -/
@[simp, grind =]
theorem mem_symmAdjSupportMatrixSet_iff {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ} :
    A ∈ symmAdjSupportMatrixSet G ↔ A.IsSymm ∧ ∀ u v, (1 : ℕ∞) < G.edist u v → A u v = 0 :=
  Iff.rfl

/-- Adjacency characterization for `symmAdjSupportMatrixSet`: a real matrix lies in
`symmAdjSupportMatrixSet G` if and only if it is symmetric and vanishes on all distinct
nonadjacent vertex pairs. -/
theorem mem_symmAdjSupportMatrixSet_iff_adj {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ} :
    A ∈ symmAdjSupportMatrixSet G ↔ A.IsSymm ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0 := by
  rw [mem_symmAdjSupportMatrixSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ ?_
  have hiff : (1 : ℕ∞) < G.edist u v ↔ u ≠ v ∧ ¬ G.Adj u v := by
    rw [← not_le, SimpleGraph.edist_le_one_iff_adj_or_eq, not_or, and_comm]
  exact ⟨fun h hne hadj ↦ h (hiff.mpr ⟨hne, hadj⟩), fun h hlt ↦
    let ⟨hne, hadj⟩ := hiff.mp hlt
    h hne hadj⟩

private lemma pow_apply_eq_zero_of_mem_symmAdjSupportMatrixSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G) :
    ∀ (m : ℕ) (u v : V), (m : ℕ∞) < G.edist u v → (A ^ m) u v = 0
  | 0, u, v, h => by
    have huv : u ≠ v := by
      rintro rfl
      simp at h
    rw [pow_zero, Matrix.one_apply_ne huv]
  | m + 1, u, v, h => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : (1 : ℕ∞) < G.edist u w
    · rw [(mem_symmAdjSupportMatrixSet_iff.mp hA).2 u w h1, zero_mul]
    · have hle1 : G.edist u w ≤ 1 := not_lt.mp h1
      have hlt : (m : ℕ∞) < G.edist w v := by
        by_contra! hle
        have htri : G.edist u v ≤ ((m + 1 : ℕ) : ℕ∞) := by
          calc G.edist u v
            _ ≤ G.edist u w + G.edist w v := G.edist_triangle
            _ ≤ 1 + (m : ℕ∞) := add_le_add hle1 hle
            _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
        exact h.not_ge htri
      rw [pow_apply_eq_zero_of_mem_symmAdjSupportMatrixSet hA m w v hlt, mul_zero]

/-- If `A ∈ symmAdjSupportMatrixSet G` and `p : ℝ[X]` has degree at most `k`, then
`(Polynomial.aeval A p) u v = 0` whenever `(k : ℕ∞) < G.edist u v`. -/
theorem aeval_eq_zero_of_mem_symmAdjSupportMatrixSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G) (p : ℝ[X])
    {k : ℕ} (hp : p.natDegree ≤ k) {u v : V} (huv : (k : ℕ∞) < G.edist u v) :
    (Polynomial.aeval A p) u v = 0 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def,
    Matrix.smul_apply, smul_eq_mul]
  have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp
  have hlt : (i : ℕ∞) < G.edist u v := lt_of_le_of_lt (Nat.cast_le.mpr hik) huv
  rw [pow_apply_eq_zero_of_mem_symmAdjSupportMatrixSet hA i u v hlt, mul_zero]

/-! ### 4. Polynomial eigenvector and Lovász / Schrijver $\vartheta$-bounds -/

private lemma pow_mulVec_eq_pow_smul {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    {A : Matrix V V R} {y : V → R} {lam : R} (hAy : A *ᵥ y = lam • y) :
    ∀ m : ℕ, (A ^ m) *ᵥ y = (lam ^ m) • y
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_smul,
      pow_mulVec_eq_pow_smul hAy m, smul_smul, mul_comm, ← pow_succ]

/-- If `A *ᵥ y = lam • y`, then `Polynomial.aeval A p *ᵥ y = p.eval lam • y` for every
polynomial `p`. -/
theorem aeval_mulVec_eq_eval_smul {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    {A : Matrix V V R} {y : V → R} {lam : R} (hAy : A *ᵥ y = lam • y) (p : R[X]) :
    Polynomial.aeval A p *ᵥ y = p.eval lam • y := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, Matrix.sum_mulVec]
  calc ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.aeval A (Polynomial.C (p.coeff i) * Polynomial.X ^ i) *ᵥ y
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i * lam ^ i) • y := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def,
        Matrix.smul_mulVec, pow_mulVec_eq_pow_smul hAy i, smul_smul]
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * lam ^ i) • y :=
      Finset.sum_smul.symm
    _ = p.eval lam • y := by rw [← Polynomial.eval_eq_sum_range]

/-- If `A ∈ symmAdjSupportMatrixSet G` has a nowhere-zero eigenvector `y` with eigenvalue `lam`
and `p : ℝ[X]` has degree at most `k` with `Polynomial.aeval A p` positive semidefinite and
`0 < p.eval lam`, then `(G.distIndepNum k : ℝ)` is at most
`((y ⬝ᵥ y) / p.eval lam)` times
`Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (Polynomial.aeval A p) u u / (y u) ^ 2)`. -/
theorem distIndepNum_le_of_mem_symmAdjSupportMatrixSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G)
    {lam : ℝ} {y : V → ℝ} (hy : ∀ u, y u ≠ 0) (hAy : A *ᵥ y = lam • y) {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_lam : 0 < p.eval lam) :
    (G.distIndepNum k : ℝ) ≤
      ((y ⬝ᵥ y) / p.eval lam) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ (Polynomial.aeval A p) u u / (y u) ^ 2) := by
  let M : Matrix V V ℝ := Polynomial.aeval A p
  have hMy_mul : M *ᵥ y = p.eval lam • y := aeval_mulVec_eq_eval_smul hAy p
  have hy_range : y ∈ Set.range M.mulVec := by
    refine ⟨(p.eval lam)⁻¹ • y, ?_⟩
    rw [Matrix.mulVec_smul, hMy_mul, smul_smul, inv_mul_cancel₀ hp_lam.ne', one_smul]
  have hMy_mem : (M, y) ∈ distMatrixVectorPairSet G k :=
    ⟨hp_psd, fun u v huv ↦ aeval_eq_zero_of_mem_symmAdjSupportMatrixSet hA p hp_deg huv,
      hy_range, hy⟩
  have hM_ginv : IsGroupInvertible M := hp_psd.isHermitian.isGroupInvertible
  have hdrazin : drazinInverse M *ᵥ y = (p.eval lam)⁻¹ • y :=
    drazinInverse_mulVec_of_mulVec_eq_smul hM_ginv hp_lam.ne' hMy_mul
  have hquad : y ⬝ᵥ (drazinInverse M *ᵥ y) = (y ⬝ᵥ y) / p.eval lam := by
    rw [hdrazin, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  have hbound := distIndepNum_le_of_mem_distMatrixVectorPairSet hMy_mem
  rwa [hquad] at hbound

private lemma trace_inv_smul_mem_lovaszThetaSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G)
    {k : ℕ} {p : ℝ[X]} (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_tr : 0 < (Polynomial.aeval A p).trace) :
    (Polynomial.aeval A p).trace⁻¹ • Polynomial.aeval A p ∈ (G.graphPower k)ᶜ.lovaszThetaSet := by
  let M : Matrix V V ℝ := Polynomial.aeval A p
  rw [SimpleGraph.mem_lovaszThetaSet_iff]
  refine ⟨hp_psd.smul (inv_nonneg.mpr hp_tr.le), ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hp_tr.ne']
  · intro u v huv
    have hlt : (k : ℕ∞) < G.edist u v := compl_graphPower_adj_iff_lt_edist.mp huv
    rw [Matrix.smul_apply, smul_eq_mul,
      aeval_eq_zero_of_mem_symmAdjSupportMatrixSet hA p hp_deg hlt, mul_zero]

private lemma sum_trace_inv_smul_eq_dotProduct_div {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) :
    (∑ u : V, ∑ v : V, (M.trace⁻¹ • M) u v) = ((1 : V → ℝ) ⬝ᵥ (M *ᵥ 1)) / M.trace := by
  have hsum : (∑ u : V, ∑ v : V, M u v) = (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1) := by
    simp [dotProduct, Matrix.mulVec]
  calc ∑ u : V, ∑ v : V, (M.trace⁻¹ • M) u v
    _ = ∑ u : V, ∑ v : V, M.trace⁻¹ * M u v := by simp
    _ = M.trace⁻¹ * ∑ u : V, ∑ v : V, M u v := by
      simp_rw [← Finset.mul_sum]
    _ = ((1 : V → ℝ) ⬝ᵥ (M *ᵥ 1)) / M.trace := by
      rw [hsum, inv_mul_eq_div]

/-- For `A ∈ symmAdjSupportMatrixSet G` and `p : ℝ[X]` of degree at most `k` with
`Polynomial.aeval A p` positive semidefinite and positive trace, the normalized all-ones bilinear
form satisfies
`((1 : V → ℝ) ⬝ᵥ (Polynomial.aeval A p *ᵥ 1)) / (Polynomial.aeval A p).trace ≤`
`(G.graphPower k)ᶜ.lovaszTheta`. -/
theorem dotProduct_ones_div_trace_le_lovaszTheta_compl_graphPower {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G)
    {k : ℕ} {p : ℝ[X]} (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_tr : 0 < (Polynomial.aeval A p).trace) :
    ((1 : V → ℝ) ⬝ᵥ (Polynomial.aeval A p *ᵥ 1)) / (Polynomial.aeval A p).trace ≤
      (G.graphPower k)ᶜ.lovaszTheta := by
  rw [← sum_trace_inv_smul_eq_dotProduct_div]
  exact SimpleGraph.sum_le_lovaszTheta
    (trace_inv_smul_mem_lovaszThetaSet hA hp_deg hp_psd hp_tr)

/-- Under the hypotheses of `dotProduct_ones_div_trace_le_lovaszTheta_compl_graphPower`, if
`Polynomial.aeval A p` is also entrywise nonnegative, then
`((1 : V → ℝ) ⬝ᵥ (Polynomial.aeval A p *ᵥ 1)) / (Polynomial.aeval A p).trace ≤`
`(G.graphPower k)ᶜ.schrijverTheta`. -/
theorem dotProduct_ones_div_trace_le_schrijverTheta_compl_graphPower {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G)
    {k : ℕ} {p : ℝ[X]} (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_tr : 0 < (Polynomial.aeval A p).trace)
    (hp_nn : ∀ u v, 0 ≤ (Polynomial.aeval A p) u v) :
    ((1 : V → ℝ) ⬝ᵥ (Polynomial.aeval A p *ᵥ 1)) / (Polynomial.aeval A p).trace ≤
      (G.graphPower k)ᶜ.schrijverTheta := by
  rw [← sum_trace_inv_smul_eq_dotProduct_div]
  have hmem :
      (Polynomial.aeval A p).trace⁻¹ • Polynomial.aeval A p ∈ (G.graphPower k)ᶜ.schrijverThetaSet :=
    ⟨trace_inv_smul_mem_lovaszThetaSet hA hp_deg hp_psd hp_tr, fun u v ↦
      mul_nonneg (inv_nonneg.mpr hp_tr.le) (hp_nn u v)⟩
  exact SimpleGraph.sum_le_schrijverTheta hmem

/-! ### 5. Constant row-sum polynomial bounds -/

/-- Constant row-sum upper bound on `G.distIndepNum k`: if `A ∈ symmAdjSupportMatrixSet G` has
constant row sum `d` and `p : ℝ[X]` has degree at most `k` with `Polynomial.aeval A p` positive
semidefinite and `0 < p.eval d`, then `(G.distIndepNum k : ℝ)` is at most
`((Fintype.card V : ℝ) / p.eval d)` times
`Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (Polynomial.aeval A p) u u)`. -/
theorem distIndepNum_le_of_rowSum_aeval {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G) {d : ℝ}
    (hA_row : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_d : 0 < p.eval d) :
    (G.distIndepNum k : ℝ) ≤
      ((Fintype.card V : ℝ) / p.eval d) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ (Polynomial.aeval A p) u u) := by
  have hbound := distIndepNum_le_of_mem_symmAdjSupportMatrixSet hA (fun _ ↦ one_ne_zero) hA_row
    hp_deg hp_psd hp_d
  simpa [dotProduct] using hbound

/-- Constant row-sum lower bound on `(G.graphPower k)ᶜ.lovaszTheta`: if
`A ∈ symmAdjSupportMatrixSet G` has constant row sum `d` and `p : ℝ[X]` has degree at most `k`
with `Polynomial.aeval A p` positive semidefinite and `0 < p.eval d`, then
`((Fintype.card V : ℝ) * p.eval d) / (Polynomial.aeval A p).trace ≤ (G.graphPower k)ᶜ.lovaszTheta`.
-/
theorem card_mul_eval_div_trace_le_lovaszTheta_compl_graphPower {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ symmAdjSupportMatrixSet G) {d : ℝ}
    (hA_row : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_d : 0 < p.eval d) :
    ((Fintype.card V : ℝ) * p.eval d) / (Polynomial.aeval A p).trace ≤
      (G.graphPower k)ᶜ.lovaszTheta := by
  let M : Matrix V V ℝ := Polynomial.aeval A p
  have hquad_eq : (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1) = (Fintype.card V : ℝ) * p.eval d := by
    rw [aeval_mulVec_eq_eval_smul hA_row p, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, mul_comm]
  have hquad_pos : 0 < (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1) := by
    rw [hquad_eq]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hp_d
  have htr_nonneg : 0 ≤ M.trace := Finset.sum_nonneg fun _ _ ↦ hp_psd.diag_nonneg
  have htr_pos : 0 < M.trace := by
    refine lt_of_le_of_ne htr_nonneg fun htr0 ↦ ?_
    have hdiag0 : ∀ u : V, M u u = 0 := fun u ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hp_psd.diag_nonneg).mp
        htr0.symm u (Finset.mem_univ u)
    have hM0 : ∀ u v : V, M u v = 0 := fun u _ ↦
      hp_psd.eq_zero_of_apply_self_eq_zero_left (hdiag0 u)
    have hquad0 : (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1) = 0 := by
      simp [dotProduct, Matrix.mulVec, hM0]
    linarith
  have hbound := dotProduct_ones_div_trace_le_lovaszTheta_compl_graphPower hA hp_deg hp_psd htr_pos
  rwa [hquad_eq] at hbound

/-- Combined constant row-sum bounds on `G.distIndepNum k` and `(G.graphPower k)ᶜ.lovaszTheta`. -/
theorem distIndepNum_le_and_card_mul_div_trace_le_of_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ symmAdjSupportMatrixSet G)
    {d : ℝ} (hA_row : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k) (hp_psd : (Polynomial.aeval A p).PosSemidef)
    (hp_d : 0 < p.eval d) :
    (G.distIndepNum k : ℝ) ≤
      ((Fintype.card V : ℝ) / p.eval d) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ (Polynomial.aeval A p) u u) ∧
    ((Fintype.card V : ℝ) * p.eval d) / (Polynomial.aeval A p).trace ≤
      (G.graphPower k)ᶜ.lovaszTheta :=
  ⟨distIndepNum_le_of_rowSum_aeval hA hA_row hp_deg hp_psd hp_d,
    card_mul_eval_div_trace_le_lovaszTheta_compl_graphPower hA hA_row hp_deg hp_psd hp_d⟩

/-! ### 6. Walk counts $w_m(G)$, $c_m(G)$, and the Schrijver $\vartheta'$ walk bound -/

/-- Total number of walks of length `m` in a finite simple graph `G`. -/
noncomputable def walkCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) : ℝ :=
  ∑ u : V, ∑ v : V, ((G.finsetWalkLength m u v).card : ℝ)

/-- Definitional unfolding of `walkCount`. -/
theorem walkCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    walkCount G m = ∑ u : V, ∑ v : V, ((G.finsetWalkLength m u v).card : ℝ) :=
  rfl

/-- Total number of closed walks of length `m` in a finite simple graph `G`. -/
noncomputable def closedWalkCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) : ℝ :=
  ∑ u : V, ((G.finsetWalkLength m u u).card : ℝ)

/-- Definitional unfolding of `closedWalkCount`. -/
theorem closedWalkCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    closedWalkCount G m = ∑ u : V, ((G.finsetWalkLength m u u).card : ℝ) :=
  rfl

/-- The total number of walks of length `m` in `G` equals
`(1 : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ 1)`. -/
theorem walkCount_eq_dotProduct_ones_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    walkCount G m = (1 : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ 1) := by
  rw [walkCount_def]
  have hentry : ∀ u v : V,
      ((G.finsetWalkLength m u v).card : ℝ) = (G.adjMatrix ℝ ^ m) u v := by
    intro u v
    rw [G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) m u v, SimpleGraph.card_set_walk_length_eq]
  simp_rw [hentry]
  simp [dotProduct, Matrix.mulVec]

/-- The total number of closed walks of length `m` in `G` equals `(G.adjMatrix ℝ ^ m).trace`. -/
theorem closedWalkCount_eq_trace_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    closedWalkCount G m = (G.adjMatrix ℝ ^ m).trace := by
  rw [closedWalkCount_def, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) m u u,
    SimpleGraph.card_set_walk_length_eq]

private def closedWalkTwoMul {V : Type*} {G : SimpleGraph V} (u v : V) (hadj : G.Adj u v) :
    (m : ℕ) → G.Walk u u
  | 0 => SimpleGraph.Walk.nil
  | m + 1 => SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm
      (closedWalkTwoMul u v hadj m))

private lemma closedWalkTwoMul_length {V : Type*} {G : SimpleGraph V} (u v : V) (hadj : G.Adj u v) :
    ∀ m : ℕ, (closedWalkTwoMul u v hadj m).length = 2 * m
  | 0 => rfl
  | m + 1 => by
    simp only [closedWalkTwoMul, SimpleGraph.Walk.length_cons,
      closedWalkTwoMul_length u v hadj m]
    omega

/-- For any graph `G` with at least one edge and any `1 ≤ k`, the ratio of even-length walk
counts satisfies
`walkCount G (2 * k) / closedWalkCount G (2 * k) ≤ (G.graphPower (2 * k))ᶜ.schrijverTheta`. -/
theorem walkCount_div_closedWalkCount_le_schrijverTheta {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hedge : ∃ u v : V, G.Adj u v) (k : ℕ)
    (hk : 1 ≤ k) :
    walkCount G (2 * k) / closedWalkCount G (2 * k) ≤
      (G.graphPower (2 * k))ᶜ.schrijverTheta := by
  have hA : G.adjMatrix ℝ ∈ symmAdjSupportMatrixSet G := by
    rw [mem_symmAdjSupportMatrixSet_iff_adj]
    refine ⟨G.isSymm_adjMatrix, fun u v _ hadj ↦ ?_⟩
    simp [SimpleGraph.adjMatrix_apply, hadj]
  let p : ℝ[X] := Polynomial.X ^ (2 * k)
  have hp_deg : p.natDegree ≤ 2 * k := Polynomial.natDegree_X_pow_le (2 * k)
  have haeval : Polynomial.aeval (G.adjMatrix ℝ) p = G.adjMatrix ℝ ^ (2 * k) := by
    simp [p]
  have hB_eq : G.adjMatrix ℝ ^ (2 * k) = (G.adjMatrix ℝ ^ k)ᴴ * (G.adjMatrix ℝ ^ k) := by
    have hconj : (G.adjMatrix ℝ ^ k)ᴴ = G.adjMatrix ℝ ^ k := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow,
        G.transpose_adjMatrix]
    rw [hconj, ← pow_add, two_mul]
  have hp_psd : (Polynomial.aeval (G.adjMatrix ℝ) p).PosSemidef := by
    rw [haeval, hB_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self (G.adjMatrix ℝ ^ k)
  have hp_nn : ∀ u v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) u v := by
    intro u v
    rw [haeval, G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) (2 * k) u v]
    exact Nat.cast_nonneg _
  have hp_tr : 0 < (Polynomial.aeval (G.adjMatrix ℝ) p).trace := by
    rw [haeval, ← closedWalkCount_eq_trace_adjMatrix_pow, closedWalkCount_def]
    obtain ⟨u₀, v₀, hadj⟩ := hedge
    cases k with
    | zero => omega
    | succ m =>
      have hw : closedWalkTwoMul u₀ v₀ hadj (m + 1) ∈
          G.finsetWalkLength (2 * (m + 1)) u₀ u₀ :=
        SimpleGraph.mem_finsetWalkLength_iff.mpr (closedWalkTwoMul_length u₀ v₀ hadj (m + 1))
      have hpos : (0 : ℝ) < ((G.finsetWalkLength (2 * (m + 1)) u₀ u₀).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hw⟩)
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum
          (fun u _ ↦ Nat.cast_nonneg ((G.finsetWalkLength (2 * (m + 1)) u u).card))
          (Finset.mem_univ u₀))
  have hbound := dotProduct_ones_div_trace_le_schrijverTheta_compl_graphPower
    hA hp_deg hp_psd hp_tr hp_nn
  rwa [haeval, ← walkCount_eq_dotProduct_ones_adjMatrix_pow,
    ← closedWalkCount_eq_trace_adjMatrix_pow] at hbound

/-! ### 7. Concrete non-vacuity witnesses on `SimpleGraph.pathGraph 4` -/

/-- Concrete non-vacuity and sharpness witnesses on `SimpleGraph.pathGraph 4`:
1. The singular block-diagonal matrix
   `M = Matrix.vecMulVec ![1, 1, 0, 0] ![1, 1, 0, 0] + Matrix.vecMulVec ![0, 0, 1, 1] ![0, 0, 1, 1]`
   paired with the all-ones vector `1 : Fin 4 → ℝ` belongs to
   `distMatrixVectorPairSet (SimpleGraph.pathGraph 4) 2`.
2. `(SimpleGraph.pathGraph 4).adjMatrix ℝ` belongs to
   `symmAdjSupportMatrixSet (SimpleGraph.pathGraph 4)`.
3. The $2$-independent endpoint pair `S = {0, 3}` achieves equality `4 ≤ 4` in the subset bound,
   and `(SimpleGraph.pathGraph 4).distIndepNum 2` achieves equality `2 ≤ 2` in the
   $2$-independence bound.
4. The partition `![{0, 3}, {1}, {2}]` is a $3$-part $2$-distance coloring of
   `SimpleGraph.pathGraph 4` satisfying the coloring sum-of-squares bound `6 ≤ 8`. -/
theorem pathGraph_four_witnesses :
    let P : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    let v₁ : Fin 4 → ℝ := ![1, 1, 0, 0]
    let v₂ : Fin 4 → ℝ := ![0, 0, 1, 1]
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.vecMulVec v₁ v₁ + Matrix.vecMulVec v₂ v₂
    let x : Fin 4 → ℝ := 1
    let S : Finset (Fin 4) := {0, 3}
    let part : Fin 3 → Finset (Fin 4) := ![{0, 3}, {1}, {2}]
    (M, x) ∈ distMatrixVectorPairSet P 2 ∧
      P.adjMatrix ℝ ∈ symmAdjSupportMatrixSet P ∧
      IsDistColoring P 2 3 part ∧
      ((S.card : ℝ) ^ 2 ≤ (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2 ∧
        ((S.card : ℝ) ^ 2 : ℝ) = 4 ∧
        (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2 = 4) ∧
      ((P.distIndepNum 2 : ℝ) ≤
        (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
          Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 4 ↦ M u u / (x u) ^ 2) ∧
        (P.distIndepNum 2 : ℝ) = 2 ∧
        (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
          Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 4 ↦ M u u / (x u) ^ 2) = 2) ∧
      ((∑ i : Fin 3, ((part i).card : ℝ) ^ 2) ≤
        (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u : Fin 4, M u u / (x u) ^ 2 ∧
        (∑ i : Fin 3, ((part i).card : ℝ) ^ 2) = 6 ∧
        (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u : Fin 4, M u u / (x u) ^ 2 = 8) := by
  intro P v₁ v₂ M x S part
  have hM_psd : M.PosSemidef := by
    have h1 : (Matrix.vecMulVec v₁ v₁).PosSemidef := by
      simpa only [Pi.star_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v₁
    have h2 : (Matrix.vecMulVec v₂ v₂).PosSemidef := by
      simpa only [Pi.star_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v₂
    exact h1.add h2
  have hMx_mul : M *ᵥ x = (2 : ℝ) • x := by
    ext u
    fin_cases u <;>
      simp [M, v₁, v₂, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hMx_mem : (M, x) ∈ distMatrixVectorPairSet P 2 := by
    refine ⟨hM_psd, ?_, ⟨(2 : ℝ)⁻¹ • x, ?_⟩, fun _ ↦ one_ne_zero⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;>
        simp [P, SimpleGraph.edist_pathGraph] at huv <;>
        simp [M, v₁, v₂]
    · rw [Matrix.mulVec_smul, hMx_mul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hadj_mem : P.adjMatrix ℝ ∈ symmAdjSupportMatrixSet P := by
    rw [mem_symmAdjSupportMatrixSet_iff_adj]
    refine ⟨P.isSymm_adjMatrix, fun u v _ hadj ↦ ?_⟩
    simp [SimpleGraph.adjMatrix_apply, hadj]
  have hS : P.IsDistIndepSet 2 (S : Set (Fin 4)) := by
    simpa [P, S] using SimpleGraph.isDistIndepSet_two_pathGraph_four_endpoints
  have hpart : IsDistColoring P 2 3 part := by
    refine ⟨fun u ↦ ?_, fun i ↦ ?_⟩
    · fin_cases u
      · exact ⟨0, by simp [part], fun j hj ↦ by fin_cases j <;> simp [part] at hj ⊢⟩
      · exact ⟨1, by simp [part], fun j hj ↦ by fin_cases j <;> simp [part] at hj ⊢⟩
      · exact ⟨2, by simp [part], fun j hj ↦ by fin_cases j <;> simp [part] at hj ⊢⟩
      · exact ⟨0, by simp [part], fun j hj ↦ by fin_cases j <;> simp [part] at hj ⊢⟩
    · fin_cases i
      · simpa [part, S] using hS
      · simp [part]
      · simp [part]
  have hdrazin : drazinInverse M *ᵥ x = (2 : ℝ)⁻¹ • x :=
    drazinInverse_mulVec_of_mulVec_eq_smul hM_psd.isHermitian.isGroupInvertible
      two_ne_zero hMx_mul
  have hquad : x ⬝ᵥ (drazinInverse M *ᵥ x) = 2 := by
    rw [hdrazin, dotProduct_smul, smul_eq_mul]
    have hxx : x ⬝ᵥ x = 4 := by simp [x, dotProduct]
    rw [hxx]
    norm_num
  have hdiag : ∀ u : Fin 4, M u u / (x u) ^ 2 = 1 := fun u ↦ by
    fin_cases u <;> simp [M, v₁, v₂, x]
  have hS_sum : (∑ u ∈ S, M u u / (x u) ^ 2) = 2 := by
    simp [hdiag, S]
  have hS_card : ((S.card : ℝ) ^ 2 : ℝ) = 4 := by
    simp [S]
    norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 4 ↦ M u u / (x u) ^ 2) = 1 := by
    simp_rw [hdiag]
    exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)
  have hdist2 : (P.distIndepNum 2 : ℝ) = 2 := by
    exact_mod_cast SimpleGraph.distIndepNum_pathGraph_four_two
  have hpart_sq : (∑ i : Fin 3, ((part i).card : ℝ) ^ 2) = 6 := by
    simp [part, Fin.sum_univ_three]
    norm_num
  have huniv_sum : (∑ u : Fin 4, M u u / (x u) ^ 2) = 4 := by
    simp [hdiag]
  refine ⟨hMx_mem, hadj_mem, hpart,
    ⟨sum_sq_card_le_of_mem_distMatrixVectorPairSet hMx_mem hS, hS_card,
      by rw [hquad, hS_sum]; norm_num⟩,
    ⟨distIndepNum_le_of_mem_distMatrixVectorPairSet hMx_mem, hdist2,
      by rw [hquad, hsup]; norm_num⟩,
    ⟨sum_sq_card_coloring_le_of_mem_distMatrixVectorPairSet hMx_mem hpart, hpart_sq,
      by rw [hquad, huniv_sum]; norm_num⟩⟩

end Papers.arxiv_2411_09450
