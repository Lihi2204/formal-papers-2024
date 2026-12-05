module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14364.Preliminaries
public import Papers.arxiv_2412_14364.RegularityLemma
public import Papers.arxiv_2412_14364.UniformSubsetExpansion

/-!
# Close-to-Bipartite Adjustment, Neighbor-Hitting Claims, and Partition Gluing

Formalization of the structural bipartition adjustment, uniform random coloring of the smaller
part, high-probability neighbor-hitting claims, and deterministic strong $d$-rigid partition gluing
from Section 4.1 (`dirac.tex`, lines 1087--1202) of Michael Krivelevich, Alan Lew, and Peleg
Michaeli, *Minimum degree conditions for graph rigidity* (`arXiv:2412.14364`), under standard Lean
axioms:

1. **Base case $d = 1$**: `admitsStrongRigidPartition_one_of_minDegree_ge` via $1$-connectivity.
2. **Greedy bipartition adjustment $(A, B) \leadsto (A', B')$**: proximity parameters
   `closeBetaPrime`, `closeBetaCirc`, `closeBetaZero`, `closeBetaOne`, and `closeBetaStar`, the
   low cross-degree vertex set `lowCrossDegSet`, greedy vertex-moving step
   `bipartition_move_vertex_left`, adjusted bipartition existence
   `exists_adjusted_bipartition_of_isBetaCloseBipartite`, and induced minimum-degree bound
   `minDegree_induce_ge_of_card_le`.
3. **Uniform coloring on $B'$ and Claims 4.6 & 4.7**: `uniformColMeasure` with exact
   subset-avoidance formula `uniformColMeasure_real_disjoint`, common-neighbor failure bound
   `claim_close_common_neighbor_prob`, and cross-neighbor failure bound
   `claim_close_cross_neighbor_prob`.
4. **Deterministic gluing**: `pairSubgraph_connected_of_close_events` and
   `isStrongRigidPartition_union_of_close_events`, assembling $V_i = A_i \cup B_i$ into a strong
   $d$-rigid partition of $G$.

## Main declarations

* `Papers.«arxiv-2412.14364».admitsStrongRigidPartition_one_of_minDegree_ge_sub_half`,
  `Papers.«arxiv-2412.14364».admitsStrongRigidPartition_one_of_minDegree_ge`.
* `Papers.«arxiv-2412.14364».closeBetaPrime`, `Papers.«arxiv-2412.14364».closeBetaCirc`,
  `Papers.«arxiv-2412.14364».closeBetaZero`, `Papers.«arxiv-2412.14364».closeBetaOne`,
  `Papers.«arxiv-2412.14364».closeBetaStar`, `Papers.«arxiv-2412.14364».lowCrossDegSet`.
* `Papers.«arxiv-2412.14364».bipartition_move_vertex_left`,
  `Papers.«arxiv-2412.14364».exists_adjusted_bipartition_of_isBetaCloseBipartite`,
  `Papers.«arxiv-2412.14364».minDegree_induce_ge_of_card_le`.
* `Papers.«arxiv-2412.14364».uniformColMeasure`,
  `Papers.«arxiv-2412.14364».uniformColMeasure_real_disjoint`,
  `Papers.«arxiv-2412.14364».claim_close_common_neighbor_prob`,
  `Papers.«arxiv-2412.14364».claim_close_cross_neighbor_prob`.
* `Papers.«arxiv-2412.14364».pairSubgraph_connected_of_close_events`,
  `Papers.«arxiv-2412.14364».isStrongRigidPartition_union_of_close_events`.

## Source correspondence

* Section 4.1 (`dirac.tex`, line 1088, base case $d = 1$ of `\label{prop:approx:close}`):
  `admitsStrongRigidPartition_one_of_minDegree_ge_sub_half`,
  `admitsStrongRigidPartition_one_of_minDegree_ge`.
* Section 4.1 (`dirac.tex`, lines 1090--1152): `closeBetaPrime`, `closeBetaCirc`, `closeBetaZero`,
  `closeBetaOne`, `closeBetaStar`, `lowCrossDegSet`, `bipartition_card_ge_of_induce_edges_le`,
  `bipartition_move_vertex_left`, `exists_cross_deg_ge_quarter_of_bipartition`,
  `exists_adjusted_bipartition_of_isBetaCloseBipartite`, `minDegree_induce_ge_of_card_le`.
* Section 4.1 (`dirac.tex`, lines 1155--1187, `\label{claim:close1}` and `\label{claim:close2}`):
  `uniformColMeasure`, `uniformColMeasure_real_disjoint`, `claim_close_common_neighbor_prob`,
  `claim_close_cross_neighbor_prob`.
* Section 4.1 (`dirac.tex`, lines 1189--1202): `pairSubgraph_connected_of_close_events`,
  `isStrongRigidPartition_union_of_close_events`.
-/

public section

open Finset MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2412_14364

/-! ### 1. Base case $d = 1$ -/

section BaseCaseOne

/-- Every $n$-vertex graph ($n \ge 2$) with minimum degree $\delta(G) \ge n / 2 - 1 / 2$ is
connected and hence admits a strong $1$-rigid partition. -/
theorem admitsStrongRigidPartition_one_of_minDegree_ge_sub_half {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hmin : (Fintype.card V : ℝ) / 2 - 1 / 2 ≤ (G.minDegree : ℝ)) :
    AdmitsStrongRigidPartition G 1 := by
  have hconn := isVertexConnected_of_minDegree_ge G rfl (d := 1) (by omega)
    (by push_cast; linarith)
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  have hconn_univ : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    have hpre : (G.induce ((∅ : Set V)ᶜ)).Preconnected :=
      (SimpleGraph.isVertexConnected_iff.mp hconn).2 (s := ∅) (by simp)
    rw [Set.compl_empty] at hpre
    rw [Finset.coe_univ, SimpleGraph.connected_iff]
    exact ⟨hpre, ⟨⟨huniv_ne.choose, Set.mem_univ _⟩⟩⟩
  refine ⟨fun _ ↦ Finset.univ, ⟨⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by simp⟩,
    fun _ ↦ huniv_ne⟩, fun _ _ ↦ ?_⟩
  exact (pairSubgraph_self_iso_induce G Finset.univ).connected_iff.mpr hconn_univ

/-- Base case $d = 1$ for close-to-bipartite graphs: every $n$-vertex graph ($n \ge 2$) with
$\delta(G) \ge n / 2$ admits a strong $1$-rigid partition. -/
theorem admitsStrongRigidPartition_one_of_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ)) :
    AdmitsStrongRigidPartition G 1 :=
  admitsStrongRigidPartition_one_of_minDegree_ge_sub_half G hcard (by linarith)

end BaseCaseOne

/-! ### 2. Bipartition adjustment $(A, B) \leadsto (A', B')$ -/

section BipartitionAdjustment

/-- Scaled proximity parameter $\beta' = 4\beta$. -/
def closeBetaPrime (β : ℝ) : ℝ :=
  4 * β

theorem closeBetaPrime_def (β : ℝ) : closeBetaPrime β = 4 * β := by rfl

/-- Initial low-degree proximity parameter $\beta^\circ = \sqrt{2\beta}$. -/
noncomputable def closeBetaCirc (β : ℝ) : ℝ :=
  Real.sqrt (2 * β)

theorem closeBetaCirc_def (β : ℝ) : closeBetaCirc β = Real.sqrt (2 * β) := by rfl

/-- Post-adjustment internal-edge parameter $\beta_0 = \beta + 2\beta^\circ$. -/
noncomputable def closeBetaZero (β : ℝ) : ℝ :=
  β + 2 * closeBetaCirc β

theorem closeBetaZero_def (β : ℝ) : closeBetaZero β = β + 2 * closeBetaCirc β := by rfl

/-- Post-adjustment part-size parameter $\beta_1 = \beta' + 2\beta^\circ$. -/
noncomputable def closeBetaOne (β : ℝ) : ℝ :=
  closeBetaPrime β + 2 * closeBetaCirc β

theorem closeBetaOne_def (β : ℝ) :
    closeBetaOne β = closeBetaPrime β + 2 * closeBetaCirc β := by rfl

/-- Post-adjustment low-degree threshold parameter $\beta^* = \sqrt{2\beta_0}$. -/
noncomputable def closeBetaStar (β : ℝ) : ℝ :=
  Real.sqrt (2 * closeBetaZero β)

theorem closeBetaStar_def (β : ℝ) : closeBetaStar β = Real.sqrt (2 * closeBetaZero β) := by rfl

/-- `closeBetaCirc β` is always nonnegative. -/
theorem closeBetaCirc_nonneg (β : ℝ) : 0 ≤ closeBetaCirc β :=
  Real.sqrt_nonneg _

/-- `β ≤ closeBetaZero β` for every real `β`. -/
theorem le_closeBetaZero (β : ℝ) : β ≤ closeBetaZero β := by
  rw [closeBetaZero_def]
  linarith [closeBetaCirc_nonneg β]

/-- `closeBetaPrime β ≤ closeBetaOne β` for every real `β`. -/
theorem closeBetaPrime_le_closeBetaOne (β : ℝ) : closeBetaPrime β ≤ closeBetaOne β := by
  rw [closeBetaOne_def]
  linarith [closeBetaCirc_nonneg β]

/-- `closeBetaStar β` is always nonnegative. -/
theorem closeBetaStar_nonneg (β : ℝ) : 0 ≤ closeBetaStar β :=
  Real.sqrt_nonneg _

/-- Concrete numerical bounds on `closeBetaStar β` and `closeBetaOne β` when
`0 ≤ β ≤ 1 / 10 ^ 8`. -/
theorem closeBetaStar_and_closeBetaOne_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 10 ^ 8) :
    closeBetaStar β ≤ 1 / 20 ∧ 2 * closeBetaStar β + closeBetaOne β ≤ 1 / 6 := by
  have hcirc : closeBetaCirc β ≤ 2 / 10 ^ 4 := by
    rw [closeBetaCirc_def, Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hzero0 : 0 ≤ closeBetaZero β := (hβ0.trans (le_closeBetaZero β))
  have hzero : closeBetaZero β ≤ 1 / 2000 := by
    rw [closeBetaZero_def]
    linarith
  have hstar : closeBetaStar β ≤ 1 / 20 := by
    rw [closeBetaStar_def, Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hone : closeBetaOne β ≤ 1 / 100 := by
    rw [closeBetaOne_def, closeBetaPrime_def]
    linarith
  exact ⟨hstar, by linarith⟩

/-- Subset of vertices in `X` having strictly fewer than `(1 / 2 - closeBetaStar β) * |V|`
neighbors in `Y` (representing $A^*$ when $(X, Y) = (A', B')$ and $B^*$ when $(X, Y) = (B', A')$).
-/
noncomputable def lowCrossDegSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (β : ℝ) : Finset V :=
  X.filter fun u ↦ (G.degreeIn Y u : ℝ) < (1 / 2 - closeBetaStar β) * (Fintype.card V : ℝ)

theorem lowCrossDegSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (β : ℝ) :
    lowCrossDegSet G X Y β =
      X.filter fun u ↦
        (G.degreeIn Y u : ℝ) < (1 / 2 - closeBetaStar β) * (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
theorem mem_lowCrossDegSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {β : ℝ} {u : V} :
    u ∈ lowCrossDegSet G X Y β ↔
      u ∈ X ∧ (G.degreeIn Y u : ℝ) < (1 / 2 - closeBetaStar β) * (Fintype.card V : ℝ) :=
  Finset.mem_filter

/-- `lowCrossDegSet G X Y β` is a subset of `X`. -/
theorem lowCrossDegSet_subset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (β : ℝ) : lowCrossDegSet G X Y β ⊆ X :=
  Finset.filter_subset _ _

private lemma card_part_ge_of_induce_edges_le_one_side {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {β : ℝ}
    (hbip : SimpleGraph.IsBipartition X Y) (hn : 1 ≤ Fintype.card V) (hβ : 0 < β)
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    (hedges : ((G.induce (Y : Set V)).edgeFinset.card : ℝ) ≤ β * (Fintype.card V : ℝ) ^ 2) :
    (1 / 2 - closeBetaPrime β) * (Fintype.card V : ℝ) ≤ (X.card : ℝ) := by
  by_contra! hlt
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_card : (X.card : ℝ) + (Y.card : ℝ) = (n : ℝ) := by
    exact_mod_cast hbip.card_add_card
  rw [closeBetaPrime_def] at hlt
  have hY_gt : (1 / 2 + 4 * β) * (n : ℝ) < (Y.card : ℝ) := by linarith
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := lt_trans (by positivity) hY_gt
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hY_pos)
  have hdegY : ∀ v ∈ Y, 4 * β * (n : ℝ) < (G.degreeIn Y v : ℝ) := fun v _ ↦ by
    have hsplit : (G.degreeIn X v : ℝ) + (G.degreeIn Y v : ℝ) = (G.degree v : ℝ) := by
      exact_mod_cast hbip.degreeIn_add_degreeIn v
    have hleX : (G.degreeIn X v : ℝ) ≤ (X.card : ℝ) := Nat.cast_le.mpr (G.degreeIn_le_card X v)
    have hmin_v : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) :=
      Nat.cast_le.mpr (G.minDegree_le_degree v)
    linarith
  have hsum_gt : (Y.card : ℝ) * (4 * β * (n : ℝ)) < ∑ v ∈ Y, (G.degreeIn Y v : ℝ) := by
    calc (Y.card : ℝ) * (4 * β * (n : ℝ))
        = ∑ _v ∈ Y, (4 * β * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ v ∈ Y, (G.degreeIn Y v : ℝ) := Finset.sum_lt_sum_of_nonempty hY_ne hdegY
  have hshake : ∑ v ∈ Y, (G.degreeIn Y v : ℝ) =
      2 * ((G.induce (Y : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce Y
  have hprod_gt : 2 * β * (n : ℝ) ^ 2 < (Y.card : ℝ) * (4 * β * (n : ℝ)) := by
    have h4βn : 0 < 4 * β * (n : ℝ) := by positivity
    calc 2 * β * (n : ℝ) ^ 2
        ≤ (2 * β + 16 * β ^ 2) * (n : ℝ) ^ 2 := by nlinarith
      _ = ((1 / 2 + 4 * β) * (n : ℝ)) * (4 * β * (n : ℝ)) := by ring
      _ < (Y.card : ℝ) * (4 * β * (n : ℝ)) := mul_lt_mul_of_pos_right hY_gt h4βn
  linarith

/-- Part-size lower bounds `(1 / 2 - 4 * β) * n ≤ |X|, |Y|` for any bipartition `(X, Y)` with at
most `β * n ^ 2` internal edges when `δ(G) ≥ n / 2`. -/
theorem bipartition_card_ge_of_induce_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {β : ℝ}
    (hbip : SimpleGraph.IsBipartition X Y) (hn : 1 ≤ Fintype.card V) (hβ : 0 < β)
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    (hedges : ((G.induce (X : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (Y : Set V)).edgeFinset.card : ℝ) ≤ β * (Fintype.card V : ℝ) ^ 2) :
    (1 / 2 - closeBetaPrime β) * (Fintype.card V : ℝ) ≤ (X.card : ℝ) ∧
      (1 / 2 - closeBetaPrime β) * (Fintype.card V : ℝ) ≤ (Y.card : ℝ) := by
  have hX0 : (0 : ℝ) ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ ((G.induce (Y : Set V)).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  exact ⟨card_part_ge_of_induce_edges_le_one_side hbip hn hβ hmin (by linarith),
    card_part_ge_of_induce_edges_le_one_side hbip.symm hn hβ hmin (by linarith)⟩

private lemma card_filter_lowCrossDeg_le_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {α : ℝ}
    (hbip : SimpleGraph.IsBipartition X Y) (hα : 0 ≤ α)
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    (hedges : ((G.induce (X : Set V)).edgeFinset.card : ℝ) ≤ α * (Fintype.card V : ℝ) ^ 2) :
    let γ := Real.sqrt (2 * α)
    ((X.filter fun u ↦ (G.degreeIn Y u : ℝ) < (1 / 2 - γ) * (Fintype.card V : ℝ)).card : ℝ) ≤
      γ * (Fintype.card V : ℝ) := by
  intro γ
  by_contra! hgt
  set n := Fintype.card V
  let S := X.filter fun u ↦ (G.degreeIn Y u : ℝ) < (1 / 2 - γ) * (n : ℝ)
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγn0 : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg n)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt hγn0 hgt
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  have hdegX : ∀ u ∈ S, γ * (n : ℝ) < (G.degreeIn X u : ℝ) := fun u hu ↦ by
    have huY := (Finset.mem_filter.mp hu).2
    have hsplit : (G.degreeIn X u : ℝ) + (G.degreeIn Y u : ℝ) = (G.degree u : ℝ) := by
      exact_mod_cast hbip.degreeIn_add_degreeIn u
    have hmin_u : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) :=
      Nat.cast_le.mpr (G.minDegree_le_degree u)
    linarith
  have hsum_gt : (S.card : ℝ) * (γ * (n : ℝ)) < ∑ u ∈ X, (G.degreeIn X u : ℝ) := by
    calc (S.card : ℝ) * (γ * (n : ℝ))
        = ∑ _u ∈ S, (γ * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ u ∈ S, (G.degreeIn X u : ℝ) := Finset.sum_lt_sum_of_nonempty hS_ne hdegX
      _ ≤ ∑ u ∈ X, (G.degreeIn X u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
  have hshake : ∑ u ∈ X, (G.degreeIn X u : ℝ) =
      2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce X
  have hsq : 2 * α * (n : ℝ) ^ 2 ≤ (S.card : ℝ) * (γ * (n : ℝ)) := by
    have hγ_sq : γ ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
    calc 2 * α * (n : ℝ) ^ 2
        = (γ * (n : ℝ)) * (γ * (n : ℝ)) := by rw [← hγ_sq]; ring
      _ ≤ (S.card : ℝ) * (γ * (n : ℝ)) := mul_le_mul_of_nonneg_right hgt.le hγn0
  linarith

/-- Upper bound `|A^*| ≤ β^* * n` on `lowCrossDegSet G X Y β` whenever `(X, Y)` is a bipartition
with at most `closeBetaZero β * n ^ 2` edges induced inside `X` and `δ(G) ≥ n / 2`. -/
theorem card_lowCrossDegSet_le_of_induce_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {β : ℝ}
    (hbip : SimpleGraph.IsBipartition X Y) (hβ : 0 ≤ β)
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    (hedges : ((G.induce (X : Set V)).edgeFinset.card : ℝ) ≤
      closeBetaZero β * (Fintype.card V : ℝ) ^ 2) :
    ((lowCrossDegSet G X Y β).card : ℝ) ≤ closeBetaStar β * (Fintype.card V : ℝ) :=
  card_filter_lowCrossDeg_le_sqrt hbip (hβ.trans (le_closeBetaZero β)) hmin hedges

/-- Moving a vertex `u ∈ A` across a bipartition `(A, B)` to `(A.erase u, insert u B)` preserves
`SimpleGraph.IsBipartition` and shifts the total internal edge count by
`G.degreeIn B u - G.degreeIn A u`. -/
theorem bipartition_move_vertex_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : SimpleGraph.IsBipartition A B) {u : V} (hu : u ∈ A) :
    SimpleGraph.IsBipartition (A.erase u) (insert u B) ∧
      ((G.induce ((A.erase u : Finset V) : Set V)).edgeFinset.card +
        (G.induce ((insert u B : Finset V) : Set V)).edgeFinset.card) + G.degreeIn A u =
      ((G.induce (A : Set V)).edgeFinset.card +
        (G.induce (B : Set V)).edgeFinset.card) + G.degreeIn B u := by
  have huB : u ∉ B := Finset.disjoint_left.mp hbip.1 hu
  have hbip' : SimpleGraph.IsBipartition (A.erase u) (insert u B) := by
    refine ⟨Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_, ?_⟩
    · rw [Finset.mem_erase] at hwA; rw [Finset.mem_insert] at hwB
      exact hwB.elim (fun h ↦ hwA.1 h) (Finset.disjoint_left.mp hbip.1 hwA.2)
    · ext w
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hwu : w = u
      · exact Or.inr (Or.inl hwu)
      · exact (hbip.mem_or_mem w).elim (fun hx ↦ Or.inl ⟨hwu, hx⟩) (fun hy ↦ Or.inr (Or.inr hy))
  have hcut_orig : G.cutEdgeCount A B = G.degreeIn B u + G.cutEdgeCount (A.erase u) B := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, G.cutEdgeCount_eq_sum_degreeIn_left,
      ← Finset.add_sum_erase A (G.degreeIn B) hu]
  have hcut_new : G.cutEdgeCount (A.erase u) (insert u B) =
      G.cutEdgeCount (A.erase u) B + G.degreeIn A u := by
    have hins : insert u B = B ∪ {u} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
    rw [hins, G.cutEdgeCount_union_right (A.erase u) (Finset.disjoint_singleton_right.mpr huB),
      G.cutEdgeCount_eq_sum_degreeIn_right (A.erase u) {u}, Finset.sum_singleton,
      G.degreeIn_erase_self A u]
  have htot1 := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
  have htot2 := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip'
  exact ⟨hbip', by omega⟩

/-- Iterative greedy vertex-moving adjustment: starting from any bipartition `(A, B)` of a graph
with `δ(G) ≥ n / 2`, repeatedly moving vertices with cross-degree `< n / 4` to the opposite part
strictly decreases internal edges at each step and terminates at a bipartition `(A', B')` with
no more internal edges and cross-degree `≥ n / 4` for every vertex. -/
theorem exists_cross_deg_ge_quarter_of_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    {A B : Finset V} (hbip : SimpleGraph.IsBipartition A B) :
    ∃ A' B' : Finset V,
      SimpleGraph.IsBipartition A' B' ∧
      (G.induce (A' : Set V)).edgeFinset.card + (G.induce (B' : Set V)).edgeFinset.card ≤
        (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card ∧
      (∀ u ∈ A', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn B' u : ℝ)) ∧
      (∀ v ∈ B', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn A' v : ℝ)) := by
  have hzero_side : ∀ {S T : Finset V}, SimpleGraph.IsBipartition S T →
      (G.induce (S : Set V)).edgeFinset.card = 0 →
      ∀ u ∈ S, (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn T u : ℝ) := by
    intro S T hST he0 u hu
    have hsum := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
    have h0 : G.degreeIn S u = 0 := Finset.sum_eq_zero_iff.mp (by omega) u hu
    have hsplit : (G.degreeIn S u : ℝ) + (G.degreeIn T u : ℝ) = (G.degree u : ℝ) := by
      exact_mod_cast hST.degreeIn_add_degreeIn u
    have hmin_u : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree u)
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    rw [h0, Nat.cast_zero, zero_add] at hsplit
    linarith
  have hstep_lt : ∀ {S T : Finset V} (hST : SimpleGraph.IsBipartition S T) {u : V} (hu : u ∈ S),
      (G.degreeIn T u : ℝ) < (Fintype.card V : ℝ) / 4 →
      SimpleGraph.IsBipartition (S.erase u) (insert u T) ∧
        (G.induce ((S.erase u : Finset V) : Set V)).edgeFinset.card +
          (G.induce ((insert u T : Finset V) : Set V)).edgeFinset.card <
        (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card := by
    intro S T hST u hu hu_lt
    obtain ⟨hbip', heq⟩ := bipartition_move_vertex_left G hST hu
    have hsplit : (G.degreeIn S u : ℝ) + (G.degreeIn T u : ℝ) = (G.degree u : ℝ) := by
      exact_mod_cast hST.degreeIn_add_degreeIn u
    have hmin_u : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree u)
    have hdeg_lt : G.degreeIn T u < G.degreeIn S u :=
      Nat.cast_lt.mp (by linarith : (G.degreeIn T u : ℝ) < (G.degreeIn S u : ℝ))
    exact ⟨hbip', by omega⟩
  suffices ∀ (k : ℕ) (X Y : Finset V),
      SimpleGraph.IsBipartition X Y →
      (G.induce (X : Set V)).edgeFinset.card + (G.induce (Y : Set V)).edgeFinset.card ≤ k →
      ∃ A' B' : Finset V,
        SimpleGraph.IsBipartition A' B' ∧
        (G.induce (A' : Set V)).edgeFinset.card + (G.induce (B' : Set V)).edgeFinset.card ≤
          (G.induce (X : Set V)).edgeFinset.card + (G.induce (Y : Set V)).edgeFinset.card ∧
        (∀ u ∈ A', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn B' u : ℝ)) ∧
        (∀ v ∈ B', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn A' v : ℝ)) from
    this _ A B hbip le_rfl
  intro k
  induction k with
  | zero =>
    intro X Y hXY hk0
    exact ⟨X, Y, hXY, le_rfl, hzero_side hXY (by omega), hzero_side hXY.symm (by omega)⟩
  | succ k ih =>
    intro X Y hXY hk
    by_cases hA_all : ∀ u ∈ X, (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn Y u : ℝ)
    · by_cases hB_all : ∀ v ∈ Y, (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn X v : ℝ)
      · exact ⟨X, Y, hXY, le_rfl, hA_all, hB_all⟩
      · push Not at hB_all
        obtain ⟨v, hvY, hv_lt⟩ := hB_all
        obtain ⟨hbip', hstrict⟩ := hstep_lt hXY.symm hvY hv_lt
        obtain ⟨A', B', hbipA', hleA', h1, h2⟩ := ih (insert v X) (Y.erase v) hbip'.symm (by omega)
        exact ⟨A', B', hbipA', hleA'.trans (by omega), h1, h2⟩
    · push Not at hA_all
      obtain ⟨u, huX, hu_lt⟩ := hA_all
      obtain ⟨hbip', hstrict⟩ := hstep_lt hXY huX hu_lt
      obtain ⟨A', B', hbipA', hleA', h1, h2⟩ := ih (X.erase u) (insert u Y) hbip' (by omega)
      exact ⟨A', B', hbipA', hleA'.trans hstrict.le, h1, h2⟩

/-- Adjusted bipartition theorem for `β`-close-to-bipartite graphs with `δ(G) ≥ n / 2`: produces a
bipartition `(A', B')` with `|B'| ≤ |A'|`, part sizes at least `(1 / 2 - β₁) n`, internal edges at
most `β₀ n ^ 2`, cross-degrees at least `n / 4` everywhere, and low-cross-degree sets $A^*$ and
$B^*$ of size at most `β^* n`. -/
theorem exists_adjusted_bipartition_of_isBetaCloseBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ}
    (hmin : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    (hclose : IsBetaCloseBipartite G β) :
    ∃ A' B' : Finset V,
      SimpleGraph.IsBipartition A' B' ∧
      B'.card ≤ A'.card ∧
      ((1 / 2 - closeBetaOne β) * (Fintype.card V : ℝ) ≤ (A'.card : ℝ) ∧
        (1 / 2 - closeBetaOne β) * (Fintype.card V : ℝ) ≤ (B'.card : ℝ)) ∧
      ((G.induce (A' : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (B' : Set V)).edgeFinset.card : ℝ) ≤
        closeBetaZero β * (Fintype.card V : ℝ) ^ 2 ∧
      ((∀ u ∈ A', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn B' u : ℝ)) ∧
        (∀ v ∈ B', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn A' v : ℝ))) ∧
      (((lowCrossDegSet G A' B' β).card : ℝ) ≤ closeBetaStar β * (Fintype.card V : ℝ) ∧
        ((lowCrossDegSet G B' A' β).card : ℝ) ≤ closeBetaStar β * (Fintype.card V : ℝ)) := by
  have hprod_pos : 0 < β * (Fintype.card V : ℝ) ^ 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (isBetaCloseBipartite_iff.mp hclose)
  have hn_pos_nat : 1 ≤ Fintype.card V := by
    by_contra! h0
    have hcard0 : Fintype.card V = 0 := by omega
    simp [hcard0] at hprod_pos
  have hβ : 0 < β := by nlinarith [sq_nonneg (Fintype.card V : ℝ)]
  obtain ⟨A₀, B₀, hbip₀, hedges₀⟩ := exists_bipartition_of_isBetaCloseBipartite hclose
  obtain ⟨A₁, B₁, hbip₁, hle₁, hdegA₁, hdegB₁⟩ :=
    exists_cross_deg_ge_quarter_of_bipartition G hmin hbip₀
  let A' : Finset V := if B₁.card ≤ A₁.card then A₁ else B₁
  let B' : Finset V := if B₁.card ≤ A₁.card then B₁ else A₁
  have hbip' : SimpleGraph.IsBipartition A' B' := by
    dsimp only [A', B']; split_ifs; exacts [hbip₁, hbip₁.symm]
  have hcard_le : B'.card ≤ A'.card := by
    dsimp only [A', B']; split_ifs with h; exacts [h, le_of_not_ge h]
  have hedges_β : ((G.induce (A' : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (B' : Set V)).edgeFinset.card : ℝ) ≤ β * (Fintype.card V : ℝ) ^ 2 := by
    have hle_r : ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (B₁ : Set V)).edgeFinset.card : ℝ) ≤
        ((G.induce (A₀ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (B₀ : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast hle₁
    by_cases h : B₁.card ≤ A₁.card
    · have hA : A' = A₁ := ite_eq_left h
      have hB : B' = B₁ := ite_eq_left h
      rw [hA, hB]; linarith
    · have hA : A' = B₁ := ite_eq_right h
      have hB : B' = A₁ := ite_eq_right h
      rw [hA, hB]; linarith
  have hedges_β₀ : ((G.induce (A' : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (B' : Set V)).edgeFinset.card : ℝ) ≤
      closeBetaZero β * (Fintype.card V : ℝ) ^ 2 :=
    hedges_β.trans (mul_le_mul_of_nonneg_right (le_closeBetaZero β) (sq_nonneg _))
  have ⟨hA'_p, hB'_p⟩ := bipartition_card_ge_of_induce_edges_le hbip' hn_pos_nat hβ hmin hedges_β
  have hsub_le : (1 / 2 - closeBetaOne β) * (Fintype.card V : ℝ) ≤
      (1 / 2 - closeBetaPrime β) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [closeBetaPrime_le_closeBetaOne β]) (Nat.cast_nonneg _)
  have hcross' : (∀ u ∈ A', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn B' u : ℝ)) ∧
      (∀ v ∈ B', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn A' v : ℝ)) := by
    dsimp only [A', B']
    split_ifs; exacts [⟨hdegA₁, hdegB₁⟩, ⟨hdegB₁, hdegA₁⟩]
  have hX0 : (0 : ℝ) ≤ ((G.induce (A' : Set V)).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ ((G.induce (B' : Set V)).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  refine ⟨A', B', hbip', hcard_le, ⟨hsub_le.trans hA'_p, hsub_le.trans hB'_p⟩, hedges_β₀,
    hcross', card_lowCrossDegSet_le_of_induce_edges_le hbip' hβ.le hmin (by linarith),
    card_lowCrossDegSet_le_of_induce_edges_le hbip'.symm hβ.le hmin (by linarith)⟩

/-- Induced minimum-degree bound on the larger part: if `(A', B')` is a bipartition of `V` with
`|B'| ≤ |A'|` and `δ(G) ≥ (n + 2d) / 2 - 1`, then `δ(G[A']) ≥ d - 1`. -/
theorem minDegree_induce_ge_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A' B' : Finset V} {d : ℕ}
    (hbip : SimpleGraph.IsBipartition A' B') (hcard_le : B'.card ≤ A'.card)
    (hmin : ((Fintype.card V : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ)) :
    d - 1 ≤ (G.induce (A' : Set V)).minDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hmin0 : G.minDegree = 0 := by
      rw [SimpleGraph.minDegree, Finset.univ_eq_empty, Finset.image_empty, Finset.min_empty]; rfl
    rw [hcard0, hmin0] at hmin
    have hd1 : d ≤ 1 := by
      have hr : (d : ℝ) ≤ 1 := by push_cast at hmin; linarith
      exact_mod_cast hr
    omega
  · have htot := hbip.card_add_card
    have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hA'_pos : 1 ≤ A'.card := by omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA'_pos
    have _ : Nonempty ↥(A' : Set V) := ⟨⟨a₀, ha₀⟩⟩
    have hmin_nat : Fintype.card V + 2 * d ≤ 2 * G.minDegree + 2 := by
      exact_mod_cast (by linarith : (Fintype.card V : ℝ) + 2 * (d : ℝ) ≤ 2 * (G.minDegree : ℝ) + 2)
    refine (G.induce (A' : Set V)).le_minDegree_of_forall_le_degree (d - 1) fun v ↦ ?_
    rw [← G.degreeIn_eq_degree_induce v.2]
    have hsplit := hbip.degreeIn_add_degreeIn (G := G) v.1
    have hdeg_ge := G.minDegree_le_degree v.1
    have hdegB_le := G.degreeIn_le_card B' v.1
    omega

end BipartitionAdjustment

/-! ### 3. Uniform coloring on $B'$ and Claims 4.6 & 4.7 -/

section UniformColoringAndClaims

/-- Uniform probability mass function on `Fin d` (`d ≠ 0`), assigning mass `1 / d` to each color. -/
noncomputable def uniformColPMF (d : ℕ) [NeZero d] : PMF (Fin d) :=
  PMF.ofFintype (fun _ : Fin d ↦ ENNReal.ofReal (1 / (d : ℝ))) (by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne',
      ENNReal.ofReal_one])

/-- Product uniform probability measure on $d$-color assignments `W → Fin d`, coloring each vertex
of `W` independently and uniformly in `Fin d`. -/
noncomputable def uniformColMeasure (W : Type*) [Fintype W] (d : ℕ) [NeZero d] :
    Measure (W → Fin d) :=
  Measure.pi fun _ ↦ (uniformColPMF d).toMeasure

theorem uniformColMeasure_def (W : Type*) [Fintype W] (d : ℕ) [NeZero d] :
    uniformColMeasure W d = Measure.pi fun _ ↦ (uniformColPMF d).toMeasure := by rfl

/-- `uniformColMeasure W d` is a probability measure on `W → Fin d`. -/
instance instIsProbabilityMeasureUniformColMeasure (W : Type*) [Fintype W] (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (uniformColMeasure W d) := by
  have _ : ∀ _ : W, IsProbabilityMeasure ((uniformColPMF d).toMeasure) :=
    fun _ ↦ PMF.toMeasure.isProbabilityMeasure _
  dsimp only [uniformColMeasure]
  infer_instance

/-- Coordinate projections `ω ↦ ω w` are mutually independent across `w : W` under
`uniformColMeasure W d`. -/
theorem iIndepFun_uniformColMeasure (W : Type*) [Fintype W] (d : ℕ) [NeZero d] :
    ProbabilityTheory.iIndepFun (fun (w : W) (ω : W → Fin d) ↦ ω w) (uniformColMeasure W d) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Exact marginal color probability `ℙ(w ∈ B_j) = 1 / d` under `uniformColMeasure W d`. -/
theorem uniformColMeasure_real_mem {W : Type*} [Fintype W] (d : ℕ) [NeZero d] (w : W)
    (j : Fin d) :
    (uniformColMeasure W d).real {ω | w ∈ coloringOfAssign ω j} = 1 / (d : ℝ) := by
  have hset : {ω : W → Fin d | w ∈ coloringOfAssign ω j} =
      (fun ω : W → Fin d ↦ ω w) ⁻¹' ({j} : Set (Fin d)) := by
    ext ω; simp
  have _ : ∀ _ : W, IsProbabilityMeasure ((uniformColPMF d).toMeasure) :=
    fun _ ↦ PMF.toMeasure.isProbabilityMeasure _
  have hpres : MeasurePreserving (fun ω : W → Fin d ↦ ω w)
      (uniformColMeasure W d) ((uniformColPMF d).toMeasure) :=
    MeasureTheory.measurePreserving_eval (fun _ : W ↦ (uniformColPMF d).toMeasure) w
  rw [hset, MeasureTheory.measureReal_def,
    hpres.measure_preimage (measurableSet_singleton j).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j),
    uniformColPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Exact subset-avoidance formula under `uniformColMeasure W d`: for any `S : Finset W` and color
`j : Fin d`, `ℙ(S ∩ B_j = ∅) = (1 - 1 / d) ^ |S|`. -/
theorem uniformColMeasure_real_disjoint {W : Type*} [Fintype W] (d : ℕ) [NeZero d]
    (j : Fin d) (S : Finset W) :
    (uniformColMeasure W d).real {ω | Disjoint S (coloringOfAssign ω j)} =
      (1 - 1 / (d : ℝ)) ^ S.card := by
  classical
  let A : W → Set (W → Fin d) := fun w ↦ {ω : W → Fin d | w ∈ coloringOfAssign ω j}ᶜ
  have hmeas_mem : ∀ w : W, MeasurableSet {ω : W → Fin d | w ∈ coloringOfAssign ω j} := fun w ↦ by
    have heq : {ω : W → Fin d | w ∈ coloringOfAssign ω j} =
        (fun ω : W → Fin d ↦ ω w) ⁻¹' ({j} : Set (Fin d)) := by ext ω; simp
    rw [heq]; exact (measurableSet_singleton j).preimage (measurable_pi_apply w)
  have hmeas_bi :
      uniformColMeasure W d (⋂ w ∈ S, A w) = ∏ w ∈ S, uniformColMeasure W d (A w) := by
    have hA_pre : ∀ w : W, A w = (fun ω : W → Fin d ↦ ω w) ⁻¹' ({j}ᶜ : Set (Fin d)) :=
      fun w ↦ by ext ω; simp [A]
    simp_rw [hA_pre]
    exact (iIndepFun_uniformColMeasure W d).measure_inter_preimage_eq_mul S
      fun _ _ ↦ (measurableSet_singleton j).compl
  have hset : {ω : W → Fin d | Disjoint S (coloringOfAssign ω j)} = ⋂ w ∈ S, A w := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.disjoint_left, A, Set.mem_compl_iff,
      mem_coloringOfAssign_iff]
  rw [hset, MeasureTheory.measureReal_def, hmeas_bi, ENNReal.toReal_prod]
  have hval : ∀ w ∈ S, ((uniformColMeasure W d) (A w)).toReal = 1 - 1 / (d : ℝ) := fun w _ ↦ by
    change (uniformColMeasure W d).real (A w) = _
    rw [MeasureTheory.measureReal_compl (hmeas_mem w), MeasureTheory.probReal_univ,
      uniformColMeasure_real_mem d w j]
  rw [Finset.prod_congr rfl hval, Finset.prod_const]

private lemma one_sub_div_pow_le_exp {m : ℝ} (hm : 1 ≤ m) {k : ℕ} {r : ℝ} (hr : r ≤ (k : ℝ)) :
    (1 - 1 / m) ^ k ≤ Real.exp (-r / m) := by
  have hm_pos : 0 < m := by positivity
  have hbase_nonneg : 0 ≤ 1 - 1 / m := by
    have : 1 / m ≤ 1 := div_le_one_of_le₀ hm hm_pos.le
    linarith
  have hbase_le : 1 - 1 / m ≤ Real.exp (-(1 / m)) := by
    linarith [Real.add_one_le_exp (-(1 / m))]
  calc (1 - 1 / m) ^ k
      ≤ (Real.exp (-(1 / m))) ^ k := pow_le_pow_left₀ hbase_nonneg hbase_le k
    _ = Real.exp ((k : ℝ) * (-(1 / m))) := (Real.exp_nat_mul (-(1 / m)) k).symm
    _ ≤ Real.exp (-r / m) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : r / m ≤ (k : ℝ) / m := div_le_div_of_nonneg_right hr hm_pos.le
        have h1 : (k : ℝ) * (-(1 / m)) = -((k : ℝ) / m) := by ring
        have h2 : -r / m = -(r / m) := by ring
        linarith

private lemma prod_real_preimage_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (s : Set α) :
    (μ.prod ν).real (Prod.fst ⁻¹' s) = μ.real s := by
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext ⟨_, _⟩; simp
  rw [hpre, MeasureTheory.measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  rfl

private lemma prod_real_preimage_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : Set β) :
    (μ.prod ν).real (Prod.snd ⁻¹' t) = ν.real t := by
  have hpre : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by ext ⟨_, _⟩; simp
  rw [hpre, MeasureTheory.measureReal_def, Measure.prod_prod, measure_univ, one_mul]
  rfl

private lemma card_subtype_filter_eq {V : Type*} (X : Finset V) (P : V → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun x : ↥X ↦ P x.1).card = (X.filter P).card := by
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
  rcases Finset.mem_filter.mp hy with ⟨hyX, hPy⟩
  exact ⟨⟨y, hyX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPy⟩, rfl⟩

private lemma measureReal_biUnion₂_le {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I₁ : Finset ι₁) (I₂ : Finset ι₂) (E : ι₁ → ι₂ → Set Ω) {c : ℝ}
    (hc : ∀ x ∈ I₁, ∀ y ∈ I₂, μ.real (E x y) ≤ c) :
    μ.real (⋃ x ∈ I₁, ⋃ y ∈ I₂, E x y) ≤ (I₁.card : ℝ) * (I₂.card : ℝ) * c := by
  calc μ.real (⋃ x ∈ I₁, ⋃ y ∈ I₂, E x y)
      ≤ ∑ x ∈ I₁, μ.real (⋃ y ∈ I₂, E x y) := MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ I₁, ∑ _y ∈ I₂, c := Finset.sum_le_sum fun x hx ↦
          (MeasureTheory.measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun y hy ↦ hc x hx y hy)
    _ = (I₁.card : ℝ) * (I₂.card : ℝ) * c := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Claim 4.6 (`\label{claim:close1}`):** under the product coloring `μ_A × uniformColMeasure` of
`(A', B')`, the probability that some color `i` and pair `b₁, b₂ ∈ B' \ B*` fail to have a common
neighbor in `A_i` is at most `d * n ^ 2 * exp(-n / (8d))`. -/
theorem claim_close_common_neighbor_prob {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A' B' : Finset V}
    (hbip : SimpleGraph.IsBipartition A' B') {β : ℝ}
    (hB'_card : (1 / 2 - closeBetaOne β) * (Fintype.card V : ℝ) ≤ (B'.card : ℝ))
    (hβ_sum : 2 * closeBetaStar β + closeBetaOne β ≤ 1 / 6)
    {d : ℕ} [NeZero d] (hdn : 12 * (d : ℝ) ≤ (Fintype.card V : ℝ))
    {μ_A : Measure (↥A' → Fin d)} [IsProbabilityMeasure μ_A]
    {V'_A : Finset ↥A'} (hV'_A : A'.card - (d - 1) ≤ V'_A.card)
    (hμ_A : ∀ (i : Fin d) (S : Finset ↥A'), S ⊆ V'_A →
      μ_A.real {ω | Disjoint S (coloringOfAssign ω i)} ≤ (1 - 1 / (2 * (d : ℝ))) ^ S.card) :
    (μ_A.prod (uniformColMeasure ↥B' d)).real
      {p : (↥A' → Fin d) × (↥B' → Fin d) |
        ¬ ∀ (i : Fin d), ∀ b₁ ∈ B' \ lowCrossDegSet G B' A' β,
          ∀ b₂ ∈ B' \ lowCrossDegSet G B' A' β,
            ∃ a ∈ (coloringOfAssign p.1 i).map ⟨Subtype.val, Subtype.val_injective⟩,
              G.Adj b₁ a ∧ G.Adj b₂ a} ≤
      (d : ℝ) * (Fintype.card V : ℝ) ^ 2 *
        Real.exp (-(Fintype.card V : ℝ) / (8 * (d : ℝ))) := by
  set n := Fintype.card V
  set Bstar := lowCrossDegSet G B' A' β
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  let badPair : Fin d → V → V → Set (↥A' → Fin d) := fun i b₁ b₂ ↦
    {ω_A | ¬ ∃ a ∈ (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩,
      G.Adj b₁ a ∧ G.Adj b₂ a}
  let badAll : Set (↥A' → Fin d) :=
    {ω_A | ¬ ∀ (i : Fin d), ∀ b₁ ∈ B' \ Bstar, ∀ b₂ ∈ B' \ Bstar,
      ∃ a ∈ (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩,
        G.Adj b₁ a ∧ G.Adj b₂ a}
  change (μ_A.prod (uniformColMeasure ↥B' d)).real (Prod.fst ⁻¹' badAll) ≤ _
  rw [prod_real_preimage_fst μ_A (uniformColMeasure ↥B' d) badAll]
  have hbadAll_eq : badAll =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), ⋃ b₁ ∈ B' \ Bstar, ⋃ b₂ ∈ B' \ Bstar,
        badPair i b₁ b₂ := by
    ext ω_A
    simp only [badAll, badPair, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and]
    push Not; rfl
  have hper_pair : ∀ (i : Fin d), ∀ b₁ ∈ B' \ Bstar, ∀ b₂ ∈ B' \ Bstar,
      μ_A.real (badPair i b₁ b₂) ≤ Real.exp (-(n : ℝ) / (8 * (d : ℝ))) := by
    intro i b₁ hb₁ b₂ hb₂
    rcases Finset.mem_sdiff.mp hb₁ with ⟨hb₁B, hb₁_not⟩
    rcases Finset.mem_sdiff.mp hb₂ with ⟨hb₂B, hb₂_not⟩
    have hdeg1 : (1 / 2 - closeBetaStar β) * (n : ℝ) ≤ (G.degreeIn A' b₁ : ℝ) :=
      not_lt.mp fun hlt ↦ hb₁_not (mem_lowCrossDegSet_iff.mpr ⟨hb₁B, hlt⟩)
    have hdeg2 : (1 / 2 - closeBetaStar β) * (n : ℝ) ≤ (G.degreeIn A' b₂ : ℝ) :=
      not_lt.mp fun hlt ↦ hb₂_not (mem_lowCrossDegSet_iff.mpr ⟨hb₂B, hlt⟩)
    let N₁ := G.neighborFinsetIn A' b₁
    let N₂ := G.neighborFinsetIn A' b₂
    have htot : (A'.card : ℝ) + (B'.card : ℝ) = (n : ℝ) := by exact_mod_cast hbip.card_add_card
    have hunion_le : ((N₁ ∪ N₂).card : ℝ) ≤ (A'.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card
        (Finset.union_subset (G.neighborFinsetIn_subset A' b₁) (G.neighborFinsetIn_subset A' b₂)))
    have hinter_add : ((N₁ ∩ N₂).card : ℝ) + ((N₁ ∪ N₂).card : ℝ) =
        (G.degreeIn A' b₁ : ℝ) + (G.degreeIn A' b₂ : ℝ) := by
      exact_mod_cast Finset.card_inter_add_card_union N₁ N₂
    have hinter_ge : (n : ℝ) / 3 ≤ ((N₁ ∩ N₂).card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    let S₀ : Finset ↥A' := Finset.univ.filter fun a : ↥A' ↦ G.Adj b₁ a.1 ∧ G.Adj b₂ a.1
    have hS₀_card : S₀.card = (N₁ ∩ N₂).card := by
      rw [show S₀.card = _ from card_subtype_filter_eq A' (fun x ↦ G.Adj b₁ x ∧ G.Adj b₂ x)]
      congr 1; ext x
      simp only [N₁, N₂, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinsetIn]
      tauto
    let S : Finset ↥A' := S₀ ∩ V'_A
    have hS_card_nat : S₀.card ≤ S.card + (d - 1) := by
      have h1 := Finset.card_inter_add_card_union S₀ V'_A
      have h2 : (S₀ ∪ V'_A).card ≤ A'.card :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_coe A')
      dsimp only [S]; omega
    have hS_ge : (n : ℝ) / 4 ≤ (S.card : ℝ) := by
      have hcast : (S₀.card : ℝ) ≤ (S.card : ℝ) + ((d : ℝ) - 1) := by
        have := (Nat.cast_le (α := ℝ)).mpr hS_card_nat
        rwa [Nat.cast_add, Nat.cast_sub hd1, Nat.cast_one] at this
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      rw [← hS₀_card] at hinter_ge; linarith
    have hsub_ev : badPair i b₁ b₂ ⊆ {ω_A | Disjoint S (coloringOfAssign ω_A i)} :=
      fun _ hω ↦ Set.mem_ofPred_eq.mpr <| Finset.disjoint_left.mpr fun a haS haC ↦
        hω ⟨a.1, Finset.mem_map.mpr ⟨a, haC, rfl⟩,
          (Finset.mem_filter.mp (Finset.mem_inter.mp haS).1).2⟩
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    refine (MeasureTheory.measureReal_mono hsub_ev).trans ((hμ_A i S inter_subset_right).trans ?_)
    have hexp := one_sub_div_pow_le_exp (m := 2 * (d : ℝ)) (by linarith) hS_ge
    rwa [show -((n : ℝ) / 4) / (2 * (d : ℝ)) = -(n : ℝ) / (8 * (d : ℝ)) by ring] at hexp
  rw [hbadAll_eq]
  let c := Real.exp (-(n : ℝ) / (8 * (d : ℝ)))
  calc μ_A.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), ⋃ b₁ ∈ B' \ Bstar, ⋃ b₂ ∈ B' \ Bstar,
          badPair i b₁ b₂)
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin d)),
          ((B' \ Bstar).card : ℝ) * ((B' \ Bstar).card : ℝ) * c :=
        (MeasureTheory.measureReal_biUnion_finset_le _ _).trans <|
          Finset.sum_le_sum fun i _ ↦
            measureReal_biUnion₂_le μ_A (B' \ Bstar) (B' \ Bstar) (badPair i) (hper_pair i)
    _ = (d : ℝ) * ((B' \ Bstar).card : ℝ) ^ 2 * c := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (d : ℝ) * (n : ℝ) ^ 2 * c := by
        have hsq_le : ((B' \ Bstar).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_univ _)) 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg d)) (Real.exp_pos _).le

/-- **Claim 4.7 (`\label{claim:close2}`):** under the product coloring `μ_A × uniformColMeasure` of
`(A', B')`, the probability that either some `a ∈ A'` misses `B_j \ B*` for some `j` or some
`b ∈ B'` misses `A_i` for some `i` is at most
`d * n * exp(-n / (5d)) + d * n * exp(-n / (10d))`. -/
theorem claim_close_cross_neighbor_prob {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A' B' : Finset V} {β : ℝ}
    (hdegA : ∀ a ∈ A', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn B' a : ℝ))
    (hdegB : ∀ b ∈ B', (Fintype.card V : ℝ) / 4 ≤ (G.degreeIn A' b : ℝ))
    (hBstar_card : ((lowCrossDegSet G B' A' β).card : ℝ) ≤
      closeBetaStar β * (Fintype.card V : ℝ))
    (hβ_star : closeBetaStar β ≤ 1 / 20)
    {d : ℕ} [NeZero d] (hdn : 20 * (d : ℝ) ≤ (Fintype.card V : ℝ))
    {μ_A : Measure (↥A' → Fin d)} [IsProbabilityMeasure μ_A]
    {V'_A : Finset ↥A'} (hV'_A : A'.card - (d - 1) ≤ V'_A.card)
    (hμ_A : ∀ (i : Fin d) (S : Finset ↥A'), S ⊆ V'_A →
      μ_A.real {ω | Disjoint S (coloringOfAssign ω i)} ≤ (1 - 1 / (2 * (d : ℝ))) ^ S.card) :
    (μ_A.prod (uniformColMeasure ↥B' d)).real
      {p : (↥A' → Fin d) × (↥B' → Fin d) |
        ¬ ((∀ a ∈ A', ∀ j : Fin d,
              ∃ b ∈ (coloringOfAssign p.2 j).map ⟨Subtype.val, Subtype.val_injective⟩ \
                lowCrossDegSet G B' A' β, G.Adj a b) ∧
            (∀ b ∈ B', ∀ i : Fin d,
              ∃ a ∈ (coloringOfAssign p.1 i).map ⟨Subtype.val, Subtype.val_injective⟩,
                G.Adj b a))} ≤
      (d : ℝ) * (Fintype.card V : ℝ) * Real.exp (-(Fintype.card V : ℝ) / (5 * (d : ℝ))) +
        (d : ℝ) * (Fintype.card V : ℝ) * Real.exp (-(Fintype.card V : ℝ) / (10 * (d : ℝ))) := by
  set n := Fintype.card V
  set Bstar := lowCrossDegSet G B' A' β
  set ν_B := uniformColMeasure ↥B' d
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  let badB : Set (↥B' → Fin d) :=
    {ω_B | ¬ ∀ a ∈ A', ∀ j : Fin d,
      ∃ b ∈ (coloringOfAssign ω_B j).map ⟨Subtype.val, Subtype.val_injective⟩ \ Bstar, G.Adj a b}
  let badA : Set (↥A' → Fin d) :=
    {ω_A | ¬ ∀ b ∈ B', ∀ i : Fin d,
      ∃ a ∈ (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩, G.Adj b a}
  have hunion : {p : (↥A' → Fin d) × (↥B' → Fin d) |
      ¬ ((∀ a ∈ A', ∀ j : Fin d,
            ∃ b ∈ (coloringOfAssign p.2 j).map ⟨Subtype.val, Subtype.val_injective⟩ \ Bstar,
              G.Adj a b) ∧
          (∀ b ∈ B', ∀ i : Fin d,
            ∃ a ∈ (coloringOfAssign p.1 i).map ⟨Subtype.val, Subtype.val_injective⟩,
              G.Adj b a))} = (Prod.snd ⁻¹' badB) ∪ (Prod.fst ⁻¹' badA) := by
    ext p; simp only [badB, badA, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, not_and_or]
  rw [hunion]
  refine (MeasureTheory.measureReal_union_le _ _).trans ?_
  rw [prod_real_preimage_snd μ_A ν_B badB, prod_real_preimage_fst μ_A ν_B badA]
  refine add_le_add ?_ ?_
  · let badBj : V → Fin d → Set (↥B' → Fin d) := fun a j ↦
      {ω_B | ¬ ∃ b ∈ (coloringOfAssign ω_B j).map ⟨Subtype.val, Subtype.val_injective⟩ \ Bstar,
        G.Adj a b}
    have hbadB_eq : badB = ⋃ a ∈ A', ⋃ j ∈ (Finset.univ : Finset (Fin d)), badBj a j := by
      ext ω_B
      simp only [badB, badBj, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
        true_and]
      push Not; rfl
    have hper_aj : ∀ a ∈ A', ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ν_B.real (badBj a j) ≤ Real.exp (-(n : ℝ) / (5 * (d : ℝ))) := by
      intro a ha j _
      have hsplit : G.degreeIn B' a = G.degreeIn (B' \ Bstar) a + G.degreeIn Bstar a := by
        conv_lhs => rw [← Finset.sdiff_union_of_subset (lowCrossDegSet_subset G B' A' β)]
        exact G.degreeIn_union sdiff_disjoint a
      have hdeg_sdiff : (n : ℝ) / 5 ≤ (G.degreeIn (B' \ Bstar) a : ℝ) := by
        have hsplit_r : (G.degreeIn B' a : ℝ) =
            (G.degreeIn (B' \ Bstar) a : ℝ) + (G.degreeIn Bstar a : ℝ) := by exact_mod_cast hsplit
        have hle_bs : (G.degreeIn Bstar a : ℝ) ≤ (Bstar.card : ℝ) :=
          Nat.cast_le.mpr (G.degreeIn_le_card Bstar a)
        nlinarith [hdegA a ha, Nat.cast_nonneg (α := ℝ) n]
      let T : Finset ↥B' := Finset.univ.filter fun b : ↥B' ↦ b.1 ∉ Bstar ∧ G.Adj a b.1
      have hT_card : T.card = G.degreeIn (B' \ Bstar) a := by
        rw [show T.card = _ from card_subtype_filter_eq B' (fun x ↦ x ∉ Bstar ∧ G.Adj a x),
          SimpleGraph.degreeIn_def]
        congr 1; ext x
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinsetIn, Finset.mem_sdiff]
        tauto
      have hsub_ev : badBj a j ⊆ {ω_B | Disjoint T (coloringOfAssign ω_B j)} :=
        fun _ hω ↦ Set.mem_ofPred_eq.mpr <| Finset.disjoint_left.mpr fun b hbT hbC ↦
          hω ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨b, hbC, rfl⟩,
            (Finset.mem_filter.mp hbT).2.1⟩, (Finset.mem_filter.mp hbT).2.2⟩
      refine (MeasureTheory.measureReal_mono hsub_ev).trans ?_
      rw [uniformColMeasure_real_disjoint d j T]
      have hexp := one_sub_div_pow_le_exp hd_ge1 (hT_card ▸ hdeg_sdiff)
      rwa [show -((n : ℝ) / 5) / (d : ℝ) = -(n : ℝ) / (5 * (d : ℝ)) by ring] at hexp
    rw [hbadB_eq]
    refine (measureReal_biUnion₂_le ν_B A' Finset.univ badBj hper_aj).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_comm (A'.card : ℝ) (d : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg d)) (Real.exp_pos _).le
  · let badAi : V → Fin d → Set (↥A' → Fin d) := fun b i ↦
      {ω_A | ¬ ∃ a ∈ (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩,
        G.Adj b a}
    have hbadA_eq : badA = ⋃ b ∈ B', ⋃ i ∈ (Finset.univ : Finset (Fin d)), badAi b i := by
      ext ω_A
      simp only [badA, badAi, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
        true_and]
      push Not; rfl
    have hper_bi : ∀ b ∈ B', ∀ i ∈ (Finset.univ : Finset (Fin d)),
        μ_A.real (badAi b i) ≤ Real.exp (-(n : ℝ) / (10 * (d : ℝ))) := by
      intro b hb i _
      let U₀ : Finset ↥A' := Finset.univ.filter fun a : ↥A' ↦ G.Adj b a.1
      have hU₀_card : U₀.card = G.degreeIn A' b := by
        rw [card_subtype_filter_eq, SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def]
      let U : Finset ↥A' := U₀ ∩ V'_A
      have hU_card_nat : U₀.card ≤ U.card + (d - 1) := by
        have h1 := Finset.card_inter_add_card_union U₀ V'_A
        have h2 : (U₀ ∪ V'_A).card ≤ A'.card :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_coe A')
        dsimp only [U]; omega
      have hU_ge : (n : ℝ) / 5 ≤ (U.card : ℝ) := by
        have hcast : (U₀.card : ℝ) ≤ (U.card : ℝ) + ((d : ℝ) - 1) := by
          have := (Nat.cast_le (α := ℝ)).mpr hU_card_nat
          rwa [Nat.cast_add, Nat.cast_sub hd1, Nat.cast_one] at this
        have hdb := hdegB b hb; rw [← hU₀_card] at hdb; linarith
      have hsub_ev : badAi b i ⊆ {ω_A | Disjoint U (coloringOfAssign ω_A i)} :=
        fun _ hω ↦ Set.mem_ofPred_eq.mpr <| Finset.disjoint_left.mpr fun a haU haC ↦
          hω ⟨a.1, Finset.mem_map.mpr ⟨a, haC, rfl⟩,
            (Finset.mem_filter.mp (Finset.mem_inter.mp haU).1).2⟩
      refine (MeasureTheory.measureReal_mono hsub_ev).trans ((hμ_A i U inter_subset_right).trans ?_)
      have hexp := one_sub_div_pow_le_exp (m := 2 * (d : ℝ)) (by linarith) hU_ge
      rwa [show -((n : ℝ) / 5) / (2 * (d : ℝ)) = -(n : ℝ) / (10 * (d : ℝ)) by ring] at hexp
    rw [hbadA_eq]
    refine (measureReal_biUnion₂_le μ_A B' Finset.univ badAi hper_bi).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_comm (B'.card : ℝ) (d : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg d)) (Real.exp_pos _).le

end UniformColoringAndClaims

/-! ### 4. Deterministic strong $d$-rigid partition gluing -/

section DeterministicGluing

private def pairSubgraphIncl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    pairSubgraph G A₁ B₁ →g pairSubgraph G A₂ B₂ where
  toFun x := ⟨x.1, Finset.mem_coe.mpr (Finset.union_subset_union hA hB x.2)⟩
  map_rel' h := ⟨h.1, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hA h1, hB h2⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hB h1, hA h2⟩)⟩

/-- Pairwise bipartite connectedness `G[A_i, B_j]` for all `i, j : Fin d` once every vertex of
`A_i` has a neighbor in `B_j \ B*`, every vertex of `B_j` has a neighbor in `A_i`, `A_i` is
nonempty, and every pair of vertices in `B' \ B*` shares a common neighbor in `A_i`. -/
theorem pairSubgraph_connected_of_close_events {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A' B' Bstar A_i B_j : Finset V}
    (hAi_sub : A_i ⊆ A') (hBj_sub : B_j ⊆ B') (hAi_ne : A_i.Nonempty)
    (hcommon_i : ∀ b₁ ∈ B' \ Bstar, ∀ b₂ ∈ B' \ Bstar, ∃ a ∈ A_i, G.Adj b₁ a ∧ G.Adj b₂ a)
    (hcross_A : ∀ a ∈ A', ∃ b ∈ B_j \ Bstar, G.Adj a b)
    (hcross_B : ∀ b ∈ B', ∃ a ∈ A_i, G.Adj b a) :
    (pairSubgraph G A_i B_j).Connected := by
  obtain ⟨a₀, ha₀⟩ := hAi_ne
  obtain ⟨b₀, hb₀_sdiff, _⟩ := hcross_A a₀ (hAi_sub ha₀)
  rcases Finset.mem_sdiff.mp hb₀_sdiff with ⟨hb₀Bj, hb₀_not⟩
  have hb₀_good : b₀ ∈ B' \ Bstar := Finset.mem_sdiff.mpr ⟨hBj_sub hb₀Bj, hb₀_not⟩
  have hreach_from_Ai : ∀ (a : V) (haAi : a ∈ A_i),
      (pairSubgraph G A_i B_j).Reachable
        ⟨b₀, Finset.mem_union_right _ hb₀Bj⟩ ⟨a, Finset.mem_union_left _ haAi⟩ := by
    intro a haAi
    obtain ⟨b₁, hb₁_sdiff, hab₁⟩ := hcross_A a (hAi_sub haAi)
    rcases Finset.mem_sdiff.mp hb₁_sdiff with ⟨hb₁Bj, hb₁_not⟩
    have hb₁_good : b₁ ∈ B' \ Bstar := Finset.mem_sdiff.mpr ⟨hBj_sub hb₁Bj, hb₁_not⟩
    obtain ⟨a_mid, ha_mid, hb₀_mid, hb₁_mid⟩ := hcommon_i b₀ hb₀_good b₁ hb₁_good
    have hr1 : (pairSubgraph G A_i B_j).Reachable
        ⟨b₀, Finset.mem_union_right _ hb₀Bj⟩ ⟨a_mid, Finset.mem_union_left _ ha_mid⟩ :=
      SimpleGraph.Adj.reachable ⟨hb₀_mid, Or.inr ⟨hb₀Bj, ha_mid⟩⟩
    have hr2 : (pairSubgraph G A_i B_j).Reachable
        ⟨a_mid, Finset.mem_union_left _ ha_mid⟩ ⟨b₁, Finset.mem_union_right _ hb₁Bj⟩ :=
      SimpleGraph.Adj.reachable ⟨hb₁_mid.symm, Or.inl ⟨ha_mid, hb₁Bj⟩⟩
    have hr3 : (pairSubgraph G A_i B_j).Reachable
        ⟨b₁, Finset.mem_union_right _ hb₁Bj⟩ ⟨a, Finset.mem_union_left _ haAi⟩ :=
      SimpleGraph.Adj.reachable ⟨hab₁.symm, Or.inr ⟨hb₁Bj, haAi⟩⟩
    exact (hr1.trans hr2).trans hr3
  refine (pairSubgraph G A_i B_j).connected_iff_exists_forall_reachable.mpr
    ⟨⟨b₀, Finset.mem_union_right _ hb₀Bj⟩, fun x ↦ ?_⟩
  rcases Finset.mem_union.mp x.2 with hxAi | hxBj
  · exact hreach_from_Ai x.1 hxAi
  · obtain ⟨a₁, ha₁, hxa₁⟩ := hcross_B x.1 (hBj_sub hxBj)
    exact (hreach_from_Ai a₁ ha₁).trans
      (SimpleGraph.Adj.reachable ⟨hxa₁.symm, Or.inl ⟨ha₁, hxBj⟩⟩)

/-- Deterministic gluing theorem (`dirac.tex:1189-1202`): given a bipartition `(A', B')` of `G`, a
$d$-coloring `ω_A` of `A'` that induces a pseudocomplete coloring of `G[A']`, and a $d$-coloring
`ω_B` of `B'` satisfying the neighbor-hitting events of Claims 4.6 and 4.7, the merged partition
`V_i = A_i ∪ B_i` is a strong $d$-rigid partition of `G`. -/
theorem isStrongRigidPartition_union_of_close_events {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A' B' : Finset V} (hbip : SimpleGraph.IsBipartition A' B')
    {d : ℕ} (ω_A : ↥A' → Fin d) (ω_B : ↥B' → Fin d) (Bstar : Finset V)
    (hpseudo : IsPseudocompleteColoring (G.induce (A' : Set V)) (coloringOfAssign ω_A))
    (hcommon : ∀ (i : Fin d), ∀ b₁ ∈ B' \ Bstar, ∀ b₂ ∈ B' \ Bstar,
      ∃ a ∈ (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩,
        G.Adj b₁ a ∧ G.Adj b₂ a)
    (hcross : (∀ a ∈ A', ∀ j : Fin d,
        ∃ b ∈ (coloringOfAssign ω_B j).map ⟨Subtype.val, Subtype.val_injective⟩ \ Bstar,
          G.Adj a b) ∧
      (∀ b ∈ B', ∀ i : Fin d,
        ∃ a ∈ (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩,
          G.Adj b a)) :
    IsStrongRigidPartition G (fun i : Fin d ↦
      (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        (coloringOfAssign ω_B i).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let partA : Fin d → Finset V := fun i ↦
    (coloringOfAssign ω_A i).map ⟨Subtype.val, Subtype.val_injective⟩
  let partB : Fin d → Finset V := fun j ↦
    (coloringOfAssign ω_B j).map ⟨Subtype.val, Subtype.val_injective⟩
  let P : Fin d → Finset V := fun i ↦ partA i ∪ partB i
  have hpartA_sub : ∀ i : Fin d, partA i ⊆ A' := fun i x hx ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx; exact a.2
  have hpartB_sub : ∀ j : Fin d, partB j ⊆ B' := fun j x hx ↦ by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hx; exact b.2
  have hmem_partA : ∀ (a : ↥A') (i : Fin d), a.1 ∈ partA i ↔ ω_A a = i := fun a i ↦ by
    simp [partA]
  have hmem_partB : ∀ (b : ↥B') (j : Fin d), b.1 ∈ partB j ↔ ω_B b = j := fun b j ↦ by
    simp [partB]
  have hpartA_ne : ∀ i : Fin d, (partA i).Nonempty := fun i ↦ by
    obtain ⟨a, ha⟩ := hpseudo.1.2 i
    exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
  have hcol : IsVertexColoring P := isVertexColoring_iff_forall_existsUnique.mpr fun v ↦ by
    rcases hbip.mem_or_mem v with hvA | hvB
    · have hv_notB : v ∉ B' := Finset.disjoint_left.mp hbip.1 hvA
      refine ⟨ω_A ⟨v, hvA⟩, Finset.mem_union_left _ ((hmem_partA ⟨v, hvA⟩ _).mpr rfl),
        fun i hvi ↦ ?_⟩
      rcases Finset.mem_union.mp hvi with hvAi | hvBi
      · exact ((hmem_partA ⟨v, hvA⟩ i).mp hvAi).symm
      · exact (hv_notB (hpartB_sub i hvBi)).elim
    · have hv_notA : v ∉ A' := Finset.disjoint_right.mp hbip.1 hvB
      refine ⟨ω_B ⟨v, hvB⟩, Finset.mem_union_right _ ((hmem_partB ⟨v, hvB⟩ _).mpr rfl),
        fun j hvj ↦ ?_⟩
      rcases Finset.mem_union.mp hvj with hvAj | hvBj
      · exact (hv_notA (hpartA_sub j hvAj)).elim
      · exact ((hmem_partB ⟨v, hvB⟩ j).mp hvBj).symm
  have hP_ne : ∀ i : Fin d, (P i).Nonempty := fun i ↦
    (hpartA_ne i).mono Finset.subset_union_left
  have hconn_AB : ∀ i j : Fin d, (pairSubgraph G (partA i) (partB j)).Connected := fun i j ↦
    pairSubgraph_connected_of_close_events G (hpartA_sub i) (hpartB_sub j) (hpartA_ne i)
      (hcommon i) (fun a ha ↦ hcross.1 a ha j) (fun b hb ↦ hcross.2 b hb i)
  refine ⟨⟨hcol, hP_ne⟩, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨u₀, hu₀⟩ := hpartA_ne i
    refine (pairSubgraph G (P i) (P i)).connected_iff_exists_forall_reachable.mpr
      ⟨⟨u₀, Finset.mem_union_left _ (Finset.mem_union_left _ hu₀)⟩, fun x ↦ ?_⟩
    have hx_ab : x.1 ∈ partA i ∪ partB i := by simpa [P] using x.2
    exact ((hconn_AB i i).preconnected ⟨u₀, Finset.mem_union_left _ hu₀⟩ ⟨x.1, hx_ab⟩).map
      (pairSubgraphIncl G Finset.subset_union_left Finset.subset_union_right)
  · obtain ⟨u, huC, v, hvC, huv⟩ := hpseudo.2 i j hij
    have huAi : u.1 ∈ partA i := Finset.mem_map.mpr ⟨u, huC, rfl⟩
    have hvAj : v.1 ∈ partA j := Finset.mem_map.mpr ⟨v, hvC, rfl⟩
    have huPi : u.1 ∈ P i := Finset.mem_union_left _ huAi
    have hvPj : v.1 ∈ P j := Finset.mem_union_left _ hvAj
    have hbridge : (pairSubgraph G (P i) (P j)).Reachable
        ⟨u.1, Finset.mem_union_left _ huPi⟩ ⟨v.1, Finset.mem_union_right _ hvPj⟩ :=
      SimpleGraph.Adj.reachable ⟨huv, Or.inl ⟨huPi, hvPj⟩⟩
    refine (pairSubgraph G (P i) (P j)).connected_iff_exists_forall_reachable.mpr
      ⟨⟨u.1, Finset.mem_union_left _ huPi⟩, fun x ↦ ?_⟩
    rcases Finset.mem_union.mp x.2 with hxPi | hxPj
    · rcases Finset.mem_union.mp hxPi with hxAi | hxBi
      · exact ((hconn_AB i j).preconnected ⟨u.1, Finset.mem_union_left _ huAi⟩
          ⟨x.1, Finset.mem_union_left _ hxAi⟩).map
          (pairSubgraphIncl G Finset.subset_union_left Finset.subset_union_right)
      · exact hbridge.trans <| ((pairSubgraph_symm_iso G (partA j) (partB i)).connected_iff.mp
          (hconn_AB j i) |>.preconnected ⟨v.1, Finset.mem_union_right _ hvAj⟩
          ⟨x.1, Finset.mem_union_left _ hxBi⟩).map
          (pairSubgraphIncl G Finset.subset_union_right Finset.subset_union_left)
    · rcases Finset.mem_union.mp hxPj with hxAj | hxBj
      · exact hbridge.trans <| ((pairSubgraph_symm_iso G (partA j) (partB i)).connected_iff.mp
          (hconn_AB j i) |>.preconnected ⟨v.1, Finset.mem_union_right _ hvAj⟩
          ⟨x.1, Finset.mem_union_right _ hxAj⟩).map
          (pairSubgraphIncl G Finset.subset_union_right Finset.subset_union_left)
      · exact ((hconn_AB i j).preconnected ⟨u.1, Finset.mem_union_left _ huAi⟩
          ⟨x.1, Finset.mem_union_right _ hxBj⟩).map
          (pairSubgraphIncl G Finset.subset_union_left Finset.subset_union_right)

end DeterministicGluing

end Papers.arxiv_2412_14364
