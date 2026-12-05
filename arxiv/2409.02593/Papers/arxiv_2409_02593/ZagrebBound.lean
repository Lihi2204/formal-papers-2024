module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "The First Zagreb Index Conditions
   for Some Hamiltonian Properties of Graphs", arXiv:2409.02593,
   https://arxiv.org/abs/2409.02593v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_02593.HamiltonianLemmas
import Papers.arxiv_2409_02593.PolyaSzego

/-!
# First Zagreb Index Upper Bound and Equality Characterization

This module formalizes under standard Lean axioms the general independent-set upper bound and
equality-rigidity machinery for the first Zagreb index `SimpleGraph.firstZagrebIndex` ($M_1(G)$),
together with the global independence-number upper bound on $M_1(G)$, its complete repaired
equality characterization, an explicit counterexample on `SimpleGraph.pathGraph 5` ($P_5$) to the
printed denominator in the second equality branch, and concrete intended-domain benchmark witnesses
for both equality branches:

1. **Independent-set degree sums and bipartite rigidity**: for any independent set `I : Finset V`
   in a finite simple graph `G : SimpleGraph V`, every vertex `u ∈ I` satisfies
   `G.degree u ≤ Fintype.card V - #I`, the degree sum over `I` satisfies
   `∑ u ∈ I, G.degree u ≤ #G.edgeFinset`, and equality `∑ u ∈ I, G.degree u = #G.edgeFinset` holds
   if and only if `G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V)`.
2. **Reusable independent-set Zagreb bound and equality rigidity**: whenever `1 ≤ G.minDegree` and
   `I : Finset V` is an independent set with `1 ≤ #I`, combining vertex-degree bounds on
   `Finset.univ \ I` with the `a_k = 1` Pólya–Szegő bound on `I` yields
   $$M_1(G) \le (n - |I|)\,\Delta^2 + \frac{(e\,(\delta + n - |I|))^2}{4\,\delta\,(n - |I|)\,|I|}.$$
   When the reverse inequality holds, equality holds at every link: `G` is bipartite between `I`
   and `Finset.univ \ I`, every vertex in `Finset.univ \ I` has degree `G.maxDegree`, and either
   `G.minDegree = n - |I|` (giving an isomorphism with $K_{|I|, n - |I|}$) or
   `G.minDegree < n - |I|` (splitting `I = P ∪ Q` into vertices of degree `n - |I|` and
   `G.minDegree` with exact rational cardinalities).
3. **Global independence-number Zagreb bound and equality characterization**: specializing `I` to a
   maximum independent set (`#I = G.indepNum`) under `1 ≤ G.minDegree` yields
   $$M_1(G) \le (n - \beta)\,\Delta^2 +
     \frac{(e\,(\delta + n - \beta))^2}{4\,\delta\,(n - \beta)\,\beta},$$
   with equality if and only if either $G \cong K_{\beta, n - \beta}$ or $G$ has a bipartition
   $(I, V \setminus I)$ with $|I| = \beta$, $\delta < n - \beta$, constant degree $\Delta$ on
   $V \setminus I$, and $I = P \cup Q$ with $|P| = \delta \beta / (\delta + n - \beta)$ and
   $|Q| = (n - \beta) \beta / (\delta + n - \beta)$.
4. **Counterexample and intended-domain witnesses**: concrete verification of both equality
   branches on `completeBipartiteGraph (Fin 3) (Fin 2)` ($K_{3, 2}$) and `SimpleGraph.pathGraph 5`
   ($P_5$), and refutation of the printed denominator $\delta + n - \delta$ on $P_5$.

## Main declarations

* `Papers.arxiv_2409_02593.degree_le_card_sub_of_isIndepSet`,
  `Papers.arxiv_2409_02593.minDegree_le_card_sub_of_isIndepSet`,
  `Papers.arxiv_2409_02593.card_lt_of_isIndepSet_of_one_le_minDegree`,
  `Papers.arxiv_2409_02593.sum_degrees_le_card_edgeFinset_of_isIndepSet`,
  `Papers.arxiv_2409_02593.sum_degrees_eq_card_edgeFinset_iff_isBipartiteWith`: degree and
  cross-edge identities for independent sets.
* `Papers.arxiv_2409_02593.firstZagrebIndex_le_of_isIndepSet`,
  `Papers.arxiv_2409_02593.firstZagrebIndex_eq_of_isIndepSet`: general independent-set upper
  bound on `G.firstZagrebIndex` and full equality rigidity.
* `Papers.arxiv_2409_02593.firstZagrebIndex_le_bound`: upper bound on `G.firstZagrebIndex` in
  terms of order, edge count, minimum degree, maximum degree, and independence number under
  `1 ≤ G.minDegree`.
* `Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_iff`: complete repaired necessary and
  sufficient condition for equality in `firstZagrebIndex_le_bound`.
* `Papers.arxiv_2409_02593.theorem3_line62_denominator_counterexample`: explicit `pathGraph 5`
  counterexample to the printed denominator $\delta + n - \delta$.
* `Papers.arxiv_2409_02593.completeBipartiteGraph_three_two_equality_witness`,
  `Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_pathGraph_five`: concrete benchmark
  witnesses for the two equality branches.

## Source correspondence

* `arXiv:2409.02593v1`, Section 3 (`main.tex`, lines 102–116,
  150–165, 196–222), shared independent-set degree-sum and Pólya–Szegő argument used in the proofs
  of Theorems 1, 2, and 3:
  `Papers.arxiv_2409_02593.sum_degrees_le_card_edgeFinset_of_isIndepSet`,
  `Papers.arxiv_2409_02593.sum_degrees_eq_card_edgeFinset_iff_isBipartiteWith`,
  `Papers.arxiv_2409_02593.firstZagrebIndex_le_of_isIndepSet`,
  `Papers.arxiv_2409_02593.firstZagrebIndex_eq_of_isIndepSet`.
* `arXiv:2409.02593v1`, Section 1, Theorem 3 (`main.tex`, lines
  58–62) and Section 3, Proof of Theorem 3 (`main.tex`,
  lines 193–238):
  `Papers.arxiv_2409_02593.firstZagrebIndex_le_bound`,
  `Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_iff`,
  `Papers.arxiv_2409_02593.theorem3_line62_denominator_counterexample`,
  `Papers.arxiv_2409_02593.completeBipartiteGraph_three_two_equality_witness`,
  `Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_pathGraph_five`.

## Formalization Notes

In `arXiv:2409.02593v1`, Section 1, Theorem 3 (`main.tex`, line 62),
the cardinality formula for $Q = \{y \in I : d(y) = \delta\}$ in the second equality branch is
printed as $|Q| = \frac{(n - \beta)\beta}{\delta + n - \delta}$ ("which is is an integer"), whereas
in Section 3 (`main.tex`, lines 222 and 231) it is derived and used
with denominator $\delta + n - \beta$, matching $|P| = \frac{\delta \beta}{\delta + n - \beta}$ and
$|P| + |Q| = \beta$.
On the $5$-vertex path graph $P_5$ (`SimpleGraph.pathGraph 5`), we have $n = 5$, $e = 4$,
$\delta = 1$, $\Delta = 2$, $\beta = 3$, and $M_1(P_5) = 14 = (5 - 3) \cdot 2^2 +
\frac{(4 \cdot (1 + 5 - 3))^2}{4 \cdot 1 \cdot (5 - 3) \cdot 3}$, and $P_5$ is not isomorphic to
$K_{3, 2}$ (which has $6$ edges); however, the printed expression on line 62 evaluates to
$\frac{(5 - 3) \cdot 3}{1 + 5 - 1} = \frac{6}{5} \notin \mathbb{Z}$, whereas the formula on lines
222 and 231 gives $|Q| = \frac{(5 - 3) \cdot 3}{1 + 5 - 3} = 2 = |\{0, 4\}|$. See
`Papers.arxiv_2409_02593.theorem3_line62_denominator_counterexample` and
`Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_pathGraph_five`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_02593

/-! ### 1. Independent-Set Degree Bounds and Bipartite Rigidity -/

section IndepSetDegreeSum

private lemma neighborFinset_subset_sdiff_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) {u : V} (hu : u ∈ I) :
    G.neighborFinset u ⊆ Finset.univ \ I := by
  intro w hw
  have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwI ↦ ?_⟩
  exact hInd hu hwI hadj.ne hadj

private lemma bipartiteAbove_sdiff_eq_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) {u : V} (hu : u ∈ I) :
    (Finset.univ \ I).bipartiteAbove G.Adj u = G.neighborFinset u := by
  ext w
  rw [Finset.mem_bipartiteAbove, G.mem_neighborFinset]
  refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨?_, hadj⟩⟩
  exact neighborFinset_subset_sdiff_of_isIndepSet hInd hu ((G.mem_neighborFinset u w).mpr hadj)

private lemma bipartiteBelow_subset_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (I : Finset V) (v : V) :
    I.bipartiteBelow G.Adj v ⊆ G.neighborFinset v := by
  intro u hu
  rw [Finset.mem_bipartiteBelow] at hu
  exact (G.mem_neighborFinset v u).mpr hu.2.symm

private lemma card_bipartiteBelow_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (I : Finset V) (v : V) :
    #(I.bipartiteBelow G.Adj v) ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (bipartiteBelow_subset_neighborFinset I v)

private lemma sum_degrees_indepSet_eq_sum_bipartiteBelow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) :
    ∑ u ∈ I, G.degree u = ∑ v ∈ Finset.univ \ I, #(I.bipartiteBelow G.Adj v) := by
  calc ∑ u ∈ I, G.degree u
      = ∑ u ∈ I, #((Finset.univ \ I).bipartiteAbove G.Adj u) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [bipartiteAbove_sdiff_eq_neighborFinset hInd hu, G.card_neighborFinset_eq_degree]
    _ = ∑ v ∈ Finset.univ \ I, #(I.bipartiteBelow G.Adj v) :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj

private lemma sum_degrees_add_sum_degrees_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    ∑ u ∈ I, G.degree u + ∑ v ∈ Finset.univ \ I, G.degree v = 2 * #G.edgeFinset := by
  rw [← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ I), G.sum_degrees_eq_twice_card_edges]

/-- Every vertex in an independent set `I` of a finite simple graph `G` has degree at most
`Fintype.card V - #I`. -/
theorem degree_le_card_sub_of_isIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) {u : V} (hu : u ∈ I) :
    G.degree u ≤ Fintype.card V - #I := by
  classical
  calc G.degree u
      = #(G.neighborFinset u) := (G.card_neighborFinset_eq_degree u).symm
    _ ≤ #(Finset.univ \ I) :=
        Finset.card_le_card (neighborFinset_subset_sdiff_of_isIndepSet hInd hu)
    _ = Fintype.card V - #I := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]

/-- If `I` is a nonempty independent set in `G`, then `G.minDegree ≤ Fintype.card V - #I`. -/
theorem minDegree_le_card_sub_of_isIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) (hI : 1 ≤ #I) :
    G.minDegree ≤ Fintype.card V - #I := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hI
  exact (G.minDegree_le_degree u).trans (degree_le_card_sub_of_isIndepSet hInd hu)

/-- In a finite simple graph with `1 ≤ G.minDegree`, every nonempty independent set `I` is a
proper subset of `V`, satisfying `#I < Fintype.card V`. -/
theorem card_lt_of_isIndepSet_of_one_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) (hI : 1 ≤ #I) :
    #I < Fintype.card V := by
  have hle := hδ.trans (minDegree_le_card_sub_of_isIndepSet hInd hI)
  omega

/-- For any independent set `I` in a finite simple graph `G`, the sum of degrees of vertices in `I`
is at most `#G.edgeFinset`. -/
theorem sum_degrees_le_card_edgeFinset_of_isIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) :
    ∑ u ∈ I, G.degree u ≤ #G.edgeFinset := by
  classical
  have hle_compl : ∑ u ∈ I, G.degree u ≤ ∑ v ∈ Finset.univ \ I, G.degree v := by
    rw [sum_degrees_indepSet_eq_sum_bipartiteBelow hInd]
    exact Finset.sum_le_sum fun v _ ↦ card_bipartiteBelow_le_degree I v
  have htwice := sum_degrees_add_sum_degrees_sdiff G I
  omega

/-- For an independent set `I` in a finite simple graph `G`, equality
`∑ u ∈ I, G.degree u = #G.edgeFinset` holds if and only if `G` is bipartite with vertex classes
`I` and `Finset.univ \ I`. -/
theorem sum_degrees_eq_card_edgeFinset_iff_isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hInd : G.IsIndepSet (I : Set V)) :
    ∑ u ∈ I, G.degree u = #G.edgeFinset ↔
      G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V) := by
  refine ⟨fun heq ↦ ?_, fun hBip ↦ isBipartiteWith_sum_degrees_eq_card_edges hBip⟩
  have htwice := sum_degrees_add_sum_degrees_sdiff G I
  have heq_compl : ∑ v ∈ Finset.univ \ I, G.degree v = ∑ u ∈ I, G.degree u := by omega
  have hsum_eq :
      ∑ v ∈ Finset.univ \ I, #(I.bipartiteBelow G.Adj v) =
        ∑ v ∈ Finset.univ \ I, G.degree v := by
    rw [← sum_degrees_indepSet_eq_sum_bipartiteBelow hInd, heq_compl]
  have hpt : ∀ v ∈ Finset.univ \ I, #(I.bipartiteBelow G.Adj v) = G.degree v :=
    (Finset.sum_eq_sum_iff_of_le fun v _ ↦ card_bipartiteBelow_le_degree I v).mp hsum_eq
  refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, fun u v huv ↦ ?_⟩
  by_cases hu : u ∈ I
  · left
    refine ⟨hu, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv ↦ ?_⟩)⟩
    exact hInd hu hv huv.ne huv
  · right
    have huJ : u ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
    have hnb_eq : I.bipartiteBelow G.Adj u = G.neighborFinset u := by
      refine Finset.eq_of_subset_of_card_le (bipartiteBelow_subset_neighborFinset I u) ?_
      rw [G.card_neighborFinset_eq_degree, hpt u huJ]
    have hv_mem : v ∈ I.bipartiteBelow G.Adj u := by
      rw [hnb_eq, G.mem_neighborFinset]
      exact huv
    rw [Finset.mem_bipartiteBelow] at hv_mem
    exact ⟨Finset.mem_coe.mpr huJ, Finset.mem_coe.mpr hv_mem.1⟩

end IndepSetDegreeSum

/-! ### 2. Reusable Independent-Set First Zagreb Index Bound and Equality Rigidity -/

section IndepSetZagrebBound

private lemma firstZagrebIndex_split_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    G.firstZagrebIndex =
      ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2 + ∑ u ∈ I, (G.degree u : ℝ) ^ 2 := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq, ← Finset.sum_union disjoint_sdiff_self_right.symm,
    Finset.sdiff_union_of_subset (Finset.subset_univ I)]

private lemma sum_degree_sq_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2 ≤
      ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  calc ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2
      ≤ ∑ _v ∈ Finset.univ \ I, (G.maxDegree : ℝ) ^ 2 :=
        Finset.sum_le_sum fun v _ ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.degree_le_maxDegree v)) 2
    _ = ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
          nsmul_eq_mul]

/-- **Independent-set first Zagreb index upper bound**: for any finite simple graph `G` with
`1 ≤ G.minDegree` and any nonempty independent set `I : Finset V`,
$$M_1(G) \le (n - |I|)\,\Delta^2 + \frac{(e\,(\delta + n - |I|))^2}{4\,\delta\,(n - |I|)\,|I|}.$$ -/
theorem firstZagrebIndex_le_of_isIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {I : Finset V} (hInd : G.IsIndepSet (I : Set V)) (hI : 1 ≤ #I) :
    G.firstZagrebIndex ≤
      ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2 +
        ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ))) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card V - #I : ℕ) : ℝ) * (#I : ℝ)) := by
  classical
  let δ : ℝ := (G.minDegree : ℝ)
  let M : ℝ := ((Fintype.card V - #I : ℕ) : ℝ)
  have hδ_pos : 0 < δ := Nat.cast_pos.mpr hδ
  have hM_nat : 1 ≤ Fintype.card V - #I :=
    hδ.trans (minDegree_le_card_sub_of_isIndepSet hInd hI)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hM_nat
  have hI_pos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr hI
  have hd_bounds : ∀ u ∈ I, δ ≤ (G.degree u : ℝ) ∧ (G.degree u : ℝ) ≤ M := fun u hu ↦
    ⟨Nat.cast_le.mpr (G.minDegree_le_degree u),
      Nat.cast_le.mpr (degree_le_card_sub_of_isIndepSet hInd hu)⟩
  have hps := sum_sq_le_of_bounds hI hδ_pos hd_bounds
  have hsum_le_edges : ∑ u ∈ I, (G.degree u : ℝ) ≤ (#G.edgeFinset : ℝ) := by
    exact_mod_cast sum_degrees_le_card_edgeFinset_of_isIndepSet hInd
  have hsum_nonneg : 0 ≤ ∑ u ∈ I, (G.degree u : ℝ) :=
    Finset.sum_nonneg fun u _ ↦ Nat.cast_nonneg _
  have hsq_le : (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 ≤ (#G.edgeFinset : ℝ) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le_edges 2
  have hcoef_nonneg : 0 ≤ (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) := by positivity
  have hI_sq_le :
      ∑ u ∈ I, (G.degree u : ℝ) ^ 2 ≤
        ((#G.edgeFinset : ℝ) * (δ + M)) ^ 2 / (4 * δ * M * (#I : ℝ)) := by
    calc ∑ u ∈ I, (G.degree u : ℝ) ^ 2
        ≤ (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 := hps
      _ ≤ (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (#G.edgeFinset : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hcoef_nonneg
      _ = ((#G.edgeFinset : ℝ) * (δ + M)) ^ 2 / (4 * δ * M * (#I : ℝ)) := by ring
  rw [firstZagrebIndex_split_sdiff G I]
  exact add_le_add (sum_degree_sq_sdiff_le G I) hI_sq_le

/-- **Equality rigidity for the independent-set first Zagreb index bound**: if `1 ≤ G.minDegree`,
`I : Finset V` is a nonempty independent set, and `G.firstZagrebIndex` is at least the upper bound
of `firstZagrebIndex_le_of_isIndepSet`, then equality holds throughout: `G` is bipartite with parts
`I` and `Finset.univ \ I`, every vertex outside `I` has degree `G.maxDegree`,
`∑ u ∈ I, G.degree u = #G.edgeFinset`, `G.minDegree ≤ Fintype.card V - #I`, and furthermore:
* when `G.minDegree = Fintype.card V - #I`, every vertex in `I` has degree `G.minDegree` and `G` is
  isomorphic to `completeBipartiteGraph (Fin #I) (Fin (Fintype.card V - #I))`;
* when `G.minDegree < Fintype.card V - #I`, `I` splits into vertices `P` of degree
  `Fintype.card V - #I` and `Q` of degree `G.minDegree` with exact rational cardinalities. -/
theorem firstZagrebIndex_eq_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {I : Finset V} (hInd : G.IsIndepSet (I : Set V)) (hI : 1 ≤ #I)
    (hge :
      ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ))) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card V - #I : ℕ) : ℝ) * (#I : ℝ)) ≤
        G.firstZagrebIndex) :
    G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V) ∧
      (∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree) ∧
      ∑ u ∈ I, G.degree u = #G.edgeFinset ∧
      G.minDegree ≤ Fintype.card V - #I ∧
      (G.minDegree = Fintype.card V - #I →
        (∀ u ∈ I, G.degree u = G.minDegree) ∧
          Nonempty (G ≃g completeBipartiteGraph (Fin #I) (Fin (Fintype.card V - #I)))) ∧
      (G.minDegree < Fintype.card V - #I →
        let P := I.filter fun x ↦ G.degree x = Fintype.card V - #I
        let Q := I.filter fun y ↦ G.degree y = G.minDegree
        I = P ∪ Q ∧
          (#P : ℝ) =
            (G.minDegree : ℝ) * (#I : ℝ) /
              ((G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ)) ∧
          (#Q : ℝ) =
            ((Fintype.card V - #I : ℕ) : ℝ) * (#I : ℝ) /
              ((G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ))) := by
  let δ : ℝ := (G.minDegree : ℝ)
  let M : ℝ := ((Fintype.card V - #I : ℕ) : ℝ)
  have hδ_le_M_nat : G.minDegree ≤ Fintype.card V - #I :=
    minDegree_le_card_sub_of_isIndepSet hInd hI
  have hδ_pos : 0 < δ := Nat.cast_pos.mpr hδ
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hδ.trans hδ_le_M_nat)
  have hI_pos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr hI
  have hcoef_pos : 0 < (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) := by positivity
  have hd_bounds : ∀ u ∈ I, δ ≤ (G.degree u : ℝ) ∧ (G.degree u : ℝ) ≤ M := fun u hu ↦
    ⟨Nat.cast_le.mpr (G.minDegree_le_degree u),
      Nat.cast_le.mpr (degree_le_card_sub_of_isIndepSet hInd hu)⟩
  have hps := sum_sq_le_of_bounds hI hδ_pos hd_bounds
  have hsum_le_edges_nat : ∑ u ∈ I, G.degree u ≤ #G.edgeFinset :=
    sum_degrees_le_card_edgeFinset_of_isIndepSet hInd
  have hsum_le_edges : ∑ u ∈ I, (G.degree u : ℝ) ≤ (#G.edgeFinset : ℝ) := by
    exact_mod_cast hsum_le_edges_nat
  have hsum_nonneg : 0 ≤ ∑ u ∈ I, (G.degree u : ℝ) :=
    Finset.sum_nonneg fun u _ ↦ Nat.cast_nonneg _
  have hsq_le : (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 ≤ (#G.edgeFinset : ℝ) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le_edges 2
  have hstep2 :
      (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 ≤
        ((#G.edgeFinset : ℝ) * (δ + M)) ^ 2 / (4 * δ * M * (#I : ℝ)) := by
    calc (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (∑ u ∈ I, (G.degree u : ℝ)) ^ 2
        ≤ (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (#G.edgeFinset : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hcoef_pos.le
      _ = ((#G.edgeFinset : ℝ) * (δ + M)) ^ 2 / (4 * δ * M * (#I : ℝ)) := by ring
  have hsdiff_le := sum_degree_sq_sdiff_le G I
  have hsplit := firstZagrebIndex_split_sdiff G I
  have hsdiff_eq :
      ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2 = M * (G.maxDegree : ℝ) ^ 2 := by
    change ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2 =
      ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2
    linarith
  have hps_eq :
      ∑ u ∈ I, (G.degree u : ℝ) ^ 2 =
        (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 := by
    linarith
  have hstep2_eq :
      (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 =
        ((#G.edgeFinset : ℝ) * (δ + M)) ^ 2 / (4 * δ * M * (#I : ℝ)) := by
    linarith
  -- 1. Degree constancy on `Finset.univ \ I`
  have hdeg_sdiff : ∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree := by
    have hsum_const :
        ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2 =
          ∑ _v ∈ Finset.univ \ I, (G.maxDegree : ℝ) ^ 2 := by
      rw [hsdiff_eq, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
        Finset.card_univ, nsmul_eq_mul]
    have hpt_sq := (Finset.sum_eq_sum_iff_of_le fun v _ ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (G.degree_le_maxDegree v)) 2).mp
        hsum_const
    intro v hv
    have hsq_v : G.degree v * G.degree v = G.maxDegree * G.maxDegree := by
      have hv_r := hpt_sq v hv
      simp only [sq] at hv_r
      exact_mod_cast hv_r
    have hle_v := G.degree_le_maxDegree v
    nlinarith
  -- 2. Degree sum on `I` equals `#G.edgeFinset` and bipartiteness
  have hsum_deg_eq : ∑ u ∈ I, G.degree u = #G.edgeFinset := by
    have hrw :
        ((#G.edgeFinset : ℝ) * (δ + M)) ^ 2 / (4 * δ * M * (#I : ℝ)) =
          (δ + M) ^ 2 / (4 * δ * M * (#I : ℝ)) * (#G.edgeFinset : ℝ) ^ 2 := by
      ring
    rw [hrw] at hstep2_eq
    have hsq_eq : (∑ u ∈ I, (G.degree u : ℝ)) ^ 2 = (#G.edgeFinset : ℝ) ^ 2 :=
      mul_left_cancel₀ hcoef_pos.ne' hstep2_eq
    have hedges_nonneg : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
    have hreal_eq : ∑ u ∈ I, (G.degree u : ℝ) = (#G.edgeFinset : ℝ) := by nlinarith
    exact_mod_cast hreal_eq
  have hBip : G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V) :=
    (sum_degrees_eq_card_edgeFinset_iff_isBipartiteWith hInd).mp hsum_deg_eq
  -- 3. Case analysis on `G.minDegree = Fintype.card V - #I` vs `<`
  refine ⟨hBip, hdeg_sdiff, hsum_deg_eq, hδ_le_M_nat, ?_, ?_⟩
  · intro heq_δ
    have hdeg_I : ∀ u ∈ I, G.degree u = G.minDegree := fun u hu ↦
      le_antisymm ((degree_le_card_sub_of_isIndepSet hInd hu).trans_eq heq_δ.symm)
        (G.minDegree_le_degree u)
    have hiso : Nonempty (G ≃g completeBipartiteGraph (Fin #I) (Fin (Fintype.card V - #I))) := by
      refine iso_completeBipartiteGraph_of_degree_eq hBip
        (Finset.union_sdiff_of_subset (Finset.subset_univ I)) rfl ?_ fun u hu ↦
          (hdeg_I u hu).trans heq_δ
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    exact ⟨hdeg_I, hiso⟩
  · intro hlt_δ
    have hlt_real : δ < M := Nat.cast_lt.mpr hlt_δ
    obtain ⟨hdich, hP_real, hQ_real⟩ :=
      (sum_sq_eq_iff_of_lt hI hδ_pos hd_bounds hlt_real).mp hps_eq
    dsimp only
    let P := I.filter fun x ↦ G.degree x = Fintype.card V - #I
    let Q := I.filter fun y ↦ G.degree y = G.minDegree
    have hP_eq : (I.filter fun u ↦ (G.degree u : ℝ) = M) = P := by
      ext u
      simp only [P, M, Finset.mem_filter, Nat.cast_inj]
    have hQ_eq : (I.filter fun u ↦ (G.degree u : ℝ) = δ) = Q := by
      ext u
      simp only [Q, δ, Finset.mem_filter, Nat.cast_inj]
    rw [hP_eq] at hP_real
    rw [hQ_eq] at hQ_real
    have hPQ_union : I = P ∪ Q := by
      ext u
      simp only [P, Q, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases hdich u hu with hM_u | hδ_u
      · exact Or.inl ⟨hu, Nat.cast_inj.mp hM_u⟩
      · exact Or.inr ⟨hu, Nat.cast_inj.mp hδ_u⟩
    exact ⟨hPQ_union, hP_real, hQ_real⟩

end IndepSetZagrebBound

/-! ### 3. Global Independence-Number Upper Bound and Repaired Equality Characterization -/

section GlobalZagrebBound

/-- Every finite simple graph with `1 ≤ G.minDegree` has at least two vertices. -/
theorem two_le_card_of_one_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hzero : G.minDegree = 0 := G.minDegree_of_subsingleton
  omega

/-- Every finite simple graph with `1 ≤ G.minDegree` has independence number `1 ≤ G.indepNum`. -/
theorem one_le_indepNum_of_one_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    1 ≤ G.indepNum := by
  classical
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_one_le_minDegree hδ
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
  simpa using hind.card_le_indepNum

/-- Every finite simple graph with `1 ≤ G.minDegree` satisfies `G.indepNum < Fintype.card V`. -/
theorem indepNum_lt_card_of_one_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    G.indepNum < Fintype.card V := by
  obtain ⟨I, hNI⟩ := G.exists_isNIndepSet_indepNum
  have h1 : 1 ≤ #I := hNI.card_eq.symm ▸ one_le_indepNum_of_one_le_minDegree hδ
  simpa [hNI.card_eq] using card_lt_of_isIndepSet_of_one_le_minDegree hδ hNI.isIndepSet h1

/-- **Upper bound on the first Zagreb index in terms of the independence number**: for any finite
simple graph `G : SimpleGraph V` with `1 ≤ G.minDegree`,
$$M_1(G) \le (n - \beta)\,\Delta^2 +
  \frac{(e\,(\delta + n - \beta))^2}{4\,\delta\,(n - \beta)\,\beta}.$$ -/
theorem firstZagrebIndex_le_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    G.firstZagrebIndex ≤
      ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) * (G.maxDegree : ℝ) ^ 2 +
        ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (G.indepNum : ℝ))) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) *
            (G.indepNum : ℝ)) := by
  obtain ⟨I, hNI⟩ := G.exists_isNIndepSet_indepNum
  have h1 : 1 ≤ #I := hNI.card_eq.symm ▸ one_le_indepNum_of_one_le_minDegree hδ
  have hlt : G.indepNum < Fintype.card V := indepNum_lt_card_of_one_le_minDegree hδ
  have hbound := firstZagrebIndex_le_of_isIndepSet hδ hNI.isIndepSet h1
  rw [hNI.card_eq, Nat.cast_sub hlt.le, ← add_sub_assoc] at hbound
  exact hbound

/-- **Equality characterization for the independence-number first Zagreb index upper bound**:
for any finite simple graph `G : SimpleGraph V` with `1 ≤ G.minDegree`, equality holds in
`firstZagrebIndex_le_bound` if and only if either `G` is isomorphic to
`completeBipartiteGraph (Fin G.indepNum) (Fin (Fintype.card V - G.indepNum))` or there exists an
independent set `I : Finset V` of size `G.indepNum` such that `G` is bipartite between `I` and
`Finset.univ \ I`, `G.minDegree < Fintype.card V - G.indepNum`, every vertex in
`Finset.univ \ I` has degree `G.maxDegree`, and `I = P ∪ Q` where
`P = I.filter (fun x ↦ G.degree x = Fintype.card V - G.indepNum)` and
`Q = I.filter (fun y ↦ G.degree y = G.minDegree)` satisfy
`(#P : ℝ) = δ * β / (δ + n - β)` and `(#Q : ℝ) = (n - β) * β / (δ + n - β)`. -/
theorem firstZagrebIndex_eq_bound_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    G.firstZagrebIndex =
        ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (G.indepNum : ℝ))) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) *
              (G.indepNum : ℝ)) ↔
      Nonempty
          (G ≃g completeBipartiteGraph (Fin G.indepNum)
            (Fin (Fintype.card V - G.indepNum))) ∨
        ∃ I : Finset V,
          G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V) ∧
            #I = G.indepNum ∧
            G.minDegree < Fintype.card V - G.indepNum ∧
            (∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree) ∧
            let P := I.filter fun x ↦ G.degree x = Fintype.card V - G.indepNum
            let Q := I.filter fun y ↦ G.degree y = G.minDegree
            I = P ∪ Q ∧
              (#P : ℝ) =
                (G.minDegree : ℝ) * (G.indepNum : ℝ) /
                  ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (G.indepNum : ℝ)) ∧
              (#Q : ℝ) =
                ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ) /
                  ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (G.indepNum : ℝ)) := by
  have hβ_pos : 1 ≤ G.indepNum := one_le_indepNum_of_one_le_minDegree hδ
  have hβ_lt : G.indepNum < Fintype.card V := indepNum_lt_card_of_one_le_minDegree hδ
  constructor
  · -- Necessity (`→`)
    intro heq
    obtain ⟨I, hNI⟩ := G.exists_isNIndepSet_indepNum
    have hcardI : #I = G.indepNum := hNI.card_eq
    have h1 : 1 ≤ #I := hcardI.symm ▸ hβ_pos
    have hge :
        ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
                ((G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ))) ^ 2 /
              (4 * (G.minDegree : ℝ) * ((Fintype.card V - #I : ℕ) : ℝ) * (#I : ℝ)) ≤
          G.firstZagrebIndex := by
      rw [hcardI, Nat.cast_sub hβ_lt.le, ← add_sub_assoc]
      exact heq.symm.le
    obtain ⟨hBip, hdeg_sdiff, -, hδ_le, hcase_eq, hcase_lt⟩ :=
      firstZagrebIndex_eq_of_isIndepSet hδ hNI.isIndepSet h1 hge
    rcases hδ_le.eq_or_lt with h_eq | h_lt
    · left
      obtain ⟨-, hiso⟩ := hcase_eq h_eq
      rwa [hcardI] at hiso
    · right
      obtain ⟨hPQ, hP, hQ⟩ := hcase_lt h_lt
      rw [hcardI, Nat.cast_sub hβ_lt.le, ← add_sub_assoc] at hP hQ
      simp only [hcardI] at h_lt hPQ
      exact ⟨I, hBip, hcardI, h_lt, hdeg_sdiff, hPQ, hP, hQ⟩
  · -- Sufficiency (`←`)
    rintro (hiso | ⟨I, hBip, hcardI, h_lt, hdeg_sdiff, hPQ⟩)
    · -- Branch 1: `G ≃g completeBipartiteGraph (Fin β) (Fin (n - β))`
      let r : ℕ := G.indepNum
      let s : ℕ := Fintype.card V - G.indepNum
      have hr : 0 < r := hβ_pos
      have hs : 0 < s := by omega
      obtain ⟨_, hedges, hmin, hmax, hβ_max⟩ :=
        invariants_of_iso_completeBipartiteGraph hr hs hiso
      have hs_le_r : s ≤ r := by
        have h : r = max r s := hβ_max
        omega
      have hmin_eq : G.minDegree = s := by rw [hmin, Nat.min_eq_right hs_le_r]
      have hmax_eq : G.maxDegree = r := by rw [hmax, Nat.max_eq_left hs_le_r]
      obtain ⟨A, B, hAB_bip, hAB_cov, hA, hB, -, hdegA, hdegB⟩ :=
        exists_isBipartiteWith_of_iso_completeBipartiteGraph hiso
      have hdisjAB : Disjoint A B := Finset.disjoint_coe.mp hAB_bip.disjoint
      have hM1 : G.firstZagrebIndex = (r : ℝ) * (s : ℝ) ^ 2 + (s : ℝ) * (r : ℝ) ^ 2 := by
        rw [G.firstZagrebIndex_eq_sum_degree_sq, ← hAB_cov, Finset.sum_union hdisjAB]
        have hsumA : ∑ x ∈ A, (G.degree x : ℝ) ^ 2 = (r : ℝ) * (s : ℝ) ^ 2 := by
          calc ∑ x ∈ A, (G.degree x : ℝ) ^ 2
              = ∑ _x ∈ A, (s : ℝ) ^ 2 := Finset.sum_congr rfl fun x hx ↦ by rw [hdegA x hx]
            _ = (r : ℝ) * (s : ℝ) ^ 2 := by rw [Finset.sum_const, hA, nsmul_eq_mul]
        have hsumB : ∑ y ∈ B, (G.degree y : ℝ) ^ 2 = (s : ℝ) * (r : ℝ) ^ 2 := by
          calc ∑ y ∈ B, (G.degree y : ℝ) ^ 2
              = ∑ _y ∈ B, (r : ℝ) ^ 2 := Finset.sum_congr rfl fun y hy ↦ by rw [hdegB y hy]
            _ = (s : ℝ) * (r : ℝ) ^ 2 := by rw [Finset.sum_const, hB, nsmul_eq_mul]
        rw [hsumA, hsumB]
      have hsub_rs : (Fintype.card V : ℝ) - (G.indepNum : ℝ) = (s : ℝ) := by
        dsimp only [s]
        rw [Nat.cast_sub hβ_lt.le]
      rw [hM1, hsub_rs, hmin_eq, hmax_eq, hedges]
      change (r : ℝ) * (s : ℝ) ^ 2 + (s : ℝ) * (r : ℝ) ^ 2 =
        (s : ℝ) * (r : ℝ) ^ 2 +
          (((r * s : ℕ) : ℝ) * ((s : ℝ) + (Fintype.card V : ℝ) - (r : ℝ))) ^ 2 /
            (4 * (s : ℝ) * (s : ℝ) * (r : ℝ))
      rw [add_sub_assoc, show (Fintype.card V : ℝ) - (r : ℝ) = (s : ℝ) from hsub_rs, Nat.cast_mul]
      have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
      have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
      field_simp
      ring
    · -- Branch 2: biregular-on-parts bipartition with `I = P ∪ Q`
      dsimp only at hPQ
      rcases hPQ with ⟨hPQ_union, hP_real, hQ_real⟩
      let P := I.filter fun x ↦ G.degree x = Fintype.card V - G.indepNum
      let Q := I.filter fun y ↦ G.degree y = G.minDegree
      let s_nat : ℕ := Fintype.card V - G.indepNum
      let δ : ℝ := (G.minDegree : ℝ)
      let β : ℝ := (G.indepNum : ℝ)
      let s : ℝ := (s_nat : ℝ)
      have hs_eq : (Fintype.card V : ℝ) - (G.indepNum : ℝ) = s :=
        (Nat.cast_sub hβ_lt.le).symm
      have hden_eq : (G.minDegree : ℝ) + (Fintype.card V : ℝ) - (G.indepNum : ℝ) = δ + s := by
        rw [add_sub_assoc, hs_eq]
      have hδ_pos : 0 < δ := Nat.cast_pos.mpr hδ
      have hβ_pos_r : 0 < β := Nat.cast_pos.mpr hβ_pos
      have hs_pos : 0 < s := Nat.cast_pos.mpr (by omega : 0 < s_nat)
      have hden_pos : 0 < δ + s := by positivity
      have hdisjPQ : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro u huP huQ
        have h1 := (Finset.mem_filter.mp huP).2
        have h2 := (Finset.mem_filter.mp huQ).2
        omega
      have hedges_nat : #G.edgeFinset = #P * s_nat + #Q * G.minDegree := by
        rw [← isBipartiteWith_sum_degrees_eq_card_edges hBip, hPQ_union, Finset.sum_union hdisjPQ]
        have hsumP : ∑ x ∈ P, G.degree x = #P * s_nat := by
          calc ∑ x ∈ P, G.degree x
              = ∑ _x ∈ P, s_nat :=
                Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
            _ = #P * s_nat := by rw [Finset.sum_const, smul_eq_mul]
        have hsumQ : ∑ y ∈ Q, G.degree y = #Q * G.minDegree := by
          calc ∑ y ∈ Q, G.degree y
              = ∑ _y ∈ Q, G.minDegree :=
                Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
            _ = #Q * G.minDegree := by rw [Finset.sum_const, smul_eq_mul]
        rw [hsumP, hsumQ]
      have hedges_real : (#G.edgeFinset : ℝ) = 2 * δ * s * β / (δ + s) := by
        have hcast : (#G.edgeFinset : ℝ) = (#P : ℝ) * s + (#Q : ℝ) * δ := by
          rw [hedges_nat]
          push_cast
          rfl
        rw [hcast]
        change (#P : ℝ) * s + (#Q : ℝ) * δ = 2 * δ * s * β / (δ + s)
        rw [hP_real, hQ_real, hs_eq, hden_eq]
        have hne : δ + s ≠ 0 := hden_pos.ne'
        field_simp
        ring
      have hM1_sdiff : ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2 = s * (G.maxDegree : ℝ) ^ 2 := by
        calc ∑ v ∈ Finset.univ \ I, (G.degree v : ℝ) ^ 2
            = ∑ _v ∈ Finset.univ \ I, (G.maxDegree : ℝ) ^ 2 :=
              Finset.sum_congr rfl fun v hv ↦ by rw [hdeg_sdiff v hv]
          _ = s * (G.maxDegree : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
                Finset.card_univ, hcardI, nsmul_eq_mul]
      have hM1_I : ∑ u ∈ I, (G.degree u : ℝ) ^ 2 = δ * s * β := by
        rw [hPQ_union, Finset.sum_union hdisjPQ]
        have hsqP : ∑ x ∈ P, (G.degree x : ℝ) ^ 2 = (#P : ℝ) * s ^ 2 := by
          calc ∑ x ∈ P, (G.degree x : ℝ) ^ 2
              = ∑ _x ∈ P, s ^ 2 := Finset.sum_congr rfl fun x hx ↦ by
                  have hx' := (Finset.mem_filter.mp hx).2
                  simp [s, s_nat, hx']
            _ = (#P : ℝ) * s ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        have hsqQ : ∑ y ∈ Q, (G.degree y : ℝ) ^ 2 = (#Q : ℝ) * δ ^ 2 := by
          calc ∑ y ∈ Q, (G.degree y : ℝ) ^ 2
              = ∑ _y ∈ Q, δ ^ 2 := Finset.sum_congr rfl fun y hy ↦ by
                  have hy' := (Finset.mem_filter.mp hy).2
                  simp [δ, hy']
            _ = (#Q : ℝ) * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsqP, hsqQ]
        change (#P : ℝ) * s ^ 2 + (#Q : ℝ) * δ ^ 2 = δ * s * β
        rw [hP_real, hQ_real, hs_eq, hden_eq]
        have hne : δ + s ≠ 0 := hden_pos.ne'
        field_simp
        ring
      rw [firstZagrebIndex_split_sdiff G I, hM1_sdiff, hM1_I, hs_eq, hden_eq, hedges_real]
      change s * (G.maxDegree : ℝ) ^ 2 + δ * s * β =
        s * (G.maxDegree : ℝ) ^ 2 +
          (2 * δ * s * β / (δ + s) * (δ + s)) ^ 2 / (4 * δ * s * β)
      have hne_den : δ + s ≠ 0 := hden_pos.ne'
      have hne_δ : δ ≠ 0 := hδ_pos.ne'
      have hne_s : s ≠ 0 := hs_pos.ne'
      have hne_β : β ≠ 0 := hβ_pos_r.ne'
      field_simp
      ring

end GlobalZagrebBound

/-! ### 4. Denominator-Discrepancy Counterexample and Intended-Domain Benchmark Witnesses -/

section CounterexampleAndWitnesses

private lemma minDegree_pathGraph_five : (SimpleGraph.pathGraph 5).minDegree = 1 := by
  decide

private lemma maxDegree_pathGraph_five : (SimpleGraph.pathGraph 5).maxDegree = 2 := by
  decide

private lemma card_edgeFinset_pathGraph_five : #(SimpleGraph.pathGraph 5).edgeFinset = 4 := by
  decide

private lemma isIndepSet_even_pathGraph_five :
    (SimpleGraph.pathGraph 5).IsIndepSet (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide

private lemma card_le_three_of_isIndepSet_pathGraph_five {S : Finset (Fin 5)}
    (hS : (SimpleGraph.pathGraph 5).IsIndepSet (S : Set (Fin 5))) : #S ≤ 3 := by
  have h01 : #(S ∩ {0, 1}) ≤ 1 := by
    by_contra hgt
    have hle : #(S ∩ {0, 1}) ≤ #({0, 1} : Finset (Fin 5)) :=
      Finset.card_le_card Finset.inter_subset_right
    have hc01 : #({0, 1} : Finset (Fin 5)) = 2 := by decide
    have heq : S ∩ {0, 1} = {0, 1} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have h0 : (0 : Fin 5) ∈ S :=
      (Finset.mem_inter.mp (heq.symm ▸ (by decide : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5))))).1
    have h1 : (1 : Fin 5) ∈ S :=
      (Finset.mem_inter.mp (heq.symm ▸ (by decide : (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5))))).1
    exact hS h0 h1 (by decide) (by decide)
  have h23 : #(S ∩ {2, 3}) ≤ 1 := by
    by_contra hgt
    have hle : #(S ∩ {2, 3}) ≤ #({2, 3} : Finset (Fin 5)) :=
      Finset.card_le_card Finset.inter_subset_right
    have hc23 : #({2, 3} : Finset (Fin 5)) = 2 := by decide
    have heq : S ∩ {2, 3} = {2, 3} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have h2 : (2 : Fin 5) ∈ S :=
      (Finset.mem_inter.mp (heq.symm ▸ (by decide : (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5))))).1
    have h3 : (3 : Fin 5) ∈ S :=
      (Finset.mem_inter.mp (heq.symm ▸ (by decide : (3 : Fin 5) ∈ ({2, 3} : Finset (Fin 5))))).1
    exact hS h2 h3 (by decide) (by decide)
  have h4 : #(S ∩ {4}) ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hcov : S ⊆ (S ∩ {0, 1}) ∪ ((S ∩ {2, 3}) ∪ (S ∩ {4})) := by
    intro x hx
    fin_cases x <;> simp_all
  have hcard_union :
      #((S ∩ {0, 1}) ∪ ((S ∩ {2, 3}) ∪ (S ∩ {4}))) ≤
        #(S ∩ {0, 1}) + (#(S ∩ {2, 3}) + #(S ∩ {4})) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hle_S := (Finset.card_le_card hcov).trans hcard_union
  omega

private lemma indepNum_pathGraph_five : (SimpleGraph.pathGraph 5).indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (SimpleGraph.pathGraph 5).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact card_le_three_of_isIndepSet_pathGraph_five hS.isIndepSet
  · have hc : #({0, 2, 4} : Finset (Fin 5)) = 3 := by decide
    exact hc ▸ isIndepSet_even_pathGraph_five.card_le_indepNum

private lemma firstZagrebIndex_pathGraph_five :
    (SimpleGraph.pathGraph 5).firstZagrebIndex = 14 := by
  have hd0 : (SimpleGraph.pathGraph 5).degree 0 = 1 := by decide
  have hd1 : (SimpleGraph.pathGraph 5).degree 1 = 2 := by decide
  have hd2 : (SimpleGraph.pathGraph 5).degree 2 = 2 := by decide
  have hd3 : (SimpleGraph.pathGraph 5).degree 3 = 2 := by decide
  have hd4 : (SimpleGraph.pathGraph 5).degree 4 = 1 := by decide
  rw [(SimpleGraph.pathGraph 5).firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_five,
    hd0, hd1, hd2, hd3, hd4]
  norm_num

/-- **Counterexample on `SimpleGraph.pathGraph 5` ($P_5$) to the $\delta + n - \delta$
denominator**: $P_5$ satisfies `1 ≤ G.minDegree` (`δ = 1`, `Δ = 2`, `e = 4`, `β = 3`), achieves
equality `G.firstZagrebIndex = 14` in `firstZagrebIndex_le_bound`, and is not isomorphic to
`completeBipartiteGraph (Fin 3) (Fin 2)` (which has $6$ edges), yet no subset `I : Finset (Fin 5)`
satisfies `(#(I.filter fun y ↦ G.degree y = G.minDegree) : ℝ) = (n - β) * β / (δ + n - δ)` because
`(5 - 3) * 3 / (1 + 5 - 1) = 6 / 5` is not an integer. -/
theorem theorem3_line62_denominator_counterexample :
    let G := SimpleGraph.pathGraph 5
    1 ≤ G.minDegree ∧
      G.minDegree = 1 ∧
      G.maxDegree = 2 ∧
      #G.edgeFinset = 4 ∧
      G.indepNum = 3 ∧
      G.firstZagrebIndex = 14 ∧
      G.firstZagrebIndex =
        ((Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ))) ^ 2 /
            (4 * (G.minDegree : ℝ) *
              ((Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ)) ∧
      IsEmpty
        (G ≃g completeBipartiteGraph (Fin G.indepNum)
          (Fin (Fintype.card (Fin 5) - G.indepNum))) ∧
      ¬ ∃ I : Finset (Fin 5),
        #I = G.indepNum ∧
          (#(I.filter fun y ↦ G.degree y = G.minDegree) : ℝ) =
            ((Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ) /
              ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (G.minDegree : ℝ)) := by
  dsimp only
  refine ⟨by rw [minDegree_pathGraph_five], minDegree_pathGraph_five, maxDegree_pathGraph_five,
    card_edgeFinset_pathGraph_five, indepNum_pathGraph_five, firstZagrebIndex_pathGraph_five,
    ?_, ?_, ?_⟩
  · rw [firstZagrebIndex_pathGraph_five, minDegree_pathGraph_five, maxDegree_pathGraph_five,
      card_edgeFinset_pathGraph_five, indepNum_pathGraph_five, Fintype.card_fin]
    norm_num
  · refine ⟨fun e ↦ ?_⟩
    have hiso : Nonempty (SimpleGraph.pathGraph 5 ≃g completeBipartiteGraph (Fin 3) (Fin 2)) := by
      rw [indepNum_pathGraph_five, Fintype.card_fin] at e
      exact ⟨e⟩
    obtain ⟨-, hedges, -, -, -⟩ :=
      invariants_of_iso_completeBipartiteGraph (by omega : 0 < 3) (by omega : 0 < 2) hiso
    rw [card_edgeFinset_pathGraph_five] at hedges
    omega
  · rintro ⟨I, -, hQ⟩
    rw [minDegree_pathGraph_five, indepNum_pathGraph_five, Fintype.card_fin] at hQ
    let k : ℕ := #(I.filter fun y ↦ (SimpleGraph.pathGraph 5).degree y = 1)
    have hk_real : (5 : ℝ) * (k : ℝ) = 6 := by
      change (k : ℝ) = _ at hQ
      norm_num at hQ
      linarith
    have hk_nat : 5 * k = 6 := by exact_mod_cast hk_real
    omega

/-- **Intended-domain benchmark witness (second equality branch) on `SimpleGraph.pathGraph 5`**:
$P_5$ achieves equality in `firstZagrebIndex_le_bound` via the bipartition `I = {0, 2, 4}` and
`Finset.univ \ I = {1, 3}` with `δ = 1 < 2 = n - β`, `P = {2}` (`#P = 1`), and `Q = {0, 4}`
(`#Q = 2`). -/
theorem firstZagrebIndex_eq_bound_pathGraph_five :
    let G := SimpleGraph.pathGraph 5
    let I : Finset (Fin 5) := {0, 2, 4}
    let P := I.filter fun x ↦ G.degree x = Fintype.card (Fin 5) - G.indepNum
    let Q := I.filter fun y ↦ G.degree y = G.minDegree
    1 ≤ G.minDegree ∧
      G.firstZagrebIndex =
        ((Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ))) ^ 2 /
            (4 * (G.minDegree : ℝ) *
              ((Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ)) ∧
      G.IsBipartiteWith (I : Set (Fin 5)) ((Finset.univ \ I : Finset (Fin 5)) : Set (Fin 5)) ∧
      #I = G.indepNum ∧
      G.minDegree < Fintype.card (Fin 5) - G.indepNum ∧
      (∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree) ∧
      I = P ∪ Q ∧
      #P = 1 ∧
      #Q = 2 ∧
      (#P : ℝ) =
        (G.minDegree : ℝ) * (G.indepNum : ℝ) /
          ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) ∧
      (#Q : ℝ) =
        ((Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ) /
          ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (G.indepNum : ℝ)) := by
  dsimp only
  have hbip : (SimpleGraph.pathGraph 5).IsBipartiteWith
      (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))
      ((Finset.univ \ ({0, 2, 4} : Finset (Fin 5)) : Finset (Fin 5)) : Set (Fin 5)) := by
    refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, fun u v huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]
  have hP_card :
      #(({0, 2, 4} : Finset (Fin 5)).filter fun x ↦
          (SimpleGraph.pathGraph 5).degree x =
            Fintype.card (Fin 5) - (SimpleGraph.pathGraph 5).indepNum) = 1 := by
    rw [indepNum_pathGraph_five, Fintype.card_fin]
    decide
  have hQ_card :
      #(({0, 2, 4} : Finset (Fin 5)).filter fun y ↦
          (SimpleGraph.pathGraph 5).degree y = (SimpleGraph.pathGraph 5).minDegree) = 2 := by
    rw [minDegree_pathGraph_five]
    decide
  have hPQ :
      ({0, 2, 4} : Finset (Fin 5)) =
        (({0, 2, 4} : Finset (Fin 5)).filter fun x ↦
            (SimpleGraph.pathGraph 5).degree x =
              Fintype.card (Fin 5) - (SimpleGraph.pathGraph 5).indepNum) ∪
          (({0, 2, 4} : Finset (Fin 5)).filter fun y ↦
            (SimpleGraph.pathGraph 5).degree y = (SimpleGraph.pathGraph 5).minDegree) := by
    rw [indepNum_pathGraph_five, minDegree_pathGraph_five, Fintype.card_fin]
    decide
  have hdeg_compl :
      ∀ v ∈ Finset.univ \ ({0, 2, 4} : Finset (Fin 5)),
        (SimpleGraph.pathGraph 5).degree v = (SimpleGraph.pathGraph 5).maxDegree := by
    rw [maxDegree_pathGraph_five]
    decide
  refine ⟨by rw [minDegree_pathGraph_five], ?_, hbip, ?_, ?_, hdeg_compl, hPQ, hP_card, hQ_card,
    ?_, ?_⟩
  · rw [firstZagrebIndex_pathGraph_five, minDegree_pathGraph_five, maxDegree_pathGraph_five,
      card_edgeFinset_pathGraph_five, indepNum_pathGraph_five, Fintype.card_fin]
    norm_num
  · rw [indepNum_pathGraph_five]
    decide
  · rw [minDegree_pathGraph_five, indepNum_pathGraph_five, Fintype.card_fin]
    omega
  · rw [hP_card, minDegree_pathGraph_five, indepNum_pathGraph_five, Fintype.card_fin]
    norm_num
  · rw [hQ_card, minDegree_pathGraph_five, indepNum_pathGraph_five, Fintype.card_fin]
    norm_num

@[instance_reducible]
private def decidableRelCompleteBipartiteGraph (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) (by simp)

private lemma firstZagrebIndex_eq_bound_completeBipartiteGraph_three_two
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 2)).Adj] :
    let G := completeBipartiteGraph (Fin 3) (Fin 2)
    1 ≤ G.minDegree ∧
      G.minDegree = 2 ∧
      G.maxDegree = 3 ∧
      #G.edgeFinset = 6 ∧
      G.indepNum = 3 ∧
      G.firstZagrebIndex = 30 ∧
      Nonempty
        (G ≃g completeBipartiteGraph (Fin G.indepNum)
          (Fin (Fintype.card (Fin 3 ⊕ Fin 2) - G.indepNum))) ∧
      G.firstZagrebIndex =
        ((Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (G.indepNum : ℝ)) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) +
                (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (G.indepNum : ℝ))) ^ 2 /
            (4 * (G.minDegree : ℝ) *
              ((Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ)) := by
  dsimp only
  let G := completeBipartiteGraph (Fin 3) (Fin 2)
  obtain ⟨hcard, hedges, hmin, hmax, hβ⟩ :=
    invariants_of_iso_completeBipartiteGraph (G := G) (by omega : 0 < 3) (by omega : 0 < 2)
      ⟨SimpleGraph.Iso.refl⟩
  have hmin2 : G.minDegree = 2 := by rw [hmin]; omega
  have hmax3 : G.maxDegree = 3 := by rw [hmax]; omega
  have hedges6 : #G.edgeFinset = 6 := by rw [hedges]
  have hβ3 : G.indepNum = 3 := by rw [hβ]; omega
  have hδ : 1 ≤ G.minDegree := by omega
  have hiso :
      Nonempty
        (G ≃g completeBipartiteGraph (Fin G.indepNum)
          (Fin (Fintype.card (Fin 3 ⊕ Fin 2) - G.indepNum))) :=
    ⟨SimpleGraph.completeBipartiteGraphCongr (finCongr hβ3.symm)
      (finCongr (by rw [hcard, hβ3]))⟩
  have heq_bound := (firstZagrebIndex_eq_bound_iff hδ).mpr (Or.inl hiso)
  have hM1 : G.firstZagrebIndex = 30 := by
    rw [heq_bound, hcard, hβ3, hmin2, hmax3, hedges6]
    norm_num
  exact ⟨hδ, hmin2, hmax3, hedges6, hβ3, hM1, hiso, heq_bound⟩

/-- **Intended-domain benchmark witness (first equality branch) on
`completeBipartiteGraph (Fin 3) (Fin 2)` ($K_{3, 2}$)**: equipping $K_{3, 2}$ with its canonical
decidable adjacency relation, `1 ≤ G.minDegree` (`δ = 2`, `Δ = 3`, `e = 6`, `β = 3`),
`G.firstZagrebIndex = 30`, `G` is isomorphic to
`completeBipartiteGraph (Fin G.indepNum) (Fin (Fintype.card (Fin 3 ⊕ Fin 2) - G.indepNum))`, and
`G` achieves equality in `firstZagrebIndex_le_bound`. -/
theorem completeBipartiteGraph_three_two_equality_witness :
    ∃ _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 2)).Adj,
      let G := completeBipartiteGraph (Fin 3) (Fin 2)
      1 ≤ G.minDegree ∧
        G.minDegree = 2 ∧
        G.maxDegree = 3 ∧
        #G.edgeFinset = 6 ∧
        G.indepNum = 3 ∧
        G.firstZagrebIndex = 30 ∧
        Nonempty
          (G ≃g completeBipartiteGraph (Fin G.indepNum)
            (Fin (Fintype.card (Fin 3 ⊕ Fin 2) - G.indepNum))) ∧
        G.firstZagrebIndex =
          ((Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (G.indepNum : ℝ)) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
                ((G.minDegree : ℝ) +
                  (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (G.indepNum : ℝ))) ^ 2 /
              (4 * (G.minDegree : ℝ) *
                ((Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - (G.indepNum : ℝ)) * (G.indepNum : ℝ)) := by
  let inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 2)).Adj :=
    decidableRelCompleteBipartiteGraph (Fin 3) (Fin 2)
  exact ⟨inst, @firstZagrebIndex_eq_bound_completeBipartiteGraph_three_two inst⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2409_02593

end
