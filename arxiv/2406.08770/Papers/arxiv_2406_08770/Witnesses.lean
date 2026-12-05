module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Lower bounds for the total
   (distance) $k$-domination number of a graph", arXiv:2406.08770,
   https://arxiv.org/abs/2406.08770. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08770.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses, Sharpness Families, and Erratum Counterexample

This module provides concrete finite-graph witnesses, sharpness certificates, strict-separation
examples, and the counterexample to the intermediate path-domination claim in Randy Davila,
*Lower bounds for the total (distance) $k$-domination number of a graph* (`arXiv:2406.08770`),
proved under standard Lean axioms:

1. **Diamond graph $K_4 - e$ (`diamondGraph`) and counterexample to `claim:at-most-2k`**:
   explicit construction of $K_4 - s(0, 2)$ on `Fin 4`, connectedness, non-acyclicity,
   $\mathrm{ediam} = \mathrm{diam} = 2$, radius $1$, the diametrical shortest path
   $0 - 1 - 2$ (`diamondPath`), the minimum total $1$-dominating set $\{1, 3\}$ achieving
   $\gamma_1^t = 2$, and the proof (`claim_at_most_2k_counterexample`) that vertex $3 \in \{1, 3\}$
   $1$-dominates all $3 > 2\cdot 1$ vertices of `diamondPath`.
2. **Proof-construction note on `lem:spanning-tree` (`lem_spanning_tree_proof_counterexample`)**:
   explicit witness on $K_3$ with $k = 1$ and minimum total $1$-dominating set $S = \{0, 1\}$
   showing that deleting edges inside $D_1$ produces an empty forest whose arbitrary spanning-tree
   completion `starGraph (2 : Fin 3)` fails to retain $S$ as a total $1$-dominating set.
3. **Simultaneous sharpness on $P_4$**: connectedness, tree structure, $\mathrm{diam}(P_4) = 3$,
   $\mathrm{rad}(P_4) = 2$, $\gamma_1^t(P_4) = 2 = \mathrm{sub}_1^t(P_4)$, and
   $\Delta_1(P_4) = 2$, showing $(P_4, k = 1)$ attains equality simultaneously in the sub-total
   domination, order-degree, diameter, and radius lower bounds, together with
   $\mathrm{sub}_2^t(P_4) = 2 = \gamma_2^t(P_4)$ for $k = 2 > 1$ and a negative domination
   witness.
4. **Spanning-subgraph and spanning-tree equality**: $P_4 < K_4 - e$ with
   $\gamma_k^t(P_4) = \gamma_k^t(K_4 - e) = 2$ for $k = 1, 2$.
5. **Higher-cardinality sharpness and separation ($P_5$, $P_6$)**: $\mathrm{sub}_1^t(P_5) =
   \gamma_1^t(P_5) = 3$ and the strict separation $3 = \mathrm{sub}_1^t(P_6) < \gamma_1^t(P_6) = 4$.

## Main declarations

- `Papers.arxiv_2406_08770.diamondGraph`, `diamondGraph_def`, `diamondGraph_adj`,
  `diamondGraph_connected`, `diamondGraph_ediam`, `diamondGraph_diam`, `diamondGraph_radius`,
  `diamondGraph_not_isTree`, `diamondPath`, `isTotalDistDominatingSet_diamondGraph_one`,
  `totalDistDomNum_diamondGraph_one`, `totalDistDomNum_diamondGraph_two`,
  `claim_at_most_2k_counterexample`, `lem_spanning_tree_proof_counterexample`.
- `Papers.arxiv_2406_08770.pathGraph_four_connected`, `pathGraph_four_isTree`,
  `pathGraph_four_ediam`, `pathGraph_four_diam`, `pathGraph_four_radius`,
  `pathGraph_four_radius_toNat`, `isTotalDistDominatingSet_one_pathGraph_four`,
  `not_isTotalDistDominatingSet_one_pathGraph_four_zero_one`,
  `totalDistDomNum_pathGraph_four_one`, `subTotalDistDomNum_pathGraph_four_one`,
  `subTotalDistDomNum_pathGraph_four_two`, `pathGraph_four_simultaneous_sharpness_one`.
- `Papers.arxiv_2406_08770.pathGraph_four_le_diamondGraph`, `pathGraph_four_lt_diamondGraph`,
  `diamondGraph_spanning_tree_witness_one`, `diamondGraph_spanning_tree_witness_two`.
- `Papers.arxiv_2406_08770.totalDistDomNum_pathGraph_five_one`,
  `subTotalDistDomNum_pathGraph_five_one`, `totalDistDomNum_pathGraph_six_one`,
  `subTotalDistDomNum_pathGraph_six_one`, `pathGraph_six_sub_domination_strict_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.08770`):
- `\label{prop:basic}`, `\label{lem:spanning-tree}`: witnessed on $P_4 < K_4 - e$; proof-step
  witness `lem_spanning_tree_proof_counterexample` on $K_3$.
- `\label{thm:sub-domination}`,
  `\label{thm:radius}`: sharpness and separation witnesses on $P_4, P_5, P_6$.
- `\label{claim:at-most-2k}` (L353--358): `claim_at_most_2k_counterexample`.

## Formalization Notes

- **`\label{lem:spanning-tree}` proof construction (`arXiv:2406.08770`, Section 2, L259--274)**:
  For $i \in [k]$, $D_i = \{v : d_G(v, S \setminus \{v\}) = i\}$, the proof defines $F$ by
  retaining one edge from each $v \in D_i$ to $D_{i-1}$ and deleting all edges within each $D_i$,
  leaving $D_0$ undefined and removing edges inside $S \cap D_1$. On $K_3$ with $k = 1$ and
  $\gamma_1^t$-set $S = \{0, 1\}$, $D_1 = V(K_3)$, so $F = \bot$, and the spanning-tree
  completion `starGraph (2 : Fin 3)` fails to preserve $d_G(v, S \setminus \{v\})$ or total
  $1$-domination by $S$ (`lem_spanning_tree_proof_counterexample`). The lemma statement itself
  holds and is proved unconditionally via a distance-to-$S$ BFS forest and lifted $S$-forest.
- **`\label{claim:at-most-2k}` (`arXiv:2406.08770`, Section 3, L353--358)**: In the proof of the
  diameter lower bound, Claim `claim:at-most-2k` asserts that in any connected graph $G$, any
  vertex $q$ of a $\gamma_k^t$-set $S$ $k$-dominates at most $2k$ vertices of a diametrical
  shortest path $P$. The argument constructs an alternate $(u_i, u_j)$-walk $P''$ of length at
  most $2k$ passing through $q$ and infers that $q$ $k$-dominates at most $2k$ vertices on the
  subpath $P'$ of $P$, overlooking that $q$ may lie outside $V(P')$ when $G$ is not a tree. On
  `diamondGraph` ($K_4 - s(0, 2)$) with $k = 1$, $S = \{1, 3\}$ is a $\gamma_1^t$-set,
  $0 - 1 - 2$ is a diametrical shortest path of length $2$, and $q = 3 \in S$ $1$-dominates all
  $3 > 2k$ vertices $\{0, 1, 2\}$ of $P$. The diameter lower bound itself holds for all
  connected graphs via the spanning-tree reduction (`lem:spanning-tree`) combined with
  `SimpleGraph.IsTree.card_distDom_support_le_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2406_08770

/-! ### 1. The Diamond Graph and Counterexample for `claim:at-most-2k` -/

section DiamondGraph

/-- The diamond graph $K_4 - s(0, 2)$ on `Fin 4`: the complete graph with the single edge
between `0` and `2` deleted. -/
def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}

/-- Definitional unfolding of `diamondGraph`. -/
lemma diamondGraph_def :
    diamondGraph = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)} := rfl

/-- Adjacency characterization in `diamondGraph`: distinct vertices other than the pair
`{0, 2}` are adjacent. -/
@[simp]
lemma diamondGraph_adj {u v : Fin 4} :
    diamondGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 2) := by
  rw [diamondGraph_def, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]

/-- Computable decidability of adjacency in `diamondGraph`. -/
instance decidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ diamondGraph_adj

private lemma diamondGraph_edist_one_le (u : Fin 4) : diamondGraph.edist u 1 ≤ 1 := by
  by_cases hu : u = 1
  · subst hu; simp
  · have hadj : diamondGraph.Adj u 1 := by fin_cases u <;> simp at hu ⊢
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le

/-- `diamondGraph` is connected. -/
theorem diamondGraph_connected : diamondGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h1 : ∀ w : Fin 4, diamondGraph.Reachable w 1 := fun w ↦ by
    by_cases hw : w = 1
    · subst hw; exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by fin_cases w <;> simp at hw ⊢)
  exact (h1 u).trans (h1 v).symm

private lemma diamondGraph_edist_zero_two : diamondGraph.edist 0 2 = 2 := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨by decide, by simp, ⟨1, ?_⟩⟩
  rw [SimpleGraph.mem_commonNeighbors]
  simp

/-- The extended diameter of `diamondGraph` is `2`. -/
theorem diamondGraph_ediam : diamondGraph.ediam = 2 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    calc diamondGraph.edist u v
        ≤ diamondGraph.edist u 1 + diamondGraph.edist 1 v := SimpleGraph.edist_triangle
      _ = diamondGraph.edist u 1 + diamondGraph.edist v 1 := by
          rw [SimpleGraph.edist_comm (u := 1) (v := v)]
      _ ≤ 1 + 1 := add_le_add (diamondGraph_edist_one_le u) (diamondGraph_edist_one_le v)
      _ = 2 := by norm_num
  · calc (2 : ℕ∞) = diamondGraph.edist 0 2 := diamondGraph_edist_zero_two.symm
      _ ≤ diamondGraph.ediam := SimpleGraph.edist_le_ediam

/-- The diameter of `diamondGraph` is `2`. -/
theorem diamondGraph_diam : diamondGraph.diam = 2 := by
  have hcoe : (diamondGraph.diam : ℕ∞) = diamondGraph.ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr (by rw [diamondGraph_ediam]; decide)
  rw [diamondGraph_ediam] at hcoe
  exact Nat.cast_injective hcoe

/-- The radius of `diamondGraph` is `1`. -/
theorem diamondGraph_radius : diamondGraph.radius = 1 := by
  refine le_antisymm ?_ ?_
  · refine (SimpleGraph.radius_le_eccent (u := (1 : Fin 4))).trans ?_
    rw [SimpleGraph.eccent_le_one_iff]
    intro v hv
    fin_cases v <;> simp at hv ⊢
  · rw [Order.one_le_iff_ne_zero]
    exact diamondGraph.radius_ne_zero_of_nontrivial

/-- The integer-valued radius of `diamondGraph` is `1`. -/
theorem diamondGraph_radius_toNat : diamondGraph.radius.toNat = 1 := by
  rw [diamondGraph_radius]
  rfl

/-- `diamondGraph` is not a tree (it contains the triangle `0 - 1 - 3 - 0`). -/
theorem diamondGraph_not_isTree : ¬ diamondGraph.IsTree := by
  intro htree
  let c : diamondGraph.Walk (0 : Fin 4) 0 :=
    .cons (v := (1 : Fin 4)) (by simp)
      (.cons (v := (3 : Fin 4)) (by simp)
        (.cons (v := (0 : Fin 4)) (by simp) .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    simp [c]
  exact htree.isAcyclic c hc

/-- The diametrical shortest walk `0 - 1 - 2` in `diamondGraph`. -/
def diamondPath : diamondGraph.Walk (0 : Fin 4) 2 :=
  SimpleGraph.Walk.cons (v := (1 : Fin 4)) (by simp)
    (SimpleGraph.Walk.cons (v := (2 : Fin 4)) (by simp) SimpleGraph.Walk.nil)

/-- `diamondPath` has length `2`. -/
@[simp]
lemma diamondPath_length : diamondPath.length = 2 := rfl

/-- The vertex support of `diamondPath` is `[0, 1, 2]`. -/
@[simp]
lemma diamondPath_support : diamondPath.support = [0, 1, 2] := rfl

/-- `diamondPath` is a simple path. -/
lemma diamondPath_isPath : diamondPath.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, diamondPath_support]
  decide

/-- The pair `{1, 3}` is a total distance `1`-dominating set of `diamondGraph`. -/
theorem isTotalDistDominatingSet_diamondGraph_one :
    diamondGraph.IsTotalDistDominatingSet 1 ({1, 3} : Set (Fin 4)) := by
  rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨3, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩

/-- The total distance `1`-domination number of `diamondGraph` is `2`. -/
theorem totalDistDomNum_diamondGraph_one : diamondGraph.totalDistDomNum 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have hS : diamondGraph.IsTotalDistDominatingSet 1
        (({(1 : Fin 4), 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using isTotalDistDominatingSet_diamondGraph_one
    exact (SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet hS).trans_eq (by decide)
  · exact SimpleGraph.two_le_totalDistDomNum_of_nonempty
      isTotalDistDominatingSet_diamondGraph_one.hasNoIsolatedVertices_graphPower

/-- The total distance `2`-domination number of `diamondGraph` is `2`. -/
theorem totalDistDomNum_diamondGraph_two : diamondGraph.totalDistDomNum 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hS2 : diamondGraph.IsTotalDistDominatingSet 2
        (({(1 : Fin 4), 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      have hS1 : diamondGraph.IsTotalDistDominatingSet 1
          (({(1 : Fin 4), 3} : Finset (Fin 4)) : Set (Fin 4)) := by
        simpa using isTotalDistDominatingSet_diamondGraph_one
      exact hS1.mono_k (by decide)
    exact (SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet hS2).trans_eq (by decide)
  · exact SimpleGraph.two_le_totalDistDomNum_of_nonempty
      ((PaperLib.SimpleGraph.HasNoIsolatedVertices.connected
        diamondGraph_connected).graphPower_of_one_le (by decide))

/-- Counterexample on `diamondGraph` showing that in a non-tree connected graph, a vertex `q` of
a minimum total distance `k`-dominating set `S` can `k`-dominate strictly more than `2 * k`
vertices along a diametrical shortest path `p`: here `k = 1`, `S = {1, 3}`, `p = 0 - 1 - 2`,
`q = 3 ∈ S`, and `Q = {0, 1, 2}` has cardinality `3 > 2 * 1`. -/
theorem claim_at_most_2k_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V) (_ : G.Connected)
      (k : ℕ) (_ : 1 ≤ k) (u v : V) (p : G.Walk u v),
      p.IsPath ∧ p.length = G.dist u v ∧ p.length = G.diam ∧
        G.eccent u = G.ediam ∧ G.eccent v = G.ediam ∧
        ∃ S : Finset V,
          G.IsTotalDistDominatingSet k (S : Set V) ∧ S.card = G.totalDistDomNum k ∧
            ∃ q ∈ S, ∃ Q : Finset V,
              (∀ w ∈ Q, w ∈ p.support) ∧
              (∀ w ∈ Q, 1 ≤ G.dist q w ∧ G.dist q w ≤ k) ∧
              2 * k < Q.card := by
  have hdist02 : diamondGraph.dist 0 2 = 2 := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [(diamondGraph_connected 0 2).coe_dist_eq_edist, diamondGraph_edist_zero_two]
    rfl
  have hecc0 : diamondGraph.eccent 0 = diamondGraph.ediam := by
    refine le_antisymm SimpleGraph.eccent_le_ediam ?_
    rw [diamondGraph_ediam, ← diamondGraph_edist_zero_two]
    exact SimpleGraph.edist_le_eccent
  have hecc2 : diamondGraph.eccent 2 = diamondGraph.ediam := by
    refine le_antisymm SimpleGraph.eccent_le_ediam ?_
    rw [diamondGraph_ediam, ← diamondGraph_edist_zero_two, SimpleGraph.edist_comm]
    exact SimpleGraph.edist_le_eccent
  refine ⟨Fin 4, inferInstance, inferInstance, diamondGraph, diamondGraph_connected,
    1, le_rfl, 0, 2, diamondPath, diamondPath_isPath,
    diamondPath_length.trans hdist02.symm, diamondPath_length.trans diamondGraph_diam.symm,
    hecc0, hecc2, {1, 3}, ?_, ?_, 3, by simp, {0, 1, 2}, ?_, ?_, by decide⟩
  · simpa using isTotalDistDominatingSet_diamondGraph_one
  · rw [totalDistDomNum_diamondGraph_one]
    decide
  · intro w hw
    rw [diamondPath_support]
    fin_cases w <;> simp at hw ⊢
  · intro w hw
    have hadj : diamondGraph.Adj 3 w := by
      fin_cases w <;> simp at hw ⊢
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    exact ⟨le_rfl, le_rfl⟩

/-- Witness on $K_3$ showing why the edge-deletion construction in the proof of
`lem_spanning_tree` requires care inside $D_1$: for `G = (⊤ : SimpleGraph (Fin 3))`, `k = 1`,
and `S = {0, 1}`, `S` is a minimum total distance `1`-dominating set of `G` and every vertex
`v : Fin 3` satisfies `G.edistToSet v (S \ {v}) = 1` (so `D₁ = Set.univ`, forcing the
all-within-`Dᵢ` deletion step to leave only `⊥` and allowing the spanning-tree completion
`T := SimpleGraph.starGraph 2 ≤ G`, where `S` fails to be total `1`-dominating). -/
theorem lem_spanning_tree_proof_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := {0, 1}
    let T : SimpleGraph (Fin 3) := SimpleGraph.starGraph 2
    G.Connected ∧
      G.IsTotalDistDominatingSet 1 (S : Set (Fin 3)) ∧
      S.card = G.totalDistDomNum 1 ∧
      (∀ v : Fin 3, G.edistToSet v ((S : Set (Fin 3)) \ {v}) = 1) ∧
      T ≤ G ∧ T.IsTree ∧
      ¬ T.IsTotalDistDominatingSet 1 (S : Set (Fin 3)) := by
  intro G S T
  have hS_dom : G.IsTotalDistDominatingSet 1 (S : Set (Fin 3)) := by
    rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
    intro v
    fin_cases v
    · exact ⟨1, by simp [S], by decide⟩
    · exact ⟨0, by simp [S], by decide⟩
    · exact ⟨0, by simp [S], by decide⟩
  have hG_num : G.totalDistDomNum 1 = 2 := SimpleGraph.totalDistDomNum_top le_rfl
  refine ⟨SimpleGraph.connected_top, hS_dom, by rw [hG_num]; decide, ?_, le_top,
    SimpleGraph.isTree_starGraph 2, ?_⟩
  · intro v
    refine le_antisymm ?_ ?_
    · fin_cases v
      · calc
          G.edistToSet 0 ((S : Set (Fin 3)) \ {0}) ≤ G.edist 0 1 :=
            SimpleGraph.edistToSet_le_of_mem (by simp [S])
          _ = 1 := SimpleGraph.edist_top_of_ne (by decide)
      · calc
          G.edistToSet 1 ((S : Set (Fin 3)) \ {1}) ≤ G.edist 1 0 :=
            SimpleGraph.edistToSet_le_of_mem (by simp [S])
          _ = 1 := SimpleGraph.edist_top_of_ne (by decide)
      · calc
          G.edistToSet 2 ((S : Set (Fin 3)) \ {2}) ≤ G.edist 2 0 :=
            SimpleGraph.edistToSet_le_of_mem (by simp [S])
          _ = 1 := SimpleGraph.edist_top_of_ne (by decide)
    · rw [SimpleGraph.le_edistToSet_iff]
      intro u hu
      have hne : v ≠ u := fun h ↦ hu.2 h.symm
      rw [SimpleGraph.edist_top_of_ne hne]
  · intro hT_dom
    rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
      at hT_dom
    obtain ⟨u, hu, hadj⟩ := hT_dom 0
    have hmem : u ∈ S := Finset.mem_coe.mp hu
    rcases (Finset.mem_insert.mp hmem) with rfl | hmem1
    · exact T.loopless.irrefl 0 hadj
    · have hu1 : u = 1 := Finset.mem_singleton.mp hmem1
      subst hu1
      simp [T, SimpleGraph.starGraph_adj] at hadj

end DiamondGraph

/-! ### 2. Path Graph $P_4$: Simultaneous Sharpness and $k = 2$ Witness -/

section PathFour

/-- `SimpleGraph.pathGraph 4` is connected. -/
theorem pathGraph_four_connected : (SimpleGraph.pathGraph 4).Connected :=
  SimpleGraph.connected_pathGraph.mpr (by decide)

/-- `SimpleGraph.pathGraph 4` is a tree. -/
theorem pathGraph_four_isTree : (SimpleGraph.pathGraph 4).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by decide)

/-- The extended diameter of `SimpleGraph.pathGraph 4` is `3`. -/
theorem pathGraph_four_ediam : (SimpleGraph.pathGraph 4).ediam = 3 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [SimpleGraph.edist_pathGraph]
    fin_cases u <;> fin_cases v <;> decide
  · calc (3 : ℕ∞) = (SimpleGraph.pathGraph 4).edist 0 3 := by simp [SimpleGraph.edist_pathGraph]
      _ ≤ (SimpleGraph.pathGraph 4).ediam := SimpleGraph.edist_le_ediam

/-- The diameter of `SimpleGraph.pathGraph 4` is `3`. -/
theorem pathGraph_four_diam : (SimpleGraph.pathGraph 4).diam = 3 := by
  have hcoe : ((SimpleGraph.pathGraph 4).diam : ℕ∞) = (SimpleGraph.pathGraph 4).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr (by rw [pathGraph_four_ediam]; decide)
  rw [pathGraph_four_ediam] at hcoe
  exact Nat.cast_injective hcoe

/-- The extended radius of `SimpleGraph.pathGraph 4` is `2`. -/
theorem pathGraph_four_radius : (SimpleGraph.pathGraph 4).radius = 2 := by
  refine le_antisymm ?_ ?_
  · refine (SimpleGraph.radius_le_eccent (u := (1 : Fin 4))).trans ?_
    rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [SimpleGraph.edist_pathGraph]
    fin_cases v <;> decide
  · rw [SimpleGraph.radius_eq_iInf_iSup_edist]
    refine le_iInf fun u ↦ ?_
    fin_cases u
    · calc (2 : ℕ∞) ≤ (SimpleGraph.pathGraph 4).edist 0 3 := by
            rw [SimpleGraph.edist_pathGraph]; decide
        _ ≤ ⨆ v, (SimpleGraph.pathGraph 4).edist 0 v := le_iSup _ 3
    · calc (2 : ℕ∞) ≤ (SimpleGraph.pathGraph 4).edist 1 3 := by
            rw [SimpleGraph.edist_pathGraph]; decide
        _ ≤ ⨆ v, (SimpleGraph.pathGraph 4).edist 1 v := le_iSup _ 3
    · calc (2 : ℕ∞) ≤ (SimpleGraph.pathGraph 4).edist 2 0 := by
            rw [SimpleGraph.edist_pathGraph]; decide
        _ ≤ ⨆ v, (SimpleGraph.pathGraph 4).edist 2 v := le_iSup _ 0
    · calc (2 : ℕ∞) ≤ (SimpleGraph.pathGraph 4).edist 3 0 := by
            rw [SimpleGraph.edist_pathGraph]; decide
        _ ≤ ⨆ v, (SimpleGraph.pathGraph 4).edist 3 v := le_iSup _ 0

/-- The integer-valued radius of `SimpleGraph.pathGraph 4` is `2`. -/
theorem pathGraph_four_radius_toNat : (SimpleGraph.pathGraph 4).radius.toNat = 2 := by
  rw [pathGraph_four_radius]
  rfl

/-- On `SimpleGraph.pathGraph 4`, `{1, 2}` is a total distance `1`-dominating set. -/
theorem isTotalDistDominatingSet_one_pathGraph_four :
    (SimpleGraph.pathGraph 4).IsTotalDistDominatingSet 1 ({1, 2} : Set (Fin 4)) := by
  rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨2, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨2, by simp, by simp [SimpleGraph.pathGraph_adj]⟩

/-- Negative witness: `{0, 1}` is not a total distance `1`-dominating set of `pathGraph 4`, as
vertex `3` has no neighbor in `{0, 1}`. -/
theorem not_isTotalDistDominatingSet_one_pathGraph_four_zero_one :
    ¬ (SimpleGraph.pathGraph 4).IsTotalDistDominatingSet 1 ({0, 1} : Set (Fin 4)) := by
  rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  intro h
  obtain ⟨u, hu, hadj⟩ := h 3
  rw [SimpleGraph.pathGraph_adj] at hadj
  fin_cases u <;> simp at hu hadj

/-- The total distance `1`-domination number of `SimpleGraph.pathGraph 4` is `2`. -/
theorem totalDistDomNum_pathGraph_four_one : (SimpleGraph.pathGraph 4).totalDistDomNum 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have hS : (SimpleGraph.pathGraph 4).IsTotalDistDominatingSet 1
        (({(1 : Fin 4), 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using isTotalDistDominatingSet_one_pathGraph_four
    exact (SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet hS).trans_eq (by decide)
  · exact SimpleGraph.two_le_totalDistDomNum_of_nonempty
      isTotalDistDominatingSet_one_pathGraph_four.hasNoIsolatedVertices_graphPower

private lemma relDegree_pathGraph_four_one_le (v : Fin 4) :
    ((SimpleGraph.pathGraph 4).graphPower 1).relDegree v Finset.univ ≤ 2 := by
  classical
  rw [SimpleGraph.relDegree_eq_card_filter]
  have hsub : Finset.univ.filter (((SimpleGraph.pathGraph 4).graphPower 1).Adj v) ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) 3, by omega⟩} : Finset (Fin 4)) := by
    intro w hw
    rw [Finset.mem_filter, SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj] at hw
    rcases hw.2 with h | h
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
      dsimp only
      have hwlt := w.isLt
      omega
    · refine Finset.mem_insert.mpr (Or.inl (Fin.ext ?_))
      dsimp only
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma relDegree_pathGraph_four_one_one :
    ((SimpleGraph.pathGraph 4).graphPower 1).relDegree 1 Finset.univ = 2 := by
  classical
  rw [SimpleGraph.relDegree_eq_card_filter]
  have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 4).graphPower 1).Adj 1) =
      ({0, 2} : Finset (Fin 4)) := by
    ext w
    fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
  rw [hfilt]; decide

private lemma relDegree_pathGraph_four_one_two :
    ((SimpleGraph.pathGraph 4).graphPower 1).relDegree 2 Finset.univ = 2 := by
  classical
  rw [SimpleGraph.relDegree_eq_card_filter]
  have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 4).graphPower 1).Adj 2) =
      ({1, 3} : Finset (Fin 4)) := by
    ext w
    fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
  rw [hfilt]; decide

/-- The maximum `1`-degree of `SimpleGraph.pathGraph 4` is `2`. -/
theorem maxDegree_graphPower_one_pathGraph_four
    [DecidableRel ((SimpleGraph.pathGraph 4).graphPower 1).Adj] :
    ((SimpleGraph.pathGraph 4).graphPower 1).maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
    rw [← SimpleGraph.relDegree_univ]
    exact relDegree_pathGraph_four_one_le v
  · have hle := ((SimpleGraph.pathGraph 4).graphPower 1).degree_le_maxDegree (1 : Fin 4)
    rw [← SimpleGraph.relDegree_univ, relDegree_pathGraph_four_one_one] at hle
    exact hle

/-- The sub-total distance `1`-domination number of `SimpleGraph.pathGraph 4` is `2`. -/
theorem subTotalDistDomNum_pathGraph_four_one :
    subTotalDistDomNum (SimpleGraph.pathGraph 4) 1 = 2 := by
  classical
  have hnoiso : (SimpleGraph.pathGraph 4).HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected pathGraph_four_connected
  refine le_antisymm ?_ ?_
  · have hsum : Fintype.card (Fin 4) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.val < ({(1 : Fin 4), 2} : Finset (Fin 4)).card),
          (SimpleGraph.pathGraph 4).sortedDistDegreeSeqDesc 1 i := by
      have hdeg : Fintype.card (Fin 4) ≤ ∑ v ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)),
          ((SimpleGraph.pathGraph 4).graphPower 1).relDegree v Finset.univ := by
        rw [Finset.sum_pair (by decide), relDegree_pathGraph_four_one_one,
          relDegree_pathGraph_four_one_two, Fintype.card_fin]
      exact hdeg.trans
        ((SimpleGraph.pathGraph 4).sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc 1 {1, 2})
    have hcard2 : ({(1 : Fin 4), 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hcard2] at hsum
    exact subTotalDistDomNum_le_of_le_sum hsum
  · have h1 := one_le_subTotalDistDomNum (G := SimpleGraph.pathGraph 4) (k := 1) le_rfl hnoiso
    by_contra hlt
    have heq1 : subTotalDistDomNum (SimpleGraph.pathGraph 4) 1 = 1 := by omega
    have hsum :=
      card_le_sum_subTotalDistDomNum (G := SimpleGraph.pathGraph 4) (k := 1) le_rfl hnoiso
    rw [heq1] at hsum
    have h4 : 4 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val < 1),
        (SimpleGraph.pathGraph 4).sortedDistDegreeSeqDesc 1 i :=
      (by decide : 4 ≤ Fintype.card (Fin 4)).trans hsum
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val < 1) =
        ({0} : Finset (Fin (Fintype.card (Fin 4)))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hfilt, Finset.sum_singleton, SimpleGraph.sortedDistDegreeSeqDesc_zero_eq_maxDegree,
      maxDegree_graphPower_one_pathGraph_four] at h4
    omega

/-- The sub-total distance `2`-domination number of `SimpleGraph.pathGraph 4` is `2`. -/
theorem subTotalDistDomNum_pathGraph_four_two :
    subTotalDistDomNum (SimpleGraph.pathGraph 4) 2 = 2 := by
  classical
  have hnoiso : (SimpleGraph.pathGraph 4).HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected pathGraph_four_connected
  refine le_antisymm ?_ ?_
  · have hrel1 : ((SimpleGraph.pathGraph 4).graphPower 2).relDegree 1 Finset.univ = 3 := by
      rw [SimpleGraph.relDegree_eq_card_filter]
      have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 4).graphPower 2).Adj 1) =
          ({0, 2, 3} : Finset (Fin 4)) := by
        ext w
        fin_cases w <;> simp [SimpleGraph.graphPower_adj, SimpleGraph.edist_pathGraph]
      rw [hfilt]; decide
    have hrel2 : ((SimpleGraph.pathGraph 4).graphPower 2).relDegree 2 Finset.univ = 3 := by
      rw [SimpleGraph.relDegree_eq_card_filter]
      have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 4).graphPower 2).Adj 2) =
          ({0, 1, 3} : Finset (Fin 4)) := by
        ext w
        fin_cases w <;> simp [SimpleGraph.graphPower_adj, SimpleGraph.edist_pathGraph]
      rw [hfilt]; decide
    have hsum : Fintype.card (Fin 4) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.val < ({(1 : Fin 4), 2} : Finset (Fin 4)).card),
          (SimpleGraph.pathGraph 4).sortedDistDegreeSeqDesc 2 i := by
      have hdeg : Fintype.card (Fin 4) ≤ ∑ v ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)),
          ((SimpleGraph.pathGraph 4).graphPower 2).relDegree v Finset.univ := by
        rw [Finset.sum_pair (by decide), hrel1, hrel2, Fintype.card_fin]
        decide
      exact hdeg.trans
        ((SimpleGraph.pathGraph 4).sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc 2 {1, 2})
    have hcard2 : ({(1 : Fin 4), 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hcard2] at hsum
    exact subTotalDistDomNum_le_of_le_sum hsum
  · have h1 := one_le_subTotalDistDomNum (G := SimpleGraph.pathGraph 4) (k := 2) (by decide) hnoiso
    by_contra hlt
    have heq1 : subTotalDistDomNum (SimpleGraph.pathGraph 4) 2 = 1 := by omega
    have hsum := card_le_sum_subTotalDistDomNum (G := SimpleGraph.pathGraph 4) (k := 2)
      (by decide) hnoiso
    rw [heq1] at hsum
    have h4 : 4 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val < 1),
        (SimpleGraph.pathGraph 4).sortedDistDegreeSeqDesc 2 i :=
      (by decide : 4 ≤ Fintype.card (Fin 4)).trans hsum
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val < 1) =
        ({0} : Finset (Fin (Fintype.card (Fin 4)))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hfilt, Finset.sum_singleton] at h4
    have hzero : (SimpleGraph.pathGraph 4).sortedDistDegreeSeqDesc 2 0 = 3 :=
      SimpleGraph.sortedDistDegreeSeqDesc_pathGraph_four_two_zero
    rw [show (0 : Fin (Fintype.card (Fin 4))) = 0 from rfl] at h4
    have hcoe : (SimpleGraph.pathGraph 4).sortedDistDegreeSeqDesc 2
        (0 : Fin (Fintype.card (Fin 4))) = 3 := by
      simpa [Fintype.card_fin] using hzero
    omega

/-- Simultaneous sharpness on `(pathGraph 4, k = 1)`: `P_4` is a nontrivial finite tree attaining
equality simultaneously in the sub-total domination, order-degree, diameter, and radius lower
bounds (`sub_1^t = n / Δ_1 = (diam + 1) / (2k) = rad / k = γ_1^t = 2`). -/
theorem pathGraph_four_simultaneous_sharpness_one
    [DecidableRel ((SimpleGraph.pathGraph 4).graphPower 1).Adj] :
    (SimpleGraph.pathGraph 4).IsTree ∧
      subTotalDistDomNum (SimpleGraph.pathGraph 4) 1 =
        (SimpleGraph.pathGraph 4).totalDistDomNum 1 ∧
      Fintype.card (Fin 4) =
        (SimpleGraph.pathGraph 4).totalDistDomNum 1 *
          ((SimpleGraph.pathGraph 4).graphPower 1).maxDegree ∧
      (SimpleGraph.pathGraph 4).diam + 1 =
        2 * 1 * (SimpleGraph.pathGraph 4).totalDistDomNum 1 ∧
      (SimpleGraph.pathGraph 4).radius.toNat =
        1 * (SimpleGraph.pathGraph 4).totalDistDomNum 1 := by
  refine ⟨pathGraph_four_isTree, ?_, ?_, ?_, ?_⟩
  · rw [subTotalDistDomNum_pathGraph_four_one, totalDistDomNum_pathGraph_four_one]
  · rw [Fintype.card_fin, totalDistDomNum_pathGraph_four_one,
      maxDegree_graphPower_one_pathGraph_four]
  · rw [pathGraph_four_diam, totalDistDomNum_pathGraph_four_one]
  · rw [pathGraph_four_radius_toNat, totalDistDomNum_pathGraph_four_one]

end PathFour

/-! ### 3. Spanning-Subgraph and Spanning-Tree Witnesses ($P_4 < K_4 - e$) -/

section SpanningTreeWitness

/-- `SimpleGraph.pathGraph 4` is a spanning subgraph of `diamondGraph`. -/
theorem pathGraph_four_le_diamondGraph : SimpleGraph.pathGraph 4 ≤ diamondGraph := by
  intro u v hadj
  rw [diamondGraph_adj]
  rw [SimpleGraph.pathGraph_adj] at hadj
  refine ⟨fun heq ↦ by subst heq; omega, fun heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hadj

/-- `SimpleGraph.pathGraph 4` is a strict spanning subgraph of `diamondGraph`. -/
theorem pathGraph_four_lt_diamondGraph : SimpleGraph.pathGraph 4 < diamondGraph := by
  refine lt_of_le_of_ne pathGraph_four_le_diamondGraph fun heq ↦ ?_
  have hadj : diamondGraph.Adj 0 3 := by simp
  rw [← heq, SimpleGraph.pathGraph_adj] at hadj
  simp at hadj

/-- Joint non-vacuity and sharpness witness for `prop_basic` and `lem_spanning_tree` at `k = 1`:
`P_4` is a strict spanning tree of the non-tree graph `diamondGraph` with identical total
`1`-domination number `2`. -/
theorem diamondGraph_spanning_tree_witness_one :
    diamondGraph.Connected ∧ ¬ diamondGraph.IsTree ∧
      SimpleGraph.pathGraph 4 < diamondGraph ∧ (SimpleGraph.pathGraph 4).IsTree ∧
      (SimpleGraph.pathGraph 4).HasNoIsolatedVertices ∧
      (SimpleGraph.pathGraph 4).totalDistDomNum 1 = diamondGraph.totalDistDomNum 1 :=
  ⟨diamondGraph_connected, diamondGraph_not_isTree, pathGraph_four_lt_diamondGraph,
    pathGraph_four_isTree,
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected pathGraph_four_connected,
    totalDistDomNum_pathGraph_four_one.trans totalDistDomNum_diamondGraph_one.symm⟩

/-- Joint non-vacuity and sharpness witness for `prop_basic` and `lem_spanning_tree` at `k = 2 > 1`:
`P_4` is a strict spanning tree of `diamondGraph` with identical total `2`-domination number `2`. -/
theorem diamondGraph_spanning_tree_witness_two :
    SimpleGraph.pathGraph 4 < diamondGraph ∧ (SimpleGraph.pathGraph 4).IsTree ∧
      (SimpleGraph.pathGraph 4).totalDistDomNum 2 = diamondGraph.totalDistDomNum 2 :=
  ⟨pathGraph_four_lt_diamondGraph, pathGraph_four_isTree,
    SimpleGraph.totalDistDomNum_pathGraph_four_two.trans totalDistDomNum_diamondGraph_two.symm⟩

end SpanningTreeWitness

/-! ### 4. Higher-Cardinality Sharpness ($P_5$) and Strict Separation ($P_6$) -/

section HigherPaths

/-- On `SimpleGraph.pathGraph 5`, `{1, 2, 3}` is a total distance `1`-dominating set. -/
theorem isTotalDistDominatingSet_one_pathGraph_five :
    (SimpleGraph.pathGraph 5).IsTotalDistDominatingSet 1 ({1, 2, 3} : Set (Fin 5)) := by
  rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨2, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨2, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨3, by simp, by simp [SimpleGraph.pathGraph_adj]⟩

/-- The total distance `1`-domination number of `SimpleGraph.pathGraph 5` is `3`. -/
theorem totalDistDomNum_pathGraph_five_one : (SimpleGraph.pathGraph 5).totalDistDomNum 1 = 3 := by
  classical
  refine le_antisymm ?_ ?_
  · have hS : (SimpleGraph.pathGraph 5).IsTotalDistDominatingSet 1
        (({(1 : Fin 5), 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      simpa using isTotalDistDominatingSet_one_pathGraph_five
    exact (SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet hS).trans_eq (by decide)
  · rw [SimpleGraph.totalDistDomNum_one, PaperLib.SimpleGraph.totalDominationNumber_def]
    refine le_csInf ?_ ?_
    · refine ⟨3, {1, 2, 3}, ?_, by decide⟩
      simpa [SimpleGraph.isTotalDistDominatingSet_one_iff] using
        isTotalDistDominatingSet_one_pathGraph_five
    · rintro m ⟨S, hS, rfl⟩
      rw [PaperLib.SimpleGraph.isTotalDominatingSet_iff] at hS
      obtain ⟨u0, hu0, hadj0⟩ := hS 0
      obtain ⟨u4, hu4, hadj4⟩ := hS 4
      obtain ⟨u1, hu1, hadj1⟩ := hS 1
      rw [SimpleGraph.pathGraph_adj] at hadj0 hadj4 hadj1
      have h1 : (1 : Fin 5) ∈ S := by
        have : u0 = 1 := Fin.ext (by omega)
        exact this ▸ Finset.mem_coe.mp hu0
      have h3 : (3 : Fin 5) ∈ S := by
        have : u4 = 3 := Fin.ext (by omega)
        exact this ▸ Finset.mem_coe.mp hu4
      have h02 : (0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S := by
        rcases (by omega : u1.val = 0 ∨ u1.val = 2) with hval | hval
        · exact Or.inl ((Fin.ext hval : u1 = 0) ▸ Finset.mem_coe.mp hu1)
        · exact Or.inr ((Fin.ext hval : u1 = 2) ▸ Finset.mem_coe.mp hu1)
      rcases h02 with h0 | h2
      · have hsub : ({0, 1, 3} : Finset (Fin 5)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (by decide : 3 ≤ ({0, 1, 3} : Finset (Fin 5)).card).trans (Finset.card_le_card hsub)
      · have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 5)).card).trans (Finset.card_le_card hsub)

private lemma relDegree_pathGraph_five_one_le (v : Fin 5) :
    ((SimpleGraph.pathGraph 5).graphPower 1).relDegree v Finset.univ ≤ 2 := by
  classical
  rw [SimpleGraph.relDegree_eq_card_filter]
  have hsub : Finset.univ.filter (((SimpleGraph.pathGraph 5).graphPower 1).Adj v) ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) 4, by omega⟩} : Finset (Fin 5)) := by
    intro w hw
    rw [Finset.mem_filter, SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj] at hw
    rcases hw.2 with h | h
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
      dsimp only
      have hwlt := w.isLt
      omega
    · refine Finset.mem_insert.mpr (Or.inl (Fin.ext ?_))
      dsimp only
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- The sub-total distance `1`-domination number of `SimpleGraph.pathGraph 5` is `3`, matching
$\gamma_1^t(P_5) = 3 > 2$. -/
theorem subTotalDistDomNum_pathGraph_five_one :
    subTotalDistDomNum (SimpleGraph.pathGraph 5) 1 = 3 := by
  classical
  have hnoiso : (SimpleGraph.pathGraph 5).HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected
      (SimpleGraph.connected_pathGraph.mpr (by decide))
  refine le_antisymm ?_ ?_
  · have hrel (v : Fin 5) (hv : v = 1 ∨ v = 2 ∨ v = 3) :
        ((SimpleGraph.pathGraph 5).graphPower 1).relDegree v Finset.univ = 2 := by
      rw [SimpleGraph.relDegree_eq_card_filter]
      rcases hv with rfl | rfl | rfl
      · have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 5).graphPower 1).Adj 1) =
            ({0, 2} : Finset (Fin 5)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
        rw [hfilt]; decide
      · have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 5).graphPower 1).Adj 2) =
            ({1, 3} : Finset (Fin 5)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
        rw [hfilt]; decide
      · have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 5).graphPower 1).Adj 3) =
            ({2, 4} : Finset (Fin 5)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
        rw [hfilt]; decide
    have hsum : Fintype.card (Fin 5) ≤
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin 5 ↦ i.val < ({(1 : Fin 5), 2, 3} : Finset (Fin 5)).card),
          (SimpleGraph.pathGraph 5).sortedDistDegreeSeqDesc 1 i := by
      have hdeg : Fintype.card (Fin 5) ≤ ∑ v ∈ ({(1 : Fin 5), 2, 3} : Finset (Fin 5)),
          ((SimpleGraph.pathGraph 5).graphPower 1).relDegree v Finset.univ := by
        have h1 := hrel 1 (Or.inl rfl)
        have h2 := hrel 2 (Or.inr (Or.inl rfl))
        have h3 := hrel 3 (Or.inr (Or.inr rfl))
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, h1, h2, h3, Fintype.card_fin]
        decide
      exact hdeg.trans
        ((SimpleGraph.pathGraph 5).sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc 1 {1, 2, 3})
    have hcard3 : ({(1 : Fin 5), 2, 3} : Finset (Fin 5)).card = 3 := by decide
    rw [hcard3] at hsum
    exact subTotalDistDomNum_le_of_le_sum hsum
  · by_contra hlt
    have hj : subTotalDistDomNum (SimpleGraph.pathGraph 5) 1 ≤ 2 := by omega
    have hsum :=
      card_le_sum_subTotalDistDomNum (G := SimpleGraph.pathGraph 5) (k := 1) le_rfl hnoiso
    have h5 : 5 ≤ ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin 5)) ↦
            i.val < subTotalDistDomNum (SimpleGraph.pathGraph 5) 1),
        (SimpleGraph.pathGraph 5).sortedDistDegreeSeqDesc 1 i :=
      (by decide : 5 ≤ Fintype.card (Fin 5)).trans hsum
    have hmax : ((SimpleGraph.pathGraph 5).graphPower 1).maxDegree ≤ 2 := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
      rw [← SimpleGraph.relDegree_univ]
      exact relDegree_pathGraph_five_one_le v
    have hterm : ∀ i : Fin (Fintype.card (Fin 5)),
        (SimpleGraph.pathGraph 5).sortedDistDegreeSeqDesc 1 i ≤ 2 :=
      fun i ↦
        ((SimpleGraph.pathGraph 5).antitone_sortedDistDegreeSeqDesc 1 (Fin.zero_le i)).trans
          ((SimpleGraph.sortedDistDegreeSeqDesc_zero_eq_maxDegree
            (SimpleGraph.pathGraph 5) 1).symm ▸ hmax)
    have hbound :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card (Fin 5)) ↦
              i.val < subTotalDistDomNum (SimpleGraph.pathGraph 5) 1),
          (SimpleGraph.pathGraph 5).sortedDistDegreeSeqDesc 1 i ≤ 4 := by
      calc ∑ i ∈ Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin 5)) ↦
                i.val < subTotalDistDomNum (SimpleGraph.pathGraph 5) 1),
            (SimpleGraph.pathGraph 5).sortedDistDegreeSeqDesc 1 i
          ≤ ∑ _i ∈ Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin 5)) ↦
                i.val < subTotalDistDomNum (SimpleGraph.pathGraph 5) 1), 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin 5)) ↦
                i.val < subTotalDistDomNum (SimpleGraph.pathGraph 5) 1)).card * 2 :=
            by simp
        _ ≤ ({0, 1} : Finset (Fin (Fintype.card (Fin 5)))).card * 2 := by
            refine Nat.mul_le_mul_right 2 (Finset.card_le_card fun i hi ↦ ?_)
            rw [Finset.mem_filter] at hi
            have hlt2 : i.val < 2 := hi.2.trans_le hj
            rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1))
        _ ≤ 4 := Nat.mul_le_mul_right 2 Finset.card_le_two
    omega

/-- On `SimpleGraph.pathGraph 6`, `{1, 2, 4, 5}` is a total distance `1`-dominating set. -/
theorem isTotalDistDominatingSet_one_pathGraph_six :
    (SimpleGraph.pathGraph 6).IsTotalDistDominatingSet 1 ({1, 2, 4, 5} : Set (Fin 6)) := by
  rw [SimpleGraph.isTotalDistDominatingSet_one_iff, PaperLib.SimpleGraph.isTotalDominatingSet_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨2, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨4, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨5, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
  · exact ⟨4, by simp, by simp [SimpleGraph.pathGraph_adj]⟩

/-- The total distance `1`-domination number of `SimpleGraph.pathGraph 6` is `4`. -/
theorem totalDistDomNum_pathGraph_six_one : (SimpleGraph.pathGraph 6).totalDistDomNum 1 = 4 := by
  classical
  refine le_antisymm ?_ ?_
  · have hS : (SimpleGraph.pathGraph 6).IsTotalDistDominatingSet 1
        (({(1 : Fin 6), 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
      simpa using isTotalDistDominatingSet_one_pathGraph_six
    exact (SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet hS).trans_eq (by decide)
  · rw [SimpleGraph.totalDistDomNum_one, PaperLib.SimpleGraph.totalDominationNumber_def]
    refine le_csInf ?_ ?_
    · refine ⟨4, {1, 2, 4, 5}, ?_, by decide⟩
      simpa [SimpleGraph.isTotalDistDominatingSet_one_iff] using
        isTotalDistDominatingSet_one_pathGraph_six
    · rintro m ⟨S, hS, rfl⟩
      rw [PaperLib.SimpleGraph.isTotalDominatingSet_iff] at hS
      obtain ⟨u0, hu0, hadj0⟩ := hS 0
      obtain ⟨u5, hu5, hadj5⟩ := hS 5
      obtain ⟨u1, hu1, hadj1⟩ := hS 1
      obtain ⟨u4, hu4, hadj4⟩ := hS 4
      rw [SimpleGraph.pathGraph_adj] at hadj0 hadj5 hadj1 hadj4
      have h1 : (1 : Fin 6) ∈ S := (Fin.ext (by omega) : u0 = 1) ▸ Finset.mem_coe.mp hu0
      have h4 : (4 : Fin 6) ∈ S := (Fin.ext (by omega) : u5 = 4) ▸ Finset.mem_coe.mp hu5
      have h02 : (0 : Fin 6) ∈ S ∨ (2 : Fin 6) ∈ S := by
        rcases (by omega : u1.val = 0 ∨ u1.val = 2) with hval | hval
        · exact Or.inl ((Fin.ext hval : u1 = 0) ▸ Finset.mem_coe.mp hu1)
        · exact Or.inr ((Fin.ext hval : u1 = 2) ▸ Finset.mem_coe.mp hu1)
      have h35 : (3 : Fin 6) ∈ S ∨ (5 : Fin 6) ∈ S := by
        rcases (by omega : u4.val = 3 ∨ u4.val = 5) with hval | hval
        · exact Or.inl ((Fin.ext hval : u4 = 3) ▸ Finset.mem_coe.mp hu4)
        · exact Or.inr ((Fin.ext hval : u4 = 5) ▸ Finset.mem_coe.mp hu4)
      rcases h02 with h0 | h2 <;> rcases h35 with h3 | h5
      · have hsub : ({0, 1, 3, 4} : Finset (Fin 6)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (by decide : 4 ≤ ({0, 1, 3, 4} : Finset (Fin 6)).card).trans
          (Finset.card_le_card hsub)
      · have hsub : ({0, 1, 4, 5} : Finset (Fin 6)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (by decide : 4 ≤ ({0, 1, 4, 5} : Finset (Fin 6)).card).trans
          (Finset.card_le_card hsub)
      · have hsub : ({1, 2, 3, 4} : Finset (Fin 6)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (by decide : 4 ≤ ({1, 2, 3, 4} : Finset (Fin 6)).card).trans
          (Finset.card_le_card hsub)
      · have hsub : ({1, 2, 4, 5} : Finset (Fin 6)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (by decide : 4 ≤ ({1, 2, 4, 5} : Finset (Fin 6)).card).trans
          (Finset.card_le_card hsub)

private lemma relDegree_pathGraph_six_one_le (v : Fin 6) :
    ((SimpleGraph.pathGraph 6).graphPower 1).relDegree v Finset.univ ≤ 2 := by
  classical
  rw [SimpleGraph.relDegree_eq_card_filter]
  have hsub : Finset.univ.filter (((SimpleGraph.pathGraph 6).graphPower 1).Adj v) ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) 5, by omega⟩} : Finset (Fin 6)) := by
    intro w hw
    rw [Finset.mem_filter, SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj] at hw
    rcases hw.2 with h | h
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ?_))
      dsimp only
      have hwlt := w.isLt
      omega
    · refine Finset.mem_insert.mpr (Or.inl (Fin.ext ?_))
      dsimp only
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- The sub-total distance `1`-domination number of `SimpleGraph.pathGraph 6` is `3`. -/
theorem subTotalDistDomNum_pathGraph_six_one :
    subTotalDistDomNum (SimpleGraph.pathGraph 6) 1 = 3 := by
  classical
  have hnoiso : (SimpleGraph.pathGraph 6).HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected
      (SimpleGraph.connected_pathGraph.mpr (by decide))
  refine le_antisymm ?_ ?_
  · have hrel (v : Fin 6) (hv : v = 1 ∨ v = 2 ∨ v = 3) :
        ((SimpleGraph.pathGraph 6).graphPower 1).relDegree v Finset.univ = 2 := by
      rw [SimpleGraph.relDegree_eq_card_filter]
      rcases hv with rfl | rfl | rfl
      · have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 6).graphPower 1).Adj 1) =
            ({0, 2} : Finset (Fin 6)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
        rw [hfilt]; decide
      · have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 6).graphPower 1).Adj 2) =
            ({1, 3} : Finset (Fin 6)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
        rw [hfilt]; decide
      · have hfilt : Finset.univ.filter (((SimpleGraph.pathGraph 6).graphPower 1).Adj 3) =
            ({2, 4} : Finset (Fin 6)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.graphPower_one, SimpleGraph.pathGraph_adj]
        rw [hfilt]; decide
    have hsum : Fintype.card (Fin 6) ≤
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin 6 ↦ i.val < ({(1 : Fin 6), 2, 3} : Finset (Fin 6)).card),
          (SimpleGraph.pathGraph 6).sortedDistDegreeSeqDesc 1 i := by
      have hdeg : Fintype.card (Fin 6) ≤ ∑ v ∈ ({(1 : Fin 6), 2, 3} : Finset (Fin 6)),
          ((SimpleGraph.pathGraph 6).graphPower 1).relDegree v Finset.univ := by
        have h1 := hrel 1 (Or.inl rfl)
        have h2 := hrel 2 (Or.inr (Or.inl rfl))
        have h3 := hrel 3 (Or.inr (Or.inr rfl))
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, h1, h2, h3, Fintype.card_fin]
        decide
      exact hdeg.trans
        ((SimpleGraph.pathGraph 6).sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc 1 {1, 2, 3})
    have hcard3 : ({(1 : Fin 6), 2, 3} : Finset (Fin 6)).card = 3 := by decide
    rw [hcard3] at hsum
    exact subTotalDistDomNum_le_of_le_sum hsum
  · by_contra hlt
    have hj : subTotalDistDomNum (SimpleGraph.pathGraph 6) 1 ≤ 2 := by omega
    have hsum :=
      card_le_sum_subTotalDistDomNum (G := SimpleGraph.pathGraph 6) (k := 1) le_rfl hnoiso
    have h6 : 6 ≤ ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin 6)) ↦
            i.val < subTotalDistDomNum (SimpleGraph.pathGraph 6) 1),
        (SimpleGraph.pathGraph 6).sortedDistDegreeSeqDesc 1 i :=
      (by decide : 6 ≤ Fintype.card (Fin 6)).trans hsum
    have hmax : ((SimpleGraph.pathGraph 6).graphPower 1).maxDegree ≤ 2 := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
      rw [← SimpleGraph.relDegree_univ]
      exact relDegree_pathGraph_six_one_le v
    have hterm : ∀ i : Fin (Fintype.card (Fin 6)),
        (SimpleGraph.pathGraph 6).sortedDistDegreeSeqDesc 1 i ≤ 2 :=
      fun i ↦
        ((SimpleGraph.pathGraph 6).antitone_sortedDistDegreeSeqDesc 1 (Fin.zero_le i)).trans
          ((SimpleGraph.sortedDistDegreeSeqDesc_zero_eq_maxDegree
            (SimpleGraph.pathGraph 6) 1).symm ▸ hmax)
    have hbound :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card (Fin 6)) ↦
              i.val < subTotalDistDomNum (SimpleGraph.pathGraph 6) 1),
          (SimpleGraph.pathGraph 6).sortedDistDegreeSeqDesc 1 i ≤ 4 := by
      calc ∑ i ∈ Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin 6)) ↦
                i.val < subTotalDistDomNum (SimpleGraph.pathGraph 6) 1),
            (SimpleGraph.pathGraph 6).sortedDistDegreeSeqDesc 1 i
          ≤ ∑ _i ∈ Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin 6)) ↦
                i.val < subTotalDistDomNum (SimpleGraph.pathGraph 6) 1), 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Finset.univ.filter
              (fun i : Fin (Fintype.card (Fin 6)) ↦
                i.val < subTotalDistDomNum (SimpleGraph.pathGraph 6) 1)).card * 2 :=
            by simp
        _ ≤ ({0, 1} : Finset (Fin (Fintype.card (Fin 6)))).card * 2 := by
            refine Nat.mul_le_mul_right 2 (Finset.card_le_card fun i hi ↦ ?_)
            rw [Finset.mem_filter] at hi
            have hlt2 : i.val < 2 := hi.2.trans_le hj
            rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h1))
        _ ≤ 4 := Nat.mul_le_mul_right 2 Finset.card_le_two
    omega

/-- Strict separation witness on `P_6`: `3 = sub_1^t(P_6) < γ_1^t(P_6) = 4`. -/
theorem pathGraph_six_sub_domination_strict_one :
    subTotalDistDomNum (SimpleGraph.pathGraph 6) 1 <
      (SimpleGraph.pathGraph 6).totalDistDomNum 1 := by
  rw [subTotalDistDomNum_pathGraph_six_one, totalDistDomNum_pathGraph_six_one]
  decide

end HigherPaths

end Papers.arxiv_2406_08770
