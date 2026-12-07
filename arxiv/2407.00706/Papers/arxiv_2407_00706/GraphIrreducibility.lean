module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Waqas Bin Hamed, Hans De
   Sterck, "Sum-of-norms regularized Nonnegative Matrix Factorization", arXiv:2407.00706 (v2),
   https://arxiv.org/abs/2407.00706v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2407_00706.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Graph-Theoretic Irreducibility of Sum-of-Norms Regularization

Formalization of Section 2.2 of Andersen Ang, Waqas Bin Hamed, and Hans De Sterck,
*Sum-of-norms regularized Nonnegative Matrix Factorization* (`arXiv:2407.00706v2`), proving
that replacing the complete graph $K_r$ in the $\mathrm{SON}_{2,1}$ regularizer by a proper
spanning subgraph cannot substantially reduce the $\mathcal{O}(r^2)$ pairwise-norm complexity
without losing cluster-recovery guarantees.

## Main declarations

- `son21OnGraph`: undirected edge sum $\sum_{\{i,j\} \in E(G)} \|\mathbf{w}_i - \mathbf{w}_j\|_2$
  over a simple graph $G$.
- `AllPartitionsConnected`, `not_cluster_recovery_of_disconnected_part`: cluster-connectivity
  condition on $r^*$-partitions and non-identifiability when an induced cluster subgraph is
  disconnected.
- `allPartitionsConnected_iff_eq_top`, `allPartitionsConnected_one_iff`,
  `allPartitionsConnected_self`: complete-graph characterization $G = K_r$ when every
  $r^*$-partition induces connected subgraphs ($2 \le r^*$ and $r^* + 1 \le r$), together with
  the boundary cases $r^* = 1$ and $r^* = r$.
- `RecoversBalancedClusters`, `RecoversBalancedClustersStrict`,
  `non_neighbors_card_le_of_recoversBalancedClustersStrict`,
  `degree_ge_of_recoversBalancedClustersStrict`, `card_edges_ge_irreducible`,
  `exists_turan_graph_sharp`: lower bound
  $|E(G)| \ge \frac{r}{2}(r - \lceil r / r^* \rceil)$ for balanced-cluster recovery
  ($1 \le r^* \le r$) and exact sharpness achieved by the complete $r^*$-partite Turán graph when
  $r^* \mid r$.
- `reductionFactor`, `reductionFactor_eq`, `reductionFactor_bounds`, `tendsto_reductionFactor`,
  `reductionFactor_1000_25`: asymptotic edge-reduction factor
  $R(r; r^*) \to 1 / r^*$ as $r \to \infty$ and the numerical example $R(1000; 25) = 13 / 333$.

## Source correspondence

- `main.tex` (`arXiv:2407.00706v2`), Section 2.2
  (*SON complexity is irreducible*):
  - Lemma 2: `AllPartitionsConnected`,
    `not_cluster_recovery_of_disconnected_part`.
  - Lemma 3: `allPartitionsConnected_iff_eq_top`, `allPartitionsConnected_one_iff`,
    `allPartitionsConnected_self`.
  - Theorem 1: `RecoversBalancedClusters`,
    `RecoversBalancedClustersStrict`, `non_neighbors_card_le_of_recoversBalancedClustersStrict`,
    `degree_ge_of_recoversBalancedClustersStrict`, `card_edges_ge_irreducible`,
    `exists_turan_graph_sharp`.
  - Lemma 4: `reductionFactor`, `reductionFactor_eq`, `reductionFactor_bounds`,
    `tendsto_reductionFactor`, `reductionFactor_1000_25`.

## Verification

All theorems are proved from definitions under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Theorem 1 (`card_edges_ge_irreducible`, `card_edges_ge_irreducible_real`) is formalized for all
$1 \le r^* \le r$ (including $r = r^*$) under `RecoversBalancedClustersStrict G rStar`
($|C| \ge \lceil r / r^* \rceil + 1$), matching both the $\{v\} \cup T$ cluster-disconnection
argument in the source proof and the Turán sharpness witness `exists_turan_graph_sharp`. -/

public section

open scoped BigOperators Filter Topology

namespace Papers.arxiv_2407_00706

/-! ### Graph-Based SON Functional and Disconnected-Cluster Non-Identifiability -/

/-- Undirected $\mathrm{SON}_{2,1}$ edge sum
$\sum_{\{i,j\} \in E(G)} \|\mathbf{w}_i - \mathbf{w}_j\|_2$ over a simple graph $G$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def son21OnGraph {m r : Type*} [Fintype m] [Fintype r]
    (G : SimpleGraph r) [DecidableRel G.Adj] (W : Matrix m r ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun i j ↦ ‖colVec W i - colVec W j‖, fun _ _ ↦ norm_sub_rev _ _⟩ e

theorem son21OnGraph_def {m r : Type*} [Fintype m] [Fintype r]
    (G : SimpleGraph r) [DecidableRel G.Adj] (W : Matrix m r ℝ) :
    son21OnGraph G W = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ ‖colVec W i - colVec W j‖, fun _ _ ↦ norm_sub_rev _ _⟩ e := rfl

theorem son21OnGraph_nonneg {m r : Type*} [Fintype m] [Fintype r]
    (G : SimpleGraph r) [DecidableRel G.Adj] (W : Matrix m r ℝ) :
    0 ≤ son21OnGraph G W := by
  rw [son21OnGraph_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact norm_nonneg (colVec W i - colVec W j)

theorem son21OnGraph_top_eq_son21Graph {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) :
    son21OnGraph (⊤ : SimpleGraph r) W = son21Graph W := by
  rw [son21OnGraph_def, son21Graph_def]

theorem son21OnGraph_le_son21Graph {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (G : SimpleGraph r) [DecidableRel G.Adj] (W : Matrix m r ℝ) :
    son21OnGraph G W ≤ son21Graph W := by
  rw [son21OnGraph_def, ← son21OnGraph_top_eq_son21Graph, son21OnGraph_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono le_top he
  · intro e _ _
    induction e using Sym2.ind with
    | _ i j => exact norm_nonneg (colVec W i - colVec W j)

/-- Predicate asserting that for every surjective cluster assignment
$\mathrm{assign} : \mathrm{Fin}\,r \to \mathrm{Fin}\,r^*$, each induced cluster subgraph
$G[\{v : \mathrm{assign}(v) = k\}]$ is connected. -/
@[expose, nolint defsWithUnderscore]
def AllPartitionsConnected {r : ℕ} (G : SimpleGraph (Fin r)) (rStar : ℕ) : Prop :=
  ∀ (assign : Fin r → Fin rStar), (∀ k : Fin rStar, ∃ v : Fin r, assign v = k) →
    ∀ k : Fin rStar, (G.induce {v : Fin r | assign v = k}).Connected

theorem allPartitionsConnected_def {r : ℕ} (G : SimpleGraph (Fin r)) (rStar : ℕ) :
    AllPartitionsConnected G rStar =
      (∀ (assign : Fin r → Fin rStar), (∀ k : Fin rStar, ∃ v : Fin r, assign v = k) →
        ∀ k : Fin rStar, (G.induce {v : Fin r | assign v = k}).Connected) := rfl

@[grind =]
theorem allPartitionsConnected_iff {r : ℕ} {G : SimpleGraph (Fin r)} {rStar : ℕ} :
    AllPartitionsConnected G rStar ↔
      ∀ (assign : Fin r → Fin rStar), (∀ k : Fin rStar, ∃ v : Fin r, assign v = k) →
        ∀ k : Fin rStar, (G.induce {v : Fin r | assign v = k}).Connected := Iff.rfl

/-- Disconnected-cluster non-identifiability: if $\mathbf{W}$ has identical columns on a
nonempty cluster $S \subseteq \mathrm{Fin}\,r$ whose induced subgraph $G[S]$ is disconnected,
then $S$ splits into two nonempty disjoint pieces $S_1, S_2$ with no crossing edges in $G$,
and shifting the columns on $S_1$ produces a matrix $\mathbf{W}'$ agreeing with $\mathbf{W}$
outside $S$, constant on $S_1$ and $S_2$ separately, non-constant on $S$, and incurring zero
intra-cluster $\mathrm{SON}_{2,1}$ penalty on $G[S]$ (and equal total $\mathrm{SON}_{2,1}$
penalty on $G$ whenever $S$ has no boundary edges in $G$). -/
theorem not_cluster_recovery_of_disconnected_part {m : Type*} [Fintype m] [Nonempty m]
    {r : ℕ} (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (W : Matrix m (Fin r) ℝ) (S : Set (Fin r)) (hS_ne : S.Nonempty)
    (hW_const : ∀ u ∈ S, ∀ v ∈ S, colVec W u = colVec W v)
    (hS_disc : ¬ (G.induce S).Connected) :
    ∃ (S₁ S₂ : Set (Fin r)) (W' : Matrix m (Fin r) ℝ),
      S₁ ∪ S₂ = S ∧ Disjoint S₁ S₂ ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) ∧
      (∀ j ∉ S, colVec W' j = colVec W j) ∧
      (∀ u ∈ S₁, ∀ v ∈ S₁, colVec W' u = colVec W' v) ∧
      (∀ u ∈ S₂, ∀ v ∈ S₂, colVec W' u = colVec W' v) ∧
      (∃ u ∈ S, ∃ v ∈ S, colVec W' u ≠ colVec W' v) ∧
      (∀ [Fintype S] [DecidableRel (G.induce S).Adj],
        son21OnGraph (G.induce S) (W'.submatrix id Subtype.val) = 0 ∧
        son21OnGraph (G.induce S) (W.submatrix id Subtype.val) = 0) ∧
      ((∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) → son21OnGraph G W' = son21OnGraph G W) := by
  classical
  have hS_sub_ne : Nonempty S := hS_ne.to_subtype
  have hnot_pre : ¬ (G.induce S).Preconnected :=
    fun hpre ↦ hS_disc { preconnected := hpre, nonempty := hS_sub_ne }
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  rcases hnot_pre with ⟨x₀, y₀, hnot_reach⟩
  let S₁ : Set (Fin r) := {u : Fin r | ∃ hu : u ∈ S, (G.induce S).Reachable x₀ ⟨u, hu⟩}
  let S₂ : Set (Fin r) := S \ S₁
  let W' : Matrix m (Fin r) ℝ := Matrix.of fun i j ↦ if j ∈ S₁ then W i j + 1 else W i j
  have hS₁_sub : S₁ ⊆ S := fun _ ⟨hu, _⟩ ↦ hu
  have hS₁_S₂_union : S₁ ∪ S₂ = S := Set.union_sdiff_cancel hS₁_sub
  have hS₁_S₂_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hx₀_S₁ : x₀.1 ∈ S₁ := ⟨x₀.2, SimpleGraph.Reachable.refl x₀⟩
  have hy₀_S₂ : y₀.1 ∈ S₂ := ⟨y₀.2, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩
  have hno_cross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
    rintro u ⟨hu, hru⟩ v ⟨hv, hnv⟩ hadj
    exact hnv ⟨hv, hru.trans (SimpleGraph.Adj.reachable hadj)⟩
  have hW'_out : ∀ j ∉ S, colVec W' j = colVec W j := by
    intro j hj
    ext i
    have hj1 : j ∉ S₁ := fun h ↦ hj (hS₁_sub h)
    simp [W', hj1]
  have hW'_S₁ : ∀ u ∈ S₁, ∀ v ∈ S₁, colVec W' u = colVec W' v := by
    intro u hu v hv
    ext i
    have hcol := congrArg (fun x : EuclideanSpace ℝ m ↦ x i)
      (hW_const u (hS₁_sub hu) v (hS₁_sub hv))
    simp only [colVec_apply] at hcol
    simp [W', hu, hv, hcol]
  have hW'_S₂ : ∀ u ∈ S₂, ∀ v ∈ S₂, colVec W' u = colVec W' v := by
    intro u hu v hv
    ext i
    have hu1 : u ∉ S₁ := hu.2
    have hv1 : v ∉ S₁ := hv.2
    have hcol := congrArg (fun x : EuclideanSpace ℝ m ↦ x i)
      (hW_const u hu.1 v hv.1)
    simp only [colVec_apply] at hcol
    simp [W', hu1, hv1, hcol]
  have hW'_nonconst : ∃ u ∈ S, ∃ v ∈ S, colVec W' u ≠ colVec W' v := by
    refine ⟨x₀.1, x₀.2, y₀.1, y₀.2, fun h ↦ ?_⟩
    let i₀ : m := Classical.arbitrary m
    have hi₀ := congrArg (fun x : EuclideanSpace ℝ m ↦ x i₀) h
    have hcol := congrArg (fun x : EuclideanSpace ℝ m ↦ x i₀)
      (hW_const x₀.1 x₀.2 y₀.1 y₀.2)
    have hy₀1 : y₀.1 ∉ S₁ := hy₀_S₂.2
    simp only [colVec_apply, W', Matrix.of_apply, hx₀_S₁, hy₀1, ↓reduceIte] at hi₀
    simp only [colVec_apply] at hcol
    linarith
  refine ⟨S₁, S₂, W', hS₁_S₂_union, hS₁_S₂_disj, ⟨x₀.1, hx₀_S₁⟩, ⟨y₀.1, hy₀_S₂⟩,
    hno_cross, hW'_out, hW'_S₁, hW'_S₂, hW'_nonconst, ?_, ?_⟩
  · intro instDec
    refine ⟨?_, ?_⟩
    · rw [son21OnGraph_def]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp he
        have hcol_eq : colVec (W'.submatrix id Subtype.val) a =
            colVec (W'.submatrix id Subtype.val) b := by
          by_cases ha1 : a.1 ∈ S₁ <;> by_cases hb1 : b.1 ∈ S₁
          · ext i
            have hcol := congrArg (fun x : EuclideanSpace ℝ m ↦ x i)
              (hW'_S₁ a.1 ha1 b.1 hb1)
            simpa using hcol
          · exact False.elim (hno_cross a.1 ha1 b.1 ⟨b.2, hb1⟩ hadj)
          · exact False.elim (hno_cross b.1 hb1 a.1 ⟨a.2, ha1⟩ hadj.symm)
          · ext i
            have hcol := congrArg (fun x : EuclideanSpace ℝ m ↦ x i)
              (hW'_S₂ a.1 ⟨a.2, ha1⟩ b.1 ⟨b.2, hb1⟩)
            simpa using hcol
        simp [hcol_eq]
    · rw [son21OnGraph_def]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hcol_eq : colVec (W.submatrix id Subtype.val) a =
            colVec (W.submatrix id Subtype.val) b := by
          ext i
          have hcol := congrArg (fun x : EuclideanSpace ℝ m ↦ x i)
            (hW_const a.1 a.2 b.1 b.2)
          simpa using hcol
        simp [hcol_eq]
  · intro hbound
    rw [son21OnGraph_def, son21OnGraph_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      simp only [Sym2.lift_mk]
      by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁
      · have h1 := hW'_S₁ u hu1 v hv1
        have h2 := hW_const u (hS₁_sub hu1) v (hS₁_sub hv1)
        simp [h1, h2]
      · by_cases hvS : v ∈ S
        · exact False.elim (hno_cross u hu1 v ⟨hvS, hv1⟩ hadj)
        · exact False.elim (hbound u (hS₁_sub hu1) v hvS hadj)
      · by_cases huS : u ∈ S
        · exact False.elim (hno_cross v hv1 u ⟨huS, hu1⟩ hadj.symm)
        · exact False.elim (hbound v (hS₁_sub hv1) u huS hadj.symm)
      · have hu_eq : colVec W' u = colVec W u := by
          ext i; simp [W', hu1]
        have hv_eq : colVec W' v = colVec W v := by
          ext i; simp [W', hv1]
        rw [hu_eq, hv_eq]

/-! ### Complete Graph Characterization -/

/-- Boundary case $r^* = 1$ ($r \ge 1$): every $1$-partition induces connected subgraphs if and
only if $G$ itself is connected. -/
theorem allPartitionsConnected_one_iff {r : ℕ} (hr : 1 ≤ r) (G : SimpleGraph (Fin r)) :
    AllPartitionsConnected G 1 ↔ G.Connected := by
  have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun h ↦ ?_, fun hG assign _ k ↦ ?_⟩
  · have hconn := h (fun _ ↦ 0) (fun k ↦ ⟨⟨0, by omega⟩, Subsingleton.elim _ k⟩) 0
    exact { preconnected := fun u v ↦ (hconn.preconnected ⟨u, rfl⟩ ⟨v, rfl⟩).map
              (SimpleGraph.Hom.comap Subtype.val G)
            nonempty := hne }
  · refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
             nonempty := ⟨⟨⟨0, by omega⟩, Subsingleton.elim _ k⟩⟩ }
    obtain ⟨p⟩ := hG.preconnected u v
    let φ : G →g G.induce {v : Fin r | assign v = k} :=
      { toFun := fun w ↦ ⟨w, Subsingleton.elim _ k⟩
        map_rel' := fun hadj ↦ hadj }
    exact ⟨p.map φ⟩

/-- Boundary case $r^* = r$: every surjective assignment $\mathrm{Fin}\,r \to \mathrm{Fin}\,r$
has singleton fibers, so every induced cluster subgraph is trivially connected. -/
theorem allPartitionsConnected_self {r : ℕ} (G : SimpleGraph (Fin r)) :
    AllPartitionsConnected G r := by
  intro assign hsurj k
  obtain ⟨v₀, hv₀⟩ := hsurj k
  have hbij : Function.Bijective assign := Finite.surjective_iff_bijective.mp hsurj
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  have huv : u = v := Subtype.ext (hbij.1 (u.2.trans v.2.symm))
  subst huv
  exact SimpleGraph.Reachable.refl u

/-- Complete graph characterization: for $2 \le r^*$ and $r^* + 1 \le r$, every surjective
$r^*$-partition induces connected subgraphs if and only if $G = K_r$ (`⊤`). -/
theorem allPartitionsConnected_iff_eq_top {r rStar : ℕ}
    (hrStar : 2 ≤ rStar) (hr : rStar + 1 ≤ r) (G : SimpleGraph (Fin r)) :
    AllPartitionsConnected G rStar ↔ G = ⊤ := by
  classical
  refine ⟨fun h ↦ ?_, fun hG assign hsurj k ↦ ?_⟩
  · ext u v
    simp only [SimpleGraph.top_adj, ne_eq]
    refine ⟨fun hadj ↦ G.ne_of_adj hadj, fun huv ↦ ?_⟩
    by_contra hnot_adj
    let Srem : Finset (Fin r) := (Finset.univ.erase u).erase v
    have hv_mem : v ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
    have hcard_rem : Srem.card = r - 2 := by
      simp only [Srem, Finset.card_erase_of_mem hv_mem,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    let f : Fin (r - 2) ≃ Srem :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_rem])).symm
    let k0 : Fin rStar := ⟨0, by omega⟩
    let assign : Fin r → Fin rStar := fun x ↦
      if hx : x ∈ Srem then
        ⟨min ((f.symm ⟨x, hx⟩).val + 1) (rStar - 1), by omega⟩
      else
        k0
    have hsurj : ∀ k : Fin rStar, ∃ x : Fin r, assign x = k := by
      intro k
      by_cases hk0 : k.val = 0
      · refine ⟨u, ?_⟩
        have hu_not : u ∉ Srem := by simp [Srem]
        simp only [assign, hu_not, ↓reduceDIte]
        exact Fin.ext hk0.symm
      · have hidx_lt : k.val - 1 < r - 2 := by omega
        let y : Srem := f ⟨k.val - 1, hidx_lt⟩
        refine ⟨y.1, ?_⟩
        have hy_eta : (⟨y.1, y.2⟩ : Srem) = y := Subtype.coe_eta y y.2
        simp only [assign, y.2, ↓reduceDIte, hy_eta, y, Equiv.symm_apply_apply]
        ext
        simp only [Nat.min_def]
        split_ifs <;> omega
    have hconn := h assign hsurj k0
    have hu_fib : u ∈ {x : Fin r | assign x = k0} := by
      have hu_not : u ∉ Srem := by simp [Srem]
      simp [assign, hu_not]
    have hv_fib : v ∈ {x : Fin r | assign x = k0} := by
      have hv_not : v ∉ Srem := by simp [Srem]
      simp [assign, hv_not]
    have hreach := hconn.preconnected ⟨u, hu_fib⟩ ⟨v, hv_fib⟩
    obtain ⟨p⟩ := hreach
    have hne_sub : (⟨u, hu_fib⟩ : {x : Fin r | assign x = k0}) ≠ ⟨v, hv_fib⟩ :=
      fun h ↦ huv (congrArg Subtype.val h)
    cases p with
    | nil => exact hne_sub rfl
    | @cons _ w _ hadj_uw _ =>
      have hw_fib : assign w.1 = k0 := w.2
      have hw_not_rem : w.1 ∉ Srem := by
        intro hw_rem
        have hpos : 1 ≤ min ((f.symm ⟨w.1, hw_rem⟩).val + 1) (rStar - 1) := by omega
        have hval := congrArg Fin.val hw_fib
        simp only [assign, hw_rem, ↓reduceDIte, k0] at hval
        omega
      have hw_uv : w.1 = u ∨ w.1 = v := by
        by_contra hneither
        push Not at hneither
        exact hw_not_rem (Finset.mem_erase.mpr ⟨hneither.2,
          Finset.mem_erase.mpr ⟨hneither.1, Finset.mem_univ _⟩⟩)
      have hadj_g : G.Adj u w.1 := hadj_uw
      rcases hw_uv with hwu | hwv
      · rw [hwu] at hadj_g
        exact G.ne_of_adj hadj_g rfl
      · rw [hwv] at hadj_g
        exact hnot_adj hadj_g
  · subst hG
    obtain ⟨v₀, hv₀⟩ := hsurj k
    have hne : Nonempty {v : Fin r | assign v = k} := ⟨⟨v₀, hv₀⟩⟩
    have hind : ((⊤ : SimpleGraph (Fin r)).induce {v : Fin r | assign v = k}) = ⊤ := by
      ext a b
      simp [Subtype.ext_iff]
    rw [hind]
    exact SimpleGraph.connected_top

/-! ### Irreducibility of SON Complexity and Turán Sharpness -/

/-- Balanced-cluster recovery condition: every subset $C \subseteq \mathrm{Fin}\,r$ of size at
least $\lceil r / r^* \rceil$ induces a connected subgraph of $G$. -/
@[expose, nolint defsWithUnderscore]
def RecoversBalancedClusters {r : ℕ} (G : SimpleGraph (Fin r)) (rStar : ℕ) : Prop :=
  ∀ C : Finset (Fin r), Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ C.card →
    (G.induce (C : Set (Fin r))).Connected

theorem recoversBalancedClusters_def {r : ℕ} (G : SimpleGraph (Fin r)) (rStar : ℕ) :
    RecoversBalancedClusters G rStar =
      (∀ C : Finset (Fin r), Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ C.card →
        (G.induce (C : Set (Fin r))).Connected) := rfl

@[grind =]
theorem recoversBalancedClusters_iff {r : ℕ} {G : SimpleGraph (Fin r)} {rStar : ℕ} :
    RecoversBalancedClusters G rStar ↔
      ∀ C : Finset (Fin r), Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ C.card →
        (G.induce (C : Set (Fin r))).Connected := Iff.rfl

/-- Strict balanced-cluster recovery condition: every subset $C \subseteq \mathrm{Fin}\,r$ of
size strictly exceeding $\lceil r / r^* \rceil$ induces a connected subgraph of $G$. -/
@[expose, nolint defsWithUnderscore]
def RecoversBalancedClustersStrict {r : ℕ} (G : SimpleGraph (Fin r)) (rStar : ℕ) :
    Prop :=
  ∀ C : Finset (Fin r), Nat.ceil ((r : ℝ) / (rStar : ℝ)) + 1 ≤ C.card →
    (G.induce (C : Set (Fin r))).Connected

theorem recoversBalancedClustersStrict_def {r : ℕ} (G : SimpleGraph (Fin r)) (rStar : ℕ) :
    RecoversBalancedClustersStrict G rStar =
      (∀ C : Finset (Fin r), Nat.ceil ((r : ℝ) / (rStar : ℝ)) + 1 ≤ C.card →
        (G.induce (C : Set (Fin r))).Connected) := rfl

@[grind =]
theorem recoversBalancedClustersStrict_iff {r : ℕ} {G : SimpleGraph (Fin r)} {rStar : ℕ} :
    RecoversBalancedClustersStrict G rStar ↔
      ∀ C : Finset (Fin r), Nat.ceil ((r : ℝ) / (rStar : ℝ)) + 1 ≤ C.card →
        (G.induce (C : Set (Fin r))).Connected := Iff.rfl

theorem RecoversBalancedClusters.toStrict {r rStar : ℕ} {G : SimpleGraph (Fin r)}
    (hG : RecoversBalancedClusters G rStar) :
    RecoversBalancedClustersStrict G rStar :=
  fun C hC ↦ hG C (by omega)

private lemma one_le_ceil_div {r rStar : ℕ} (hrStar : 1 ≤ rStar) (hr : rStar ≤ r) :
    1 ≤ Nat.ceil ((r : ℝ) / (rStar : ℝ)) := by
  have hrStar_pos : (0 : ℝ) < (rStar : ℝ) := by positivity
  have hge : (1 : ℝ) ≤ (r : ℝ) / (rStar : ℝ) := by
    rw [one_le_div hrStar_pos]
    exact Nat.cast_le.mpr hr
  exact_mod_cast le_trans hge (Nat.le_ceil _)

private lemma ceil_div_le_self {r rStar : ℕ} (hrStar : 1 ≤ rStar) :
    Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ r := by
  rw [Nat.ceil_le]
  have hrStar_ge : (1 : ℝ) ≤ (rStar : ℝ) := by exact_mod_cast hrStar
  exact div_le_self (Nat.cast_nonneg r) hrStar_ge

/-- Non-neighbor bound under `RecoversBalancedClustersStrict`: every vertex $v \in \mathrm{Fin}\,r$
has at most $\lceil r / r^* \rceil - 1$ distinct non-neighbors (for $1 \le r^* \le r$). -/
theorem non_neighbors_card_le_of_recoversBalancedClustersStrict {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r)
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hG : RecoversBalancedClustersStrict G rStar) (v : Fin r) :
    (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)).card ≤
      Nat.ceil ((r : ℝ) / (rStar : ℝ)) - 1 := by
  set k := Nat.ceil ((r : ℝ) / (rStar : ℝ))
  have hk1 : 1 ≤ k := one_le_ceil_div hrStar hr
  set S : Finset (Fin r) := Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)
  by_contra hgt
  push Not at hgt
  have hle : k ≤ S.card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hle
  have hv_not_T : v ∉ T := fun hvT ↦ (Finset.mem_filter.mp (hT_sub hvT)).2.1 rfl
  let C : Finset (Fin r) := insert v T
  have hC_card : C.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_T, hT_card]
  have hconn : (G.induce (C : Set (Fin r))).Connected := hG C (by omega)
  have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, htT⟩ := hT_nonempty
  have htv : t ≠ v := (Finset.mem_filter.mp (hT_sub htT)).2.1
  have hvC : v ∈ (C : Set (Fin r)) := by simp [C]
  have htC : t ∈ (C : Set (Fin r)) := by simp [C, htT]
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hvC⟩ ⟨t, htC⟩
  have hne_vt : (⟨v, hvC⟩ : (C : Set (Fin r))) ≠ ⟨t, htC⟩ :=
    fun h ↦ htv.symm (congrArg Subtype.val h)
  cases p with
  | nil => exact hne_vt rfl
  | @cons _ w _ hadj _ =>
    have hwC : w.1 ∈ C := w.2
    have hadj_g : G.Adj v w.1 := hadj
    have hw_ne_v : w.1 ≠ v := by
      intro h
      rw [h] at hadj_g
      exact G.ne_of_adj hadj_g rfl
    have hwT : w.1 ∈ T := (Finset.mem_insert.mp hwC).resolve_left hw_ne_v
    exact (Finset.mem_filter.mp (hT_sub hwT)).2.2 hadj_g

/-- Non-neighbor bound under `RecoversBalancedClusters`: every vertex $v \in \mathrm{Fin}\,r$
has at most $\lceil r / r^* \rceil - 2$ distinct non-neighbors (for $1 \le r^* \le r$). -/
theorem non_neighbors_card_le_of_recoversBalancedClusters {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r)
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hG : RecoversBalancedClusters G rStar) (v : Fin r) :
    (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)).card ≤
      Nat.ceil ((r : ℝ) / (rStar : ℝ)) - 2 := by
  by_cases hlt : rStar < r
  · set k := Nat.ceil ((r : ℝ) / (rStar : ℝ))
    have hk2 : 2 ≤ k := by
      have hrStar_pos : (0 : ℝ) < (rStar : ℝ) := by positivity
      have hgt : (1 : ℝ) < (r : ℝ) / (rStar : ℝ) := by
        rw [one_lt_div hrStar_pos]
        exact Nat.cast_lt.mpr hlt
      exact_mod_cast lt_of_lt_of_le hgt (Nat.le_ceil _)
    set S : Finset (Fin r) := Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)
    by_contra hgt
    push Not at hgt
    have hle : k - 1 ≤ S.card := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hle
    have hv_not_T : v ∉ T := fun hvT ↦ (Finset.mem_filter.mp (hT_sub hvT)).2.1 rfl
    let C : Finset (Fin r) := insert v T
    have hC_card : C.card = k := by
      rw [Finset.card_insert_of_notMem hv_not_T, hT_card]
      omega
    have hconn : (G.induce (C : Set (Fin r))).Connected := hG C (by omega)
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, htT⟩ := hT_nonempty
    have htv : t ≠ v := (Finset.mem_filter.mp (hT_sub htT)).2.1
    have hvC : v ∈ (C : Set (Fin r)) := by simp [C]
    have htC : t ∈ (C : Set (Fin r)) := by simp [C, htT]
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hvC⟩ ⟨t, htC⟩
    have hne_vt : (⟨v, hvC⟩ : (C : Set (Fin r))) ≠ ⟨t, htC⟩ :=
      fun h ↦ htv.symm (congrArg Subtype.val h)
    cases p with
    | nil => exact hne_vt rfl
    | @cons _ w _ hadj _ =>
      have hwC : w.1 ∈ C := w.2
      have hadj_g : G.Adj v w.1 := hadj
      have hw_ne_v : w.1 ≠ v := by
        intro h
        rw [h] at hadj_g
        exact G.ne_of_adj hadj_g rfl
      have hwT : w.1 ∈ T := (Finset.mem_insert.mp hwC).resolve_left hw_ne_v
      exact (Finset.mem_filter.mp (hT_sub hwT)).2.2 hadj_g
  · have heq : r = rStar := by omega
    have hrStar_ne : (rStar : ℝ) ≠ 0 := by positivity
    have hceil : Nat.ceil ((r : ℝ) / (rStar : ℝ)) = 1 := by
      rw [heq, div_self hrStar_ne, Nat.ceil_one]
    have hstrict :=
      non_neighbors_card_le_of_recoversBalancedClustersStrict hrStar hr G hG.toStrict v
    rw [hceil] at hstrict ⊢
    exact hstrict

private lemma degree_add_non_neighbors_card {r : ℕ}
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj] (v : Fin r) :
    G.degree v + (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)).card = r - 1 := by
  have hunion : G.neighborFinset v ∪
      Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro (hadj | ⟨hne, _⟩)
      · exact ⟨(G.ne_of_adj hadj).symm, trivial⟩
      · exact ⟨hne, trivial⟩
    · rintro ⟨hne, _⟩
      by_cases hadj : G.Adj v u
      · exact Or.inl hadj
      · exact Or.inr ⟨hne, hadj⟩
  have hdisj : Disjoint (G.neighborFinset v)
      (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [SimpleGraph.mem_neighborFinset] at hu1
    exact (Finset.mem_filter.mp hu2).2.2 hu1
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Minimum degree bound under `RecoversBalancedClustersStrict`: every vertex
$v \in \mathrm{Fin}\,r$ has degree at least $r - \lceil r / r^* \rceil$ (for $1 \le r^* \le r$). -/
theorem degree_ge_of_recoversBalancedClustersStrict {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r)
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hG : RecoversBalancedClustersStrict G rStar) (v : Fin r) :
    r - Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ G.degree v := by
  have hnon := non_neighbors_card_le_of_recoversBalancedClustersStrict hrStar hr G hG v
  have hsum := degree_add_non_neighbors_card G v
  have hk1 : 1 ≤ Nat.ceil ((r : ℝ) / (rStar : ℝ)) := one_le_ceil_div hrStar hr
  have hkr : Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ r := ceil_div_le_self hrStar
  omega

/-- Minimum degree bound under `RecoversBalancedClusters`: every vertex $v \in \mathrm{Fin}\,r$
has degree at least $r - \lceil r / r^* \rceil$ (for $1 \le r^* \le r$). -/
theorem degree_ge_of_recoversBalancedClusters {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r)
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hG : RecoversBalancedClusters G rStar) (v : Fin r) :
    r - Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ G.degree v :=
  degree_ge_of_recoversBalancedClustersStrict hrStar hr G hG.toStrict v

/-- Irreducibility of SON complexity (Theorem 1): for $1 \le r^* \le r$, any graph $G$ on $r$
vertices satisfying `RecoversBalancedClustersStrict G rStar` has at least
$\frac{r}{2}(r - \lceil r / r^* \rceil)$ edges. -/
theorem card_edges_ge_irreducible {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r)
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hG : RecoversBalancedClustersStrict G rStar) :
    r * (r - Nat.ceil ((r : ℝ) / (rStar : ℝ))) ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc r * (r - Nat.ceil ((r : ℝ) / (rStar : ℝ)))
      = ∑ _v : Fin r, (r - Nat.ceil ((r : ℝ) / (rStar : ℝ))) := by simp
    _ ≤ ∑ v : Fin r, G.degree v :=
      Finset.sum_le_sum fun v _ ↦ degree_ge_of_recoversBalancedClustersStrict hrStar hr G hG v

/-- Real-valued version of the SON edge-count lower bound (Theorem 1):
$\frac{r}{2}\left(r - \lceil r / r^* \rceil\right) \le |E(G)|$ for $1 \le r^* \le r$. -/
theorem card_edges_ge_irreducible_real {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r)
    (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hG : RecoversBalancedClustersStrict G rStar) :
    (r : ℝ) / 2 * ((r : ℝ) - (Nat.ceil ((r : ℝ) / (rStar : ℝ)) : ℝ)) ≤
      (G.edgeFinset.card : ℝ) := by
  have hnat := card_edges_ge_irreducible hrStar hr G hG
  have hkr : Nat.ceil ((r : ℝ) / (rStar : ℝ)) ≤ r := ceil_div_le_self hrStar
  have hcast : ((r * (r - Nat.ceil ((r : ℝ) / (rStar : ℝ))) : ℕ) : ℝ) ≤
      ((2 * G.edgeFinset.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_sub hkr, Nat.cast_mul, Nat.cast_ofNat] at hcast
  linarith

/-- Sharpness via the complete $r^*$-partite Turán graph: when $r^* \mid r$ ($1 \le r^* \le r$),
the complete $r^*$-partite graph on $\mathrm{Fin}\,r$ (`u.val % rStar ≠ v.val % rStar`) connects
every subset of size strictly exceeding $\lceil r / r^* \rceil$ (`RecoversBalancedClustersStrict`),
has constant vertex degree $r - \lceil r / r^* \rceil$, and attains exact equality
$2 |E(G)| = r (r - \lceil r / r^* \rceil)$. -/
theorem exists_turan_graph_sharp {r rStar : ℕ}
    (hrStar : 1 ≤ rStar) (hr : rStar ≤ r) (hdvd : rStar ∣ r) :
    ∃ (G : SimpleGraph (Fin r)) (_ : DecidableRel G.Adj),
      RecoversBalancedClustersStrict G rStar ∧
      (∀ v : Fin r,
        (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)).card =
          Nat.ceil ((r : ℝ) / (rStar : ℝ)) - 1) ∧
      (∀ v : Fin r, G.degree v = r - Nat.ceil ((r : ℝ) / (rStar : ℝ))) ∧
      2 * G.edgeFinset.card = r * (r - Nat.ceil ((r : ℝ) / (rStar : ℝ))) := by
  let G : SimpleGraph (Fin r) :=
    { Adj := fun u v ↦ u.val % rStar ≠ v.val % rStar
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  let instDec : DecidableRel G.Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u.val % rStar ≠ v.val % rStar))
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by nlinarith
  have hceil : Nat.ceil ((r : ℝ) / (rStar : ℝ)) = q := by
    have hrStar_ne : (rStar : ℝ) ≠ 0 := by positivity
    have hdiv : (r : ℝ) / (rStar : ℝ) = (q : ℝ) := by
      rw [hq, Nat.cast_mul]
      field_simp
    rw [hdiv, Nat.ceil_natCast]
  have hclass_card : ∀ a : Fin rStar,
      (Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = a.val)).card = q := by
    intro a
    let S_a := Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = a.val)
    have hbij : Fin q ≃ S_a :=
      { toFun := fun j ↦
          ⟨⟨j.val * rStar + a.val, by nlinarith [j.isLt, a.isLt]⟩, by
            simp only [S_a, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]⟩
        invFun := fun u ↦
          ⟨u.1.val / rStar, Nat.div_lt_of_lt_mul (by linarith [u.1.isLt])⟩
        left_inv := fun j ↦ by
          ext
          dsimp
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt a.isLt, zero_add]
        right_inv := fun u ↦ by
          ext
          dsimp
          have hmod : u.1.val % rStar = a.val := (Finset.mem_filter.mp u.2).2
          rw [← hmod, Nat.mul_comm, Nat.div_add_mod] }
    rw [← Fintype.card_coe, ← Fintype.card_congr hbij, Fintype.card_fin]
  refine ⟨G, instDec, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rw [hceil] at hC
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hC_sub_ne : Nonempty (C : Set (Fin r)) := hC_ne.to_subtype
    obtain ⟨a₀, ha₀⟩ := hC_ne
    have hex_diff : ∃ b ∈ C, b.val % rStar ≠ a₀.val % rStar := by
      by_contra hall
      push Not at hall
      let m₀ : Fin rStar := ⟨a₀.val % rStar, Nat.mod_lt _ (by omega)⟩
      have hsub : C ⊆ Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m₀.val) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, m₀]
        exact hall u hu
      have hle := Finset.card_le_card hsub
      rw [hclass_card m₀] at hle
      omega
    obtain ⟨b₀, hb₀, hne_ab⟩ := hex_diff
    refine { preconnected := fun x y ↦ ?_, nonempty := hC_sub_ne }
    have hto_a : ∀ z : (C : Set (Fin r)),
        (G.induce (C : Set (Fin r))).Reachable z ⟨a₀, ha₀⟩ := by
      intro z
      by_cases hza : z.1.val % rStar = a₀.val % rStar
      · have hzb : (G.induce (C : Set (Fin r))).Adj z ⟨b₀, hb₀⟩ :=
          fun h ↦ hne_ab (h.symm.trans hza)
        have hba : (G.induce (C : Set (Fin r))).Adj ⟨b₀, hb₀⟩ ⟨a₀, ha₀⟩ := hne_ab
        exact (SimpleGraph.Adj.reachable hzb).trans (SimpleGraph.Adj.reachable hba)
      · have hza_adj : (G.induce (C : Set (Fin r))).Adj z ⟨a₀, ha₀⟩ := hza
        exact SimpleGraph.Adj.reachable hza_adj
    exact (hto_a x).trans (hto_a y).symm
  · intro v
    rw [hceil]
    let m_v : Fin rStar := ⟨v.val % rStar, Nat.mod_lt _ (by omega)⟩
    have heq_erase : Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u) =
        (Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m_v.val)).erase v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G, m_v, ne_eq,
        not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
    have hv_mem : v ∈ Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m_v.val) := by
      simp [m_v]
    rw [heq_erase, Finset.card_erase_of_mem hv_mem, hclass_card m_v]
  · intro v
    rw [hceil]
    have hsum := degree_add_non_neighbors_card G v
    let m_v : Fin rStar := ⟨v.val % rStar, Nat.mod_lt _ (by omega)⟩
    have hnon : (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)).card = q - 1 := by
      have heq_erase : Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u) =
          (Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m_v.val)).erase v := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G, m_v, ne_eq,
          not_not]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
      have hv_mem : v ∈ Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m_v.val) := by
        simp [m_v]
      rw [heq_erase, Finset.card_erase_of_mem hv_mem, hclass_card m_v]
    omega
  · rw [← G.sum_degrees_eq_twice_card_edges, hceil]
    have hdeg : ∀ v : Fin r, G.degree v = r - q := by
      intro v
      have hsum := degree_add_non_neighbors_card G v
      let m_v : Fin rStar := ⟨v.val % rStar, Nat.mod_lt _ (by omega)⟩
      have hnon : (Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u)).card = q - 1 := by
        have heq_erase : Finset.univ.filter (fun u : Fin r ↦ u ≠ v ∧ ¬ G.Adj v u) =
            (Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m_v.val)).erase v := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, G, m_v, ne_eq,
            not_not]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
        have hv_mem : v ∈ Finset.univ.filter (fun u : Fin r ↦ u.val % rStar = m_v.val) := by
          simp [m_v]
        rw [heq_erase, Finset.card_erase_of_mem hv_mem, hclass_card m_v]
      omega
    simp [hdeg]

/-! ### Asymptotic Edge-Reduction Factor -/

/-- Relative edge-reduction factor
$R(r; r^*) = \frac{\frac{r}{2}(r - 1) - \frac{r}{2}(r - \lceil r / r^* \rceil)}{\frac{r}{2}(r - 1)}$
comparing the irreducible lower bound to the complete graph $K_r$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def reductionFactor (r rStar : ℕ) : ℝ :=
  (((r : ℝ) / 2) * ((r : ℝ) - 1) -
    ((r : ℝ) / 2) * ((r : ℝ) - (Nat.ceil ((r : ℝ) / (rStar : ℝ)) : ℝ))) /
  (((r : ℝ) / 2) * ((r : ℝ) - 1))

theorem reductionFactor_def (r rStar : ℕ) :
    reductionFactor r rStar =
      (((r : ℝ) / 2) * ((r : ℝ) - 1) -
        ((r : ℝ) / 2) * ((r : ℝ) - (Nat.ceil ((r : ℝ) / (rStar : ℝ)) : ℝ))) /
      (((r : ℝ) / 2) * ((r : ℝ) - 1)) := rfl

/-- Simplified algebraic form $R(r; r^*) = \frac{\lceil r / r^* \rceil - 1}{r - 1}$ for
$r \ge 2$. -/
theorem reductionFactor_eq {r : ℕ} (hr : 2 ≤ r) (rStar : ℕ) :
    reductionFactor r rStar =
      ((Nat.ceil ((r : ℝ) / (rStar : ℝ)) : ℝ) - 1) / ((r : ℝ) - 1) := by
  rw [reductionFactor_def]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  field_simp
  ring

/-- Sandwich bounds $\frac{r / r^* - 1}{r - 1} \le R(r; r^*) \le \frac{r / r^*}{r - 1}$ for
$r \ge 2$ and $r^* \ge 1$. -/
theorem reductionFactor_bounds {r rStar : ℕ} (hr : 2 ≤ r) (hrStar : 1 ≤ rStar) :
    ((r : ℝ) / (rStar : ℝ) - 1) / ((r : ℝ) - 1) ≤ reductionFactor r rStar ∧
      reductionFactor r rStar ≤ ((r : ℝ) / (rStar : ℝ)) / ((r : ℝ) - 1) := by
  rw [reductionFactor_eq hr rStar]
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hdiv_nonneg : 0 ≤ (r : ℝ) / (rStar : ℝ) := by positivity
  have hlow : (r : ℝ) / (rStar : ℝ) ≤ (Nat.ceil ((r : ℝ) / (rStar : ℝ)) : ℝ) :=
    Nat.le_ceil _
  have hhigh : (Nat.ceil ((r : ℝ) / (rStar : ℝ)) : ℝ) < (r : ℝ) / (rStar : ℝ) + 1 :=
    Nat.ceil_lt_add_one hdiv_nonneg
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  · exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

/-- Asymptotic limit $\lim_{r \to \infty} R(r; r^*) = 1 / r^*$ for any fixed $r^* \ge 1$. -/
theorem tendsto_reductionFactor {rStar : ℕ} (hrStar : 1 ≤ rStar) :
    Filter.Tendsto (fun r : ℕ ↦ reductionFactor r rStar) Filter.atTop
      (nhds (1 / (rStar : ℝ))) := by
  have hrStar_ne : (rStar : ℝ) ≠ 0 := by positivity
  have hsub_atTop : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv_zero : Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsub_atTop
  have hlower_lim :
      Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ) / (rStar : ℝ) - 1) / ((r : ℝ) - 1))
        Filter.atTop (nhds (1 / (rStar : ℝ))) := by
    have hlim : Filter.Tendsto
        (fun r : ℕ ↦ 1 / (rStar : ℝ) + (1 / (rStar : ℝ) - 1) * ((r : ℝ) - 1)⁻¹)
        Filter.atTop (nhds (1 / (rStar : ℝ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_zero)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    field_simp
    ring
  have hupper_lim :
      Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ) / (rStar : ℝ)) / ((r : ℝ) - 1))
        Filter.atTop (nhds (1 / (rStar : ℝ))) := by
    have hlim : Filter.Tendsto
        (fun r : ℕ ↦ 1 / (rStar : ℝ) + (1 / (rStar : ℝ)) * ((r : ℝ) - 1)⁻¹)
        Filter.atTop (nhds (1 / (rStar : ℝ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_zero)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    exact (reductionFactor_bounds hr hrStar).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    exact (reductionFactor_bounds hr hrStar).2

/-- Numerical example: for $(r, r^*) = (1000, 25)$, the maximum edge-reduction factor is
$R(1000; 25) = \frac{39}{999} = \frac{13}{333}$. -/
theorem reductionFactor_1000_25 : reductionFactor 1000 25 = 13 / 333 := by
  rw [reductionFactor_eq (by decide) 25]
  have hceil : Nat.ceil (((1000 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) = 40 := by norm_num
  rw [hceil]
  norm_num

end Papers.arxiv_2407_00706
